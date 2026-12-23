/- The oracle model is adapted from Liu and Meng's planar-homomorphisms-lean
   under Apache-2.0. It is specialized here to the definitions needed for the statement. -/
module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.DeriveFintype

/-!
# Complete invariants and canonical forms

A complete invariant assigns equal labels exactly to equivalent inputs. A canonical
form also chooses a member of the input class. LexEq asks for its first member
in shortlex order. The first three theorems compare the corresponding complexity
classes, including for arbitrary decision oracles.

The second group concerns a single relation defined by equality of f_SAT.
It distinguishes malformed records by their entire contents. A padded record and
a valid witness record with the same header receive the same label. The circuit
model uses masked outputs and bit-costed register programs for uniformity.

The source is David Ganz, Invariants versus Canonical Forms, Theorem 2.1.
All complexity claims below refer to the explicit machine definitions in this file.
-/

@[expose] public section

namespace PlanarHom.Complexity

abbrev Bits := List Bool

/-- An oracle extension of a genuine TM2 program. Every stack alphabet is finite;
all ordinary operations are the fixed program's TM2 instructions. A query label
only specifies a continuation label, never an arbitrary data-processing function. -/
structure OracleTM2 where
  core : Turing.TM2ComputableAux Bool Bool
  finiteAlphabet : ∀ k, Fintype (core.tm.Γ k)
  queryStack : core.tm.K
  answerStack : core.tm.K
  queryAlphabet : core.tm.Γ queryStack ≃ Bool
  answerAlphabet : core.tm.Γ answerStack ≃ Bool
  request : core.tm.Λ → Option core.tm.Λ

namespace OracleTM2

abbrev Cfg (m : OracleTM2) := m.core.tm.Cfg

/-- Query words are materialized bit strings on a designated stack. -/
def queryWord (m : OracleTM2) (c : m.Cfg) : Bits :=
  (c.stk m.queryStack).map m.queryAlphabet

/-- Query instructions are finite-control labels. A halted configuration cannot query. -/
def continuation (m : OracleTM2) (c : m.Cfg) : Option m.core.tm.Λ :=
  c.l.bind m.request

/-- Install the exact oracle answer and resume at the declared label. The answer
length is explicitly charged by `Run`, even though installation is one oracle step. -/
def answerCfg (m : OracleTM2) (oracle : Bits → Bits) (c : m.Cfg)
    (next : m.core.tm.Λ) : m.Cfg where
  l := some next
  var := c.var
  stk := Function.update c.stk m.answerStack
    ((oracle (m.queryWord c)).map m.answerAlphabet.symm)

/-- The ordinary transition is literally the transition of the underlying TM2. -/
def step (m : OracleTM2) (oracle : Bits → Bits) (c : m.Cfg) : Option m.Cfg :=
  match m.continuation c with
  | none => m.core.tm.step c
  | some next => some (m.answerCfg oracle c next)

/-- The input convention is exactly mathlib's `initList`. -/
def initial (m : OracleTM2) (x : Bits) : m.Cfg :=
  Turing.initList m.core.tm (x.map m.core.inputAlphabet.symm)

/-- The output convention is exactly mathlib's `haltList`. Other stacks must
be cleared and the finite internal state reset, as required by that interface. -/
def final (m : OracleTM2) (y : Bits) : m.Cfg :=
  Turing.haltList m.core.tm (y.map m.core.outputAlphabet.symm)

/-- A transcript records every actual query and its complete exact answer. -/
abbrev Transcript := List (Bits × Bits)

/-- Total number of oracle-interface bits appearing in a transcript. -/
def transcriptBits (qs : Transcript) : ℕ :=
  (qs.map (fun qa => qa.1.length + qa.2.length)).sum

/-- A finite run records the number of machine transitions, charged bit cost,
and ordered transcript. An ordinary TM2 transition costs one; a query additionally
costs the complete query and answer lengths. There is no free arithmetic primitive. -/
inductive Run (m : OracleTM2) (oracle : Bits → Bits) :
    m.Cfg → m.Cfg → ℕ → ℕ → Transcript → Prop
  | refl (c) : Run m oracle c c 0 0 []
  | ordinary {c d e steps cost qs}
      (notQuery : m.continuation c = none)
      (transition : m.core.tm.step c = some d)
      (rest : Run m oracle d e steps cost qs) :
      Run m oracle c e (steps + 1) (cost + 1) qs
  | query {c e steps cost qs} (next)
      (isQuery : m.continuation c = some next)
      (rest : Run m oracle (m.answerCfg oracle c next) e steps cost qs) :
      Run m oracle c e (steps + 1)
        (cost + 1 + (m.queryWord c).length + (oracle (m.queryWord c)).length)
        ((m.queryWord c, oracle (m.queryWord c)) :: qs)

end OracleTM2

structure PolyTimeTuringReduction (target oracle : Bits → Bits) where
  machine : OracleTM2
  time : Polynomial ℕ
  computes : ∀ x, ∃ steps cost qs,
    machine.Run oracle (machine.initial x) (machine.final (target x)) steps cost qs ∧
    cost ≤ time.eval x.length

def TuringReduces (target oracle : Bits → Bits) : Prop :=
  Nonempty (PolyTimeTuringReduction target oracle)

end PlanarHom.Complexity

namespace Mathproof.FortnowGrochow

open PlanarHom.Complexity

/-- Finite binary strings `Σ* = {0, 1}*`, with `false = 0` and `true = 1`. -/
abbrev Bits := PlanarHom.Complexity.Bits

/-- A decision oracle `A ⊆ Σ*`, represented by its indicator function `Σ* → Bool`. -/
abbrev Oracle := Bits → Bool

/-- The empty oracle `∅ ⊆ Σ*`. -/
def emptyOracle : Oracle := fun _ => false

/-- Bit-oracle lift: on query `q ∈ Σ*`, return the single Boolean bit `[A q]`. -/
def bitOracle (A : Oracle) : Bits → Bits := fun q => [A q]

/-- Relativized polynomial-time computable functions `FP^A`: total functions `Σ* → Σ*`
computed by a deterministic bit-costed `OracleTM2` in polynomial time with bit-oracle `A`. -/
def InFPO (A : Oracle) (f : Bits → Bits) : Prop :=
  TuringReduces f (bitOracle A)

/-- Relativized deterministic polynomial-time decidability `L ∈ P^A`. -/
def InPO (A : Oracle) (L : Set Bits) : Prop :=
  ∃ d : Bits → Bool, (∀ x, x ∈ L ↔ d x = true) ∧ InFPO A (fun x => [d x])

/-- The complexity class `P^A`. -/
def PO (A : Oracle) : Set (Set Bits) := { L | InPO A L }

/-- Unary length code `v(m) = 1^m 0 ∈ Σ^{m+1}`. -/
def unary (m : ℕ) : Bits := List.replicate m true ++ [false]

/-- Standard self-delimiting pairing `⟨x, y⟩ = 1^{|x|} 0 x y`. -/
def pairCode (x y : Bits) : Bits := unary x.length ++ x ++ y

/-- Relativized nondeterministic polynomial-time decidability `L ∈ NP^A` via a
deterministic polynomial-time oracle witness verifier and a polynomial witness length bound. -/
def InNPO (A : Oracle) (L : Set Bits) : Prop :=
  ∃ (p : Polynomial ℕ) (V : Bits → Bool),
    InFPO A (fun z => [V z]) ∧
    ∀ x, x ∈ L ↔ ∃ w : Bits, w.length ≤ p.eval x.length ∧ V (pairCode x w) = true

/-- The complexity class `NP^A`. -/
def NPO (A : Oracle) : Set (Set Bits) := { L | InNPO A L }

/-- Strict shortlex order on `Σ*`: shorter strings come first; equal-length strings are
ordered lexicographically with `false < true` (`0 < 1`). -/
def slexLt (u v : Bits) : Prop :=
  u.length < v.length ∨ (u.length = v.length ∧ List.Lex (· < ·) u v)

/-- Non-strict shortlex order `u ≤_slex v`. -/
def slexLe (u v : Bits) : Prop :=
  u = v ∨ slexLt u v

/-- `PEq^A`: equivalence relations on `Σ*` whose pair language `{⟨x, y⟩ : R x y}` lies in `P^A`. -/
def PEqO (A : Oracle) : Set (Bits → Bits → Prop) :=
  { R | Equivalence R ∧ { z | ∃ x y, z = pairCode x y ∧ R x y } ∈ PO A }

/-- `Ker^A = Ker(FP^A)`: equivalence relations admitting a complete invariant `f ∈ FP^A`. -/
def KerO (A : Oracle) : Set (Bits → Bits → Prop) :=
  { R | Equivalence R ∧ ∃ f : Bits → Bits, InFPO A f ∧ ∀ x y, R x y ↔ f x = f y }

/-- `CF^A = CF(FP^A)`: equivalence relations admitting a canonical form `c ∈ FP^A`. -/
def CFO (A : Oracle) : Set (Bits → Bits → Prop) :=
  { R | Equivalence R ∧ ∃ c : Bits → Bits, InFPO A c ∧
    (∀ x, R x (c x)) ∧ (∀ x y, R x y → c x = c y) }

/-- `LexEq^A = LexEq(FP^A)`: equivalence relations whose shortlex-first canonical form
lies in `FP^A`. -/
def LexEqO (A : Oracle) : Set (Bits → Bits → Prop) :=
  { R | Equivalence R ∧ ∃ c : Bits → Bits, InFPO A c ∧
    ∀ x, R x (c x) ∧ ∀ y, R x y → slexLe (c x) y }

/-- Unrelativized complexity classes (specialization to the empty oracle `∅`). -/
abbrev P : Set (Set Bits) := PO emptyOracle
abbrev NP : Set (Set Bits) := NPO emptyOracle
abbrev PEq : Set (Bits → Bits → Prop) := PEqO emptyOracle
abbrev Ker : Set (Bits → Bits → Prop) := KerO emptyOracle
abbrev CF : Set (Bits → Bits → Prop) := CFO emptyOracle
abbrev LexEq : Set (Bits → Bits → Prop) := LexEqO emptyOracle

/-- A polynomial-time pure (oracle-free) binary transducer realized by an
`OracleTM2` whose `request` table is everywhere `none`. -/
structure PurePolyComputer (f : Bits → Bits) where
  machine : OracleTM2
  noQueries : ∀ l, machine.request l = none
  time : Polynomial ℕ
  computes : ∀ x, ∃ steps cost qs,
    machine.Run (fun _ => []) (machine.initial x) (machine.final (f x)) steps cost qs ∧
    cost ≤ time.eval x.length

/-- Predicate asserting that `f : Bits → Bits` is computed by a no-query
polynomial-time `OracleTM2`. -/
def PurePoly (f : Bits → Bits) : Prop := Nonempty (PurePolyComputer f)

/-! ## Self-delimiting binary records and fixed-width 3-CNF -/

def parseUnary : Bits → Option (ℕ × Bits)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

def parsePair (z : Bits) : Option (Bits × Bits) := do
  let (n, rest) ← parseUnary z
  if n ≤ rest.length then
    some (rest.take n, rest.drop n)
  else none

def header (x : Bits) (d : ℕ) : Bits := unary x.length ++ x ++ unary d

def parseHeader (z : Bits) : Option (Bits × ℕ × Bits) := do
  let (x, afterX) ← parsePair z
  let (d, tail) ← parseUnary afterX
  some (x, d, tail)

def isAllZero (bs : Bits) : Bool := bs.all (!·)

abbrev Lit3 := Bool × ℕ

abbrev Clause3 := Lit3 × Lit3 × Lit3

abbrev CNF3 := List Clause3

def ofBitsMSB : Bits → ℕ :=
  List.foldl (fun acc bit => 2 * acc + if bit then 1 else 0) 0

def decodeLit3 (b : ℕ) (bs : Bits) : Option (Lit3 × Bits) :=
  match bs with
  | s :: rest =>
      if b ≤ rest.length then some ((s, ofBitsMSB (rest.take b)), rest.drop b)
      else none
  | [] => none

def decodeClauses3 (b : ℕ) : ℕ → Bits → Option CNF3
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => some []
  | fuel + 1, bs => do
      let (l1, r1) ← decodeLit3 b bs
      let (l2, r2) ← decodeLit3 b r1
      let (l3, r3) ← decodeLit3 b r2
      let rest ← decodeClauses3 b fuel r3
      some ((l1, l2, l3) :: rest)

def decodeCNF3 (x : Bits) : Option (ℕ × CNF3) := do
  let decoded ← parseUnary x
  if 1 ≤ decoded.1 then
    let φ ← decodeClauses3 decoded.1 decoded.2.length decoded.2
    some (decoded.1, φ)
  else none

def evalLit3 (w : Bits) (l : Lit3) : Bool :=
  match w[l.2]? with
  | some bit => bit == l.1
  | none => false

def evalClause3 (w : Bits) (c : Clause3) : Bool :=
  evalLit3 w c.1 || evalLit3 w c.2.1 || evalLit3 w c.2.2

def evalSAT (x w : Bits) : Bool :=
  match decodeCNF3 x with
  | some (_, φ) => φ.all (evalClause3 w)
  | none => false

def SAT : Set Bits :=
  { x | ∃ w : Bits, w.length ≤ x.length ∧ evalSAT x w = true }

def satPadLen (n d : ℕ) : ℕ :=
  2 ^ (d * Nat.clog 2 (n + 2))

def f_SAT (z : Bits) : Bits :=
  match z with
  | false :: rest =>
      match parseHeader rest with
      | some (x, d, tail) =>
          if 1 ≤ d ∧ isAllZero tail = true ∧ tail.length = satPadLen x.length d then
            false :: header x d
          else
            true :: z
      | none => true :: z
  | true :: rest =>
      match parseHeader rest with
      | some (x, d, w) =>
          if 1 ≤ d ∧ w.length ≤ x.length ∧ evalSAT x w = true then
            false :: header x d
          else
            true :: z
      | none => true :: z
  | [] => true :: []

def R_SAT (x y : Bits) : Prop :=
  f_SAT x = f_SAT y

/-! ## Space, circuits and bit-costed uniformity -/

def logSpaceBound (C n : ℕ) : ℕ :=
  C * (Nat.clog 2 (n + 2) + 1)

inductive TapeMove : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr

def TapeMove.applyClamped (pos len : ℕ) : TapeMove → ℕ
  | .left => pos - 1
  | .stay => pos
  | .right => min len (pos + 1)

def TapeMove.apply (pos : ℕ) : TapeMove → ℕ
  | .left => pos - 1
  | .stay => pos
  | .right => pos + 1

def readWork {Γ : Type} (blank : Γ) (tape : List Γ) (j : ℕ) : Γ :=
  tape.getD j blank

def writeWork {Γ : Type} (blank : Γ) (tape : List Γ) (j : ℕ) (sym : Γ) : List Γ :=
  if j < tape.length then
    tape.set j sym
  else
    tape ++ List.replicate (j - tape.length) blank ++ [sym]

structure LogSpaceTransducer where
  Q : Type
  [finQ : Fintype Q]
  [decQ : DecidableEq Q]
  Γ : Type
  [finΓ : Fintype Γ]
  [decΓ : DecidableEq Γ]
  blank : Γ
  q0 : Q
  
  delta : Q → Option Bool → Γ → Option (Q × TapeMove × Γ × TapeMove × Option Bool)

attribute [instance] LogSpaceTransducer.finQ LogSpaceTransducer.decQ
  LogSpaceTransducer.finΓ LogSpaceTransducer.decΓ

structure LogSpaceTransducer.Cfg (M : LogSpaceTransducer) where
  state : M.Q
  inPos : ℕ
  work : List M.Γ
  workPos : ℕ
  output : Bits

def LogSpaceTransducer.initCfg (M : LogSpaceTransducer) : M.Cfg :=
  ⟨M.q0, 0, [], 0, []⟩

def LogSpaceTransducer.workSpace (M : LogSpaceTransducer) (c : M.Cfg) : ℕ :=
  max c.work.length c.workPos

def LogSpaceTransducer.step (M : LogSpaceTransducer) (input : Bits) (c : M.Cfg) : Option M.Cfg :=
  match M.delta c.state input[c.inPos]? (readWork M.blank c.work c.workPos) with
  | none => none
  | some (q', inMove, wSym, workMove, outEmit) =>
      let work' := writeWork M.blank c.work c.workPos wSym
      let out' := match outEmit with
        | none => c.output
        | some b => c.output ++ [b]
      some ⟨q', inMove.applyClamped c.inPos input.length, work', workMove.apply c.workPos, out'⟩

inductive LogSpaceTransducer.RunSpace (M : LogSpaceTransducer) (input : Bits) (S : ℕ) :
    ℕ → M.Cfg → M.Cfg → Prop
  | refl (c : M.Cfg) (hS : M.workSpace c ≤ S) :
      RunSpace M input S 0 c c
  | step {c₁ c₂ c₃ : M.Cfg} {t : ℕ}
      (hS : M.workSpace c₁ ≤ S)
      (hstep : M.step input c₁ = some c₂)
      (hrest : RunSpace M input S t c₂ c₃) :
      RunSpace M input S (t + 1) c₁ c₃

def InFL (f : Bits → Bits) : Prop :=
  ∃ (M : LogSpaceTransducer) (C : ℕ),
    ∀ x : Bits, ∃ (t : ℕ) (cHalt : M.Cfg),
      M.RunSpace x (logSpaceBound C x.length) t M.initCfg cHalt ∧
      M.step x cHalt = none ∧
      cHalt.output = f x

inductive GateKind (N : ℕ) : Type
  | const (b : Bool)
  | input (pos : Fin N)
  | notGate
  | andGate
  | orGate
  deriving DecidableEq, Repr

def GateKind.tag {N : ℕ} : GateKind N → ℕ
  | .const false => 0
  | .const true => 1
  | .input _ => 2
  | .notGate => 3
  | .andGate => 4
  | .orGate => 5

def GateKind.inputPos {N : ℕ} : GateKind N → ℕ
  | .input pos => pos.val
  | _ => 0

structure LayeredCircuit (N D : ℕ) where
  size : ℕ
  maxOut : ℕ
  kind : Fin size → GateKind N
  layer : Fin size → Fin (D + 1)
  wire : Fin size → Fin size → Bool
  wire_layer : ∀ g h : Fin size, wire h g = true → (layer h).val < (layer g).val
  valGate : Fin maxOut → Fin size
  maskGate : Fin maxOut → Fin size

def LayeredCircuit.evalGateAux {N D : ℕ} (C : LayeredCircuit N D) (x : Fin N → Bool) :
    (l : ℕ) → (g : Fin C.size) → (C.layer g).val ≤ l → Bool
  | 0, g, _ =>
      match C.kind g with
      | .const b => b
      | .input pos => x pos
      | .notGate => true
      | .andGate => true
      | .orGate => false
  | l + 1, g, hl =>
      match C.kind g with
      | .const b => b
      | .input pos => x pos
      | .notGate =>
          !(List.finRange C.size).any fun h =>
            if hw : C.wire h g = true then
              C.evalGateAux x l h (Nat.le_of_lt_succ ((C.wire_layer g h hw).trans_le hl))
            else false
      | .andGate =>
          (List.finRange C.size).all fun h =>
            if hw : C.wire h g = true then
              C.evalGateAux x l h (Nat.le_of_lt_succ ((C.wire_layer g h hw).trans_le hl))
            else true
      | .orGate =>
          (List.finRange C.size).any fun h =>
            if hw : C.wire h g = true then
              C.evalGateAux x l h (Nat.le_of_lt_succ ((C.wire_layer g h hw).trans_le hl))
            else false

def LayeredCircuit.evalGate {N D : ℕ} (C : LayeredCircuit N D) (x : Fin N → Bool)
    (g : Fin C.size) : Bool :=
  C.evalGateAux x (C.layer g).val g le_rfl

def evalMaskedOutput (maxOut : ℕ) (val mask : Fin maxOut → Bool) : Bits :=
  (List.finRange maxOut).filterMap fun i => if mask i then some (val i) else none

def bitsToInput (z : Bits) : Fin z.length → Bool := fun i => z[i.val]'i.isLt

def LayeredCircuit.evalCircuit {N D : ℕ} (C : LayeredCircuit N D) (x : Fin N → Bool) : Bits :=
  evalMaskedOutput C.maxOut (fun i => C.evalGate x (C.valGate i))
    (fun i => C.evalGate x (C.maskGate i))

def bitRevNat : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | w + 1, x, acc => bitRevNat w (x / 2) (2 * acc + x % 2)

def popcountNat : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcountNat ((n + 1) / 2)

inductive DLogInstr (R : ℕ) : Type
  | loadConst (dst : Fin R) (val : ℕ)
  | copy (dst src : Fin R)
  | inc (dst : Fin R)
  | dec (dst : Fin R)
  | shl1 (dst src : Fin R)
  | shr1 (dst src : Fin R)
  | lsb (dst src : Fin R)
  | log2 (dst src : Fin R)
  | add (dst a b : Fin R)
  | sub (dst a b : Fin R)
  | eq (dst a b : Fin R)
  | lt (dst a b : Fin R)
  | bitAnd (dst a b : Fin R)
  | bitOr (dst a b : Fin R)
  | bitXor (dst a b : Fin R)
  | shl (dst src amt : Fin R)
  | shr (dst src amt : Fin R)
  | bitRev (dst src width : Fin R)
  | popcount (dst src : Fin R)
  | jz (cond : Fin R) (target : ℕ)
  | jnz (cond : Fin R) (target : ℕ)
  | jmp (target : ℕ)
  | halt
  deriving DecidableEq, Repr

def DLogInstr.cost {R : ℕ} (regs : Fin R → ℕ) : DLogInstr R → ℕ
  | .loadConst _ val => Nat.log2 val + 1
  | .copy _ src => Nat.log2 (regs src) + 1
  | .inc dst => Nat.log2 (regs dst) + 1
  | .dec dst => Nat.log2 (regs dst) + 1
  | .shl1 _ src => Nat.log2 (regs src) + 1
  | .shr1 _ src => Nat.log2 (regs src) + 1
  | .lsb _ src => Nat.log2 (regs src) + 1
  | .log2 _ src => Nat.log2 (regs src) + 1
  | .add _ a b => max (Nat.log2 (regs a)) (Nat.log2 (regs b)) + 1
  | .sub _ a b => max (Nat.log2 (regs a)) (Nat.log2 (regs b)) + 1
  | .eq _ a b => max (Nat.log2 (regs a)) (Nat.log2 (regs b)) + 1
  | .lt _ a b => max (Nat.log2 (regs a)) (Nat.log2 (regs b)) + 1
  | .bitAnd _ a b => max (Nat.log2 (regs a)) (Nat.log2 (regs b)) + 1
  | .bitOr _ a b => max (Nat.log2 (regs a)) (Nat.log2 (regs b)) + 1
  | .bitXor _ a b => max (Nat.log2 (regs a)) (Nat.log2 (regs b)) + 1
  | .shl _ src amt => regs amt + Nat.log2 (regs src) + 1
  | .shr _ src amt => regs amt + Nat.log2 (regs src) + 1
  | .bitRev _ src width => regs width + Nat.log2 (regs src) + 1
  | .popcount _ src => 2 * (Nat.log2 (regs src) + 1)
  | .jz cond _ => Nat.log2 (regs cond) + 1
  | .jnz cond _ => Nat.log2 (regs cond) + 1
  | .jmp _ => 1
  | .halt => 0

structure DLogTimeMachine where
  numRegs : ℕ
  hRegs : 3 ≤ numRegs
  prog : List (DLogInstr numRegs)

structure DLogTimeMachine.State (M : DLogTimeMachine) where
  pc : ℕ
  regs : Fin M.numRegs → ℕ

def DLogTimeMachine.initState (M : DLogTimeMachine) (a₀ a₁ a₂ : ℕ) : M.State where
  pc := 0
  regs := fun r =>
    if r.val = 0 then a₀
    else if r.val = 1 then a₁
    else if r.val = 2 then a₂
    else 0

def DLogTimeMachine.step (M : DLogTimeMachine) (s : M.State) : Option (M.State × ℕ) :=
  match M.prog[s.pc]? with
  | none => none
  | some instr =>
      let c := instr.cost s.regs
      match instr with
      | .halt => none
      | .loadConst dst val => some (⟨s.pc + 1, Function.update s.regs dst val⟩, c)
      | .copy dst src => some (⟨s.pc + 1, Function.update s.regs dst (s.regs src)⟩, c)
      | .inc dst => some (⟨s.pc + 1, Function.update s.regs dst (s.regs dst + 1)⟩, c)
      | .dec dst => some (⟨s.pc + 1, Function.update s.regs dst (s.regs dst - 1)⟩, c)
      | .shl1 dst src => some (⟨s.pc + 1, Function.update s.regs dst (2 * s.regs src)⟩, c)
      | .shr1 dst src => some (⟨s.pc + 1, Function.update s.regs dst (s.regs src / 2)⟩, c)
      | .lsb dst src => some (⟨s.pc + 1, Function.update s.regs dst (s.regs src % 2)⟩, c)
      | .log2 dst src => some (⟨s.pc + 1, Function.update s.regs dst (Nat.log2 (s.regs src))⟩, c)
      | .add dst a b => some (⟨s.pc + 1, Function.update s.regs dst (s.regs a + s.regs b)⟩, c)
      | .sub dst a b => some (⟨s.pc + 1, Function.update s.regs dst (s.regs a - s.regs b)⟩, c)
      | .eq dst a b =>
          some (⟨s.pc + 1, Function.update s.regs dst (if s.regs a = s.regs b then 1 else 0)⟩, c)
      | .lt dst a b =>
          some (⟨s.pc + 1, Function.update s.regs dst (if s.regs a < s.regs b then 1 else 0)⟩, c)
      | .bitAnd dst a b =>
          some (⟨s.pc + 1, Function.update s.regs dst (s.regs a &&& s.regs b)⟩, c)
      | .bitOr dst a b =>
          some (⟨s.pc + 1, Function.update s.regs dst (s.regs a ||| s.regs b)⟩, c)
      | .bitXor dst a b =>
          some (⟨s.pc + 1, Function.update s.regs dst (s.regs a ^^^ s.regs b)⟩, c)
      | .shl dst src amt =>
          some (⟨s.pc + 1, Function.update s.regs dst (s.regs src <<< s.regs amt)⟩, c)
      | .shr dst src amt =>
          some (⟨s.pc + 1, Function.update s.regs dst (s.regs src >>> s.regs amt)⟩, c)
      | .bitRev dst src width =>
          some (⟨s.pc + 1, Function.update s.regs dst (bitRevNat (s.regs width) (s.regs src) 0)⟩, c)
      | .popcount dst src =>
          some (⟨s.pc + 1, Function.update s.regs dst (popcountNat (s.regs src))⟩, c)
      | .jz cond target =>
          some (⟨if s.regs cond = 0 then target else s.pc + 1, s.regs⟩, c)
      | .jnz cond target =>
          some (⟨if s.regs cond ≠ 0 then target else s.pc + 1, s.regs⟩, c)
      | .jmp target => some (⟨target, s.regs⟩, c)

inductive DLogTimeMachine.Run (M : DLogTimeMachine) : ℕ → M.State → M.State → Prop
  | refl (s : M.State) : Run M 0 s s
  | step {s₁ s₂ s₃ : M.State} {c rest : ℕ}
      (hstep : M.step s₁ = some (s₂, c))
      (hrest : Run M rest s₂ s₃) :
      Run M (c + rest) s₁ s₃

def DLogTimeMachine.ComputesWithin (M : DLogTimeMachine) (a₀ a₁ a₂ out budget : ℕ) : Prop :=
  ∃ (cost : ℕ) (sHalt : M.State),
    M.Run cost (M.initState a₀ a₁ a₂) sHalt ∧
    M.step sHalt = none ∧
    sHalt.regs ⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos 2) M.hRegs⟩ = out ∧
    cost ≤ budget

structure DLOGTIMEUniformAC0Family where
  D : ℕ
  circuits : (N : ℕ) → LayeredCircuit N D
  sizeC : ℕ
  sizeK : ℕ
  size_le : ∀ N, (circuits N).size ≤ sizeC * (N + 1) ^ sizeK
  outC : ℕ
  outK : ℕ
  maxOut_le : ∀ N, (circuits N).maxOut ≤ outC * (N + 1) ^ outK
  K : ℕ
  sizeMachine : DLogTimeMachine
  maxOutMachine : DLogTimeMachine
  kindTagMachine : DLogTimeMachine
  inputPosMachine : DLogTimeMachine
  layerMachine : DLogTimeMachine
  wireMachine : DLogTimeMachine
  valGateMachine : DLogTimeMachine
  maskGateMachine : DLogTimeMachine
  size_uniform : ∀ N,
    sizeMachine.ComputesWithin N 0 0 (circuits N).size (logSpaceBound K N)
  maxOut_uniform : ∀ N,
    maxOutMachine.ComputesWithin N 0 0 (circuits N).maxOut (logSpaceBound K N)
  kindTag_uniform : ∀ N (g : Fin (circuits N).size),
    kindTagMachine.ComputesWithin N g.val 0 ((circuits N).kind g).tag (logSpaceBound K N)
  inputPos_uniform : ∀ N (g : Fin (circuits N).size),
    inputPosMachine.ComputesWithin N g.val 0 ((circuits N).kind g).inputPos (logSpaceBound K N)
  layer_uniform : ∀ N (g : Fin (circuits N).size),
    layerMachine.ComputesWithin N g.val 0 ((circuits N).layer g).val (logSpaceBound K N)
  wire_uniform : ∀ N (h g : Fin (circuits N).size),
    wireMachine.ComputesWithin N h.val g.val
      (if (circuits N).wire h g then 1 else 0) (logSpaceBound K N)
  valGate_uniform : ∀ N (i : Fin (circuits N).maxOut),
    valGateMachine.ComputesWithin N i.val 0 ((circuits N).valGate i).val (logSpaceBound K N)
  maskGate_uniform : ∀ N (i : Fin (circuits N).maxOut),
    maskGateMachine.ComputesWithin N i.val 0 ((circuits N).maskGate i).val (logSpaceBound K N)

def InDLOGTIMEUniformAC0 (f : Bits → Bits) : Prop :=
  ∃ F : DLOGTIMEUniformAC0Family,
    ∀ z : Bits, (F.circuits z.length).evalCircuit (bitsToInput z) = f z

/-! ## Canonization and Open Question 5.10 -/

theorem fortnow_grochow_relativized (A : Oracle) :
    List.TFAE [PO A = NPO A, PEqO A = LexEqO A, CFO A = KerO A, LexEqO A = CFO A] := by sorry

theorem fortnow_grochow_unrelativized :
    List.TFAE [P = NP, PEq = LexEq, CF = Ker, LexEq = CF] := by sorry

theorem fg_open_question_5_10_resolution :
    (CF = Ker ↔ P = NP) ∧
    (¬ ∃ A : Oracle, CFO A = KerO A ∧ PO A ≠ NPO A) ∧
    (¬ ∃ A : Oracle, PO A ≠ NPO A ∧ CFO A = KerO A ∧ KerO A = PEqO A) := by sorry

/-! ## Cook–Levin for the binary encoding -/

theorem np_reduces_sat {L : Set Bits} (hL : L ∈ NP) :
    ∃ f : Bits → Bits, PurePoly f ∧ ∀ x : Bits, x ∈ L ↔ f x ∈ SAT := by sorry

theorem sat_in_p_iff_p_eq_np : SAT ∈ P ↔ P = NP := by sorry

/-! ## The fixed relation and witness extraction -/

theorem R_SAT_in_cf_iff_p_eq_np : R_SAT ∈ CF ↔ P = NP := by sorry

theorem fortnow_grochow_fixed_SAT_relation :
    Equivalence R_SAT ∧
    (∀ z, Set.Finite {y | R_SAT z y}) ∧
    (∀ x y, R_SAT x y ↔ f_SAT x = f_SAT y) ∧
    InFL f_SAT ∧
    InDLOGTIMEUniformAC0 f_SAT ∧
    R_SAT ∈ Ker ∧
    (R_SAT ∈ CF ↔ P = NP) ∧
    (∀ c : Bits → Bits, InFPO emptyOracle c → (∀ z, R_SAT z (c z)) →
      (∀ x y, R_SAT x y → c x = c y) →
      ∃ extractFn : Bits → Bits, InFPO emptyOracle extractFn ∧
        ∀ x, x ∈ SAT → (extractFn x).length ≤ x.length ∧ evalSAT x (extractFn x) = true) := by sorry

end Mathproof.FortnowGrochow
