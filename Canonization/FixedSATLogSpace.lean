module

public import Canonization.Basic
public import Canonization.Encodings
public import Canonization.SATCore
public import Canonization.FixedSATDefs
public import Canonization.LogSpaceAC0

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# `f_SAT ∈ FL` (Deterministic Logspace Transducer for `f_SAT`)

Constructs a concrete `LogSpaceTransducer` computing `f_SAT : Bits → Bits` within
work-tape space `logSpaceBound 2 z.length = 2 * (Nat.clog 2 (z.length + 2) + 1)`
and proves `f_SAT_in_FL : InFL f_SAT`.

The construction is factored into two clean layers:
1. A reusable multi-track LSB-first binary register machine (`RegMachine K Q`) and its
   verified compiler `RegMachine.compile : LogSpaceTransducer`, proving that any halting
   run whose register values stay strictly below `2 ^ S` compiles to a `LogSpaceTransducer`
   run using work-tape space at most `S + 1`.
2. A concrete 11-register program `fSatMachine` computing `f_SAT z` with all register
   values bounded by `2 * z.length + 2 < 2 ^ (Nat.clog 2 (z.length + 2) + 1)`.
-/

namespace Mathproof.FortnowGrochow

/-! ## Part 1: Multi-Track Binary Register Machine Compiler -/

section RegMachineCompiler

/-- Single cell of a `K`-track LSB-first binary work tape.
- `isStart`: `true` iff this cell is index `0` (left endmarker).
- `active`: `true` for allocated cells `0 .. W - 1`, `false` for blank cells `≥ W`.
- `bits r`: bit value of register `r` at this cell. -/
structure TrackCell (K : ℕ) where
  isStart : Bool
  active : Bool
  bits : Fin K → Bool
  deriving DecidableEq

def TrackCell.blank {K : ℕ} : TrackCell K :=
  ⟨false, false, fun _ => false⟩

def TrackCell.initStart {K : ℕ} : TrackCell K :=
  ⟨true, true, fun _ => false⟩

def TrackCell.setBit {K : ℕ} (c : TrackCell K) (r : Fin K) (b : Bool) : TrackCell K :=
  ⟨c.isStart, c.active, Function.update c.bits r b⟩

def TrackCell.singleton {K : ℕ} (r : Fin K) : TrackCell K :=
  ⟨false, true, Function.update (fun _ => false) r true⟩

instance (K : ℕ) : Fintype (TrackCell K) :=
  Fintype.ofEquiv (Bool × Bool × (Fin K → Bool))
    { toFun := fun ⟨s, a, b⟩ => ⟨s, a, b⟩
      invFun := fun c => ⟨c.isStart, c.active, c.bits⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- Value of register `r` stored in the first `j` cells of `work` (LSB-first). -/
def evalTrack {K : ℕ} (work : List (TrackCell K)) (r : Fin K) : ℕ → ℕ
  | 0 => 0
  | j + 1 => evalTrack work r j + ((readWork TrackCell.blank work j).bits r).toNat * 2 ^ j

private theorem evalTrack_lt {K : ℕ} (work : List (TrackCell K)) (r : Fin K) (j : ℕ) :
    evalTrack work r j < 2 ^ j := by
  induction j with
  | zero => simp [evalTrack]
  | succ j ih =>
      simp only [evalTrack, pow_succ']
      cases (readWork TrackCell.blank work j).bits r <;> simp <;> omega

private theorem evalTrack_congr {K : ℕ} {w₁ w₂ : List (TrackCell K)} {r : Fin K} {j : ℕ}
    (h : ∀ i < j, (readWork TrackCell.blank w₁ i).bits r = (readWork TrackCell.blank w₂ i).bits r) :
    evalTrack w₁ r j = evalTrack w₂ r j := by
  induction j with
  | zero => rfl
  | succ j ih =>
      simp only [evalTrack]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h j (Nat.lt_succ_self j)]

private theorem evalTrack_writeWork_of_le {K : ℕ} (work : List (TrackCell K)) (r : Fin K)
    {j pos : ℕ} (hle : j ≤ pos) (sym : TrackCell K) :
    evalTrack (writeWork TrackCell.blank work pos sym) r j = evalTrack work r j := by
  apply evalTrack_congr
  intro i hi
  rw [readWork_writeWork_ne TrackCell.blank work (by omega)]

private theorem evalTrack_writeWork_other {K : ℕ} (work : List (TrackCell K)) {r r' : Fin K}
    (hne : r ≠ r') (pos j : ℕ) (b : Bool) :
    evalTrack (writeWork TrackCell.blank work pos ((readWork TrackCell.blank work pos).setBit r' b)) r j =
      evalTrack work r j := by
  apply evalTrack_congr
  intro i _
  by_cases hi : i = pos
  · subst hi
    rw [readWork_writeWork_self]
    simp [TrackCell.setBit, Function.update_of_ne hne]
  · rw [readWork_writeWork_ne TrackCell.blank work hi]

/-- Work-tape invariant for active width `W` and register state `regs`. -/
structure TapeInv {K : ℕ} (W : ℕ) (regs : Fin K → ℕ) (work : List (TrackCell K)) : Prop where
  posW : 1 ≤ W
  lenLe : work.length ≤ W + 1
  isStartEq : ∀ j, (readWork TrackCell.blank work j).isStart = decide (j = 0)
  activeEq : ∀ j, (readWork TrackCell.blank work j).active = decide (j < W)
  bitsZeroGe : ∀ j, W ≤ j → ∀ r, (readWork TrackCell.blank work j).bits r = false
  valEq : ∀ r, evalTrack work r W = regs r

private theorem tapeInv_init {K : ℕ} :
    TapeInv (K := K) 1 (fun _ => 0) [TrackCell.initStart] where
  posW := le_rfl
  lenLe := by simp
  isStartEq := fun j => by
    cases j with
    | zero => rfl
    | succ j => simp [readWork, TrackCell.blank]
  activeEq := fun j => by
    cases j with
    | zero => rfl
    | succ j => simp [readWork, TrackCell.blank]
  bitsZeroGe := fun j hj r => by
    cases j with
    | zero => omega
    | succ j => simp [readWork, TrackCell.blank]
  valEq := fun r => by simp [evalTrack, readWork, TrackCell.initStart]

/-- Rewriting `writeWork` at `j` with the existing symbol preserves `readWork` everywhere. -/
private theorem readWork_writeWork_self_read {Γ : Type} (blank : Γ) (tape : List Γ) (j i : ℕ) :
    readWork blank (writeWork blank tape j (readWork blank tape j)) i = readWork blank tape i := by
  by_cases h : i = j
  · subst h; exact readWork_writeWork_self blank tape i _
  · exact readWork_writeWork_ne blank tape h _

private theorem tapeInv_writeSelf {K : ℕ} {W : ℕ} {regs : Fin K → ℕ} {work : List (TrackCell K)}
    (hinv : TapeInv W regs work) {pos : ℕ} (hpos : pos ≤ W) :
    TapeInv W regs (writeWork TrackCell.blank work pos (readWork TrackCell.blank work pos)) where
  posW := hinv.posW
  lenLe := by rw [writeWork_length]; have := hinv.lenLe; omega
  isStartEq := fun j => by rw [readWork_writeWork_self_read]; exact hinv.isStartEq j
  activeEq := fun j => by rw [readWork_writeWork_self_read]; exact hinv.activeEq j
  bitsZeroGe := fun j hj r => by rw [readWork_writeWork_self_read]; exact hinv.bitsZeroGe j hj r
  valEq := fun r => by
    have hEq : evalTrack (writeWork TrackCell.blank work pos (readWork TrackCell.blank work pos)) r W =
        evalTrack work r W := evalTrack_congr (fun i _ => by rw [readWork_writeWork_self_read])
    rw [hEq]; exact hinv.valEq r

/-- Instruction set for a `K`-register logspace machine with control states `Q`. -/
inductive RegInstr (K : ℕ) (Q : Type) : Type
  | halt
  | moveIn (dir : TapeMove) (out : Option Bool) (next : Q)
  | branchIn (onNone onFalse onTrue : Q)
  | zero (r : Fin K) (next : Q)
  | copy (src dst : Fin K) (next : Q)
  | inc (r : Fin K) (next : Q)
  | decPos (r : Fin K) (next : Q)
  | isZero (r : Fin K) (onZero onPos : Q)
  | shiftRight (r : Fin K) (onEven onOdd : Q)
  | shiftLeftAdd (r : Fin K) (bit : Bool) (next : Q)
  | cmp (a b : Fin K) (onLt onEq onGt : Q)
  | add (dst src : Fin K) (next : Q)
  | subGe (dst src : Fin K) (next : Q)

/-- A `K`-register machine over control states `Q`. -/
structure RegMachine (K : ℕ) (Q : Type) where
  q0 : Q
  prog : Q → RegInstr K Q

/-- Configuration of a `K`-register machine. -/
structure RegCfg (K : ℕ) (Q : Type) where
  state : Q
  inPos : ℕ
  regs : Fin K → ℕ
  output : Bits

def RegCfg.init {K : ℕ} {Q : Type} (q0 : Q) : RegCfg K Q :=
  ⟨q0, 0, fun _ => 0, []⟩

/-- Single step of `M` on `input` with register upper bound `B` (`∀ r, regs r < B`). -/
inductive RegMachine.StepBound {K : ℕ} {Q : Type} (M : RegMachine K Q)
    (input : Bits) (B : ℕ) : RegCfg K Q → RegCfg K Q → Prop
  | moveIn {q : Q} {inPos : ℕ} {regs : Fin K → ℕ} {out : Bits}
      {dir : TapeMove} {emit : Option Bool} {next : Q}
      (hp : M.prog q = .moveIn dir emit next)
      (hb : ∀ r, regs r < B) :
      StepBound M input B ⟨q, inPos, regs, out⟩
        ⟨next, dir.applyClamped inPos input.length, regs,
          match emit with | none => out | some b => out ++ [b]⟩
  | branchIn {q : Q} {inPos : ℕ} {regs : Fin K → ℕ} {out : Bits}
      {onNone onFalse onTrue : Q}
      (hp : M.prog q = .branchIn onNone onFalse onTrue)
      (hb : ∀ r, regs r < B) :
      StepBound M input B ⟨q, inPos, regs, out⟩
        ⟨match input[inPos]? with | none => onNone | some false => onFalse | some true => onTrue,
          inPos, regs, out⟩
  | zero {q : Q} {inPos : ℕ} {regs : Fin K → ℕ} {out : Bits} {r : Fin K} {next : Q}
      (hp : M.prog q = .zero r next)
      (hb : ∀ r', regs r' < B) :
      StepBound M input B ⟨q, inPos, regs, out⟩ ⟨next, inPos, Function.update regs r 0, out⟩
  | copy {q : Q} {inPos : ℕ} {regs : Fin K → ℕ} {out : Bits} {src dst : Fin K} {next : Q}
      (hp : M.prog q = .copy src dst next)
      (hb : ∀ r', regs r' < B) :
      StepBound M input B ⟨q, inPos, regs, out⟩ ⟨next, inPos, Function.update regs dst (regs src), out⟩
  | inc {q : Q} {inPos : ℕ} {regs : Fin K → ℕ} {out : Bits} {r : Fin K} {next : Q}
      (hp : M.prog q = .inc r next)
      (hb : ∀ r', regs r' < B)
      (hb' : regs r + 1 < B) :
      StepBound M input B ⟨q, inPos, regs, out⟩ ⟨next, inPos, Function.update regs r (regs r + 1), out⟩
  | decPos {q : Q} {inPos : ℕ} {regs : Fin K → ℕ} {out : Bits} {r : Fin K} {next : Q}
      (hp : M.prog q = .decPos r next)
      (hb : ∀ r', regs r' < B)
      (hpos : 0 < regs r) :
      StepBound M input B ⟨q, inPos, regs, out⟩ ⟨next, inPos, Function.update regs r (regs r - 1), out⟩
  | isZero {q : Q} {inPos : ℕ} {regs : Fin K → ℕ} {out : Bits} {r : Fin K} {onZero onPos : Q}
      (hp : M.prog q = .isZero r onZero onPos)
      (hb : ∀ r', regs r' < B) :
      StepBound M input B ⟨q, inPos, regs, out⟩
        ⟨if regs r = 0 then onZero else onPos, inPos, regs, out⟩
  | shiftRight {q : Q} {inPos : ℕ} {regs : Fin K → ℕ} {out : Bits}
      {r : Fin K} {onEven onOdd : Q}
      (hp : M.prog q = .shiftRight r onEven onOdd)
      (hb : ∀ r', regs r' < B) :
      StepBound M input B ⟨q, inPos, regs, out⟩
        ⟨if regs r % 2 = 0 then onEven else onOdd, inPos, Function.update regs r (regs r / 2), out⟩
  | shiftLeftAdd {q : Q} {inPos : ℕ} {regs : Fin K → ℕ} {out : Bits}
      {r : Fin K} {bit : Bool} {next : Q}
      (hp : M.prog q = .shiftLeftAdd r bit next)
      (hb : ∀ r', regs r' < B)
      (hb' : 2 * regs r + bit.toNat < B) :
      StepBound M input B ⟨q, inPos, regs, out⟩
        ⟨next, inPos, Function.update regs r (2 * regs r + bit.toNat), out⟩
  | cmp {q : Q} {inPos : ℕ} {regs : Fin K → ℕ} {out : Bits}
      {a b : Fin K} {onLt onEq onGt : Q}
      (hp : M.prog q = .cmp a b onLt onEq onGt)
      (hb : ∀ r', regs r' < B) :
      StepBound M input B ⟨q, inPos, regs, out⟩
        ⟨match compare (regs a) (regs b) with
          | .lt => onLt | .eq => onEq | .gt => onGt, inPos, regs, out⟩
  | add {q : Q} {inPos : ℕ} {regs : Fin K → ℕ} {out : Bits} {dst src : Fin K} {next : Q}
      (hp : M.prog q = .add dst src next)
      (hb : ∀ r', regs r' < B)
      (hb' : regs dst + regs src < B) :
      StepBound M input B ⟨q, inPos, regs, out⟩
        ⟨next, inPos, Function.update regs dst (regs dst + regs src), out⟩
  | subGe {q : Q} {inPos : ℕ} {regs : Fin K → ℕ} {out : Bits} {dst src : Fin K} {next : Q}
      (hp : M.prog q = .subGe dst src next)
      (hb : ∀ r', regs r' < B)
      (hle : regs src ≤ regs dst) :
      StepBound M input B ⟨q, inPos, regs, out⟩
        ⟨next, inPos, Function.update regs dst (regs dst - regs src), out⟩

/-- Multi-step bounded run of `M`. -/
inductive RegMachine.RunsBound {K : ℕ} {Q : Type} (M : RegMachine K Q)
    (input : Bits) (B : ℕ) : RegCfg K Q → RegCfg K Q → Prop
  | refl (c : RegCfg K Q) : RunsBound M input B c c
  | step {c₁ c₂ c₃ : RegCfg K Q}
      (hs : M.StepBound input B c₁ c₂)
      (hr : RunsBound M input B c₂ c₃) :
      RunsBound M input B c₁ c₃

private theorem RegMachine.RunsBound.trans {K : ℕ} {Q : Type} {M : RegMachine K Q}
    {input : Bits} {B : ℕ} {c₁ c₂ c₃ : RegCfg K Q}
    (h1 : M.RunsBound input B c₁ c₂) (h2 : M.RunsBound input B c₂ c₃) :
    M.RunsBound input B c₁ c₃ := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

private theorem RegMachine.RunsBound.single {K : ℕ} {Q : Type} {M : RegMachine K Q}
    {input : Bits} {B : ℕ} {c₁ c₂ : RegCfg K Q} (hs : M.StepBound input B c₁ c₂) :
    M.RunsBound input B c₁ c₂ :=
  .step hs (.refl _)

/-- Micro-control states for compiling `RegInstr` onto a multi-track `LogSpaceTransducer`. -/
inductive MicroState : Type
  | exec
  | sweep (flag : Bool)
  | seekEnd (parity : Bool)
  | sweepSR (parity carry : Bool)
  | sweepCmp (ord : Ordering)
  | rewind (branch : Fin 3)
  deriving DecidableEq

instance : Fintype MicroState :=
  Fintype.ofEquiv
    (Unit ⊕ Bool ⊕ Bool ⊕ (Bool × Bool) ⊕ Ordering ⊕ Fin 3)
    { toFun := fun
        | .inl () => .exec
        | .inr (.inl f) => .sweep f
        | .inr (.inr (.inl p)) => .seekEnd p
        | .inr (.inr (.inr (.inl (p, c)))) => .sweepSR p c
        | .inr (.inr (.inr (.inr (.inl o)))) => .sweepCmp o
        | .inr (.inr (.inr (.inr (.inr b)))) => .rewind b
      invFun := fun
        | .exec => .inl ()
        | .sweep f => .inr (.inl f)
        | .seekEnd p => .inr (.inr (.inl p))
        | .sweepSR p c => .inr (.inr (.inr (.inl (p, c))))
        | .sweepCmp o => .inr (.inr (.inr (.inr (.inl o))))
        | .rewind b => .inr (.inr (.inr (.inr (.inr b))))
      left_inv := fun x => by
        rcases x with ⟨⟩ | _ | _ | ⟨_, _⟩ | _ | _ <;> rfl
      right_inv := fun x => by
        cases x <;> rfl }

/-- Jump target for `rewind branch` of instruction `instr`. -/
def instrBranch {K : ℕ} {Q : Type} (q : Q) : RegInstr K Q → Fin 3 → Q
  | .zero _ next, _ => next
  | .copy _ _ next, _ => next
  | .inc _ next, _ => next
  | .decPos _ next, _ => next
  | .isZero _ onZero onPos, b => if b.val = 0 then onZero else onPos
  | .shiftRight _ onEven onOdd, b => if b.val = 0 then onEven else onOdd
  | .shiftLeftAdd _ _ next, _ => next
  | .cmp _ _ onLt onEq onGt, b =>
      if b.val = 0 then onLt else if b.val = 1 then onEq else onGt
  | .add _ _ next, _ => next
  | .subGe _ _ next, _ => next
  | _, _ => q

/-- Transition function of the compiled `LogSpaceTransducer`. -/
def compileDelta {K : ℕ} {Q : Type} (M : RegMachine K Q) :
    Option (Q × MicroState) → Option Bool → TrackCell K →
      Option (Option (Q × MicroState) × TapeMove × TrackCell K × TapeMove × Option Bool)
  | none, _, _ =>
      some (some (M.q0, .exec), .stay, TrackCell.initStart, .stay, none)
  | some (q, .exec), inSym, cell =>
      match M.prog q with
      | .halt => none
      | .moveIn dir emit next =>
          some (some (next, .exec), dir, cell, .stay, emit)
      | .branchIn onNone onFalse onTrue =>
          let next := match inSym with
            | none => onNone
            | some false => onFalse
            | some true => onTrue
          some (some (next, .exec), .stay, cell, .stay, none)
      | .zero _ _ =>
          some (some (q, .sweep false), .stay, cell, .stay, none)
      | .copy _ _ _ =>
          some (some (q, .sweep false), .stay, cell, .stay, none)
      | .inc _ _ =>
          some (some (q, .sweep true), .stay, cell, .stay, none)
      | .decPos _ _ =>
          some (some (q, .sweep true), .stay, cell, .stay, none)
      | .isZero _ _ _ =>
          some (some (q, .sweep false), .stay, cell, .stay, none)
      | .shiftRight r _ _ =>
          some (some (q, .seekEnd (cell.bits r)), .stay, cell, .right, none)
      | .shiftLeftAdd _ bit _ =>
          some (some (q, .sweep bit), .stay, cell, .stay, none)
      | .cmp _ _ _ _ _ =>
          some (some (q, .sweepCmp .eq), .stay, cell, .stay, none)
      | .add _ _ _ =>
          some (some (q, .sweep false), .stay, cell, .stay, none)
      | .subGe _ _ _ =>
          some (some (q, .sweep false), .stay, cell, .stay, none)
  | some (q, .sweep flag), _, cell =>
      match M.prog q with
      | .zero r _ =>
          if cell.active then
            some (some (q, .sweep false), .stay, cell.setBit r false, .right, none)
          else
            some (some (q, .rewind 0), .stay, TrackCell.blank, .left, none)
      | .copy src dst _ =>
          if cell.active then
            some (some (q, .sweep false), .stay, cell.setBit dst (cell.bits src), .right, none)
          else
            some (some (q, .rewind 0), .stay, TrackCell.blank, .left, none)
      | .inc r _ =>
          if cell.active then
            let b := cell.bits r
            some (some (q, .sweep (b && flag)), .stay, cell.setBit r (b ^^ flag), .right, none)
          else if flag then
            some (some (q, .rewind 0), .stay, TrackCell.singleton r, .left, none)
          else
            some (some (q, .rewind 0), .stay, TrackCell.blank, .left, none)
      | .decPos r _ =>
          if cell.active then
            let b := cell.bits r
            some (some (q, .sweep (!b && flag)), .stay, cell.setBit r (b ^^ flag), .right, none)
          else
            some (some (q, .rewind 0), .stay, TrackCell.blank, .left, none)
      | .isZero r _ _ =>
          if cell.active then
            some (some (q, .sweep (flag || cell.bits r)), .stay, cell, .right, none)
          else
            some (some (q, .rewind (if flag then 1 else 0)), .stay, TrackCell.blank, .left, none)
      | .shiftLeftAdd r _ _ =>
          if cell.active then
            let old := cell.bits r
            some (some (q, .sweep old), .stay, cell.setBit r flag, .right, none)
          else if flag then
            some (some (q, .rewind 0), .stay, TrackCell.singleton r, .left, none)
          else
            some (some (q, .rewind 0), .stay, TrackCell.blank, .left, none)
      | .add dst src _ =>
          if cell.active then
            let a := cell.bits dst
            let b := cell.bits src
            let s := (a ^^ b) ^^ flag
            let c := (a && b) || (flag && (a ^^ b))
            some (some (q, .sweep c), .stay, cell.setBit dst s, .right, none)
          else if flag then
            some (some (q, .rewind 0), .stay, TrackCell.singleton dst, .left, none)
          else
            some (some (q, .rewind 0), .stay, TrackCell.blank, .left, none)
      | .subGe dst src _ =>
          if cell.active then
            let a := cell.bits dst
            let b := cell.bits src
            let d := (a ^^ b) ^^ flag
            let br := (!a && b) || (flag && !(a ^^ b))
            some (some (q, .sweep br), .stay, cell.setBit dst d, .right, none)
          else
            some (some (q, .rewind 0), .stay, TrackCell.blank, .left, none)
      | _ => none
  | some (q, .seekEnd parity), _, cell =>
      if cell.active then
        some (some (q, .seekEnd parity), .stay, cell, .right, none)
      else
        some (some (q, .sweepSR parity false), .stay, TrackCell.blank, .left, none)
  | some (q, .sweepSR parity carry), _, cell =>
      match M.prog q with
      | .shiftRight r onEven onOdd =>
          let old := cell.bits r
          let cell' := cell.setBit r carry
          if cell.isStart then
            some (some (if parity then onOdd else onEven, .exec), .stay, cell', .stay, none)
          else
            some (some (q, .sweepSR parity old), .stay, cell', .left, none)
      | _ => none
  | some (q, .sweepCmp ord), _, cell =>
      match M.prog q with
      | .cmp a b _ _ _ =>
          if cell.active then
            let ba := cell.bits a
            let bb := cell.bits b
            let ord' := match ba, bb with
              | false, true => .lt
              | true, false => .gt
              | _, _ => ord
            some (some (q, .sweepCmp ord'), .stay, cell, .right, none)
          else
            let br : Fin 3 := match ord with | .lt => 0 | .eq => 1 | .gt => 2
            some (some (q, .rewind br), .stay, TrackCell.blank, .left, none)
      | _ => none
  | some (q, .rewind br), _, cell =>
      if cell.isStart then
        some (some (instrBranch q (M.prog q) br, .exec), .stay, cell, .stay, none)
      else
        some (some (q, .rewind br), .stay, cell, .left, none)

/-- Compile a `RegMachine K Q` to a `LogSpaceTransducer`. -/
def RegMachine.compile {K : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : RegMachine K Q) : LogSpaceTransducer where
  Q := Option (Q × MicroState)
  Γ := TrackCell K
  blank := TrackCell.blank
  q0 := none
  delta := compileDelta M

private theorem compile_workSpace_le {K : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : RegMachine K Q) {S : ℕ} {q : Option (Q × MicroState)} {inPos : ℕ}
    {work : List (TrackCell K)} {workPos : ℕ} {out : Bits}
    (hw : work.length ≤ S) (hp : workPos ≤ S) :
    M.compile.workSpace ⟨q, inPos, work, workPos, out⟩ ≤ S :=
  max_le hw hp

/-- Rewind lemma: from any `pos < W` in state `rewind br`, return to `workPos = 0` and
jump to `instrBranch q (M.prog q) br` without modifying any cell's content. -/
private theorem compile_rewind {K : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : RegMachine K Q) (input : Bits) {W S : ℕ} (hWS : W ≤ S)
    {q : Q} {br : Fin 3} {inPos : ℕ} {out : Bits} {regs : Fin K → ℕ}
    (pos : ℕ) (hpos : pos < W) (work : List (TrackCell K)) (hinv : TapeInv W regs work) :
    ∃ (t : ℕ) (work' : List (TrackCell K)),
      TapeInv W regs work' ∧
      M.compile.RunSpace input (S + 1) t
        ⟨some (q, .rewind br), inPos, work, pos, out⟩
        ⟨some (instrBranch q (M.prog q) br, .exec), inPos, work', 0, out⟩ := by
  induction pos generalizing work with
  | zero =>
      set work1 := writeWork TrackCell.blank work 0 (readWork TrackCell.blank work 0)
      have hinv1 : TapeInv W regs work1 := tapeInv_writeSelf hinv (Nat.zero_le W)
      refine ⟨1, work1, hinv1, LogSpaceTransducer.RunSpace.single
        (compile_workSpace_le M (by have := hinv.lenLe; omega) (by omega))
        (compile_workSpace_le M (by have := hinv1.lenLe; omega) (by omega)) ?_⟩
      simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta,
        hinv.isStartEq 0, decide_true, ↓reduceIte, TapeMove.applyClamped, TapeMove.apply]
      rfl
  | succ pos ih =>
      set work1 := writeWork TrackCell.blank work (pos + 1) (readWork TrackCell.blank work (pos + 1))
      have hinv1 : TapeInv W regs work1 := tapeInv_writeSelf hinv (by omega)
      have hstep : M.compile.step input ⟨some (q, .rewind br), inPos, work, pos + 1, out⟩ =
          some ⟨some (q, .rewind br), inPos, work1, pos, out⟩ := by
        simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta,
          hinv.isStartEq (pos + 1), Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, TapeMove.applyClamped, TapeMove.apply, Nat.add_sub_cancel]
        rfl
      obtain ⟨t, work', hinv', hrun⟩ := ih (by omega) work1 hinv1
      exact ⟨t + 1, work', hinv', LogSpaceTransducer.RunSpace.step
        (compile_workSpace_le M (by have := hinv.lenLe; omega) (by omega)) hstep hrun⟩

/-- Helper: writing a `setBit` at `j < W` preserves structural `TapeInv` fields. -/
private theorem setBit_preserves_struct {K : ℕ} {W j : ℕ} {work : List (TrackCell K)}
    (hlen : work.length ≤ W + 1) (hj : j < W)
    (hStart : ∀ i, (readWork TrackCell.blank work i).isStart = decide (i = 0))
    (hAct : ∀ i, (readWork TrackCell.blank work i).active = decide (i < W))
    (hZero : ∀ i, W ≤ i → ∀ r, (readWork TrackCell.blank work i).bits r = false)
    (r : Fin K) (b : Bool) :
    let w' := writeWork TrackCell.blank work j ((readWork TrackCell.blank work j).setBit r b)
    w'.length ≤ W + 1 ∧
    (∀ i, (readWork TrackCell.blank w' i).isStart = decide (i = 0)) ∧
    (∀ i, (readWork TrackCell.blank w' i).active = decide (i < W)) ∧
    (∀ i, W ≤ i → ∀ r', (readWork TrackCell.blank w' i).bits r' = false) := by
  refine ⟨by rw [writeWork_length]; omega, fun i => ?_, fun i => ?_, fun i hi r' => ?_⟩
  · by_cases h : i = j
    · subst h; rw [readWork_writeWork_self]; exact hStart i
    · rw [readWork_writeWork_ne TrackCell.blank work h]; exact hStart i
  · by_cases h : i = j
    · subst h; rw [readWork_writeWork_self]; exact hAct i
    · rw [readWork_writeWork_ne TrackCell.blank work h]; exact hAct i
  · rw [readWork_writeWork_ne TrackCell.blank work (by omega)]; exact hZero i hi r'

/-- Helper: writing `blank` at `W` preserves `TapeInv W regs`. -/
private theorem writeBlank_at_W {K : ℕ} {W : ℕ} {regs : Fin K → ℕ} {work : List (TrackCell K)}
    (hinv : TapeInv W regs work) :
    TapeInv W regs (writeWork TrackCell.blank work W TrackCell.blank) where
  posW := hinv.posW
  lenLe := by rw [writeWork_length]; have := hinv.lenLe; omega
  isStartEq := fun i => by
    by_cases h : i = W
    · subst h; rw [readWork_writeWork_self]; have := hinv.posW; simp [TrackCell.blank]; omega
    · rw [readWork_writeWork_ne TrackCell.blank work h]; exact hinv.isStartEq i
  activeEq := fun i => by
    by_cases h : i = W
    · subst h; rw [readWork_writeWork_self]; simp [TrackCell.blank]
    · rw [readWork_writeWork_ne TrackCell.blank work h]; exact hinv.activeEq i
  bitsZeroGe := fun i hi r => by
    by_cases h : i = W
    · subst h; rw [readWork_writeWork_self]; rfl
    · rw [readWork_writeWork_ne TrackCell.blank work h]; exact hinv.bitsZeroGe i hi r
  valEq := fun r => by
    rw [evalTrack_writeWork_of_le work r le_rfl]
    exact hinv.valEq r

/-- Helper: writing `TrackCell.singleton r` at `W` extends `TapeInv W` to `TapeInv (W + 1)`
with `regs r` increased by `2 ^ W`. -/
private theorem writeSingleton_at_W {K : ℕ} {W : ℕ} {regs : Fin K → ℕ} {work : List (TrackCell K)}
    (hinv : TapeInv W regs work) (r : Fin K) :
    TapeInv (W + 1) (Function.update regs r (regs r + 2 ^ W))
      (writeWork TrackCell.blank work W (TrackCell.singleton r)) where
  posW := by have := hinv.posW; omega
  lenLe := by rw [writeWork_length]; have := hinv.lenLe; omega
  isStartEq := fun i => by
    by_cases h : i = W
    · subst h; rw [readWork_writeWork_self]; have := hinv.posW; simp [TrackCell.singleton]; omega
    · rw [readWork_writeWork_ne TrackCell.blank work h]; exact hinv.isStartEq i
  activeEq := fun i => by
    by_cases h : i = W
    · subst h; rw [readWork_writeWork_self]; simp [TrackCell.singleton]
    · rw [readWork_writeWork_ne TrackCell.blank work h]
      rw [hinv.activeEq i]
      by_cases hlt : i < W <;> simp [hlt] <;> omega
  bitsZeroGe := fun i hi r' => by
    rw [readWork_writeWork_ne TrackCell.blank work (by omega)]
    exact hinv.bitsZeroGe i (by omega) r'
  valEq := fun r' => by
    simp only [evalTrack, evalTrack_writeWork_of_le work r' le_rfl, hinv.valEq r',
      readWork_writeWork_self, TrackCell.singleton]
    by_cases hr : r' = r
    · subst hr; simp
    · simp [Function.update_of_ne hr]

/-- Single-step compilation theorem for all 12 non-halting `RegInstr` constructors. -/
private theorem compile_stepBound {K : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : RegMachine K Q) (input : Bits) {S : ℕ} (hS : 1 ≤ S)
    {c₁ c₂ : RegCfg K Q} (hstep : M.StepBound input (2 ^ S) c₁ c₂)
    {W : ℕ} (hWS : W ≤ S) {work : List (TrackCell K)} (hinv : TapeInv W c₁.regs work) :
    ∃ (t W' : ℕ) (work' : List (TrackCell K)),
      W' ≤ S ∧ TapeInv W' c₂.regs work' ∧
      M.compile.RunSpace input (S + 1) t
        ⟨some (c₁.state, .exec), c₁.inPos, work, 0, c₁.output⟩
        ⟨some (c₂.state, .exec), c₂.inPos, work', 0, c₂.output⟩ := by
  set w0 := writeWork TrackCell.blank work 0 (readWork TrackCell.blank work 0)
  have hinv0 : TapeInv W c₁.regs w0 := tapeInv_writeSelf hinv (Nat.zero_le W)
  have enterMicro : ∀ (ms : MicroState),
      M.compile.step input ⟨some (c₁.state, .exec), c₁.inPos, work, 0, c₁.output⟩ =
        some ⟨some (c₁.state, ms), c₁.inPos, w0, 0, c₁.output⟩ →
      M.compile.RunSpace input (S + 1) 1
        ⟨some (c₁.state, .exec), c₁.inPos, work, 0, c₁.output⟩
        ⟨some (c₁.state, ms), c₁.inPos, w0, 0, c₁.output⟩ := fun ms hs =>
    LogSpaceTransducer.RunSpace.single
      (compile_workSpace_le M (by have := hinv.lenLe; omega) (by omega))
      (compile_workSpace_le M (by have := hinv0.lenLe; omega) (by omega)) hs
  cases hstep with
  | @moveIn q inPos regs out dir emit next hp _ =>
      refine ⟨1, W, w0, hWS, hinv0, LogSpaceTransducer.RunSpace.single
        (compile_workSpace_le M (by have := hinv.lenLe; omega) (by omega))
        (compile_workSpace_le M (by have := hinv0.lenLe; omega) (by omega)) ?_⟩
      cases emit <;>
        simp [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp, TapeMove.apply, w0]
  | @branchIn q inPos regs out onNone onFalse onTrue hp _ =>
      refine ⟨1, W, w0, hWS, hinv0, LogSpaceTransducer.RunSpace.single
        (compile_workSpace_le M (by have := hinv.lenLe; omega) (by omega))
        (compile_workSpace_le M (by have := hinv0.lenLe; omega) (by omega)) ?_⟩
      simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
        TapeMove.applyClamped, TapeMove.apply]
      rfl
  | @zero q inPos regs out r next hp _ =>
      have hrun0 := enterMicro (.sweep false) (by
        simp [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
          TapeMove.applyClamped, TapeMove.apply, w0])
      have hsweep : ∀ d, d ≤ W → ∀ w,
          w.length ≤ W + 1 →
          (∀ i, (readWork TrackCell.blank w i).isStart = decide (i = 0)) →
          (∀ i, (readWork TrackCell.blank w i).active = decide (i < W)) →
          (∀ i, W ≤ i → ∀ r', (readWork TrackCell.blank w i).bits r' = false) →
          (∀ r', r' ≠ r → evalTrack w r' W = regs r') →
          evalTrack w r (W - d) = 0 →
          ∃ t w', TapeInv W (Function.update regs r 0) w' ∧
            M.compile.RunSpace input (S + 1) t
              ⟨some (q, .sweep false), inPos, w, W - d, out⟩
              ⟨some (next, .exec), inPos, w', 0, out⟩ := by
        intro d
        induction d with
        | zero =>
            intro _ w hlen hStart hAct hZero hOther hVal
            simp only [Nat.sub_zero] at hVal ⊢
            have hinvW : TapeInv W (Function.update regs r 0) w :=
              { posW := hinv.posW, lenLe := hlen, isStartEq := hStart, activeEq := hAct
                bitsZeroGe := hZero
                valEq := fun r' => by
                  by_cases hr : r' = r
                  · subst hr; simp [hVal]
                  · simp [Function.update_of_ne hr, hOther r' hr] }
            have hinvB := writeBlank_at_W hinvW
            have hstepW : M.compile.step input ⟨some (q, .sweep false), inPos, w, W, out⟩ =
                some ⟨some (q, .rewind 0), inPos,
                  writeWork TrackCell.blank w W TrackCell.blank, W - 1, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hAct W, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
                TapeMove.applyClamped, TapeMove.apply]
            obtain ⟨tr, wr, hinvr, hrunr⟩ := compile_rewind M input hWS (br := 0) (W - 1)
              (by have := hinv.posW; omega) _ hinvB
            have hbr : instrBranch q (M.prog q) 0 = next := by simp [hp, instrBranch]
            rw [hbr] at hrunr
            exact ⟨tr + 1, wr, hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by omega) (by omega)) hstepW hrunr⟩
        | succ d ih =>
            intro hd w hlen hStart hAct hZero hOther hVal
            have hj : W - (d + 1) < W := by omega
            set j := W - (d + 1)
            set w1 := writeWork TrackCell.blank w j ((readWork TrackCell.blank w j).setBit r false)
            have ⟨hlen1, hStart1, hAct1, hZero1⟩ :=
              setBit_preserves_struct hlen hj hStart hAct hZero r false
            have hstep1 : M.compile.step input ⟨some (q, .sweep false), inPos, w, j, out⟩ =
                some ⟨some (q, .sweep false), inPos, w1, W - d, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hAct j, hj, decide_true, ↓reduceIte, TapeMove.applyClamped, TapeMove.apply]
              have : j + 1 = W - d := by omega
              rw [this]
            have hOther1 : ∀ r', r' ≠ r → evalTrack w1 r' W = regs r' := fun r' hne => by
              rw [evalTrack_writeWork_other w hne]; exact hOther r' hne
            have hVal1 : evalTrack w1 r (W - d) = 0 := by
              have : W - d = j + 1 := by omega
              rw [this, evalTrack, evalTrack_writeWork_of_le w r le_rfl, hVal,
                readWork_writeWork_self]
              simp [TrackCell.setBit]
            obtain ⟨tr, wr, hinvr, hrunr⟩ := ih (by omega) w1 hlen1 hStart1 hAct1 hZero1 hOther1 hVal1
            exact ⟨tr + 1, wr, hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by omega) (by omega)) hstep1 hrunr⟩
      obtain ⟨ts, ws, hinvs, hruns⟩ := hsweep W le_rfl w0 hinv0.lenLe hinv0.isStartEq
        hinv0.activeEq hinv0.bitsZeroGe (fun r' _ => hinv0.valEq r') (by simp [evalTrack])
      rw [Nat.sub_self] at hruns
      exact ⟨1 + ts, W, ws, hWS, hinvs, hrun0.trans hruns⟩
  | @copy q inPos regs out src dst next hp _ =>
      have hrun0 := enterMicro (.sweep false) (by
        simp [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
          TapeMove.applyClamped, TapeMove.apply, w0])
      have hsweep : ∀ d, d ≤ W → ∀ w,
          w.length ≤ W + 1 →
          (∀ i, (readWork TrackCell.blank w i).isStart = decide (i = 0)) →
          (∀ i, (readWork TrackCell.blank w i).active = decide (i < W)) →
          (∀ i, W ≤ i → ∀ r', (readWork TrackCell.blank w i).bits r' = false) →
          (∀ r', r' ≠ dst → evalTrack w r' W = regs r') →
          (∀ i, W - d ≤ i → i < W →
            (readWork TrackCell.blank w i).bits src = (readWork TrackCell.blank w0 i).bits src) →
          evalTrack w dst (W - d) = evalTrack w0 src (W - d) →
          ∃ t w', TapeInv W (Function.update regs dst (regs src)) w' ∧
            M.compile.RunSpace input (S + 1) t
              ⟨some (q, .sweep false), inPos, w, W - d, out⟩
              ⟨some (next, .exec), inPos, w', 0, out⟩ := by
        intro d
        induction d with
        | zero =>
            intro _ w hlen hStart hAct hZero hOther _ hVal
            simp only [Nat.sub_zero] at hVal ⊢
            have hinvW : TapeInv W (Function.update regs dst (regs src)) w :=
              { posW := hinv.posW, lenLe := hlen, isStartEq := hStart, activeEq := hAct
                bitsZeroGe := hZero
                valEq := fun r' => by
                  by_cases hr : r' = dst
                  · subst hr; simp [hVal, hinv0.valEq src]
                  · simp [Function.update_of_ne hr, hOther r' hr] }
            have hinvB := writeBlank_at_W hinvW
            have hstepW : M.compile.step input ⟨some (q, .sweep false), inPos, w, W, out⟩ =
                some ⟨some (q, .rewind 0), inPos,
                  writeWork TrackCell.blank w W TrackCell.blank, W - 1, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hAct W, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
                TapeMove.applyClamped, TapeMove.apply]
            obtain ⟨tr, wr, hinvr, hrunr⟩ := compile_rewind M input hWS (br := 0) (W - 1)
              (by have := hinv.posW; omega) _ hinvB
            have hbr : instrBranch q (M.prog q) 0 = next := by simp [hp, instrBranch]
            rw [hbr] at hrunr
            exact ⟨tr + 1, wr, hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by omega) (by omega)) hstepW hrunr⟩
        | succ d ih =>
            intro hd w hlen hStart hAct hZero hOther hSrc hVal
            have hj : W - (d + 1) < W := by omega
            set j := W - (d + 1)
            set bit := (readWork TrackCell.blank w j).bits src
            set w1 := writeWork TrackCell.blank w j ((readWork TrackCell.blank w j).setBit dst bit)
            have ⟨hlen1, hStart1, hAct1, hZero1⟩ :=
              setBit_preserves_struct hlen hj hStart hAct hZero dst bit
            have hstep1 : M.compile.step input ⟨some (q, .sweep false), inPos, w, j, out⟩ =
                some ⟨some (q, .sweep false), inPos, w1, W - d, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hAct j, hj, decide_true, ↓reduceIte, TapeMove.applyClamped, TapeMove.apply]
              have : j + 1 = W - d := by omega
              rw [this]
            have hOther1 : ∀ r', r' ≠ dst → evalTrack w1 r' W = regs r' := fun r' hne => by
              rw [evalTrack_writeWork_other w hne]; exact hOther r' hne
            have hSrc1 : ∀ i, W - d ≤ i → i < W →
                (readWork TrackCell.blank w1 i).bits src = (readWork TrackCell.blank w0 i).bits src := by
              intro i hi1 hi2
              rw [readWork_writeWork_ne TrackCell.blank w (by omega)]
              exact hSrc i (by omega) hi2
            have hVal1 : evalTrack w1 dst (W - d) = evalTrack w0 src (W - d) := by
              have : W - d = j + 1 := by omega
              rw [this, evalTrack, evalTrack, evalTrack_writeWork_of_le w dst le_rfl, hVal,
                readWork_writeWork_self]
              simp only [TrackCell.setBit, Function.update_self, bit]
              rw [hSrc j le_rfl hj]
            obtain ⟨tr, wr, hinvr, hrunr⟩ := ih (by omega) w1 hlen1 hStart1 hAct1 hZero1 hOther1 hSrc1 hVal1
            exact ⟨tr + 1, wr, hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by omega) (by omega)) hstep1 hrunr⟩
      obtain ⟨ts, ws, hinvs, hruns⟩ := hsweep W le_rfl w0 hinv0.lenLe hinv0.isStartEq
        hinv0.activeEq hinv0.bitsZeroGe (fun r' _ => hinv0.valEq r') (fun _ _ _ => rfl)
        (by simp [evalTrack])
      rw [Nat.sub_self] at hruns
      exact ⟨1 + ts, W, ws, hWS, hinvs, hrun0.trans hruns⟩
  | @inc q inPos regs out r next hp _ hb' =>
      have hrun0 := enterMicro (.sweep true) (by
        simp [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
          TapeMove.applyClamped, TapeMove.apply, w0])
      have hsweep : ∀ d, d ≤ W → ∀ (carry : Bool) (w : List (TrackCell K)),
          w.length ≤ W + 1 →
          (∀ i, (readWork TrackCell.blank w i).isStart = decide (i = 0)) →
          (∀ i, (readWork TrackCell.blank w i).active = decide (i < W)) →
          (∀ i, W ≤ i → ∀ r', (readWork TrackCell.blank w i).bits r' = false) →
          (∀ r', r' ≠ r → evalTrack w r' W = regs r') →
          (∀ i, W - d ≤ i → i < W →
            (readWork TrackCell.blank w i).bits r = (readWork TrackCell.blank w0 i).bits r) →
          evalTrack w r (W - d) + carry.toNat * 2 ^ (W - d) = evalTrack w0 r (W - d) + 1 →
          ∃ t W' w', W' ≤ S ∧ TapeInv W' (Function.update regs r (regs r + 1)) w' ∧
            M.compile.RunSpace input (S + 1) t
              ⟨some (q, .sweep carry), inPos, w, W - d, out⟩
              ⟨some (next, .exec), inPos, w', 0, out⟩ := by
        intro d
        induction d with
        | zero =>
            intro _ carry w hlen hStart hAct hZero hOther _ hVal
            simp only [Nat.sub_zero] at hVal ⊢
            rw [hinv0.valEq r] at hVal
            cases carry with
            | false =>
                simp only [Bool.toNat_false, zero_mul, add_zero] at hVal
                have hinvW : TapeInv W (Function.update regs r (regs r + 1)) w :=
                  { posW := hinv.posW, lenLe := hlen, isStartEq := hStart, activeEq := hAct
                    bitsZeroGe := hZero
                    valEq := fun r' => by
                      by_cases hr : r' = r
                      · subst hr; simp [hVal]
                      · simp [Function.update_of_ne hr, hOther r' hr] }
                have hinvB := writeBlank_at_W hinvW
                have hstepW : M.compile.step input ⟨some (q, .sweep false), inPos, w, W, out⟩ =
                    some ⟨some (q, .rewind 0), inPos,
                      writeWork TrackCell.blank w W TrackCell.blank, W - 1, out⟩ := by
                  simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                    hAct W, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
                    TapeMove.applyClamped, TapeMove.apply]
                obtain ⟨tr, wr, hinvr, hrunr⟩ := compile_rewind M input hWS (br := 0) (W - 1)
                  (by have := hinv.posW; omega) _ hinvB
                have hbr : instrBranch q (M.prog q) 0 = next := by simp [hp, instrBranch]
                rw [hbr] at hrunr
                exact ⟨tr + 1, W, wr, hWS, hinvr, LogSpaceTransducer.RunSpace.step
                  (compile_workSpace_le M (by omega) (by omega)) hstepW hrunr⟩
            | true =>
                simp only [Bool.toNat_true, one_mul] at hVal
                have hWltS : W < S := by
                  by_contra hge
                  have hle : 2 ^ S ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) (by omega)
                  omega
                have hW1leS : W + 1 ≤ S := by omega
                have hinvW : TapeInv W (Function.update regs r (evalTrack w r W)) w :=
                  { posW := hinv.posW, lenLe := hlen, isStartEq := hStart, activeEq := hAct
                    bitsZeroGe := hZero
                    valEq := fun r' => by
                      by_cases hr : r' = r
                      · subst hr; simp
                      · simp [Function.update_of_ne hr, hOther r' hr] }
                have hinvExt := writeSingleton_at_W hinvW r
                have hregsEq : Function.update (Function.update regs r (evalTrack w r W)) r
                    ((Function.update regs r (evalTrack w r W)) r + 2 ^ W) =
                    Function.update regs r (regs r + 1) := by
                  funext r'
                  by_cases hr : r' = r
                  · subst hr; simp [hVal]
                  · simp [Function.update_of_ne hr]
                rw [hregsEq] at hinvExt
                have hstepW : M.compile.step input ⟨some (q, .sweep true), inPos, w, W, out⟩ =
                    some ⟨some (q, .rewind 0), inPos,
                      writeWork TrackCell.blank w W (TrackCell.singleton r), W - 1, out⟩ := by
                  simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                    hAct W, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
                    TapeMove.applyClamped, TapeMove.apply]
                obtain ⟨tr, wr, hinvr, hrunr⟩ := compile_rewind M input hW1leS (br := 0) (W - 1)
                  (by have := hinv.posW; omega) _ hinvExt
                have hbr : instrBranch q (M.prog q) 0 = next := by simp [hp, instrBranch]
                rw [hbr] at hrunr
                exact ⟨tr + 1, W + 1, wr, hW1leS, hinvr, LogSpaceTransducer.RunSpace.step
                  (compile_workSpace_le M (by omega) (by omega)) hstepW hrunr⟩
        | succ d ih =>
            intro hd carry w hlen hStart hAct hZero hOther hOrig hVal
            have hj : W - (d + 1) < W := by omega
            set j := W - (d + 1)
            set b := (readWork TrackCell.blank w j).bits r
            set w1 := writeWork TrackCell.blank w j ((readWork TrackCell.blank w j).setBit r (b ^^ carry))
            have ⟨hlen1, hStart1, hAct1, hZero1⟩ :=
              setBit_preserves_struct hlen hj hStart hAct hZero r (b ^^ carry)
            have hstep1 : M.compile.step input ⟨some (q, .sweep carry), inPos, w, j, out⟩ =
                some ⟨some (q, .sweep (b && carry)), inPos, w1, W - d, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hAct j, hj, decide_true, ↓reduceIte, TapeMove.applyClamped, TapeMove.apply]
              have : j + 1 = W - d := by omega
              rw [this]
            have hOther1 : ∀ r', r' ≠ r → evalTrack w1 r' W = regs r' := fun r' hne => by
              rw [evalTrack_writeWork_other w hne]; exact hOther r' hne
            have hOrig1 : ∀ i, W - d ≤ i → i < W →
                (readWork TrackCell.blank w1 i).bits r = (readWork TrackCell.blank w0 i).bits r := by
              intro i hi1 hi2
              rw [readWork_writeWork_ne TrackCell.blank w (by omega)]
              exact hOrig i (by omega) hi2
            have hVal1 : evalTrack w1 r (W - d) + (b && carry).toNat * 2 ^ (W - d) =
                evalTrack w0 r (W - d) + 1 := by
              have hjd : W - d = j + 1 := by omega
              rw [hjd, evalTrack, evalTrack, evalTrack_writeWork_of_le w r le_rfl,
                readWork_writeWork_self]
              simp only [TrackCell.setBit, Function.update_self, pow_succ']
              have hb0 : (readWork TrackCell.blank w0 j).bits r = b := (hOrig j le_rfl hj).symm
              rw [hb0]
              have hbit : (b ^^ carry).toNat + 2 * (b && carry).toNat = b.toNat + carry.toNat := by
                cases b <;> cases carry <;> decide
              have hbit2 : ((b ^^ carry).toNat + 2 * (b && carry).toNat) * 2 ^ j =
                  (b.toNat + carry.toNat) * 2 ^ j := congrArg (· * 2 ^ j) hbit
              change evalTrack w r j + (b ^^ carry).toNat * 2 ^ j + (b && carry).toNat * (2 * 2 ^ j) =
                evalTrack w0 r j + b.toNat * 2 ^ j + 1
              linarith
            obtain ⟨tr, W', wr, hW', hinvr, hrunr⟩ :=
              ih (by omega) (b && carry) w1 hlen1 hStart1 hAct1 hZero1 hOther1 hOrig1 hVal1
            exact ⟨tr + 1, W', wr, hW', hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by omega) (by omega)) hstep1 hrunr⟩
      obtain ⟨ts, W', ws, hW', hinvs, hruns⟩ := hsweep W le_rfl true w0 hinv0.lenLe hinv0.isStartEq
        hinv0.activeEq hinv0.bitsZeroGe (fun r' _ => hinv0.valEq r') (fun _ _ _ => rfl)
        (by simp [evalTrack])
      rw [Nat.sub_self] at hruns
      exact ⟨1 + ts, W', ws, hW', hinvs, hrun0.trans hruns⟩
  | @decPos q inPos regs out r next hp _ hpos =>
      have hrun0 := enterMicro (.sweep true) (by
        simp [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
          TapeMove.applyClamped, TapeMove.apply, w0])
      have hsweep : ∀ d, d ≤ W → ∀ (borrow : Bool) (w : List (TrackCell K)),
          w.length ≤ W + 1 →
          (∀ i, (readWork TrackCell.blank w i).isStart = decide (i = 0)) →
          (∀ i, (readWork TrackCell.blank w i).active = decide (i < W)) →
          (∀ i, W ≤ i → ∀ r', (readWork TrackCell.blank w i).bits r' = false) →
          (∀ r', r' ≠ r → evalTrack w r' W = regs r') →
          (∀ i, W - d ≤ i → i < W →
            (readWork TrackCell.blank w i).bits r = (readWork TrackCell.blank w0 i).bits r) →
          evalTrack w r (W - d) + 1 = evalTrack w0 r (W - d) + borrow.toNat * 2 ^ (W - d) →
          ∃ t w', TapeInv W (Function.update regs r (regs r - 1)) w' ∧
            M.compile.RunSpace input (S + 1) t
              ⟨some (q, .sweep borrow), inPos, w, W - d, out⟩
              ⟨some (next, .exec), inPos, w', 0, out⟩ := by
        intro d
        induction d with
        | zero =>
            intro _ borrow w hlen hStart hAct hZero hOther _ hVal
            simp only [Nat.sub_zero] at hVal ⊢
            rw [hinv0.valEq r] at hVal
            have hborrowFalse : borrow = false := by
              cases borrow with
              | false => rfl
              | true =>
                  have hlt := evalTrack_lt w r W
                  simp only [Bool.toNat_true, one_mul] at hVal
                  omega
            subst hborrowFalse
            simp only [Bool.toNat_false, zero_mul, add_zero] at hVal
            have hinvW : TapeInv W (Function.update regs r (regs r - 1)) w :=
              { posW := hinv.posW, lenLe := hlen, isStartEq := hStart, activeEq := hAct
                bitsZeroGe := hZero
                valEq := fun r' => by
                  by_cases hr : r' = r
                  · subst hr; simp; omega
                  · simp [Function.update_of_ne hr, hOther r' hr] }
            have hinvB := writeBlank_at_W hinvW
            have hstepW : M.compile.step input ⟨some (q, .sweep false), inPos, w, W, out⟩ =
                some ⟨some (q, .rewind 0), inPos,
                  writeWork TrackCell.blank w W TrackCell.blank, W - 1, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hAct W, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
                TapeMove.applyClamped, TapeMove.apply]
            obtain ⟨tr, wr, hinvr, hrunr⟩ := compile_rewind M input hWS (br := 0) (W - 1)
              (by have := hinv.posW; omega) _ hinvB
            have hbr : instrBranch q (M.prog q) 0 = next := by simp [hp, instrBranch]
            rw [hbr] at hrunr
            exact ⟨tr + 1, wr, hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by omega) (by omega)) hstepW hrunr⟩
        | succ d ih =>
            intro hd borrow w hlen hStart hAct hZero hOther hOrig hVal
            have hj : W - (d + 1) < W := by omega
            set j := W - (d + 1)
            set b := (readWork TrackCell.blank w j).bits r
            set w1 := writeWork TrackCell.blank w j ((readWork TrackCell.blank w j).setBit r (b ^^ borrow))
            have ⟨hlen1, hStart1, hAct1, hZero1⟩ :=
              setBit_preserves_struct hlen hj hStart hAct hZero r (b ^^ borrow)
            have hstep1 : M.compile.step input ⟨some (q, .sweep borrow), inPos, w, j, out⟩ =
                some ⟨some (q, .sweep (!b && borrow)), inPos, w1, W - d, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hAct j, hj, decide_true, ↓reduceIte, TapeMove.applyClamped, TapeMove.apply]
              have : j + 1 = W - d := by omega
              rw [this]
            have hOther1 : ∀ r', r' ≠ r → evalTrack w1 r' W = regs r' := fun r' hne => by
              rw [evalTrack_writeWork_other w hne]; exact hOther r' hne
            have hOrig1 : ∀ i, W - d ≤ i → i < W →
                (readWork TrackCell.blank w1 i).bits r = (readWork TrackCell.blank w0 i).bits r := by
              intro i hi1 hi2
              rw [readWork_writeWork_ne TrackCell.blank w (by omega)]
              exact hOrig i (by omega) hi2
            have hVal1 : evalTrack w1 r (W - d) + 1 =
                evalTrack w0 r (W - d) + (!b && borrow).toNat * 2 ^ (W - d) := by
              have hjd : W - d = j + 1 := by omega
              rw [hjd, evalTrack, evalTrack, evalTrack_writeWork_of_le w r le_rfl,
                readWork_writeWork_self]
              simp only [TrackCell.setBit, Function.update_self, pow_succ']
              have hb0 : (readWork TrackCell.blank w0 j).bits r = b := (hOrig j le_rfl hj).symm
              rw [hb0]
              have hbit : (b ^^ borrow).toNat + borrow.toNat = b.toNat + 2 * (!b && borrow).toNat := by
                cases b <;> cases borrow <;> decide
              have hbit2 : ((b ^^ borrow).toNat + borrow.toNat) * 2 ^ j =
                  (b.toNat + 2 * (!b && borrow).toNat) * 2 ^ j := congrArg (· * 2 ^ j) hbit
              change evalTrack w r j + (b ^^ borrow).toNat * 2 ^ j + 1 =
                evalTrack w0 r j + b.toNat * 2 ^ j + (!b && borrow).toNat * (2 * 2 ^ j)
              linarith
            obtain ⟨tr, wr, hinvr, hrunr⟩ :=
              ih (by omega) (!b && borrow) w1 hlen1 hStart1 hAct1 hZero1 hOther1 hOrig1 hVal1
            exact ⟨tr + 1, wr, hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by omega) (by omega)) hstep1 hrunr⟩
      obtain ⟨ts, ws, hinvs, hruns⟩ := hsweep W le_rfl true w0 hinv0.lenLe hinv0.isStartEq
        hinv0.activeEq hinv0.bitsZeroGe (fun r' _ => hinv0.valEq r') (fun _ _ _ => rfl)
        (by simp [evalTrack])
      rw [Nat.sub_self] at hruns
      exact ⟨1 + ts, W, ws, hWS, hinvs, hrun0.trans hruns⟩
  | @isZero q inPos regs out r onZero onPos hp _ =>
      have hrun0 := enterMicro (.sweep false) (by
        simp [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
          TapeMove.applyClamped, TapeMove.apply, w0])
      have hsweep : ∀ d, d ≤ W → ∀ (found : Bool) (w : List (TrackCell K)),
          TapeInv W regs w →
          found = decide (0 < evalTrack w r (W - d)) →
          ∃ t w', TapeInv W regs w' ∧
            M.compile.RunSpace input (S + 1) t
              ⟨some (q, .sweep found), inPos, w, W - d, out⟩
              ⟨some (if regs r = 0 then onZero else onPos, .exec), inPos, w', 0, out⟩ := by
        intro d
        induction d with
        | zero =>
            intro _ found w hinvW hFound
            simp only [Nat.sub_zero, hinvW.valEq r] at hFound ⊢
            have hinvB := writeBlank_at_W hinvW
            set br : Fin 3 := if found then 1 else 0
            have hstepW : M.compile.step input ⟨some (q, .sweep found), inPos, w, W, out⟩ =
                some ⟨some (q, .rewind br), inPos,
                  writeWork TrackCell.blank w W TrackCell.blank, W - 1, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hinvW.activeEq W, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
                TapeMove.applyClamped, TapeMove.apply, br]
            obtain ⟨tr, wr, hinvr, hrunr⟩ := compile_rewind M input hWS (br := br) (W - 1)
              (by have := hinv.posW; omega) _ hinvB
            have hbr : instrBranch q (M.prog q) br = if regs r = 0 then onZero else onPos := by
              simp only [hp, instrBranch, br, hFound]
              by_cases hz : regs r = 0 <;> simp [hz]
            rw [hbr] at hrunr
            exact ⟨tr + 1, wr, hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by have := hinvW.lenLe; omega) (by omega)) hstepW hrunr⟩
        | succ d ih =>
            intro hd found w hinvW hFound
            have hj : W - (d + 1) < W := by omega
            set j := W - (d + 1)
            set b := (readWork TrackCell.blank w j).bits r
            set w1 := writeWork TrackCell.blank w j (readWork TrackCell.blank w j)
            have hinv1 : TapeInv W regs w1 := tapeInv_writeSelf hinvW (by omega)
            have hstep1 : M.compile.step input ⟨some (q, .sweep found), inPos, w, j, out⟩ =
                some ⟨some (q, .sweep (found || b)), inPos, w1, W - d, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hinvW.activeEq j, hj, decide_true, ↓reduceIte, TapeMove.applyClamped, TapeMove.apply]
              have : j + 1 = W - d := by omega
              rw [this]
            have hFound1 : (found || b) = decide (0 < evalTrack w1 r (W - d)) := by
              have hjd : W - d = j + 1 := by omega
              have hev : evalTrack w1 r j = evalTrack w r j :=
                evalTrack_congr (fun i _ => by rw [readWork_writeWork_self_read])
              rw [hjd, evalTrack, hev, readWork_writeWork_self_read, hFound]
              have h2pos : 0 < 2 ^ j := Nat.two_pow_pos j
              change (decide (0 < evalTrack w r j) || b) = decide (0 < evalTrack w r j + b.toNat * 2 ^ j)
              cases hb : b with
              | false => simp
              | true => simp [h2pos]
            obtain ⟨tr, wr, hinvr, hrunr⟩ := ih (by omega) (found || b) w1 hinv1 hFound1
            exact ⟨tr + 1, wr, hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by have := hinvW.lenLe; omega) (by omega)) hstep1 hrunr⟩
      obtain ⟨ts, ws, hinvs, hruns⟩ := hsweep W le_rfl false w0 hinv0 (by simp [evalTrack])
      rw [Nat.sub_self] at hruns
      exact ⟨1 + ts, W, ws, hWS, hinvs, hrun0.trans hruns⟩
  | @shiftRight q inPos regs out r onEven onOdd hp _ =>
      set parity := (readWork TrackCell.blank work 0).bits r
      have hrun0 : M.compile.RunSpace input (S + 1) 1
          ⟨some (q, .exec), inPos, work, 0, out⟩
          ⟨some (q, .seekEnd parity), inPos, w0, 1, out⟩ :=
        LogSpaceTransducer.RunSpace.single
          (compile_workSpace_le M (by have := hinv.lenLe; omega) (by omega))
          (compile_workSpace_le M (by have := hinv0.lenLe; omega) (by omega))
          (by simp [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                TapeMove.applyClamped, TapeMove.apply, w0, parity])
      -- Phase 1: seekEnd from pos = 1 to W
      have hseek : ∀ d, d ≤ W → ∀ w, TapeInv W regs w →
          ∃ t w', TapeInv W regs w' ∧
            (∀ i, (readWork TrackCell.blank w' i).bits r = (readWork TrackCell.blank w i).bits r) ∧
            M.compile.RunSpace input (S + 1) t
              ⟨some (q, .seekEnd parity), inPos, w, W - d, out⟩
              ⟨some (q, .sweepSR parity false), inPos, w', W - 1, out⟩ := by
        intro d
        induction d with
        | zero =>
            intro _ w hinvW
            simp only [Nat.sub_zero]
            have hinvB := writeBlank_at_W hinvW
            have hstepW : M.compile.step input ⟨some (q, .seekEnd parity), inPos, w, W, out⟩ =
                some ⟨some (q, .sweepSR parity false), inPos,
                  writeWork TrackCell.blank w W TrackCell.blank, W - 1, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta,
                hinvW.activeEq W, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
                TapeMove.applyClamped, TapeMove.apply]
            refine ⟨1, writeWork TrackCell.blank w W TrackCell.blank, hinvB, fun i => ?_,
              LogSpaceTransducer.RunSpace.single
                (compile_workSpace_le M (by have := hinvW.lenLe; omega) (by omega))
                (compile_workSpace_le M (by have := hinvB.lenLe; omega) (by omega)) hstepW⟩
            by_cases hi : i = W
            · rw [hi, readWork_writeWork_self]; exact (hinvW.bitsZeroGe W le_rfl r).symm
            · rw [readWork_writeWork_ne TrackCell.blank w hi]
        | succ d ih =>
            intro hd w hinvW
            have hj : W - (d + 1) < W := by omega
            set j := W - (d + 1)
            set w1 := writeWork TrackCell.blank w j (readWork TrackCell.blank w j)
            have hinv1 : TapeInv W regs w1 := tapeInv_writeSelf hinvW (by omega)
            have hstep1 : M.compile.step input ⟨some (q, .seekEnd parity), inPos, w, j, out⟩ =
                some ⟨some (q, .seekEnd parity), inPos, w1, W - d, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta,
                hinvW.activeEq j, hj, decide_true, ↓reduceIte, TapeMove.applyClamped, TapeMove.apply]
              have : j + 1 = W - d := by omega
              rw [this]
            obtain ⟨tr, wr, hinvr, hbitsr, hrunr⟩ := ih (by omega) w1 hinv1
            refine ⟨tr + 1, wr, hinvr, fun i => ?_, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by have := hinvW.lenLe; omega) (by omega)) hstep1 hrunr⟩
            rw [hbitsr i, readWork_writeWork_self_read]
      obtain ⟨t1, w1, hinv1, hbits1, hrun1⟩ := hseek (W - 1) (Nat.sub_le W 1) w0 hinv0
      have hWsub : W - (W - 1) = 1 := by have := hinv.posW; omega
      rw [hWsub] at hrun1
      -- Phase 2: sweepSR from pos = W - 1 down to 0
      have hsweepSR : ∀ pos, pos < W → ∀ (carry : Bool) (w : List (TrackCell K)),
          w.length ≤ W + 1 →
          (∀ i, (readWork TrackCell.blank w i).isStart = decide (i = 0)) →
          (∀ i, (readWork TrackCell.blank w i).active = decide (i < W)) →
          (∀ i, W ≤ i → ∀ r', (readWork TrackCell.blank w i).bits r' = false) →
          (∀ r', r' ≠ r → evalTrack w r' W = regs r') →
          (∀ i, i ≤ pos → (readWork TrackCell.blank w i).bits r = (readWork TrackCell.blank w0 i).bits r) →
          (∀ i, pos < i → i < W →
            (readWork TrackCell.blank w i).bits r = (readWork TrackCell.blank w0 (i + 1)).bits r) →
          carry = (readWork TrackCell.blank w0 (pos + 1)).bits r →
          ∃ t w', TapeInv W (Function.update regs r (regs r / 2)) w' ∧
            M.compile.RunSpace input (S + 1) t
              ⟨some (q, .sweepSR parity carry), inPos, w, pos, out⟩
              ⟨some (if parity then onOdd else onEven, .exec), inPos, w', 0, out⟩ := by
        intro pos
        induction pos with
        | zero =>
            intro hpos carry w hlen hStart hAct hZero hOther hLo hHi hCarry
            set wf := writeWork TrackCell.blank w 0 ((readWork TrackCell.blank w 0).setBit r carry)
            have ⟨hlenf, hStartf, hActf, hZerof⟩ :=
              setBit_preserves_struct hlen hpos hStart hAct hZero r carry
            have hOtherf : ∀ r', r' ≠ r → evalTrack wf r' W = regs r' := fun r' hne => by
              rw [evalTrack_writeWork_other w hne]; exact hOther r' hne
            have hAllBits : ∀ i, i < W →
                (readWork TrackCell.blank wf i).bits r = (readWork TrackCell.blank w0 (i + 1)).bits r := by
              intro i hi
              cases i with
              | zero =>
                  rw [readWork_writeWork_self]; simp [TrackCell.setBit, hCarry]
              | succ i =>
                  rw [readWork_writeWork_ne TrackCell.blank w (by omega)]
                  exact hHi (i + 1) (by omega) hi
            have hDiv : ∀ k, k ≤ W →
                2 * evalTrack wf r k + ((readWork TrackCell.blank w0 0).bits r).toNat =
                  evalTrack w0 r k + ((readWork TrackCell.blank w0 k).bits r).toNat * 2 ^ k := by
              intro k
              induction k with
              | zero => intro _; simp [evalTrack]
              | succ k ihk =>
                  intro hk
                  simp only [evalTrack, pow_succ']
                  rw [hAllBits k (by omega)]
                  have := ihk (by omega)
                  nlinarith
            have hValR : evalTrack wf r W = regs r / 2 := by
              have hEq := hDiv W le_rfl
              rw [hinv0.valEq r, hinv0.bitsZeroGe W le_rfl r] at hEq
              simp only [Bool.toNat_false, zero_mul, add_zero] at hEq
              cases hb0 : (readWork TrackCell.blank w0 0).bits r <;> simp [hb0] at hEq <;> omega
            have hinvf : TapeInv W (Function.update regs r (regs r / 2)) wf :=
              { posW := hinv.posW, lenLe := hlenf, isStartEq := hStartf, activeEq := hActf
                bitsZeroGe := hZerof
                valEq := fun r' => by
                  by_cases hr : r' = r
                  · subst hr; simp [hValR]
                  · simp [Function.update_of_ne hr, hOtherf r' hr] }
            have hstepf : M.compile.step input ⟨some (q, .sweepSR parity carry), inPos, w, 0, out⟩ =
                some ⟨some (if parity then onOdd else onEven, .exec), inPos, wf, 0, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hStart 0, decide_true, ↓reduceIte, TapeMove.applyClamped, TapeMove.apply]
              rfl
            exact ⟨1, wf, hinvf, LogSpaceTransducer.RunSpace.single
              (compile_workSpace_le M (by omega) (by omega))
              (compile_workSpace_le M (by exact le_trans hlenf (by omega)) (by omega)) hstepf⟩
        | succ pos ih =>
            intro hpos carry w hlen hStart hAct hZero hOther hLo hHi hCarry
            set old := (readWork TrackCell.blank w (pos + 1)).bits r
            set w' := writeWork TrackCell.blank w (pos + 1) ((readWork TrackCell.blank w (pos + 1)).setBit r carry)
            have ⟨hlen', hStart', hAct', hZero'⟩ :=
              setBit_preserves_struct hlen hpos hStart hAct hZero r carry
            have hstep' : M.compile.step input ⟨some (q, .sweepSR parity carry), inPos, w, pos + 1, out⟩ =
                some ⟨some (q, .sweepSR parity old), inPos, w', pos, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hStart (pos + 1), Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
                Bool.false_eq_true, ↓reduceIte, TapeMove.applyClamped, TapeMove.apply,
                Nat.add_sub_cancel]
              rfl
            have hOther' : ∀ r', r' ≠ r → evalTrack w' r' W = regs r' := fun r' hne => by
              rw [evalTrack_writeWork_other w hne]; exact hOther r' hne
            have hLo' : ∀ i, i ≤ pos →
                (readWork TrackCell.blank w' i).bits r = (readWork TrackCell.blank w0 i).bits r := by
              intro i hi
              rw [readWork_writeWork_ne TrackCell.blank w (by omega)]
              exact hLo i (by omega)
            have hHi' : ∀ i, pos < i → i < W →
                (readWork TrackCell.blank w' i).bits r = (readWork TrackCell.blank w0 (i + 1)).bits r := by
              intro i hi1 hi2
              by_cases heq : i = pos + 1
              · subst heq; rw [readWork_writeWork_self]; simp [TrackCell.setBit, hCarry]
              · rw [readWork_writeWork_ne TrackCell.blank w heq]
                exact hHi i (by omega) hi2
            have hCarry' : old = (readWork TrackCell.blank w0 (pos + 1)).bits r :=
              hLo (pos + 1) le_rfl
            obtain ⟨tr, wr, hinvr, hrunr⟩ :=
              ih (by omega) old w' hlen' hStart' hAct' hZero' hOther' hLo' hHi' hCarry'
            exact ⟨tr + 1, wr, hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by omega) (by omega)) hstep' hrunr⟩
      obtain ⟨t2, w2, hinv2, hrun2⟩ := hsweepSR (W - 1) (by have := hinv.posW; omega) false w1
        hinv1.lenLe hinv1.isStartEq hinv1.activeEq hinv1.bitsZeroGe
        (fun r' _ => hinv1.valEq r')
        (fun i _ => hbits1 i)
        (fun i hi1 hi2 => by omega)
        (by
          have hW : W - 1 + 1 = W := by have := hinv.posW; omega
          rw [hW, hinv0.bitsZeroGe W le_rfl r])
      have hParityEq : (if parity then onOdd else onEven) = (if regs r % 2 = 0 then onEven else onOdd) := by
        have hEv : ∀ k, 1 ≤ k → evalTrack work r k % 2 = ((readWork TrackCell.blank work 0).bits r).toNat := by
          intro k
          induction k with
          | zero => intro hk; omega
          | succ k ihk =>
              intro _
              cases k with
              | zero =>
                  simp only [evalTrack, zero_add, pow_zero, mul_one]
                  cases (readWork TrackCell.blank work 0).bits r <;> decide
              | succ k =>
                  simp only [evalTrack, pow_succ']
                  have h2 : ((readWork TrackCell.blank work (k + 1)).bits r).toNat * (2 * 2 ^ k) =
                      2 * (((readWork TrackCell.blank work (k + 1)).bits r).toNat * 2 ^ k) := by ring
                  rw [h2, Nat.add_mul_mod_self_left]
                  exact ihk (by omega)
        have hmod := hEv W hinv.posW
        rw [hinv.valEq r] at hmod
        cases hp0 : (readWork TrackCell.blank work 0).bits r with
        | false => simp [parity, hp0] at hmod ⊢; omega
        | true => simp [parity, hp0] at hmod ⊢; omega
      rw [hParityEq] at hrun2
      exact ⟨1 + t1 + t2, W, w2, hWS, hinv2, (hrun0.trans hrun1).trans hrun2⟩
  | @shiftLeftAdd q inPos regs out r bit next hp _ hb' =>
      have hrun0 := enterMicro (.sweep bit) (by
        simp [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
          TapeMove.applyClamped, TapeMove.apply, w0])
      have hsweep : ∀ d, d ≤ W → ∀ (carry : Bool) (w : List (TrackCell K)),
          w.length ≤ W + 1 →
          (∀ i, (readWork TrackCell.blank w i).isStart = decide (i = 0)) →
          (∀ i, (readWork TrackCell.blank w i).active = decide (i < W)) →
          (∀ i, W ≤ i → ∀ r', (readWork TrackCell.blank w i).bits r' = false) →
          (∀ r', r' ≠ r → evalTrack w r' W = regs r') →
          (∀ i, W - d ≤ i → i < W →
            (readWork TrackCell.blank w i).bits r = (readWork TrackCell.blank w0 i).bits r) →
          evalTrack w r (W - d) + carry.toNat * 2 ^ (W - d) = 2 * evalTrack w0 r (W - d) + bit.toNat →
          ∃ t W' w', W' ≤ S ∧ TapeInv W' (Function.update regs r (2 * regs r + bit.toNat)) w' ∧
            M.compile.RunSpace input (S + 1) t
              ⟨some (q, .sweep carry), inPos, w, W - d, out⟩
              ⟨some (next, .exec), inPos, w', 0, out⟩ := by
        intro d
        induction d with
        | zero =>
            intro _ carry w hlen hStart hAct hZero hOther _ hVal
            simp only [Nat.sub_zero] at hVal ⊢
            rw [hinv0.valEq r] at hVal
            cases carry with
            | false =>
                simp only [Bool.toNat_false, zero_mul, add_zero] at hVal
                have hinvW : TapeInv W (Function.update regs r (2 * regs r + bit.toNat)) w :=
                  { posW := hinv.posW, lenLe := hlen, isStartEq := hStart, activeEq := hAct
                    bitsZeroGe := hZero
                    valEq := fun r' => by
                      by_cases hr : r' = r
                      · subst hr; simp [hVal]
                      · simp [Function.update_of_ne hr, hOther r' hr] }
                have hinvB := writeBlank_at_W hinvW
                have hstepW : M.compile.step input ⟨some (q, .sweep false), inPos, w, W, out⟩ =
                    some ⟨some (q, .rewind 0), inPos,
                      writeWork TrackCell.blank w W TrackCell.blank, W - 1, out⟩ := by
                  simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                    hAct W, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
                    TapeMove.applyClamped, TapeMove.apply]
                obtain ⟨tr, wr, hinvr, hrunr⟩ := compile_rewind M input hWS (br := 0) (W - 1)
                  (by have := hinv.posW; omega) _ hinvB
                have hbr : instrBranch q (M.prog q) 0 = next := by simp [hp, instrBranch]
                rw [hbr] at hrunr
                exact ⟨tr + 1, W, wr, hWS, hinvr, LogSpaceTransducer.RunSpace.step
                  (compile_workSpace_le M (by omega) (by omega)) hstepW hrunr⟩
            | true =>
                simp only [Bool.toNat_true, one_mul] at hVal
                have hWltS : W < S := by
                  by_contra hge
                  have hle : 2 ^ S ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) (by omega)
                  omega
                have hW1leS : W + 1 ≤ S := by omega
                have hinvW : TapeInv W (Function.update regs r (evalTrack w r W)) w :=
                  { posW := hinv.posW, lenLe := hlen, isStartEq := hStart, activeEq := hAct
                    bitsZeroGe := hZero
                    valEq := fun r' => by
                      by_cases hr : r' = r
                      · subst hr; simp
                      · simp [Function.update_of_ne hr, hOther r' hr] }
                have hinvExt := writeSingleton_at_W hinvW r
                have hregsEq : Function.update (Function.update regs r (evalTrack w r W)) r
                    ((Function.update regs r (evalTrack w r W)) r + 2 ^ W) =
                    Function.update regs r (2 * regs r + bit.toNat) := by
                  funext r'
                  by_cases hr : r' = r
                  · subst hr; simp [hVal]
                  · simp [Function.update_of_ne hr]
                rw [hregsEq] at hinvExt
                have hstepW : M.compile.step input ⟨some (q, .sweep true), inPos, w, W, out⟩ =
                    some ⟨some (q, .rewind 0), inPos,
                      writeWork TrackCell.blank w W (TrackCell.singleton r), W - 1, out⟩ := by
                  simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                    hAct W, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
                    TapeMove.applyClamped, TapeMove.apply]
                obtain ⟨tr, wr, hinvr, hrunr⟩ := compile_rewind M input hW1leS (br := 0) (W - 1)
                  (by have := hinv.posW; omega) _ hinvExt
                have hbr : instrBranch q (M.prog q) 0 = next := by simp [hp, instrBranch]
                rw [hbr] at hrunr
                exact ⟨tr + 1, W + 1, wr, hW1leS, hinvr, LogSpaceTransducer.RunSpace.step
                  (compile_workSpace_le M (by omega) (by omega)) hstepW hrunr⟩
        | succ d ih =>
            intro hd carry w hlen hStart hAct hZero hOther hOrig hVal
            have hj : W - (d + 1) < W := by omega
            set j := W - (d + 1)
            set old := (readWork TrackCell.blank w j).bits r
            set w1 := writeWork TrackCell.blank w j ((readWork TrackCell.blank w j).setBit r carry)
            have ⟨hlen1, hStart1, hAct1, hZero1⟩ :=
              setBit_preserves_struct hlen hj hStart hAct hZero r carry
            have hstep1 : M.compile.step input ⟨some (q, .sweep carry), inPos, w, j, out⟩ =
                some ⟨some (q, .sweep old), inPos, w1, W - d, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hAct j, hj, decide_true, ↓reduceIte, TapeMove.applyClamped, TapeMove.apply]
              have : j + 1 = W - d := by omega
              rw [this]
            have hOther1 : ∀ r', r' ≠ r → evalTrack w1 r' W = regs r' := fun r' hne => by
              rw [evalTrack_writeWork_other w hne]; exact hOther r' hne
            have hOrig1 : ∀ i, W - d ≤ i → i < W →
                (readWork TrackCell.blank w1 i).bits r = (readWork TrackCell.blank w0 i).bits r := by
              intro i hi1 hi2
              rw [readWork_writeWork_ne TrackCell.blank w (by omega)]
              exact hOrig i (by omega) hi2
            have hVal1 : evalTrack w1 r (W - d) + old.toNat * 2 ^ (W - d) =
                2 * evalTrack w0 r (W - d) + bit.toNat := by
              have hjd : W - d = j + 1 := by omega
              rw [hjd, evalTrack, evalTrack, evalTrack_writeWork_of_le w r le_rfl,
                readWork_writeWork_self]
              simp only [TrackCell.setBit, Function.update_self, pow_succ']
              have hb0 : (readWork TrackCell.blank w0 j).bits r = old := (hOrig j le_rfl hj).symm
              rw [hb0]
              nlinarith
            obtain ⟨tr, W', wr, hW', hinvr, hrunr⟩ :=
              ih (by omega) old w1 hlen1 hStart1 hAct1 hZero1 hOther1 hOrig1 hVal1
            exact ⟨tr + 1, W', wr, hW', hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by omega) (by omega)) hstep1 hrunr⟩
      obtain ⟨ts, W', ws, hW', hinvs, hruns⟩ := hsweep W le_rfl bit w0 hinv0.lenLe hinv0.isStartEq
        hinv0.activeEq hinv0.bitsZeroGe (fun r' _ => hinv0.valEq r') (fun _ _ _ => rfl)
        (by simp [evalTrack])
      rw [Nat.sub_self] at hruns
      exact ⟨1 + ts, W', ws, hW', hinvs, hrun0.trans hruns⟩
  | @cmp q inPos regs out a b onLt onEq onGt hp _ =>
      have hrun0 := enterMicro (.sweepCmp .eq) (by
        simp [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
          TapeMove.applyClamped, TapeMove.apply, w0])
      have hsweep : ∀ d, d ≤ W → ∀ (ord : Ordering) (w : List (TrackCell K)),
          TapeInv W regs w →
          ord = compare (evalTrack w a (W - d)) (evalTrack w b (W - d)) →
          ∃ t w', TapeInv W regs w' ∧
            M.compile.RunSpace input (S + 1) t
              ⟨some (q, .sweepCmp ord), inPos, w, W - d, out⟩
              ⟨some (match compare (regs a) (regs b) with
                | .lt => onLt | .eq => onEq | .gt => onGt, .exec), inPos, w', 0, out⟩ := by
        intro d
        induction d with
        | zero =>
            intro _ ord w hinvW hOrd
            simp only [Nat.sub_zero, hinvW.valEq a, hinvW.valEq b] at hOrd ⊢
            have hinvB := writeBlank_at_W hinvW
            set br : Fin 3 := match ord with | .lt => 0 | .eq => 1 | .gt => 2
            have hstepW : M.compile.step input ⟨some (q, .sweepCmp ord), inPos, w, W, out⟩ =
                some ⟨some (q, .rewind br), inPos,
                  writeWork TrackCell.blank w W TrackCell.blank, W - 1, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hinvW.activeEq W, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
                TapeMove.applyClamped, TapeMove.apply, br]
              cases ord <;> rfl
            obtain ⟨tr, wr, hinvr, hrunr⟩ := compile_rewind M input hWS (br := br) (W - 1)
              (by have := hinv.posW; omega) _ hinvB
            have hbr : instrBranch q (M.prog q) br =
                match compare (regs a) (regs b) with | .lt => onLt | .eq => onEq | .gt => onGt := by
              rw [← hOrd]
              cases ord <;> simp [hp, instrBranch, br]
            rw [hbr] at hrunr
            exact ⟨tr + 1, wr, hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by have := hinvW.lenLe; omega) (by omega)) hstepW hrunr⟩
        | succ d ih =>
            intro hd ord w hinvW hOrd
            have hj : W - (d + 1) < W := by omega
            set j := W - (d + 1)
            set ba := (readWork TrackCell.blank w j).bits a
            set bb := (readWork TrackCell.blank w j).bits b
            set ord' : Ordering := match ba, bb with | false, true => .lt | true, false => .gt | _, _ => ord
            set w1 := writeWork TrackCell.blank w j (readWork TrackCell.blank w j)
            have hinv1 : TapeInv W regs w1 := tapeInv_writeSelf hinvW (by omega)
            have hstep1 : M.compile.step input ⟨some (q, .sweepCmp ord), inPos, w, j, out⟩ =
                some ⟨some (q, .sweepCmp ord'), inPos, w1, W - d, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hinvW.activeEq j, hj, decide_true, ↓reduceIte, TapeMove.applyClamped, TapeMove.apply,
                ord', ba, bb]
              have : j + 1 = W - d := by omega
              rw [this]
              rfl
            have hOrd1 : ord' = compare (evalTrack w1 a (W - d)) (evalTrack w1 b (W - d)) := by
              have hjd : W - d = j + 1 := by omega
              have heva : evalTrack w1 a j = evalTrack w a j :=
                evalTrack_congr (fun i _ => by rw [readWork_writeWork_self_read])
              have hevb : evalTrack w1 b j = evalTrack w b j :=
                evalTrack_congr (fun i _ => by rw [readWork_writeWork_self_read])
              rw [hjd, evalTrack, evalTrack, heva, hevb, readWork_writeWork_self_read]
              have haLt := evalTrack_lt w a j
              have hbLt := evalTrack_lt w b j
              change ord' = compare (evalTrack w a j + ba.toNat * 2 ^ j) (evalTrack w b j + bb.toNat * 2 ^ j)
              cases hba : ba <;> cases hbb : bb
              · simp [ord', hba, hbb, hOrd]
              · simp only [ord', hba, hbb, Bool.toNat_false, zero_mul, add_zero, Bool.toNat_true, one_mul]
                exact (Nat.compare_eq_lt.mpr (by omega)).symm
              · simp only [ord', hba, hbb, Bool.toNat_false, zero_mul, add_zero, Bool.toNat_true, one_mul]
                exact (Nat.compare_eq_gt.mpr (by omega)).symm
              · simp only [ord', hba, hbb, Bool.toNat_true, one_mul, hOrd]
                by_cases h1 : evalTrack w a j < evalTrack w b j
                · simp [Nat.compare_eq_lt.mpr h1, Nat.compare_eq_lt.mpr (by omega : evalTrack w a j + 2 ^ j < evalTrack w b j + 2 ^ j)]
                · by_cases h2 : evalTrack w a j = evalTrack w b j
                  · simp [h2]
                  · simp [Nat.compare_eq_gt.mpr (by omega : evalTrack w b j < evalTrack w a j),
                      Nat.compare_eq_gt.mpr (by omega : evalTrack w b j + 2 ^ j < evalTrack w a j + 2 ^ j)]
            obtain ⟨tr, wr, hinvr, hrunr⟩ := ih (by omega) ord' w1 hinv1 hOrd1
            exact ⟨tr + 1, wr, hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by have := hinvW.lenLe; omega) (by omega)) hstep1 hrunr⟩
      obtain ⟨ts, ws, hinvs, hruns⟩ := hsweep W le_rfl .eq w0 hinv0 (by simp [evalTrack])
      rw [Nat.sub_self] at hruns
      exact ⟨1 + ts, W, ws, hWS, hinvs, hrun0.trans hruns⟩
  | @add q inPos regs out dst src next hp _ hb' =>
      have hrun0 := enterMicro (.sweep false) (by
        simp [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
          TapeMove.applyClamped, TapeMove.apply, w0])
      have hsweep : ∀ d, d ≤ W → ∀ (carry : Bool) (w : List (TrackCell K)),
          w.length ≤ W + 1 →
          (∀ i, (readWork TrackCell.blank w i).isStart = decide (i = 0)) →
          (∀ i, (readWork TrackCell.blank w i).active = decide (i < W)) →
          (∀ i, W ≤ i → ∀ r', (readWork TrackCell.blank w i).bits r' = false) →
          (∀ r', r' ≠ dst → evalTrack w r' W = regs r') →
          (∀ i, W - d ≤ i → i < W →
            (readWork TrackCell.blank w i).bits dst = (readWork TrackCell.blank w0 i).bits dst ∧
            (readWork TrackCell.blank w i).bits src = (readWork TrackCell.blank w0 i).bits src) →
          evalTrack w dst (W - d) + carry.toNat * 2 ^ (W - d) =
            evalTrack w0 dst (W - d) + evalTrack w0 src (W - d) →
          ∃ t W' w', W' ≤ S ∧ TapeInv W' (Function.update regs dst (regs dst + regs src)) w' ∧
            M.compile.RunSpace input (S + 1) t
              ⟨some (q, .sweep carry), inPos, w, W - d, out⟩
              ⟨some (next, .exec), inPos, w', 0, out⟩ := by
        intro d
        induction d with
        | zero =>
            intro _ carry w hlen hStart hAct hZero hOther _ hVal
            simp only [Nat.sub_zero] at hVal ⊢
            rw [hinv0.valEq dst, hinv0.valEq src] at hVal
            cases carry with
            | false =>
                simp only [Bool.toNat_false, zero_mul, add_zero] at hVal
                have hinvW : TapeInv W (Function.update regs dst (regs dst + regs src)) w :=
                  { posW := hinv.posW, lenLe := hlen, isStartEq := hStart, activeEq := hAct
                    bitsZeroGe := hZero
                    valEq := fun r' => by
                      by_cases hr : r' = dst
                      · subst hr; simp [hVal]
                      · simp [Function.update_of_ne hr, hOther r' hr] }
                have hinvB := writeBlank_at_W hinvW
                have hstepW : M.compile.step input ⟨some (q, .sweep false), inPos, w, W, out⟩ =
                    some ⟨some (q, .rewind 0), inPos,
                      writeWork TrackCell.blank w W TrackCell.blank, W - 1, out⟩ := by
                  simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                    hAct W, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
                    TapeMove.applyClamped, TapeMove.apply]
                obtain ⟨tr, wr, hinvr, hrunr⟩ := compile_rewind M input hWS (br := 0) (W - 1)
                  (by have := hinv.posW; omega) _ hinvB
                have hbr : instrBranch q (M.prog q) 0 = next := by simp [hp, instrBranch]
                rw [hbr] at hrunr
                exact ⟨tr + 1, W, wr, hWS, hinvr, LogSpaceTransducer.RunSpace.step
                  (compile_workSpace_le M (by omega) (by omega)) hstepW hrunr⟩
            | true =>
                simp only [Bool.toNat_true, one_mul] at hVal
                have hWltS : W < S := by
                  by_contra hge
                  have hle : 2 ^ S ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) (by omega)
                  omega
                have hW1leS : W + 1 ≤ S := by omega
                have hinvW : TapeInv W (Function.update regs dst (evalTrack w dst W)) w :=
                  { posW := hinv.posW, lenLe := hlen, isStartEq := hStart, activeEq := hAct
                    bitsZeroGe := hZero
                    valEq := fun r' => by
                      by_cases hr : r' = dst
                      · subst hr; simp
                      · simp [Function.update_of_ne hr, hOther r' hr] }
                have hinvExt := writeSingleton_at_W hinvW dst
                have hregsEq : Function.update (Function.update regs dst (evalTrack w dst W)) dst
                    ((Function.update regs dst (evalTrack w dst W)) dst + 2 ^ W) =
                    Function.update regs dst (regs dst + regs src) := by
                  funext r'
                  by_cases hr : r' = dst
                  · subst hr; simp [hVal]
                  · simp [Function.update_of_ne hr]
                rw [hregsEq] at hinvExt
                have hstepW : M.compile.step input ⟨some (q, .sweep true), inPos, w, W, out⟩ =
                    some ⟨some (q, .rewind 0), inPos,
                      writeWork TrackCell.blank w W (TrackCell.singleton dst), W - 1, out⟩ := by
                  simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                    hAct W, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
                    TapeMove.applyClamped, TapeMove.apply]
                obtain ⟨tr, wr, hinvr, hrunr⟩ := compile_rewind M input hW1leS (br := 0) (W - 1)
                  (by have := hinv.posW; omega) _ hinvExt
                have hbr : instrBranch q (M.prog q) 0 = next := by simp [hp, instrBranch]
                rw [hbr] at hrunr
                exact ⟨tr + 1, W + 1, wr, hW1leS, hinvr, LogSpaceTransducer.RunSpace.step
                  (compile_workSpace_le M (by omega) (by omega)) hstepW hrunr⟩
        | succ d ih =>
            intro hd carry w hlen hStart hAct hZero hOther hOrig hVal
            have hj : W - (d + 1) < W := by omega
            set j := W - (d + 1)
            set a := (readWork TrackCell.blank w j).bits dst
            set b := (readWork TrackCell.blank w j).bits src
            set s := (a ^^ b) ^^ carry
            set c := (a && b) || (carry && (a ^^ b))
            set w1 := writeWork TrackCell.blank w j ((readWork TrackCell.blank w j).setBit dst s)
            have ⟨hlen1, hStart1, hAct1, hZero1⟩ :=
              setBit_preserves_struct hlen hj hStart hAct hZero dst s
            have hstep1 : M.compile.step input ⟨some (q, .sweep carry), inPos, w, j, out⟩ =
                some ⟨some (q, .sweep c), inPos, w1, W - d, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hAct j, hj, decide_true, ↓reduceIte, TapeMove.applyClamped, TapeMove.apply]
              have : j + 1 = W - d := by omega
              rw [this]
            have hOther1 : ∀ r', r' ≠ dst → evalTrack w1 r' W = regs r' := fun r' hne => by
              rw [evalTrack_writeWork_other w hne]; exact hOther r' hne
            have hOrig1 : ∀ i, W - d ≤ i → i < W →
                (readWork TrackCell.blank w1 i).bits dst = (readWork TrackCell.blank w0 i).bits dst ∧
                (readWork TrackCell.blank w1 i).bits src = (readWork TrackCell.blank w0 i).bits src := by
              intro i hi1 hi2
              rw [readWork_writeWork_ne TrackCell.blank w (by omega)]
              exact hOrig i (by omega) hi2
            have hVal1 : evalTrack w1 dst (W - d) + c.toNat * 2 ^ (W - d) =
                evalTrack w0 dst (W - d) + evalTrack w0 src (W - d) := by
              have hjd : W - d = j + 1 := by omega
              rw [hjd, evalTrack, evalTrack, evalTrack, evalTrack_writeWork_of_le w dst le_rfl,
                readWork_writeWork_self]
              simp only [TrackCell.setBit, Function.update_self, pow_succ']
              have ⟨ha0, hb0⟩ := hOrig j le_rfl hj
              rw [← ha0, ← hb0]
              have hbit : s.toNat + 2 * c.toNat = a.toNat + b.toNat + carry.toNat := by
                simp only [s, c]; cases a <;> cases b <;> cases carry <;> decide
              have hbit2 : (s.toNat + 2 * c.toNat) * 2 ^ j =
                  (a.toNat + b.toNat + carry.toNat) * 2 ^ j := congrArg (· * 2 ^ j) hbit
              change evalTrack w dst j + s.toNat * 2 ^ j + c.toNat * (2 * 2 ^ j) =
                (evalTrack w0 dst j + a.toNat * 2 ^ j) + (evalTrack w0 src j + b.toNat * 2 ^ j)
              linarith
            obtain ⟨tr, W', wr, hW', hinvr, hrunr⟩ :=
              ih (by omega) c w1 hlen1 hStart1 hAct1 hZero1 hOther1 hOrig1 hVal1
            exact ⟨tr + 1, W', wr, hW', hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by omega) (by omega)) hstep1 hrunr⟩
      obtain ⟨ts, W', ws, hW', hinvs, hruns⟩ := hsweep W le_rfl false w0 hinv0.lenLe hinv0.isStartEq
        hinv0.activeEq hinv0.bitsZeroGe (fun r' _ => hinv0.valEq r') (fun _ _ _ => ⟨rfl, rfl⟩)
        (by simp [evalTrack])
      rw [Nat.sub_self] at hruns
      exact ⟨1 + ts, W', ws, hW', hinvs, hrun0.trans hruns⟩
  | @subGe q inPos regs out dst src next hp _ hle =>
      have hrun0 := enterMicro (.sweep false) (by
        simp [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
          TapeMove.applyClamped, TapeMove.apply, w0])
      have hsweep : ∀ d, d ≤ W → ∀ (borrow : Bool) (w : List (TrackCell K)),
          w.length ≤ W + 1 →
          (∀ i, (readWork TrackCell.blank w i).isStart = decide (i = 0)) →
          (∀ i, (readWork TrackCell.blank w i).active = decide (i < W)) →
          (∀ i, W ≤ i → ∀ r', (readWork TrackCell.blank w i).bits r' = false) →
          (∀ r', r' ≠ dst → evalTrack w r' W = regs r') →
          (∀ i, W - d ≤ i → i < W →
            (readWork TrackCell.blank w i).bits dst = (readWork TrackCell.blank w0 i).bits dst ∧
            (readWork TrackCell.blank w i).bits src = (readWork TrackCell.blank w0 i).bits src) →
          evalTrack w dst (W - d) + evalTrack w0 src (W - d) =
            evalTrack w0 dst (W - d) + borrow.toNat * 2 ^ (W - d) →
          ∃ t w', TapeInv W (Function.update regs dst (regs dst - regs src)) w' ∧
            M.compile.RunSpace input (S + 1) t
              ⟨some (q, .sweep borrow), inPos, w, W - d, out⟩
              ⟨some (next, .exec), inPos, w', 0, out⟩ := by
        intro d
        induction d with
        | zero =>
            intro _ borrow w hlen hStart hAct hZero hOther _ hVal
            simp only [Nat.sub_zero] at hVal ⊢
            rw [hinv0.valEq dst, hinv0.valEq src] at hVal
            have hborrowFalse : borrow = false := by
              cases borrow with
              | false => rfl
              | true =>
                  have hlt := evalTrack_lt w dst W
                  simp only [Bool.toNat_true, one_mul] at hVal
                  omega
            subst hborrowFalse
            simp only [Bool.toNat_false, zero_mul, add_zero] at hVal
            have hinvW : TapeInv W (Function.update regs dst (regs dst - regs src)) w :=
              { posW := hinv.posW, lenLe := hlen, isStartEq := hStart, activeEq := hAct
                bitsZeroGe := hZero
                valEq := fun r' => by
                  by_cases hr : r' = dst
                  · subst hr; simp; omega
                  · simp [Function.update_of_ne hr, hOther r' hr] }
            have hinvB := writeBlank_at_W hinvW
            have hstepW : M.compile.step input ⟨some (q, .sweep false), inPos, w, W, out⟩ =
                some ⟨some (q, .rewind 0), inPos,
                  writeWork TrackCell.blank w W TrackCell.blank, W - 1, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hAct W, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
                TapeMove.applyClamped, TapeMove.apply]
            obtain ⟨tr, wr, hinvr, hrunr⟩ := compile_rewind M input hWS (br := 0) (W - 1)
              (by have := hinv.posW; omega) _ hinvB
            have hbr : instrBranch q (M.prog q) 0 = next := by simp [hp, instrBranch]
            rw [hbr] at hrunr
            exact ⟨tr + 1, wr, hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by omega) (by omega)) hstepW hrunr⟩
        | succ d ih =>
            intro hd borrow w hlen hStart hAct hZero hOther hOrig hVal
            have hj : W - (d + 1) < W := by omega
            set j := W - (d + 1)
            set a := (readWork TrackCell.blank w j).bits dst
            set b := (readWork TrackCell.blank w j).bits src
            set dbit := (a ^^ b) ^^ borrow
            set br := (!a && b) || (borrow && !(a ^^ b))
            set w1 := writeWork TrackCell.blank w j ((readWork TrackCell.blank w j).setBit dst dbit)
            have ⟨hlen1, hStart1, hAct1, hZero1⟩ :=
              setBit_preserves_struct hlen hj hStart hAct hZero dst dbit
            have hstep1 : M.compile.step input ⟨some (q, .sweep borrow), inPos, w, j, out⟩ =
                some ⟨some (q, .sweep br), inPos, w1, W - d, out⟩ := by
              simp only [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hp,
                hAct j, hj, decide_true, ↓reduceIte, TapeMove.applyClamped, TapeMove.apply]
              have : j + 1 = W - d := by omega
              rw [this]
            have hOther1 : ∀ r', r' ≠ dst → evalTrack w1 r' W = regs r' := fun r' hne => by
              rw [evalTrack_writeWork_other w hne]; exact hOther r' hne
            have hOrig1 : ∀ i, W - d ≤ i → i < W →
                (readWork TrackCell.blank w1 i).bits dst = (readWork TrackCell.blank w0 i).bits dst ∧
                (readWork TrackCell.blank w1 i).bits src = (readWork TrackCell.blank w0 i).bits src := by
              intro i hi1 hi2
              rw [readWork_writeWork_ne TrackCell.blank w (by omega)]
              exact hOrig i (by omega) hi2
            have hVal1 : evalTrack w1 dst (W - d) + evalTrack w0 src (W - d) =
                evalTrack w0 dst (W - d) + br.toNat * 2 ^ (W - d) := by
              have hjd : W - d = j + 1 := by omega
              rw [hjd, evalTrack, evalTrack, evalTrack, evalTrack_writeWork_of_le w dst le_rfl,
                readWork_writeWork_self]
              simp only [TrackCell.setBit, Function.update_self, pow_succ']
              have ⟨ha0, hb0⟩ := hOrig j le_rfl hj
              rw [← ha0, ← hb0]
              have hbit : dbit.toNat + b.toNat + borrow.toNat = a.toNat + 2 * br.toNat := by
                simp only [dbit, br]; cases a <;> cases b <;> cases borrow <;> decide
              have hbit2 : (dbit.toNat + b.toNat + borrow.toNat) * 2 ^ j =
                  (a.toNat + 2 * br.toNat) * 2 ^ j := congrArg (· * 2 ^ j) hbit
              change (evalTrack w dst j + dbit.toNat * 2 ^ j) + (evalTrack w0 src j + b.toNat * 2 ^ j) =
                (evalTrack w0 dst j + a.toNat * 2 ^ j) + br.toNat * (2 * 2 ^ j)
              linarith
            obtain ⟨tr, wr, hinvr, hrunr⟩ :=
              ih (by omega) br w1 hlen1 hStart1 hAct1 hZero1 hOther1 hOrig1 hVal1
            exact ⟨tr + 1, wr, hinvr, LogSpaceTransducer.RunSpace.step
              (compile_workSpace_le M (by omega) (by omega)) hstep1 hrunr⟩
      obtain ⟨ts, ws, hinvs, hruns⟩ := hsweep W le_rfl false w0 hinv0.lenLe hinv0.isStartEq
        hinv0.activeEq hinv0.bitsZeroGe (fun r' _ => hinv0.valEq r') (fun _ _ _ => ⟨rfl, rfl⟩)
        (by simp [evalTrack])
      rw [Nat.sub_self] at hruns
      exact ⟨1 + ts, W, ws, hWS, hinvs, hrun0.trans hruns⟩

/-- Multi-step compilation theorem: a bounded `RegMachine` run compiles to a `LogSpaceTransducer`
run within work-tape space `S + 1`. -/
private theorem compile_runsBound {K : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : RegMachine K Q) (input : Bits) {S : ℕ} (hS : 1 ≤ S)
    {c₁ c₂ : RegCfg K Q} (hrun : M.RunsBound input (2 ^ S) c₁ c₂)
    {W : ℕ} (hWS : W ≤ S) {work : List (TrackCell K)} (hinv : TapeInv W c₁.regs work) :
    ∃ (t W' : ℕ) (work' : List (TrackCell K)),
      W' ≤ S ∧ TapeInv W' c₂.regs work' ∧
      M.compile.RunSpace input (S + 1) t
        ⟨some (c₁.state, .exec), c₁.inPos, work, 0, c₁.output⟩
        ⟨some (c₂.state, .exec), c₂.inPos, work', 0, c₂.output⟩ := by
  induction hrun generalizing W work with
  | refl c =>
      exact ⟨0, W, work, hWS, hinv, LogSpaceTransducer.RunSpace.refl _
        (compile_workSpace_le M (by have := hinv.lenLe; omega) (by omega))⟩
  | step hs _ ih =>
      obtain ⟨t1, W1, w1, hW1, hinv1, hrun1⟩ := compile_stepBound M input hS hs hWS hinv
      obtain ⟨t2, W2, w2, hW2, hinv2, hrun2⟩ := ih hW1 hinv1
      exact ⟨t1 + t2, W2, w2, hW2, hinv2, hrun1.trans hrun2⟩

/-- Main compiler theorem: any function computed by a `RegMachine` whose registers stay
strictly below `2 ^ (Nat.clog 2 (z.length + 2) + 1)` belongs to `FL`. -/
private theorem RegMachine.compile_inFL {K : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : RegMachine K Q) (f : Bits → Bits)
    (h : ∀ z : Bits,
      ∃ cHalt : RegCfg K Q,
        M.RunsBound z (2 ^ (Nat.clog 2 (z.length + 2) + 1)) (RegCfg.init M.q0) cHalt ∧
        M.prog cHalt.state = .halt ∧
        cHalt.output = f z) :
    InFL f := by
  refine ⟨M.compile, 2, fun z => ?_⟩
  set S := Nat.clog 2 (z.length + 2) + 1
  have hS : 1 ≤ S := by omega
  have hSbound : S + 1 ≤ logSpaceBound 2 z.length := by
    simp only [logSpaceBound, S]
    have := clog2_pos z.length
    omega
  obtain ⟨cHalt, hrun, hhalt, hout⟩ := h z
  have hinitStep : M.compile.RunSpace z (S + 1) 1 M.compile.initCfg
      ⟨some (M.q0, .exec), 0, [TrackCell.initStart], 0, []⟩ :=
    LogSpaceTransducer.RunSpace.single
      (by simp [LogSpaceTransducer.workSpace, LogSpaceTransducer.initCfg])
      (compile_workSpace_le M (by change ([TrackCell.initStart] : List (TrackCell K)).length ≤ S + 1; simp) (by omega))
      (by simp [LogSpaceTransducer.step, LogSpaceTransducer.initCfg, RegMachine.compile,
            compileDelta, writeWork, TapeMove.applyClamped, TapeMove.apply])
  obtain ⟨t, W', work', _, _, hrunC⟩ :=
    compile_runsBound M z hS hrun hS (tapeInv_init (K := K))
  refine ⟨1 + t, ⟨some (cHalt.state, .exec), cHalt.inPos, work', 0, cHalt.output⟩,
    (hinitStep.trans hrunC).mono hSbound, ?_, hout⟩
  simp [LogSpaceTransducer.step, RegMachine.compile, compileDelta, hhalt]

end RegMachineCompiler

/-! ## Part 2: Concrete Logspace Register Machine for `f_SAT` -/

section FSatLogSpace

abbrev rInPos   : Fin 11 := 0
abbrev rN       : Fin 11 := 1
abbrev rD       : Fin 11 := 2
abbrev rPosX    : Fin 11 := 3
abbrev rEndX    : Fin 11 := 4
abbrev rPosTail : Fin 11 := 5
abbrev rTail    : Fin 11 := 6
abbrev rAux1    : Fin 11 := 7
abbrev rAux2    : Fin 11 := 8
abbrev rCnt     : Fin 11 := 9
abbrev rSaved   : Fin 11 := 10

@[local simp] private theorem rInPos_eq : rInPos = (0 : Fin 11) := rfl
@[local simp] private theorem rN_eq : rN = (1 : Fin 11) := rfl
@[local simp] private theorem rD_eq : rD = (2 : Fin 11) := rfl
@[local simp] private theorem rPosX_eq : rPosX = (3 : Fin 11) := rfl
@[local simp] private theorem rEndX_eq : rEndX = (4 : Fin 11) := rfl
@[local simp] private theorem rPosTail_eq : rPosTail = (5 : Fin 11) := rfl
@[local simp] private theorem rTail_eq : rTail = (6 : Fin 11) := rfl
@[local simp] private theorem rAux1_eq : rAux1 = (7 : Fin 11) := rfl
@[local simp] private theorem rAux2_eq : rAux2 = (8 : Fin 11) := rfl
@[local simp] private theorem rCnt_eq : rCnt = (9 : Fin 11) := rfl
@[local simp] private theorem rSaved_eq : rSaved = (10 : Fin 11) := rfl

set_option synthInstance.maxSize 4096 in
inductive FSatState : Type
  | start | emitEmpty | initHeader (fb : Bool)
  -- Header parsing
  | readN (fb : Bool) | readNOne (fb : Bool) | readNOneIncIn (fb : Bool) | readNOneIncN (fb : Bool)
  | readNZero (fb : Bool) | readNZeroIncIn (fb : Bool) | savePosX (fb : Bool) | copyNToCnt (fb : Bool)
  | skipX (fb : Bool) | skipXCheck (fb : Bool) | skipXStep (fb : Bool)
  | skipXIncIn (fb : Bool) | skipXDecCnt (fb : Bool)
  | saveEndX (fb : Bool)
  | readD (fb : Bool) | readDOne (fb : Bool) | readDOneIncIn (fb : Bool) | readDOneIncD (fb : Bool)
  | readDZero (fb : Bool) | readDZeroIncIn (fb : Bool) | savePosTail (fb : Bool) | checkDPos (fb : Bool)
  -- Anchor branch (fb = false)
  | ancScan | ancScanZero | ancScanIncIn | ancScanIncTail
  | ancCheckPow2 | ancPow2Loop | ancPow2Even | ancPow2Odd
  | ancComputeK | ancComputeKInc | ancLogLoop | ancLogStep | ancLogInc
  | ancMulCheck | ancMulCmp | ancMulSub | ancMulDecD | ancMulDone
  | okAnchorRewind | okAnchorRewindStep | okAnchorRewindDec
  | okAnchorEmit | okAnchorEmitBit | okAnchorEmit0 | okAnchorEmit1 | okAnchorEmitInc
  -- Witness branch (fb = true)
  | witMeasure | witMeasureStep | witMeasureIncIn | witMeasureIncW | witCheckWLen
  | witSeekPosX | witSeekPosXStep | witSeekPosXDec
  | witReadB | witReadBChar | witReadBOne | witReadBOneIncIn | witReadBOneIncB
  | witReadBZero | witReadBZeroIncIn | witCheckBPos
  | witClauseStart
  | witLitSign (lit : Fin 3) (clSat : Bool)
  | witLitSignRead (lit : Fin 3) (clSat : Bool)
  | witLitSignStep (lit : Fin 3) (clSat sign : Bool)
  | witLitSignIncIn (lit : Fin 3) (clSat sign : Bool)
  | witLitInitIdx (lit : Fin 3) (clSat sign : Bool)
  | witLitInitCnt (lit : Fin 3) (clSat sign : Bool)
  | witLitBitLoop (lit : Fin 3) (clSat sign ov : Bool)
  | witLitBitBounds (lit : Fin 3) (clSat sign ov : Bool)
  | witLitBitRead (lit : Fin 3) (clSat sign ov : Bool)
  | witLitBitStep (lit : Fin 3) (clSat sign ov bit : Bool)
  | witLitBitIncIn (lit : Fin 3) (clSat sign ov bit : Bool)
  | witLitBitDecCnt (lit : Fin 3) (clSat sign ov bit : Bool)
  | witLitBitShift (lit : Fin 3) (clSat sign bit : Bool)
  | witLitBitCheckOv (lit : Fin 3) (clSat sign : Bool)
  | witLitBitZeroOv (lit : Fin 3) (clSat sign : Bool)
  | witLitSavePos (lit : Fin 3) (sign : Bool)
  | witLitAddTarget (lit : Fin 3) (sign : Bool)
  | witLitSeekTarget (lit : Fin 3) (sign : Bool)
  | witLitSeekTargetStep (lit : Fin 3) (sign : Bool)
  | witLitSeekTargetInc (lit : Fin 3) (sign : Bool)
  | witLitReadW (lit : Fin 3) (sign : Bool)
  | witLitRestorePos (lit : Fin 3) (newSat : Bool)
  | witLitRestoreStep (lit : Fin 3) (newSat : Bool)
  | witLitRestoreDec (lit : Fin 3) (newSat : Bool)
  | witLitNext (lit : Fin 3) (clSat : Bool)
  | okWitRewind | okWitRewindStep | okWitRewindDec | okWitEmitFalse | okWitEmitInc
  -- Fallback: output `true :: z`
  | failRewind | failRewindStep | failRewindDec | failEmitTrue
  | failCopyLoop | failCopy0 | failCopy1
  | halt
  deriving DecidableEq, Fintype

def fSatProg : FSatState → RegInstr 11 FSatState
  | .start => .branchIn .emitEmpty (.initHeader false) (.initHeader true)
  | .emitEmpty => .moveIn .stay (some true) .halt
  | .initHeader fb => .moveIn .right none (.readNOneIncIn fb) -- wait: we want rInPos := 1 then readN fb
  -- Let's make initHeader clean: moveIn .right then inc rInPos -> readN
  | .readN fb => .branchIn .failRewind (.readNZero fb) (.readNOne fb)
  | .readNOne fb => .moveIn .right none (.readNOneIncN fb)
  | .readNOneIncN fb => .inc rN (.readNOneIncIn fb)
  | .readNOneIncIn fb => .inc rInPos (.readN fb)
  | .readNZero fb => .moveIn .right none (.readNZeroIncIn fb)
  | .readNZeroIncIn fb => .inc rInPos (.savePosX fb)
  | .savePosX fb => .copy rInPos rPosX (.copyNToCnt fb)
  | .copyNToCnt fb => .copy rN rCnt (.skipX fb)
  | .skipX fb => .isZero rCnt (.saveEndX fb) (.skipXCheck fb)
  | .skipXCheck fb => .branchIn .failRewind (.skipXStep fb) (.skipXStep fb)
  | .skipXStep fb => .moveIn .right none (.skipXIncIn fb)
  | .skipXIncIn fb => .inc rInPos (.skipXDecCnt fb)
  | .skipXDecCnt fb => .decPos rCnt (.skipX fb)
  | .saveEndX fb => .copy rInPos rEndX (.readD fb)
  | .readD fb => .branchIn .failRewind (.readDZero fb) (.readDOne fb)
  | .readDOne fb => .moveIn .right none (.readDOneIncIn fb)
  | .readDOneIncIn fb => .inc rInPos (.readDOneIncD fb)
  | .readDOneIncD fb => .inc rD (.readD fb)
  | .readDZero fb => .moveIn .right none (.readDZeroIncIn fb)
  | .readDZeroIncIn fb => .inc rInPos (.savePosTail fb)
  | .savePosTail fb => .copy rInPos rPosTail (.checkDPos fb)
  | .checkDPos fb => .isZero rD .failRewind (if fb then .witMeasure else .ancScan)
  -- Anchor branch
  | .ancScan => .branchIn .ancCheckPow2 .ancScanZero .failRewind
  | .ancScanZero => .moveIn .right none .ancScanIncIn
  | .ancScanIncIn => .inc rInPos .ancScanIncTail
  | .ancScanIncTail => .inc rTail .ancScan
  | .ancCheckPow2 => .isZero rTail .failRewind .ancPow2Loop
  | .ancPow2Loop => .shiftRight rTail .ancPow2Even .ancPow2Odd
  | .ancPow2Even => .inc rAux1 .ancPow2Loop
  | .ancPow2Odd => .isZero rTail .ancComputeK .failRewind
  | .ancComputeK => .copy rN rCnt .ancComputeKInc
  | .ancComputeKInc => .inc rCnt .ancLogLoop
  | .ancLogLoop => .isZero rCnt .ancMulCheck .ancLogStep
  | .ancLogStep => .shiftRight rCnt .ancLogInc .ancLogInc
  | .ancLogInc => .inc rAux2 .ancLogLoop
  | .ancMulCheck => .isZero rD .ancMulDone .ancMulCmp
  | .ancMulCmp => .cmp rAux1 rAux2 .failRewind .ancMulSub .ancMulSub
  | .ancMulSub => .subGe rAux1 rAux2 .ancMulDecD
  | .ancMulDecD => .decPos rD .ancMulCheck
  | .ancMulDone => .isZero rAux1 .okAnchorRewind .failRewind
  | .okAnchorRewind => .isZero rInPos .okAnchorEmit .okAnchorRewindStep
  | .okAnchorRewindStep => .moveIn .left none .okAnchorRewindDec
  | .okAnchorRewindDec => .decPos rInPos .okAnchorRewind
  | .okAnchorEmit => .cmp rInPos rPosTail .okAnchorEmitBit .halt .halt
  | .okAnchorEmitBit => .branchIn .halt .okAnchorEmit0 .okAnchorEmit1
  | .okAnchorEmit0 => .moveIn .right (some false) .okAnchorEmitInc
  | .okAnchorEmit1 => .moveIn .right (some true) .okAnchorEmitInc
  | .okAnchorEmitInc => .inc rInPos .okAnchorEmit
  -- Witness branch
  | .witMeasure => .branchIn .witCheckWLen .witMeasureStep .witMeasureStep
  | .witMeasureStep => .moveIn .right none .witMeasureIncIn
  | .witMeasureIncIn => .inc rInPos .witMeasureIncW
  | .witMeasureIncW => .inc rTail .witMeasure
  | .witCheckWLen => .cmp rTail rN .witSeekPosX .witSeekPosX .failRewind
  | .witSeekPosX => .cmp rInPos rPosX .witReadB .witReadB .witSeekPosXStep
  | .witSeekPosXStep => .moveIn .left none .witSeekPosXDec
  | .witSeekPosXDec => .decPos rInPos .witSeekPosX
  | .witReadB => .cmp rInPos rEndX .witReadBChar .failRewind .failRewind
  | .witReadBChar => .branchIn .failRewind .witReadBZero .witReadBOne
  | .witReadBOne => .moveIn .right none .witReadBOneIncIn
  | .witReadBOneIncIn => .inc rInPos .witReadBOneIncB
  | .witReadBOneIncB => .inc rAux1 .witReadB
  | .witReadBZero => .moveIn .right none .witReadBZeroIncIn
  | .witReadBZeroIncIn => .inc rInPos .witCheckBPos
  | .witCheckBPos => .isZero rAux1 .failRewind .witClauseStart
  | .witClauseStart => .cmp rInPos rEndX (.witLitSign 0 false) .okWitRewind .okWitRewind
  | .witLitSign lit clSat => .cmp rInPos rEndX (.witLitSignRead lit clSat) .failRewind .failRewind
  | .witLitSignRead lit clSat =>
      .branchIn .failRewind (.witLitSignStep lit clSat false) (.witLitSignStep lit clSat true)
  | .witLitSignStep lit clSat sign => .moveIn .right none (.witLitSignIncIn lit clSat sign)
  | .witLitSignIncIn lit clSat sign => .inc rInPos (.witLitInitIdx lit clSat sign)
  | .witLitInitIdx lit clSat sign => .zero rAux2 (.witLitInitCnt lit clSat sign)
  | .witLitInitCnt lit clSat sign => .copy rAux1 rCnt (.witLitBitLoop lit clSat sign false)
  | .witLitBitLoop lit clSat sign ov =>
      .isZero rCnt
        (if ov || clSat then .witLitNext lit clSat else .witLitSavePos lit sign)
        (.witLitBitBounds lit clSat sign ov)
  | .witLitBitBounds lit clSat sign ov =>
      .cmp rInPos rEndX (.witLitBitRead lit clSat sign ov) .failRewind .failRewind
  | .witLitBitRead lit clSat sign ov =>
      .branchIn .failRewind (.witLitBitStep lit clSat sign ov false) (.witLitBitStep lit clSat sign ov true)
  | .witLitBitStep lit clSat sign ov bit => .moveIn .right none (.witLitBitIncIn lit clSat sign ov bit)
  | .witLitBitIncIn lit clSat sign ov bit => .inc rInPos (.witLitBitDecCnt lit clSat sign ov bit)
  | .witLitBitDecCnt lit clSat sign ov bit =>
      .decPos rCnt (if ov then .witLitBitLoop lit clSat sign true else .witLitBitShift lit clSat sign bit)
  | .witLitBitShift lit clSat sign bit => .shiftLeftAdd rAux2 bit (.witLitBitCheckOv lit clSat sign)
  | .witLitBitCheckOv lit clSat sign =>
      .cmp rAux2 rTail (.witLitBitLoop lit clSat sign false)
        (.witLitBitZeroOv lit clSat sign) (.witLitBitZeroOv lit clSat sign)
  | .witLitBitZeroOv lit clSat sign => .zero rAux2 (.witLitBitLoop lit clSat sign true)
  | .witLitSavePos lit sign => .copy rInPos rSaved (.witLitAddTarget lit sign)
  | .witLitAddTarget lit sign => .add rAux2 rPosTail (.witLitSeekTarget lit sign)
  | .witLitSeekTarget lit sign =>
      .cmp rInPos rAux2 (.witLitSeekTargetStep lit sign) (.witLitReadW lit sign) (.witLitReadW lit sign)
  | .witLitSeekTargetStep lit sign => .moveIn .right none (.witLitSeekTargetInc lit sign)
  | .witLitSeekTargetInc lit sign => .inc rInPos (.witLitSeekTarget lit sign)
  | .witLitReadW lit sign =>
      .branchIn .failRewind (.witLitRestorePos lit (false == sign)) (.witLitRestorePos lit (true == sign))
  | .witLitRestorePos lit newSat =>
      .cmp rInPos rSaved (.witLitNext lit newSat) (.witLitNext lit newSat) (.witLitRestoreStep lit newSat)
  | .witLitRestoreStep lit newSat => .moveIn .left none (.witLitRestoreDec lit newSat)
  | .witLitRestoreDec lit newSat => .decPos rInPos (.witLitRestorePos lit newSat)
  | .witLitNext lit clSat =>
      match lit with
      | ⟨0, _⟩ => .isZero rCnt (.witLitSign 1 clSat) (.witLitSign 1 clSat)
      | ⟨1, _⟩ => .isZero rCnt (.witLitSign 2 clSat) (.witLitSign 2 clSat)
      | ⟨2, _⟩ =>
          if clSat then .isZero rCnt .witClauseStart .witClauseStart
          else .isZero rCnt .failRewind .failRewind
  | .okWitRewind => .isZero rInPos .okWitEmitFalse .okWitRewindStep
  | .okWitRewindStep => .moveIn .left none .okWitRewindDec
  | .okWitRewindDec => .decPos rInPos .okWitRewind
  | .okWitEmitFalse => .moveIn .right (some false) .okWitEmitInc
  | .okWitEmitInc => .inc rInPos .okAnchorEmit
  -- Fallback
  | .failRewind => .isZero rInPos .failEmitTrue .failRewindStep
  | .failRewindStep => .moveIn .left none .failRewindDec
  | .failRewindDec => .decPos rInPos .failRewind
  | .failEmitTrue => .moveIn .stay (some true) .failCopyLoop
  | .failCopyLoop => .branchIn .halt .failCopy0 .failCopy1
  | .failCopy0 => .moveIn .right (some false) .failCopyLoop
  | .failCopy1 => .moveIn .right (some true) .failCopyLoop
  | .halt => .halt

def fSatMachine : RegMachine 11 FSatState where
  q0 := .start
  prog := fSatProg

abbrev Bnd (z : Bits) : ℕ := 2 ^ (Nat.clog 2 (z.length + 2) + 1)

private theorem bound_ge (z : Bits) : 2 * z.length + 4 ≤ Bnd z := by
  unfold Bnd
  have h := Nat.le_pow_clog (by decide : 1 < 2) (z.length + 2)
  rw [pow_succ']
  omega

abbrev RegsOk (z : Bits) (regs : Fin 11 → ℕ) : Prop :=
  ∀ r, regs r < Bnd z

private theorem regsOk_update {z : Bits} {regs : Fin 11 → ℕ} (h : RegsOk z regs)
    (r : Fin 11) (v : ℕ) (hv : v < Bnd z) :
    RegsOk z (Function.update regs r v) := by
  intro r'
  by_cases hr : r' = r
  · subst hr; simpa using hv
  · simpa [Function.update_of_ne hr] using h r'

abbrev FRun (z : Bits) (c₁ c₂ : RegCfg 11 FSatState) : Prop :=
  fSatMachine.RunsBound z (Bnd z) c₁ c₂

/-! ### Helper 1: Fallback (`failRewind` → `true :: z`) and Prefix Emit (`okAnchorEmit`) -/

private theorem failCopyLoop_run (z : Bits) (regs : Fin 11 → ℕ) (hok : RegsOk z regs)
    (d : ℕ) (hd : d ≤ z.length) :
    ∃ cHalt, FRun z ⟨.failCopyLoop, z.length - d, regs, true :: z.take (z.length - d)⟩ cHalt ∧
      fSatMachine.prog cHalt.state = .halt ∧ cHalt.output = true :: z := by
  induction d with
  | zero =>
      simp only [Nat.sub_zero, List.take_length]
      refine ⟨⟨.halt, z.length, regs, true :: z⟩, ?_, rfl, rfl⟩
      apply RegMachine.RunsBound.single
      have hs := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .failCopyLoop) (inPos := z.length) (regs := regs) (out := true :: z)
        rfl hok
      simpa [List.getElem?_eq_none le_rfl] using hs
  | succ d ih =>
      have hlt : z.length - (d + 1) < z.length := by omega
      have hstep1 := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .failCopyLoop) (inPos := z.length - (d + 1)) (regs := regs)
        (out := true :: z.take (z.length - (d + 1))) rfl hok
      rw [List.getElem?_eq_getElem hlt] at hstep1
      have hsucc : z.length - d = z.length - (d + 1) + 1 := by omega
      have htake : (true :: z.take (z.length - (d + 1))) ++ [z[z.length - (d + 1)]] =
          true :: z.take (z.length - d) := by
        rw [List.cons_append, hsucc, List.take_succ_eq_append_getElem hlt]
      have hmin : min z.length (z.length - (d + 1) + 1) = z.length - d := by omega
      obtain ⟨cHalt, hrest, hhalt, hout⟩ := ih (by omega)
      cases hb : z[z.length - (d + 1)] with
      | false =>
          rw [hb] at hstep1
          have hstep2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .failCopy0) (inPos := z.length - (d + 1)) (regs := regs)
            (out := true :: z.take (z.length - (d + 1))) rfl hok
          simp only [TapeMove.applyClamped, hmin] at hstep2
          have htake' : (true :: z.take (z.length - (d + 1))) ++ [false] = true :: z.take (z.length - d) := by
            rw [← hb]; exact htake
          rw [htake'] at hstep2
          exact ⟨cHalt, .step hstep1 (.step hstep2 hrest), hhalt, hout⟩
      | true =>
          rw [hb] at hstep1
          have hstep2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .failCopy1) (inPos := z.length - (d + 1)) (regs := regs)
            (out := true :: z.take (z.length - (d + 1))) rfl hok
          simp only [TapeMove.applyClamped, hmin] at hstep2
          have htake' : (true :: z.take (z.length - (d + 1))) ++ [true] = true :: z.take (z.length - d) := by
            rw [List.cons_append, hsucc, ← hb, List.take_succ_eq_append_getElem hlt]
          rw [htake'] at hstep2
          exact ⟨cHalt, .step hstep1 (.step hstep2 hrest), hhalt, hout⟩

private theorem failRewind_run (z : Bits) (p : ℕ) (hp : p ≤ z.length)
    (regs : Fin 11 → ℕ) (hok : RegsOk z regs) (hin : regs rInPos = p) :
    ∃ cHalt, FRun z ⟨.failRewind, p, regs, []⟩ cHalt ∧
      fSatMachine.prog cHalt.state = .halt ∧ cHalt.output = true :: z := by
  induction p generalizing regs with
  | zero =>
      have h1 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .failRewind) (inPos := 0) (regs := regs) (out := []) rfl hok
      simp only [hin, ↓reduceIte] at h1
      have h2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .failEmitTrue) (inPos := 0) (regs := regs) (out := []) rfl hok
      simp only [TapeMove.applyClamped, List.nil_append] at h2
      obtain ⟨cHalt, h3, hhalt, hout⟩ := failCopyLoop_run z regs hok z.length le_rfl
      simp only [Nat.sub_self, List.take_zero] at h3
      exact ⟨cHalt, .step h1 (.step h2 h3), hhalt, hout⟩
  | succ p ih =>
      have h1 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .failRewind) (inPos := p + 1) (regs := regs) (out := []) rfl hok
      simp only [hin, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h1
      have h2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .failRewindStep) (inPos := p + 1) (regs := regs) (out := []) rfl hok
      simp only [TapeMove.applyClamped, Nat.add_sub_cancel] at h2
      have h3 := RegMachine.StepBound.decPos (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .failRewindDec) (inPos := p) (regs := regs) (out := []) rfl hok (by omega)
      simp only [hin, Nat.add_sub_cancel] at h3
      have hok' : RegsOk z (Function.update regs rInPos p) :=
        regsOk_update hok rInPos p (by have := bound_ge z; omega)
      obtain ⟨cHalt, hrest, hhalt, hout⟩ := ih (by omega) _ hok' (by simp)
      exact ⟨cHalt, .step h1 (.step h2 (.step h3 hrest)), hhalt, hout⟩

private theorem okAnchorEmit_run (z : Bits) (posTail : ℕ) (hpt : posTail ≤ z.length)
    (d : ℕ) (hd : d ≤ posTail) (outPrefix : Bits)
    (regs : Fin 11 → ℕ) (hok : RegsOk z regs)
    (hin : regs rInPos = posTail - d) (hptReg : regs rPosTail = posTail) :
    ∃ cHalt, FRun z ⟨.okAnchorEmit, posTail - d, regs, outPrefix⟩ cHalt ∧
      fSatMachine.prog cHalt.state = .halt ∧
      cHalt.output = outPrefix ++ (z.drop (posTail - d)).take d := by
  induction d generalizing outPrefix regs with
  | zero =>
      simp only [Nat.sub_zero, List.take_zero, List.append_nil] at hin ⊢
      refine ⟨⟨.halt, posTail, regs, outPrefix⟩, ?_, rfl, rfl⟩
      apply RegMachine.RunsBound.single
      have h1 := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .okAnchorEmit) (inPos := posTail) (regs := regs) (out := outPrefix) rfl hok
      simpa [hin, hptReg] using h1
  | succ d ih =>
      have hlt : posTail - (d + 1) < posTail := by omega
      have hltZ : posTail - (d + 1) < z.length := by omega
      have h1 := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .okAnchorEmit) (inPos := posTail - (d + 1)) (regs := regs) (out := outPrefix) rfl hok
      rw [hin, hptReg, Nat.compare_eq_lt.mpr hlt] at h1
      have h2 := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .okAnchorEmitBit) (inPos := posTail - (d + 1)) (regs := regs) (out := outPrefix) rfl hok
      rw [List.getElem?_eq_getElem hltZ] at h2
      have hmin : min z.length (posTail - (d + 1) + 1) = posTail - d := by omega
      have hincB : regs rInPos + 1 < Bnd z := by have := bound_ge z; omega
      have hok' : RegsOk z (Function.update regs rInPos (posTail - d)) :=
        regsOk_update hok rInPos (posTail - d) (by have := bound_ge z; omega)
      have hdrop : (z.drop (posTail - (d + 1))).take (d + 1) =
          z[posTail - (d + 1)] :: (z.drop (posTail - d)).take d := by
        have h1' : z.drop (posTail - (d + 1)) = z[posTail - (d + 1)] :: z.drop (posTail - d) := by
          have : posTail - d = posTail - (d + 1) + 1 := by omega
          rw [this, List.drop_eq_getElem_cons hltZ]
        rw [h1', List.take_succ_cons]
      obtain ⟨cHalt, hrest, hhalt, hout⟩ := ih (by omega) (outPrefix ++ [z[posTail - (d + 1)]])
        (Function.update regs rInPos (posTail - d)) hok' (by simp) (by simp [hptReg])
      have houtEq : outPrefix ++ [z[posTail - (d + 1)]] ++ (z.drop (posTail - d)).take d =
          outPrefix ++ (z.drop (posTail - (d + 1))).take (d + 1) := by
        rw [hdrop, List.append_assoc, List.singleton_append]
      rw [houtEq] at hout
      cases hb : z[posTail - (d + 1)] with
      | false =>
          rw [hb] at h2
          have h3 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .okAnchorEmit0) (inPos := posTail - (d + 1)) (regs := regs) (out := outPrefix) rfl hok
          simp only [TapeMove.applyClamped, hmin] at h3
          rw [← hb] at h3
          have h4 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .okAnchorEmitInc) (inPos := posTail - d) (regs := regs)
            (out := outPrefix ++ [z[posTail - (d + 1)]]) rfl hok hincB
          have hupd : regs rInPos + 1 = posTail - d := by omega
          rw [hupd] at h4
          exact ⟨cHalt, .step h1 (.step h2 (.step h3 (.step h4 hrest))), hhalt, hout⟩
      | true =>
          rw [hb] at h2
          have h3 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .okAnchorEmit1) (inPos := posTail - (d + 1)) (regs := regs) (out := outPrefix) rfl hok
          simp only [TapeMove.applyClamped, hmin] at h3
          rw [← hb] at h3
          have h4 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .okAnchorEmitInc) (inPos := posTail - d) (regs := regs)
            (out := outPrefix ++ [z[posTail - (d + 1)]]) rfl hok hincB
          have hupd : regs rInPos + 1 = posTail - d := by omega
          rw [hupd] at h4
          exact ⟨cHalt, .step h1 (.step h2 (.step h3 (.step h4 hrest))), hhalt, hout⟩

private theorem okAnchorRewind_run (z : Bits) (posTail : ℕ) (hpt : posTail ≤ z.length)
    (p : ℕ) (hp : p ≤ z.length) (regs : Fin 11 → ℕ) (hok : RegsOk z regs)
    (hin : regs rInPos = p) (hptReg : regs rPosTail = posTail) :
    ∃ cHalt, FRun z ⟨.okAnchorRewind, p, regs, []⟩ cHalt ∧
      fSatMachine.prog cHalt.state = .halt ∧ cHalt.output = z.take posTail := by
  induction p generalizing regs with
  | zero =>
      have h1 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .okAnchorRewind) (inPos := 0) (regs := regs) (out := []) rfl hok
      simp only [hin, ↓reduceIte] at h1
      obtain ⟨cHalt, h2, hhalt, hout⟩ := okAnchorEmit_run z posTail hpt posTail le_rfl [] regs hok
        (by simp [hin]) hptReg
      simp only [Nat.sub_self, List.drop_zero, List.nil_append] at h2 hout
      exact ⟨cHalt, .step h1 h2, hhalt, hout⟩
  | succ p ih =>
      have h1 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .okAnchorRewind) (inPos := p + 1) (regs := regs) (out := []) rfl hok
      simp only [hin, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h1
      have h2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .okAnchorRewindStep) (inPos := p + 1) (regs := regs) (out := []) rfl hok
      simp only [TapeMove.applyClamped, Nat.add_sub_cancel] at h2
      have h3 := RegMachine.StepBound.decPos (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .okAnchorRewindDec) (inPos := p) (regs := regs) (out := []) rfl hok (by omega)
      simp only [hin, Nat.add_sub_cancel] at h3
      have hok' := regsOk_update hok rInPos p (by have := bound_ge z; omega)
      obtain ⟨cHalt, hrest, hhalt, hout⟩ := ih (by omega) _ hok' (by simp) (by simp [hptReg])
      exact ⟨cHalt, .step h1 (.step h2 (.step h3 hrest)), hhalt, hout⟩

private theorem okWitRewind_run (z : Bits) (posTail : ℕ) (hpt1 : 1 ≤ posTail) (hpt : posTail ≤ z.length)
    (p : ℕ) (hp : p ≤ z.length) (regs : Fin 11 → ℕ) (hok : RegsOk z regs)
    (hin : regs rInPos = p) (hptReg : regs rPosTail = posTail) :
    ∃ cHalt, FRun z ⟨.okWitRewind, p, regs, []⟩ cHalt ∧
      fSatMachine.prog cHalt.state = .halt ∧ cHalt.output = false :: (z.drop 1).take (posTail - 1) := by
  induction p generalizing regs with
  | zero =>
      have h1 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .okWitRewind) (inPos := 0) (regs := regs) (out := []) rfl hok
      simp only [hin, ↓reduceIte] at h1
      have h2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .okWitEmitFalse) (inPos := 0) (regs := regs) (out := []) rfl hok
      have hmin : min z.length 1 = 1 := by omega
      simp only [TapeMove.applyClamped, Nat.zero_add, hmin, List.nil_append] at h2
      have h3 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .okWitEmitInc) (inPos := 1) (regs := regs) (out := [false]) rfl hok
        (by have := bound_ge z; omega)
      simp only [hin, Nat.zero_add] at h3
      have hok' := regsOk_update hok rInPos 1 (by have := bound_ge z; omega)
      obtain ⟨cHalt, h4, hhalt, hout⟩ := okAnchorEmit_run z posTail hpt (posTail - 1) (by omega) [false]
        (Function.update regs rInPos 1) hok' (by simp; omega) (by simp [hptReg])
      have hsub : posTail - (posTail - 1) = 1 := by omega
      rw [hsub] at h4 hout
      exact ⟨cHalt, .step h1 (.step h2 (.step h3 h4)), hhalt, by simpa using hout⟩
  | succ p ih =>
      have h1 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .okWitRewind) (inPos := p + 1) (regs := regs) (out := []) rfl hok
      simp only [hin, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h1
      have h2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .okWitRewindStep) (inPos := p + 1) (regs := regs) (out := []) rfl hok
      simp only [TapeMove.applyClamped, Nat.add_sub_cancel] at h2
      have h3 := RegMachine.StepBound.decPos (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .okWitRewindDec) (inPos := p) (regs := regs) (out := []) rfl hok (by omega)
      simp only [hin, Nat.add_sub_cancel] at h3
      have hok' := regsOk_update hok rInPos p (by have := bound_ge z; omega)
      obtain ⟨cHalt, hrest, hhalt, hout⟩ := ih (by omega) _ hok' (by simp) (by simp [hptReg])
      exact ⟨cHalt, .step h1 (.step h2 (.step h3 hrest)), hhalt, hout⟩

/-! ### Helper 2: Anchor Branch (`ancScan` → `okAnchorRewind` or `failRewind`) -/

def bitLen : ℕ → ℕ
  | 0 => 0
  | n + 1 => bitLen ((n + 1) / 2) + 1

private theorem bitLen_eq_clog2 (m : ℕ) (hm : 1 ≤ m) : bitLen m = Nat.clog 2 (m + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      cases m with
      | zero => omega
      | succ k =>
          rw [bitLen]
          by_cases hk : k = 0
          · subst hk; simp [bitLen]; decide
          · have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by decide)
            have hge : 1 ≤ (k + 1) / 2 := by omega
            rw [ih ((k + 1) / 2) hlt hge]
            have hclog := Nat.clog_of_one_lt (b := 2) (n := k + 2) (by decide) (by omega)
            have hdiv : (k + 2 + 2 - 1) / 2 = (k + 1) / 2 + 1 := by omega
            rw [hclog, hdiv]

private theorem ancScan_run (z : Bits) (d : ℕ) (hd : d ≤ z.length)
    (regs : Fin 11 → ℕ) (hok : RegsOk z regs)
    (hin : regs rInPos = z.length - d) (htail : regs rTail + d ≤ z.length) :
    if isAllZero (z.drop (z.length - d)) = true then
      FRun z ⟨.ancScan, z.length - d, regs, []⟩
        ⟨.ancCheckPow2, z.length,
          Function.update (Function.update regs rInPos z.length) rTail (regs rTail + d), []⟩
    else
      ∃ cHalt, FRun z ⟨.ancScan, z.length - d, regs, []⟩ cHalt ∧
        fSatMachine.prog cHalt.state = .halt ∧ cHalt.output = true :: z := by
  induction d generalizing regs with
  | zero =>
      simp only [Nat.sub_zero, List.drop_length, isAllZero, List.all_nil, ↓reduceIte, Nat.add_zero] at hin ⊢
      have h1 := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .ancScan) (inPos := z.length) (regs := regs) (out := []) rfl hok
      rw [List.getElem?_eq_none le_rfl] at h1
      have hupd : Function.update (Function.update regs rInPos z.length) rTail (regs rTail) = regs := by
        funext r
        by_cases h1' : r = rTail
        · subst h1'; simp
        · by_cases h2' : r = rInPos
          · subst h2'; simp [hin]
          · simp [Function.update_of_ne h1', Function.update_of_ne h2']
      rw [hupd]
      exact .single h1
  | succ d ih =>
      have hlt : z.length - (d + 1) < z.length := by omega
      have hdrop : z.drop (z.length - (d + 1)) = z[z.length - (d + 1)] :: z.drop (z.length - d) := by
        have : z.length - d = z.length - (d + 1) + 1 := by omega
        rw [this, List.drop_eq_getElem_cons hlt]
      rw [hdrop]
      have h1 := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .ancScan) (inPos := z.length - (d + 1)) (regs := regs) (out := []) rfl hok
      rw [List.getElem?_eq_getElem hlt] at h1
      cases hb : z[z.length - (d + 1)] with
      | true =>
          rw [hb] at h1
          simp only [isAllZero, List.all_cons, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨cHalt, hfail, hhalt, hout⟩ := failRewind_run z (z.length - (d + 1)) (by omega) regs hok hin
          exact ⟨cHalt, .step h1 hfail, hhalt, hout⟩
      | false =>
          rw [hb] at h1
          simp only [isAllZero, List.all_cons, Bool.not_false, Bool.true_and]
          have h2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .ancScanZero) (inPos := z.length - (d + 1)) (regs := regs) (out := []) rfl hok
          have hmin : min z.length (z.length - (d + 1) + 1) = z.length - d := by omega
          simp only [TapeMove.applyClamped, hmin] at h2
          have h3 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .ancScanIncIn) (inPos := z.length - d) (regs := regs) (out := []) rfl hok
            (by have := bound_ge z; omega)
          have hin1 : regs rInPos + 1 = z.length - d := by omega
          rw [hin1] at h3
          have hok1 := regsOk_update hok rInPos (z.length - d) (by have := bound_ge z; omega)
          have h4 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .ancScanIncTail) (inPos := z.length - d)
            (regs := Function.update regs rInPos (z.length - d)) (out := []) rfl hok1
            (by rw [Function.update_of_ne (by decide : rTail ≠ rInPos)]; have := bound_ge z; omega)
          simp only [Function.update_of_ne (by decide : rTail ≠ rInPos)] at h4
          set regs2 := Function.update (Function.update regs rInPos (z.length - d)) rTail (regs rTail + 1)
          have hok2 : RegsOk z regs2 := regsOk_update hok1 rTail (regs rTail + 1) (by have := bound_ge z; omega)
          have hrec := ih (by omega) regs2 hok2 (by simp [regs2])
            (by have hrt : regs2 rTail = regs rTail + 1 := (by simp [regs2]); omega)
          by_cases hall : isAllZero (z.drop (z.length - d)) = true
          · simp only [hall, ↓reduceIte] at hrec
            have hall' : ((z.drop (z.length - d)).all fun x => !x) = true := hall
            simp only [hall', ↓reduceIte]
            have heq : Function.update (Function.update regs2 rInPos z.length) rTail (regs2 rTail + d) =
                Function.update (Function.update regs rInPos z.length) rTail (regs rTail + (d + 1)) := by
              funext r
              by_cases hr1 : r = rTail
              · subst hr1; simp [regs2]; omega
              · by_cases hr2 : r = rInPos
                · subst hr2; simp [regs2]
                · simp [regs2, Function.update_of_ne hr1, Function.update_of_ne hr2]
            rw [heq] at hrec
            exact .step h1 (.step h2 (.step h3 (.step h4 hrec)))
          · simp only [hall, ↓reduceIte] at hrec
            have hall' : ¬ (((z.drop (z.length - d)).all fun x => !x) = true) := hall
            simp only [hall', ↓reduceIte]
            obtain ⟨cHalt, hfail, hhalt, hout⟩ := hrec
            exact ⟨cHalt, .step h1 (.step h2 (.step h3 (.step h4 hfail))), hhalt, hout⟩

open Classical in
private theorem ancPow2Loop_run (z : Bits) (v : ℕ) (hv : 1 ≤ v) (hvLe : v ≤ z.length) :
    ∀ (m : ℕ) (regs : Fin 11 → ℕ), RegsOk z regs →
      regs rInPos = z.length → regs rTail = v → regs rAux1 = m → m + v ≤ z.length + 1 →
      if h : ∃ k, v = 2 ^ k then
        FRun z ⟨.ancPow2Loop, z.length, regs, []⟩
          ⟨.ancComputeK, z.length,
            Function.update (Function.update regs rTail 0) rAux1 (m + h.choose), []⟩
      else
        ∃ cHalt, FRun z ⟨.ancPow2Loop, z.length, regs, []⟩ cHalt ∧
          fSatMachine.prog cHalt.state = .halt ∧ cHalt.output = true :: z := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
      intro m regs hok hin htail haux hm
      have h1 := RegMachine.StepBound.shiftRight (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .ancPow2Loop) (inPos := z.length) (regs := regs) (out := []) rfl hok
      rw [htail] at h1
      by_cases heven : v % 2 = 0
      · simp only [heven, ↓reduceIte] at h1
        have hok1 := regsOk_update hok rTail (v / 2) (by have := bound_ge z; omega)
        have h2 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .ancPow2Even) (inPos := z.length) (regs := Function.update regs rTail (v / 2))
          (out := []) rfl hok1 (by simp [haux]; have := bound_ge z; omega)
        simp only [Function.update_of_ne (by decide : rAux1 ≠ rTail), haux] at h2
        set regs2 := Function.update (Function.update regs rTail (v / 2)) rAux1 (m + 1)
        have hok2 : RegsOk z regs2 := regsOk_update hok1 rAux1 (m + 1) (by have := bound_ge z; omega)
        have hv2pos : 1 ≤ v / 2 := by omega
        have hv2lt : v / 2 < v := Nat.div_lt_self (by omega) (by decide)
        have hrec := ih (v / 2) hv2lt hv2pos (by omega) (m + 1) regs2 hok2
          (by simp [regs2, hin]) (by simp [regs2]) (by simp [regs2]) (by omega)
        by_cases hpow : ∃ k, v = 2 ^ k
        · have hpow2 : ∃ k', v / 2 = 2 ^ k' := by
            obtain ⟨k, hk⟩ := hpow
            cases k with
            | zero => simp at hk; omega
            | succ k => exact ⟨k, by rw [hk, pow_succ']; omega⟩
          simp only [hpow, ↓reduceDIte]
          simp only [hpow2, ↓reduceDIte] at hrec
          have hch : hpow.choose = hpow2.choose + 1 := by
            have h1' : 2 ^ hpow.choose = 2 ^ (hpow2.choose + 1) := by
              rw [← hpow.choose_spec, pow_succ', ← hpow2.choose_spec]; omega
            exact Nat.pow_right_injective (by decide : 1 < 2) h1'
          have hupd : Function.update (Function.update regs2 rTail 0) rAux1 (m + 1 + hpow2.choose) =
              Function.update (Function.update regs rTail 0) rAux1 (m + hpow.choose) := by
            funext r
            by_cases hr1 : r = rAux1
            · subst hr1; simp [regs2, hch]; omega
            · by_cases hr2 : r = rTail
              · subst hr2; simp [regs2]
              · simp [regs2, Function.update_of_ne hr1, Function.update_of_ne hr2]
          rw [hupd] at hrec
          exact .step h1 (.step h2 hrec)
        · have hnpow2 : ¬ ∃ k', v / 2 = 2 ^ k' := by
            rintro ⟨k', hk'⟩
            exact hpow ⟨k' + 1, by rw [pow_succ', ← hk']; omega⟩
          simp only [hpow, ↓reduceDIte]
          simp only [hnpow2, ↓reduceDIte] at hrec
          obtain ⟨cHalt, hfail, hhalt, hout⟩ := hrec
          exact ⟨cHalt, .step h1 (.step h2 hfail), hhalt, hout⟩
      · simp only [heven, ↓reduceIte] at h1
        have hok1 := regsOk_update hok rTail (v / 2) (by have := bound_ge z; omega)
        have h2 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .ancPow2Odd) (inPos := z.length) (regs := Function.update regs rTail (v / 2))
          (out := []) rfl hok1
        simp only [Function.update_self] at h2
        by_cases hv1 : v = 1
        · subst hv1
          have hpow : ∃ k, 1 = 2 ^ k := ⟨0, rfl⟩
          simp only [hpow, ↓reduceDIte]
          have hch : hpow.choose = 0 := by
            have := hpow.choose_spec
            by_contra hne
            have : 2 ≤ 2 ^ hpow.choose := Nat.le_self_pow hne 2
            omega
          have hdiv0 : (1 : ℕ) / 2 = 0 := rfl
          simp only [hdiv0, ↓reduceIte] at h2
          have hupd : Function.update regs rTail 0 =
              Function.update (Function.update regs rTail 0) rAux1 (m + hpow.choose) := by
            funext r
            by_cases hr1 : r = rAux1
            · subst hr1; simp [haux, hch]
            · simp [Function.update_of_ne hr1]
          rw [← hupd]
          exact .step h1 (.single h2)
        · have hnpow : ¬ ∃ k, v = 2 ^ k := by
            rintro ⟨k, hk⟩
            cases k with
            | zero => simp at hk; omega
            | succ k => rw [pow_succ'] at hk; omega
          simp only [hnpow, ↓reduceDIte]
          have hdivne : v / 2 ≠ 0 := by omega
          simp only [hdivne, ↓reduceIte] at h2
          obtain ⟨cHalt, hfail, hhalt, hout⟩ := failRewind_run z z.length le_rfl
            (Function.update regs rTail (v / 2)) hok1 (by simp [hin])
          exact ⟨cHalt, .step h1 (.step h2 hfail), hhalt, hout⟩

private theorem ancLogLoop_run (z : Bits) (v : ℕ) (hv : v ≤ z.length + 1) :
    ∀ (acc : ℕ) (regs : Fin 11 → ℕ), RegsOk z regs →
      regs rCnt = v → regs rAux2 = acc → acc + v ≤ z.length + 2 →
      FRun z ⟨.ancLogLoop, z.length, regs, []⟩
        ⟨.ancMulCheck, z.length,
          Function.update (Function.update regs rCnt 0) rAux2 (acc + bitLen v), []⟩ := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
      intro acc regs hok hcnt haux hacc
      have h1 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .ancLogLoop) (inPos := z.length) (regs := regs) (out := []) rfl hok
      rw [hcnt] at h1
      cases v with
      | zero =>
          simp only [↓reduceIte, bitLen, Nat.add_zero] at h1 ⊢
          have hupd : Function.update (Function.update regs rCnt 0) rAux2 acc = regs := by
            funext r
            by_cases hr1 : r = rAux2
            · subst hr1; simp [haux]
            · by_cases hr2 : r = rCnt
              · subst hr2; simp [hcnt]
              · simp [Function.update_of_ne hr1, Function.update_of_ne hr2]
          rw [hupd]
          exact .single h1
      | succ k =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h1
          have h2 := RegMachine.StepBound.shiftRight (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .ancLogStep) (inPos := z.length) (regs := regs) (out := []) rfl hok
          simp only [ite_self, hcnt] at h2
          have hok1 := regsOk_update hok rCnt ((k + 1) / 2) (by have := bound_ge z; omega)
          have h3 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .ancLogInc) (inPos := z.length)
            (regs := Function.update regs rCnt ((k + 1) / 2)) (out := []) rfl hok1
            (by simp [haux]; have := bound_ge z; omega)
          simp only [Function.update_of_ne (by decide : rAux2 ≠ rCnt), haux] at h3
          set regs2 := Function.update (Function.update regs rCnt ((k + 1) / 2)) rAux2 (acc + 1)
          have hok2 : RegsOk z regs2 := regsOk_update hok1 rAux2 (acc + 1) (by have := bound_ge z; omega)
          have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by decide)
          have hrec := ih ((k + 1) / 2) hlt (by omega) (acc + 1) regs2 hok2
            (by simp [regs2]) (by simp [regs2]) (by omega)
          have hupd : Function.update (Function.update regs2 rCnt 0) rAux2 (acc + 1 + bitLen ((k + 1) / 2)) =
              Function.update (Function.update regs rCnt 0) rAux2 (acc + bitLen (k + 1)) := by
            funext r
            by_cases hr1 : r = rAux2
            · subst hr1; simp [regs2, bitLen]; omega
            · by_cases hr2 : r = rCnt
              · subst hr2; simp [regs2]
              · simp [regs2, Function.update_of_ne hr1, Function.update_of_ne hr2]
          rw [hupd] at hrec
          exact .step h1 (.step h2 (.step h3 hrec))

private theorem ancMulCheck_run (z : Bits) (posTail : ℕ) (hpt : posTail ≤ z.length)
    (d : ℕ) :
    ∀ (m k : ℕ) (regs : Fin 11 → ℕ), RegsOk z regs →
      regs rInPos = z.length → regs rPosTail = posTail →
      regs rD = d → regs rAux1 = m → regs rAux2 = k →
      ∃ cHalt, FRun z ⟨.ancMulCheck, z.length, regs, []⟩ cHalt ∧
        fSatMachine.prog cHalt.state = .halt ∧
        cHalt.output = if d * k = m then z.take posTail else true :: z := by
  induction d with
  | zero =>
      intro m k regs hok hin hptReg hd hm hk
      have h1 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .ancMulCheck) (inPos := z.length) (regs := regs) (out := []) rfl hok
      simp only [hd, ↓reduceIte] at h1
      have h2 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .ancMulDone) (inPos := z.length) (regs := regs) (out := []) rfl hok
      rw [hm] at h2
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, zero_mul] at h2 ⊢
        obtain ⟨cHalt, h3, hhalt, hout⟩ := okAnchorRewind_run z posTail hpt z.length le_rfl regs hok hin hptReg
        exact ⟨cHalt, .step h1 (.step h2 h3), hhalt, hout⟩
      · simp only [hm0, ↓reduceIte] at h2
        have h0ne : (0 : ℕ) ≠ m := Ne.symm hm0
        simp only [zero_mul, h0ne, ↓reduceIte]
        obtain ⟨cHalt, h3, hhalt, hout⟩ := failRewind_run z z.length le_rfl regs hok hin
        exact ⟨cHalt, .step h1 (.step h2 h3), hhalt, hout⟩
  | succ d ih =>
      intro m k regs hok hin hptReg hd hm hk
      have h1 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .ancMulCheck) (inPos := z.length) (regs := regs) (out := []) rfl hok
      simp only [hd, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h1
      have h2 := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .ancMulCmp) (inPos := z.length) (regs := regs) (out := []) rfl hok
      rw [hm, hk] at h2
      by_cases hlt : m < k
      · rw [Nat.compare_eq_lt.mpr hlt] at h2
        have hne : (d + 1) * k ≠ m := by nlinarith
        simp only [hne, ↓reduceIte]
        obtain ⟨cHalt, h3, hhalt, hout⟩ := failRewind_run z z.length le_rfl regs hok hin
        exact ⟨cHalt, .step h1 (.step h2 h3), hhalt, hout⟩
      · have hle : k ≤ m := by omega
        have hcmpBranch : (match compare m k with
            | .lt => FSatState.failRewind | .eq => .ancMulSub | .gt => .ancMulSub) = .ancMulSub := by
          cases h : compare m k
          · exfalso; exact hlt (Nat.compare_eq_lt.mp h)
          · rfl
          · rfl
        rw [hcmpBranch] at h2
        have h3 := RegMachine.StepBound.subGe (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .ancMulSub) (inPos := z.length) (regs := regs) (out := []) rfl hok (by omega)
        rw [hm, hk] at h3
        have hok1 := regsOk_update hok rAux1 (m - k) (by have := hok rAux1; omega)
        have h4 := RegMachine.StepBound.decPos (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .ancMulDecD) (inPos := z.length)
          (regs := Function.update regs rAux1 (m - k)) (out := []) rfl hok1 (by simp [hd])
        simp only [Function.update_of_ne (by decide : rD ≠ rAux1), hd, Nat.add_sub_cancel] at h4
        set regs2 := Function.update (Function.update regs rAux1 (m - k)) rD d
        have hok2 : RegsOk z regs2 := regsOk_update hok1 rD d (by have := hok rD; omega)
        obtain ⟨cHalt, h5, hhalt, hout⟩ := ih (m - k) k regs2 hok2
          (by simp [regs2, hin]) (by simp [regs2, hptReg]) (by simp [regs2])
          (by simp [regs2]) (by simp [regs2, hk])
        have hiff : d * k = m - k ↔ (d + 1) * k = m := by
          rw [Nat.add_mul, one_mul]; omega
        simp only [hiff] at hout
        exact ⟨cHalt, .step h1 (.step h2 (.step h3 (.step h4 h5))), hhalt, hout⟩

/-! ### Helper 3: Witness Branch (`witMeasure` → `evalSAT` → `okWitRewind` or `failRewind`) -/

private theorem witMeasure_run (z : Bits) (d : ℕ) (hd : d ≤ z.length)
    (regs : Fin 11 → ℕ) (hok : RegsOk z regs)
    (hin : regs rInPos = z.length - d) (htail : regs rTail + d ≤ z.length) :
    FRun z ⟨.witMeasure, z.length - d, regs, []⟩
      ⟨.witCheckWLen, z.length,
        Function.update (Function.update regs rInPos z.length) rTail (regs rTail + d), []⟩ := by
  induction d generalizing regs with
  | zero =>
      simp only [Nat.sub_zero, Nat.add_zero] at hin ⊢
      have h1 := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witMeasure) (inPos := z.length) (regs := regs) (out := []) rfl hok
      rw [List.getElem?_eq_none le_rfl] at h1
      have hupd : Function.update (Function.update regs rInPos z.length) rTail (regs rTail) = regs := by
        funext r
        by_cases h1' : r = rTail
        · subst h1'; simp
        · by_cases h2' : r = rInPos
          · subst h2'; simp [hin]
          · simp [Function.update_of_ne h1', Function.update_of_ne h2']
      rw [hupd]
      exact .single h1
  | succ d ih =>
      have hlt : z.length - (d + 1) < z.length := by omega
      have h1 := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witMeasure) (inPos := z.length - (d + 1)) (regs := regs) (out := []) rfl hok
      rw [List.getElem?_eq_getElem hlt] at h1
      have h1' : fSatMachine.StepBound z (Bnd z)
          ⟨.witMeasure, z.length - (d + 1), regs, []⟩
          ⟨.witMeasureStep, z.length - (d + 1), regs, []⟩ := by
        cases h : z[z.length - (d + 1)] <;> simpa [h] using h1
      have h2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witMeasureStep) (inPos := z.length - (d + 1)) (regs := regs) (out := []) rfl hok
      have hmin : min z.length (z.length - (d + 1) + 1) = z.length - d := by omega
      simp only [TapeMove.applyClamped, hmin] at h2
      have h3 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witMeasureIncIn) (inPos := z.length - d) (regs := regs) (out := []) rfl hok
        (by have := bound_ge z; omega)
      have hin1 : regs rInPos + 1 = z.length - d := by omega
      rw [hin1] at h3
      have hok1 := regsOk_update hok rInPos (z.length - d) (by have := bound_ge z; omega)
      have h4 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witMeasureIncW) (inPos := z.length - d)
        (regs := Function.update regs rInPos (z.length - d)) (out := []) rfl hok1
        (by rw [Function.update_of_ne (by decide : rTail ≠ rInPos)]; have := bound_ge z; omega)
      simp only [Function.update_of_ne (by decide : rTail ≠ rInPos)] at h4
      set regs2 := Function.update (Function.update regs rInPos (z.length - d)) rTail (regs rTail + 1)
      have hok2 : RegsOk z regs2 := regsOk_update hok1 rTail (regs rTail + 1) (by have := bound_ge z; omega)
      have hrec := ih (by omega) regs2 hok2 (by simp [regs2])
        (by have hrt : regs2 rTail = regs rTail + 1 := (by simp [regs2]); omega)
      have heq : Function.update (Function.update regs2 rInPos z.length) rTail (regs2 rTail + d) =
          Function.update (Function.update regs rInPos z.length) rTail (regs rTail + (d + 1)) := by
        funext r
        by_cases hr1 : r = rTail
        · subst hr1; simp [regs2]; omega
        · by_cases hr2 : r = rInPos
          · subst hr2; simp [regs2]
          · simp [regs2, Function.update_of_ne hr1, Function.update_of_ne hr2]
      rw [heq] at hrec
      exact .step h1' (.step h2 (.step h3 (.step h4 hrec)))

private theorem witSeekPosX_run (z : Bits) (posX : ℕ) (hpx : posX ≤ z.length)
    (d : ℕ) (hd : posX + d ≤ z.length)
    (regs : Fin 11 → ℕ) (hok : RegsOk z regs)
    (hin : regs rInPos = posX + d) (hpxReg : regs rPosX = posX) :
    FRun z ⟨.witSeekPosX, posX + d, regs, []⟩
      ⟨.witReadB, posX, Function.update regs rInPos posX, []⟩ := by
  induction d generalizing regs with
  | zero =>
      simp only [Nat.add_zero] at hin ⊢
      have h1 := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witSeekPosX) (inPos := posX) (regs := regs) (out := []) rfl hok
      simp only [hin, hpxReg, Nat.compare_eq_eq.mpr rfl] at h1
      have hupd : Function.update regs rInPos posX = regs := by
        funext r; by_cases hr : r = rInPos
        · subst hr; simp [hin]
        · simp [Function.update_of_ne hr]
      rw [hupd]
      exact .single h1
  | succ d ih =>
      have h1 := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witSeekPosX) (inPos := posX + (d + 1)) (regs := regs) (out := []) rfl hok
      rw [hin, hpxReg, Nat.compare_eq_gt.mpr (by omega)] at h1
      have h2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witSeekPosXStep) (inPos := posX + (d + 1)) (regs := regs) (out := []) rfl hok
      have hsub : posX + (d + 1) - 1 = posX + d := by omega
      simp only [TapeMove.applyClamped, hsub] at h2
      have h3 := RegMachine.StepBound.decPos (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witSeekPosXDec) (inPos := posX + d) (regs := regs) (out := []) rfl hok (by omega)
      simp only [hin, hsub] at h3
      have hok1 := regsOk_update hok rInPos (posX + d) (by have := bound_ge z; omega)
      have hrec := ih (by omega) _ hok1 (by simp) (by simp [hpxReg])
      have hupd : Function.update (Function.update regs rInPos (posX + d)) rInPos posX =
          Function.update regs rInPos posX := by
        funext r; by_cases hr : r = rInPos <;> simp [hr]
      rw [hupd] at hrec
      exact .step h1 (.step h2 (.step h3 hrec))

private theorem witSeekTarget_run (z : Bits) (lit : Fin 3) (sign : Bool)
    (target : ℕ) (ht : target ≤ z.length)
    (d : ℕ) (hd : d ≤ target)
    (regs : Fin 11 → ℕ) (hok : RegsOk z regs)
    (hin : regs rInPos = target - d) (htReg : regs rAux2 = target) :
    FRun z ⟨.witLitSeekTarget lit sign, target - d, regs, []⟩
      ⟨.witLitReadW lit sign, target, Function.update regs rInPos target, []⟩ := by
  induction d generalizing regs with
  | zero =>
      simp only [Nat.sub_zero] at hin ⊢
      have h1 := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witLitSeekTarget lit sign) (inPos := target) (regs := regs) (out := []) rfl hok
      simp only [hin, htReg, Nat.compare_eq_eq.mpr rfl] at h1
      have hupd : Function.update regs rInPos target = regs := by
        funext r; by_cases hr : r = rInPos
        · subst hr; simp [hin]
        · simp [Function.update_of_ne hr]
      rw [hupd]
      exact .single h1
  | succ d ih =>
      have h1 := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witLitSeekTarget lit sign) (inPos := target - (d + 1)) (regs := regs) (out := []) rfl hok
      rw [hin, htReg, Nat.compare_eq_lt.mpr (by omega)] at h1
      have h2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witLitSeekTargetStep lit sign) (inPos := target - (d + 1)) (regs := regs) (out := []) rfl hok
      have hmin : min z.length (target - (d + 1) + 1) = target - d := by omega
      simp only [TapeMove.applyClamped, hmin] at h2
      have h3 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witLitSeekTargetInc lit sign) (inPos := target - d) (regs := regs) (out := []) rfl hok
        (by have := bound_ge z; omega)
      have hin1 : regs rInPos + 1 = target - d := by omega
      rw [hin1] at h3
      have hok1 := regsOk_update hok rInPos (target - d) (by have := bound_ge z; omega)
      have hrec := ih (by omega) _ hok1 (by simp) (by simp [htReg])
      have hupd : Function.update (Function.update regs rInPos (target - d)) rInPos target =
          Function.update regs rInPos target := by
        funext r; by_cases hr : r = rInPos <;> simp [hr]
      rw [hupd] at hrec
      exact .step h1 (.step h2 (.step h3 hrec))

private theorem witRestorePos_run (z : Bits) (lit : Fin 3) (newSat : Bool)
    (saved : ℕ) (hs : saved ≤ z.length)
    (d : ℕ) (hd : saved + d ≤ z.length)
    (regs : Fin 11 → ℕ) (hok : RegsOk z regs)
    (hin : regs rInPos = saved + d) (hsReg : regs rSaved = saved) :
    FRun z ⟨.witLitRestorePos lit newSat, saved + d, regs, []⟩
      ⟨.witLitNext lit newSat, saved, Function.update regs rInPos saved, []⟩ := by
  induction d generalizing regs with
  | zero =>
      simp only [Nat.add_zero] at hin ⊢
      have h1 := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witLitRestorePos lit newSat) (inPos := saved) (regs := regs) (out := []) rfl hok
      simp only [hin, hsReg, Nat.compare_eq_eq.mpr rfl] at h1
      have hupd : Function.update regs rInPos saved = regs := by
        funext r; by_cases hr : r = rInPos
        · subst hr; simp [hin]
        · simp [Function.update_of_ne hr]
      rw [hupd]
      exact .single h1
  | succ d ih =>
      have h1 := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witLitRestorePos lit newSat) (inPos := saved + (d + 1)) (regs := regs) (out := []) rfl hok
      rw [hin, hsReg, Nat.compare_eq_gt.mpr (by omega)] at h1
      have h2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witLitRestoreStep lit newSat) (inPos := saved + (d + 1)) (regs := regs) (out := []) rfl hok
      have hsub : saved + (d + 1) - 1 = saved + d := by omega
      simp only [TapeMove.applyClamped, hsub] at h2
      have h3 := RegMachine.StepBound.decPos (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witLitRestoreDec lit newSat) (inPos := saved + d) (regs := regs) (out := []) rfl hok (by omega)
      simp only [hin, hsub] at h3
      have hok1 := regsOk_update hok rInPos (saved + d) (by have := bound_ge z; omega)
      have hrec := ih (by omega) _ hok1 (by simp) (by simp [hsReg])
      have hupd : Function.update (Function.update regs rInPos (saved + d)) rInPos saved =
          Function.update regs rInPos saved := by
        funext r; by_cases hr : r = rInPos <;> simp [hr]
      rw [hupd] at hrec
      exact .step h1 (.step h2 (.step h3 hrec))

private theorem witReadB_run (z : Bits) (endX : ℕ) (hex : endX ≤ z.length)
    (d : ℕ) (hd : d ≤ endX)
    (regs : Fin 11 → ℕ) (hok : RegsOk z regs)
    (hin : regs rInPos = endX - d) (hexReg : regs rEndX = endX)
    (hbLe : regs rAux1 + d ≤ z.length) :
    match parseUnary ((z.drop (endX - d)).take d) with
    | some (b, body) =>
        ∃ regs', RegsOk z regs' ∧
          regs' rInPos = endX - body.length ∧
          regs' rAux1 = regs rAux1 + b ∧
          (∀ r, r ≠ rInPos → r ≠ rAux1 → regs' r = regs r) ∧
          body = (z.drop (endX - body.length)).take body.length ∧
          body.length ≤ d ∧
          FRun z ⟨.witReadB, endX - d, regs, []⟩ ⟨.witCheckBPos, endX - body.length, regs', []⟩
    | none =>
        ∃ cHalt, FRun z ⟨.witReadB, endX - d, regs, []⟩ cHalt ∧
          fSatMachine.prog cHalt.state = .halt ∧ cHalt.output = true :: z := by
  induction d generalizing regs with
  | zero =>
      simp only [Nat.sub_zero, List.take_zero, parseUnary] at hin ⊢
      have h1 := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witReadB) (inPos := endX) (regs := regs) (out := []) rfl hok
      simp only [hin, hexReg, Nat.compare_eq_eq.mpr rfl] at h1
      obtain ⟨cHalt, hfail, hhalt, hout⟩ := failRewind_run z endX hex regs hok hin
      exact ⟨cHalt, .step h1 hfail, hhalt, hout⟩
  | succ d ih =>
      have hlt : endX - (d + 1) < endX := by omega
      have hltZ : endX - (d + 1) < z.length := by omega
      have hslice : (z.drop (endX - (d + 1))).take (d + 1) =
          z[endX - (d + 1)] :: (z.drop (endX - d)).take d := by
        have h1' : z.drop (endX - (d + 1)) = z[endX - (d + 1)] :: z.drop (endX - d) := by
          have : endX - d = endX - (d + 1) + 1 := by omega
          rw [this, List.drop_eq_getElem_cons hltZ]
        rw [h1', List.take_succ_cons]
      rw [hslice]
      have h1 := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witReadB) (inPos := endX - (d + 1)) (regs := regs) (out := []) rfl hok
      rw [hin, hexReg, Nat.compare_eq_lt.mpr hlt] at h1
      have h2 := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witReadBChar) (inPos := endX - (d + 1)) (regs := regs) (out := []) rfl hok
      rw [List.getElem?_eq_getElem hltZ] at h2
      have hmin : min z.length (endX - (d + 1) + 1) = endX - d := by omega
      cases hb : z[endX - (d + 1)] with
      | false =>
          rw [hb] at h2
          simp only [parseUnary]
          have h3 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witReadBZero) (inPos := endX - (d + 1)) (regs := regs) (out := []) rfl hok
          simp only [TapeMove.applyClamped, hmin] at h3
          have h4 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witReadBZeroIncIn) (inPos := endX - d) (regs := regs) (out := []) rfl hok
            (by have := bound_ge z; omega)
          have hin1 : regs rInPos + 1 = endX - d := by omega
          rw [hin1] at h4
          have hlen : ((z.drop (endX - d)).take d).length = d := by
            rw [List.length_take, List.length_drop]; omega
          refine ⟨Function.update regs rInPos (endX - d),
            regsOk_update hok rInPos (endX - d) (by have := bound_ge z; omega),
            by simp [hlen], by simp, fun r hr1 _ => by simp [Function.update_of_ne hr1],
            by rw [hlen], by omega, ?_⟩
          rw [hlen]
          exact .step h1 (.step h2 (.step h3 (.single h4)))
      | true =>
          rw [hb] at h2
          have h3 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witReadBOne) (inPos := endX - (d + 1)) (regs := regs) (out := []) rfl hok
          simp only [TapeMove.applyClamped, hmin] at h3
          have h4 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witReadBOneIncIn) (inPos := endX - d) (regs := regs) (out := []) rfl hok
            (by have := bound_ge z; omega)
          have hin1 : regs rInPos + 1 = endX - d := by omega
          rw [hin1] at h4
          have hok1 := regsOk_update hok rInPos (endX - d) (by have := bound_ge z; omega)
          have h5 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witReadBOneIncB) (inPos := endX - d)
            (regs := Function.update regs rInPos (endX - d)) (out := []) rfl hok1
            (by rw [Function.update_of_ne (by decide : rAux1 ≠ rInPos)]; have := bound_ge z; omega)
          simp only [Function.update_of_ne (by decide : rAux1 ≠ rInPos)] at h5
          set regs2 := Function.update (Function.update regs rInPos (endX - d)) rAux1 (regs rAux1 + 1)
          have hok2 : RegsOk z regs2 := regsOk_update hok1 rAux1 (regs rAux1 + 1) (by have := bound_ge z; omega)
          have hrec := ih (by omega) regs2 hok2 (by simp [regs2]) (by simp [regs2, hexReg])
            (by have hrb : regs2 rAux1 = regs rAux1 + 1 := (by simp [regs2]); omega)
          cases hu : parseUnary ((z.drop (endX - d)).take d) with
          | none =>
              simp only [parseUnary, hu, Option.map_none] at hrec ⊢
              obtain ⟨cHalt, hfail, hhalt, hout⟩ := hrec
              exact ⟨cHalt, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 hfail)))), hhalt, hout⟩
          | some p =>
              rcases p with ⟨b, body⟩
              simp only [parseUnary, hu, Option.map_some] at hrec ⊢
              obtain ⟨regs', hok', hin', haux', hoth', hbody', hblen', hrun'⟩ := hrec
              refine ⟨regs', hok', hin', by rw [haux']; simp [regs2]; omega,
                fun r hr1 hr2 => by rw [hoth' r hr1 hr2]; simp [regs2, Function.update_of_ne hr1, Function.update_of_ne hr2],
                hbody', by omega, .step h1 (.step h2 (.step h3 (.step h4 (.step h5 hrun'))))⟩

/-- Horner fold helper for MSB-first bit decoding. -/
def horner : ℕ → Bits → ℕ :=
  List.foldl (fun acc bit => 2 * acc + if bit then 1 else 0)

private theorem horner_ge (acc : ℕ) (bs : Bits) : acc ≤ horner acc bs := by
  induction bs generalizing acc with
  | nil => exact le_rfl
  | cons b bs ih =>
      simp only [horner, List.foldl_cons] at ih ⊢
      exact le_trans (by omega) (ih _)

private theorem witLitBitLoop_run (z : Bits) (lit : Fin 3) (clSat sign : Bool)
    (endX posTail wLen : ℕ) (hex : endX < posTail) (hptw : posTail + wLen = z.length)
    (rem : ℕ) :
    ∀ (p : ℕ) (ov : Bool) (acc : ℕ) (regs : Fin 11 → ℕ),
      p ≤ endX → RegsOk z regs →
      regs rInPos = p → regs rEndX = endX → regs rPosTail = posTail →
      regs rTail = wLen → regs rCnt = rem →
      (ov = false → acc < wLen ∧ regs rAux2 = acc) →
      if hrem : p + rem ≤ endX then
        let bits := (z.drop p).take rem
        let val := horner acc bits
        ∃ regs', RegsOk z regs' ∧
          regs' rInPos = p + rem ∧
          regs' rCnt = 0 ∧
          (∀ r, r ≠ rInPos → r ≠ rCnt → r ≠ rAux2 → regs' r = regs r) ∧
          (if ov || clSat || decide (wLen ≤ val) then
            FRun z ⟨.witLitBitLoop lit clSat sign ov, p, regs, []⟩
              ⟨.witLitNext lit clSat, p + rem, regs', []⟩
          else
            regs' rAux2 = val ∧
            FRun z ⟨.witLitBitLoop lit clSat sign ov, p, regs, []⟩
              ⟨.witLitSavePos lit sign, p + rem, regs', []⟩)
      else
        ∃ cHalt, FRun z ⟨.witLitBitLoop lit clSat sign ov, p, regs, []⟩ cHalt ∧
          fSatMachine.prog cHalt.state = .halt ∧ cHalt.output = true :: z := by
  induction rem with
  | zero =>
      intro p ov acc regs hp hok hin hexReg hptReg hwReg hcnt hov
      simp only [Nat.add_zero, hp, ↓reduceDIte]
      have h1 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witLitBitLoop lit clSat sign ov) (inPos := p) (regs := regs) (out := []) rfl hok
      simp only [hcnt, ↓reduceIte] at h1
      refine ⟨regs, hok, hin, hcnt, fun _ _ _ _ => rfl, ?_⟩
      cases hovB : ov
      · have ⟨haccLt, hauxEq⟩ := hov hovB
        have hnotge : decide (wLen ≤ horner acc ((z.drop p).take 0)) = false :=
          decide_eq_false (by simp [horner]; omega)
        simp only [Bool.false_or, hnotge, Bool.or_false]
        cases clSat
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨by simpa [horner] using hauxEq, .single (by simpa [hovB] using h1)⟩
        · simp only [↓reduceIte]
          exact .single (by simpa [hovB] using h1)
      · simp only [Bool.true_or, ↓reduceIte]
        exact .single (by simpa [hovB] using h1)
  | succ rem ih =>
      intro p ov acc regs hp hok hin hexReg hptReg hwReg hcnt hov
      have h1 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witLitBitLoop lit clSat sign ov) (inPos := p) (regs := regs) (out := []) rfl hok
      simp only [hcnt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h1
      have h2 := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witLitBitBounds lit clSat sign ov) (inPos := p) (regs := regs) (out := []) rfl hok
      rw [hin, hexReg] at h2
      by_cases hpe : p < endX
      · rw [Nat.compare_eq_lt.mpr hpe] at h2
        have hltZ : p < z.length := by omega
        have h3 := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .witLitBitRead lit clSat sign ov) (inPos := p) (regs := regs) (out := []) rfl hok
        rw [List.getElem?_eq_getElem hltZ] at h3
        set bit := z[p]
        have h3' : fSatMachine.StepBound z (Bnd z)
            ⟨.witLitBitRead lit clSat sign ov, p, regs, []⟩
            ⟨.witLitBitStep lit clSat sign ov bit, p, regs, []⟩ := by
          cases hb : z[p] <;> simpa [bit, hb] using h3
        have h4 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .witLitBitStep lit clSat sign ov bit) (inPos := p) (regs := regs) (out := []) rfl hok
        have hmin : min z.length (p + 1) = p + 1 := by omega
        simp only [TapeMove.applyClamped, hmin] at h4
        have h5 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .witLitBitIncIn lit clSat sign ov bit) (inPos := p + 1) (regs := regs) (out := []) rfl hok
          (by have := bound_ge z; omega)
        rw [hin] at h5
        have hok1 := regsOk_update hok rInPos (p + 1) (by have := bound_ge z; omega)
        have h6 := RegMachine.StepBound.decPos (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .witLitBitDecCnt lit clSat sign ov bit) (inPos := p + 1)
          (regs := Function.update regs rInPos (p + 1)) (out := []) rfl hok1
          (by simp [hcnt])
        simp only [Function.update_of_ne (by decide : rCnt ≠ rInPos), hcnt, Nat.add_sub_cancel] at h6
        set regs2 := Function.update (Function.update regs rInPos (p + 1)) rCnt rem
        have hok2 : RegsOk z regs2 := regsOk_update hok1 rCnt rem (by have := hok rCnt; omega)
        have hslice : (z.drop p).take (rem + 1) = bit :: (z.drop (p + 1)).take rem := by
          rw [List.drop_eq_getElem_cons hltZ, List.take_succ_cons]
        have hpre : FRun z ⟨.witLitBitLoop lit clSat sign ov, p, regs, []⟩
            ⟨if ov then .witLitBitLoop lit clSat sign true else .witLitBitShift lit clSat sign bit,
              p + 1, regs2, []⟩ :=
          .step h1 (.step h2 (.step h3' (.step h4 (.step h5 (.single h6)))))
        cases hovB : ov with
        | true =>
            rw [hovB] at hpre
            simp only [↓reduceIte] at hpre
            have hrec := ih (p + 1) true (2 * acc + bit.toNat) regs2 (by omega) hok2
              (by simp [regs2]) (by simp [regs2, hexReg]) (by simp [regs2, hptReg])
              (by simp [regs2, hwReg]) (by simp [regs2]) (fun h => by cases h)
            by_cases hrem : p + (rem + 1) ≤ endX
            · have hrem' : p + 1 + rem ≤ endX := by omega
              simp only [hrem, ↓reduceDIte, Bool.true_or, ↓reduceIte]
              simp only [hrem', ↓reduceDIte, Bool.true_or, ↓reduceIte] at hrec
              obtain ⟨regs', hok', hin', hcnt', hoth', hrun'⟩ := hrec
              refine ⟨regs', hok', by omega, hcnt', fun r hr1 hr2 hr3 => ?_, ?_⟩
              · rw [hoth' r hr1 hr2 hr3]
                simp [regs2, Function.update_of_ne hr1, Function.update_of_ne hr2]
              · have heq : p + 1 + rem = p + (rem + 1) := by omega
                rw [heq] at hrun'
                exact hpre.trans hrun'
            · have hrem' : ¬ (p + 1 + rem ≤ endX) := by omega
              simp only [hrem, ↓reduceDIte]
              simp only [hrem', ↓reduceDIte] at hrec
              obtain ⟨cHalt, hfail, hhalt, hout⟩ := hrec
              exact ⟨cHalt, hpre.trans hfail, hhalt, hout⟩
        | false =>
            rw [hovB] at hpre
            simp only [Bool.false_eq_true, ↓reduceIte] at hpre
            have ⟨haccLt, hauxEq⟩ := hov hovB
            have hshiftB : 2 * regs2 rAux2 + bit.toNat < Bnd z := by
              have hregs2Aux : regs2 rAux2 = acc := by simp [regs2, hauxEq]
              have := bound_ge z
              cases bit <;> simp [hregs2Aux] <;> omega
            have h7 := RegMachine.StepBound.shiftLeftAdd (M := fSatMachine) (input := z) (B := Bnd z)
              (q := .witLitBitShift lit clSat sign bit) (inPos := p + 1) (regs := regs2) (out := [])
              rfl hok2 hshiftB
            have hregs2Aux : regs2 rAux2 = acc := by simp [regs2, hauxEq]
            rw [hregs2Aux] at h7
            set acc' := 2 * acc + bit.toNat
            set regs3 := Function.update regs2 rAux2 acc'
            have hok3 : RegsOk z regs3 := regsOk_update hok2 rAux2 acc' (by dsimp only [acc']; rw [← hregs2Aux]; exact hshiftB)
            have h8 := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
              (q := .witLitBitCheckOv lit clSat sign) (inPos := p + 1) (regs := regs3) (out := [])
              rfl hok3
            have hregs3Aux : regs3 rAux2 = acc' := by simp [regs3]
            have hregs3Tail : regs3 rTail = wLen := by simp [regs3, regs2, hwReg]
            rw [hregs3Aux, hregs3Tail] at h8
            have hhorner : horner acc ((z.drop p).take (rem + 1)) =
                horner acc' ((z.drop (p + 1)).take rem) := by
              rw [hslice]; simp only [horner, List.foldl_cons, acc']; cases bit <;> rfl
            by_cases hltW : acc' < wLen
            · rw [Nat.compare_eq_lt.mpr hltW] at h8
              have hrec := ih (p + 1) false acc' regs3 (by omega) hok3
                (by simp [regs3, regs2]) (by simp [regs3, regs2, hexReg])
                (by simp [regs3, regs2, hptReg]) (by simp [regs3, regs2, hwReg])
                (by simp [regs3, regs2]) (fun _ => ⟨hltW, by simp [regs3]⟩)
              by_cases hrem : p + (rem + 1) ≤ endX
              · have hrem' : p + 1 + rem ≤ endX := by omega
                simp only [hrem, ↓reduceDIte, hhorner]
                simp only [hrem', ↓reduceDIte] at hrec
                obtain ⟨regs', hok', hin', hcnt', hoth', hrun'⟩ := hrec
                refine ⟨regs', hok', by omega, hcnt', fun r hr1 hr2 hr3 => ?_, ?_⟩
                · rw [hoth' r hr1 hr2 hr3]
                  simp [regs3, regs2, Function.update_of_ne hr1, Function.update_of_ne hr2, Function.update_of_ne hr3]
                · have heq : p + 1 + rem = p + (rem + 1) := by omega
                  rw [heq] at hrun'
                  split_ifs at hrun' ⊢
                  · exact (hpre.trans (.step h7 (.single h8))).trans hrun'
                  · exact ⟨hrun'.1, (hpre.trans (.step h7 (.single h8))).trans hrun'.2⟩
              · have hrem' : ¬ (p + 1 + rem ≤ endX) := by omega
                simp only [hrem, ↓reduceDIte]
                simp only [hrem', ↓reduceDIte] at hrec
                obtain ⟨cHalt, hfail, hhalt, hout⟩ := hrec
                exact ⟨cHalt, (hpre.trans (.step h7 (.single h8))).trans hfail, hhalt, hout⟩
            · have hgeW : wLen ≤ acc' := by omega
              have hcmpOv : (match compare acc' wLen with
                  | .lt => FSatState.witLitBitLoop lit clSat sign false
                  | .eq => .witLitBitZeroOv lit clSat sign
                  | .gt => .witLitBitZeroOv lit clSat sign) = .witLitBitZeroOv lit clSat sign := by
                cases h : compare acc' wLen
                · exfalso; exact hltW (Nat.compare_eq_lt.mp h)
                · rfl
                · rfl
              rw [hcmpOv] at h8
              have h9 := RegMachine.StepBound.zero (M := fSatMachine) (input := z) (B := Bnd z)
                (q := .witLitBitZeroOv lit clSat sign) (inPos := p + 1) (regs := regs3) (out := [])
                rfl hok3
              set regs4 := Function.update regs3 rAux2 0
              have hok4 : RegsOk z regs4 := regsOk_update hok3 rAux2 0 (by have := bound_ge z; omega)
              have hrec := ih (p + 1) true acc' regs4 (by omega) hok4
                (by simp [regs4, regs3, regs2]) (by simp [regs4, regs3, regs2, hexReg])
                (by simp [regs4, regs3, regs2, hptReg]) (by simp [regs4, regs3, regs2, hwReg])
                (by simp [regs4, regs3, regs2]) (fun h => by cases h)
              by_cases hrem : p + (rem + 1) ≤ endX
              · have hrem' : p + 1 + rem ≤ endX := by omega
                have hvalGe : wLen ≤ horner acc' ((z.drop (p + 1)).take rem) :=
                  le_trans hgeW (horner_ge acc' _)
                simp only [hrem, ↓reduceDIte, hhorner, decide_eq_true hvalGe, Bool.or_true, ↓reduceIte]
                simp only [hrem', ↓reduceDIte, Bool.true_or, ↓reduceIte] at hrec
                obtain ⟨regs', hok', hin', hcnt', hoth', hrun'⟩ := hrec
                refine ⟨regs', hok', by omega, hcnt', fun r hr1 hr2 hr3 => ?_, ?_⟩
                · rw [hoth' r hr1 hr2 hr3]
                  simp [regs4, regs3, regs2, Function.update_of_ne hr1, Function.update_of_ne hr2, Function.update_of_ne hr3]
                · have heq : p + 1 + rem = p + (rem + 1) := by omega
                  rw [heq] at hrun'
                  exact (hpre.trans (.step h7 (.step h8 (.single h9)))).trans hrun'
              · have hrem' : ¬ (p + 1 + rem ≤ endX) := by omega
                simp only [hrem, ↓reduceDIte]
                simp only [hrem', ↓reduceDIte] at hrec
                obtain ⟨cHalt, hfail, hhalt, hout⟩ := hrec
                exact ⟨cHalt, (hpre.trans (.step h7 (.step h8 (.single h9)))).trans hfail, hhalt, hout⟩
      · have hnotrem : ¬ (p + (rem + 1) ≤ endX) := by omega
        simp only [hnotrem, ↓reduceDIte]
        have hcmpFail : (match compare p endX with
            | .lt => FSatState.witLitBitRead lit clSat sign ov
            | .eq => .failRewind | .gt => .failRewind) = .failRewind := by
          have : p = endX := by omega
          simp [this]
        rw [hcmpFail] at h2
        obtain ⟨cHalt, hfail, hhalt, hout⟩ := failRewind_run z p (by omega) regs hok hin
        exact ⟨cHalt, .step h1 (.step h2 hfail), hhalt, hout⟩

/-- Single literal evaluation lemma: starting at `witLitSign lit clSat` with `inPos = p ≤ endX`,
either decodes one literal `(sign, idx)` from `slice = (z.drop p).take (endX - p)` and reaches
`witLitNext lit (clSat || evalLit3 (z.drop posTail) (sign, idx))` at `p + b + 1`,
or reaches `failRewind` if `slice` has fewer than `b + 1` bits. -/
private theorem witLit_run (z : Bits) (lit : Fin 3) (clSat : Bool)
    (endX posTail wLen b : ℕ) (hex : endX < posTail) (hptw : posTail + wLen = z.length)
    (hb : 1 ≤ b) (p : ℕ) (hp : p ≤ endX)
    (regs : Fin 11 → ℕ) (hok : RegsOk z regs)
    (hin : regs rInPos = p) (hexReg : regs rEndX = endX)
    (hptReg : regs rPosTail = posTail) (hwReg : regs rTail = wLen) (hbReg : regs rAux1 = b) :
    match decodeLit3 b ((z.drop p).take (endX - p)) with
    | some (l, rest) =>
        ∃ regs', RegsOk z regs' ∧
          regs' rInPos = p + b + 1 ∧
          regs' rEndX = endX ∧ regs' rPosTail = posTail ∧
          regs' rTail = wLen ∧ regs' rAux1 = b ∧
          p + b + 1 ≤ endX ∧
          rest = (z.drop (p + b + 1)).take (endX - (p + b + 1)) ∧
          FRun z ⟨.witLitSign lit clSat, p, regs, []⟩
            ⟨.witLitNext lit (clSat || evalLit3 (z.drop posTail) l), p + b + 1, regs', []⟩
    | none =>
        ∃ cHalt, FRun z ⟨.witLitSign lit clSat, p, regs, []⟩ cHalt ∧
          fSatMachine.prog cHalt.state = .halt ∧ cHalt.output = true :: z := by
  have h1 := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
    (q := .witLitSign lit clSat) (inPos := p) (regs := regs) (out := []) rfl hok
  rw [hin, hexReg] at h1
  by_cases hpe : p < endX
  · rw [Nat.compare_eq_lt.mpr hpe] at h1
    have hltZ : p < z.length := by omega
    have h2 := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
      (q := .witLitSignRead lit clSat) (inPos := p) (regs := regs) (out := []) rfl hok
    rw [List.getElem?_eq_getElem hltZ] at h2
    set sign := z[p]
    have h2' : fSatMachine.StepBound z (Bnd z)
        ⟨.witLitSignRead lit clSat, p, regs, []⟩
        ⟨.witLitSignStep lit clSat sign, p, regs, []⟩ := by
      cases hs : z[p] <;> simpa [sign, hs] using h2
    have h3 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
      (q := .witLitSignStep lit clSat sign) (inPos := p) (regs := regs) (out := []) rfl hok
    have hmin : min z.length (p + 1) = p + 1 := by omega
    simp only [TapeMove.applyClamped, hmin] at h3
    have h4 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
      (q := .witLitSignIncIn lit clSat sign) (inPos := p + 1) (regs := regs) (out := []) rfl hok
      (by have := bound_ge z; omega)
    rw [hin] at h4
    have hok1 := regsOk_update hok rInPos (p + 1) (by have := bound_ge z; omega)
    have h5 := RegMachine.StepBound.zero (M := fSatMachine) (input := z) (B := Bnd z)
      (q := .witLitInitIdx lit clSat sign) (inPos := p + 1)
      (regs := Function.update regs rInPos (p + 1)) (out := []) rfl hok1
    have hok2 := regsOk_update hok1 rAux2 0 (by have := bound_ge z; omega)
    have h6 := RegMachine.StepBound.copy (M := fSatMachine) (input := z) (B := Bnd z)
      (q := .witLitInitCnt lit clSat sign) (inPos := p + 1)
      (regs := Function.update (Function.update regs rInPos (p + 1)) rAux2 0) (out := []) rfl hok2
    have haux1Eq : (Function.update (Function.update regs rInPos (p + 1)) rAux2 0) rAux1 = b := by
      simp [hbReg]
    rw [haux1Eq] at h6
    set regs3 := Function.update (Function.update (Function.update regs rInPos (p + 1)) rAux2 0) rCnt b
    have hok3 : RegsOk z regs3 := regsOk_update hok2 rCnt b (by have := hok rAux1; omega)
    have hpre : FRun z ⟨.witLitSign lit clSat, p, regs, []⟩
        ⟨.witLitBitLoop lit clSat sign false, p + 1, regs3, []⟩ :=
      .step h1 (.step h2' (.step h3 (.step h4 (.step h5 (.single h6)))))
    have hslice : (z.drop p).take (endX - p) = sign :: (z.drop (p + 1)).take (endX - (p + 1)) := by
      have : endX - p = (endX - (p + 1)) + 1 := by omega
      rw [this, List.drop_eq_getElem_cons hltZ, List.take_succ_cons]
    have hrestLen : ((z.drop (p + 1)).take (endX - (p + 1))).length = endX - (p + 1) := by
      rw [List.length_take, List.length_drop]; omega
    rw [hslice, decodeLit3, hrestLen]
    -- Case split on whether `wLen = 0` or `0 < wLen` for `witLitBitLoop_run`
    by_cases hw0 : wLen = 0
    · -- If `wLen = 0`, we handle the first bit manually (since `acc = 0 < wLen` fails when `wLen = 0`)
      -- Wait: `witLitBitLoop_run` needs `acc < wLen` when `ov = false`, so let's handle `wLen = 0` directly:
      -- At `witLitBitLoop`, `rCnt = b ≥ 1`, so it reads bit 0, shifts `0` to `bit0 ≥ 0 = wLen`, zeros `rAux2`, sets `ov = true`!
      by_cases hbLe : b ≤ endX - (p + 1)
      · simp only [hbLe, ↓reduceIte]
        have hlt1 : p + 1 < endX := by omega
        have hlt1Z : p + 1 < z.length := by omega
        have hstepA := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .witLitBitLoop lit clSat sign false) (inPos := p + 1) (regs := regs3) (out := []) rfl hok3
        have hbne : regs3 rCnt ≠ 0 := by simp [regs3]; omega
        simp only [hbne, ↓reduceIte] at hstepA
        have hstepB := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .witLitBitBounds lit clSat sign false) (inPos := p + 1) (regs := regs3) (out := []) rfl hok3
        have h3in : regs3 rInPos = p + 1 := by simp [regs3]
        have h3ex : regs3 rEndX = endX := by simp [regs3, hexReg]
        rw [h3in, h3ex, Nat.compare_eq_lt.mpr hlt1] at hstepB
        have hstepC := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .witLitBitRead lit clSat sign false) (inPos := p + 1) (regs := regs3) (out := []) rfl hok3
        rw [List.getElem?_eq_getElem hlt1Z] at hstepC
        set bit0 := z[p + 1]
        have hstepC' : fSatMachine.StepBound z (Bnd z)
            ⟨.witLitBitRead lit clSat sign false, p + 1, regs3, []⟩
            ⟨.witLitBitStep lit clSat sign false bit0, p + 1, regs3, []⟩ := by
          cases hb0 : z[p + 1] <;> simpa [bit0, hb0] using hstepC
        have hstepD := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .witLitBitStep lit clSat sign false bit0) (inPos := p + 1) (regs := regs3) (out := []) rfl hok3
        have hmin2 : min z.length (p + 1 + 1) = p + 2 := by omega
        simp only [TapeMove.applyClamped, hmin2] at hstepD
        have hstepE := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .witLitBitIncIn lit clSat sign false bit0) (inPos := p + 2) (regs := regs3) (out := []) rfl hok3
          (by have := bound_ge z; omega)
        have h3in1 : regs3 rInPos + 1 = p + 2 := by omega
        rw [h3in1] at hstepE
        have hok4 := regsOk_update hok3 rInPos (p + 2) (by have := bound_ge z; omega)
        have hstepF := RegMachine.StepBound.decPos (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .witLitBitDecCnt lit clSat sign false bit0) (inPos := p + 2)
          (regs := Function.update regs3 rInPos (p + 2)) (out := []) rfl hok4 (by simp [regs3]; omega)
        simp only [Function.update_of_ne (by decide : rCnt ≠ rInPos)] at hstepF
        have h3cnt : regs3 rCnt = b := by simp [regs3]
        rw [h3cnt] at hstepF
        set regs4 := Function.update (Function.update regs3 rInPos (p + 2)) rCnt (b - 1)
        have hok5 : RegsOk z regs4 := regsOk_update hok4 rCnt (b - 1) (by have := hok rAux1; omega)
        have hstepG := RegMachine.StepBound.shiftLeftAdd (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .witLitBitShift lit clSat sign bit0) (inPos := p + 2) (regs := regs4) (out := []) rfl hok5
          (by simp [regs4, regs3]; have := bound_ge z; cases bit0 <;> simp <;> omega)
        have h4aux : regs4 rAux2 = 0 := by simp [regs4, regs3]
        rw [h4aux] at hstepG
        set regs5 := Function.update regs4 rAux2 (2 * 0 + bit0.toNat)
        have hok6 : RegsOk z regs5 := regsOk_update hok5 rAux2 (2 * 0 + bit0.toNat) (by have := bound_ge z; cases bit0 <;> simp <;> omega)
        have hstepH := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .witLitBitCheckOv lit clSat sign) (inPos := p + 2) (regs := regs5) (out := []) rfl hok6
        have h5tail : regs5 rTail = 0 := by simp [regs5, regs4, regs3, hwReg, hw0]
        rw [h5tail] at hstepH
        have hcmpGe : (match compare (regs5 rAux2) 0 with
            | .lt => FSatState.witLitBitLoop lit clSat sign false
            | .eq => .witLitBitZeroOv lit clSat sign
            | .gt => .witLitBitZeroOv lit clSat sign) = .witLitBitZeroOv lit clSat sign := by
          cases h : compare (regs5 rAux2) 0
          · exfalso; have := Nat.compare_eq_lt.mp h; omega
          · rfl
          · rfl
        rw [hcmpGe] at hstepH
        have hstepI := RegMachine.StepBound.zero (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .witLitBitZeroOv lit clSat sign) (inPos := p + 2) (regs := regs5) (out := []) rfl hok6
        set regs6 := Function.update regs5 rAux2 0
        have hok7 : RegsOk z regs6 := regsOk_update hok6 rAux2 0 (by have := bound_ge z; omega)
        have hloop := witLitBitLoop_run z lit clSat sign endX posTail wLen hex hptw (b - 1)
          (p + 2) true 0 regs6 (by omega) hok7
          (by simp [regs6, regs5, regs4]) (by simp [regs6, regs5, regs4, regs3, hexReg])
          (by simp [regs6, regs5, regs4, regs3, hptReg]) (by simp [regs6, regs5, regs4, regs3, hwReg])
          (by simp [regs6, regs5, regs4]) (fun h => by cases h)
        have hremOk : p + 2 + (b - 1) ≤ endX := by omega
        simp only [hremOk, ↓reduceDIte, Bool.true_or, ↓reduceIte] at hloop
        obtain ⟨regs', hok', hin', _, hoth', hrun'⟩ := hloop
        have hpEq : p + 2 + (b - 1) = p + b + 1 := by omega
        rw [hpEq] at hin' hrun'
        have hevalFalse : evalLit3 (z.drop posTail) (sign, ofBitsMSB (((z.drop (p + 1)).take (endX - (p + 1))).take b)) = false := by
          unfold evalLit3
          have hlenDrop : (z.drop posTail).length = 0 := by rw [List.length_drop]; omega
          rw [List.getElem?_eq_none (by omega)]
        rw [hevalFalse, Bool.or_false]
        refine ⟨regs', hok', hin',
          by rw [hoth' rEndX (by decide) (by decide) (by decide)]; simp [regs6, regs5, regs4, regs3, hexReg],
          by rw [hoth' rPosTail (by decide) (by decide) (by decide)]; simp [regs6, regs5, regs4, regs3, hptReg],
          by rw [hoth' rTail (by decide) (by decide) (by decide)]; simp [regs6, regs5, regs4, regs3, hwReg],
          by rw [hoth' rAux1 (by decide) (by decide) (by decide)]; simp [regs6, regs5, regs4, regs3, hbReg],
          by omega, ?_, ?_⟩
        · rw [List.drop_take, List.drop_drop]
          congr 1
          · omega
          · congr 1; omega
        · exact hpre.trans (.step hstepA (.step hstepB (.step hstepC' (.step hstepD
            (.step hstepE (.step hstepF (.step hstepG (.step hstepH (.step hstepI hrun')))))))))
      · simp only [hbLe, ↓reduceIte]
        -- `p + 1 + b > endX`: loop hits `p = endX` and jumps to `failRewind`!
        -- Wait: handle `p + 1 = endX` vs `p + 1 < endX` via `witLitBitLoop_run` after 1 step or immediately!
        by_cases h1e : p + 1 < endX
        · -- Same 1 step to set `ov = true`, then `witLitBitLoop_run` hits `¬(p + 2 + (b - 1) ≤ endX)`
          have hlt1Z : p + 1 < z.length := by omega
          have hstepA := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witLitBitLoop lit clSat sign false) (inPos := p + 1) (regs := regs3) (out := []) rfl hok3
          have hbne : regs3 rCnt ≠ 0 := by simp [regs3]; omega
          simp only [hbne, ↓reduceIte] at hstepA
          have hstepB := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witLitBitBounds lit clSat sign false) (inPos := p + 1) (regs := regs3) (out := []) rfl hok3
          have h3in : regs3 rInPos = p + 1 := by simp [regs3]
          have h3ex : regs3 rEndX = endX := by simp [regs3, hexReg]
          rw [h3in, h3ex, Nat.compare_eq_lt.mpr h1e] at hstepB
          have hstepC := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witLitBitRead lit clSat sign false) (inPos := p + 1) (regs := regs3) (out := []) rfl hok3
          rw [List.getElem?_eq_getElem hlt1Z] at hstepC
          set bit0 := z[p + 1]
          have hstepC' : fSatMachine.StepBound z (Bnd z)
              ⟨.witLitBitRead lit clSat sign false, p + 1, regs3, []⟩
              ⟨.witLitBitStep lit clSat sign false bit0, p + 1, regs3, []⟩ := by
            cases hb0 : z[p + 1] <;> simpa [bit0, hb0] using hstepC
          have hstepD := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witLitBitStep lit clSat sign false bit0) (inPos := p + 1) (regs := regs3) (out := []) rfl hok3
          have hmin2 : min z.length (p + 1 + 1) = p + 2 := by omega
          simp only [TapeMove.applyClamped, hmin2] at hstepD
          have hstepE := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witLitBitIncIn lit clSat sign false bit0) (inPos := p + 2) (regs := regs3) (out := []) rfl hok3
            (by have := bound_ge z; omega)
          have h3in1 : regs3 rInPos + 1 = p + 2 := by omega
          rw [h3in1] at hstepE
          have hok4 := regsOk_update hok3 rInPos (p + 2) (by have := bound_ge z; omega)
          have hstepF := RegMachine.StepBound.decPos (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witLitBitDecCnt lit clSat sign false bit0) (inPos := p + 2)
            (regs := Function.update regs3 rInPos (p + 2)) (out := []) rfl hok4 (by simp [regs3]; omega)
          simp only [Function.update_of_ne (by decide : rCnt ≠ rInPos)] at hstepF
          have h3cnt : regs3 rCnt = b := by simp [regs3]
          rw [h3cnt] at hstepF
          set regs4 := Function.update (Function.update regs3 rInPos (p + 2)) rCnt (b - 1)
          have hok5 : RegsOk z regs4 := regsOk_update hok4 rCnt (b - 1) (by have := hok rAux1; omega)
          have hstepG := RegMachine.StepBound.shiftLeftAdd (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witLitBitShift lit clSat sign bit0) (inPos := p + 2) (regs := regs4) (out := []) rfl hok5
            (by simp [regs4, regs3]; have := bound_ge z; cases bit0 <;> simp <;> omega)
          have h4aux : regs4 rAux2 = 0 := by simp [regs4, regs3]
          rw [h4aux] at hstepG
          set regs5 := Function.update regs4 rAux2 (2 * 0 + bit0.toNat)
          have hok6 : RegsOk z regs5 := regsOk_update hok5 rAux2 (2 * 0 + bit0.toNat) (by have := bound_ge z; cases bit0 <;> simp <;> omega)
          have hstepH := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witLitBitCheckOv lit clSat sign) (inPos := p + 2) (regs := regs5) (out := []) rfl hok6
          have h5tail : regs5 rTail = 0 := by simp [regs5, regs4, regs3, hwReg, hw0]
          rw [h5tail] at hstepH
          have hcmpGe : (match compare (regs5 rAux2) 0 with
              | .lt => FSatState.witLitBitLoop lit clSat sign false
              | .eq => .witLitBitZeroOv lit clSat sign
              | .gt => .witLitBitZeroOv lit clSat sign) = .witLitBitZeroOv lit clSat sign := by
            cases h : compare (regs5 rAux2) 0
            · exfalso; have := Nat.compare_eq_lt.mp h; omega
            · rfl
            · rfl
          rw [hcmpGe] at hstepH
          have hstepI := RegMachine.StepBound.zero (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witLitBitZeroOv lit clSat sign) (inPos := p + 2) (regs := regs5) (out := []) rfl hok6
          set regs6 := Function.update regs5 rAux2 0
          have hok7 : RegsOk z regs6 := regsOk_update hok6 rAux2 0 (by have := bound_ge z; omega)
          have hloop := witLitBitLoop_run z lit clSat sign endX posTail wLen hex hptw (b - 1)
            (p + 2) true 0 regs6 (by omega) hok7
            (by simp [regs6, regs5, regs4]) (by simp [regs6, regs5, regs4, regs3, hexReg])
            (by simp [regs6, regs5, regs4, regs3, hptReg]) (by simp [regs6, regs5, regs4, regs3, hwReg])
            (by simp [regs6, regs5, regs4]) (fun h => by cases h)
          have hnotrem : ¬ (p + 2 + (b - 1) ≤ endX) := by omega
          simp only [hnotrem, ↓reduceDIte] at hloop
          obtain ⟨cHalt, hfail, hhalt, hout⟩ := hloop
          exact ⟨cHalt, hpre.trans (.step hstepA (.step hstepB (.step hstepC' (.step hstepD
            (.step hstepE (.step hstepF (.step hstepG (.step hstepH (.step hstepI hfail))))))))), hhalt, hout⟩
        · have heqEnd : p + 1 = endX := by omega
          have hstepA := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witLitBitLoop lit clSat sign false) (inPos := p + 1) (regs := regs3) (out := []) rfl hok3
          have hbne : regs3 rCnt ≠ 0 := by simp [regs3]; omega
          simp only [hbne, ↓reduceIte] at hstepA
          have hstepB := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witLitBitBounds lit clSat sign false) (inPos := p + 1) (regs := regs3) (out := []) rfl hok3
          have h3in : regs3 rInPos = endX := by simp [regs3, heqEnd]
          have h3ex : regs3 rEndX = endX := by simp [regs3, hexReg]
          simp only [h3in, h3ex, Nat.compare_eq_eq.mpr rfl] at hstepB
          obtain ⟨cHalt, hfail, hhalt, hout⟩ := failRewind_run z (p + 1) (by omega) regs3 hok3 (by simp [regs3])
          exact ⟨cHalt, hpre.trans (.step hstepA (.step hstepB hfail)), hhalt, hout⟩
    · -- `0 < wLen`: directly invoke `witLitBitLoop_run`!
      have hloop := witLitBitLoop_run z lit clSat sign endX posTail wLen hex hptw b
        (p + 1) false 0 regs3 (by omega) hok3
        (by simp [regs3]) (by simp [regs3, hexReg]) (by simp [regs3, hptReg])
        (by simp [regs3, hwReg]) (by simp [regs3]) (fun _ => ⟨by omega, by simp [regs3]⟩)
      by_cases hbLe : b ≤ endX - (p + 1)
      · have hremOk : p + 1 + b ≤ endX := by omega
        simp only [hbLe, ↓reduceIte]
        simp only [hremOk, ↓reduceDIte, Bool.false_or] at hloop
        obtain ⟨regs', hok', hin', _, hoth', hrun'⟩ := hloop
        have hbitsEq : ((z.drop (p + 1)).take (endX - (p + 1))).take b = (z.drop (p + 1)).take b := by
          rw [List.take_take, Nat.min_eq_left hbLe]
        have hvalEq : ofBitsMSB (((z.drop (p + 1)).take (endX - (p + 1))).take b) =
            horner 0 ((z.drop (p + 1)).take b) := by
          rw [hbitsEq]; rfl
        have hpEq : p + 1 + b = p + b + 1 := by omega
        rw [hpEq] at hin' hrun'
        have hrestEq : ((z.drop (p + 1)).take (endX - (p + 1))).drop b =
            (z.drop (p + b + 1)).take (endX - (p + b + 1)) := by
          rw [List.drop_take, List.drop_drop]
          have h1' : endX - (p + 1) - b = endX - (p + b + 1) := by omega
          have h2' : p + 1 + b = p + b + 1 := by omega
          rw [h1', h2']
        rw [hvalEq]
        set val := horner 0 ((z.drop (p + 1)).take b)
        by_cases hskip : clSat || decide (wLen ≤ val)
        · simp only [hskip, ↓reduceIte] at hrun'
          have hclEq : (clSat || evalLit3 (z.drop posTail) (sign, val)) = clSat := by
            cases clSat with
            | true => simp
            | false =>
                simp only [Bool.false_or, decide_eq_true_eq] at hskip ⊢
                unfold evalLit3
                rw [List.getElem?_eq_none (by rw [List.length_drop]; omega)]
          rw [hclEq]
          exact ⟨regs', hok', hin',
            by rw [hoth' rEndX (by decide) (by decide) (by decide)]; simp [regs3, hexReg],
            by rw [hoth' rPosTail (by decide) (by decide) (by decide)]; simp [regs3, hptReg],
            by rw [hoth' rTail (by decide) (by decide) (by decide)]; simp [regs3, hwReg],
            by rw [hoth' rAux1 (by decide) (by decide) (by decide)]; simp [regs3, hbReg],
            by omega, hrestEq, hpre.trans hrun'⟩
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hrun'
          have hclFalse : clSat = false := by cases clSat <;> simp at hskip ⊢
          have hvalLt : val < wLen := by
            simp only [hclFalse, Bool.false_or, decide_eq_true_eq, not_le] at hskip
            exact hskip
          obtain ⟨hauxVal, hrunLoop⟩ := hrun'
          -- Lookup `w[val] = z[posTail + val]`
          have hS1 := RegMachine.StepBound.copy (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witLitSavePos lit sign) (inPos := p + b + 1) (regs := regs') (out := []) rfl hok'
          rw [hin'] at hS1
          set regsS1 := Function.update regs' rSaved (p + b + 1)
          have hokS1 : RegsOk z regsS1 := regsOk_update hok' rSaved (p + b + 1) (by have := bound_ge z; omega)
          have hS2 := RegMachine.StepBound.add (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witLitAddTarget lit sign) (inPos := p + b + 1) (regs := regsS1) (out := []) rfl hokS1
            (by
              have ha : regsS1 rAux2 = val := by simp [regsS1, hauxVal]
              have hp' : regsS1 rPosTail = posTail := by
                simp only [regsS1, Function.update_of_ne (by decide : rPosTail ≠ rSaved)]
                rw [hoth' rPosTail (by decide) (by decide) (by decide)]; simp [regs3, hptReg]
              rw [ha, hp']; have := bound_ge z; omega)
          have hS1Aux : regsS1 rAux2 = val := by simp [regsS1, hauxVal]
          have hS1Pt : regsS1 rPosTail = posTail := by
            simp only [regsS1, Function.update_of_ne (by decide : rPosTail ≠ rSaved)]
            rw [hoth' rPosTail (by decide) (by decide) (by decide)]; simp [regs3, hptReg]
          rw [hS1Aux, hS1Pt] at hS2
          set target := val + posTail
          set regsS2 := Function.update regsS1 rAux2 target
          have hokS2 : RegsOk z regsS2 := regsOk_update hokS1 rAux2 target (by have := bound_ge z; omega)
          have hseek := witSeekTarget_run z lit sign target (by omega)
            (target - (p + b + 1)) (by omega) regsS2 hokS2
            (by simp [regsS2, regsS1, hin']; omega) (by simp [regsS2])
          have hsubT : target - (target - (p + b + 1)) = p + b + 1 := by omega
          rw [hsubT] at hseek
          set regsS3 := Function.update regsS2 rInPos target
          have hokS3 : RegsOk z regsS3 := regsOk_update hokS2 rInPos target (by have := bound_ge z; omega)
          have hltT : target < z.length := by omega
          have hRead := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .witLitReadW lit sign) (inPos := target) (regs := regsS3) (out := []) rfl hokS3
          rw [List.getElem?_eq_getElem hltT] at hRead
          set wBit := z[target]
          have hRead' : fSatMachine.StepBound z (Bnd z)
              ⟨.witLitReadW lit sign, target, regsS3, []⟩
              ⟨.witLitRestorePos lit (wBit == sign), target, regsS3, []⟩ := by
            cases hw : z[target] <;> simpa [wBit, hw] using hRead
          have hrestore := witRestorePos_run z lit (wBit == sign) (p + b + 1) (by omega)
            (target - (p + b + 1)) (by omega) regsS3 hokS3
            (by simp [regsS3]; omega) (by simp [regsS3, regsS2, regsS1])
          have haddT : p + b + 1 + (target - (p + b + 1)) = target := by omega
          rw [haddT] at hrestore
          set regsF := Function.update regsS3 rInPos (p + b + 1)
          have hokF : RegsOk z regsF := regsOk_update hokS3 rInPos (p + b + 1) (by have := bound_ge z; omega)
          have hevalEq : (clSat || evalLit3 (z.drop posTail) (sign, val)) = (wBit == sign) := by
            simp only [hclFalse, Bool.false_or, evalLit3]
            have hltDrop : val < (z.drop posTail).length := by rw [List.length_drop]; omega
            rw [List.getElem?_eq_getElem hltDrop, List.getElem_drop]
            have hidxEq : posTail + val = target := by omega
            simp only [hidxEq, wBit]
          rw [hevalEq]
          refine ⟨regsF, hokF, by simp [regsF],
            by simp only [regsF, regsS3, regsS2, regsS1,
                 Function.update_of_ne (by decide : rEndX ≠ rInPos),
                 Function.update_of_ne (by decide : rEndX ≠ rAux2),
                 Function.update_of_ne (by decide : rEndX ≠ rSaved)]
               rw [hoth' rEndX (by decide) (by decide) (by decide)]; simp [regs3, hexReg],
            by simp only [regsF, regsS3, regsS2, regsS1,
                 Function.update_of_ne (by decide : rPosTail ≠ rInPos),
                 Function.update_of_ne (by decide : rPosTail ≠ rAux2),
                 Function.update_of_ne (by decide : rPosTail ≠ rSaved)]
               rw [hoth' rPosTail (by decide) (by decide) (by decide)]; simp [regs3, hptReg],
            by simp only [regsF, regsS3, regsS2, regsS1,
                 Function.update_of_ne (by decide : rTail ≠ rInPos),
                 Function.update_of_ne (by decide : rTail ≠ rAux2),
                 Function.update_of_ne (by decide : rTail ≠ rSaved)]
               rw [hoth' rTail (by decide) (by decide) (by decide)]; simp [regs3, hwReg],
            by simp only [regsF, regsS3, regsS2, regsS1,
                 Function.update_of_ne (by decide : rAux1 ≠ rInPos),
                 Function.update_of_ne (by decide : rAux1 ≠ rAux2),
                 Function.update_of_ne (by decide : rAux1 ≠ rSaved)]
               rw [hoth' rAux1 (by decide) (by decide) (by decide)]; simp [regs3, hbReg],
            by omega, hrestEq,
            ((hpre.trans hrunLoop).trans (.step hS1 (.step hS2 hseek))).trans (.step hRead' hrestore)⟩
      · have hnotrem : ¬ (p + 1 + b ≤ endX) := by omega
        simp only [hbLe, ↓reduceIte]
        simp only [hnotrem, ↓reduceDIte] at hloop
        obtain ⟨cHalt, hfail, hhalt, hout⟩ := hloop
        exact ⟨cHalt, hpre.trans hfail, hhalt, hout⟩
  · have heq : p = endX := by omega
    subst heq
    simp only [Nat.sub_self, List.take_zero, decodeLit3]
    have hcmpFail : (match compare p p with
        | .lt => FSatState.witLitSignRead lit clSat
        | .eq => .failRewind | .gt => .failRewind) = .failRewind := by simp
    rw [hcmpFail] at h1
    obtain ⟨cHalt, hfail, hhalt, hout⟩ := failRewind_run z p (by omega) regs hok hin
    exact ⟨cHalt, .step h1 hfail, hhalt, hout⟩

private theorem decodeLit3_length_local {b : ℕ} {bs : Bits} {l : Lit3} {r : Bits}
    (h : decodeLit3 b bs = some (l, r)) : bs.length = b + 1 + r.length := by
  cases bs with
  | nil => simp [decodeLit3] at h
  | cons s rest =>
      simp only [decodeLit3] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        simp only [List.length_cons, List.length_drop]; omega
      · simp at h

private theorem decodeClauses3_fuel_indep_local {b : ℕ} (hb : 1 ≤ b) :
    ∀ n (bs : Bits), bs.length ≤ n → ∀ fuel1 fuel2,
      bs.length ≤ fuel1 → bs.length ≤ fuel2 →
      decodeClauses3 b fuel1 bs = decodeClauses3 b fuel2 bs := by
  intro n
  induction n with
  | zero =>
      intro bs hbs fuel1 fuel2 _ _
      cases bs with
      | nil => cases fuel1 <;> cases fuel2 <;> rfl
      | cons _ _ => simp at hbs
  | succ n ih =>
      intro bs hbs fuel1 fuel2 h1 h2
      cases bs with
      | nil => cases fuel1 <;> cases fuel2 <;> rfl
      | cons s rest =>
          cases fuel1 with
          | zero => simp at h1
          | succ f1 =>
              cases fuel2 with
              | zero => simp at h2
              | succ f2 =>
                  simp only [decodeClauses3, bind]
                  cases hd1 : decodeLit3 b (s :: rest) with
                  | none => rfl
                  | some p1 =>
                      rcases p1 with ⟨l1, r1⟩
                      simp only [Option.bind_some]
                      cases hd2 : decodeLit3 b r1 with
                      | none => rfl
                      | some p2 =>
                          rcases p2 with ⟨l2, r2⟩
                          simp only [Option.bind_some]
                          cases hd3 : decodeLit3 b r2 with
                          | none => rfl
                          | some p3 =>
                              rcases p3 with ⟨l3, r3⟩
                              simp only [Option.bind_some]
                              have hl1 := decodeLit3_length_local hd1
                              have hl2 := decodeLit3_length_local hd2
                              have hl3 := decodeLit3_length_local hd3
                              simp only [List.length_cons] at hl1 hbs h1 h2
                              rw [ih r3 (by omega) f1 f2 (by omega) (by omega)]

private theorem witClauseStart_run (z : Bits) (endX posTail wLen b : ℕ)
    (hpt1 : 1 ≤ posTail) (hex : endX < posTail) (hptw : posTail + wLen = z.length) (hb : 1 ≤ b) :
    ∀ (d : ℕ) (hd : d ≤ endX) (regs : Fin 11 → ℕ), RegsOk z regs →
      regs rInPos = endX - d → regs rEndX = endX →
      regs rPosTail = posTail → regs rTail = wLen → regs rAux1 = b →
      let body := (z.drop (endX - d)).take d
      ∃ cHalt, FRun z ⟨.witClauseStart, endX - d, regs, []⟩ cHalt ∧
        fSatMachine.prog cHalt.state = .halt ∧
        cHalt.output =
          if (match decodeClauses3 b body.length body with
              | some φ => φ.all (evalClause3 (z.drop posTail))
              | none => false) = true then
            false :: (z.drop 1).take (posTail - 1)
          else
            true :: z := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
      intro hd regs hok hin hexReg hptReg hwReg hbReg
      dsimp only
      have h1 := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .witClauseStart) (inPos := endX - d) (regs := regs) (out := []) rfl hok
      rw [hin, hexReg] at h1
      cases d with
      | zero =>
          simp only [Nat.sub_zero, List.take_zero, List.length_nil, decodeClauses3, List.all_nil,
            ↓reduceIte, Nat.compare_eq_eq.mpr rfl] at h1 ⊢
          obtain ⟨cHalt, h2, hhalt, hout⟩ :=
            okWitRewind_run z posTail hpt1 (by omega) endX (by omega) regs hok hin hptReg
          exact ⟨cHalt, .step h1 h2, hhalt, hout⟩
      | succ d =>
          set p := endX - (d + 1)
          have hpe : p < endX := by omega
          rw [Nat.compare_eq_lt.mpr hpe] at h1
          have hsub : endX - p = d + 1 := by omega
          set body := (z.drop p).take (d + 1)
          have hbodyLen : body.length = d + 1 := by
            simp only [body, List.length_take, List.length_drop]; omega
          have hbodyCons : ∃ s rest, body = s :: rest := by
            have hltZ : p < z.length := by omega
            refine ⟨z[p], (z.drop (p + 1)).take d, ?_⟩
            simp only [body, List.drop_eq_getElem_cons hltZ, List.take_succ_cons]
          -- Literal 0
          have hlit0 := witLit_run z 0 false endX posTail wLen b hex hptw hb p (by omega)
            regs hok hin hexReg hptReg hwReg hbReg
          rw [hsub] at hlit0
          cases hd0 : decodeLit3 b body with
          | none =>
              rw [hd0] at hlit0
              obtain ⟨cHalt, hfail, hhalt, hout⟩ := hlit0
              have hdecNone : decodeClauses3 b body.length body = none := by
                rcases hbodyCons with ⟨s, rest, hbe⟩
                rw [hbodyLen, hbe]
                simp only [decodeClauses3, bind]
                rw [← hbe, hd0]; rfl
              rw [hdecNone]
              exact ⟨cHalt, .step h1 hfail, hhalt, by simpa using hout⟩
          | some p0 =>
              rcases p0 with ⟨l0, r0⟩
              rw [hd0] at hlit0
              obtain ⟨regs1, hok1, hin1, hex1, hpt1', hw1, hb1, hp1Le, hr0Eq, hrun0⟩ := hlit0
              simp only [Bool.false_or] at hrun0
              have hnext0 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
                (q := .witLitNext 0 (evalLit3 (z.drop posTail) l0))
                (inPos := p + b + 1) (regs := regs1) (out := []) rfl hok1
              simp only [ite_self] at hnext0
              -- Literal 1
              have hlit1 := witLit_run z 1 (evalLit3 (z.drop posTail) l0) endX posTail wLen b hex hptw hb
                (p + b + 1) hp1Le regs1 hok1 hin1 hex1 hpt1' hw1 hb1
              rw [← hr0Eq] at hlit1
              cases hd1 : decodeLit3 b r0 with
              | none =>
                  rw [hd1] at hlit1
                  obtain ⟨cHalt, hfail, hhalt, hout⟩ := hlit1
                  have hdecNone : decodeClauses3 b body.length body = none := by
                    rcases hbodyCons with ⟨s, rest, hbe⟩
                    rw [hbodyLen, hbe]
                    simp only [decodeClauses3, bind]
                    rw [← hbe, hd0]; simp only [Option.bind_some, hd1]; rfl
                  rw [hdecNone]
                  exact ⟨cHalt, (RegMachine.RunsBound.step h1 hrun0).trans (.step hnext0 hfail), hhalt, by simpa using hout⟩
              | some p1 =>
                  rcases p1 with ⟨l1, r1⟩
                  rw [hd1] at hlit1
                  obtain ⟨regs2, hok2, hin2, hex2, hpt2', hw2, hb2, hp2Le, hr1Eq, hrun1⟩ := hlit1
                  have hnext1 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
                    (q := .witLitNext 1 (evalLit3 (z.drop posTail) l0 || evalLit3 (z.drop posTail) l1))
                    (inPos := p + b + 1 + b + 1) (regs := regs2) (out := []) rfl hok2
                  simp only [ite_self] at hnext1
                  -- Literal 2
                  have hlit2 := witLit_run z 2
                    (evalLit3 (z.drop posTail) l0 || evalLit3 (z.drop posTail) l1)
                    endX posTail wLen b hex hptw hb (p + b + 1 + b + 1) hp2Le
                    regs2 hok2 hin2 hex2 hpt2' hw2 hb2
                  rw [← hr1Eq] at hlit2
                  cases hd2 : decodeLit3 b r1 with
                  | none =>
                      rw [hd2] at hlit2
                      obtain ⟨cHalt, hfail, hhalt, hout⟩ := hlit2
                      have hdecNone : decodeClauses3 b body.length body = none := by
                        rcases hbodyCons with ⟨s, rest, hbe⟩
                        rw [hbodyLen, hbe]
                        simp only [decodeClauses3, bind]
                        rw [← hbe, hd0]; simp only [Option.bind_some, hd1, hd2]; rfl
                      rw [hdecNone]
                      exact ⟨cHalt, ((RegMachine.RunsBound.step h1 hrun0).trans (.step hnext0 hrun1)).trans (.step hnext1 hfail),
                        hhalt, by simpa using hout⟩
                  | some p2 =>
                      rcases p2 with ⟨l2, r2⟩
                      rw [hd2] at hlit2
                      obtain ⟨regs3, hok3, hin3, hex3, hpt3', hw3, hb3, hp3Le, hr2Eq, hrun2⟩ := hlit2
                      set clVal := evalClause3 (z.drop posTail) (l0, l1, l2)
                      have hclDef : (evalLit3 (z.drop posTail) l0 || evalLit3 (z.drop posTail) l1 ||
                          evalLit3 (z.drop posTail) l2) = clVal := rfl
                      rw [hclDef] at hrun2
                      have hdecStep : decodeClauses3 b body.length body =
                          (decodeClauses3 b r2.length r2).map ((l0, l1, l2) :: ·) := by
                        rcases hbodyCons with ⟨s, rest, hbe⟩
                        rw [hbodyLen, hbe]
                        simp only [decodeClauses3, bind]
                        rw [← hbe, hd0]; simp only [Option.bind_some, hd1, hd2]
                        have hl0 := decodeLit3_length_local hd0
                        have hl1 := decodeLit3_length_local hd1
                        have hl2 := decodeLit3_length_local hd2
                        rw [decodeClauses3_fuel_indep_local hb r2.length r2 le_rfl d r2.length (by omega) le_rfl]
                        cases decodeClauses3 b r2.length r2 <;> rfl
                      have hpreAll : FRun z ⟨.witClauseStart, p, regs, []⟩
                          ⟨.witLitNext 2 clVal, p + b + 1 + b + 1 + b + 1, regs3, []⟩ :=
                        ((RegMachine.RunsBound.step h1 hrun0).trans (.step hnext0 hrun1)).trans (.step hnext1 hrun2)
                      cases hcl : clVal with
                      | false =>
                          have hnext2 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
                            (q := .witLitNext 2 false) (inPos := p + b + 1 + b + 1 + b + 1)
                            (regs := regs3) (out := []) rfl hok3
                          simp only [ite_self] at hnext2
                          rw [hcl] at hpreAll
                          obtain ⟨cHalt, hfail, hhalt, hout⟩ :=
                            failRewind_run z (p + b + 1 + b + 1 + b + 1) (by omega) regs3 hok3 hin3
                          have hmatchFalse : (match decodeClauses3 b body.length body with
                              | some φ => φ.all (evalClause3 (z.drop posTail))
                              | none => false) = false := by
                            rw [hdecStep]
                            cases decodeClauses3 b r2.length r2 with
                            | none => rfl
                            | some φ => simp [clVal, hcl]
                          rw [hmatchFalse]
                          exact ⟨cHalt, hpreAll.trans (.step hnext2 hfail), hhalt, by simpa using hout⟩
                      | true =>
                          have hnext2 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
                            (q := .witLitNext 2 true) (inPos := p + b + 1 + b + 1 + b + 1)
                            (regs := regs3) (out := []) rfl hok3
                          simp only [ite_self] at hnext2
                          rw [hcl] at hpreAll
                          set d' := endX - (p + b + 1 + b + 1 + b + 1)
                          have hd'lt : d' < d + 1 := by omega
                          have hsub' : endX - d' = p + b + 1 + b + 1 + b + 1 := by omega
                          obtain ⟨cHalt, hrec, hhalt, hout⟩ :=
                            ih d' hd'lt (by omega) regs3 hok3 (by omega) hex3 hpt3' hw3 hb3
                          rw [hsub'] at hrec hout
                          have hr2Eq' : (z.drop (p + b + 1 + b + 1 + b + 1)).take d' = r2 := hr2Eq.symm
                          rw [hr2Eq'] at hout
                          have hmatchEq : (match decodeClauses3 b body.length body with
                              | some φ => φ.all (evalClause3 (z.drop posTail))
                              | none => false) =
                            (match decodeClauses3 b r2.length r2 with
                              | some φ => φ.all (evalClause3 (z.drop posTail))
                              | none => false) := by
                            rw [hdecStep]
                            cases decodeClauses3 b r2.length r2 with
                            | none => rfl
                            | some φ => simp [clVal, hcl]
                          rw [hmatchEq]
                          exact ⟨cHalt, hpreAll.trans (.step hnext2 hrec), hhalt, hout⟩

/-! ### Helper 4: Header Parsing (`readN`, `skipX`, `readD`) and Main Theorem -/

private theorem readN_run (z : Bits) (fb : Bool) (d : ℕ) (hd : d ≤ z.length)
    (regs : Fin 11 → ℕ) (hok : RegsOk z regs)
    (hin : regs rInPos = z.length - d) (hnLe : regs rN + d ≤ z.length) :
    match parseUnary (z.drop (z.length - d)) with
    | some (n, afterN) =>
        ∃ regs', RegsOk z regs' ∧
          regs' rInPos = z.length - afterN.length ∧
          regs' rN = regs rN + n ∧
          (∀ r, r ≠ rInPos → r ≠ rN → regs' r = regs r) ∧
          afterN = z.drop (z.length - afterN.length) ∧
          afterN.length < d ∧
          FRun z ⟨.readN fb, z.length - d, regs, []⟩
            ⟨.savePosX fb, z.length - afterN.length, regs', []⟩
    | none =>
        ∃ cHalt, FRun z ⟨.readN fb, z.length - d, regs, []⟩ cHalt ∧
          fSatMachine.prog cHalt.state = .halt ∧ cHalt.output = true :: z := by
  induction d generalizing regs with
  | zero =>
      simp only [Nat.sub_zero, List.drop_length, parseUnary] at hin ⊢
      have h1 := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .readN fb) (inPos := z.length) (regs := regs) (out := []) rfl hok
      rw [List.getElem?_eq_none le_rfl] at h1
      obtain ⟨cHalt, hfail, hhalt, hout⟩ := failRewind_run z z.length le_rfl regs hok hin
      exact ⟨cHalt, .step h1 hfail, hhalt, hout⟩
  | succ d ih =>
      have hlt : z.length - (d + 1) < z.length := by omega
      have hdrop : z.drop (z.length - (d + 1)) = z[z.length - (d + 1)] :: z.drop (z.length - d) := by
        have : z.length - d = z.length - (d + 1) + 1 := by omega
        rw [this, List.drop_eq_getElem_cons hlt]
      rw [hdrop]
      have h1 := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .readN fb) (inPos := z.length - (d + 1)) (regs := regs) (out := []) rfl hok
      rw [List.getElem?_eq_getElem hlt] at h1
      have hmin : min z.length (z.length - (d + 1) + 1) = z.length - d := by omega
      cases hb : z[z.length - (d + 1)] with
      | false =>
          rw [hb] at h1
          simp only [parseUnary]
          have h2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .readNZero fb) (inPos := z.length - (d + 1)) (regs := regs) (out := []) rfl hok
          simp only [TapeMove.applyClamped, hmin] at h2
          have h3 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .readNZeroIncIn fb) (inPos := z.length - d) (regs := regs) (out := []) rfl hok
            (by have := bound_ge z; omega)
          have hin1 : regs rInPos + 1 = z.length - d := by omega
          rw [hin1] at h3
          have hlen : (z.drop (z.length - d)).length = d := by rw [List.length_drop]; omega
          refine ⟨Function.update regs rInPos (z.length - d),
            regsOk_update hok rInPos (z.length - d) (by have := bound_ge z; omega),
            by simp [hlen], by simp, fun r hr1 _ => by simp [Function.update_of_ne hr1],
            by rw [hlen], by omega, ?_⟩
          rw [hlen]
          exact .step h1 (.step h2 (.single h3))
      | true =>
          rw [hb] at h1
          have h2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .readNOne fb) (inPos := z.length - (d + 1)) (regs := regs) (out := []) rfl hok
          simp only [TapeMove.applyClamped, hmin] at h2
          have h3 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .readNOneIncN fb) (inPos := z.length - d) (regs := regs) (out := []) rfl hok
            (by have := bound_ge z; omega)
          have hok1 := regsOk_update hok rN (regs rN + 1) (by have := bound_ge z; omega)
          have h4 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .readNOneIncIn fb) (inPos := z.length - d)
            (regs := Function.update regs rN (regs rN + 1)) (out := []) rfl hok1
            (by rw [Function.update_of_ne (by decide : rInPos ≠ rN)]; have := bound_ge z; omega)
          simp only [Function.update_of_ne (by decide : rInPos ≠ rN)] at h4
          have hin1 : regs rInPos + 1 = z.length - d := by omega
          rw [hin1] at h4
          set regs2 := Function.update (Function.update regs rN (regs rN + 1)) rInPos (z.length - d)
          have hok2 : RegsOk z regs2 := regsOk_update hok1 rInPos (z.length - d) (by have := bound_ge z; omega)
          have hrec := ih (by omega) regs2 hok2 (by simp [regs2])
            (by have hrn : regs2 rN = regs rN + 1 := (by simp [regs2]); omega)
          cases hu : parseUnary (z.drop (z.length - d)) with
          | none =>
              simp only [parseUnary, hu, Option.map_none] at hrec ⊢
              obtain ⟨cHalt, hfail, hhalt, hout⟩ := hrec
              exact ⟨cHalt, .step h1 (.step h2 (.step h3 (.step h4 hfail))), hhalt, hout⟩
          | some p =>
              rcases p with ⟨n, afterN⟩
              simp only [parseUnary, hu, Option.map_some] at hrec ⊢
              obtain ⟨regs', hok', hin', hn', hoth', ha', hlen', hrun'⟩ := hrec
              refine ⟨regs', hok', hin', by rw [hn']; simp [regs2]; omega,
                fun r hr1 hr2 => by rw [hoth' r hr1 hr2]; simp [regs2, Function.update_of_ne hr1, Function.update_of_ne hr2],
                ha', by omega, .step h1 (.step h2 (.step h3 (.step h4 hrun')))⟩

private theorem skipX_run (z : Bits) (fb : Bool) (rem : ℕ) :
    ∀ (p : ℕ) (hp : p ≤ z.length) (regs : Fin 11 → ℕ), RegsOk z regs →
      regs rInPos = p → regs rCnt = rem →
      if h : p + rem ≤ z.length then
        FRun z ⟨.skipX fb, p, regs, []⟩
          ⟨.saveEndX fb, p + rem,
            Function.update (Function.update regs rInPos (p + rem)) rCnt 0, []⟩
      else
        ∃ cHalt, FRun z ⟨.skipX fb, p, regs, []⟩ cHalt ∧
          fSatMachine.prog cHalt.state = .halt ∧ cHalt.output = true :: z := by
  induction rem with
  | zero =>
      intro p hp regs hok hin hcnt
      simp only [Nat.add_zero, hp, ↓reduceDIte]
      have h1 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .skipX fb) (inPos := p) (regs := regs) (out := []) rfl hok
      simp only [hcnt, ↓reduceIte] at h1
      have hupd : Function.update (Function.update regs rInPos p) rCnt 0 = regs := by
        funext r
        by_cases hr1 : r = rCnt
        · subst hr1; simp [hcnt]
        · by_cases hr2 : r = rInPos
          · subst hr2; simp [hin]
          · simp [Function.update_of_ne hr1, Function.update_of_ne hr2]
      rw [hupd]
      exact .single h1
  | succ rem ih =>
      intro p hp regs hok hin hcnt
      have h1 := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .skipX fb) (inPos := p) (regs := regs) (out := []) rfl hok
      simp only [hcnt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h1
      have h2 := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .skipXCheck fb) (inPos := p) (regs := regs) (out := []) rfl hok
      by_cases hlt : p < z.length
      · rw [List.getElem?_eq_getElem hlt] at h2
        have h2' : fSatMachine.StepBound z (Bnd z)
            ⟨.skipXCheck fb, p, regs, []⟩ ⟨.skipXStep fb, p, regs, []⟩ := by
          cases hb : z[p] <;> simpa [hb] using h2
        have h3 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .skipXStep fb) (inPos := p) (regs := regs) (out := []) rfl hok
        have hmin : min z.length (p + 1) = p + 1 := by omega
        simp only [TapeMove.applyClamped, hmin] at h3
        have h4 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .skipXIncIn fb) (inPos := p + 1) (regs := regs) (out := []) rfl hok
          (by have := bound_ge z; omega)
        rw [hin] at h4
        have hok1 := regsOk_update hok rInPos (p + 1) (by have := bound_ge z; omega)
        have h5 := RegMachine.StepBound.decPos (M := fSatMachine) (input := z) (B := Bnd z)
          (q := .skipXDecCnt fb) (inPos := p + 1)
          (regs := Function.update regs rInPos (p + 1)) (out := []) rfl hok1 (by simp [hcnt])
        simp only [Function.update_of_ne (by decide : rCnt ≠ rInPos), hcnt, Nat.add_sub_cancel] at h5
        set regs2 := Function.update (Function.update regs rInPos (p + 1)) rCnt rem
        have hok2 : RegsOk z regs2 := regsOk_update hok1 rCnt rem (by have := hok rCnt; omega)
        have hrec := ih (p + 1) (by omega) regs2 hok2 (by simp [regs2]) (by simp [regs2])
        by_cases hle : p + (rem + 1) ≤ z.length
        · have hle' : p + 1 + rem ≤ z.length := by omega
          simp only [hle, ↓reduceDIte]
          simp only [hle', ↓reduceDIte] at hrec
          have hpeq : p + 1 + rem = p + (rem + 1) := by omega
          have hupd : Function.update (Function.update regs2 rInPos (p + 1 + rem)) rCnt 0 =
              Function.update (Function.update regs rInPos (p + (rem + 1))) rCnt 0 := by
            funext r
            by_cases hr1 : r = rCnt
            · subst hr1; simp [regs2]
            · by_cases hr2 : r = rInPos
              · subst hr2; simp [regs2, hpeq]
              · simp [regs2, Function.update_of_ne hr1, Function.update_of_ne hr2]
          rw [hupd, hpeq] at hrec
          exact .step h1 (.step h2' (.step h3 (.step h4 (.step h5 hrec))))
        · have hle' : ¬ (p + 1 + rem ≤ z.length) := by omega
          simp only [hle, ↓reduceDIte]
          simp only [hle', ↓reduceDIte] at hrec
          obtain ⟨cHalt, hfail, hhalt, hout⟩ := hrec
          exact ⟨cHalt, .step h1 (.step h2' (.step h3 (.step h4 (.step h5 hfail)))), hhalt, hout⟩
      · have hnotle : ¬ (p + (rem + 1) ≤ z.length) := by omega
        simp only [hnotle, ↓reduceDIte]
        rw [List.getElem?_eq_none (by omega)] at h2
        obtain ⟨cHalt, hfail, hhalt, hout⟩ := failRewind_run z p hp regs hok hin
        exact ⟨cHalt, .step h1 (.step h2 hfail), hhalt, hout⟩

private theorem readD_run (z : Bits) (fb : Bool) (d : ℕ) (hd : d ≤ z.length)
    (regs : Fin 11 → ℕ) (hok : RegsOk z regs)
    (hin : regs rInPos = z.length - d) (hdLe : regs rD + d ≤ z.length) :
    match parseUnary (z.drop (z.length - d)) with
    | some (dv, tail) =>
        ∃ regs', RegsOk z regs' ∧
          regs' rInPos = z.length - tail.length ∧
          regs' rD = regs rD + dv ∧
          (∀ r, r ≠ rInPos → r ≠ rD → regs' r = regs r) ∧
          tail = z.drop (z.length - tail.length) ∧
          tail.length < d ∧
          FRun z ⟨.readD fb, z.length - d, regs, []⟩
            ⟨.savePosTail fb, z.length - tail.length, regs', []⟩
    | none =>
        ∃ cHalt, FRun z ⟨.readD fb, z.length - d, regs, []⟩ cHalt ∧
          fSatMachine.prog cHalt.state = .halt ∧ cHalt.output = true :: z := by
  induction d generalizing regs with
  | zero =>
      simp only [Nat.sub_zero, List.drop_length, parseUnary] at hin ⊢
      have h1 := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .readD fb) (inPos := z.length) (regs := regs) (out := []) rfl hok
      rw [List.getElem?_eq_none le_rfl] at h1
      obtain ⟨cHalt, hfail, hhalt, hout⟩ := failRewind_run z z.length le_rfl regs hok hin
      exact ⟨cHalt, .step h1 hfail, hhalt, hout⟩
  | succ d ih =>
      have hlt : z.length - (d + 1) < z.length := by omega
      have hdrop : z.drop (z.length - (d + 1)) = z[z.length - (d + 1)] :: z.drop (z.length - d) := by
        have : z.length - d = z.length - (d + 1) + 1 := by omega
        rw [this, List.drop_eq_getElem_cons hlt]
      rw [hdrop]
      have h1 := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .readD fb) (inPos := z.length - (d + 1)) (regs := regs) (out := []) rfl hok
      rw [List.getElem?_eq_getElem hlt] at h1
      have hmin : min z.length (z.length - (d + 1) + 1) = z.length - d := by omega
      cases hb : z[z.length - (d + 1)] with
      | false =>
          rw [hb] at h1
          simp only [parseUnary]
          have h2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .readDZero fb) (inPos := z.length - (d + 1)) (regs := regs) (out := []) rfl hok
          simp only [TapeMove.applyClamped, hmin] at h2
          have h3 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .readDZeroIncIn fb) (inPos := z.length - d) (regs := regs) (out := []) rfl hok
            (by have := bound_ge z; omega)
          have hin1 : regs rInPos + 1 = z.length - d := by omega
          rw [hin1] at h3
          have hlen : (z.drop (z.length - d)).length = d := by rw [List.length_drop]; omega
          refine ⟨Function.update regs rInPos (z.length - d),
            regsOk_update hok rInPos (z.length - d) (by have := bound_ge z; omega),
            by simp [hlen], by simp, fun r hr1 _ => by simp [Function.update_of_ne hr1],
            by rw [hlen], by omega, ?_⟩
          rw [hlen]
          exact .step h1 (.step h2 (.single h3))
      | true =>
          rw [hb] at h1
          have h2 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .readDOne fb) (inPos := z.length - (d + 1)) (regs := regs) (out := []) rfl hok
          simp only [TapeMove.applyClamped, hmin] at h2
          have h3 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .readDOneIncIn fb) (inPos := z.length - d) (regs := regs) (out := []) rfl hok
            (by have := bound_ge z; omega)
          have hin1 : regs rInPos + 1 = z.length - d := by omega
          rw [hin1] at h3
          have hok1 := regsOk_update hok rInPos (z.length - d) (by have := bound_ge z; omega)
          have h4 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .readDOneIncD fb) (inPos := z.length - d)
            (regs := Function.update regs rInPos (z.length - d)) (out := []) rfl hok1
            (by rw [Function.update_of_ne (by decide : rD ≠ rInPos)]; have := bound_ge z; omega)
          simp only [Function.update_of_ne (by decide : rD ≠ rInPos)] at h4
          set regs2 := Function.update (Function.update regs rInPos (z.length - d)) rD (regs rD + 1)
          have hok2 : RegsOk z regs2 := regsOk_update hok1 rD (regs rD + 1) (by have := bound_ge z; omega)
          have hrec := ih (by omega) regs2 hok2 (by simp [regs2])
            (by have hrd : regs2 rD = regs rD + 1 := (by simp [regs2]); omega)
          cases hu : parseUnary (z.drop (z.length - d)) with
          | none =>
              simp only [parseUnary, hu, Option.map_none] at hrec ⊢
              obtain ⟨cHalt, hfail, hhalt, hout⟩ := hrec
              exact ⟨cHalt, .step h1 (.step h2 (.step h3 (.step h4 hfail))), hhalt, hout⟩
          | some p =>
              rcases p with ⟨dv, tail⟩
              simp only [parseUnary, hu, Option.map_some] at hrec ⊢
              obtain ⟨regs', hok', hin', hd', hoth', ht', hlen', hrun'⟩ := hrec
              refine ⟨regs', hok', hin', by rw [hd']; simp [regs2]; omega,
                fun r hr1 hr2 => by rw [hoth' r hr1 hr2]; simp [regs2, Function.update_of_ne hr1, Function.update_of_ne hr2],
                ht', by omega, .step h1 (.step h2 (.step h3 (.step h4 hrun')))⟩

/-- Complete register-machine correctness theorem for `f_SAT`. -/
private theorem fSatMachine_correct (z : Bits) :
    ∃ cHalt : RegCfg 11 FSatState,
      fSatMachine.RunsBound z (Bnd z) (RegCfg.init fSatMachine.q0) cHalt ∧
      fSatMachine.prog cHalt.state = .halt ∧
      cHalt.output = f_SAT z := by
  have hok0 : RegsOk z (fun _ => 0) := fun _ => by dsimp only; have := bound_ge z; omega
  have hStart := RegMachine.StepBound.branchIn (M := fSatMachine) (input := z) (B := Bnd z)
    (q := .start) (inPos := 0) (regs := fun _ => 0) (out := []) rfl hok0
  cases z with
  | nil =>
      simp only [List.getElem?_nil] at hStart
      have hEmit := RegMachine.StepBound.moveIn (M := fSatMachine) (input := []) (B := Bnd [])
        (q := .emitEmpty) (inPos := 0) (regs := fun _ => 0) (out := []) rfl hok0
      exact ⟨_, .step hStart (.single hEmit), rfl, rfl⟩
  | cons fb rest =>
      set z := fb :: rest
      have hz0 : z[0]? = some fb := rfl
      rw [hz0] at hStart
      have hStart' : fSatMachine.StepBound z (Bnd z)
          (RegCfg.init fSatMachine.q0) ⟨.initHeader fb, 0, fun _ => 0, []⟩ := by
        cases fb <;> simpa [z, RegCfg.init, fSatMachine] using hStart
      have hInit1 := RegMachine.StepBound.moveIn (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .initHeader fb) (inPos := 0) (regs := fun _ => 0) (out := []) rfl hok0
      have hmin1 : min z.length 1 = 1 := by simp [z]
      simp only [TapeMove.applyClamped, Nat.zero_add, hmin1] at hInit1
      have hInit2 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
        (q := .readNOneIncIn fb) (inPos := 1) (regs := fun _ => 0) (out := []) rfl hok0
        (by have := bound_ge z; omega)
      set regs1 : Fin 11 → ℕ := Function.update (fun _ => 0) rInPos 1
      have hok1 : RegsOk z regs1 := regsOk_update hok0 rInPos 1 (by have := bound_ge z; omega)
      have hPre1 : FRun z (RegCfg.init fSatMachine.q0) ⟨.readN fb, 1, regs1, []⟩ :=
        .step hStart' (.step hInit1 (.single hInit2))
      have hsub1 : z.length - rest.length = 1 := by simp [z]
      have hdrop1 : z.drop 1 = rest := rfl
      -- Phase 1a: readN
      have hReadN := readN_run z fb rest.length (by simp [z]) regs1 hok1
        (by simp [regs1, hsub1]) (by simp [regs1, z])
      rw [hsub1, hdrop1] at hReadN
      cases huN : parseUnary rest with
      | none =>
          rw [huN] at hReadN
          obtain ⟨cHalt, hfail, hhalt, hout⟩ := hReadN
          have hpNone : parseHeader rest = none := by simp [parseHeader, parsePair, huN]
          have hfEq : f_SAT z = true :: z := by cases fb <;> simp [f_SAT, z, hpNone]
          exact ⟨cHalt, hPre1.trans hfail, hhalt, by rw [hout, hfEq]⟩
      | some pN =>
          rcases pN with ⟨n, afterN⟩
          rw [huN] at hReadN
          obtain ⟨regs2, hok2, hin2, hn2, hoth2, haN, haNlt, hrunN⟩ := hReadN
          simp only [regs1, Function.update_of_ne (by decide : rN ≠ rInPos), Nat.zero_add] at hn2
          set posX := z.length - afterN.length
          have hSpx := RegMachine.StepBound.copy (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .savePosX fb) (inPos := posX) (regs := regs2) (out := []) rfl hok2
          rw [hin2] at hSpx
          set regs3 := Function.update regs2 rPosX posX
          have hok3 : RegsOk z regs3 := regsOk_update hok2 rPosX posX (by have := bound_ge z; omega)
          have hScnt := RegMachine.StepBound.copy (M := fSatMachine) (input := z) (B := Bnd z)
            (q := .copyNToCnt fb) (inPos := posX) (regs := regs3) (out := []) rfl hok3
          have h3n : regs3 rN = n := by simp [regs3, hn2]
          rw [h3n] at hScnt
          set regs4 := Function.update regs3 rCnt n
          have hok4 : RegsOk z regs4 := regsOk_update hok3 rCnt n (by have := hok2 rN; omega)
          have hPre2 : FRun z (RegCfg.init fSatMachine.q0) ⟨.skipX fb, posX, regs4, []⟩ :=
            (hPre1.trans hrunN).trans (.step hSpx (.single hScnt))
          -- Phase 1b: skipX
          have hSkipX := skipX_run z fb n posX (by omega) regs4 hok4
            (by simp [regs4, regs3, hin2]) (by simp [regs4])
          by_cases hnLe : n ≤ afterN.length
          · have hpxn : posX + n ≤ z.length := by omega
            simp only [hpxn, ↓reduceDIte] at hSkipX
            set endX := posX + n
            set regs5 := Function.update (Function.update regs4 rInPos endX) rCnt 0
            have hok5 : RegsOk z regs5 :=
              regsOk_update (regsOk_update hok4 rInPos endX (by have := bound_ge z; omega)) rCnt 0
                (by have := bound_ge z; omega)
            have hSex := RegMachine.StepBound.copy (M := fSatMachine) (input := z) (B := Bnd z)
              (q := .saveEndX fb) (inPos := endX) (regs := regs5) (out := []) rfl hok5
            have h5in : regs5 rInPos = endX := by simp [regs5]
            rw [h5in] at hSex
            set regs6 := Function.update regs5 rEndX endX
            have hok6 : RegsOk z regs6 := regsOk_update hok5 rEndX endX (by have := bound_ge z; omega)
            have hPre3 : FRun z (RegCfg.init fSatMachine.q0) ⟨.readD fb, endX, regs6, []⟩ :=
              (hPre2.trans hSkipX).trans (.single hSex)
            -- Phase 1c: readD
            have hdropX : z.drop endX = afterN.drop n := by
              rw [haN, List.drop_drop]
            have hremLen : (afterN.drop n).length = z.length - endX := by
              rw [List.length_drop]; omega
            have hReadD := readD_run z fb (z.length - endX) (by omega) regs6 hok6
              (by simp [regs6, regs5]; omega)
              (by
                have h6d : regs6 rD = 0 := by
                  simp only [regs6, regs5, regs4, regs3,
                    Function.update_of_ne (by decide : rD ≠ rEndX),
                    Function.update_of_ne (by decide : rD ≠ rCnt),
                    Function.update_of_ne (by decide : rD ≠ rInPos),
                    Function.update_of_ne (by decide : rD ≠ rPosX)]
                  rw [hoth2 rD (by decide) (by decide)]; rfl
                rw [h6d]; omega)
            have hsubEx : z.length - (z.length - endX) = endX := by omega
            rw [hsubEx, hdropX] at hReadD
            cases huD : parseUnary (afterN.drop n) with
            | none =>
                rw [huD] at hReadD
                obtain ⟨cHalt, hfail, hhalt, hout⟩ := hReadD
                have hpNone : parseHeader rest = none := by
                  simp [parseHeader, parsePair, huN, hnLe, huD]
                have hfEq : f_SAT z = true :: z := by cases fb <;> simp [f_SAT, z, hpNone]
                exact ⟨cHalt, hPre3.trans hfail, hhalt, by rw [hout, hfEq]⟩
            | some pD =>
                rcases pD with ⟨dv, tail⟩
                rw [huD] at hReadD
                obtain ⟨regs7, hok7, hin7, hd7, hoth7, htailEq, htailLt, hrunD⟩ := hReadD
                have h6d : regs6 rD = 0 := by
                  simp only [regs6, regs5, regs4, regs3,
                    Function.update_of_ne (by decide : rD ≠ rEndX),
                    Function.update_of_ne (by decide : rD ≠ rCnt),
                    Function.update_of_ne (by decide : rD ≠ rInPos),
                    Function.update_of_ne (by decide : rD ≠ rPosX)]
                  rw [hoth2 rD (by decide) (by decide)]; rfl
                rw [h6d, Nat.zero_add] at hd7
                set posTail := z.length - tail.length
                have hSpt := RegMachine.StepBound.copy (M := fSatMachine) (input := z) (B := Bnd z)
                  (q := .savePosTail fb) (inPos := posTail) (regs := regs7) (out := []) rfl hok7
                rw [hin7] at hSpt
                set regs8 := Function.update regs7 rPosTail posTail
                have hok8 : RegsOk z regs8 := regsOk_update hok7 rPosTail posTail (by have := bound_ge z; omega)
                have hChkD := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
                  (q := .checkDPos fb) (inPos := posTail) (regs := regs8) (out := []) rfl hok8
                have h8d : regs8 rD = dv := by simp [regs8, hd7]
                rw [h8d] at hChkD
                have hPre4 := (hPre3.trans hrunD).trans (.step hSpt (.single hChkD))
                set x := afterN.take n
                have hxLen : x.length = n := by rw [List.length_take, Nat.min_eq_left hnLe]
                have hparseH : parseHeader rest = some (x, dv, tail) := by
                  simp [parseHeader, parsePair, huN, hnLe, huD, x]
                have hrestEq : rest = header x dv ++ tail :=
                  (parseHeader_eq_some_iff rest x dv tail).mp hparseH
                have hptEq : posTail = 1 + (header x dv).length := by
                  have hzl : z.length = 1 + (header x dv).length + tail.length := by
                    simp [z, hrestEq]; omega
                  omega
                have htakePt : z.take posTail = fb :: header x dv := by
                  have hlen : (fb :: header x dv).length = posTail := by simp [hptEq]; omega
                  have hzEq : z = (fb :: header x dv) ++ tail := by simp [z, hrestEq]
                  rw [hzEq, ← hlen, List.take_left]
                have hdrop1Take : (z.drop 1).take (posTail - 1) = header x dv := by
                  simp [z, hrestEq, hptEq]
                -- Useful register values in `regs8`:
                have h8in : regs8 rInPos = posTail := by simp [regs8, hin7]
                have h8n : regs8 rN = n := by
                  simp only [regs8, Function.update_of_ne (by decide : rN ≠ rPosTail)]
                  rw [hoth7 rN (by decide) (by decide)]
                  simp [regs6, regs5, regs4, regs3, hn2]
                have h8px : regs8 rPosX = posX := by
                  simp only [regs8, Function.update_of_ne (by decide : rPosX ≠ rPosTail)]
                  rw [hoth7 rPosX (by decide) (by decide)]
                  simp [regs6, regs5, regs4, regs3]
                have h8ex : regs8 rEndX = endX := by
                  simp only [regs8, Function.update_of_ne (by decide : rEndX ≠ rPosTail)]
                  rw [hoth7 rEndX (by decide) (by decide)]
                  simp [regs6]
                have h8pt : regs8 rPosTail = posTail := by simp [regs8]
                have h8tail : regs8 rTail = 0 := by
                  simp only [regs8, Function.update_of_ne (by decide : rTail ≠ rPosTail)]
                  rw [hoth7 rTail (by decide) (by decide)]
                  simp only [regs6, regs5, regs4, regs3,
                    Function.update_of_ne (by decide : rTail ≠ rEndX),
                    Function.update_of_ne (by decide : rTail ≠ rCnt),
                    Function.update_of_ne (by decide : rTail ≠ rInPos),
                    Function.update_of_ne (by decide : rTail ≠ rPosX)]
                  rw [hoth2 rTail (by decide) (by decide)]; rfl
                have h8aux1 : regs8 rAux1 = 0 := by
                  simp only [regs8, Function.update_of_ne (by decide : rAux1 ≠ rPosTail)]
                  rw [hoth7 rAux1 (by decide) (by decide)]
                  simp only [regs6, regs5, regs4, regs3,
                    Function.update_of_ne (by decide : rAux1 ≠ rEndX),
                    Function.update_of_ne (by decide : rAux1 ≠ rCnt),
                    Function.update_of_ne (by decide : rAux1 ≠ rInPos),
                    Function.update_of_ne (by decide : rAux1 ≠ rPosX)]
                  rw [hoth2 rAux1 (by decide) (by decide)]; rfl
                have h8aux2 : regs8 rAux2 = 0 := by
                  simp only [regs8, Function.update_of_ne (by decide : rAux2 ≠ rPosTail)]
                  rw [hoth7 rAux2 (by decide) (by decide)]
                  simp only [regs6, regs5, regs4, regs3,
                    Function.update_of_ne (by decide : rAux2 ≠ rEndX),
                    Function.update_of_ne (by decide : rAux2 ≠ rCnt),
                    Function.update_of_ne (by decide : rAux2 ≠ rInPos),
                    Function.update_of_ne (by decide : rAux2 ≠ rPosX)]
                  rw [hoth2 rAux2 (by decide) (by decide)]; rfl
                by_cases hdv0 : dv = 0
                · simp only [hdv0, ↓reduceIte] at hPre4
                  obtain ⟨cHalt, hfail, hhalt, hout⟩ :=
                    failRewind_run z posTail (by omega) regs8 hok8 h8in
                  have hfEq : f_SAT z = true :: z := by
                    cases fb <;> simp [f_SAT, z, hparseH, hdv0]
                  exact ⟨cHalt, hPre4.trans hfail, hhalt, by rw [hout, hfEq]⟩
                · simp only [hdv0, ↓reduceIte] at hPre4
                  have hdvPos : 1 ≤ dv := by omega
                  cases fb with
                  | false =>
                      -- Anchor branch!
                      simp only [Bool.false_eq_true, ↓reduceIte] at hPre4
                      have hScan := ancScan_run z tail.length (by omega) regs8 hok8
                        (by simpa [posTail] using h8in) (by rw [h8tail]; omega)
                      rw [← htailEq] at hScan
                      by_cases hall : isAllZero tail = true
                      · simp only [hall, ↓reduceIte] at hScan
                        set regs9 := Function.update (Function.update regs8 rInPos z.length) rTail tail.length
                        have hok9 : RegsOk z regs9 :=
                          regsOk_update (regsOk_update hok8 rInPos z.length (by have := bound_ge z; omega)) rTail tail.length
                            (by have := bound_ge z; omega)
                        have hScan' : FRun z ⟨.ancScan, posTail, regs8, []⟩ ⟨.ancCheckPow2, z.length, regs9, []⟩ := by
                          simpa [posTail, h8tail, regs9] using hScan
                        have hChkP := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
                          (q := .ancCheckPow2) (inPos := z.length) (regs := regs9) (out := []) rfl hok9
                        have h9tail : regs9 rTail = tail.length := by simp [regs9]
                        rw [h9tail] at hChkP
                        by_cases ht0 : tail.length = 0
                        · simp only [ht0, ↓reduceIte] at hChkP
                          obtain ⟨cHalt, hfail, hhalt, hout⟩ :=
                            failRewind_run z z.length le_rfl regs9 hok9 (by simp [regs9])
                          have hnePad : tail.length ≠ satPadLen x.length dv := by
                            unfold satPadLen; have := Nat.two_pow_pos (dv * Nat.clog 2 (x.length + 2)); omega
                          have hfEq : f_SAT z = true :: z := by
                            simp [f_SAT, z, hparseH, hnePad]
                          exact ⟨cHalt, (hPre4.trans hScan').trans (.step hChkP hfail), hhalt, by rw [hout, hfEq]⟩
                        · simp only [ht0, ↓reduceIte] at hChkP
                          have hPow := ancPow2Loop_run z tail.length (by omega) (by omega) 0 regs9 hok9
                            (by simp [regs9]) (by simp [regs9]) (by simp [regs9, h8aux1]) (by omega)
                          by_cases hexPow : ∃ m, tail.length = 2 ^ m
                          · simp only [hexPow, ↓reduceDIte, Nat.zero_add] at hPow
                            set m := hexPow.choose
                            have hmSpec : tail.length = 2 ^ m := hexPow.choose_spec
                            set regs10 := Function.update (Function.update regs9 rTail 0) rAux1 m
                            have hok10 : RegsOk z regs10 :=
                              regsOk_update (regsOk_update hok9 rTail 0 (by have := bound_ge z; omega)) rAux1 m
                                (by have : m < 2 ^ m := Nat.lt_two_pow_self; have := bound_ge z; omega)
                            have hCK1 := RegMachine.StepBound.copy (M := fSatMachine) (input := z) (B := Bnd z)
                              (q := .ancComputeK) (inPos := z.length) (regs := regs10) (out := []) rfl hok10
                            have h10n : regs10 rN = n := by simp [regs10, regs9, h8n]
                            rw [h10n] at hCK1
                            set regs11 := Function.update regs10 rCnt n
                            have hok11 : RegsOk z regs11 := regsOk_update hok10 rCnt n (by have := bound_ge z; omega)
                            have hCK2 := RegMachine.StepBound.inc (M := fSatMachine) (input := z) (B := Bnd z)
                              (q := .ancComputeKInc) (inPos := z.length) (regs := regs11) (out := []) rfl hok11
                              (by simp [regs11]; have := bound_ge z; omega)
                            simp only [regs11, Function.update_self] at hCK2
                            set regs12 := Function.update regs11 rCnt (n + 1)
                            have hok12 : RegsOk z regs12 := regsOk_update hok11 rCnt (n + 1) (by have := bound_ge z; omega)
                            have hLog := ancLogLoop_run z (n + 1) (by omega) 0 regs12 hok12
                              (by simp [regs12]) (by simp [regs12, regs11, regs10, regs9, h8aux2]) (by omega)
                            simp only [Nat.zero_add] at hLog
                            rw [bitLen_eq_clog2 (n + 1) (by omega)] at hLog
                            set regs13 := Function.update (Function.update regs12 rCnt 0) rAux2 (Nat.clog 2 (n + 2))
                            have hok13 : RegsOk z regs13 :=
                              regsOk_update (regsOk_update hok12 rCnt 0 (by have := bound_ge z; omega)) rAux2 (Nat.clog 2 (n + 2))
                                (by have hlt1 : Nat.clog 2 (n + 2) < 2 ^ Nat.clog 2 (n + 2) := Nat.lt_two_pow_self
                                    have hle2 : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2) := two_pow_clog2_le n
                                    have := bound_ge z; omega)
                            obtain ⟨cHalt, hMul, hhalt, hout⟩ :=
                              ancMulCheck_run z posTail (by omega) dv m (Nat.clog 2 (n + 2)) regs13 hok13
                                (by simp [regs13, regs12, regs11, regs10, regs9])
                                (by simp [regs13, regs12, regs11, regs10, regs9, h8pt])
                                (by simp [regs13, regs12, regs11, regs10, regs9, h8d])
                                (by simp [regs13, regs12, regs11, regs10])
                                (by simp [regs13])
                            have hiffPad : dv * Nat.clog 2 (n + 2) = m ↔ tail.length = satPadLen x.length dv := by
                              rw [hmSpec, satPadLen, hxLen]
                              constructor
                              · intro heq; rw [heq]
                              · intro heq; exact (Nat.pow_right_injective (by decide : 1 < 2) heq).symm
                            have hfEq : f_SAT z = if dv * Nat.clog 2 (n + 2) = m then z.take posTail else true :: z := by
                              simp only [f_SAT, z, hparseH, hdvPos, hall, true_and, ← hiffPad]
                              split_ifs
                              · exact htakePt.symm
                              · rfl
                            exact ⟨cHalt,
                              ((((hPre4.trans hScan').trans (.step hChkP hPow)).trans
                                (.step hCK1 (.single hCK2))).trans hLog).trans hMul,
                              hhalt, by rw [hout, hfEq]⟩
                          · simp only [hexPow, ↓reduceDIte] at hPow
                            obtain ⟨cHalt, hfail, hhalt, hout⟩ := hPow
                            have hnePad : tail.length ≠ satPadLen x.length dv := fun heq =>
                              hexPow ⟨dv * Nat.clog 2 (x.length + 2), heq⟩
                            have hfEq : f_SAT z = true :: z := by
                              simp [f_SAT, z, hparseH, hnePad]
                            exact ⟨cHalt, (hPre4.trans hScan').trans (.step hChkP hfail), hhalt, by rw [hout, hfEq]⟩
                      · simp only [hall, ↓reduceIte] at hScan
                        obtain ⟨cHalt, hfail, hhalt, hout⟩ := hScan
                        have hfEq : f_SAT z = true :: z := by simp [f_SAT, z, hparseH, hall]
                        exact ⟨cHalt, hPre4.trans hfail, hhalt, by rw [hout, hfEq]⟩
                  | true =>
                      -- Witness branch!
                      simp only [↓reduceIte] at hPre4
                      have hMeas := witMeasure_run z tail.length (by omega) regs8 hok8
                        (by simpa [posTail] using h8in) (by rw [h8tail]; omega)
                      set regs9 := Function.update (Function.update regs8 rInPos z.length) rTail tail.length
                      have hok9 : RegsOk z regs9 :=
                        regsOk_update (regsOk_update hok8 rInPos z.length (by have := bound_ge z; omega)) rTail tail.length
                          (by have := bound_ge z; omega)
                      have hMeas' : FRun z ⟨.witMeasure, posTail, regs8, []⟩ ⟨.witCheckWLen, z.length, regs9, []⟩ := by
                        simpa [posTail, h8tail, regs9] using hMeas
                      have hChkW := RegMachine.StepBound.cmp (M := fSatMachine) (input := z) (B := Bnd z)
                        (q := .witCheckWLen) (inPos := z.length) (regs := regs9) (out := []) rfl hok9
                      have h9tail : regs9 rTail = tail.length := by simp [regs9]
                      have h9n : regs9 rN = n := by simp [regs9, h8n]
                      rw [h9tail, h9n] at hChkW
                      by_cases hwLe : tail.length ≤ n
                      · have hcmpOk : (match compare tail.length n with
                            | .lt => FSatState.witSeekPosX | .eq => .witSeekPosX | .gt => .failRewind) = .witSeekPosX := by
                          cases h : compare tail.length n
                          · rfl
                          · rfl
                          · exfalso; have := Nat.compare_eq_gt.mp h; omega
                        rw [hcmpOk] at hChkW
                        have hSeek := witSeekPosX_run z posX (by omega) (z.length - posX) (by omega)
                          regs9 hok9 (by simp [regs9]; omega) (by simp [regs9, h8px])
                        have haddPx : posX + (z.length - posX) = z.length := by omega
                        rw [haddPx] at hSeek
                        set regs10 := Function.update regs9 rInPos posX
                        have hok10 : RegsOk z regs10 := regsOk_update hok9 rInPos posX (by have := bound_ge z; omega)
                        have hxSlice : (z.drop posX).take n = x := by
                          rw [← haN]
                        have hReadB := witReadB_run z endX (by omega) n (by omega) regs10 hok10
                          (by simp [regs10]; omega) (by simp [regs10, regs9, h8ex])
                          (by simp [regs10, regs9, h8aux1]; omega)
                        have hsubExN : endX - n = posX := by omega
                        rw [hsubExN, hxSlice] at hReadB
                        have hPre5 := ((hPre4.trans hMeas').trans (.step hChkW hSeek))
                        cases huB : parseUnary x with
                        | none =>
                            rw [huB] at hReadB
                            obtain ⟨cHalt, hfail, hhalt, hout⟩ := hReadB
                            have hevalF : evalSAT x tail = false := by simp [evalSAT, decodeCNF3, huB]
                            have hfEq : f_SAT z = true :: z := by simp [f_SAT, z, hparseH, hevalF]
                            exact ⟨cHalt, hPre5.trans hfail, hhalt, by rw [hout, hfEq]⟩
                        | some pB =>
                            rcases pB with ⟨b, body⟩
                            rw [huB] at hReadB
                            obtain ⟨regs11, hok11, hin11, hb11, hoth11, hbodyEq, hblen, hrunB⟩ := hReadB
                            have h10aux1 : regs10 rAux1 = 0 := by simp [regs10, regs9, h8aux1]
                            rw [h10aux1, Nat.zero_add] at hb11
                            have hChkB := RegMachine.StepBound.isZero (M := fSatMachine) (input := z) (B := Bnd z)
                              (q := .witCheckBPos) (inPos := endX - body.length) (regs := regs11) (out := []) rfl hok11
                            rw [hb11] at hChkB
                            by_cases hb0 : b = 0
                            · simp only [hb0, ↓reduceIte] at hChkB
                              obtain ⟨cHalt, hfail, hhalt, hout⟩ :=
                                failRewind_run z (endX - body.length) (by omega) regs11 hok11 hin11
                              have hevalF : evalSAT x tail = false := by
                                simp [evalSAT, decodeCNF3, huB, hb0]
                              have hfEq : f_SAT z = true :: z := by simp [f_SAT, z, hparseH, hevalF]
                              exact ⟨cHalt, (hPre5.trans hrunB).trans (.step hChkB hfail), hhalt, by rw [hout, hfEq]⟩
                            · simp only [hb0, ↓reduceIte] at hChkB
                              have hbPos : 1 ≤ b := by omega
                              obtain ⟨cHalt, hCl, hhalt, hout⟩ :=
                                witClauseStart_run z endX posTail tail.length b (by omega) (by omega) (by omega)
                                  hbPos body.length (by omega) regs11 hok11 hin11
                                  (by rw [hoth11 rEndX (by decide) (by decide)]; simp [regs10, regs9, h8ex])
                                  (by rw [hoth11 rPosTail (by decide) (by decide)]; simp [regs10, regs9, h8pt])
                                  (by rw [hoth11 rTail (by decide) (by decide)]; simp [regs10, regs9])
                                  hb11
                              rw [← hbodyEq, ← htailEq] at hout
                              have hevalEq : evalSAT x tail =
                                  match decodeClauses3 b body.length body with
                                  | some φ => φ.all (evalClause3 tail)
                                  | none => false := by
                                simp only [evalSAT, decodeCNF3, huB, bind, Option.bind_some, hbPos, ↓reduceIte]
                                cases decodeClauses3 b body.length body <;> rfl
                              have hfEq : f_SAT z =
                                  if (match decodeClauses3 b body.length body with
                                      | some φ => φ.all (evalClause3 tail)
                                      | none => false) = true then
                                    false :: (z.drop 1).take (posTail - 1)
                                  else true :: z := by
                                simp only [f_SAT, z, hparseH, hdvPos, hxLen, hwLe, true_and, hevalEq]
                                split_ifs
                                · rw [hdrop1Take]
                                · rfl
                              exact ⟨cHalt, (hPre5.trans hrunB).trans (.step hChkB hCl),
                                hhalt, by rw [hout, hfEq]⟩
                      · rw [Nat.compare_eq_gt.mpr (by omega)] at hChkW
                        obtain ⟨cHalt, hfail, hhalt, hout⟩ :=
                          failRewind_run z z.length le_rfl regs9 hok9 (by simp [regs9])
                        have hfEq : f_SAT z = true :: z := by
                          simp [f_SAT, z, hparseH, hxLen, hwLe]
                        exact ⟨cHalt, (hPre4.trans hMeas').trans (.step hChkW hfail),
                          hhalt, by rw [hout, hfEq]⟩
          · have hnotpxn : ¬ (posX + n ≤ z.length) := by omega
            simp only [hnotpxn, ↓reduceDIte] at hSkipX
            obtain ⟨cHalt, hfail, hhalt, hout⟩ := hSkipX
            have hpNone : parseHeader rest = none := by
              simp [parseHeader, parsePair, huN, hnLe]
            have hfEq : f_SAT z = true :: z := by cases fb <;> simp [f_SAT, z, hpNone]
            exact ⟨cHalt, hPre2.trans hfail, hhalt, by rw [hout, hfEq]⟩

end FSatLogSpace

/-- The complete invariant `f_SAT : Bits → Bits` is computable in deterministic logarithmic space (`FL`). -/
theorem f_SAT_in_FL : InFL f_SAT :=
  fSatMachine.compile_inFL f_SAT fSatMachine_correct

end Mathproof.FortnowGrochow
