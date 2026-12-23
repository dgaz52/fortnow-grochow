module

public import Canonization.Basic
public import Canonization.ArithmeticBounds
public import Canonization.OutputBounds
public import Canonization.Encodings
public import Canonization.OracleCombinators
public import Canonization.NPNormalForm
public import Canonization.PureMachines1
public import Canonization.PureMachines2
public import PlanarHom.OracleSubstitution
public import PlanarHom.ConstantMachines
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Binary 3-SAT, Polynomial-Time Verifier, and Cook–Levin Bridges

This file defines a concrete self-delimiting fixed-width binary encoding of 3-CNF
formulas (`SAT`), proves its codec round-trip and length properties, constructs a
concrete `PurePoly` verifier (`purePoly_satVerifier`, `sat_in_np`), and establishes
two helper bridges for Cook–Levin:
1. `purePoly_of_inFPO_emptyOracle`: `FP^∅ ⊆ PurePoly`.
2. `inNPO_exists_strict_exp_verifier`: strict witness-length normal form for `NP^A`.
-/

set_option backward.isDefEq.respectTransparency false

namespace Mathproof.FortnowGrochow

open PlanarHom.Complexity
open Turing Turing.TM2

/-! ## Section 1: Fixed-Width 3-CNF Encoding & `SAT` -/

/-- Literal `(sign, varIdx)`: satisfied by `w : Bits` iff `w[varIdx]? = some sign`. -/
abbrev Lit3 := Bool × ℕ
abbrev Clause3 := Lit3 × Lit3 × Lit3
abbrev CNF3 := List Clause3

/-- Fixed-width `b`-bit MSB-first binary encoding of `n` (mod `2^b`). -/
def toBitsMSB : ℕ → ℕ → Bits
  | 0, _ => []
  | b + 1, n => toBitsMSB b (n / 2) ++ [n % 2 == 1]

/-- MSB-first binary decoding (Horner's rule). -/
def ofBitsMSB : Bits → ℕ :=
  List.foldl (fun acc bit => 2 * acc + if bit then 1 else 0) 0

def encodeLit3 (b : ℕ) (l : Lit3) : Bits := l.1 :: toBitsMSB b l.2

def encodeClause3 (b : ℕ) (c : Clause3) : Bits :=
  encodeLit3 b c.1 ++ encodeLit3 b c.2.1 ++ encodeLit3 b c.2.2

/-- Self-delimiting fixed-width 3-CNF encoding with `b ≥ 1`:
`1^b 0 ++ concat (clauses.map (encodeClause3 b))`. -/
def encodeCNF3 (b : ℕ) (φ : CNF3) : Bits :=
  unary b ++ (φ.map (encodeClause3 b)).flatten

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

/-- Concrete binary 3-SAT language: formulas `x` satisfied by some assignment `w` of length `≤ |x|`. -/
def SAT : Set Bits :=
  { x | ∃ w : Bits, w.length ≤ x.length ∧ evalSAT x w = true }

@[simp] theorem toBitsMSB_length (b n : ℕ) : (toBitsMSB b n).length = b := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih => simp [toBitsMSB, ih]

theorem ofBitsMSB_append_singleton (u : Bits) (bit : Bool) :
    ofBitsMSB (u ++ [bit]) = 2 * ofBitsMSB u + if bit then 1 else 0 := by
  simp [ofBitsMSB, List.foldl_append]

theorem ofBitsMSB_toBitsMSB {b n : ℕ} (hn : n < 2 ^ b) :
    ofBitsMSB (toBitsMSB b n) = n := by
  induction b generalizing n with
  | zero =>
      have : n = 0 := by omega
      subst this
      rfl
  | succ b ih =>
      rw [toBitsMSB, ofBitsMSB_append_singleton]
      have hdiv : n / 2 < 2 ^ b := by
        rw [pow_succ'] at hn
        omega
      rw [ih hdiv]
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

@[simp] theorem encodeLit3_length (b : ℕ) (l : Lit3) :
    (encodeLit3 b l).length = b + 1 := by
  simp [encodeLit3]

@[simp] theorem encodeClause3_length (b : ℕ) (c : Clause3) :
    (encodeClause3 b c).length = 3 * (b + 1) := by
  simp [encodeClause3]
  omega

theorem encodeClauses3_flatten_length (b : ℕ) (φ : CNF3) :
    (φ.map (encodeClause3 b)).flatten.length = 3 * (b + 1) * φ.length := by
  induction φ with
  | nil => simp
  | cons c rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, encodeClause3_length,
        ih, List.length_cons]
      ring

theorem encodeCNF3_length (b : ℕ) (φ : CNF3) :
    (encodeCNF3 b φ).length = b + 1 + 3 * (b + 1) * φ.length := by
  rw [encodeCNF3, List.length_append, unary_length, encodeClauses3_flatten_length]

theorem decodeLit3_encodeLit3_append {b : ℕ} {l : Lit3} (hl : l.2 < 2 ^ b) (rest : Bits) :
    decodeLit3 b (encodeLit3 b l ++ rest) = some (l, rest) := by
  simp only [encodeLit3, List.cons_append, decodeLit3, List.length_append, toBitsMSB_length,
    Nat.le_add_right, ↓reduceIte, List.take_left', List.drop_left', ofBitsMSB_toBitsMSB hl]

theorem decodeClauses3_encodeClauses3 {b fuel : ℕ} {φ : CNF3}
    (hfuel : φ.length ≤ fuel)
    (hbound : ∀ c ∈ φ, c.1.2 < 2 ^ b ∧ c.2.1.2 < 2 ^ b ∧ c.2.2.2 < 2 ^ b) :
    decodeClauses3 b fuel (φ.map (encodeClause3 b)).flatten = some φ := by
  induction φ generalizing fuel with
  | nil =>
      cases fuel <;> rfl
  | cons c rest ih =>
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have hc := hbound c (List.mem_cons_self)
          have hrest : ∀ c' ∈ rest, c'.1.2 < 2 ^ b ∧ c'.2.1.2 < 2 ^ b ∧ c'.2.2.2 < 2 ^ b :=
            fun c' hm => hbound c' (List.mem_cons_of_mem c hm)
          have hbody : ((c :: rest).map (encodeClause3 b)).flatten =
              encodeLit3 b c.1 ++ (encodeLit3 b c.2.1 ++
                (encodeLit3 b c.2.2 ++ (rest.map (encodeClause3 b)).flatten)) := by
            simp [encodeClause3, List.append_assoc]
          rw [hbody]
          have hne : encodeLit3 b c.1 ++ (encodeLit3 b c.2.1 ++
              (encodeLit3 b c.2.2 ++ (rest.map (encodeClause3 b)).flatten)) =
              c.1.1 :: (toBitsMSB b c.1.2 ++ (encodeLit3 b c.2.1 ++
                (encodeLit3 b c.2.2 ++ (rest.map (encodeClause3 b)).flatten))) := rfl
          rw [hne]
          dsimp only [decodeClauses3]
          rw [← hne, decodeLit3_encodeLit3_append hc.1]
          simp only [bind, Option.bind_some]
          rw [decodeLit3_encodeLit3_append hc.2.1]
          simp only [Option.bind_some]
          rw [decodeLit3_encodeLit3_append hc.2.2]
          simp only [Option.bind_some]
          rw [ih (by simp at hfuel; omega) hrest]
          rfl

theorem decodeCNF3_encodeCNF3 {b : ℕ} (hb : 1 ≤ b) (φ : CNF3)
    (hbound : ∀ c ∈ φ, c.1.2 < 2 ^ b ∧ c.2.1.2 < 2 ^ b ∧ c.2.2.2 < 2 ^ b) :
    decodeCNF3 (encodeCNF3 b φ) = some (b, φ) := by
  unfold decodeCNF3 encodeCNF3
  rw [parseUnary_unary_append]
  simp only [bind, Option.bind_some, hb, ↓reduceIte]
  have hfuel : φ.length ≤ (φ.map (encodeClause3 b)).flatten.length := by
    rw [encodeClauses3_flatten_length]
    have : 1 ≤ 3 * (b + 1) := by omega
    calc φ.length = 1 * φ.length := (Nat.one_mul _).symm
      _ ≤ 3 * (b + 1) * φ.length := Nat.mul_le_mul_right _ this
  rw [decodeClauses3_encodeClauses3 hfuel hbound]
  rfl

theorem evalSAT_encodeCNF3 {b : ℕ} (hb : 1 ≤ b) (φ : CNF3)
    (hbound : ∀ c ∈ φ, c.1.2 < 2 ^ b ∧ c.2.1.2 < 2 ^ b ∧ c.2.2.2 < 2 ^ b) (w : Bits) :
    evalSAT (encodeCNF3 b φ) w = φ.all (evalClause3 w) := by
  simp [evalSAT, decodeCNF3_encodeCNF3 hb φ hbound]

/-! ## Section 2: `PurePoly` SAT Verifier & `sat_in_np` -/

def satVerifierFn (z : Bits) : Bits :=
  match parsePair z with
  | some (x, w) => [evalSAT x w]
  | none => [false]

section SatVerifierMachine

/-- LSB-first binary value of a bitstring. -/
def valLSB : Bits → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * valLSB bs

private theorem valLSB_reverse (bs : Bits) : valLSB bs.reverse = ofBitsMSB bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton u bit ih =>
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
        valLSB, ih, ofBitsMSB_append_singleton]
      omega

private theorem valLSB_replicate_true_append (r : ℕ) (bs : Bits) :
    valLSB (List.replicate r true ++ bs) + 1 = 2 ^ r * (valLSB bs + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
      simp only [List.replicate_succ, List.cons_append, valLSB, ↓reduceIte, pow_succ']
      calc 1 + 2 * valLSB (List.replicate r true ++ bs) + 1
          = 2 * (valLSB (List.replicate r true ++ bs) + 1) := by ring
        _ = 2 * (2 ^ r * (valLSB bs + 1)) := by rw [ih]
        _ = 2 * 2 ^ r * (valLSB bs + 1) := by ring

private theorem decodeLit3_length {b : ℕ} {bs : Bits} {l : Lit3} {r : Bits}
    (h : decodeLit3 b bs = some (l, r)) : bs.length = b + 1 + r.length := by
  cases bs with
  | nil => simp [decodeLit3] at h
  | cons s rest =>
      simp only [decodeLit3] at h
      split at h
      · rename_i hle
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        simp only [List.length_cons, List.length_drop]
        omega
      · simp at h

private theorem decodeClauses3_fuel_indep {b : ℕ} (hb : 1 ≤ b) :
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
                              have hl1 := decodeLit3_length hd1
                              have hl2 := decodeLit3_length hd2
                              have hl3 := decodeLit3_length hd3
                              simp only [List.length_cons] at hl1 hbs h1 h2
                              have hr3 : r3.length ≤ n := by omega
                              have hf1 : r3.length ≤ f1 := by omega
                              have hf2 : r3.length ≤ f2 := by omega
                              rw [ih r3 hr3 f1 f2 hf1 hf2]

/-- Direct evaluation of a sequence of encoded 3-CNF clauses. -/
def evalClauses3 (b : ℕ) (w : Bits) (bs : Bits) : Bool :=
  match decodeClauses3 b bs.length bs with
  | some φ => φ.all (evalClause3 w)
  | none => false

private theorem evalClauses3_nil (b : ℕ) (w : Bits) : evalClauses3 b w [] = true := rfl

private theorem evalClauses3_cons {b : ℕ} (hb : 1 ≤ b) (w : Bits) (s : Bool) (rest : Bits) :
    evalClauses3 b w (s :: rest) =
      match decodeLit3 b (s :: rest) with
      | some (l1, r1) =>
          match decodeLit3 b r1 with
          | some (l2, r2) =>
              match decodeLit3 b r2 with
              | some (l3, r3) =>
                  evalClause3 w (l1, l2, l3) && evalClauses3 b w r3
              | none => false
          | none => false
      | none => false := by
  unfold evalClauses3
  simp only [List.length_cons, decodeClauses3, bind]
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
              have hl1 := decodeLit3_length hd1
              have hl2 := decodeLit3_length hd2
              have hl3 := decodeLit3_length hd3
              have hlen : r3.length ≤ rest.length := by simp at hl1; omega
              rw [decodeClauses3_fuel_indep hb r3.length r3 le_rfl rest.length r3.length hlen le_rfl]
              cases decodeClauses3 b r3.length r3 with
              | none => simp
              | some φ => simp

inductive SatStack
  | io | sN | sX | sWsave | sW | sWtmp | sBsave | sBtmp
  | sIdx | sIdxTmp | sSign | sLitCnt | sClause
  deriving DecidableEq, Fintype

inductive SatLabel
  | readN | readX | saveW | restoreX
  | readB | checkBPos
  | clauseLoop | readLitBits | restoreB
  | dupW | restoreW
  | decSearch | decRestore | decPopW | evalCheckW
  | litFalseClearIdx | litFalseClearSign | litDoneClearIdx | litDoneClearW
  | litAdvance | clearClause
  | okClearB | okClearW | okEmit
  | failIo | failN | failX | failWsave | failW | failWtmp
  | failBsave | failBtmp | failIdx | failIdxTmp | failSign | failLitCnt | failClause
  | failEmit | halt
  deriving DecidableEq, Fintype

def satProg : SatLabel → Stmt (fun _ : SatStack => Bool) SatLabel (Option Bool)
  | .readN =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .sN (fun _ => true) (.goto (fun _ => .readN)))
            (.goto (fun _ => .readX)))
          (.goto (fun _ => .failIo)))
  | .readX =>
      .pop .sN (fun _ a => a)
        (.branch Option.isSome
          (.pop .io (fun _ a => a)
            (.branch Option.isSome
              (.push .sX (fun v => v.getD false) (.goto (fun _ => .readX)))
              (.goto (fun _ => .failIo))))
          (.goto (fun _ => .saveW)))
  | .saveW => transferStmt .io .sWsave .saveW .restoreX
  | .restoreX => transferStmt .sX .io .restoreX .readB
  | .readB =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .sBsave (fun _ => true) (.goto (fun _ => .readB)))
            (.goto (fun _ => .checkBPos)))
          (.goto (fun _ => .failIo)))
  | .checkBPos =>
      .peek .sBsave (fun _ a => a)
        (.branch Option.isSome
          (.goto (fun _ => .clauseLoop))
          (.goto (fun _ => .failIo)))
  | .clauseLoop =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.push .sSign (fun v => v.getD false)
            (.push .sLitCnt (fun _ => true)
              (.push .sLitCnt (fun _ => true)
                (.goto (fun _ => .readLitBits)))))
          (.goto (fun _ => .okClearB)))
  | .readLitBits =>
      .pop .sBsave (fun _ a => a)
        (.branch Option.isSome
          (.push .sBtmp (fun _ => true)
            (.pop .io (fun _ a => a)
              (.branch Option.isSome
                (.push .sIdx (fun v => v.getD false) (.goto (fun _ => .readLitBits)))
                (.goto (fun _ => .failIo)))))
          (.goto (fun _ => .restoreB)))
  | .restoreB => transferStmt .sBtmp .sBsave .restoreB .dupW
  | .dupW => dupStmt .sWsave .sW .sWtmp .dupW .restoreW
  | .restoreW => transferStmt .sWtmp .sWsave .restoreW .decSearch
  | .decSearch =>
      .pop .sIdx (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .sIdx (fun _ => false) (.goto (fun _ => .decRestore)))
            (.push .sIdxTmp (fun _ => true) (.goto (fun _ => .decSearch))))
          (.goto (fun _ => .evalCheckW)))
  | .decRestore => transferStmt .sIdxTmp .sIdx .decRestore .decPopW
  | .decPopW =>
      .pop .sW (fun _ a => a)
        (.branch Option.isSome
          (.goto (fun _ => .decSearch))
          (.goto (fun _ => .litFalseClearIdx)))
  | .evalCheckW =>
      .pop .sW (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.pop .sSign (fun _ a => a)
              (.branch (fun v => v.getD false)
                (.push .sClause (fun _ => true) (.goto (fun _ => .litDoneClearIdx)))
                (.goto (fun _ => .litDoneClearIdx))))
            (.pop .sSign (fun _ a => a)
              (.branch (fun v => v.getD false)
                (.goto (fun _ => .litDoneClearIdx))
                (.push .sClause (fun _ => true) (.goto (fun _ => .litDoneClearIdx))))))
          (.goto (fun _ => .litFalseClearIdx)))
  | .litFalseClearIdx => clearStmt .sIdx .litFalseClearIdx .litFalseClearSign
  | .litFalseClearSign => clearStmt .sSign .litFalseClearSign .litDoneClearIdx
  | .litDoneClearIdx => clearStmt .sIdxTmp .litDoneClearIdx .litDoneClearW
  | .litDoneClearW => clearStmt .sW .litDoneClearW .litAdvance
  | .litAdvance =>
      .pop .sLitCnt (fun _ a => a)
        (.branch Option.isSome
          (.pop .io (fun _ a => a)
            (.branch Option.isSome
              (.push .sSign (fun v => v.getD false) (.goto (fun _ => .readLitBits)))
              (.goto (fun _ => .failIo))))
          (.pop .sClause (fun _ a => a)
            (.branch Option.isSome
              (.goto (fun _ => .clearClause))
              (.goto (fun _ => .failIo)))))
  | .clearClause => clearStmt .sClause .clearClause .clauseLoop
  | .okClearB => clearStmt .sBsave .okClearB .okClearW
  | .okClearW => clearStmt .sWsave .okClearW .okEmit
  | .okEmit => .push .io (fun _ => true) (.load (fun _ => none) (.goto (fun _ => .halt)))
  | .failIo => clearStmt .io .failIo .failN
  | .failN => clearStmt .sN .failN .failX
  | .failX => clearStmt .sX .failX .failWsave
  | .failWsave => clearStmt .sWsave .failWsave .failW
  | .failW => clearStmt .sW .failW .failWtmp
  | .failWtmp => clearStmt .sWtmp .failWtmp .failBsave
  | .failBsave => clearStmt .sBsave .failBsave .failBtmp
  | .failBtmp => clearStmt .sBtmp .failBtmp .failIdx
  | .failIdx => clearStmt .sIdx .failIdx .failIdxTmp
  | .failIdxTmp => clearStmt .sIdxTmp .failIdxTmp .failSign
  | .failSign => clearStmt .sSign .failSign .failLitCnt
  | .failLitCnt => clearStmt .sLitCnt .failLitCnt .failClause
  | .failClause => clearStmt .sClause .failClause .failEmit
  | .failEmit => .push .io (fun _ => false) (.load (fun _ => none) (.goto (fun _ => .halt)))
  | .halt => .halt

def satStore (io sN sX sWsave sW sWtmp sBsave sBtmp sIdx sIdxTmp sSign sLitCnt sClause : Bits) :
    SatStack → Bits
  | .io => io
  | .sN => sN
  | .sX => sX
  | .sWsave => sWsave
  | .sW => sW
  | .sWtmp => sWtmp
  | .sBsave => sBsave
  | .sBtmp => sBtmp
  | .sIdx => sIdx
  | .sIdxTmp => sIdxTmp
  | .sSign => sSign
  | .sLitCnt => sLitCnt
  | .sClause => sClause

private theorem sat_halt (v : Bits) :
    Runs satProg ⟨some .halt, none, Function.update (fun _ => []) .io v⟩
      ⟨none, none, Function.update (fun _ => []) .io v⟩ 1 := by
  apply Runs.step
  rfl

private theorem sat_fail_run (v : Option Bool) (S : SatStack → Bits) :
    ∃ steps, Runs satProg ⟨some .failIo, v, S⟩
      ⟨none, none, Function.update (fun _ => []) .io [false]⟩ steps ∧
      steps = (S .io).length + (S .sN).length + (S .sX).length + (S .sWsave).length +
        (S .sW).length + (S .sWtmp).length + (S .sBsave).length + (S .sBtmp).length +
        (S .sIdx).length + (S .sIdxTmp).length + (S .sSign).length + (S .sLitCnt).length +
        (S .sClause).length + 15 := by
  have h1 := runs_clear satProg .io .failIo .failN rfl v S
  set S1 := Function.update S .io []
  have h2 := runs_clear satProg .sN .failN .failX rfl none S1
  set S2 := Function.update S1 .sN []
  have h3 := runs_clear satProg .sX .failX .failWsave rfl none S2
  set S3 := Function.update S2 .sX []
  have h4 := runs_clear satProg .sWsave .failWsave .failW rfl none S3
  set S4 := Function.update S3 .sWsave []
  have h5 := runs_clear satProg .sW .failW .failWtmp rfl none S4
  set S5 := Function.update S4 .sW []
  have h6 := runs_clear satProg .sWtmp .failWtmp .failBsave rfl none S5
  set S6 := Function.update S5 .sWtmp []
  have h7 := runs_clear satProg .sBsave .failBsave .failBtmp rfl none S6
  set S7 := Function.update S6 .sBsave []
  have h8 := runs_clear satProg .sBtmp .failBtmp .failIdx rfl none S7
  set S8 := Function.update S7 .sBtmp []
  have h9 := runs_clear satProg .sIdx .failIdx .failIdxTmp rfl none S8
  set S9 := Function.update S8 .sIdx []
  have h10 := runs_clear satProg .sIdxTmp .failIdxTmp .failSign rfl none S9
  set S10 := Function.update S9 .sIdxTmp []
  have h11 := runs_clear satProg .sSign .failSign .failLitCnt rfl none S10
  set S11 := Function.update S10 .sSign []
  have h12 := runs_clear satProg .sLitCnt .failLitCnt .failClause rfl none S11
  set S12 := Function.update S11 .sLitCnt []
  have h13 := runs_clear satProg .sClause .failClause .failEmit rfl none S12
  set S13 := Function.update S12 .sClause []
  have hS13 : S13 = fun _ => [] := by
    funext k; cases k <;> simp [S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1]
  rw [hS13] at h13
  have hEmit : Runs satProg ⟨some .failEmit, none, fun _ => []⟩
      ⟨some .halt, none, Function.update (fun _ => []) .io [false]⟩ 1 := by
    apply Runs.step
    simp [step, satProg, stepAux]
  have hAll := (((((((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans
    h8).trans h9).trans h10).trans h11).trans h12).trans h13).trans hEmit).trans (sat_halt [false])
  refine ⟨_, hAll, ?_⟩
  simp only [S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1,
    Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  omega

private theorem sat_ok_run (v : Option Bool) (b : ℕ) (w : Bits) :
    Runs satProg ⟨some .okClearB, v, satStore [] [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] []⟩
      ⟨none, none, Function.update (fun _ => []) .io [true]⟩ (b + w.length + 4) := by
  let S0 := satStore [] [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] []
  have h1 := runs_clear satProg .sBsave .okClearB .okClearW rfl v S0
  have hS1 : Function.update S0 .sBsave [] =
      satStore [] [] [] w.reverse [] [] [] [] [] [] [] [] [] := by
    funext k; cases k <;> rfl
  rw [hS1] at h1
  have h2 := runs_clear satProg .sWsave .okClearW .okEmit rfl none
    (satStore [] [] [] w.reverse [] [] [] [] [] [] [] [] [])
  have hS2 : Function.update (satStore [] [] [] w.reverse [] [] [] [] [] [] [] [] []) .sWsave [] =
      fun _ => [] := by
    funext k; cases k <;> rfl
  rw [hS2] at h2
  have h3 : Runs satProg ⟨some .okEmit, none, fun _ => []⟩
      ⟨some .halt, none, Function.update (fun _ => []) .io [true]⟩ 1 := by
    apply Runs.step
    simp [step, satProg, stepAux]
  have htot := ((h1.trans h2).trans h3).trans (sat_halt [true])
  simpa [S0, satStore, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htot

/-! ### Phase 1 & 2: Parsing `pairCode x w` and `1^b 0` -/

private theorem sat_readN_run (bs acc : Bits) (v : Option Bool) :
    match parseUnary bs with
    | some (n, rest) =>
        ∃ k, k ≤ bs.length + 1 ∧ n + rest.length ≤ bs.length ∧
          Runs satProg ⟨some .readN, v, satStore bs acc [] [] [] [] [] [] [] [] [] [] []⟩
            ⟨some .readX, some false, satStore rest (List.replicate n true ++ acc) [] [] [] [] [] [] [] [] [] [] []⟩ k
    | none =>
        ∃ k, k ≤ 2 * bs.length + acc.length + 20 ∧
          Runs satProg ⟨some .readN, v, satStore bs acc [] [] [] [] [] [] [] [] [] [] []⟩
            ⟨none, none, Function.update (fun _ => []) .io [false]⟩ k := by
  induction bs generalizing acc v with
  | nil =>
      simp only [parseUnary]
      have h1 : Runs satProg ⟨some .readN, v, satStore [] acc [] [] [] [] [] [] [] [] [] [] []⟩
          ⟨some .failIo, none, satStore [] acc [] [] [] [] [] [] [] [] [] [] []⟩ 1 := by
        apply Runs.step
        simp [step, satProg, stepAux, satStore]
      obtain ⟨kf, hfail, hkf⟩ := sat_fail_run none (satStore [] acc [] [] [] [] [] [] [] [] [] [] [])
      refine ⟨1 + kf, ?_, h1.trans hfail⟩
      simp only [satStore, List.length_nil] at hkf ⊢
      omega
  | cons b rest ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          refine ⟨1, by simp, by simp, ?_⟩
          apply Runs.step
          simp only [step, satProg, stepAux, satStore, List.head?_cons, List.tail_cons,
            Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
            List.replicate_zero, List.nil_append]
          congr 2; funext k; cases k <;> rfl
      | true =>
          have h1 : Runs satProg
              ⟨some .readN, v, satStore (true :: rest) acc [] [] [] [] [] [] [] [] [] [] []⟩
              ⟨some .readN, some true, satStore rest (true :: acc) [] [] [] [] [] [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, satProg, stepAux, satStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true]
            congr 2; funext k; cases k <;> rfl
          have hrec := ih (true :: acc) (some true)
          cases hu : parseUnary rest with
          | none =>
              simp only [parseUnary, hu, Option.map_none] at hrec ⊢
              obtain ⟨k, hk, hrun⟩ := hrec
              refine ⟨1 + k, ?_, h1.trans hrun⟩
              simp only [List.length_cons] at hk ⊢; omega
          | some p =>
              rcases p with ⟨n, r⟩
              simp only [parseUnary, hu, Option.map_some] at hrec ⊢
              obtain ⟨k, hk, hlen, hrun⟩ := hrec
              refine ⟨1 + k, by simp; omega, by simp; omega, ?_⟩
              have heq : List.replicate n true ++ (true :: acc) =
                  List.replicate (n + 1) true ++ acc := by
                rw [List.replicate_succ', List.append_assoc, List.singleton_append]
              rw [heq] at hrun
              exact h1.trans hrun

private theorem sat_readX_run (n : ℕ) (rest accX : Bits) (v : Option Bool) :
    if n ≤ rest.length then
      Runs satProg
        ⟨some .readX, v, satStore rest (List.replicate n true) accX [] [] [] [] [] [] [] [] [] []⟩
        ⟨some .saveW, none, satStore (rest.drop n) [] ((rest.take n).reverse ++ accX) [] [] [] [] [] [] [] [] [] []⟩
        (n + 1)
    else
      ∃ k, k ≤ n + 2 * rest.length + accX.length + 20 ∧
        Runs satProg
          ⟨some .readX, v, satStore rest (List.replicate n true) accX [] [] [] [] [] [] [] [] [] []⟩
          ⟨none, none, Function.update (fun _ => []) .io [false]⟩ k := by
  induction n generalizing rest accX v with
  | zero =>
      simp only [Nat.zero_le, ↓reduceIte, List.replicate_zero, List.drop_zero, List.take_zero,
        List.reverse_nil, List.nil_append]
      apply Runs.step
      simp only [step, satProg, stepAux, satStore, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 2; funext k; cases k <;> rfl
  | succ n ih =>
      cases rest with
      | nil =>
          simp only [List.length_nil]
          rw [if_neg (by omega)]
          have h1 : Runs satProg
              ⟨some .readX, v, satStore [] (List.replicate (n + 1) true) accX [] [] [] [] [] [] [] [] [] []⟩
              ⟨some .failIo, none, satStore [] (List.replicate n true) accX [] [] [] [] [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, satProg, stepAux, satStore, List.replicate_succ, List.head?_cons,
              List.tail_cons, Option.isSome_some, Bool.cond_true, Function.update_of_ne,
              ne_eq, reduceCtorEq, not_false_eq_true, List.head?_nil, List.tail_nil,
              Option.isSome_none, Bool.cond_false]
            congr 2; funext k; cases k <;> simp [satStore]
          obtain ⟨kf, hfail, hkf⟩ := sat_fail_run none
            (satStore [] (List.replicate n true) accX [] [] [] [] [] [] [] [] [] [])
          refine ⟨1 + kf, ?_, h1.trans hfail⟩
          simp only [satStore, List.length_nil, List.length_replicate] at hkf ⊢
          omega
      | cons b bs =>
          have h1 : Runs satProg
              ⟨some .readX, v, satStore (b :: bs) (List.replicate (n + 1) true) accX [] [] [] [] [] [] [] [] [] []⟩
              ⟨some .readX, some b, satStore bs (List.replicate n true) (b :: accX) [] [] [] [] [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, satProg, stepAux, satStore, List.replicate_succ, List.head?_cons,
              List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true,
              Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
            congr 2; funext k; cases k <;> simp [satStore]
          have hrec := ih bs (b :: accX) (some b)
          by_cases hle : n ≤ bs.length
          · have hle' : n + 1 ≤ (b :: bs).length := by simp; omega
            simp only [hle, hle', ↓reduceIte] at hrec ⊢
            have hr := h1.trans hrec
            simpa [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons,
              List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hr
          · have hle' : ¬ (n + 1 ≤ (b :: bs).length) := by simp; omega
            simp only [hle, hle', ↓reduceIte] at hrec ⊢
            obtain ⟨k, hk, hrun⟩ := hrec
            refine ⟨1 + k, ?_, h1.trans hrun⟩
            simp only [List.length_cons] at hk ⊢; omega

private theorem sat_readB_run (bs : Bits) (wRev : Bits) (acc : Bits) (v : Option Bool) :
    match parseUnary bs with
    | some (b, body) =>
        ∃ k, k ≤ bs.length + 1 ∧ b + body.length ≤ bs.length ∧
          Runs satProg ⟨some .readB, v, satStore bs [] [] wRev [] [] acc [] [] [] [] [] []⟩
            ⟨some .checkBPos, some false, satStore body [] [] wRev [] [] (List.replicate b true ++ acc) [] [] [] [] [] []⟩ k
    | none =>
        ∃ k, k ≤ 2 * bs.length + wRev.length + acc.length + 20 ∧
          Runs satProg ⟨some .readB, v, satStore bs [] [] wRev [] [] acc [] [] [] [] [] []⟩
            ⟨none, none, Function.update (fun _ => []) .io [false]⟩ k := by
  induction bs generalizing acc v with
  | nil =>
      simp only [parseUnary]
      have h1 : Runs satProg ⟨some .readB, v, satStore [] [] [] wRev [] [] acc [] [] [] [] [] []⟩
          ⟨some .failIo, none, satStore [] [] [] wRev [] [] acc [] [] [] [] [] []⟩ 1 := by
        apply Runs.step
        simp [step, satProg, stepAux, satStore]
      obtain ⟨kf, hfail, hkf⟩ := sat_fail_run none
        (satStore [] [] [] wRev [] [] acc [] [] [] [] [] [])
      refine ⟨1 + kf, ?_, h1.trans hfail⟩
      simp only [satStore, List.length_nil] at hkf ⊢; omega
  | cons bit rest ih =>
      cases bit with
      | false =>
          simp only [parseUnary]
          refine ⟨1, by simp, by simp, ?_⟩
          apply Runs.step
          simp only [step, satProg, stepAux, satStore, List.head?_cons, List.tail_cons,
            Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
            List.replicate_zero, List.nil_append]
          congr 2; funext k; cases k <;> rfl
      | true =>
          have h1 : Runs satProg
              ⟨some .readB, v, satStore (true :: rest) [] [] wRev [] [] acc [] [] [] [] [] []⟩
              ⟨some .readB, some true, satStore rest [] [] wRev [] [] (true :: acc) [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, satProg, stepAux, satStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true]
            congr 2; funext k; cases k <;> rfl
          have hrec := ih (true :: acc) (some true)
          cases hu : parseUnary rest with
          | none =>
              simp only [parseUnary, hu, Option.map_none] at hrec ⊢
              obtain ⟨k, hk, hrun⟩ := hrec
              refine ⟨1 + k, ?_, h1.trans hrun⟩
              simp only [List.length_cons] at hk ⊢; omega
          | some p =>
              rcases p with ⟨b, body⟩
              simp only [parseUnary, hu, Option.map_some] at hrec ⊢
              obtain ⟨k, hk, hlen, hrun⟩ := hrec
              refine ⟨1 + k, by simp; omega, by simp; omega, ?_⟩
              have heq : List.replicate b true ++ (true :: acc) =
                  List.replicate (b + 1) true ++ acc := by
                rw [List.replicate_succ', List.append_assoc, List.singleton_append]
              rw [heq] at hrun
              exact h1.trans hrun

/-! ### Phase 4–8: Single Literal Reading & Evaluation -/

private theorem sat_readLitBits_run (bDone bRem : ℕ) (body wRev idx sign litCnt cl : Bits)
    (v : Option Bool) :
    if bRem ≤ body.length then
      Runs satProg
        ⟨some .readLitBits, v,
          satStore body [] [] wRev [] [] (List.replicate bRem true) (List.replicate bDone true)
            idx [] sign litCnt cl⟩
        ⟨some .restoreB, none,
          satStore (body.drop bRem) [] [] wRev [] [] [] (List.replicate (bDone + bRem) true)
            ((body.take bRem).reverse ++ idx) [] sign litCnt cl⟩
        (bRem + 1)
    else
      ∃ k, k ≤ bDone + 2 * bRem + 2 * body.length + wRev.length + idx.length +
            sign.length + litCnt.length + cl.length + 20 ∧
        Runs satProg
          ⟨some .readLitBits, v,
            satStore body [] [] wRev [] [] (List.replicate bRem true) (List.replicate bDone true)
              idx [] sign litCnt cl⟩
          ⟨none, none, Function.update (fun _ => []) .io [false]⟩ k := by
  induction bRem generalizing bDone body idx v with
  | zero =>
      simp only [Nat.zero_le, ↓reduceIte, List.replicate_zero, List.drop_zero, List.take_zero,
        List.reverse_nil, List.nil_append, Nat.add_zero]
      apply Runs.step
      simp only [step, satProg, stepAux, satStore, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 2; funext k; cases k <;> rfl
  | succ bRem ih =>
      cases body with
      | nil =>
          simp only [List.length_nil]
          rw [if_neg (by omega)]
          have h1 : Runs satProg
              ⟨some .readLitBits, v,
                satStore [] [] [] wRev [] [] (List.replicate (bRem + 1) true) (List.replicate bDone true)
                  idx [] sign litCnt cl⟩
              ⟨some .failIo, none,
                satStore [] [] [] wRev [] [] (List.replicate bRem true) (List.replicate (bDone + 1) true)
                  idx [] sign litCnt cl⟩ 1 := by
            apply Runs.step
            simp only [step, satProg, stepAux, satStore, List.replicate_succ, List.head?_cons,
              List.tail_cons, Option.isSome_some, Bool.cond_true, Function.update_of_ne,
              ne_eq, reduceCtorEq, not_false_eq_true, List.head?_nil, List.tail_nil,
              Option.isSome_none, Bool.cond_false]
            congr 2; funext k; cases k <;> simp [satStore]
          obtain ⟨kf, hfail, hkf⟩ := sat_fail_run none
            (satStore [] [] [] wRev [] [] (List.replicate bRem true) (List.replicate (bDone + 1) true)
              idx [] sign litCnt cl)
          refine ⟨1 + kf, ?_, h1.trans hfail⟩
          simp only [satStore, List.length_nil, List.length_replicate] at hkf ⊢; omega
      | cons bit rest =>
          have h1 : Runs satProg
              ⟨some .readLitBits, v,
                satStore (bit :: rest) [] [] wRev [] [] (List.replicate (bRem + 1) true)
                  (List.replicate bDone true) idx [] sign litCnt cl⟩
              ⟨some .readLitBits, some bit,
                satStore rest [] [] wRev [] [] (List.replicate bRem true)
                  (List.replicate (bDone + 1) true) (bit :: idx) [] sign litCnt cl⟩ 1 := by
            apply Runs.step
            simp only [step, satProg, stepAux, satStore, List.replicate_succ, List.head?_cons,
              List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true,
              Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
            congr 2; funext k; cases k <;> simp [satStore]
          have hrec := ih (bDone + 1) rest (bit :: idx) (some bit)
          by_cases hle : bRem ≤ rest.length
          · have hle' : bRem + 1 ≤ (bit :: rest).length := by simp; omega
            simp only [hle, hle', ↓reduceIte] at hrec ⊢
            have hr := h1.trans hrec
            simpa [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons,
              List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hr
          · have hle' : ¬ (bRem + 1 ≤ (bit :: rest).length) := by simp; omega
            simp only [hle, hle', ↓reduceIte] at hrec ⊢
            obtain ⟨k, hk, hrun⟩ := hrec
            refine ⟨1 + k, ?_, h1.trans hrun⟩
            simp only [List.length_cons] at hk ⊢; omega

private theorem sat_decSearch_zero (r : ℕ) (idx : Bits) (hzero : valLSB idx = 0)
    (body wRev w bSave sign litCnt cl : Bits) (v : Option Bool) :
    Runs satProg
      ⟨some .decSearch, v,
        satStore body [] [] wRev w [] bSave [] idx (List.replicate r true) sign litCnt cl⟩
      ⟨some .evalCheckW, none,
        satStore body [] [] wRev w [] bSave [] [] (List.replicate (r + idx.length) true) sign litCnt cl⟩
      (idx.length + 1) := by
  induction idx generalizing r v with
  | nil =>
      simp only [List.length_nil, Nat.add_zero]
      apply Runs.step
      simp only [step, satProg, stepAux, satStore, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 2; funext k; cases k <;> rfl
  | cons bit rest ih =>
      cases bit with
      | true =>
          simp [valLSB] at hzero
      | false =>
          have hrest : valLSB rest = 0 := by simp [valLSB] at hzero; omega
          have h1 : Runs satProg
              ⟨some .decSearch, v,
                satStore body [] [] wRev w [] bSave [] (false :: rest) (List.replicate r true) sign litCnt cl⟩
              ⟨some .decSearch, some false,
                satStore body [] [] wRev w [] bSave [] rest (List.replicate (r + 1) true) sign litCnt cl⟩ 1 := by
            apply Runs.step
            simp only [step, satProg, stepAux, satStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
              Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
            congr 2; funext k; cases k <;> simp [satStore, List.replicate_succ]
          have h2 := ih (r + 1) hrest (some false)
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans h2

private theorem sat_decSearch_pos (r : ℕ) (idx : Bits) (hpos : 0 < valLSB idx)
    (body wRev w bSave sign litCnt cl : Bits) (v : Option Bool) :
    ∃ idx' k,
      idx'.length = r + idx.length ∧
      valLSB idx' + 1 = 2 ^ r * valLSB idx ∧
      k ≤ r + 2 * idx.length + 2 ∧
      Runs satProg
        ⟨some .decSearch, v,
          satStore body [] [] wRev w [] bSave [] idx (List.replicate r true) sign litCnt cl⟩
        ⟨some .decPopW, none,
          satStore body [] [] wRev w [] bSave [] idx' [] sign litCnt cl⟩ k := by
  induction idx generalizing r v with
  | nil => simp [valLSB] at hpos
  | cons bit rest ih =>
      cases bit with
      | true =>
          have h1 : Runs satProg
              ⟨some .decSearch, v,
                satStore body [] [] wRev w [] bSave [] (true :: rest) (List.replicate r true) sign litCnt cl⟩
              ⟨some .decRestore, some true,
                satStore body [] [] wRev w [] bSave [] (false :: rest) (List.replicate r true) sign litCnt cl⟩ 1 := by
            apply Runs.step
            simp only [step, satProg, stepAux, satStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true, Function.update_self]
            congr 2; funext k; cases k <;> simp [satStore]
          have h2 := runs_transfer satProg .sIdxTmp .sIdx (by decide) .decRestore .decPopW rfl (some true)
            (satStore body [] [] wRev w [] bSave [] (false :: rest) (List.replicate r true) sign litCnt cl)
          have hS2 : Function.update
              (Function.update
                (satStore body [] [] wRev w [] bSave [] (false :: rest) (List.replicate r true) sign litCnt cl)
                .sIdxTmp [])
              .sIdx ((List.replicate r true).reverse ++ (false :: rest)) =
              satStore body [] [] wRev w [] bSave [] (List.replicate r true ++ (false :: rest)) [] sign litCnt cl := by
            funext k; cases k <;> simp [satStore]
          rw [show (satStore body [] [] wRev w [] bSave [] (false :: rest) (List.replicate r true) sign litCnt cl) .sIdxTmp =
            List.replicate r true from rfl] at h2
          rw [show (satStore body [] [] wRev w [] bSave [] (false :: rest) (List.replicate r true) sign litCnt cl) .sIdx =
            false :: rest from rfl] at h2
          simp only [List.length_replicate] at h2
          rw [hS2] at h2
          refine ⟨List.replicate r true ++ (false :: rest), 1 + (r + 1), ?_, ?_, ?_, h1.trans h2⟩
          · simp
          · rw [valLSB_replicate_true_append]
            simp only [valLSB, Bool.false_eq_true, ↓reduceIte, zero_add]
            ring
          · omega
      | false =>
          have hpos' : 0 < valLSB rest := by simp [valLSB] at hpos; omega
          have h1 : Runs satProg
              ⟨some .decSearch, v,
                satStore body [] [] wRev w [] bSave [] (false :: rest) (List.replicate r true) sign litCnt cl⟩
              ⟨some .decSearch, some false,
                satStore body [] [] wRev w [] bSave [] rest (List.replicate (r + 1) true) sign litCnt cl⟩ 1 := by
            apply Runs.step
            simp only [step, satProg, stepAux, satStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
              Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
            congr 2; funext k; cases k <;> simp [satStore, List.replicate_succ]
          obtain ⟨idx', k, hlen, hval, hk, hrun⟩ := ih (r + 1) hpos' (some false)
          refine ⟨idx', 1 + k, ?_, ?_, ?_, h1.trans hrun⟩
          · simp only [List.length_cons]; omega
          · rw [hval, pow_succ']
            simp only [valLSB, Bool.false_eq_true, ↓reduceIte, zero_add]
            ring
          · simp only [List.length_cons] at hk ⊢; omega

private theorem sat_litFalse_cleanup (body wRev bSave idx idxTmp sign litCnt cl : Bits) (v : Option Bool) :
    Runs satProg
      ⟨some .litFalseClearIdx, v,
        satStore body [] [] wRev [] [] bSave [] idx idxTmp sign litCnt cl⟩
      ⟨some .litAdvance, none,
        satStore body [] [] wRev [] [] bSave [] [] [] [] litCnt cl⟩
      (idx.length + sign.length + idxTmp.length + 4) := by
  let S0 := satStore body [] [] wRev [] [] bSave [] idx idxTmp sign litCnt cl
  have h1 := runs_clear satProg .sIdx .litFalseClearIdx .litFalseClearSign rfl v S0
  have hS1 : Function.update S0 .sIdx [] =
      satStore body [] [] wRev [] [] bSave [] [] idxTmp sign litCnt cl := by
    funext k; cases k <;> rfl
  rw [hS1] at h1
  let S1 := satStore body [] [] wRev [] [] bSave [] [] idxTmp sign litCnt cl
  have h2 := runs_clear satProg .sSign .litFalseClearSign .litDoneClearIdx rfl none S1
  have hS2 : Function.update S1 .sSign [] =
      satStore body [] [] wRev [] [] bSave [] [] idxTmp [] litCnt cl := by
    funext k; cases k <;> rfl
  rw [hS2] at h2
  let S2 := satStore body [] [] wRev [] [] bSave [] [] idxTmp [] litCnt cl
  have h3 := runs_clear satProg .sIdxTmp .litDoneClearIdx .litDoneClearW rfl none S2
  have hS3 : Function.update S2 .sIdxTmp [] =
      satStore body [] [] wRev [] [] bSave [] [] [] [] litCnt cl := by
    funext k; cases k <;> rfl
  rw [hS3] at h3
  let S3 := satStore body [] [] wRev [] [] bSave [] [] [] [] litCnt cl
  have h4 := runs_clear satProg .sW .litDoneClearW .litAdvance rfl none S3
  have hS4 : Function.update S3 .sW [] = S3 := by
    funext k; cases k <;> rfl
  rw [hS4] at h4
  have htot := ((h1.trans h2).trans h3).trans h4
  simpa [S0, S1, S2, S3, satStore, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htot

private theorem sat_litDone_cleanup (body wRev w bSave idxTmp litCnt cl : Bits) (v : Option Bool) :
    Runs satProg
      ⟨some .litDoneClearIdx, v,
        satStore body [] [] wRev w [] bSave [] [] idxTmp [] litCnt cl⟩
      ⟨some .litAdvance, none,
        satStore body [] [] wRev [] [] bSave [] [] [] [] litCnt cl⟩
      (idxTmp.length + w.length + 2) := by
  let S0 := satStore body [] [] wRev w [] bSave [] [] idxTmp [] litCnt cl
  have h1 := runs_clear satProg .sIdxTmp .litDoneClearIdx .litDoneClearW rfl v S0
  have hS1 : Function.update S0 .sIdxTmp [] =
      satStore body [] [] wRev w [] bSave [] [] [] [] litCnt cl := by
    funext k; cases k <;> rfl
  rw [hS1] at h1
  let S1 := satStore body [] [] wRev w [] bSave [] [] [] [] litCnt cl
  have h2 := runs_clear satProg .sW .litDoneClearW .litAdvance rfl none S1
  have hS2 : Function.update S1 .sW [] =
      satStore body [] [] wRev [] [] bSave [] [] [] [] litCnt cl := by
    funext k; cases k <;> rfl
  rw [hS2] at h2
  have htot := h1.trans h2
  simpa [S0, S1, satStore, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htot

private theorem sat_decLoop_run (w idx : Bits) (sign : Bool)
    (body wRev bSave litCnt cl : Bits) (v : Option Bool) :
    ∃ k, k ≤ (w.length + 1) * (3 * idx.length + 10) ∧
      Runs satProg
        ⟨some .decSearch, v,
          satStore body [] [] wRev w [] bSave [] idx [] [sign] litCnt cl⟩
        ⟨some .litAdvance, none,
          satStore body [] [] wRev [] [] bSave [] [] [] [] litCnt
            (if evalLit3 w (sign, valLSB idx) then true :: cl else cl)⟩ k := by
  induction w generalizing idx v with
  | nil =>
      by_cases hz : valLSB idx = 0
      · have h1 := sat_decSearch_zero 0 idx hz body wRev [] bSave [sign] litCnt cl v
        simp only [List.replicate_zero, Nat.zero_add] at h1
        have h2 : Runs satProg
            ⟨some .evalCheckW, none,
              satStore body [] [] wRev [] [] bSave [] [] (List.replicate idx.length true) [sign] litCnt cl⟩
            ⟨some .litFalseClearIdx, none,
              satStore body [] [] wRev [] [] bSave [] [] (List.replicate idx.length true) [sign] litCnt cl⟩ 1 := by
          apply Runs.step
          simp only [step, satProg, stepAux, satStore, List.head?_nil, List.tail_nil,
            Option.isSome_none, Bool.cond_false]
          congr 2; funext k; cases k <;> rfl
        have h3 := sat_litFalse_cleanup body wRev bSave [] (List.replicate idx.length true) [sign] litCnt cl none
        refine ⟨_, ?_, (h1.trans h2).trans h3⟩
        simp only [List.length_nil, List.length_replicate, List.length_singleton]
        omega
      · have hpos : 0 < valLSB idx := by omega
        obtain ⟨idx', k1, hlen, _, hk1, h1⟩ := sat_decSearch_pos 0 idx hpos body wRev [] bSave [sign] litCnt cl v
        simp only [List.replicate_zero, Nat.zero_add] at h1 hlen hk1
        have h2 : Runs satProg
            ⟨some .decPopW, none,
              satStore body [] [] wRev [] [] bSave [] idx' [] [sign] litCnt cl⟩
            ⟨some .litFalseClearIdx, none,
              satStore body [] [] wRev [] [] bSave [] idx' [] [sign] litCnt cl⟩ 1 := by
          apply Runs.step
          simp only [step, satProg, stepAux, satStore, List.head?_nil, List.tail_nil,
            Option.isSome_none, Bool.cond_false]
          congr 2; funext k; cases k <;> rfl
        have h3 := sat_litFalse_cleanup body wRev bSave idx' [] [sign] litCnt cl none
        refine ⟨_, ?_, (h1.trans h2).trans h3⟩
        simp only [List.length_nil, List.length_singleton]
        omega
  | cons bit w' ih =>
      by_cases hz : valLSB idx = 0
      · have h1 := sat_decSearch_zero 0 idx hz body wRev (bit :: w') bSave [sign] litCnt cl v
        simp only [List.replicate_zero, Nat.zero_add] at h1
        have h2 : Runs satProg
            ⟨some .evalCheckW, none,
              satStore body [] [] wRev (bit :: w') [] bSave [] [] (List.replicate idx.length true) [sign] litCnt cl⟩
            ⟨some .litDoneClearIdx, some sign,
              satStore body [] [] wRev w' [] bSave [] [] (List.replicate idx.length true) [] litCnt
                (if (bit == sign) then true :: cl else cl)⟩ 1 := by
          apply Runs.step
          cases bit <;> cases sign <;>
            (simp only [step, satProg, stepAux, satStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
              Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
              beq_self_eq_true, ↓reduceIte];
             try (congr 2; funext k; cases k <;> simp [satStore]))
        have h3 := sat_litDone_cleanup body wRev w' bSave (List.replicate idx.length true) litCnt
          (if (bit == sign) then true :: cl else cl) (some sign)
        have heval : evalLit3 (bit :: w') (sign, valLSB idx) = (bit == sign) := by
          simp [evalLit3, hz]
        rw [heval]
        refine ⟨_, ?_, (h1.trans h2).trans h3⟩
        simp only [List.length_cons, List.length_replicate]
        nlinarith
      · have hpos : 0 < valLSB idx := by omega
        obtain ⟨idx', k1, hlen, hval, hk1, h1⟩ :=
          sat_decSearch_pos 0 idx hpos body wRev (bit :: w') bSave [sign] litCnt cl v
        simp only [List.replicate_zero, Nat.zero_add, pow_zero, Nat.one_mul] at h1 hlen hval hk1
        have h2 : Runs satProg
            ⟨some .decPopW, none,
              satStore body [] [] wRev (bit :: w') [] bSave [] idx' [] [sign] litCnt cl⟩
            ⟨some .decSearch, some bit,
              satStore body [] [] wRev w' [] bSave [] idx' [] [sign] litCnt cl⟩ 1 := by
          apply Runs.step
          simp only [step, satProg, stepAux, satStore, List.head?_cons, List.tail_cons,
            Option.isSome_some, Bool.cond_true]
          congr 2; funext k; cases k <;> simp [satStore]
        obtain ⟨k2, hk2, h3⟩ := ih idx' (some bit)
        have heval : evalLit3 (bit :: w') (sign, valLSB idx) = evalLit3 w' (sign, valLSB idx') := by
          rw [← hval]
          simp [evalLit3]
        rw [heval]
        refine ⟨k1 + 1 + k2, ?_, (h1.trans h2).trans h3⟩
        rw [hlen] at hk2
        simp only [List.length_cons]
        nlinarith

/-- Full single-literal run from `.readLitBits` (with `sign` already on `sSign`) to `.litAdvance` (or fail). -/
private theorem sat_evalOneLit_run (b : ℕ) (body w : Bits) (sign : Bool) (litCnt cl : Bits)
    (v : Option Bool) :
    if b ≤ body.length then
      ∃ k, k ≤ (w.length + 1) * (3 * b + 14) + 2 * b + 10 ∧
        Runs satProg
          ⟨some .readLitBits, v,
            satStore body [] [] w.reverse [] [] (List.replicate b true) [] [] [] [sign] litCnt cl⟩
          ⟨some .litAdvance, none,
            satStore (body.drop b) [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] litCnt
              (if evalLit3 w (sign, ofBitsMSB (body.take b)) then true :: cl else cl)⟩ k
    else
      ∃ k, k ≤ 2 * b + 2 * body.length + w.length + litCnt.length + cl.length + 25 ∧
        Runs satProg
          ⟨some .readLitBits, v,
            satStore body [] [] w.reverse [] [] (List.replicate b true) [] [] [] [sign] litCnt cl⟩
          ⟨none, none, Function.update (fun _ => []) .io [false]⟩ k := by
  have hRead := sat_readLitBits_run 0 b body w.reverse [] [sign] litCnt cl v
  simp only [List.replicate_zero, Nat.zero_add, List.append_nil] at hRead
  by_cases hle : b ≤ body.length
  · simp only [hle, ↓reduceIte] at hRead ⊢
    let idx := (body.take b).reverse
    have hidx_len : idx.length = b := by simp [idx, Nat.min_eq_left hle]
    -- restoreB
    have hRestB := runs_transfer satProg .sBtmp .sBsave (by decide) .restoreB .dupW rfl none
      (satStore (body.drop b) [] [] w.reverse [] [] [] (List.replicate b true) idx [] [sign] litCnt cl)
    have hSRestB : Function.update
        (Function.update
          (satStore (body.drop b) [] [] w.reverse [] [] [] (List.replicate b true) idx [] [sign] litCnt cl)
          .sBtmp [])
        .sBsave ((List.replicate b true).reverse ++ []) =
        satStore (body.drop b) [] [] w.reverse [] [] (List.replicate b true) [] idx [] [sign] litCnt cl := by
      funext k; cases k <;> simp [satStore]
    simp only [satStore, List.length_replicate] at hRestB
    rw [hSRestB] at hRestB
    -- dupW
    have hDupW := runs_dup satProg .sWsave .sW .sWtmp (by decide) (by decide) (by decide)
      .dupW .restoreW rfl none
      (satStore (body.drop b) [] [] w.reverse [] [] (List.replicate b true) [] idx [] [sign] litCnt cl)
    have hSDupW : Function.update
        (Function.update
          (Function.update
            (satStore (body.drop b) [] [] w.reverse [] [] (List.replicate b true) [] idx [] [sign] litCnt cl)
            .sWsave [])
          .sW (w.reverse.reverse ++ []))
        .sWtmp (w.reverse.reverse ++ []) =
        satStore (body.drop b) [] [] [] w w (List.replicate b true) [] idx [] [sign] litCnt cl := by
      funext k; cases k <;> simp [satStore]
    simp only [satStore, List.length_reverse] at hDupW
    rw [hSDupW] at hDupW
    -- restoreW
    have hRestW := runs_transfer satProg .sWtmp .sWsave (by decide) .restoreW .decSearch rfl none
      (satStore (body.drop b) [] [] [] w w (List.replicate b true) [] idx [] [sign] litCnt cl)
    have hSRestW : Function.update
        (Function.update
          (satStore (body.drop b) [] [] [] w w (List.replicate b true) [] idx [] [sign] litCnt cl)
          .sWtmp [])
        .sWsave (w.reverse ++ []) =
        satStore (body.drop b) [] [] w.reverse w [] (List.replicate b true) [] idx [] [sign] litCnt cl := by
      funext k; cases k <;> simp [satStore]
    simp only [satStore] at hRestW
    rw [hSRestW] at hRestW
    -- decLoop
    obtain ⟨kd, hkd, hDec⟩ := sat_decLoop_run w idx sign (body.drop b) w.reverse
      (List.replicate b true) litCnt cl none
    rw [valLSB_reverse] at hDec
    refine ⟨_, ?_, (((hRead.trans hRestB).trans hDupW).trans hRestW).trans hDec⟩
    rw [hidx_len] at hkd
    nlinarith
  · simp only [hle, ↓reduceIte] at hRead ⊢
    obtain ⟨k, hk, hrun⟩ := hRead
    refine ⟨k, ?_, hrun⟩
    simp only [List.length_nil, List.length_reverse, List.length_singleton] at hk ⊢
    omega

/-! ### Phase 3: Full Clause Loop -/

private theorem sat_clauseLoop_run (b : ℕ) (hb : 1 ≤ b) (w : Bits) :
    ∀ n (body : Bits), body.length ≤ n → ∀ (v : Option Bool),
      ∃ k, k ≤ (body.length + 1) * ((w.length + 1) * (9 * b + 50) + 9 * b + 50) + 3 * body.length + 3 * w.length + 30 ∧
        Runs satProg
          ⟨some .clauseLoop, v,
            satStore body [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] []⟩
          ⟨none, none, Function.update (fun _ => []) .io [evalClauses3 b w body]⟩ k := by
  intro n
  induction n with
  | zero =>
      intro body hlen v
      cases body with
      | nil =>
          have h1 : Runs satProg
              ⟨some .clauseLoop, v,
                satStore [] [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] []⟩
              ⟨some .okClearB, none,
                satStore [] [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, satProg, stepAux, satStore, List.head?_nil, List.tail_nil,
              Option.isSome_none, Bool.cond_false]
            congr 2; funext k; cases k <;> rfl
          have h2 := sat_ok_run none b w
          rw [evalClauses3_nil]
          refine ⟨_, ?_, h1.trans h2⟩
          simp only [List.length_nil]
          nlinarith
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro body hlen v
      cases body with
      | nil =>
          have h1 : Runs satProg
              ⟨some .clauseLoop, v,
                satStore [] [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] []⟩
              ⟨some .okClearB, none,
                satStore [] [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, satProg, stepAux, satStore, List.head?_nil, List.tail_nil,
              Option.isSome_none, Bool.cond_false]
            congr 2; funext k; cases k <;> rfl
          have h2 := sat_ok_run none b w
          rw [evalClauses3_nil]
          refine ⟨_, ?_, h1.trans h2⟩
          simp only [List.length_nil]
          nlinarith
      | cons s1 rest1 =>
          rw [evalClauses3_cons hb w s1 rest1]
          -- Pop s1, push to sSign, push [true, true] to sLitCnt, goto readLitBits
          have hPop1 : Runs satProg
              ⟨some .clauseLoop, v,
                satStore (s1 :: rest1) [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] []⟩
              ⟨some .readLitBits, some s1,
                satStore rest1 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [s1] [true, true] []⟩ 1 := by
            apply Runs.step
            simp only [step, satProg, stepAux, satStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true, Function.update_of_ne,
              ne_eq, reduceCtorEq, not_false_eq_true, Function.update_self]
            congr 2; funext k; cases k <;> simp [satStore]
          -- Literal 1
          have hL1 := sat_evalOneLit_run b rest1 w s1 [true, true] [] (some s1)
          by_cases h1 : b ≤ rest1.length
          · simp only [h1, ↓reduceIte] at hL1
            obtain ⟨k1, hk1, hRun1⟩ := hL1
            let l1 : Lit3 := (s1, ofBitsMSB (rest1.take b))
            let r1 := rest1.drop b
            let cl1 := if evalLit3 w l1 then [true] else []
            have hd1 : decodeLit3 b (s1 :: rest1) = some (l1, r1) := by
              simp [decodeLit3, h1, l1, r1]
            rw [hd1]
            dsimp only
            -- Advance from literal 1 to literal 2
            cases hr1 : r1 with
            | nil =>
                simp only [decodeLit3]
                have hAdv1 : Runs satProg
                    ⟨some .litAdvance, none,
                      satStore [] [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [true, true] cl1⟩
                    ⟨some .failIo, none,
                      satStore [] [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [true] cl1⟩ 1 := by
                  apply Runs.step
                  simp only [step, satProg, stepAux, satStore, List.head?_cons, List.tail_cons,
                    Option.isSome_some, Bool.cond_true, Function.update_of_ne, ne_eq, reduceCtorEq,
                    not_false_eq_true, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
                  congr 2; funext k; cases k <;> simp [satStore]
                obtain ⟨kf, hfail, hkf⟩ := sat_fail_run none
                  (satStore [] [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [true] cl1)
                have hRun1' : Runs satProg
                    ⟨some .readLitBits, some s1,
                      satStore rest1 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [s1] [true, true] []⟩
                    ⟨some .litAdvance, none,
                      satStore [] [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [true, true] cl1⟩ k1 := by
                  simpa [r1, l1, cl1, hr1] using hRun1
                refine ⟨_, ?_, ((hPop1.trans hRun1').trans hAdv1).trans hfail⟩
                have hcl1 : cl1.length ≤ 1 := by dsimp [cl1]; split <;> simp
                simp only [satStore, List.length_nil, List.length_reverse, List.length_replicate,
                  List.length_cons] at hkf ⊢
                nlinarith
            | cons s2 rest2 =>
                have hAdv1 : Runs satProg
                    ⟨some .litAdvance, none,
                      satStore (s2 :: rest2) [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [true, true] cl1⟩
                    ⟨some .readLitBits, some s2,
                      satStore rest2 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [s2] [true] cl1⟩ 1 := by
                  apply Runs.step
                  simp only [step, satProg, stepAux, satStore, List.head?_cons, List.tail_cons,
                    Option.isSome_some, Option.getD_some, Bool.cond_true, Function.update_of_ne,
                    ne_eq, reduceCtorEq, not_false_eq_true]
                  congr 2; funext k; cases k <;> simp [satStore]
                have hRun1' : Runs satProg
                    ⟨some .readLitBits, some s1,
                      satStore rest1 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [s1] [true, true] []⟩
                    ⟨some .litAdvance, none,
                      satStore (s2 :: rest2) [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [true, true] cl1⟩ k1 := by
                  simpa [r1, l1, cl1, hr1] using hRun1
                -- Literal 2
                have hL2 := sat_evalOneLit_run b rest2 w s2 [true] cl1 (some s2)
                by_cases h2 : b ≤ rest2.length
                · simp only [h2, ↓reduceIte] at hL2
                  obtain ⟨k2, hk2, hRun2⟩ := hL2
                  let l2 : Lit3 := (s2, ofBitsMSB (rest2.take b))
                  let r2 := rest2.drop b
                  let cl2 := if evalLit3 w l2 then true :: cl1 else cl1
                  have hd2 : decodeLit3 b (s2 :: rest2) = some (l2, r2) := by
                    simp [decodeLit3, h2, l2, r2]
                  rw [hd2]
                  dsimp only
                  -- Advance from literal 2 to literal 3
                  cases hr2 : r2 with
                  | nil =>
                      simp only [decodeLit3]
                      have hAdv2 : Runs satProg
                          ⟨some .litAdvance, none,
                            satStore [] [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [true] cl2⟩
                          ⟨some .failIo, none,
                            satStore [] [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] cl2⟩ 1 := by
                        apply Runs.step
                        simp only [step, satProg, stepAux, satStore, List.head?_cons, List.tail_cons,
                          Option.isSome_some, Bool.cond_true, Function.update_of_ne, ne_eq, reduceCtorEq,
                          not_false_eq_true, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
                        congr 2; funext k; cases k <;> simp [satStore]
                      obtain ⟨kf, hfail, hkf⟩ := sat_fail_run none
                        (satStore [] [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] cl2)
                      have hRun2' : Runs satProg
                          ⟨some .readLitBits, some s2,
                            satStore rest2 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [s2] [true] cl1⟩
                          ⟨some .litAdvance, none,
                            satStore [] [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [true] cl2⟩ k2 := by
                        simpa [r2, l2, cl2, hr2] using hRun2
                      refine ⟨_, ?_, ((((hPop1.trans hRun1').trans hAdv1).trans hRun2').trans hAdv2).trans hfail⟩
                      have hcl1 : cl1.length ≤ 1 := by dsimp [cl1]; split <;> simp
                      have hcl2 : cl2.length ≤ 2 := by dsimp [cl2]; split <;> (try simp) <;> omega
                      have hbig : (w.length + 1) * (9 * b + 50) + 9 * b + 50 ≤
                          (rest1.length + 1 + 1) * ((w.length + 1) * (9 * b + 50) + 9 * b + 50) :=
                        Nat.le_mul_of_pos_left _ (by omega)
                      simp only [satStore, List.length_nil, List.length_reverse, List.length_replicate,
                        List.length_cons] at hkf ⊢
                      nlinarith
                  | cons s3 rest3 =>
                      have hAdv2 : Runs satProg
                          ⟨some .litAdvance, none,
                            satStore (s3 :: rest3) [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [true] cl2⟩
                          ⟨some .readLitBits, some s3,
                            satStore rest3 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [s3] [] cl2⟩ 1 := by
                        apply Runs.step
                        simp only [step, satProg, stepAux, satStore, List.head?_cons, List.tail_cons,
                          Option.isSome_some, Option.getD_some, Bool.cond_true, Function.update_of_ne,
                          ne_eq, reduceCtorEq, not_false_eq_true]
                        congr 2; funext k; cases k <;> simp [satStore]
                      have hRun2' : Runs satProg
                          ⟨some .readLitBits, some s2,
                            satStore rest2 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [s2] [true] cl1⟩
                          ⟨some .litAdvance, none,
                            satStore (s3 :: rest3) [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [true] cl2⟩ k2 := by
                        simpa [r2, l2, cl2, hr2] using hRun2
                      -- Literal 3
                      have hL3 := sat_evalOneLit_run b rest3 w s3 [] cl2 (some s3)
                      by_cases h3 : b ≤ rest3.length
                      · simp only [h3, ↓reduceIte] at hL3
                        obtain ⟨k3, hk3, hRun3⟩ := hL3
                        let l3 : Lit3 := (s3, ofBitsMSB (rest3.take b))
                        let r3 := rest3.drop b
                        let cl3 := if evalLit3 w l3 then true :: cl2 else cl2
                        have hd3 : decodeLit3 b (s3 :: rest3) = some (l3, r3) := by
                          simp [decodeLit3, h3, l3, r3]
                        rw [hd3]
                        dsimp only
                        have hcl3_len : cl3.length ≤ 3 := by
                          have hcl1 : cl1.length ≤ 1 := by dsimp [cl1]; split <;> simp
                          have hcl2 : cl2.length ≤ 2 := by dsimp [cl2]; split <;> (try simp) <;> omega
                          dsimp [cl3]; split <;> (try simp) <;> omega
                        have hcl3_ne : cl3 ≠ [] ↔ evalClause3 w (l1, l2, l3) = true := by
                          dsimp [cl3, cl2, cl1, evalClause3]
                          cases evalLit3 w l1 <;> cases evalLit3 w l2 <;> cases evalLit3 w l3 <;> simp
                        cases hcl : cl3 with
                        | nil =>
                            have hcf : evalClause3 w (l1, l2, l3) = false := by
                              cases he : evalClause3 w (l1, l2, l3)
                              · rfl
                              · exact absurd (hcl3_ne.mpr he) (by simp [hcl])
                            rw [hcf, Bool.false_and]
                            have hRun3' : Runs satProg
                                ⟨some .readLitBits, some s3,
                                  satStore rest3 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [s3] [] cl2⟩
                                ⟨some .litAdvance, none,
                                  satStore r3 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] []⟩ k3 := by
                              simpa [r3, l3, cl3, hcl] using hRun3
                            have hAdv3 : Runs satProg
                                ⟨some .litAdvance, none,
                                  satStore r3 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] []⟩
                                ⟨some .failIo, none,
                                  satStore r3 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] []⟩ 1 := by
                              apply Runs.step
                              simp only [step, satProg, stepAux, satStore, List.head?_nil, List.tail_nil,
                                Option.isSome_none, Bool.cond_false, Function.update_of_ne, ne_eq,
                                reduceCtorEq, not_false_eq_true]
                              congr 2; funext k; cases k <;> simp [satStore]
                            obtain ⟨kf, hfail, hkf⟩ := sat_fail_run none
                              (satStore r3 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] [])
                            refine ⟨_, ?_, ((((((hPop1.trans hRun1').trans hAdv1).trans hRun2').trans hAdv2).trans hRun3').trans hAdv3).trans hfail⟩
                            have hr3_le : r3.length ≤ rest1.length := by
                              have h1l : r1.length = rest1.length - b := by simp [r1]
                              have h2l : r2.length = rest2.length - b := by simp [r2]
                              have h3l : r3.length = rest3.length - b := by simp [r3]
                              have hs2l : (s2 :: rest2).length = r1.length := congrArg List.length hr1.symm
                              have hs3l : (s3 :: rest3).length = r2.length := congrArg List.length hr2.symm
                              simp only [List.length_cons] at hs2l hs3l
                              omega
                            have hbig : (w.length + 1) * (9 * b + 50) + 9 * b + 50 ≤
                                (rest1.length + 1 + 1) * ((w.length + 1) * (9 * b + 50) + 9 * b + 50) :=
                              Nat.le_mul_of_pos_left _ (by omega)
                            simp only [satStore, List.length_nil, List.length_reverse, List.length_replicate,
                              List.length_cons] at hkf ⊢
                            nlinarith
                        | cons cBit cRest =>
                            have hct : evalClause3 w (l1, l2, l3) = true :=
                              hcl3_ne.mp (by simp [hcl])
                            rw [hct, Bool.true_and]
                            have hRun3' : Runs satProg
                                ⟨some .readLitBits, some s3,
                                  satStore rest3 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [s3] [] cl2⟩
                                ⟨some .litAdvance, none,
                                  satStore r3 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] (cBit :: cRest)⟩ k3 := by
                              simpa [r3, l3, cl3, hcl] using hRun3
                            have hAdv3 : Runs satProg
                                ⟨some .litAdvance, none,
                                  satStore r3 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] (cBit :: cRest)⟩
                                ⟨some .clearClause, some cBit,
                                  satStore r3 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] cRest⟩ 1 := by
                              apply Runs.step
                              simp only [step, satProg, stepAux, satStore, List.head?_nil, List.tail_nil,
                                Option.isSome_none, Bool.cond_false, Function.update_of_ne, ne_eq,
                                reduceCtorEq, not_false_eq_true, List.head?_cons, List.tail_cons,
                                Option.isSome_some, Bool.cond_true]
                              congr 2; funext k; cases k <;> simp [satStore]
                            have hClrCl := runs_clear satProg .sClause .clearClause .clauseLoop rfl (some cBit)
                              (satStore r3 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] cRest)
                            have hSClr : Function.update
                                (satStore r3 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] cRest)
                                .sClause [] =
                                satStore r3 [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] [] := by
                              funext k; cases k <;> rfl
                            simp only [satStore] at hClrCl
                            rw [hSClr] at hClrCl
                            have hr3_lt : r3.length + 1 ≤ rest1.length := by
                              have h1l : r1.length = rest1.length - b := by simp [r1]
                              have h2l : r2.length = rest2.length - b := by simp [r2]
                              have h3l : r3.length = rest3.length - b := by simp [r3]
                              have hs2l : (s2 :: rest2).length = r1.length := congrArg List.length hr1.symm
                              have hs3l : (s3 :: rest3).length = r2.length := congrArg List.length hr2.symm
                              simp only [List.length_cons] at hs2l hs3l
                              omega
                            have hr3_n : r3.length ≤ n := by simp at hlen; omega
                            obtain ⟨kRec, hkRec, hRec⟩ := ih r3 hr3_n none
                            refine ⟨_, ?_, (((((((hPop1.trans hRun1').trans hAdv1).trans hRun2').trans hAdv2).trans hRun3').trans hAdv3).trans hClrCl).trans hRec⟩
                            have hcRest : cRest.length ≤ 2 := by
                              rw [hcl, List.length_cons] at hcl3_len; omega
                            have hRecStep : (r3.length + 1) * ((w.length + 1) * (9 * b + 50) + 9 * b + 50) +
                                ((w.length + 1) * (9 * b + 50) + 9 * b + 50) ≤
                                (rest1.length + 1 + 1) * ((w.length + 1) * (9 * b + 50) + 9 * b + 50) := by
                              have : (r3.length + 1) + 1 ≤ rest1.length + 1 + 1 := by omega
                              simpa [Nat.add_mul] using Nat.mul_le_mul_right ((w.length + 1) * (9 * b + 50) + 9 * b + 50) this
                            simp only [List.length_cons]
                            nlinarith
                      · simp only [h3, ↓reduceIte] at hL3
                        obtain ⟨k3, hk3, hRun3⟩ := hL3
                        have hd3 : decodeLit3 b (s3 :: rest3) = none := by simp [decodeLit3, h3]
                        rw [hd3]
                        refine ⟨_, ?_, ((((hPop1.trans hRun1').trans hAdv1).trans hRun2').trans hAdv2).trans hRun3⟩
                        have hcl1 : cl1.length ≤ 1 := by dsimp [cl1]; split <;> simp
                        have hcl2 : cl2.length ≤ 2 := by dsimp [cl2]; split <;> (try simp) <;> omega
                        have hr3_le : rest3.length ≤ rest1.length := by
                          have h1l : r1.length = rest1.length - b := by simp [r1]
                          have h2l : r2.length = rest2.length - b := by simp [r2]
                          have hs2l : (s2 :: rest2).length = r1.length := congrArg List.length hr1.symm
                          have hs3l : (s3 :: rest3).length = r2.length := congrArg List.length hr2.symm
                          simp only [List.length_cons] at hs2l hs3l
                          omega
                        have hbig : (w.length + 1) * (9 * b + 50) + 9 * b + 50 ≤
                            (rest1.length + 1 + 1) * ((w.length + 1) * (9 * b + 50) + 9 * b + 50) :=
                          Nat.le_mul_of_pos_left _ (by omega)
                        simp only [List.length_nil, List.length_cons] at hk3 ⊢
                        nlinarith
                · simp only [h2, ↓reduceIte] at hL2
                  obtain ⟨k2, hk2, hRun2⟩ := hL2
                  have hd2 : decodeLit3 b (s2 :: rest2) = none := by simp [decodeLit3, h2]
                  rw [hd2]
                  refine ⟨_, ?_, ((hPop1.trans hRun1').trans hAdv1).trans hRun2⟩
                  have hcl1 : cl1.length ≤ 1 := by dsimp [cl1]; split <;> simp
                  have hr2_le : rest2.length ≤ rest1.length := by
                    have h1l : r1.length = rest1.length - b := by simp [r1]
                    have hs2l : (s2 :: rest2).length = r1.length := congrArg List.length hr1.symm
                    simp only [List.length_cons] at hs2l
                    omega
                  have hbig : (w.length + 1) * (9 * b + 50) + 9 * b + 50 ≤
                      (rest1.length + 1 + 1) * ((w.length + 1) * (9 * b + 50) + 9 * b + 50) :=
                    Nat.le_mul_of_pos_left _ (by omega)
                  simp only [List.length_nil, List.length_cons] at hk2 ⊢
                  nlinarith
          · simp only [h1, ↓reduceIte] at hL1
            obtain ⟨k1, hk1, hRun1⟩ := hL1
            have hd1 : decodeLit3 b (s1 :: rest1) = none := by simp [decodeLit3, h1]
            rw [hd1]
            refine ⟨_, ?_, hPop1.trans hRun1⟩
            have hbig : (w.length + 1) * (9 * b + 50) + 9 * b + 50 ≤
                (rest1.length + 1 + 1) * ((w.length + 1) * (9 * b + 50) + 9 * b + 50) :=
              Nat.le_mul_of_pos_left _ (by omega)
            simp only [List.length_nil, List.length_cons] at hk1 ⊢
            nlinarith

end SatVerifierMachine

theorem purePoly_satVerifier : PurePoly satVerifierFn := by
  let P : Polynomial ℕ :=
    Polynomial.C 100 * (Polynomial.X + Polynomial.C 4) ^ 3 + Polynomial.C 200
  refine ⟨mkPurePolyComputer .io .io .readN satProg P (fun z => ?_)⟩
  have hPoly : ∀ (steps : ℕ),
      steps ≤ 100 * (z.length + 4) ^ 3 + 200 → steps ≤ P.eval z.length := by
    intro steps hs
    simpa [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] using hs
  have hLinCube : 10 * z.length + 100 ≤ 100 * (z.length + 4) ^ 3 + 200 := by
    have : z.length + 4 ≤ (z.length + 4) ^ 3 := Nat.le_self_pow (by decide) _
    omega
  have hS0 : Function.update (fun _ : SatStack => []) .io z =
      satStore z [] [] [] [] [] [] [] [] [] [] [] [] := by
    funext k; cases k <;> rfl
  rw [hS0]
  have hReadN := sat_readN_run z [] none
  cases hu : parseUnary z with
  | none =>
      simp only [hu, List.length_nil] at hReadN
      obtain ⟨k, hk, hrun⟩ := hReadN
      have hfn : satVerifierFn z = [false] := by simp [satVerifierFn, parsePair, hu]
      rw [hfn]
      exact ⟨k, hrun, hPoly k (by omega)⟩
  | some p =>
      rcases p with ⟨n, rest⟩
      simp only [hu, List.append_nil] at hReadN
      obtain ⟨kN, hkN, hn_len, hRunN⟩ := hReadN
      have hReadX := sat_readX_run n rest [] (some false)
      by_cases hle : n ≤ rest.length
      · simp only [hle, ↓reduceIte, List.append_nil] at hReadX
        let x := rest.take n
        let w := rest.drop n
        have hp : parsePair z = some (x, w) := by
          simp [parsePair, hu, hle, x, w]
        have hx_len : x.length ≤ z.length := by
          have : x.length = n := by simp [x, Nat.min_eq_left hle]
          omega
        have hw_len : w.length ≤ z.length := by
          have : w.length = rest.length - n := by simp [w]
          omega
        -- saveW
        have hSaveW := runs_transfer satProg .io .sWsave (by decide) .saveW .restoreX rfl none
          (satStore w [] x.reverse [] [] [] [] [] [] [] [] [] [])
        have hSSaveW : Function.update
            (Function.update (satStore w [] x.reverse [] [] [] [] [] [] [] [] [] []) .io [])
            .sWsave (w.reverse ++ []) =
            satStore [] [] x.reverse w.reverse [] [] [] [] [] [] [] [] [] := by
          funext k; cases k <;> simp [satStore]
        simp only [satStore] at hSaveW
        rw [hSSaveW] at hSaveW
        -- restoreX
        have hRestX := runs_transfer satProg .sX .io (by decide) .restoreX .readB rfl none
          (satStore [] [] x.reverse w.reverse [] [] [] [] [] [] [] [] [])
        have hSRestX : Function.update
            (Function.update (satStore [] [] x.reverse w.reverse [] [] [] [] [] [] [] [] []) .sX [])
            .io (x.reverse.reverse ++ []) =
            satStore x [] [] w.reverse [] [] [] [] [] [] [] [] [] := by
          funext k; cases k <;> simp [satStore]
        simp only [satStore, List.length_reverse] at hRestX
        rw [hSRestX] at hRestX
        -- readB
        have hReadB := sat_readB_run x w.reverse [] none
        cases hbU : parseUnary x with
        | none =>
            simp only [hbU, List.length_nil] at hReadB
            obtain ⟨kB, hkB, hRunB⟩ := hReadB
            have hfn : satVerifierFn z = [false] := by
              simp [satVerifierFn, hp, evalSAT, decodeCNF3, hbU]
            rw [hfn]
            refine ⟨_, (((hRunN.trans hReadX).trans hSaveW).trans hRestX).trans hRunB, hPoly _ ?_⟩
            simp only [List.length_reverse] at hkB
            omega
        | some q =>
            rcases q with ⟨b, body⟩
            simp only [hbU, List.append_nil] at hReadB
            obtain ⟨kB, hkB, hb_len, hRunB⟩ := hReadB
            by_cases hb1 : 1 ≤ b
            · have hChk : Runs satProg
                  ⟨some .checkBPos, some false,
                    satStore body [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] []⟩
                  ⟨some .clauseLoop, some true,
                    satStore body [] [] w.reverse [] [] (List.replicate b true) [] [] [] [] [] []⟩ 1 := by
                cases b with
                | zero => omega
                | succ b' =>
                    apply Runs.step
                    simp only [step, satProg, stepAux, satStore, List.replicate_succ,
                      List.head?_cons, Option.isSome_some, Bool.cond_true]
              obtain ⟨kCl, hkCl, hRunCl⟩ := sat_clauseLoop_run b hb1 w body.length body le_rfl (some true)
              have hfn : satVerifierFn z = [evalClauses3 b w body] := by
                simp [satVerifierFn, hp, evalSAT, decodeCNF3, hbU, hb1, evalClauses3]
                cases decodeClauses3 b body.length body <;> rfl
              rw [hfn]
              refine ⟨_, (((((hRunN.trans hReadX).trans hSaveW).trans hRestX).trans hRunB).trans hChk).trans hRunCl, hPoly _ ?_⟩
              have hb_le : b ≤ z.length := by omega
              have hbody_le : body.length ≤ z.length := by omega
              have hinner : (w.length + 1) * (9 * b + 50) + 9 * b + 50 ≤ 50 * (z.length + 4) ^ 2 := by
                nlinarith
              have houter : (body.length + 1) * ((w.length + 1) * (9 * b + 50) + 9 * b + 50) ≤
                  (z.length + 4) * (50 * (z.length + 4) ^ 2) :=
                Nat.mul_le_mul (by omega) hinner
              have hcube : (z.length + 4) * (50 * (z.length + 4) ^ 2) = 50 * (z.length + 4) ^ 3 := by ring
              have hlin : 20 * z.length + 100 ≤ 50 * (z.length + 4) ^ 3 + 200 := by
                have : z.length + 4 ≤ (z.length + 4) ^ 3 := Nat.le_self_pow (by decide) _
                omega
              omega
            · have hb0 : b = 0 := by omega
              subst hb0
              have hChk : Runs satProg
                  ⟨some .checkBPos, some false,
                    satStore body [] [] w.reverse [] [] (List.replicate 0 true) [] [] [] [] [] []⟩
                  ⟨some .failIo, none,
                    satStore body [] [] w.reverse [] [] [] [] [] [] [] [] []⟩ 1 := by
                apply Runs.step
                simp only [step, satProg, stepAux, satStore, List.replicate_zero,
                  List.head?_nil, Option.isSome_none, Bool.cond_false]
              obtain ⟨kf, hfail, hkf⟩ := sat_fail_run none
                (satStore body [] [] w.reverse [] [] [] [] [] [] [] [] [])
              have hfn : satVerifierFn z = [false] := by
                simp [satVerifierFn, hp, evalSAT, decodeCNF3, hbU]
              rw [hfn]
              refine ⟨_, (((((hRunN.trans hReadX).trans hSaveW).trans hRestX).trans hRunB).trans hChk).trans hfail, hPoly _ ?_⟩
              simp only [satStore, List.length_nil, List.length_reverse] at hkf
              omega
      · simp only [hle, ↓reduceIte, List.length_nil] at hReadX
        obtain ⟨kX, hkX, hRunX⟩ := hReadX
        have hfn : satVerifierFn z = [false] := by simp [satVerifierFn, parsePair, hu, hle]
        rw [hfn]
        exact ⟨_, hRunN.trans hRunX, hPoly _ (by omega)⟩

theorem sat_in_np : SAT ∈ NP := by
  let V : Bits → Bool := fun z =>
    match parsePair z with
    | some (x, w) => evalSAT x w
    | none => false
  refine ⟨Polynomial.X, V, ?_, ?_⟩
  · have hV : (fun z => [V z]) = satVerifierFn := by
      funext z
      dsimp [V, satVerifierFn]
      cases parsePair z <;> rfl
    rw [hV]
    exact purePoly_satVerifier.inFPO emptyOracle
  · intro x
    simp [SAT, V, Polynomial.eval_X]

/-! ## Section 3: Helper Bridges for Cook–Levin -/

/-- Every function in `FP^∅` is computed by a no-query `PurePoly` machine. -/
theorem purePoly_of_inFPO_emptyOracle {f : Bits → Bits} (hf : InFPO emptyOracle f) :
    PurePoly f := by
  obtain ⟨r⟩ := hf
  refine ⟨PurePolyComputer.ofFinAlphabetComputer
    (PlanarHom.OracleSubstitution.substituteComputer r
      (PlanarHom.ConstantMachines.computer BitEncoding.bits BitEncoding.bits [false])) ?_⟩
  intro k
  cases k with
  | inl k => exact r.machine.finiteAlphabet k
  | inr k =>
      cases k with
      | inl _ => exact inferInstanceAs (Fintype Bool)
      | inr _ => exact inferInstanceAs (Fintype Bool)

section StrictExpVerifier

inductive PrependTrueLabel | start | halt deriving DecidableEq, Fintype

def prependTrueProg : PrependTrueLabel → Stmt (fun _ : Unit => Bool) PrependTrueLabel (Option Bool)
  | .start => .push () (fun _ => true) (.goto (fun _ => .halt))
  | .halt => .halt

private theorem purePoly_prependTrue : PurePoly (fun z : Bits => true :: z) := by
  refine ⟨mkPurePolyComputer () () .start prependTrueProg (Polynomial.C 4) (fun z => ?_)⟩
  have h1 : Runs prependTrueProg ⟨some .start, none, Function.update (fun _ => []) () z⟩
      ⟨some .halt, none, Function.update (fun _ => []) () (true :: z)⟩ 1 := by
    apply Runs.step
    simp [step, prependTrueProg, stepAux]
  have h2 : Runs prependTrueProg ⟨some .halt, none, Function.update (fun _ => []) () (true :: z)⟩
      ⟨none, none, Function.update (fun _ => []) () (true :: z)⟩ 1 := by
    apply Runs.step
    rfl
  exact ⟨2, h1.trans h2, by simp⟩

/-- Post-processor extracting the framed answer on `true :: rest`, or emitting `[false]` on `false :: _`. -/
def strictPostFn : Bits → Bits
  | true :: rest =>
      match BitEncoding.unframe rest with
      | some (ans, _) => ans
      | none => []
  | false :: _ => [false]
  | [] => []

inductive StrictPostStack | io | rev deriving DecidableEq, Fintype

inductive StrictPostLabel
  | start | unframe | clearRest | revAns | clearFalse | failIo | failRev | halt
  deriving DecidableEq, Fintype

def strictPostProg : StrictPostLabel →
    Stmt (fun _ : StrictPostStack => Bool) StrictPostLabel (Option Bool)
  | .start =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .unframe))
            (.goto (fun _ => .clearFalse)))
          (.load (fun _ => none) (.goto (fun _ => .halt))))
  | .unframe =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.pop .io (fun _ a => a)
              (.branch Option.isSome
                (.push .rev (fun v => v.getD false) (.goto (fun _ => .unframe)))
                (.goto (fun _ => .failIo))))
            (.goto (fun _ => .clearRest)))
          (.goto (fun _ => .failIo)))
  | .clearRest => clearStmt .io .clearRest .revAns
  | .revAns => transferStmt .rev .io .revAns .halt
  | .clearFalse =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.goto (fun _ => .clearFalse))
          (.push .io (fun _ => false) (.load (fun _ => none) (.goto (fun _ => .halt)))))
  | .failIo => clearStmt .io .failIo .failRev
  | .failRev => clearStmt .rev .failRev .halt
  | .halt => .halt

def spStore (io rev : Bits) : StrictPostStack → Bits
  | .io => io
  | .rev => rev

private theorem sp_unframe_run (rest acc : Bits) (v : Option Bool) :
    match BitEncoding.unframe rest with
    | some (ans, ctx) =>
        ∃ k, k ≤ rest.length + 1 ∧ ans.length ≤ rest.length ∧ ctx.length ≤ rest.length ∧
          Runs strictPostProg ⟨some .unframe, v, spStore rest acc⟩
            ⟨some .clearRest, some false, spStore ctx (ans.reverse ++ acc)⟩ k
    | none =>
        ∃ k revRem, k ≤ rest.length + 1 ∧ revRem.length ≤ rest.length + acc.length ∧
          Runs strictPostProg ⟨some .unframe, v, spStore rest acc⟩
            ⟨some .failIo, none, spStore [] revRem⟩ k := by
  match rest with
  | [] =>
      refine ⟨1, acc, by omega, by omega, ?_⟩
      apply Runs.step
      simp only [step, strictPostProg, stepAux, spStore, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 2; funext k; cases k <;> rfl
  | [true] =>
      refine ⟨1, acc, by omega, by simp, ?_⟩
      apply Runs.step
      simp only [step, strictPostProg, stepAux, spStore, List.head?_cons, List.tail_cons,
        Option.isSome_some, Option.getD_some, Bool.cond_true, Function.update_self,
        List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
      congr 2; funext k; cases k <;> simp [spStore]
  | false :: bs =>
      refine ⟨1, by simp, by simp, by simp, ?_⟩
      apply Runs.step
      simp only [step, strictPostProg, stepAux, spStore, List.head?_cons, List.tail_cons,
        Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
        List.reverse_nil, List.nil_append]
      congr 2; funext k; cases k <;> simp [spStore]
  | true :: b :: bs =>
      have h1 : Runs strictPostProg ⟨some .unframe, v, spStore (true :: b :: bs) acc⟩
          ⟨some .unframe, some b, spStore bs (b :: acc)⟩ 1 := by
        apply Runs.step
        simp only [step, strictPostProg, stepAux, spStore, List.head?_cons, List.tail_cons,
          Option.isSome_some, Option.getD_some, Bool.cond_true, Function.update_self,
          Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
        congr 2; funext k; cases k <;> simp [spStore]
      have hrec := sp_unframe_run bs (b :: acc) (some b)
      cases hu : BitEncoding.unframe bs with
      | none =>
          simp only [BitEncoding.unframe, hu] at hrec ⊢
          obtain ⟨k, revRem, hk, hrev, hrun⟩ := hrec
          exact ⟨1 + k, revRem, by simp; omega, by simp at hrev ⊢; omega, h1.trans hrun⟩
      | some p =>
          rcases p with ⟨ans, ctx⟩
          simp only [BitEncoding.unframe, hu] at hrec ⊢
          obtain ⟨k, hk, hans, hctx, hrun⟩ := hrec
          refine ⟨1 + k, by simp; omega, by simp; omega, by simp; omega, ?_⟩
          simpa [List.reverse_cons, List.append_assoc] using h1.trans hrun
termination_by rest.length

private theorem sp_clearFalse_run (rest : Bits) (v : Option Bool) :
    Runs strictPostProg ⟨some .clearFalse, v, spStore rest []⟩
      ⟨some .halt, none, spStore [false] []⟩ (rest.length + 1) := by
  induction rest generalizing v with
  | nil =>
      apply Runs.step
      simp only [step, strictPostProg, stepAux, spStore, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 2; funext k; cases k <;> simp [spStore]
  | cons b bs ih =>
      have h1 : Runs strictPostProg ⟨some .clearFalse, v, spStore (b :: bs) []⟩
          ⟨some .clearFalse, some b, spStore bs []⟩ 1 := by
        apply Runs.step
        simp only [step, strictPostProg, stepAux, spStore, List.head?_cons, List.tail_cons,
          Option.isSome_some, Bool.cond_true]
        congr 2; funext k; cases k <;> simp [spStore]
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans (ih (some b))

private theorem purePoly_strictPost : PurePoly strictPostFn := by
  let P : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 10
  refine ⟨mkPurePolyComputer .io .io .start strictPostProg P (fun w => ?_)⟩
  have hHalt : ∀ out : Bits,
      Runs strictPostProg ⟨some .halt, none, spStore out []⟩
        ⟨none, none, Function.update (fun _ => []) .io out⟩ 1 := by
    intro out
    have hS : spStore out [] = Function.update (fun _ => []) .io out := by
      funext k; cases k <;> rfl
    rw [hS]
    apply Runs.step; rfl
  have hS0 : Function.update (fun _ : StrictPostStack => []) .io w = spStore w [] := by
    funext k; cases k <;> rfl
  rw [hS0]
  cases w with
  | nil =>
      have h1 : Runs strictPostProg ⟨some .start, none, spStore [] []⟩
          ⟨some .halt, none, spStore [] []⟩ 1 := by
        apply Runs.step
        simp only [step, strictPostProg, stepAux, spStore, List.head?_nil, List.tail_nil,
          Option.isSome_none, Bool.cond_false]
        congr 2; funext k; cases k <;> rfl
      exact ⟨2, h1.trans (hHalt []), by simp [P]⟩
  | cons b rest =>
      cases b with
      | false =>
          have h1 : Runs strictPostProg ⟨some .start, none, spStore (false :: rest) []⟩
              ⟨some .clearFalse, some false, spStore rest []⟩ 1 := by
            apply Runs.step
            simp only [step, strictPostProg, stepAux, spStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false]
            congr 2; funext k; cases k <;> simp [spStore]
          refine ⟨_, (h1.trans (sp_clearFalse_run rest (some false))).trans (hHalt [false]), ?_⟩
          simp only [P, List.length_cons, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X]
          omega
      | true =>
          have h1 : Runs strictPostProg ⟨some .start, none, spStore (true :: rest) []⟩
              ⟨some .unframe, some true, spStore rest []⟩ 1 := by
            apply Runs.step
            simp only [step, strictPostProg, stepAux, spStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true]
            congr 2; funext k; cases k <;> simp [spStore]
          have hunf := sp_unframe_run rest [] (some true)
          cases hu : BitEncoding.unframe rest with
          | none =>
              simp only [hu] at hunf
              obtain ⟨k, revRem, hk, hrev, hrun⟩ := hunf
              have hc1 := runs_clear strictPostProg .io .failIo .failRev rfl none (spStore [] revRem)
              have hS1 : Function.update (spStore [] revRem) .io [] = spStore [] revRem := by
                funext k; cases k <;> rfl
              rw [hS1] at hc1
              have hc2 := runs_clear strictPostProg .rev .failRev .halt rfl none (spStore [] revRem)
              have hS2 : Function.update (spStore [] revRem) .rev [] = spStore [] [] := by
                funext k; cases k <;> rfl
              rw [hS2] at hc2
              rw [show strictPostFn (true :: rest) = [] by simp [strictPostFn, hu]]
              refine ⟨_, (((h1.trans hrun).trans hc1).trans hc2).trans (hHalt []), ?_⟩
              simp only [P, spStore, List.length_nil, List.length_cons, Polynomial.eval_add,
                Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hrev ⊢
              omega
          | some p =>
              rcases p with ⟨ans, ctx⟩
              simp only [hu, List.append_nil] at hunf
              obtain ⟨k, hk, hans, hctx, hrun⟩ := hunf
              have hc := runs_clear strictPostProg .io .clearRest .revAns rfl (some false)
                (spStore ctx ans.reverse)
              have hS1 : Function.update (spStore ctx ans.reverse) .io [] = spStore [] ans.reverse := by
                funext k; cases k <;> rfl
              rw [hS1] at hc
              have hr := runs_transfer strictPostProg .rev .io (by decide) .revAns .halt rfl none
                (spStore [] ans.reverse)
              have hS2 : Function.update (Function.update (spStore [] ans.reverse) .rev []) .io
                  (ans.reverse.reverse ++ []) = spStore ans [] := by
                funext k; cases k <;> simp [spStore]
              simp only [spStore, List.length_reverse] at hr
              rw [hS2] at hr
              rw [show strictPostFn (true :: rest) = ans by simp [strictPostFn, hu]]
              refine ⟨_, (((h1.trans hrun).trans hc).trans hr).trans (hHalt ans), ?_⟩
              simp only [P, spStore, List.length_cons, Polynomial.eval_add, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_X]
              omega

end StrictExpVerifier

/-- Strict normal form for `NP^A`: every `L ∈ NP^A` admits an exponent `e ≥ 1` and a
polynomial-time oracle verifier `V ∈ FP^A` that rejects every witness with `|w| > (|x| + 2)^e`. -/
theorem inNPO_exists_strict_exp_verifier {A : Oracle} {L : Set Bits} (hL : InNPO A L) :
    ∃ (e : ℕ) (V : Bits → Bool),
      1 ≤ e ∧
      InFPO A (fun z => [V z]) ∧
      (∀ x w, V (pairCode x w) = true → w.length ≤ (x.length + 2) ^ e) ∧
      (∀ x, x ∈ L ↔ ∃ w : Bits, w.length ≤ (x.length + 2) ^ e ∧ V (pairCode x w) = true) := by
  obtain ⟨e, V, he, hV, hspec⟩ := inNPO_exists_exp_verifier hL
  let V' : Bits → Bool := fun z =>
    match parsePair z with
    | some (x, w) => decide (w.length ≤ (x.length + 2) ^ e) && V z
    | none => false
  refine ⟨e, V', he, ?_, ?_, ?_⟩
  · have hpre : PurePoly (fun z => step3Branch e (true :: z) :: BitEncoding.frame z ++ (true :: z)) := by
      refine PurePoly.congr (PurePoly.comp purePoly_prependTrue (purePoly_step3Prep e)) (fun z => ?_)
      simp [Function.comp, step3Query]
    have hcomp := InFPO.composePrePost hpre (InFPO.condDispatch hV) purePoly_strictPost
    refine inFPO_of_fp_eq (fun z => ?_) hcomp
    dsimp [Function.comp, V']
    cases hp : parsePair z with
    | none =>
        simp [step3Branch, hp, condDispatchFn, strictPostFn]
    | some p =>
        rcases p with ⟨x, w⟩
        by_cases hle : w.length ≤ (x.length + 2) ^ e <;>
          simp [step3Branch, hp, hle, condDispatchFn, strictPostFn,
            BitEncoding.unframe_frame_append]
  · intro x w hV'
    simp only [V', parsePair_pairCode, Bool.and_eq_true, decide_eq_true_eq] at hV'
    exact hV'.1
  · intro x
    rw [hspec x]
    constructor
    · rintro ⟨w, hw, hVw⟩
      refine ⟨w, hw, ?_⟩
      simp [V', hw, hVw]
    · rintro ⟨w, hw, hV'w⟩
      simp only [V', parsePair_pairCode, Bool.and_eq_true, decide_eq_true_eq] at hV'w
      exact ⟨w, hw, hV'w.2⟩

end Mathproof.FortnowGrochow
