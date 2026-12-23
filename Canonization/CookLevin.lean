module

public import Canonization.Basic
public import Canonization.ArithmeticBounds
public import Canonization.OutputBounds
public import Canonization.Encodings
public import Canonization.OracleCombinators
public import Canonization.NPNormalForm
public import Canonization.PureMachines1
public import Canonization.PureMachines2
public import Canonization.SATCore

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# The Cook–Levin Theorem (`NP ≤_p SAT` and `SAT ∈ P ↔ P = NP`)

This file proves the Cook–Levin theorem for our concrete `FinTM2` / `OracleTM2`
model (`NP = NPO emptyOracle`, `P = PO emptyOracle`, `SAT` from `SATCore.lean`):

1. `np_reduces_sat`: every `L ∈ NP` admits a `PurePoly` many-one reduction to `SAT`.
2. `sat_in_p_iff_p_eq_np`: `SAT ∈ P ↔ P = NP`.

Architecture:
- Flatten any `FinTM2` program `tm.m` into atomic `MicroOp` instructions touching
  at most one stack at index 0, plus a self-looping `halted` state.
- Address tableau variables by fixed-width MSB-first bit concatenation `t ++ i ++ tag`.
- Emit initial/witness clauses at `t = 0`, forward-implication 2/3-clauses for
  `0 ≤ t < T`, `0 ≤ i ≤ S`, and a negative-unit acceptance clause at `t = T`.
- Prove soundness and completeness, and construct a concrete `PurePoly` transducer
  emitting `encodeCNF3 b (φ x)` using `mkPurePolyComputer` and `Runs`.
-/

set_option backward.isDefEq.respectTransparency false

namespace Mathproof.FortnowGrochow

open PlanarHom.Complexity
open Turing Turing.TM2

/-! ## Section 1: Ceiling Base-2 Logarithm, Bit Concatenation, and 3-CNF Helpers -/

/-- Ceiling base-2 logarithm: `clog2 n = ⌈log₂ n⌉` for `n ≥ 1`, and `clog2 0 = 0`. -/
def clog2 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => clog2 ((n + 3) / 2) + 1
termination_by n => n

theorem clog2_zero : clog2 0 = 0 := by rw [clog2]
theorem clog2_one : clog2 1 = 0 := by rw [clog2]

theorem clog2_add_two (n : ℕ) : clog2 (n + 2) = clog2 ((n + 3) / 2) + 1 := by
  rw [clog2]

theorem clLog2_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ clog2 n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [clog2_add_two]
  omega

theorem le_two_pow_clog2 {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 ^ clog2 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [clog2]
    | m + 2 =>
      rw [clog2_add_two, pow_succ']
      have hlt : (m + 3) / 2 < m + 2 := by omega
      have hpos : 1 ≤ (m + 3) / 2 := by omega
      have h := ih ((m + 3) / 2) hlt hpos
      omega

theorem two_pow_clog2_lt {n : ℕ} (hn : 1 ≤ n) : 2 ^ clog2 n < 2 * n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => simp [clog2]
    | m + 2 =>
      rw [clog2_add_two, pow_succ']
      have hlt : (m + 3) / 2 < m + 2 := by omega
      have hpos : 1 ≤ (m + 3) / 2 := by omega
      have h := ih ((m + 3) / 2) hlt hpos
      by_cases heven : (m + 2) % 2 = 0
      · have hdiv : 2 * ((m + 3) / 2) = m + 2 := by omega
        omega
      · have hm1 : m + 2 ≥ 3 := by omega
        have hk2 : 2 ≤ (m + 3) / 2 := by omega
        have hcp : 1 ≤ clog2 ((m + 3) / 2) := clLog2_pos hk2
        have hpow_even : 2 ^ clog2 ((m + 3) / 2) % 2 = 0 := by
          obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hcp
          rw [hr, pow_succ']
          omega
        omega

theorem clog2_le (n : ℕ) : clog2 n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [clog2]
    | 1 => simp [clog2]
    | m + 2 =>
      rw [clog2_add_two]
      have hlt : (m + 3) / 2 < m + 2 := by omega
      have h := ih ((m + 3) / 2) hlt
      omega

theorem clog2_ge_two {n : ℕ} (hn : 3 ≤ n) : 2 ≤ clog2 n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 3 = (m + 1) + 2 by omega, clog2_add_two]
  have : 2 ≤ (m + 1 + 3) / 2 := by omega
  have := clLog2_pos this
  omega

theorem toBitsMSB_zero (b : ℕ) : toBitsMSB b 0 = List.replicate b false := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp [toBitsMSB, ih, List.replicate_succ']

theorem toBitsMSB_max (b : ℕ) : toBitsMSB b (2 ^ b - 1) = List.replicate b true := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have hdiv : (2 ^ (b + 1) - 1) / 2 = 2 ^ b - 1 := by
      rw [pow_succ']
      omega
    have hmod : (2 ^ (b + 1) - 1) % 2 = 1 := by
      rw [pow_succ']
      omega
    simp only [toBitsMSB, hdiv, hmod, beq_self_eq_true, ih, List.replicate_succ']

theorem toBitsMSB_append (a b x y : ℕ) (hy : y < 2 ^ b) :
    toBitsMSB (a + b) (x * 2 ^ b + y) = toBitsMSB a x ++ toBitsMSB b y := by
  induction b generalizing y with
  | zero =>
    have hy0 : y = 0 := by omega
    subst hy0
    simp [toBitsMSB]
  | succ b ih =>
    rw [← Nat.add_assoc, toBitsMSB, toBitsMSB]
    have hpow : 2 ^ (b + 1) = 2 ^ b * 2 := pow_succ 2 b
    have hdiv : (x * 2 ^ (b + 1) + y) / 2 = x * 2 ^ b + y / 2 := by
      rw [hpow, ← Nat.mul_assoc]
      omega
    have hmod : (x * 2 ^ (b + 1) + y) % 2 = y % 2 := by
      rw [hpow, ← Nat.mul_assoc]
      omega
    have hy' : y / 2 < 2 ^ b := by
      rw [hpow] at hy
      omega
    rw [hdiv, hmod, ih (y / 2) hy', List.append_assoc]

/-- Packed variable index corresponding to bit-concatenation `t ++ i ++ tag`. -/
def varIdx (_b_t b_s c_bits t i tag : ℕ) : ℕ :=
  (t * 2 ^ b_s + i) * 2 ^ c_bits + tag

theorem varIdx_lt {b_t b_s c_bits t i tag : ℕ}
    (ht : t < 2 ^ b_t) (hi : i < 2 ^ b_s) (htag : tag < 2 ^ c_bits) :
    varIdx b_t b_s c_bits t i tag < 2 ^ (b_t + b_s + c_bits) := by
  unfold varIdx
  have h1 : t * 2 ^ b_s + i < 2 ^ (b_t + b_s) := by
    rw [pow_add]
    have hle : t + 1 ≤ 2 ^ b_t := ht
    have hmul : (t + 1) * 2 ^ b_s ≤ 2 ^ b_t * 2 ^ b_s := Nat.mul_le_mul_right _ hle
    have hring : (t + 1) * 2 ^ b_s = t * 2 ^ b_s + 2 ^ b_s := by ring
    omega
  rw [pow_add]
  have hle2 : t * 2 ^ b_s + i + 1 ≤ 2 ^ (b_t + b_s) := h1
  have hmul2 : (t * 2 ^ b_s + i + 1) * 2 ^ c_bits ≤ 2 ^ (b_t + b_s) * 2 ^ c_bits :=
    Nat.mul_le_mul_right _ hle2
  have hring2 : (t * 2 ^ b_s + i + 1) * 2 ^ c_bits =
      (t * 2 ^ b_s + i) * 2 ^ c_bits + 2 ^ c_bits := by ring
  omega

theorem varIdx_inj {b_t b_s c_bits t₁ i₁ tag₁ t₂ i₂ tag₂ : ℕ}
    (hi₁ : i₁ < 2 ^ b_s) (hi₂ : i₂ < 2 ^ b_s)
    (htag₁ : tag₁ < 2 ^ c_bits) (htag₂ : tag₂ < 2 ^ c_bits)
    (heq : varIdx b_t b_s c_bits t₁ i₁ tag₁ = varIdx b_t b_s c_bits t₂ i₂ tag₂) :
    t₁ = t₂ ∧ i₁ = i₂ ∧ tag₁ = tag₂ := by
  unfold varIdx at heq
  have htag : tag₁ = tag₂ := by
    have h1 := congrArg (· % 2 ^ c_bits) heq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt htag₁, Nat.mod_eq_of_lt htag₂] at h1
    exact h1
  subst htag
  have hposC : 0 < 2 ^ c_bits := Nat.two_pow_pos c_bits
  have hti : t₁ * 2 ^ b_s + i₁ = t₂ * 2 ^ b_s + i₂ := by
    have h1 : (t₁ * 2 ^ b_s + i₁) * 2 ^ c_bits = (t₂ * 2 ^ b_s + i₂) * 2 ^ c_bits := by omega
    exact Nat.eq_of_mul_eq_mul_right hposC h1
  have hi : i₁ = i₂ := by
    have h1 := congrArg (· % 2 ^ b_s) hti
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at h1
    exact h1
  subst hi
  have hposS : 0 < 2 ^ b_s := Nat.two_pow_pos b_s
  have ht : t₁ = t₂ := by
    have h1 : t₁ * 2 ^ b_s = t₂ * 2 ^ b_s := by omega
    exact Nat.eq_of_mul_eq_mul_right hposS h1
  exact ⟨ht, rfl, rfl⟩

theorem toBitsMSB_varIdx {b_t b_s c_bits t i tag : ℕ}
    (hi : i < 2 ^ b_s) (htag : tag < 2 ^ c_bits) :
    toBitsMSB (b_t + b_s + c_bits) (varIdx b_t b_s c_bits t i tag) =
      toBitsMSB b_t t ++ toBitsMSB b_s i ++ toBitsMSB c_bits tag := by
  unfold varIdx
  rw [toBitsMSB_append (b_t + b_s) c_bits (t * 2 ^ b_s + i) tag htag]
  rw [toBitsMSB_append b_t b_s t i hi]

theorem evalLit3_not_both (w : Bits) (v : ℕ) :
    ¬ (evalLit3 w (true, v) = true ∧ evalLit3 w (false, v) = true) := by
  rintro ⟨h1, h2⟩
  unfold evalLit3 at h1 h2
  cases h : w[v]? with
  | none => simp [h] at h1
  | some b =>
    simp [h] at h1 h2
    rw [h1] at h2
    cases h2

theorem evalLit3_of_unit {w : Bits} {l : Lit3}
    (h : evalClause3 w (l, l, l) = true) : evalLit3 w l = true := by
  simp only [evalClause3, Bool.or_self] at h
  exact h

theorem evalLit3_of_imp2 {w : Bits} {a b : ℕ}
    (hcl : evalClause3 w ((false, a), (true, b), (true, b)) = true)
    (ha : evalLit3 w (true, a) = true) : evalLit3 w (true, b) = true := by
  simp only [evalClause3, Bool.or_eq_true] at hcl
  rcases hcl with (hfa | hb) | hb
  · exact absurd ⟨ha, hfa⟩ (evalLit3_not_both w a)
  · exact hb
  · exact hb

theorem evalLit3_of_imp3 {w : Bits} {a b c : ℕ}
    (hcl : evalClause3 w ((false, a), (false, b), (true, c)) = true)
    (ha : evalLit3 w (true, a) = true) (hb : evalLit3 w (true, b) = true) :
    evalLit3 w (true, c) = true := by
  simp only [evalClause3, Bool.or_eq_true] at hcl
  rcases hcl with (hfa | hfb) | hc
  · exact absurd ⟨ha, hfa⟩ (evalLit3_not_both w a)
  · exact absurd ⟨hb, hfb⟩ (evalLit3_not_both w b)
  · exact hc

/-! ## Section 2: Micro-Step Flattening of `FinTM2` -/

section MicroMachine

/-- Atomic micro-instruction touching at most one stack at index 0. -/
inductive MicroOp {K : Type} (Γ : K → Type) (Λ σ PC : Type)
  | push (k : K) (f : σ → Γ k) (next : PC)
  | peek (k : K) (f : σ → Option (Γ k) → σ) (next : PC)
  | pop (k : K) (f : σ → Option (Γ k) → σ) (next : PC)
  | load (f : σ → σ) (next : PC)
  | branch (f : σ → Bool) (nextT nextF : PC)
  | goto (f : σ → Λ)
  | halt

def MicroOp.map {K : Type} {Γ : K → Type} {Λ σ PC₁ PC₂ : Type} (g : PC₁ → PC₂) :
    MicroOp Γ Λ σ PC₁ → MicroOp Γ Λ σ PC₂
  | .push k f next => .push k f (g next)
  | .peek k f next => .peek k f (g next)
  | .pop k f next => .pop k f (g next)
  | .load f next => .load f (g next)
  | .branch f nt nf => .branch f (g nt) (g nf)
  | .goto f => .goto f
  | .halt => .halt

/-- Finite type of program locations inside a single `TM2.Stmt` AST. -/
def SubPC {K : Type} {Γ : K → Type} {Λ σ : Type} : Stmt Γ Λ σ → Type
  | .push _ _ q => Option (SubPC q)
  | .peek _ _ q => Option (SubPC q)
  | .pop _ _ q => Option (SubPC q)
  | .load _ q => Option (SubPC q)
  | .branch _ q r => Option (SubPC q ⊕ SubPC r)
  | .goto _ => Unit
  | .halt => Unit

instance SubPC.instDecidableEq {K : Type} {Γ : K → Type} {Λ σ : Type} :
    ∀ s : Stmt Γ Λ σ, DecidableEq (SubPC s)
  | .push _ _ q => letI := instDecidableEq q; inferInstanceAs (DecidableEq (Option (SubPC q)))
  | .peek _ _ q => letI := instDecidableEq q; inferInstanceAs (DecidableEq (Option (SubPC q)))
  | .pop _ _ q => letI := instDecidableEq q; inferInstanceAs (DecidableEq (Option (SubPC q)))
  | .load _ q => letI := instDecidableEq q; inferInstanceAs (DecidableEq (Option (SubPC q)))
  | .branch _ q r =>
    letI := instDecidableEq q
    letI := instDecidableEq r
    inferInstanceAs (DecidableEq (Option (SubPC q ⊕ SubPC r)))
  | .goto _ => inferInstanceAs (DecidableEq Unit)
  | .halt => inferInstanceAs (DecidableEq Unit)

instance SubPC.instFintype {K : Type} {Γ : K → Type} {Λ σ : Type} :
    ∀ s : Stmt Γ Λ σ, Fintype (SubPC s)
  | .push _ _ q => letI := instFintype q; inferInstanceAs (Fintype (Option (SubPC q)))
  | .peek _ _ q => letI := instFintype q; inferInstanceAs (Fintype (Option (SubPC q)))
  | .pop _ _ q => letI := instFintype q; inferInstanceAs (Fintype (Option (SubPC q)))
  | .load _ q => letI := instFintype q; inferInstanceAs (Fintype (Option (SubPC q)))
  | .branch _ q r =>
    letI := instFintype q
    letI := instFintype r
    inferInstanceAs (Fintype (Option (SubPC q ⊕ SubPC r)))
  | .goto _ => inferInstanceAs (Fintype Unit)
  | .halt => inferInstanceAs (Fintype Unit)

/-- Entry location of a `Stmt` AST. -/
def subEntry {K : Type} {Γ : K → Type} {Λ σ : Type} : (s : Stmt Γ Λ σ) → SubPC s
  | .push _ _ _ => none
  | .peek _ _ _ => none
  | .pop _ _ _ => none
  | .load _ _ => none
  | .branch _ _ _ => none
  | .goto _ => ()
  | .halt => ()

/-- Maximum number of micro-steps to execute a `Stmt` AST. -/
def stmtDepth {K : Type} {Γ : K → Type} {Λ σ : Type} : Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtDepth q
  | .peek _ _ q => 1 + stmtDepth q
  | .pop _ _ q => 1 + stmtDepth q
  | .load _ q => 1 + stmtDepth q
  | .branch _ q r => 1 + max (stmtDepth q) (stmtDepth r)
  | .goto _ => 1
  | .halt => 1

theorem stmtDepth_pos {K : Type} {Γ : K → Type} {Λ σ : Type} (s : Stmt Γ Λ σ) :
    1 ≤ stmtDepth s := by
  cases s <;> simp [stmtDepth]

/-- Atomic micro-operation at location `p : SubPC s` inside `s`. -/
def microOpOf {K : Type} {Γ : K → Type} {Λ σ : Type} :
    (s : Stmt Γ Λ σ) → SubPC s → MicroOp Γ Λ σ (SubPC s)
  | .push k f q, none => .push k f (some (subEntry q))
  | .push _ _ q, some p => (microOpOf q p).map some
  | .peek k f q, none => .peek k f (some (subEntry q))
  | .peek _ _ q, some p => (microOpOf q p).map some
  | .pop k f q, none => .pop k f (some (subEntry q))
  | .pop _ _ q, some p => (microOpOf q p).map some
  | .load f q, none => .load f (some (subEntry q))
  | .load _ q, some p => (microOpOf q p).map some
  | .branch f q r, none => .branch f (some (.inl (subEntry q))) (some (.inr (subEntry r)))
  | .branch _ q _, some (.inl p) => (microOpOf q p).map (fun x => some (.inl x))
  | .branch _ _ r, some (.inr p) => (microOpOf r p).map (fun x => some (.inr x))
  | .goto f, () => .goto f
  | .halt, () => .halt

theorem MicroOp.map_comp {K : Type} {Γ : K → Type} {Λ σ PC₁ PC₂ PC₃ : Type}
    (g : PC₂ → PC₃) (f : PC₁ → PC₂) (op : MicroOp Γ Λ σ PC₁) :
    (op.map f).map g = op.map (g ∘ f) := by
  cases op <;> rfl

/-- Program counter of the flattened micro-machine for `tm : FinTM2`. -/
abbrev MicroPC (tm : FinTM2) := Σ l : tm.Λ, SubPC (tm.m l)

/-- Control state `(pc, var)` where `pc = none` is the self-looping halted state. -/
abbrev MicroCtrl (tm : FinTM2) := Option (MicroPC tm) × tm.σ

/-- Full micro-machine configuration `(ctrl, stacks)`. -/
abbrev MicroCfg (tm : FinTM2) := MicroCtrl tm × (∀ k : tm.K, List (tm.Γ k))

noncomputable instance MicroPC.instDecidableEq (tm : FinTM2) : DecidableEq (MicroPC tm) := by
  classical infer_instance

instance MicroPC.instFintype (tm : FinTM2) : Fintype (MicroPC tm) := by
  letI := tm.ΛFin
  letI : ∀ l : tm.Λ, Fintype (SubPC (tm.m l)) := fun l => SubPC.instFintype (tm.m l)
  infer_instance

noncomputable instance MicroCtrl.instDecidableEq (tm : FinTM2) : DecidableEq (MicroCtrl tm) := by
  classical infer_instance

instance MicroCtrl.instFintype (tm : FinTM2) : Fintype (MicroCtrl tm) := by
  letI := tm.σFin
  infer_instance

/-- Micro-operation at `pc : MicroPC tm`. -/
def microOpAt (tm : FinTM2) (pc : MicroPC tm) : MicroOp tm.Γ tm.Λ tm.σ (MicroPC tm) :=
  (microOpOf (tm.m pc.1) pc.2).map (fun p => ⟨pc.1, p⟩)

/-- Single deterministic micro-step (halted configurations self-loop). -/
def microStep (tm : FinTM2) : MicroCfg tm → MicroCfg tm
  | ((none, v), S) => ((none, v), S)
  | ((some pc, v), S) =>
    match microOpAt tm pc with
    | .push k f next => ((some next, v), Function.update S k (f v :: S k))
    | .peek k f next => ((some next, f v (S k).head?), S)
    | .pop k f next => ((some next, f v (S k).head?), Function.update S k (S k).tail)
    | .load f next => ((some next, f v), S)
    | .branch f nt nf => ((some (if f v then nt else nf), v), S)
    | .goto f => ((some ⟨f v, subEntry (tm.m (f v))⟩, v), S)
    | .halt => ((none, v), S)

theorem microStep_halted (tm : FinTM2) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    microStep tm ((none, v), S) = ((none, v), S) := rfl

theorem microStep_iterate_halted (tm : FinTM2) (n : ℕ) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    (microStep tm)^[n] ((none, v), S) = ((none, v), S) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, microStep_halted, ih]

/-- Lift a macro-machine configuration `tm.Cfg` to a micro-machine configuration. -/
def liftCfg (tm : FinTM2) (c : tm.Cfg) : MicroCfg tm :=
  ((c.l.map fun l => ⟨l, subEntry (tm.m l)⟩, c.var), c.stk)

/-- Maximum `stmtDepth` across all labels of `tm`. -/
def maxDepth (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => stmtDepth (tm.m l)) + 1

private theorem microStep_simulates_stmt (tm : FinTM2)
    (s : Stmt tm.Γ tm.Λ tm.σ) (emb : SubPC s → MicroPC tm)
    (hemb : ∀ p, microOpAt tm (emb p) = (microOpOf s p).map emb)
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    ∃ n, 1 ≤ n ∧ n ≤ stmtDepth s ∧
      (microStep tm)^[n] ((some (emb (subEntry s)), v), S) =
        liftCfg tm (stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih =>
    have hstep : microStep tm ((some (emb none), v), S) =
        ((some (emb (some (subEntry q))), v), Function.update S k (f v :: S k)) := by
      simp [microStep, hemb none, microOpOf, MicroOp.map]
    have hemb' : ∀ p, microOpAt tm (emb (some p)) = (microOpOf q p).map (emb ∘ some) := by
      intro p; rw [hemb (some p)]; simp [microOpOf, MicroOp.map_comp]
    obtain ⟨n, hn1, hnd, hrun⟩ := ih (emb ∘ some) hemb' v (Function.update S k (f v :: S k))
    refine ⟨n + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    change (microStep tm)^[n] (microStep tm ((some (emb none), v), S)) = _
    rw [hstep]
    simpa [stepAux] using hrun
  | peek k f q ih =>
    have hstep : microStep tm ((some (emb none), v), S) =
        ((some (emb (some (subEntry q))), f v (S k).head?), S) := by
      simp [microStep, hemb none, microOpOf, MicroOp.map]
    have hemb' : ∀ p, microOpAt tm (emb (some p)) = (microOpOf q p).map (emb ∘ some) := by
      intro p; rw [hemb (some p)]; simp [microOpOf, MicroOp.map_comp]
    obtain ⟨n, hn1, hnd, hrun⟩ := ih (emb ∘ some) hemb' (f v (S k).head?) S
    refine ⟨n + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    change (microStep tm)^[n] (microStep tm ((some (emb none), v), S)) = _
    rw [hstep]
    simpa [stepAux] using hrun
  | pop k f q ih =>
    have hstep : microStep tm ((some (emb none), v), S) =
        ((some (emb (some (subEntry q))), f v (S k).head?), Function.update S k (S k).tail) := by
      simp [microStep, hemb none, microOpOf, MicroOp.map]
    have hemb' : ∀ p, microOpAt tm (emb (some p)) = (microOpOf q p).map (emb ∘ some) := by
      intro p; rw [hemb (some p)]; simp [microOpOf, MicroOp.map_comp]
    obtain ⟨n, hn1, hnd, hrun⟩ := ih (emb ∘ some) hemb' (f v (S k).head?) (Function.update S k (S k).tail)
    refine ⟨n + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    change (microStep tm)^[n] (microStep tm ((some (emb none), v), S)) = _
    rw [hstep]
    simpa [stepAux] using hrun
  | load f q ih =>
    have hstep : microStep tm ((some (emb none), v), S) =
        ((some (emb (some (subEntry q))), f v), S) := by
      simp [microStep, hemb none, microOpOf, MicroOp.map]
    have hemb' : ∀ p, microOpAt tm (emb (some p)) = (microOpOf q p).map (emb ∘ some) := by
      intro p; rw [hemb (some p)]; simp [microOpOf, MicroOp.map_comp]
    obtain ⟨n, hn1, hnd, hrun⟩ := ih (emb ∘ some) hemb' (f v) S
    refine ⟨n + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
    rw [Function.iterate_succ_apply]
    change (microStep tm)^[n] (microStep tm ((some (emb none), v), S)) = _
    rw [hstep]
    simpa [stepAux] using hrun
  | branch f q r ihq ihr =>
    have hstep : microStep tm ((some (emb none), v), S) =
        ((some (if f v then emb (some (.inl (subEntry q))) else emb (some (.inr (subEntry r)))), v), S) := by
      simp [microStep, hemb none, microOpOf, MicroOp.map]
    cases hfv : f v with
    | true =>
      have hemb' : ∀ p, microOpAt tm (emb (some (.inl p))) =
          (microOpOf q p).map (fun x => emb (some (.inl x))) := by
        intro p; rw [hemb (some (.inl p))]; simp [microOpOf, MicroOp.map_comp, Function.comp_def]
      obtain ⟨n, hn1, hnd, hrun⟩ := ihq (fun x => emb (some (.inl x))) hemb' v S
      refine ⟨n + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      change (microStep tm)^[n] (microStep tm ((some (emb none), v), S)) = _
      rw [hstep, hfv]
      simpa [stepAux, hfv] using hrun
    | false =>
      have hemb' : ∀ p, microOpAt tm (emb (some (.inr p))) =
          (microOpOf r p).map (fun x => emb (some (.inr x))) := by
        intro p; rw [hemb (some (.inr p))]; simp [microOpOf, MicroOp.map_comp, Function.comp_def]
      obtain ⟨n, hn1, hnd, hrun⟩ := ihr (fun x => emb (some (.inr x))) hemb' v S
      refine ⟨n + 1, by omega, by simp [stmtDepth]; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      change (microStep tm)^[n] (microStep tm ((some (emb none), v), S)) = _
      rw [hstep, hfv]
      simpa [stepAux, hfv] using hrun
  | goto f =>
    refine ⟨1, le_rfl, by simp [stmtDepth], ?_⟩
    simp [microStep, hemb (), microOpOf, MicroOp.map, liftCfg, stepAux, subEntry]
  | halt =>
    refine ⟨1, le_rfl, by simp [stmtDepth], ?_⟩
    simp [microStep, hemb (), microOpOf, MicroOp.map, liftCfg, stepAux, subEntry]

theorem microStep_simulates_step (tm : FinTM2) {c₁ c₂ : tm.Cfg}
    (h : tm.step c₁ = some c₂) :
    ∃ n, 1 ≤ n ∧ n ≤ maxDepth tm ∧ (microStep tm)^[n] (liftCfg tm c₁) = liftCfg tm c₂ := by
  let := tm.ΛFin
  rcases c₁ with ⟨l, v, S⟩
  cases l with
  | none => simp [FinTM2.step, step] at h
  | some l =>
    simp only [FinTM2.step, step, Option.some.injEq] at h
    subst h
    obtain ⟨n, hn1, hnd, hrun⟩ :=
      microStep_simulates_stmt tm (tm.m l) (fun p => ⟨l, p⟩) (fun _ => rfl) v S
    have hle : stmtDepth (tm.m l) ≤ maxDepth tm := by
      unfold maxDepth
      have := Finset.le_sup (f := fun l' : tm.Λ => stmtDepth (tm.m l')) (Finset.mem_univ l)
      omega
    exact ⟨n, hn1, le_trans hnd hle, hrun⟩

theorem microStep_simulates_run (tm : FinTM2) {c₁ c₂ : tm.Cfg} {steps : ℕ}
    (h : (flip Option.bind tm.step)^[steps] (some c₁) = some c₂) :
    ∃ n, n ≤ maxDepth tm * steps ∧ (microStep tm)^[n] (liftCfg tm c₁) = liftCfg tm c₂ := by
  induction steps generalizing c₁ with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
    subst h
    exact ⟨0, by simp, rfl⟩
  | succ steps ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip Option.bind tm.step)^[steps] (tm.step c₁) = some c₂ at h
    cases hs : tm.step c₁ with
    | none =>
      rw [hs] at h
      have hnone : ∀ m, (flip Option.bind tm.step)^[m] none = none := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
      rw [hnone] at h
      cases h
    | some c' =>
      rw [hs] at h
      obtain ⟨n₁, _, hn₁, h1⟩ := microStep_simulates_step tm hs
      obtain ⟨n₂, hn₂, h2⟩ := ih h
      refine ⟨n₁ + n₂, ?_, ?_⟩
      · calc n₁ + n₂ ≤ maxDepth tm + maxDepth tm * steps := Nat.add_le_add hn₁ hn₂
          _ = maxDepth tm * (steps + 1) := by ring
      · rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

theorem microStep_stack_length_le_one (tm : FinTM2) (cfg : MicroCfg tm) (k : tm.K) :
    ((microStep tm cfg).2 k).length ≤ (cfg.2 k).length + 1 := by
  rcases cfg with ⟨⟨pc, v⟩, S⟩
  cases pc with
  | none => simp [microStep]
  | some pc =>
    dsimp only [microStep]
    cases microOpAt tm pc with
    | push k' f next =>
      dsimp only
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk]
    | peek k' f next => simp
    | pop k' f next =>
      dsimp only
      by_cases hk : k = k'
      · subst hk; simp; omega
      · simp [hk]
    | load f next => simp
    | branch f nt nf => simp
    | goto f => simp
    | halt => simp

theorem microStep_stack_length_le (tm : FinTM2) (cfg : MicroCfg tm) (t : ℕ) (k : tm.K) :
    (((microStep tm)^[t] cfg).2 k).length ≤ (cfg.2 k).length + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have h1 := microStep_stack_length_le_one tm ((microStep tm)^[t] cfg) k
    omega

end MicroMachine

/-! ## Section 3: Clause Templates and Cook–Levin Formula -/

section TableauFormula

/-- Time slot in a literal template. -/
inductive TSlot | zero | curT | nextT | maxT deriving DecidableEq, Fintype

/-- Stack-index slot in a literal template. -/
inductive ISlot | zero | curI | nextI | maxI deriving DecidableEq, Fintype

/-- Symbolic literal template parameterized by `(t, i)` and constant `tag`. -/
structure LitTemplate where
  sign : Bool
  tSlot : TSlot
  iSlot : ISlot
  tag : ℕ

/-- Symbolic 3-CNF clause template. -/
abbrev ClauseTemplate := LitTemplate × LitTemplate × LitTemplate

@[simp] def evalTSlot (b_t t : ℕ) : TSlot → ℕ
  | .zero => 0
  | .curT => t
  | .nextT => t + 1
  | .maxT => 2 ^ b_t - 1

@[simp] def evalISlot (b_s i : ℕ) : ISlot → ℕ
  | .zero => 0
  | .curI => i
  | .nextI => i + 1
  | .maxI => 2 ^ b_s - 1

def evalLitTemplate (b_t b_s c_bits t i : ℕ) (lt : LitTemplate) : Lit3 :=
  (lt.sign, varIdx b_t b_s c_bits (evalTSlot b_t t lt.tSlot) (evalISlot b_s i lt.iSlot) lt.tag)

def evalClauseTemplate (b_t b_s c_bits t i : ℕ) (ct : ClauseTemplate) : Clause3 :=
  (evalLitTemplate b_t b_s c_bits t i ct.1,
   evalLitTemplate b_t b_s c_bits t i ct.2.1,
   evalLitTemplate b_t b_s c_bits t i ct.2.2)

def evalTemplateList (b_t b_s c_bits t i : ℕ) (ts : List ClauseTemplate) : CNF3 :=
  ts.map (evalClauseTemplate b_t b_s c_bits t i)

@[simp] def unitT (l : LitTemplate) : ClauseTemplate := (l, l, l)

@[simp] def imp2T (ta : TSlot) (ia : ISlot) (taga : ℕ) (tb : TSlot) (ib : ISlot) (tagb : ℕ) :
    ClauseTemplate :=
  (⟨false, ta, ia, taga⟩, ⟨true, tb, ib, tagb⟩, ⟨true, tb, ib, tagb⟩)

@[simp] def imp3T (ta : TSlot) (ia : ISlot) (taga : ℕ) (tb : TSlot) (ib : ISlot) (tagb : ℕ)
    (tc : TSlot) (ic : ISlot) (tagc : ℕ) : ClauseTemplate :=
  (⟨false, ta, ia, taga⟩, ⟨false, tb, ib, tagb⟩, ⟨true, tc, ic, tagc⟩)

/-- Fixed verifier machine parameters for the Cook–Levin tableau. -/
structure TableauSpec where
  tm : FinTM2
  finΓ : ∀ k, Fintype (tm.Γ k)
  inputAlphabet : tm.Γ tm.k₀ ≃ Bool
  outputAlphabet : tm.Γ tm.k₁ ≃ Bool
  e : ℕ
  he : 1 ≤ e
  d : ℕ
  hd : e < d

namespace TableauSpec

/-- Stack-cell tag `(k, a)`. -/
abbrev CellTag (spec : TableauSpec) := Σ k : spec.tm.K, Option (spec.tm.Γ k)

instance instFintypeCellTag (spec : TableauSpec) : Fintype spec.CellTag := by
  letI := spec.tm.kFin
  letI : ∀ k, Fintype (spec.tm.Γ k) := spec.finΓ
  infer_instance

noncomputable instance instDecidableEqCellTag (spec : TableauSpec) : DecidableEq spec.CellTag := by
  classical infer_instance

/-- Tag indexing control states and `(stack, Option symbol)` pairs. -/
abbrev Tag (spec : TableauSpec) := MicroCtrl spec.tm ⊕ spec.CellTag

instance instFintypeTag (spec : TableauSpec) : Fintype spec.Tag :=
  inferInstanceAs (Fintype (MicroCtrl spec.tm ⊕ spec.CellTag))

noncomputable instance instDecidableEqTag (spec : TableauSpec) : DecidableEq spec.Tag := by
  classical infer_instance

/-- Bit width of tags. -/
noncomputable def c_bits (spec : TableauSpec) : ℕ :=
  clog2 (Fintype.card spec.Tag)

theorem card_ctrl_ge_two (spec : TableauSpec) : 2 ≤ Fintype.card (MicroCtrl spec.tm) := by
  have hne : ((none : Option (MicroPC spec.tm)), spec.tm.initialState) ≠
      (some ⟨spec.tm.main, subEntry (spec.tm.m spec.tm.main)⟩, spec.tm.initialState) := by
    intro h; injection h with h1; cases h1
  have hsub : ({((none : Option (MicroPC spec.tm)), spec.tm.initialState),
      (some ⟨spec.tm.main, subEntry (spec.tm.m spec.tm.main)⟩, spec.tm.initialState)} :
      Finset (MicroCtrl spec.tm)) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hcard
  exact hcard

theorem card_cells_ge_two (spec : TableauSpec) :
    2 ≤ Fintype.card spec.CellTag := by
  have hne : (⟨spec.tm.k₀, (none : Option (spec.tm.Γ spec.tm.k₀))⟩ : spec.CellTag) ≠
      ⟨spec.tm.k₀, some (spec.inputAlphabet.symm false)⟩ := by
    intro h; cases h
  have hsub : ({(⟨spec.tm.k₀, (none : Option (spec.tm.Γ spec.tm.k₀))⟩ : spec.CellTag),
      ⟨spec.tm.k₀, some (spec.inputAlphabet.symm false)⟩} :
      Finset spec.CellTag) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hcard
  exact hcard

theorem card_tag_ge_four (spec : TableauSpec) : 4 ≤ Fintype.card spec.Tag := by
  rw [Fintype.card_sum]
  have h1 := spec.card_ctrl_ge_two
  have h2 := spec.card_cells_ge_two
  omega

theorem c_bits_ge_two (spec : TableauSpec) : 2 ≤ spec.c_bits :=
  clog2_ge_two (by have := spec.card_tag_ge_four; omega)

/-- Canonical tag index in `{0, ..., |Tag| - 1}`. -/
noncomputable def tagIdx (spec : TableauSpec) (t : spec.Tag) : ℕ :=
  (Fintype.equivFin spec.Tag t).val

theorem tagIdx_lt (spec : TableauSpec) (t : spec.Tag) : spec.tagIdx t < 2 ^ spec.c_bits := by
  have h1 : spec.tagIdx t < Fintype.card spec.Tag := (Fintype.equivFin spec.Tag t).isLt
  have h2 : Fintype.card spec.Tag ≤ 2 ^ spec.c_bits :=
    le_two_pow_clog2 (by have := spec.card_tag_ge_four; omega)
  omega

theorem tagIdx_inj (spec : TableauSpec) : Function.Injective spec.tagIdx := by
  intro t₁ t₂ h
  apply (Fintype.equivFin spec.Tag).injective
  exact Fin.ext h

noncomputable def ctrlTag (spec : TableauSpec) (q : MicroCtrl spec.tm) : ℕ :=
  spec.tagIdx (.inl q)

noncomputable def cellTag (spec : TableauSpec) (k : spec.tm.K) (a : Option (spec.tm.Γ k)) : ℕ :=
  spec.tagIdx (.inr ⟨k, a⟩)

theorem ctrlTag_lt (spec : TableauSpec) (q : MicroCtrl spec.tm) :
    spec.ctrlTag q < 2 ^ spec.c_bits := spec.tagIdx_lt (.inl q)

theorem cellTag_lt (spec : TableauSpec) (k : spec.tm.K) (a : Option (spec.tm.Γ k)) :
    spec.cellTag k a < 2 ^ spec.c_bits := spec.tagIdx_lt (.inr ⟨k, a⟩)

/-- Initial micro-control state of `spec.tm`. -/
def initCtrl (spec : TableauSpec) : MicroCtrl spec.tm :=
  (some ⟨spec.tm.main, subEntry (spec.tm.m spec.tm.main)⟩, spec.tm.initialState)

/-- All control states as a fixed finite list. -/
noncomputable def allCtrl (spec : TableauSpec) : List (MicroCtrl spec.tm) :=
  (Finset.univ : Finset (MicroCtrl spec.tm)).toList

/-- All stack indices as a fixed finite list. -/
noncomputable def allK (spec : TableauSpec) : List spec.tm.K :=
  letI := spec.tm.kFin
  (Finset.univ : Finset spec.tm.K).toList

/-- All `Option (Γ k)` values as a fixed finite list. -/
noncomputable def allOptΓ (spec : TableauSpec) (k : spec.tm.K) : List (Option (spec.tm.Γ k)) :=
  letI := spec.finΓ k
  (Finset.univ : Finset (Option (spec.tm.Γ k))).toList

theorem mem_allCtrl (spec : TableauSpec) (q : MicroCtrl spec.tm) : q ∈ spec.allCtrl := by
  simp [allCtrl]

theorem mem_allK (spec : TableauSpec) (k : spec.tm.K) : k ∈ spec.allK := by
  let := spec.tm.kFin
  simp [allK]

theorem mem_allOptΓ (spec : TableauSpec) (k : spec.tm.K) (a : Option (spec.tm.Γ k)) :
    a ∈ spec.allOptΓ k := by
  let := spec.finΓ k
  simp [allOptΓ]

/-- Phase 0 templates: initial control state at `t = 0` and negative acceptance unit at `t = T`. -/
noncomputable def init0Templates (spec : TableauSpec) : List ClauseTemplate :=
  [ unitT ⟨true, .zero, .zero, spec.ctrlTag spec.initCtrl⟩,
    unitT ⟨false, .maxT, .zero, spec.cellTag spec.tm.k₁ (some (spec.outputAlphabet.symm false))⟩ ]

noncomputable def k0TrueTemplates (spec : TableauSpec) : List ClauseTemplate :=
  [ unitT ⟨true, .zero, .curI, spec.cellTag spec.tm.k₀ (some (spec.inputAlphabet.symm true))⟩ ]

noncomputable def k0FalseTemplates (spec : TableauSpec) : List ClauseTemplate :=
  [ unitT ⟨true, .zero, .curI, spec.cellTag spec.tm.k₀ (some (spec.inputAlphabet.symm false))⟩ ]

noncomputable def witnessTemplates (spec : TableauSpec) : List ClauseTemplate :=
  [ (⟨true, .zero, .curI, spec.cellTag spec.tm.k₀ (some (spec.inputAlphabet.symm false))⟩,
     ⟨true, .zero, .curI, spec.cellTag spec.tm.k₀ (some (spec.inputAlphabet.symm true))⟩,
     ⟨true, .zero, .curI, spec.cellTag spec.tm.k₀ none⟩),
    imp2T .zero .curI (spec.cellTag spec.tm.k₀ none) .zero .nextI (spec.cellTag spec.tm.k₀ none) ]

noncomputable def k0NoneTemplates (spec : TableauSpec) : List ClauseTemplate :=
  [ unitT ⟨true, .zero, .curI, spec.cellTag spec.tm.k₀ none⟩ ]

noncomputable def otherInitTemplates (spec : TableauSpec) : List ClauseTemplate :=
  spec.allK.flatMap fun k =>
    if k = spec.tm.k₀ then []
    else [unitT ⟨true, .zero, .curI, spec.cellTag k none⟩]

/-- Control transition templates + `push` at `i = 0` + `pop` at `i = S`. -/
noncomputable def ctrlTransTemplates (spec : TableauSpec) : List ClauseTemplate :=
  spec.allCtrl.flatMap fun q =>
    match q with
    | (none, v) =>
      [imp2T .curT .zero (spec.ctrlTag (none, v)) .nextT .zero (spec.ctrlTag (none, v))]
    | (some pc, v) =>
      match microOpAt spec.tm pc with
      | .push k f next =>
        [ imp2T .curT .zero (spec.ctrlTag q) .nextT .zero (spec.ctrlTag (some next, v)),
          imp2T .curT .zero (spec.ctrlTag q) .nextT .zero (spec.cellTag k (some (f v))) ]
      | .peek k f next =>
        (spec.allOptΓ k).map fun a =>
          imp3T .curT .zero (spec.ctrlTag q) .curT .zero (spec.cellTag k a)
            .nextT .zero (spec.ctrlTag (some next, f v a))
      | .pop k f next =>
        ((spec.allOptΓ k).map fun a =>
          imp3T .curT .zero (spec.ctrlTag q) .curT .zero (spec.cellTag k a)
            .nextT .zero (spec.ctrlTag (some next, f v a))) ++
        [imp2T .curT .zero (spec.ctrlTag q) .nextT .maxI (spec.cellTag k none)]
      | .load f next =>
        [imp2T .curT .zero (spec.ctrlTag q) .nextT .zero (spec.ctrlTag (some next, f v))]
      | .branch f nt nf =>
        [imp2T .curT .zero (spec.ctrlTag q) .nextT .zero
          (spec.ctrlTag (some (if f v then nt else nf), v))]
      | .goto f =>
        [imp2T .curT .zero (spec.ctrlTag q) .nextT .zero
          (spec.ctrlTag (some ⟨f v, subEntry (spec.tm.m (f v))⟩, v))]
      | .halt =>
        [imp2T .curT .zero (spec.ctrlTag q) .nextT .zero (spec.ctrlTag (none, v))]

/-- Whether control state `q` modifies stack `k` (via `push k` or `pop k`). -/
def modifiesStack (spec : TableauSpec) (q : MicroCtrl spec.tm) (k : spec.tm.K) : Bool :=
  match q.1 with
  | none => false
  | some pc =>
    match microOpAt spec.tm pc with
    | .push k' _ _ => decide (k = k')
    | .pop k' _ _ => decide (k = k')
    | _ => false

/-- Cell transition template for `(q, k, a)` at index `i < S`. -/
noncomputable def cellTransOne (spec : TableauSpec) (q : MicroCtrl spec.tm) (k : spec.tm.K)
    (a : Option (spec.tm.Γ k)) : ClauseTemplate :=
  match q.1 with
  | some pc =>
    match microOpAt spec.tm pc with
    | .push k' _ _ =>
      if k = k' then
        imp3T .curT .zero (spec.ctrlTag q) .curT .curI (spec.cellTag k a)
          .nextT .nextI (spec.cellTag k a)
      else
        imp3T .curT .zero (spec.ctrlTag q) .curT .curI (spec.cellTag k a)
          .nextT .curI (spec.cellTag k a)
    | .pop k' _ _ =>
      if k = k' then
        imp3T .curT .zero (spec.ctrlTag q) .curT .nextI (spec.cellTag k a)
          .nextT .curI (spec.cellTag k a)
      else
        imp3T .curT .zero (spec.ctrlTag q) .curT .curI (spec.cellTag k a)
          .nextT .curI (spec.cellTag k a)
    | _ =>
      imp3T .curT .zero (spec.ctrlTag q) .curT .curI (spec.cellTag k a)
        .nextT .curI (spec.cellTag k a)
  | none =>
    imp3T .curT .zero (spec.ctrlTag q) .curT .curI (spec.cellTag k a)
      .nextT .curI (spec.cellTag k a)

/-- Cell transition templates for `0 ≤ i < S`. -/
noncomputable def cellTransTemplates (spec : TableauSpec) : List ClauseTemplate :=
  spec.allCtrl.flatMap fun q =>
    spec.allK.flatMap fun k =>
      (spec.allOptΓ k).map fun a => spec.cellTransOne q k a

/-- Cell frame templates at top index `i = S` for unmodified stacks. -/
noncomputable def cellTopTemplates (spec : TableauSpec) : List ClauseTemplate :=
  spec.allCtrl.flatMap fun q =>
    spec.allK.flatMap fun k =>
      if spec.modifiesStack q k then []
      else (spec.allOptΓ k).map fun a =>
        imp3T .curT .zero (spec.ctrlTag q) .curT .maxI (spec.cellTag k a)
          .nextT .maxI (spec.cellTag k a)

/-- Helper emitting `x`'s bits sequentially starting at stack index `i`. -/
noncomputable def emitBitsCNF (spec : TableauSpec) (b_t b_s : ℕ) : ℕ → Bits → CNF3
  | _, [] => []
  | i, bit :: rest =>
    evalTemplateList b_t b_s spec.c_bits 0 i
      (if bit then spec.k0TrueTemplates else spec.k0FalseTemplates) ++
    spec.emitBitsCNF b_t b_s (i + 1) rest

/-- Width parameters for input `x`. -/
def mOf (x : Bits) : ℕ := clog2 (x.length + 2)
def bwOf (spec : TableauSpec) (x : Bits) : ℕ := spec.e * mOf x
def btOf (spec : TableauSpec) (x : Bits) : ℕ := spec.d * mOf x + 2
def bsOf (spec : TableauSpec) (x : Bits) : ℕ := spec.d * mOf x + 3
noncomputable def bOf (spec : TableauSpec) (x : Bits) : ℕ :=
  spec.btOf x + spec.bsOf x + spec.c_bits
def TOf (spec : TableauSpec) (x : Bits) : ℕ := 2 ^ spec.btOf x - 1
def SOf (spec : TableauSpec) (x : Bits) : ℕ := 2 ^ spec.bsOf x - 1

theorem mOf_pos (x : Bits) : 1 ≤ mOf x := clLog2_pos (by omega)

theorem le_two_pow_bw (spec : TableauSpec) (x : Bits) :
    (x.length + 2) ^ spec.e ≤ 2 ^ spec.bwOf x := by
  have h1 : x.length + 2 ≤ 2 ^ mOf x := le_two_pow_clog2 (by omega)
  calc (x.length + 2) ^ spec.e ≤ (2 ^ mOf x) ^ spec.e := Nat.pow_le_pow_left h1 spec.e
    _ = 2 ^ (mOf x * spec.e) := by rw [← pow_mul]
    _ = 2 ^ spec.bwOf x := by simp [bwOf, Nat.mul_comm]

theorem lp_add_bw_lt_T (spec : TableauSpec) (x : Bits) :
    2 * x.length + 1 + 2 ^ spec.bwOf x + 1 ≤ spec.TOf x := by
  have hm : 1 ≤ mOf x := mOf_pos x
  have hx : x.length + 2 ≤ 2 ^ mOf x := le_two_pow_clog2 (by omega)
  have hpow_m : 2 ^ mOf x ≤ 2 ^ spec.bwOf x := by
    apply Nat.pow_le_pow_right (by omega)
    have := spec.he
    unfold bwOf
    nlinarith
  have hpow_ed : 2 ^ spec.bwOf x ≤ 2 ^ (spec.d * mOf x) := by
    apply Nat.pow_le_pow_right (by omega)
    have := spec.hd
    unfold bwOf
    nlinarith
  have hdm : 2 ≤ 2 ^ (spec.d * mOf x) := by
    have h1 : 1 ≤ spec.d * mOf x := by have := spec.he; have := spec.hd; nlinarith
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (spec.d * mOf x) := Nat.pow_le_pow_right (by omega) h1
  have hT : spec.TOf x = 4 * 2 ^ (spec.d * mOf x) - 1 := by
    unfold TOf btOf
    have h4 : 2 ^ (spec.d * mOf x + 2) = 4 * 2 ^ (spec.d * mOf x) := by
      rw [pow_add]; ring
    rw [h4]
  omega

theorem T_mul_two_lt_S (spec : TableauSpec) (x : Bits) :
    2 * spec.TOf x < spec.SOf x := by
  unfold TOf SOf btOf bsOf
  have h1 : 1 ≤ 2 ^ (spec.d * mOf x + 2) := Nat.one_le_two_pow
  have h2 : 2 ^ (spec.d * mOf x + 3) = 2 * 2 ^ (spec.d * mOf x + 2) := by
    rw [show spec.d * mOf x + 3 = (spec.d * mOf x + 2) + 1 by omega, pow_succ']
  omega

/-- The Cook–Levin 3-CNF formula for input `x`. -/
noncomputable def cookLevinCNF (spec : TableauSpec) (x : Bits) : CNF3 :=
  let b_w := spec.bwOf x
  let b_t := spec.btOf x
  let b_s := spec.bsOf x
  let T := spec.TOf x
  let S := spec.SOf x
  let Lp := 2 * x.length + 1
  let ev := evalTemplateList b_t b_s spec.c_bits
  ev 0 0 spec.init0Templates ++
  ((List.range x.length).flatMap fun i => ev 0 i spec.k0TrueTemplates) ++
  ev 0 x.length spec.k0FalseTemplates ++
  spec.emitBitsCNF b_t b_s (x.length + 1) x ++
  ((List.range (2 ^ b_w)).flatMap fun j => ev 0 (Lp + j) spec.witnessTemplates) ++
  ((List.range (S + 1 - (Lp + 2 ^ b_w))).flatMap fun r =>
    ev 0 (Lp + 2 ^ b_w + r) spec.k0NoneTemplates) ++
  ((List.range (S + 1)).flatMap fun i => ev 0 i spec.otherInitTemplates) ++
  ((List.range T).flatMap fun t =>
    ev t 0 spec.ctrlTransTemplates ++
    ((List.range S).flatMap fun i => ev t i spec.cellTransTemplates) ++
    ev t 0 spec.cellTopTemplates)

/-- The binary-encoded Cook–Levin formula `f(x) = encodeCNF3 b (cookLevinCNF x)`. -/
noncomputable def cookLevinFn (spec : TableauSpec) (x : Bits) : Bits :=
  encodeCNF3 (spec.bOf x) (spec.cookLevinCNF x)

/-! ### Variable-Index Bounds and Length Lower Bound -/

private theorem evalLitTemplate_var_lt {b_t b_s c_bits t i : ℕ} {lt : LitTemplate}
    (ht : evalTSlot b_t t lt.tSlot < 2 ^ b_t)
    (hi : evalISlot b_s i lt.iSlot < 2 ^ b_s)
    (htag : lt.tag < 2 ^ c_bits) :
    (evalLitTemplate b_t b_s c_bits t i lt).2 < 2 ^ (b_t + b_s + c_bits) :=
  varIdx_lt ht hi htag

private theorem evalClauseTemplate_var_lt {b_t b_s c_bits t i : ℕ} {ct : ClauseTemplate}
    (h1 : evalTSlot b_t t ct.1.tSlot < 2 ^ b_t ∧ evalISlot b_s i ct.1.iSlot < 2 ^ b_s ∧
          ct.1.tag < 2 ^ c_bits)
    (h2 : evalTSlot b_t t ct.2.1.tSlot < 2 ^ b_t ∧ evalISlot b_s i ct.2.1.iSlot < 2 ^ b_s ∧
          ct.2.1.tag < 2 ^ c_bits)
    (h3 : evalTSlot b_t t ct.2.2.tSlot < 2 ^ b_t ∧ evalISlot b_s i ct.2.2.iSlot < 2 ^ b_s ∧
          ct.2.2.tag < 2 ^ c_bits) :
    (evalClauseTemplate b_t b_s c_bits t i ct).1.2 < 2 ^ (b_t + b_s + c_bits) ∧
    (evalClauseTemplate b_t b_s c_bits t i ct).2.1.2 < 2 ^ (b_t + b_s + c_bits) ∧
    (evalClauseTemplate b_t b_s c_bits t i ct).2.2.2 < 2 ^ (b_t + b_s + c_bits) :=
  ⟨evalLitTemplate_var_lt h1.1 h1.2.1 h1.2.2,
   evalLitTemplate_var_lt h2.1 h2.2.1 h2.2.2,
   evalLitTemplate_var_lt h3.1 h3.2.1 h3.2.2⟩

private theorem evalTSlot_lt_of_lt {b_t t : ℕ} (ht : t + 1 < 2 ^ b_t) (s : TSlot) :
    evalTSlot b_t t s < 2 ^ b_t := by
  have hpos : 0 < 2 ^ b_t := Nat.two_pow_pos b_t
  cases s <;> simp [evalTSlot] <;> omega

private theorem evalTSlot_lt_no_next {b_t t : ℕ} (ht : t < 2 ^ b_t) {s : TSlot}
    (hno : s ≠ .nextT) : evalTSlot b_t t s < 2 ^ b_t := by
  have hpos : 0 < 2 ^ b_t := Nat.two_pow_pos b_t
  cases s with
  | zero => exact hpos
  | curT => exact ht
  | nextT => exact absurd rfl hno
  | maxT => simp [hpos]

private theorem evalISlot_lt_of_lt {b_s i : ℕ} (hi : i + 1 < 2 ^ b_s) (s : ISlot) :
    evalISlot b_s i s < 2 ^ b_s := by
  have hpos : 0 < 2 ^ b_s := Nat.two_pow_pos b_s
  cases s <;> simp <;> omega

private theorem evalISlot_lt_no_next {b_s i : ℕ} (hi : i < 2 ^ b_s) {s : ISlot}
    (hno : s ≠ .nextI) : evalISlot b_s i s < 2 ^ b_s := by
  have hpos : 0 < 2 ^ b_s := Nat.two_pow_pos b_s
  cases s with
  | zero => exact hpos
  | curI => exact hi
  | nextI => exact absurd rfl hno
  | maxI => simp [hpos]

private theorem emitBitsCNF_var_lt (spec : TableauSpec) (b_t b_s : ℕ)
    (hbt : 0 < 2 ^ b_t) (i : ℕ) (bs : Bits) (hbound : i + bs.length ≤ 2 ^ b_s) :
    ∀ c ∈ spec.emitBitsCNF b_t b_s i bs,
      c.1.2 < 2 ^ (b_t + b_s + spec.c_bits) ∧
      c.2.1.2 < 2 ^ (b_t + b_s + spec.c_bits) ∧
      c.2.2.2 < 2 ^ (b_t + b_s + spec.c_bits) := by
  induction bs generalizing i with
  | nil => simp [emitBitsCNF]
  | cons b rest ih =>
    intro c hc
    simp only [emitBitsCNF, List.mem_append] at hc
    rcases hc with h1 | h2
    · cases b <;>
        simp only [Bool.false_eq_true, ↓reduceIte, evalTemplateList, k0TrueTemplates,
          k0FalseTemplates, List.map_cons, List.map_nil, List.mem_singleton] at h1 <;>
        subst h1 <;>
        exact evalClauseTemplate_var_lt
          ⟨by simp [hbt], by simp; simp at hbound; omega, spec.cellTag_lt _ _⟩
          ⟨by simp [hbt], by simp; simp at hbound; omega, spec.cellTag_lt _ _⟩
          ⟨by simp [hbt], by simp; simp at hbound; omega, spec.cellTag_lt _ _⟩
    · exact ih (i + 1) (by simp at hbound; omega) c h2

theorem cookLevinCNF_var_lt (spec : TableauSpec) (x : Bits) :
    ∀ c ∈ spec.cookLevinCNF x,
      c.1.2 < 2 ^ spec.bOf x ∧ c.2.1.2 < 2 ^ spec.bOf x ∧ c.2.2.2 < 2 ^ spec.bOf x := by
  have hposT : 0 < 2 ^ spec.btOf x := Nat.two_pow_pos _
  have hposS : 0 < 2 ^ spec.bsOf x := Nat.two_pow_pos _
  have hposW : 1 ≤ 2 ^ spec.bwOf x := Nat.one_le_two_pow
  have hLp := spec.lp_add_bw_lt_T x
  have hTS := spec.T_mul_two_lt_S x
  have hTlt : spec.TOf x < 2 ^ spec.btOf x := by unfold TOf; omega
  have hSlt : spec.SOf x < 2 ^ spec.bsOf x := by unfold SOf; omega
  intro c hc
  unfold cookLevinCNF at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with (((((((h0 | ⟨i, hi, h1a⟩) | h1b) | h1c) | ⟨j, hj, h2⟩) | ⟨r, hr, h3⟩) |
      ⟨i, hi, h4⟩) | ⟨t, ht, h5⟩)
  · -- Phase 0
    simp only [evalTemplateList, init0Templates, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at h0
    rcases h0 with rfl | rfl
    · exact evalClauseTemplate_var_lt
        ⟨hposT, hposS, spec.ctrlTag_lt _⟩
        ⟨hposT, hposS, spec.ctrlTag_lt _⟩
        ⟨hposT, hposS, spec.ctrlTag_lt _⟩
    · exact evalClauseTemplate_var_lt
        ⟨by simp [hposT], hposS, spec.cellTag_lt _ _⟩
        ⟨by simp [hposT], hposS, spec.cellTag_lt _ _⟩
        ⟨by simp [hposT], hposS, spec.cellTag_lt _ _⟩
  · -- Phase 1a
    simp only [evalTemplateList, k0TrueTemplates, List.map_cons, List.map_nil, List.mem_singleton] at h1a
    subst h1a
    exact evalClauseTemplate_var_lt
      ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
      ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
      ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
  · -- Phase 1b
    simp only [evalTemplateList, k0FalseTemplates, List.map_cons, List.map_nil, List.mem_singleton] at h1b
    subst h1b
    exact evalClauseTemplate_var_lt
      ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
      ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
      ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
  · -- Phase 1c
    exact spec.emitBitsCNF_var_lt (spec.btOf x) (spec.bsOf x) hposT (x.length + 1) x (by omega) c h1c
  · -- Phase 2
    simp only [evalTemplateList, witnessTemplates, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact evalClauseTemplate_var_lt
        ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
        ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
        ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
    · exact evalClauseTemplate_var_lt
        ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
        ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
        ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
  · -- Phase 3
    simp only [evalTemplateList, k0NoneTemplates, List.map_cons, List.map_nil, List.mem_singleton] at h3
    subst h3
    exact evalClauseTemplate_var_lt
      ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
      ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
      ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
  · -- Phase 4
    simp only [evalTemplateList, otherInitTemplates, List.mem_map, List.mem_flatMap] at h4
    rcases h4 with ⟨ct, ⟨k, _, hct⟩, rfl⟩
    split at hct
    · cases hct
    · simp only [List.mem_singleton] at hct
      subst hct
      exact evalClauseTemplate_var_lt
        ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
        ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
        ⟨hposT, by simp; omega, spec.cellTag_lt _ _⟩
  · -- Phase 5
    have ht1 : t + 1 < 2 ^ spec.btOf x := by omega
    rcases h5 with (hctrl | ⟨i, hi, hcell⟩) | htop
    · -- ctrlTransTemplates
      simp only [evalTemplateList, ctrlTransTemplates, List.mem_map, List.mem_flatMap] at hctrl
      rcases hctrl with ⟨ct, ⟨q, _, hct⟩, rfl⟩
      rcases q with ⟨pc, v⟩
      cases pc with
      | none =>
        simp only [List.mem_singleton] at hct; subst hct
        exact evalClauseTemplate_var_lt
          ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
          ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
          ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
      | some pc =>
        dsimp only at hct
        cases hOp : microOpAt spec.tm pc with
        | push k f next =>
          rw [hOp] at hct
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hct
          rcases hct with rfl | rfl
          · exact evalClauseTemplate_var_lt
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
          · exact evalClauseTemplate_var_lt
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.cellTag_lt _ _⟩
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.cellTag_lt _ _⟩
        | peek k f next =>
          rw [hOp] at hct
          simp only [List.mem_map] at hct
          rcases hct with ⟨a, _, rfl⟩
          exact evalClauseTemplate_var_lt
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.cellTag_lt _ _⟩
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
        | pop k f next =>
          rw [hOp] at hct
          simp only [List.mem_append, List.mem_map, List.mem_singleton] at hct
          rcases hct with ⟨a, _, rfl⟩ | rfl
          · exact evalClauseTemplate_var_lt
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.cellTag_lt _ _⟩
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
          · exact evalClauseTemplate_var_lt
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.cellTag_lt _ _⟩
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.cellTag_lt _ _⟩
        | load f next =>
          rw [hOp] at hct
          simp only [List.mem_singleton] at hct; subst hct
          exact evalClauseTemplate_var_lt
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
        | branch f nt nf =>
          rw [hOp] at hct
          simp only [List.mem_singleton] at hct; subst hct
          exact evalClauseTemplate_var_lt
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
        | goto f =>
          rw [hOp] at hct
          simp only [List.mem_singleton] at hct; subst hct
          exact evalClauseTemplate_var_lt
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
        | halt =>
          rw [hOp] at hct
          simp only [List.mem_singleton] at hct; subst hct
          exact evalClauseTemplate_var_lt
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
    · -- cellTransTemplates
      have hi1 : i + 1 < 2 ^ spec.bsOf x := by omega
      simp only [evalTemplateList, cellTransTemplates, List.mem_map, List.mem_flatMap] at hcell
      rcases hcell with ⟨ct, ⟨q, _, k, _, a, _, rfl⟩, rfl⟩
      unfold cellTransOne
      rcases q with ⟨pc, v⟩
      cases pc with
      | none =>
        exact evalClauseTemplate_var_lt
          ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_of_lt hi1 _, spec.ctrlTag_lt _⟩
          ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_of_lt hi1 _, spec.cellTag_lt _ _⟩
          ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_of_lt hi1 _, spec.cellTag_lt _ _⟩
      | some pc =>
        dsimp only
        cases microOpAt spec.tm pc with
        | push k' _ _ =>
          by_cases hk : k = k' <;> simp only [hk, ↓reduceIte] <;>
            exact evalClauseTemplate_var_lt
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_of_lt hi1 _, spec.ctrlTag_lt _⟩
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_of_lt hi1 _, spec.cellTag_lt _ _⟩
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_of_lt hi1 _, spec.cellTag_lt _ _⟩
        | pop k' _ _ =>
          by_cases hk : k = k' <;> simp only [hk, ↓reduceIte] <;>
            exact evalClauseTemplate_var_lt
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_of_lt hi1 _, spec.ctrlTag_lt _⟩
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_of_lt hi1 _, spec.cellTag_lt _ _⟩
              ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_of_lt hi1 _, spec.cellTag_lt _ _⟩
        | _ =>
          exact evalClauseTemplate_var_lt
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_of_lt hi1 _, spec.ctrlTag_lt _⟩
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_of_lt hi1 _, spec.cellTag_lt _ _⟩
            ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_of_lt hi1 _, spec.cellTag_lt _ _⟩
    · -- cellTopTemplates
      simp only [evalTemplateList, cellTopTemplates, List.mem_map, List.mem_flatMap] at htop
      rcases htop with ⟨ct, ⟨q, _, k, _, hct⟩, rfl⟩
      split at hct
      · cases hct
      · simp only [List.mem_map] at hct
        rcases hct with ⟨a, _, rfl⟩
        exact evalClauseTemplate_var_lt
          ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.ctrlTag_lt _⟩
          ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.cellTag_lt _ _⟩
          ⟨evalTSlot_lt_of_lt ht1 _, evalISlot_lt_no_next hposS (by simp), spec.cellTag_lt _ _⟩

theorem cellTransTemplates_length (spec : TableauSpec) :
    spec.cellTransTemplates.length =
      Fintype.card (MicroCtrl spec.tm) * Fintype.card spec.CellTag := by
  let := spec.tm.kFin
  let : ∀ k, Fintype (spec.tm.Γ k) := spec.finΓ
  unfold cellTransTemplates allCtrl allK allOptΓ
  rw [List.length_flatMap]
  have hinner : ∀ q : MicroCtrl spec.tm,
      ((Finset.univ : Finset spec.tm.K).toList.flatMap fun k =>
        (Finset.univ : Finset (Option (spec.tm.Γ k))).toList.map fun a => spec.cellTransOne q k a).length =
      Fintype.card spec.CellTag := by
    intro q
    rw [List.length_flatMap]
    simp only [List.length_map, Finset.length_toList, Finset.card_univ]
    change ((Finset.univ : Finset spec.tm.K).toList.map
      (fun k => Fintype.card (Option (spec.tm.Γ k)))).sum = _
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    exact (Fintype.card_sigma (α := fun k : spec.tm.K => Option (spec.tm.Γ k))).symm
  simp only [List.map_congr_left (fun q _ => hinner q), List.map_const', List.sum_replicate,
    smul_eq_mul, Finset.length_toList, Finset.card_univ]

theorem two_pow_bOf_le_cookLevinFn_length (spec : TableauSpec) (x : Bits) :
    2 ^ spec.bOf x ≤ (spec.cookLevinFn x).length := by
  unfold cookLevinFn
  rw [encodeCNF3_length]
  have hcl_ge : spec.TOf x * (spec.SOf x * spec.cellTransTemplates.length) ≤
      (spec.cookLevinCNF x).length := by
    unfold cookLevinCNF
    simp only [List.length_append]
    have hphase5 : spec.TOf x * (spec.SOf x * spec.cellTransTemplates.length) ≤
        ((List.range (spec.TOf x)).flatMap fun t =>
          evalTemplateList (spec.btOf x) (spec.bsOf x) spec.c_bits t 0 spec.ctrlTransTemplates ++
          ((List.range (spec.SOf x)).flatMap fun i =>
            evalTemplateList (spec.btOf x) (spec.bsOf x) spec.c_bits t i spec.cellTransTemplates) ++
          evalTemplateList (spec.btOf x) (spec.bsOf x) spec.c_bits t 0 spec.cellTopTemplates).length := by
      rw [List.length_flatMap]
      have hterm : ∀ t ∈ List.range (spec.TOf x),
          spec.SOf x * spec.cellTransTemplates.length ≤
            (evalTemplateList (spec.btOf x) (spec.bsOf x) spec.c_bits t 0 spec.ctrlTransTemplates ++
            ((List.range (spec.SOf x)).flatMap fun i =>
              evalTemplateList (spec.btOf x) (spec.bsOf x) spec.c_bits t i spec.cellTransTemplates) ++
            evalTemplateList (spec.btOf x) (spec.bsOf x) spec.c_bits t 0 spec.cellTopTemplates).length := by
        intro t _
        simp only [List.length_append, List.length_flatMap, evalTemplateList, List.length_map,
          List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
        omega
      calc spec.TOf x * (spec.SOf x * spec.cellTransTemplates.length)
          = ((List.range (spec.TOf x)).map (fun _ => spec.SOf x * spec.cellTransTemplates.length)).sum := by
            simp [List.map_const', List.sum_replicate, smul_eq_mul]
        _ ≤ ((List.range (spec.TOf x)).map fun t =>
            (evalTemplateList (spec.btOf x) (spec.bsOf x) spec.c_bits t 0 spec.ctrlTransTemplates ++
            ((List.range (spec.SOf x)).flatMap fun i =>
              evalTemplateList (spec.btOf x) (spec.bsOf x) spec.c_bits t i spec.cellTransTemplates) ++
            evalTemplateList (spec.btOf x) (spec.bsOf x) spec.c_bits t 0 spec.cellTopTemplates).length).sum := by
            apply List.Forall₂.sum_le_sum
            rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
            exact hterm
    omega
  have hA : 2 ≤ Fintype.card (MicroCtrl spec.tm) := spec.card_ctrl_ge_two
  have hB : 2 ≤ Fintype.card spec.CellTag := spec.card_cells_ge_two
  have hAB : Fintype.card spec.Tag ≤ spec.cellTransTemplates.length := by
    rw [Fintype.card_sum, spec.cellTransTemplates_length]
    nlinarith
  have hc_lt : 2 ^ spec.c_bits ≤ 2 * Fintype.card spec.Tag :=
    le_of_lt (two_pow_clog2_lt (by have := spec.card_tag_ge_four; omega))
  have hb_ge : 8 ≤ spec.bOf x := by
    unfold bOf btOf bsOf
    have := spec.c_bits_ge_two
    have := mOf_pos x
    have := spec.he
    have := spec.hd
    nlinarith
  have h2t : 2 ^ spec.btOf x ≤ 2 * spec.TOf x := by
    unfold TOf btOf
    have : 4 ≤ 2 ^ (spec.d * mOf x + 2) := by
      rw [pow_add]; have := Nat.one_le_two_pow (n := spec.d * mOf x); norm_num; omega
    omega
  have h2s : 2 ^ spec.bsOf x ≤ 2 * spec.SOf x := by
    unfold SOf bsOf
    have : 8 ≤ 2 ^ (spec.d * mOf x + 3) := by
      rw [pow_add]; have := Nat.one_le_two_pow (n := spec.d * mOf x); norm_num; omega
    omega
  have hpow : 2 ^ spec.bOf x = 2 ^ spec.btOf x * 2 ^ spec.bsOf x * 2 ^ spec.c_bits := by
    unfold bOf; rw [pow_add, pow_add]
  have hstep1 : 2 ^ spec.bOf x ≤ 8 * (spec.TOf x * (spec.SOf x * spec.cellTransTemplates.length)) := by
    rw [hpow]
    have h1 : 2 ^ spec.btOf x * 2 ^ spec.bsOf x ≤ (2 * spec.TOf x) * (2 * spec.SOf x) :=
      Nat.mul_le_mul h2t h2s
    have h2 : 2 ^ spec.c_bits ≤ 2 * spec.cellTransTemplates.length := by omega
    calc 2 ^ spec.btOf x * 2 ^ spec.bsOf x * 2 ^ spec.c_bits
        ≤ (2 * spec.TOf x) * (2 * spec.SOf x) * (2 * spec.cellTransTemplates.length) :=
          Nat.mul_le_mul h1 h2
      _ = 8 * (spec.TOf x * (spec.SOf x * spec.cellTransTemplates.length)) := by ring
  have hstep2 : 8 * (spec.TOf x * (spec.SOf x * spec.cellTransTemplates.length)) ≤
      3 * (spec.bOf x + 1) * (spec.cookLevinCNF x).length := by
    calc 8 * (spec.TOf x * (spec.SOf x * spec.cellTransTemplates.length))
        ≤ 3 * (spec.bOf x + 1) * (spec.TOf x * (spec.SOf x * spec.cellTransTemplates.length)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ 3 * (spec.bOf x + 1) * (spec.cookLevinCNF x).length :=
          Nat.mul_le_mul_left _ hcl_ge
  omega

/-! ## Section 4: Cook–Levin Soundness and Completeness -/

/-- Hypothesis that `spec`'s micro-machine computes `V (pairCode x w)` on stack `k₁`
within `spec.TOf x` micro-steps for every witness `w` of length `≤ 2 ^ spec.bwOf x`. -/
def computesOn (spec : TableauSpec) (V : Bits → Bool) (x : Bits) : Prop :=
  ∀ w : Bits, w.length ≤ 2 ^ spec.bwOf x →
    ((microStep spec.tm)^[spec.TOf x]
      (liftCfg spec.tm (initList spec.tm ((pairCode x w).map spec.inputAlphabet.symm)))).2 spec.tm.k₁ =
    [spec.outputAlphabet.symm (V (pairCode x w))]

def extractWitnessRec (isNone isFalse : ℕ → Bool) : ℕ → ℕ → Bits
  | _, 0 => []
  | i, rem + 1 =>
    if isNone i then []
    else (!isFalse i) :: extractWitnessRec isNone isFalse (i + 1) rem

private theorem extractWitnessRec_length_le (isNone isFalse : ℕ → Bool) (i rem : ℕ) :
    (extractWitnessRec isNone isFalse i rem).length ≤ rem := by
  induction rem generalizing i with
  | zero => simp [extractWitnessRec]
  | succ rem ih =>
    unfold extractWitnessRec
    split
    · simp
    · simp only [List.length_cons]
      have := ih (i + 1)
      omega

private theorem extractWitnessRec_getElem? (isNone isFalse : ℕ → Bool) (i rem j : ℕ)
    (hj : j < (extractWitnessRec isNone isFalse i rem).length) :
    isNone (i + j) = false ∧
    (extractWitnessRec isNone isFalse i rem)[j]? = some (!isFalse (i + j)) := by
  induction rem generalizing i j with
  | zero => simp [extractWitnessRec] at hj
  | succ rem ih =>
    unfold extractWitnessRec at hj ⊢
    split at hj
    · simp at hj
    · rename_i hne
      rw [if_neg hne]
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem?_cons_zero, and_true]
        cases h : isNone i <;> simp_all
      | succ j =>
        simp only [List.length_cons] at hj
        have hrec := ih (i + 1) j (by omega)
        rw [show i + (j + 1) = i + 1 + j by omega]
        simpa [List.getElem?_cons_succ] using hrec

private theorem extractWitnessRec_end_isNone (isNone isFalse : ℕ → Bool) (i rem : ℕ)
    (hlt : (extractWitnessRec isNone isFalse i rem).length < rem) :
    isNone (i + (extractWitnessRec isNone isFalse i rem).length) = true := by
  induction rem generalizing i with
  | zero => omega
  | succ rem ih =>
    unfold extractWitnessRec at hlt ⊢
    split at hlt
    · rename_i h
      simp [h]
    · rename_i hne
      rw [if_neg hne]
      simp only [List.length_cons] at hlt ⊢
      have hrec := ih (i + 1) (by omega)
      rw [show i + ((extractWitnessRec isNone isFalse (i + 1) rem).length + 1) =
        i + 1 + (extractWitnessRec isNone isFalse (i + 1) rem).length by omega]
      exact hrec

private theorem emitBitsCNF_mem_at (spec : TableauSpec) (b_t b_s : ℕ) (start : ℕ) (bs : Bits)
    (r : ℕ) (hr : r < bs.length) :
    evalClauseTemplate b_t b_s spec.c_bits 0 (start + r)
      (unitT ⟨true, .zero, .curI, spec.cellTag spec.tm.k₀ (some (spec.inputAlphabet.symm bs[r]))⟩) ∈
      spec.emitBitsCNF b_t b_s start bs := by
  induction bs generalizing start r with
  | nil => simp at hr
  | cons b rest ih =>
    cases r with
    | zero =>
      simp only [emitBitsCNF, Nat.add_zero, List.getElem_cons_zero, List.mem_append]
      left
      cases b <;> simp [evalTemplateList, k0TrueTemplates, k0FalseTemplates]
    | succ r =>
      simp only [emitBitsCNF, List.mem_append, List.getElem_cons_succ]
      right
      rw [show start + (r + 1) = start + 1 + r by omega]
      exact ih (start + 1) r (by simp at hr; omega)

private theorem emitBitsCNF_all_eval (spec : TableauSpec) (b_t b_s : ℕ) (start : ℕ) (bs : Bits)
    (w_sat : Bits)
    (h : ∀ r (hr : r < bs.length),
      evalClause3 w_sat (evalClauseTemplate b_t b_s spec.c_bits 0 (start + r)
        (unitT ⟨true, .zero, .curI, spec.cellTag spec.tm.k₀ (some (spec.inputAlphabet.symm bs[r]))⟩)) = true) :
    (spec.emitBitsCNF b_t b_s start bs).all (evalClause3 w_sat) = true := by
  induction bs generalizing start with
  | nil => rfl
  | cons b rest ih =>
    simp only [emitBitsCNF, List.all_append, Bool.and_eq_true]
    constructor
    · have h0 := h 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero, unitT] at h0
      cases b <;> simp [evalTemplateList, k0TrueTemplates, k0FalseTemplates, h0]
    · apply ih (start + 1)
      intro r hr
      have hr' := h (r + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at hr'
      rw [show start + (r + 1) = start + 1 + r by omega] at hr'
      exact hr'

private theorem pairCode_getElem?_eq (x w : Bits) (i : ℕ) :
    (pairCode x w)[i]? =
      if i < x.length then some true
      else if i = x.length then some false
      else if i < 2 * x.length + 1 then x[i - (x.length + 1)]?
      else w[i - (2 * x.length + 1)]? := by
  unfold pairCode unary
  simp only [List.append_assoc, List.getElem?_append]
  by_cases h1 : i < x.length
  · simp [h1]
  · simp only [h1, ↓reduceIte, List.length_replicate]
    by_cases h2 : i = x.length
    · subst h2; simp
    · simp only [h2, ↓reduceIte]
      have hgt : 0 < i - x.length := by omega
      have hne1 : ¬ i - x.length < 1 := by omega
      simp only [List.length_singleton, hne1, ↓reduceIte]
      have hsub : i - x.length - 1 = i - (x.length + 1) := by omega
      rw [hsub]
      by_cases h3 : i < 2 * x.length + 1
      · have h3' : i - (x.length + 1) < x.length := by omega
        simp [h3, h3']
      · have h3' : ¬ i - (x.length + 1) < x.length := by omega
        have hsub2 : i - (x.length + 1) - x.length = i - (2 * x.length + 1) := by omega
        simp [h3, h3', hsub2]

private theorem tail_getElem? {α : Type*} (l : List α) (i : ℕ) :
    l.tail[i]? = l[i + 1]? := by
  cases l <;> simp

/-- **Cook–Levin Soundness**: if `cookLevinFn x ∈ SAT`, then there is a witness `w` of length
`≤ 2 ^ spec.bwOf x` with `V (pairCode x w) = true`. -/
theorem cookLevin_sound (spec : TableauSpec) (V : Bits → Bool) (x : Bits)
    (hcomp : spec.computesOn V x) (hsat : spec.cookLevinFn x ∈ SAT) :
    ∃ w : Bits, w.length ≤ 2 ^ spec.bwOf x ∧ V (pairCode x w) = true := by
  rcases hsat with ⟨w_sat, _, heval⟩
  have hb1 : 1 ≤ spec.bOf x := by
    unfold bOf; have := spec.c_bits_ge_two; omega
  rw [cookLevinFn, evalSAT_encodeCNF3 hb1 _ (spec.cookLevinCNF_var_lt x)] at heval
  rw [List.all_eq_true] at heval
  let b_t := spec.btOf x
  let b_s := spec.bsOf x
  let T := spec.TOf x
  let S := spec.SOf x
  let Lp := 2 * x.length + 1
  let vCtrl := fun t q => varIdx b_t b_s spec.c_bits t 0 (spec.ctrlTag q)
  let vCell := fun t i k a => varIdx b_t b_s spec.c_bits t i (spec.cellTag k a)
  let isNone := fun i => evalLit3 w_sat (true, vCell 0 i spec.tm.k₀ none)
  let isFalse := fun i => evalLit3 w_sat (true, vCell 0 i spec.tm.k₀ (some (spec.inputAlphabet.symm false)))
  let w := extractWitnessRec isNone isFalse Lp (2 ^ spec.bwOf x)
  have hw_len : w.length ≤ 2 ^ spec.bwOf x := extractWitnessRec_length_le isNone isFalse Lp (2 ^ spec.bwOf x)
  have hLp_T := spec.lp_add_bw_lt_T x
  have hTS := spec.T_mul_two_lt_S x
  -- Helper: clauses from each phase are satisfied
  have hSat0 : ∀ c ∈ evalTemplateList b_t b_s spec.c_bits 0 0 spec.init0Templates,
      evalClause3 w_sat c = true := fun c hc =>
    heval c (by
      unfold cookLevinCNF; simp only [List.mem_append]
      left; left; left; left; left; left; left; exact hc)
  have hSat1a : ∀ i < x.length, ∀ c ∈ evalTemplateList b_t b_s spec.c_bits 0 i spec.k0TrueTemplates,
      evalClause3 w_sat c = true := fun i hi c hc =>
    heval c (by
      unfold cookLevinCNF; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      left; left; left; left; left; left; right; exact ⟨i, hi, hc⟩)
  have hSat1b : ∀ c ∈ evalTemplateList b_t b_s spec.c_bits 0 x.length spec.k0FalseTemplates,
      evalClause3 w_sat c = true := fun c hc =>
    heval c (by
      unfold cookLevinCNF; simp only [List.mem_append]
      left; left; left; left; left; right; exact hc)
  have hSat1c : ∀ c ∈ spec.emitBitsCNF b_t b_s (x.length + 1) x,
      evalClause3 w_sat c = true := fun c hc =>
    heval c (by
      unfold cookLevinCNF; simp only [List.mem_append]
      left; left; left; left; right; exact hc)
  have hSat2 : ∀ j < 2 ^ spec.bwOf x, ∀ c ∈ evalTemplateList b_t b_s spec.c_bits 0 (Lp + j) spec.witnessTemplates,
      evalClause3 w_sat c = true := fun j hj c hc =>
    heval c (by
      unfold cookLevinCNF; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      left; left; left; right; exact ⟨j, hj, hc⟩)
  have hSat3 : ∀ r < S + 1 - (Lp + 2 ^ spec.bwOf x),
      ∀ c ∈ evalTemplateList b_t b_s spec.c_bits 0 (Lp + 2 ^ spec.bwOf x + r) spec.k0NoneTemplates,
      evalClause3 w_sat c = true := fun r hr c hc =>
    heval c (by
      unfold cookLevinCNF; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      left; left; right; exact ⟨r, hr, hc⟩)
  have hSat4 : ∀ i < S + 1, ∀ c ∈ evalTemplateList b_t b_s spec.c_bits 0 i spec.otherInitTemplates,
      evalClause3 w_sat c = true := fun i hi c hc =>
    heval c (by
      unfold cookLevinCNF; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      left; right; exact ⟨i, hi, hc⟩)
  have hSatCtrl : ∀ t < T, ∀ c ∈ evalTemplateList b_t b_s spec.c_bits t 0 spec.ctrlTransTemplates,
      evalClause3 w_sat c = true := fun t ht c hc =>
    heval c (by
      unfold cookLevinCNF; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      right; exact ⟨t, ht, Or.inl (Or.inl hc)⟩)
  have hSatCell : ∀ t < T, ∀ i < S, ∀ c ∈ evalTemplateList b_t b_s spec.c_bits t i spec.cellTransTemplates,
      evalClause3 w_sat c = true := fun t ht i hi c hc =>
    heval c (by
      unfold cookLevinCNF; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      right; exact ⟨t, ht, Or.inl (Or.inr ⟨i, hi, hc⟩)⟩)
  have hSatTop : ∀ t < T, ∀ c ∈ evalTemplateList b_t b_s spec.c_bits t 0 spec.cellTopTemplates,
      evalClause3 w_sat c = true := fun t ht c hc =>
    heval c (by
      unfold cookLevinCNF; simp only [List.mem_append, List.mem_flatMap, List.mem_range]
      right; exact ⟨t, ht, Or.inr hc⟩)
  -- Initial configuration for extracted witness w
  let cfg₀ := liftCfg spec.tm (initList spec.tm ((pairCode x w).map spec.inputAlphabet.symm))
  let cfg := fun t => (microStep spec.tm)^[t] cfg₀
  -- Monotonicity of isNone in witness region
  have hNoneMono : ∀ j < 2 ^ spec.bwOf x, isNone (Lp + j) = true → isNone (Lp + j + 1) = true := by
    intro j hj hnj
    have hcl := hSat2 j hj _ (by
      simp only [evalTemplateList, witnessTemplates, List.map_cons, List.mem_cons]
      right; left; rfl)
    exact evalLit3_of_imp2 hcl hnj
  have hNoneAfterW : ∀ k, w.length ≤ k → k ≤ 2 ^ spec.bwOf x → isNone (Lp + k) = true := by
    intro k hk hkle
    by_cases hlt : w.length < 2 ^ spec.bwOf x
    · have hbase : isNone (Lp + w.length) = true := extractWitnessRec_end_isNone isNone isFalse Lp _ hlt
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => simpa using hbase
      | succ d ih =>
        have hprev : isNone (Lp + (w.length + d)) = true := ih (by omega) (by omega)
        have hstep := hNoneMono (w.length + d) (by omega) hprev
        rw [show Lp + (w.length + (d + 1)) = Lp + (w.length + d) + 1 by omega]
        exact hstep
    · have hkeq : k = 2 ^ spec.bwOf x := by omega
      subst hkeq
      have hcl := hSat3 0 (by omega) _ (by simp only [evalTemplateList, k0NoneTemplates, List.map_cons, List.mem_cons]; left; rfl)
      simpa [isNone, vCell, evalClauseTemplate, evalLitTemplate] using evalLit3_of_unit hcl
  -- Base case t = 0
  have hBaseCtrl : evalLit3 w_sat (true, vCtrl 0 (cfg 0).1) = true := by
    have hcl := hSat0 _ (by simp only [evalTemplateList, init0Templates, List.map_cons, List.mem_cons]; left; rfl)
    have hc0 : (cfg 0).1 = spec.initCtrl := rfl
    rw [hc0]
    simpa [vCtrl, evalClauseTemplate, evalLitTemplate] using evalLit3_of_unit hcl
  have hBaseCells : ∀ k i, i ≤ S → evalLit3 w_sat (true, vCell 0 i k (((cfg 0).2 k)[i]?)) = true := by
    intro k i hi
    have hstk0_k0 : (cfg 0).2 spec.tm.k₀ = (pairCode x w).map spec.inputAlphabet.symm := by
      change (initList spec.tm ((pairCode x w).map spec.inputAlphabet.symm)).stk spec.tm.k₀ = _
      simp [initList]
    have hstk0_ne : ∀ k' ≠ spec.tm.k₀, (cfg 0).2 k' = [] := by
      intro k' hk'
      change (initList spec.tm ((pairCode x w).map spec.inputAlphabet.symm)).stk k' = _
      simp [initList, hk']
    by_cases hk : k = spec.tm.k₀
    · subst hk
      rw [hstk0_k0]
      simp only [List.getElem?_map, pairCode_getElem?_eq]
      by_cases h1 : i < x.length
      · simp only [h1, ↓reduceIte, Option.map_some]
        have hcl := hSat1a i h1 _ (by simp only [evalTemplateList, k0TrueTemplates, List.map_cons, List.mem_cons]; left; rfl)
        simpa [vCell, evalClauseTemplate, evalLitTemplate] using evalLit3_of_unit hcl
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i = x.length
        · subst h2
          simp only [↓reduceIte, Option.map_some]
          have hcl := hSat1b _ (by simp only [evalTemplateList, k0FalseTemplates, List.map_cons, List.mem_cons]; left; rfl)
          simpa [vCell, evalClauseTemplate, evalLitTemplate] using evalLit3_of_unit hcl
        · simp only [h2, ↓reduceIte]
          by_cases h3 : i < 2 * x.length + 1
          · simp only [h3, ↓reduceIte]
            have hr : i - (x.length + 1) < x.length := by omega
            have hget : x[i - (x.length + 1)]? = some x[i - (x.length + 1)] := List.getElem?_eq_getElem hr
            rw [hget, Option.map_some]
            have hmem := spec.emitBitsCNF_mem_at b_t b_s (x.length + 1) x (i - (x.length + 1)) hr
            have hcl := hSat1c _ hmem
            rw [show x.length + 1 + (i - (x.length + 1)) = i by omega] at hcl
            simpa [vCell, evalClauseTemplate, evalLitTemplate] using evalLit3_of_unit hcl
          · simp only [h3, ↓reduceIte]
            by_cases h4 : i < Lp + 2 ^ spec.bwOf x
            · let j := i - Lp
              have hj_lt : j < 2 ^ spec.bwOf x := by omega
              by_cases hjw : j < w.length
              · obtain ⟨hnoneF, hgetW⟩ := extractWitnessRec_getElem? isNone isFalse Lp (2 ^ spec.bwOf x) j hjw
                have hiEq : Lp + j = i := by omega
                rw [hiEq] at hnoneF hgetW
                rw [hgetW, Option.map_some]
                have hcl := hSat2 j hj_lt _ (by simp only [evalTemplateList, witnessTemplates, List.map_cons, List.mem_cons]; left; rfl)
                rw [hiEq] at hcl
                simp only [evalClause3, Bool.or_eq_true, evalClauseTemplate, evalLitTemplate,
                  evalTSlot, evalISlot] at hcl
                cases hf : isFalse i with
                | true =>
                  simp only [Bool.not_true]
                  exact hf
                | false =>
                  simp only [Bool.not_false]
                  rcases hcl with (hA | hB) | hC
                  · exact absurd hA (by simp [isFalse, vCell] at hf; simp [hf])
                  · exact hB
                  · exact absurd hC (by simp [isNone, vCell] at hnoneF; simp [hnoneF])
              · have hgetW : w[j]? = none := List.getElem?_eq_none (by omega)
                rw [hgetW, Option.map_none]
                have h := hNoneAfterW j (by omega) (by omega)
                rw [show Lp + j = i by omega] at h
                exact h
            · have hgetW : w[i - Lp]? = none := List.getElem?_eq_none (by omega)
              rw [hgetW, Option.map_none]
              have hcl := hSat3 (i - (Lp + 2 ^ spec.bwOf x)) (by omega) _
                (by simp only [evalTemplateList, k0NoneTemplates, List.map_cons, List.mem_cons]; left; rfl)
              rw [show Lp + 2 ^ spec.bwOf x + (i - (Lp + 2 ^ spec.bwOf x)) = i by omega] at hcl
              simpa [vCell, evalClauseTemplate, evalLitTemplate] using evalLit3_of_unit hcl
    · rw [hstk0_ne k hk, List.getElem?_nil]
      have hmem : unitT ⟨true, .zero, .curI, spec.cellTag k none⟩ ∈ spec.otherInitTemplates := by
        unfold otherInitTemplates
        rw [List.mem_flatMap]
        exact ⟨k, spec.mem_allK k, by simp [hk]⟩
      have hcl := hSat4 i (by omega) _ (List.mem_map_of_mem hmem)
      simpa [vCell, evalClauseTemplate, evalLitTemplate] using evalLit3_of_unit hcl
  -- Main induction on t ≤ T
  have hInd : ∀ t ≤ T,
      evalLit3 w_sat (true, vCtrl t (cfg t).1) = true ∧
      ∀ k i, i ≤ S → evalLit3 w_sat (true, vCell t i k (((cfg t).2 k)[i]?)) = true := by
    intro t ht
    induction t with
    | zero => exact ⟨hBaseCtrl, hBaseCells⟩
    | succ t ih =>
      have htT : t < T := by omega
      obtain ⟨hCtrlT, hCellsT⟩ := ih (by omega)
      have hStepCfg : cfg (t + 1) = microStep spec.tm (cfg t) := Function.iterate_succ_apply' _ _ _
      rw [hStepCfg]
      -- Stack length bound at t + 1: every stack has length < S
      have hLenS : ∀ k, ((microStep spec.tm (cfg t)).2 k).length < S := by
        intro k
        have h1 : ((microStep spec.tm (cfg t)).2 k).length ≤ (cfg₀.2 k).length + (t + 1) := by
          simpa [cfg, Function.iterate_succ_apply'] using microStep_stack_length_le spec.tm cfg₀ (t + 1) k
        have h0 : (cfg₀.2 k).length ≤ Lp + 2 ^ spec.bwOf x := by
          change ((initList spec.tm ((pairCode x w).map spec.inputAlphabet.symm)).stk k).length ≤ _
          by_cases hk : k = spec.tm.k₀
          · subst hk; simp [initList, Lp]; omega
          · simp [initList, hk]
        omega
      rcases hct : cfg t with ⟨⟨pc, v⟩, Stk⟩
      rw [hct] at hCtrlT hCellsT hLenS
      -- Prove control state and cells at t + 1
      cases pc with
      | none =>
        refine ⟨?_, ?_⟩
        · have hmem : imp2T .curT .zero (spec.ctrlTag (none, v)) .nextT .zero (spec.ctrlTag (none, v)) ∈
              spec.ctrlTransTemplates := by
            unfold ctrlTransTemplates; rw [List.mem_flatMap]
            exact ⟨(none, v), spec.mem_allCtrl _, by simp⟩
          have hcl := hSatCtrl t htT _ (List.mem_map_of_mem hmem)
          exact evalLit3_of_imp2 hcl hCtrlT
        · intro k i hi
          by_cases hiS : i < S
          · have hmem : spec.cellTransOne (none, v) k ((Stk k)[i]?) ∈ spec.cellTransTemplates := by
              unfold cellTransTemplates
              rw [List.mem_flatMap]; refine ⟨(none, v), spec.mem_allCtrl _, ?_⟩
              rw [List.mem_flatMap]; refine ⟨k, spec.mem_allK k, ?_⟩
              exact List.mem_map_of_mem (spec.mem_allOptΓ k _)
            have hcl := hSatCell t htT i hiS _ (List.mem_map_of_mem hmem)
            simpa [microStep, cellTransOne, evalClauseTemplate, evalLitTemplate, vCtrl, vCell] using
              evalLit3_of_imp3 hcl hCtrlT (hCellsT k i hi)
          · have hiEq : i = S := by omega
            subst hiEq
            have hmem : imp3T .curT .zero (spec.ctrlTag (none, v)) .curT .maxI (spec.cellTag k ((Stk k)[S]?))
                .nextT .maxI (spec.cellTag k ((Stk k)[S]?)) ∈ spec.cellTopTemplates := by
              unfold cellTopTemplates
              rw [List.mem_flatMap]; refine ⟨(none, v), spec.mem_allCtrl _, ?_⟩
              rw [List.mem_flatMap]; refine ⟨k, spec.mem_allK k, ?_⟩
              simp [modifiesStack, List.mem_map]
              exact ⟨_, spec.mem_allOptΓ k _, rfl⟩
            have hcl := hSatTop t htT _ (List.mem_map_of_mem hmem)
            simpa [microStep, evalClauseTemplate, evalLitTemplate, vCtrl, vCell, S, TableauSpec.SOf] using
              evalLit3_of_imp3 hcl hCtrlT (hCellsT k S le_rfl)
      | some pc =>
        -- Helper for unmodified stack k at any i ≤ S
        have hUnmod : ∀ k, spec.modifiesStack (some pc, v) k = false →
            ∀ i ≤ S, evalLit3 w_sat (true, vCell (t + 1) i k ((Stk k)[i]?)) = true := by
          intro k hnm i hi
          by_cases hiS : i < S
          · have hmem : spec.cellTransOne (some pc, v) k ((Stk k)[i]?) ∈ spec.cellTransTemplates := by
              unfold cellTransTemplates
              rw [List.mem_flatMap]; refine ⟨(some pc, v), spec.mem_allCtrl _, ?_⟩
              rw [List.mem_flatMap]; refine ⟨k, spec.mem_allK k, ?_⟩
              exact List.mem_map_of_mem (spec.mem_allOptΓ k _)
            have hcl := hSatCell t htT i hiS _ (List.mem_map_of_mem hmem)
            have hEq : spec.cellTransOne (some pc, v) k ((Stk k)[i]?) =
                imp3T .curT .zero (spec.ctrlTag (some pc, v)) .curT .curI (spec.cellTag k ((Stk k)[i]?))
                  .nextT .curI (spec.cellTag k ((Stk k)[i]?)) := by
              unfold cellTransOne; unfold modifiesStack at hnm; dsimp only at hnm ⊢
              cases hop : microOpAt spec.tm pc with
              | push k' _ _ =>
                rw [hop] at hnm
                have hne : k ≠ k' := by simpa using hnm
                simp [hne]
              | pop k' _ _ =>
                rw [hop] at hnm
                have hne : k ≠ k' := by simpa using hnm
                simp [hne]
              | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => rfl
            rw [hEq] at hcl
            exact evalLit3_of_imp3 hcl hCtrlT (hCellsT k i hi)
          · have hiEq : i = S := by omega
            subst hiEq
            have hmem : imp3T .curT .zero (spec.ctrlTag (some pc, v)) .curT .maxI (spec.cellTag k ((Stk k)[S]?))
                .nextT .maxI (spec.cellTag k ((Stk k)[S]?)) ∈ spec.cellTopTemplates := by
              unfold cellTopTemplates
              rw [List.mem_flatMap]; refine ⟨(some pc, v), spec.mem_allCtrl _, ?_⟩
              rw [List.mem_flatMap]; refine ⟨k, spec.mem_allK k, ?_⟩
              simp [hnm, List.mem_map]
              exact ⟨_, spec.mem_allOptΓ k _, rfl⟩
            have hcl := hSatTop t htT _ (List.mem_map_of_mem hmem)
            exact evalLit3_of_imp3 hcl hCtrlT (hCellsT k S le_rfl)
        cases hop : microOpAt spec.tm pc with
        | push k' f next =>
          simp only [microStep, hop]
          refine ⟨?_, ?_⟩
          · have hmem : imp2T .curT .zero (spec.ctrlTag (some pc, v)) .nextT .zero (spec.ctrlTag (some next, v)) ∈
                spec.ctrlTransTemplates := by
              unfold ctrlTransTemplates; rw [List.mem_flatMap]
              exact ⟨(some pc, v), spec.mem_allCtrl _, by simp [hop]⟩
            exact evalLit3_of_imp2 (hSatCtrl t htT _ (List.mem_map_of_mem hmem)) hCtrlT
          · intro k i hi
            by_cases hk : k = k'
            · subst hk
              simp only [Function.update_self]
              cases i with
              | zero =>
                simp only [List.getElem?_cons_zero]
                have hmem : imp2T .curT .zero (spec.ctrlTag (some pc, v)) .nextT .zero
                    (spec.cellTag k (some (f v))) ∈ spec.ctrlTransTemplates := by
                  unfold ctrlTransTemplates; rw [List.mem_flatMap]
                  exact ⟨(some pc, v), spec.mem_allCtrl _, by simp [hop]⟩
                exact evalLit3_of_imp2 (hSatCtrl t htT _ (List.mem_map_of_mem hmem)) hCtrlT
              | succ j =>
                simp only [List.getElem?_cons_succ]
                have hmem : spec.cellTransOne (some pc, v) k ((Stk k)[j]?) ∈ spec.cellTransTemplates := by
                  unfold cellTransTemplates
                  rw [List.mem_flatMap]; refine ⟨(some pc, v), spec.mem_allCtrl _, ?_⟩
                  rw [List.mem_flatMap]; refine ⟨k, spec.mem_allK k, ?_⟩
                  exact List.mem_map_of_mem (spec.mem_allOptΓ k _)
                have hcl := hSatCell t htT j (by omega) _ (List.mem_map_of_mem hmem)
                simp only [cellTransOne, hop, ↓reduceIte] at hcl
                exact evalLit3_of_imp3 hcl hCtrlT (hCellsT k j (by omega))
            · simp only [Function.update_of_ne hk]
              exact hUnmod k (by simp [modifiesStack, hop, hk]) i hi
        | peek k' f next =>
          simp only [microStep, hop]
          refine ⟨?_, fun k i hi => hUnmod k (by simp [modifiesStack, hop]) i hi⟩
          have hmem : imp3T .curT .zero (spec.ctrlTag (some pc, v)) .curT .zero
              (spec.cellTag k' (Stk k').head?) .nextT .zero (spec.ctrlTag (some next, f v (Stk k').head?)) ∈
              spec.ctrlTransTemplates := by
            unfold ctrlTransTemplates; rw [List.mem_flatMap]
            refine ⟨(some pc, v), spec.mem_allCtrl _, ?_⟩
            simp [hop, List.mem_map]
            exact ⟨(Stk k').head?, spec.mem_allOptΓ k' _, rfl, rfl⟩
          have hhead : (Stk k').head? = (Stk k')[0]? := by cases Stk k' <;> rfl
          have h0 := hCellsT k' 0 (Nat.zero_le _)
          rw [← hhead] at h0
          exact evalLit3_of_imp3 (hSatCtrl t htT _ (List.mem_map_of_mem hmem)) hCtrlT h0
        | pop k' f next =>
          simp only [microStep, hop]
          refine ⟨?_, ?_⟩
          · have hmem : imp3T .curT .zero (spec.ctrlTag (some pc, v)) .curT .zero
                (spec.cellTag k' (Stk k').head?) .nextT .zero (spec.ctrlTag (some next, f v (Stk k').head?)) ∈
                spec.ctrlTransTemplates := by
              unfold ctrlTransTemplates; rw [List.mem_flatMap]
              refine ⟨(some pc, v), spec.mem_allCtrl _, ?_⟩
              simp [hop, List.mem_append, List.mem_map]
              exact ⟨(Stk k').head?, spec.mem_allOptΓ k' _, rfl, rfl⟩
            have hhead : (Stk k').head? = (Stk k')[0]? := by cases Stk k' <;> rfl
            have h0 := hCellsT k' 0 (Nat.zero_le _)
            rw [← hhead] at h0
            exact evalLit3_of_imp3 (hSatCtrl t htT _ (List.mem_map_of_mem hmem)) hCtrlT h0
          · intro k i hi
            by_cases hk : k = k'
            · subst hk
              simp only [Function.update_self]
              by_cases hiS : i < S
              · rw [tail_getElem?]
                have hmem : spec.cellTransOne (some pc, v) k ((Stk k)[i + 1]?) ∈ spec.cellTransTemplates := by
                  unfold cellTransTemplates
                  rw [List.mem_flatMap]; refine ⟨(some pc, v), spec.mem_allCtrl _, ?_⟩
                  rw [List.mem_flatMap]; refine ⟨k, spec.mem_allK k, ?_⟩
                  exact List.mem_map_of_mem (spec.mem_allOptΓ k _)
                have hcl := hSatCell t htT i hiS _ (List.mem_map_of_mem hmem)
                simp only [cellTransOne, hop, ↓reduceIte] at hcl
                exact evalLit3_of_imp3 hcl hCtrlT (hCellsT k (i + 1) (by omega))
              · have hiEq : i = S := by omega
                subst hiEq
                have hLenK := hLenS k
                simp only [microStep, hop, Function.update_self] at hLenK
                have hnoneS : (Stk k).tail[S]? = none := List.getElem?_eq_none (by omega)
                rw [hnoneS]
                have hmem : imp2T .curT .zero (spec.ctrlTag (some pc, v)) .nextT .maxI
                    (spec.cellTag k none) ∈ spec.ctrlTransTemplates := by
                  unfold ctrlTransTemplates; rw [List.mem_flatMap]
                  exact ⟨(some pc, v), spec.mem_allCtrl _, by simp [hop]⟩
                exact evalLit3_of_imp2 (hSatCtrl t htT _ (List.mem_map_of_mem hmem)) hCtrlT
            · simp only [Function.update_of_ne hk]
              exact hUnmod k (by simp [modifiesStack, hop, hk]) i hi
        | load f next =>
          simp only [microStep, hop]
          refine ⟨?_, fun k i hi => hUnmod k (by simp [modifiesStack, hop]) i hi⟩
          have hmem : imp2T .curT .zero (spec.ctrlTag (some pc, v)) .nextT .zero (spec.ctrlTag (some next, f v)) ∈
              spec.ctrlTransTemplates := by
            unfold ctrlTransTemplates; rw [List.mem_flatMap]
            exact ⟨(some pc, v), spec.mem_allCtrl _, by simp [hop]⟩
          exact evalLit3_of_imp2 (hSatCtrl t htT _ (List.mem_map_of_mem hmem)) hCtrlT
        | branch f nt nf =>
          simp only [microStep, hop]
          refine ⟨?_, fun k i hi => hUnmod k (by simp [modifiesStack, hop]) i hi⟩
          have hmem : imp2T .curT .zero (spec.ctrlTag (some pc, v)) .nextT .zero
              (spec.ctrlTag (some (if f v then nt else nf), v)) ∈ spec.ctrlTransTemplates := by
            unfold ctrlTransTemplates; rw [List.mem_flatMap]
            exact ⟨(some pc, v), spec.mem_allCtrl _, by simp [hop]⟩
          exact evalLit3_of_imp2 (hSatCtrl t htT _ (List.mem_map_of_mem hmem)) hCtrlT
        | goto f =>
          simp only [microStep, hop]
          refine ⟨?_, fun k i hi => hUnmod k (by simp [modifiesStack, hop]) i hi⟩
          have hmem : imp2T .curT .zero (spec.ctrlTag (some pc, v)) .nextT .zero
              (spec.ctrlTag (some ⟨f v, subEntry (spec.tm.m (f v))⟩, v)) ∈ spec.ctrlTransTemplates := by
            unfold ctrlTransTemplates; rw [List.mem_flatMap]
            exact ⟨(some pc, v), spec.mem_allCtrl _, by simp [hop]⟩
          exact evalLit3_of_imp2 (hSatCtrl t htT _ (List.mem_map_of_mem hmem)) hCtrlT
        | halt =>
          simp only [microStep, hop]
          refine ⟨?_, fun k i hi => hUnmod k (by simp [modifiesStack, hop]) i hi⟩
          have hmem : imp2T .curT .zero (spec.ctrlTag (some pc, v)) .nextT .zero (spec.ctrlTag (none, v)) ∈
              spec.ctrlTransTemplates := by
            unfold ctrlTransTemplates; rw [List.mem_flatMap]
            exact ⟨(some pc, v), spec.mem_allCtrl _, by simp [hop]⟩
          exact evalLit3_of_imp2 (hSatCtrl t htT _ (List.mem_map_of_mem hmem)) hCtrlT
  -- Conclude at t = T
  have hT_cell := (hInd T le_rfl).2 spec.tm.k₁ 0 (Nat.zero_le _)
  have hOut := hcomp w hw_len
  change (cfg T).2 spec.tm.k₁ = [spec.outputAlphabet.symm (V (pairCode x w))] at hOut
  rw [hOut, List.getElem?_cons_zero] at hT_cell
  have hNegCl := hSat0 _ (by simp only [evalTemplateList, init0Templates, List.map_cons, List.mem_cons]; right; left; rfl)
  have hNeg := evalLit3_of_unit hNegCl
  refine ⟨w, hw_len, ?_⟩
  cases hV : V (pairCode x w) with
  | true => rfl
  | false =>
    rw [hV] at hT_cell
    exact absurd ⟨hT_cell, hNeg⟩ (evalLit3_not_both w_sat _)

/-- **Cook–Levin Completeness**: if there is a witness `w` of length `≤ 2 ^ spec.bwOf x`
with `V (pairCode x w) = true`, then `cookLevinFn x ∈ SAT`. -/
theorem cookLevin_complete (spec : TableauSpec) (V : Bits → Bool) (x : Bits)
    (hcomp : spec.computesOn V x)
    (hw : ∃ w : Bits, w.length ≤ 2 ^ spec.bwOf x ∧ V (pairCode x w) = true) :
    spec.cookLevinFn x ∈ SAT := by
  classical
  rcases hw with ⟨w, hw_len, hVw⟩
  let b_t := spec.btOf x
  let b_s := spec.bsOf x
  let b := spec.bOf x
  let T := spec.TOf x
  let S := spec.SOf x
  let Lp := 2 * x.length + 1
  have hLp_T := spec.lp_add_bw_lt_T x
  have hTS := spec.T_mul_two_lt_S x
  have hposT : 0 < 2 ^ b_t := Nat.two_pow_pos b_t
  have hposS : 0 < 2 ^ b_s := Nat.two_pow_pos b_s
  have hposW : 1 ≤ 2 ^ spec.bwOf x := Nat.one_le_two_pow
  have hTlt : T < 2 ^ b_t := by change 2 ^ b_t - 1 < 2 ^ b_t; omega
  have hSlt : S < 2 ^ b_s := by change 2 ^ b_s - 1 < 2 ^ b_s; omega
  let cfg₀ := liftCfg spec.tm (initList spec.tm ((pairCode x w).map spec.inputAlphabet.symm))
  let cfg := fun t => (microStep spec.tm)^[t] cfg₀
  let truthProp : ℕ → Prop := fun idx =>
    (∃ t ≤ T, idx = varIdx b_t b_s spec.c_bits t 0 (spec.ctrlTag (cfg t).1)) ∨
    (∃ t ≤ T, ∃ i ≤ S, ∃ k : spec.tm.K,
      idx = varIdx b_t b_s spec.c_bits t i (spec.cellTag k (((cfg t).2 k)[i]?)))
  let w_sat : Bits := List.ofFn (fun idx : Fin (2 ^ b) => decide (truthProp idx.val))
  refine ⟨w_sat, ?_, ?_⟩
  · simpa [w_sat] using spec.two_pow_bOf_le_cookLevinFn_length x
  · have hb1 : 1 ≤ b := by unfold b bOf; have := spec.c_bits_ge_two; omega
    rw [cookLevinFn, evalSAT_encodeCNF3 hb1 _ (spec.cookLevinCNF_var_lt x), List.all_eq_true]
    -- Evaluation lemmas for w_sat
    have hEvalCtrl : ∀ t ≤ T, ∀ q : MicroCtrl spec.tm, ∀ s : Bool,
        evalLit3 w_sat (s, varIdx b_t b_s spec.c_bits t 0 (spec.ctrlTag q)) =
          (decide (q = (cfg t).1) == s) := by
      intro t ht q s
      have hlt : varIdx b_t b_s spec.c_bits t 0 (spec.ctrlTag q) < 2 ^ b :=
        varIdx_lt (by omega) hposS (spec.ctrlTag_lt q)
      have hget : w_sat[varIdx b_t b_s spec.c_bits t 0 (spec.ctrlTag q)]? =
          some (decide (truthProp (varIdx b_t b_s spec.c_bits t 0 (spec.ctrlTag q)))) := by
        simp [w_sat, hlt]
      simp only [evalLit3, hget]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · rintro (⟨t', _, heq⟩ | ⟨t', _, i', hi', k', heq⟩)
        · obtain ⟨rfl, _, htag⟩ := varIdx_inj hposS hposS (spec.ctrlTag_lt q) (spec.ctrlTag_lt _) heq
          have hinj := spec.tagIdx_inj htag
          injection hinj
        · obtain ⟨_, _, htag⟩ := varIdx_inj hposS (by omega)
            (spec.ctrlTag_lt q) (spec.cellTag_lt _ _) heq
          have hinj := spec.tagIdx_inj htag
          cases hinj
      · rintro rfl
        exact Or.inl ⟨t, ht, rfl⟩
    have hEvalCell : ∀ t ≤ T, ∀ i ≤ S, ∀ k : spec.tm.K, ∀ a : Option (spec.tm.Γ k), ∀ s : Bool,
        evalLit3 w_sat (s, varIdx b_t b_s spec.c_bits t i (spec.cellTag k a)) =
          (decide (a = ((cfg t).2 k)[i]?) == s) := by
      intro t ht i hi k a s
      have hi_lt : i < 2 ^ b_s := by omega
      have hlt : varIdx b_t b_s spec.c_bits t i (spec.cellTag k a) < 2 ^ b :=
        varIdx_lt (by omega) hi_lt (spec.cellTag_lt k a)
      have hget : w_sat[varIdx b_t b_s spec.c_bits t i (spec.cellTag k a)]? =
          some (decide (truthProp (varIdx b_t b_s spec.c_bits t i (spec.cellTag k a)))) := by
        simp [w_sat, hlt]
      simp only [evalLit3, hget]
      congr 1
      apply decide_eq_decide.mpr
      constructor
      · rintro (⟨t', _, heq⟩ | ⟨t', _, i', hi', k', heq⟩)
        · obtain ⟨_, _, htag⟩ := varIdx_inj hi_lt hposS (spec.cellTag_lt k a) (spec.ctrlTag_lt _) heq
          have hinj := spec.tagIdx_inj htag
          cases hinj
        · obtain ⟨rfl, rfl, htag⟩ := varIdx_inj hi_lt (by omega)
            (spec.cellTag_lt k a) (spec.cellTag_lt _ _) heq
          have hinj := spec.tagIdx_inj htag
          injection hinj with hsig
          cases hsig
          rfl
      · rintro rfl
        exact Or.inr ⟨t, ht, i, hi, k, rfl⟩
    -- Helper: initial stacks at t = 0
    have hStk0_k0 : (cfg 0).2 spec.tm.k₀ = (pairCode x w).map spec.inputAlphabet.symm := by
      change (initList spec.tm ((pairCode x w).map spec.inputAlphabet.symm)).stk spec.tm.k₀ = _
      simp [initList]
    have hStk0_ne : ∀ k ≠ spec.tm.k₀, (cfg 0).2 k = [] := by
      intro k hk
      change (initList spec.tm ((pairCode x w).map spec.inputAlphabet.symm)).stk k = _
      simp [initList, hk]
    -- Helper: stack length < S at all t ≤ T
    have hLenS : ∀ t ≤ T, ∀ k, ((cfg t).2 k).length < S := by
      intro t ht k
      have h1 : ((cfg t).2 k).length ≤ (cfg₀.2 k).length + t := microStep_stack_length_le spec.tm cfg₀ t k
      have h0 : (cfg₀.2 k).length ≤ Lp + 2 ^ spec.bwOf x := by
        change ((initList spec.tm ((pairCode x w).map spec.inputAlphabet.symm)).stk k).length ≤ _
        by_cases hk : k = spec.tm.k₀
        · subst hk; simp [initList, Lp]; omega
        · simp [initList, hk]
      omega
    -- Check every clause in cookLevinCNF x
    intro c hc
    unfold cookLevinCNF at hc
    simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
    rcases hc with (((((((h0 | ⟨i, hi, h1a⟩) | h1b) | h1c) | ⟨j, hj, h2⟩) | ⟨r, hr, h3⟩) |
        ⟨i, hi, h4⟩) | ⟨t, ht, h5⟩)
    · -- Phase 0
      simp only [evalTemplateList, init0Templates, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h0
      rcases h0 with rfl | rfl
      · simp only [evalClause3, evalClauseTemplate, evalLitTemplate, unitT, evalTSlot, evalISlot]
        rw [hEvalCtrl 0 (Nat.zero_le _) spec.initCtrl true]
        have hc0 : (cfg 0).1 = spec.initCtrl := rfl
        simp [hc0]
      · simp only [evalClause3, evalClauseTemplate, evalLitTemplate, unitT, evalTSlot, evalISlot]
        rw [show 2 ^ b_t - 1 = T from rfl]
        rw [hEvalCell T le_rfl 0 (Nat.zero_le _) spec.tm.k₁ (some (spec.outputAlphabet.symm false)) false]
        have hOut := hcomp w hw_len
        change (cfg T).2 spec.tm.k₁ = [spec.outputAlphabet.symm (V (pairCode x w))] at hOut
        rw [hOut, hVw, List.getElem?_cons_zero]
        have hne : some (spec.outputAlphabet.symm false) ≠ some (spec.outputAlphabet.symm true) := by
          intro heq
          injection heq with h2
          exact Bool.false_ne_true (spec.outputAlphabet.symm.injective h2)
        simp [hne]
    · -- Phase 1a
      simp only [evalTemplateList, k0TrueTemplates, List.map_cons, List.map_nil, List.mem_singleton] at h1a
      subst h1a
      simp only [evalClause3, evalClauseTemplate, evalLitTemplate, unitT, evalTSlot, evalISlot]
      rw [hEvalCell 0 (Nat.zero_le _) i (by omega) spec.tm.k₀ _ true]
      simp [hStk0_k0, pairCode_getElem?_eq, hi]
    · -- Phase 1b
      simp only [evalTemplateList, k0FalseTemplates, List.map_cons, List.map_nil, List.mem_singleton] at h1b
      subst h1b
      simp only [evalClause3, evalClauseTemplate, evalLitTemplate, unitT, evalTSlot, evalISlot]
      rw [hEvalCell 0 (Nat.zero_le _) x.length (by omega) spec.tm.k₀ _ true]
      simp [hStk0_k0, pairCode_getElem?_eq]
    · -- Phase 1c
      have hall := spec.emitBitsCNF_all_eval b_t b_s (x.length + 1) x w_sat (fun r hr => by
        simp only [evalClause3, evalClauseTemplate, evalLitTemplate, unitT, evalTSlot, evalISlot]
        rw [hEvalCell 0 (Nat.zero_le _) (x.length + 1 + r) (by omega) spec.tm.k₀ _ true]
        have h1 : ¬ x.length + 1 + r < x.length := by omega
        have h2 : ¬ x.length + 1 + r = x.length := by omega
        have h3 : x.length + 1 + r < 2 * x.length + 1 := by omega
        have hsub : x.length + 1 + r - (x.length + 1) = r := by omega
        simp [hStk0_k0, pairCode_getElem?_eq, h1, h2, h3, hsub, hr])
      rw [List.all_eq_true] at hall
      exact hall c h1c
    · -- Phase 2
      simp only [evalTemplateList, witnessTemplates, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · simp only [evalClause3, evalClauseTemplate, evalLitTemplate, evalTSlot, evalISlot]
        rw [hEvalCell 0 (Nat.zero_le _) (Lp + j) (by omega) spec.tm.k₀ _ true,
            hEvalCell 0 (Nat.zero_le _) (Lp + j) (by omega) spec.tm.k₀ _ true,
            hEvalCell 0 (Nat.zero_le _) (Lp + j) (by omega) spec.tm.k₀ _ true]
        have h1 : ¬ Lp + j < x.length := by omega
        have h2' : ¬ Lp + j = x.length := by omega
        have h3 : ¬ Lp + j < 2 * x.length + 1 := by omega
        have hsub : Lp + j - (2 * x.length + 1) = j := by omega
        simp only [hStk0_k0, List.getElem?_map, pairCode_getElem?_eq, h1, h2', h3, hsub, ↓reduceIte]
        cases hwj : w[j]? with
        | none => simp
        | some b => cases b <;> simp
      · simp only [evalClause3, evalClauseTemplate, evalLitTemplate, imp2T, evalTSlot, evalISlot]
        rw [hEvalCell 0 (Nat.zero_le _) (Lp + j) (by omega) spec.tm.k₀ _ false,
            hEvalCell 0 (Nat.zero_le _) (Lp + j + 1) (by omega) spec.tm.k₀ _ true]
        have h1 : ¬ Lp + j < x.length := by omega
        have h2' : ¬ Lp + j = x.length := by omega
        have h3 : ¬ Lp + j < 2 * x.length + 1 := by omega
        have hsub : Lp + j - (2 * x.length + 1) = j := by omega
        have h1' : ¬ Lp + j + 1 < x.length := by omega
        have h2'' : ¬ Lp + j + 1 = x.length := by omega
        have h3' : ¬ Lp + j + 1 < 2 * x.length + 1 := by omega
        have hsub' : Lp + j + 1 - (2 * x.length + 1) = j + 1 := by omega
        simp only [hStk0_k0, List.getElem?_map, pairCode_getElem?_eq,
          h1, h2', h3, hsub, h1', h2'', h3', hsub', ↓reduceIte]
        by_cases hjw : j < w.length
        · have : w[j]? = some w[j] := List.getElem?_eq_getElem hjw
          simp [this]
        · have : w[j + 1]? = none := List.getElem?_eq_none (by omega)
          simp [this]
    · -- Phase 3
      simp only [evalTemplateList, k0NoneTemplates, List.map_cons, List.map_nil, List.mem_singleton] at h3
      subst h3
      simp only [evalClause3, evalClauseTemplate, evalLitTemplate, unitT, evalTSlot, evalISlot]
      rw [hEvalCell 0 (Nat.zero_le _) (Lp + 2 ^ spec.bwOf x + r) (by omega) spec.tm.k₀ _ true]
      have h1 : ¬ Lp + 2 ^ spec.bwOf x + r < x.length := by omega
      have h2' : ¬ Lp + 2 ^ spec.bwOf x + r = x.length := by omega
      have h3' : ¬ Lp + 2 ^ spec.bwOf x + r < 2 * x.length + 1 := by omega
      have hnone : w[Lp + 2 ^ spec.bwOf x + r - (2 * x.length + 1)]? = none :=
        List.getElem?_eq_none (by omega)
      simp [hStk0_k0, pairCode_getElem?_eq, h1, h2', h3', hnone]
    · -- Phase 4
      simp only [evalTemplateList, otherInitTemplates, List.mem_map, List.mem_flatMap] at h4
      rcases h4 with ⟨ct, ⟨k, _, hct⟩, rfl⟩
      by_cases hk : k = spec.tm.k₀
      · simp [hk] at hct
      · simp only [hk, ↓reduceIte, List.mem_singleton] at hct
        subst hct
        simp only [evalClause3, evalClauseTemplate, evalLitTemplate, unitT, evalTSlot, evalISlot]
        rw [hEvalCell 0 (Nat.zero_le _) i (by omega) k none true]
        simp [hStk0_ne k hk]
    · -- Phase 5
      have ht1 : t + 1 ≤ T := by omega
      have hStepCfg : cfg (t + 1) = microStep spec.tm (cfg t) := Function.iterate_succ_apply' _ _ _
      rcases h5 with (hctrl | ⟨i, hi, hcell⟩) | htop
      · -- ctrlTransTemplates
        simp only [evalTemplateList, ctrlTransTemplates, List.mem_map, List.mem_flatMap] at hctrl
        rcases hctrl with ⟨ct, ⟨q, _, hct⟩, rfl⟩
        rcases q with ⟨pc, v⟩
        cases pc with
        | none =>
          simp only [List.mem_singleton] at hct; subst hct
          simp only [evalClause3, evalClauseTemplate, evalLitTemplate, imp2T, evalTSlot, evalISlot]
          rw [hEvalCtrl t (by omega) (none, v) false, hEvalCtrl (t + 1) ht1 (none, v) true]
          by_cases hq : (none, v) = (cfg t).1
          · rcases hct' : cfg t with ⟨q', Stk'⟩
            rw [hct'] at hq; dsimp only at hq; subst hq
            rw [hStepCfg, hct']; simp [microStep]
          · simp [hq]
        | some pc =>
          dsimp only at hct
          cases hop : microOpAt spec.tm pc with
          | push k f next =>
            rw [hop] at hct
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hct
            rcases hct with rfl | rfl
            · simp only [evalClause3, evalClauseTemplate, evalLitTemplate, imp2T, evalTSlot, evalISlot]
              rw [hEvalCtrl t (by omega) _ false, hEvalCtrl (t + 1) ht1 _ true]
              by_cases hq : (some pc, v) = (cfg t).1
              · rcases hct' : cfg t with ⟨q', Stk'⟩
                rw [hct'] at hq; dsimp only at hq; subst hq
                rw [hStepCfg, hct']; simp [microStep, hop]
              · simp [hq]
            · simp only [evalClause3, evalClauseTemplate, evalLitTemplate, imp2T, evalTSlot, evalISlot]
              rw [hEvalCtrl t (by omega) _ false, hEvalCell (t + 1) ht1 0 (Nat.zero_le _) k _ true]
              by_cases hq : (some pc, v) = (cfg t).1
              · rcases hct' : cfg t with ⟨q', Stk'⟩
                rw [hct'] at hq; dsimp only at hq; subst hq
                rw [hStepCfg, hct']; simp [microStep, hop]
              · simp [hq]
          | peek k f next =>
            rw [hop] at hct
            simp only [List.mem_map] at hct
            rcases hct with ⟨a, _, rfl⟩
            simp only [evalClause3, evalClauseTemplate, evalLitTemplate, imp3T, evalTSlot, evalISlot]
            rw [hEvalCtrl t (by omega) _ false, hEvalCell t (by omega) 0 (Nat.zero_le _) k a false,
                hEvalCtrl (t + 1) ht1 _ true]
            by_cases hq : (some pc, v) = (cfg t).1
            · by_cases ha : a = ((cfg t).2 k)[0]?
              · rcases hct' : cfg t with ⟨q', Stk'⟩
                rw [hct'] at hq ha; dsimp only at hq ha; subst hq
                have hhead : (Stk' k).head? = (Stk' k)[0]? := by cases Stk' k <;> rfl
                rw [hStepCfg, hct']; simp [microStep, hop, hhead, ha]
              · simp [ha]
            · simp [hq]
          | pop k f next =>
            rw [hop] at hct
            simp only [List.mem_append, List.mem_map, List.mem_singleton] at hct
            rcases hct with ⟨a, _, rfl⟩ | rfl
            · simp only [evalClause3, evalClauseTemplate, evalLitTemplate, imp3T, evalTSlot, evalISlot]
              rw [hEvalCtrl t (by omega) _ false, hEvalCell t (by omega) 0 (Nat.zero_le _) k a false,
                  hEvalCtrl (t + 1) ht1 _ true]
              by_cases hq : (some pc, v) = (cfg t).1
              · by_cases ha : a = ((cfg t).2 k)[0]?
                · rcases hct' : cfg t with ⟨q', Stk'⟩
                  rw [hct'] at hq ha; dsimp only at hq ha; subst hq
                  have hhead : (Stk' k).head? = (Stk' k)[0]? := by cases Stk' k <;> rfl
                  rw [hStepCfg, hct']; simp [microStep, hop, hhead, ha]
                · simp [ha]
              · simp [hq]
            · simp only [evalClause3, evalClauseTemplate, evalLitTemplate, imp2T, evalTSlot, evalISlot]
              rw [show 2 ^ b_s - 1 = S from rfl]
              rw [hEvalCtrl t (by omega) _ false, hEvalCell (t + 1) ht1 S le_rfl k none true]
              have hnone : ((cfg (t + 1)).2 k)[S]? = none :=
                List.getElem?_eq_none (by have := hLenS (t + 1) ht1 k; omega)
              simp [hnone]
          | load f next =>
            rw [hop] at hct
            simp only [List.mem_singleton] at hct; subst hct
            simp only [evalClause3, evalClauseTemplate, evalLitTemplate, imp2T, evalTSlot, evalISlot]
            rw [hEvalCtrl t (by omega) _ false, hEvalCtrl (t + 1) ht1 _ true]
            by_cases hq : (some pc, v) = (cfg t).1
            · rcases hct' : cfg t with ⟨q', Stk'⟩
              rw [hct'] at hq; dsimp only at hq; subst hq
              rw [hStepCfg, hct']; simp [microStep, hop]
            · simp [hq]
          | branch f nt nf =>
            rw [hop] at hct
            simp only [List.mem_singleton] at hct; subst hct
            simp only [evalClause3, evalClauseTemplate, evalLitTemplate, imp2T, evalTSlot, evalISlot]
            rw [hEvalCtrl t (by omega) _ false, hEvalCtrl (t + 1) ht1 _ true]
            by_cases hq : (some pc, v) = (cfg t).1
            · rcases hct' : cfg t with ⟨q', Stk'⟩
              rw [hct'] at hq; dsimp only at hq; subst hq
              rw [hStepCfg, hct']; simp [microStep, hop]
            · simp [hq]
          | goto f =>
            rw [hop] at hct
            simp only [List.mem_singleton] at hct; subst hct
            simp only [evalClause3, evalClauseTemplate, evalLitTemplate, imp2T, evalTSlot, evalISlot]
            rw [hEvalCtrl t (by omega) _ false, hEvalCtrl (t + 1) ht1 _ true]
            by_cases hq : (some pc, v) = (cfg t).1
            · rcases hct' : cfg t with ⟨q', Stk'⟩
              rw [hct'] at hq; dsimp only at hq; subst hq
              rw [hStepCfg, hct']; simp [microStep, hop]
            · simp [hq]
          | halt =>
            rw [hop] at hct
            simp only [List.mem_singleton] at hct; subst hct
            simp only [evalClause3, evalClauseTemplate, evalLitTemplate, imp2T, evalTSlot, evalISlot]
            rw [hEvalCtrl t (by omega) _ false, hEvalCtrl (t + 1) ht1 _ true]
            by_cases hq : (some pc, v) = (cfg t).1
            · rcases hct' : cfg t with ⟨q', Stk'⟩
              rw [hct'] at hq; dsimp only at hq; subst hq
              rw [hStepCfg, hct']; simp [microStep, hop]
            · simp [hq]
      · -- cellTransTemplates
        simp only [evalTemplateList, cellTransTemplates, List.mem_map, List.mem_flatMap] at hcell
        rcases hcell with ⟨ct, ⟨q, _, k, _, a, _, rfl⟩, rfl⟩
        unfold cellTransOne
        rcases q with ⟨pc, v⟩
        cases pc with
        | none =>
          simp only [evalClause3, evalClauseTemplate, evalLitTemplate, imp3T, evalTSlot, evalISlot]
          rw [hEvalCtrl t (by omega) _ false, hEvalCell t (by omega) i (by omega) k a false,
              hEvalCell (t + 1) ht1 i (by omega) k a true]
          by_cases hq : (none, v) = (cfg t).1
          · by_cases ha : a = ((cfg t).2 k)[i]?
            · rcases hct' : cfg t with ⟨q', Stk'⟩
              rw [hct'] at hq ha; dsimp only at hq ha; subst hq
              rw [hStepCfg, hct']; simp [microStep, ha]
            · simp [ha]
          · simp [hq]
        | some pc =>
          dsimp only
          cases hop : microOpAt spec.tm pc with
          | push k' f next =>
            by_cases hk : k = k'
            · subst hk
              simp only [↓reduceIte, evalClause3, evalClauseTemplate, evalLitTemplate, imp3T,
                evalTSlot, evalISlot]
              rw [hEvalCtrl t (by omega) _ false, hEvalCell t (by omega) i (by omega) k a false,
                  hEvalCell (t + 1) ht1 (i + 1) (by omega) k a true]
              by_cases hq : (some pc, v) = (cfg t).1
              · by_cases ha : a = ((cfg t).2 k)[i]?
                · rcases hct' : cfg t with ⟨q', Stk'⟩
                  rw [hct'] at hq ha; dsimp only at hq ha; subst hq
                  rw [hStepCfg, hct']; simp [microStep, hop, ha]
                · simp [ha]
              · simp [hq]
            · simp only [hk, ↓reduceIte, evalClause3, evalClauseTemplate, evalLitTemplate, imp3T,
                evalTSlot, evalISlot]
              rw [hEvalCtrl t (by omega) _ false, hEvalCell t (by omega) i (by omega) k a false,
                  hEvalCell (t + 1) ht1 i (by omega) k a true]
              by_cases hq : (some pc, v) = (cfg t).1
              · by_cases ha : a = ((cfg t).2 k)[i]?
                · rcases hct' : cfg t with ⟨q', Stk'⟩
                  rw [hct'] at hq ha; dsimp only at hq ha; subst hq
                  rw [hStepCfg, hct']; simp [microStep, hop, hk, ha]
                · simp [ha]
              · simp [hq]
          | pop k' f next =>
            by_cases hk : k = k'
            · subst hk
              simp only [↓reduceIte, evalClause3, evalClauseTemplate, evalLitTemplate, imp3T,
                evalTSlot, evalISlot]
              rw [hEvalCtrl t (by omega) _ false, hEvalCell t (by omega) (i + 1) (by omega) k a false,
                  hEvalCell (t + 1) ht1 i (by omega) k a true]
              by_cases hq : (some pc, v) = (cfg t).1
              · by_cases ha : a = ((cfg t).2 k)[i + 1]?
                · rcases hct' : cfg t with ⟨q', Stk'⟩
                  rw [hct'] at hq ha; dsimp only at hq ha; subst hq
                  rw [hStepCfg, hct']; simp [microStep, hop, ha]
                · simp [ha]
              · simp [hq]
            · simp only [hk, ↓reduceIte, evalClause3, evalClauseTemplate, evalLitTemplate, imp3T,
                evalTSlot, evalISlot]
              rw [hEvalCtrl t (by omega) _ false, hEvalCell t (by omega) i (by omega) k a false,
                  hEvalCell (t + 1) ht1 i (by omega) k a true]
              by_cases hq : (some pc, v) = (cfg t).1
              · by_cases ha : a = ((cfg t).2 k)[i]?
                · rcases hct' : cfg t with ⟨q', Stk'⟩
                  rw [hct'] at hq ha; dsimp only at hq ha; subst hq
                  rw [hStepCfg, hct']; simp [microStep, hop, hk, ha]
                · simp [ha]
              · simp [hq]
          | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt =>
            simp only [evalClause3, evalClauseTemplate, evalLitTemplate, imp3T, evalTSlot, evalISlot]
            rw [hEvalCtrl t (by omega) _ false, hEvalCell t (by omega) i (by omega) k a false,
                hEvalCell (t + 1) ht1 i (by omega) k a true]
            by_cases hq : (some pc, v) = (cfg t).1
            · by_cases ha : a = ((cfg t).2 k)[i]?
              · rcases hct' : cfg t with ⟨q', Stk'⟩
                rw [hct'] at hq ha; dsimp only at hq ha; subst hq
                rw [hStepCfg, hct']; simp [microStep, hop, ha]
              · simp [ha]
            · simp [hq]
      · -- cellTopTemplates
        simp only [evalTemplateList, cellTopTemplates, List.mem_map, List.mem_flatMap] at htop
        rcases htop with ⟨ct, ⟨q, _, k, _, hct⟩, rfl⟩
        cases hmod : spec.modifiesStack q k with
        | true => simp [hmod] at hct
        | false =>
          simp only [hmod, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hct
          rcases hct with ⟨a, _, rfl⟩
          simp only [evalClause3, evalClauseTemplate, evalLitTemplate, imp3T, evalTSlot, evalISlot]
          rw [show 2 ^ b_s - 1 = S from rfl]
          rw [hEvalCtrl t (by omega) q false, hEvalCell t (by omega) S le_rfl k a false,
              hEvalCell (t + 1) ht1 S le_rfl k a true]
          have hnoneT : ((cfg t).2 k)[S]? = none :=
            List.getElem?_eq_none (by have := hLenS t (by omega) k; omega)
          have hnoneT1 : ((cfg (t + 1)).2 k)[S]? = none :=
            List.getElem?_eq_none (by have := hLenS (t + 1) ht1 k; omega)
          rw [hnoneT, hnoneT1]
          by_cases ha : a = none <;> simp [ha]

end TableauSpec

end TableauFormula

/-! ## Section 5: `PurePoly` CNF Transducer -/

section TransducerSubroutines

/-- Push a fixed bitstring `bs` onto stack `s` in forward order (so `S s` becomes `bs.reverse ++ S s`). -/
def pushBitsStmt {K Λ σ : Type} (s : K) :
    Bits → Stmt (fun _ : K => Bool) Λ σ → Stmt (fun _ : K => Bool) Λ σ
  | [], next => next
  | b :: bs, next => .push s (fun _ => b) (pushBitsStmt s bs next)

theorem stepAux_pushBitsStmt {K Λ σ : Type} [DecidableEq K] (s : K) (bs : Bits)
    (next : Stmt (fun _ : K => Bool) Λ σ) (v : σ) (S : K → Bits) :
    stepAux (pushBitsStmt s bs next) v S =
      stepAux next v (Function.update S s (bs.reverse ++ S s)) := by
  induction bs generalizing S with
  | nil => simp [pushBitsStmt]
  | cons b rest ih =>
    simp only [pushBitsStmt, stepAux]
    rw [ih]
    congr 1
    funext k
    by_cases hk : k = s
    · subst hk; simp [List.reverse_cons, List.append_assoc]
    · simp [hk]

/-- LSB-first `w`-bit binary representation of `n` (mod `2^w`). -/
def ctrBits (w n : ℕ) : Bits := (toBitsMSB w n).reverse

@[simp] theorem ctrBits_length (w n : ℕ) : (ctrBits w n).length = w := by
  simp [ctrBits]

theorem ctrBits_zero (w : ℕ) : ctrBits w 0 = List.replicate w false := by
  simp [ctrBits, toBitsMSB_zero]

theorem ctrBits_max (w : ℕ) : ctrBits w (2 ^ w - 1) = List.replicate w true := by
  simp [ctrBits, toBitsMSB_max]

theorem ctrBits_succ_width (w n : ℕ) :
    ctrBits (w + 1) n = (n % 2 == 1) :: ctrBits w (n / 2) := by
  simp [ctrBits, toBitsMSB]

/-- Emit `|src|` copies of constant bit `bit` onto `outRev`, while transferring `src` back to `dst`. -/
def emitConstBackStmt {K Λ : Type} (src dst outRev : K) (bit : Bool) (lSelf lNext : Λ) :
    Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  .pop src (fun _ a => a)
    (.branch Option.isSome
      (.push dst (fun v => v.getD false)
        (.push outRev (fun _ => bit) (.goto (fun _ => lSelf))))
      (.goto (fun _ => lNext)))

theorem runs_emitConstBack {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (src dst outRev : K) (h1 : src ≠ dst) (h2 : src ≠ outRev) (h3 : dst ≠ outRev)
    (bit : Bool) (lSelf lNext : Λ)
    (hm : m lSelf = emitConstBackStmt src dst outRev bit lSelf lNext)
    (v : Option Bool) (S : K → Bits) :
    Runs m ⟨some lSelf, v, S⟩
      ⟨some lNext, none,
        Function.update (Function.update (Function.update S src []) dst ((S src).reverse ++ S dst))
          outRev (List.replicate (S src).length bit ++ S outRev)⟩
      ((S src).length + 1) := by
  generalize hxs : S src = xs
  induction xs generalizing v S with
  | nil =>
    apply Runs.step
    simp only [step, hm, emitConstBackStmt, stepAux, hxs, List.head?_nil, Option.isSome_none,
      Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, List.length_nil,
      List.replicate_zero]
    congr 2
    funext k
    by_cases hko : k = outRev
    · subst hko; simp [h2.symm, h3.symm]
    · by_cases hkd : k = dst
      · subst hkd; simp [h1.symm, hko]
      · by_cases hks : k = src
        · subst hks; simp [hxs, hkd, hko]
        · simp [hks, hkd, hko]
  | cons b bs ih =>
    let S' := Function.update (Function.update (Function.update S src bs) dst (b :: S dst))
      outRev (bit :: S outRev)
    have hstep : Runs m ⟨some lSelf, v, S⟩ ⟨some lSelf, some b, S'⟩ 1 := by
      apply Runs.step
      simp [step, hm, emitConstBackStmt, stepAux, hxs, h1.symm, h2.symm, h3.symm, S']
    have hrec := ih (some b) S' (by simp [S', h1, h2])
    have heq : Function.update (Function.update (Function.update S' src []) dst (bs.reverse ++ S' dst))
        outRev (List.replicate bs.length bit ++ S' outRev) =
        Function.update (Function.update (Function.update S src []) dst ((b :: bs).reverse ++ S dst))
          outRev (List.replicate (b :: bs).length bit ++ S outRev) := by
      funext k
      by_cases hko : k = outRev
      · subst hko
        simp [S', h2.symm, h3.symm, List.replicate_succ']
      · by_cases hkd : k = dst
        · subst hkd; simp [S', h1.symm, hko]
        · by_cases hks : k = src
          · subst hks; simp [S', hkd, hko]
          · simp [S', hks, hkd, hko]
    rw [heq] at hrec
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hstep.trans hrec

/-- Increment loop statement for an LSB-first binary counter on `cStk` using `cTmp`. -/
def incCarryStmt {K Λ : Type} (cStk cTmp : K) (lCarry lRestore lReset : Λ) :
    Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  .pop cStk (fun _ a => a)
    (.branch Option.isSome
      (.branch (fun v => v.getD false)
        (.push cTmp (fun _ => false) (.goto (fun _ => lCarry)))
        (.push cStk (fun _ => true) (.goto (fun _ => lRestore))))
      (.goto (fun _ => lReset)))

private theorem runs_incCarry_lt {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (cStk cTmp : K) (hne : cStk ≠ cTmp) (lCarry lRestore lReset lCont : Λ)
    (hCarry : m lCarry = incCarryStmt cStk cTmp lCarry lRestore lReset)
    (hRestore : m lRestore = transferStmt cTmp cStk lRestore lCont)
    (w n : ℕ) (hn : n + 1 < 2 ^ w) (k : ℕ) (v : Option Bool) (S : K → Bits)
    (hStk : S cStk = ctrBits w n) (hTmp : S cTmp = List.replicate k false) :
    ∃ steps, steps ≤ 2 * w + k + 3 ∧
      Runs m ⟨some lCarry, v, S⟩
        ⟨some lCont, none,
          Function.update (Function.update S cTmp []) cStk (List.replicate k false ++ ctrBits w (n + 1))⟩
        steps := by
  induction w generalizing n k v S with
  | zero => omega
  | succ w ih =>
    rw [ctrBits_succ_width] at hStk
    by_cases hmod : n % 2 = 0
    · have hbit : (n % 2 == 1) = false := by simp [hmod]
      rw [hbit] at hStk
      let S1 := Function.update S cStk (true :: ctrBits w (n / 2))
      have h1 : Runs m ⟨some lCarry, v, S⟩ ⟨some lRestore, some false, S1⟩ 1 := by
        apply Runs.step
        simp only [step, hCarry, incCarryStmt, stepAux, hStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
          Function.update_self, Function.update_idem, S1]
      have h2 := runs_transfer m cTmp cStk hne.symm lRestore lCont hRestore (some false) S1
      have hS1_tmp : S1 cTmp = List.replicate k false := by simp [S1, hne.symm, hTmp]
      have hS1_stk : S1 cStk = true :: ctrBits w (n / 2) := by simp [S1]
      have hSucc : ctrBits (w + 1) (n + 1) = true :: ctrBits w (n / 2) := by
        rw [ctrBits_succ_width]
        have h1' : (n + 1) % 2 = 1 := by omega
        have h2' : (n + 1) / 2 = n / 2 := by omega
        simp [h1', h2']
      have heq : Function.update (Function.update S1 cTmp []) cStk ((S1 cTmp).reverse ++ S1 cStk) =
          Function.update (Function.update S cTmp []) cStk (List.replicate k false ++ ctrBits (w + 1) (n + 1)) := by
        rw [hS1_tmp, hS1_stk, hSucc, List.reverse_replicate]
        funext j
        by_cases hj : j = cStk
        · subst hj; simp
        · by_cases hjt : j = cTmp
          · subst hjt; simp [hj]
          · simp [S1, hj, hjt]
      rw [heq] at h2
      refine ⟨1 + ((S1 cTmp).length + 1), ?_, h1.trans h2⟩
      rw [hS1_tmp, List.length_replicate]; omega
    · have hmod1 : n % 2 = 1 := by omega
      have hbit : (n % 2 == 1) = true := by simp [hmod1]
      rw [hbit] at hStk
      let S1 := Function.update (Function.update S cStk (ctrBits w (n / 2))) cTmp (false :: S cTmp)
      have h1 : Runs m ⟨some lCarry, v, S⟩ ⟨some lCarry, some true, S1⟩ 1 := by
        apply Runs.step
        simp [step, hCarry, incCarryStmt, stepAux, hStk, hne.symm, S1]
      have hdiv_lt : n / 2 + 1 < 2 ^ w := by rw [pow_succ'] at hn; omega
      have hS1_stk : S1 cStk = ctrBits w (n / 2) := by simp [S1, hne]
      have hS1_tmp : S1 cTmp = List.replicate (k + 1) false := by
        simp [S1, hTmp, List.replicate_succ]
      obtain ⟨steps, hsteps, hrec⟩ := ih (n / 2) hdiv_lt (k + 1) (some true) S1 hS1_stk hS1_tmp
      have hSucc : ctrBits (w + 1) (n + 1) = false :: ctrBits w (n / 2 + 1) := by
        rw [ctrBits_succ_width]
        have h1' : (n + 1) % 2 = 0 := by omega
        have h2' : (n + 1) / 2 = n / 2 + 1 := by omega
        simp [h1', h2']
      have heq : Function.update (Function.update S1 cTmp []) cStk
            (List.replicate (k + 1) false ++ ctrBits w (n / 2 + 1)) =
          Function.update (Function.update S cTmp []) cStk
            (List.replicate k false ++ ctrBits (w + 1) (n + 1)) := by
        rw [hSucc, List.replicate_succ', List.append_assoc, List.singleton_append]
        funext j
        by_cases hj : j = cStk
        · subst hj; simp
        · by_cases hjt : j = cTmp
          · subst hjt; simp [hj]
          · simp [S1, hj, hjt]
      rw [heq] at hrec
      refine ⟨1 + steps, by omega, h1.trans hrec⟩

private theorem runs_incCarry_max {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (cStk cTmp : K) (hne : cStk ≠ cTmp) (lCarry lRestore lReset lDone : Λ)
    (hCarry : m lCarry = incCarryStmt cStk cTmp lCarry lRestore lReset)
    (hReset : m lReset = transferStmt cTmp cStk lReset lDone)
    (w k : ℕ) (v : Option Bool) (S : K → Bits)
    (hStk : S cStk = List.replicate w true) (hTmp : S cTmp = List.replicate k false) :
    Runs m ⟨some lCarry, v, S⟩
      ⟨some lDone, none,
        Function.update (Function.update S cTmp []) cStk (List.replicate (w + k) false)⟩
      (2 * w + k + 2) := by
  induction w generalizing k v S with
  | zero =>
    have h1 : Runs m ⟨some lCarry, v, S⟩ ⟨some lReset, none, S⟩ 1 := by
      apply Runs.step
      simp only [step, hCarry, incCarryStmt, stepAux, hStk, List.replicate_zero, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil]
      congr 2; funext j; by_cases hj : j = cStk
      · subst hj; simp [hStk]
      · simp [hj]
    have h2 := runs_transfer m cTmp cStk hne.symm lReset lDone hReset none S
    have heq : Function.update (Function.update S cTmp []) cStk ((S cTmp).reverse ++ S cStk) =
        Function.update (Function.update S cTmp []) cStk (List.replicate (0 + k) false) := by
      rw [hTmp, hStk, List.reverse_replicate]; simp
    rw [heq, hTmp, List.length_replicate] at h2
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans h2
  | succ w ih =>
    let S1 := Function.update (Function.update S cStk (List.replicate w true)) cTmp (false :: S cTmp)
    have h1 : Runs m ⟨some lCarry, v, S⟩ ⟨some lCarry, some true, S1⟩ 1 := by
      apply Runs.step
      simp [step, hCarry, incCarryStmt, stepAux, hStk, List.replicate_succ, hne.symm, S1]
    have hS1_stk : S1 cStk = List.replicate w true := by simp [S1, hne]
    have hS1_tmp : S1 cTmp = List.replicate (k + 1) false := by simp [S1, hTmp, List.replicate_succ]
    have hrec := ih (k + 1) (some true) S1 hS1_stk hS1_tmp
    have heq : Function.update (Function.update S1 cTmp []) cStk (List.replicate (w + (k + 1)) false) =
        Function.update (Function.update S cTmp []) cStk (List.replicate (w + 1 + k) false) := by
      rw [show w + (k + 1) = w + 1 + k by omega]
      funext j
      by_cases hj : j = cStk
      · subst hj; simp
      · by_cases hjt : j = cTmp
        · subst hjt; simp [hj]
        · simp [S1, hj, hjt]
    rw [heq] at hrec
    have hsteps : 1 + (2 * w + (k + 1) + 2) = 2 * (w + 1) + k + 2 := by omega
    simpa [hsteps] using h1.trans hrec

/-- Full `incCounter` theorem: if `n + 1 < 2^w`, increments `cStk` to `n + 1` and jumps to `lCont`;
if `n = 2^w - 1`, resets `cStk` to `0` and jumps to `lDone`. -/
theorem runs_incCounter_lt {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (cStk cTmp : K) (hne : cStk ≠ cTmp) (lCarry lRestore lReset lCont : Λ)
    (hCarry : m lCarry = incCarryStmt cStk cTmp lCarry lRestore lReset)
    (hRestore : m lRestore = transferStmt cTmp cStk lRestore lCont)
    (w n : ℕ) (hn : n + 1 < 2 ^ w) (v : Option Bool) (S : K → Bits)
    (hStk : S cStk = ctrBits w n) (hTmp : S cTmp = []) :
    ∃ steps, steps ≤ 2 * w + 3 ∧
      Runs m ⟨some lCarry, v, S⟩
        ⟨some lCont, none, Function.update S cStk (ctrBits w (n + 1))⟩ steps := by
  obtain ⟨steps, hle, hr⟩ := runs_incCarry_lt m cStk cTmp hne lCarry lRestore lReset lCont
    hCarry hRestore w n hn 0 v S hStk hTmp
  have heq : Function.update (Function.update S cTmp []) cStk (List.replicate 0 false ++ ctrBits w (n + 1)) =
      Function.update S cStk (ctrBits w (n + 1)) := by
    funext j; by_cases hj : j = cStk
    · subst hj; simp
    · by_cases hjt : j = cTmp
      · subst hjt; simp [hTmp, hj]
      · simp [hj, hjt]
  rw [heq] at hr
  exact ⟨steps, by omega, hr⟩

theorem runs_incCounter_max {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (cStk cTmp : K) (hne : cStk ≠ cTmp) (lCarry lRestore lReset lDone : Λ)
    (hCarry : m lCarry = incCarryStmt cStk cTmp lCarry lRestore lReset)
    (hReset : m lReset = transferStmt cTmp cStk lReset lDone)
    (w : ℕ) (v : Option Bool) (S : K → Bits)
    (hStk : S cStk = ctrBits w (2 ^ w - 1)) (hTmp : S cTmp = []) :
    Runs m ⟨some lCarry, v, S⟩
      ⟨some lDone, none, Function.update S cStk (ctrBits w 0)⟩ (2 * w + 2) := by
  rw [ctrBits_max] at hStk
  have hr := runs_incCarry_max m cStk cTmp hne lCarry lRestore lReset lDone hCarry hReset w 0 v S hStk hTmp
  have heq : Function.update (Function.update S cTmp []) cStk (List.replicate (w + 0) false) =
      Function.update S cStk (ctrBits w 0) := by
    rw [Nat.add_zero, ← ctrBits_zero]
    funext j; by_cases hj : j = cStk
    · subst hj; simp
    · by_cases hjt : j = cTmp
      · subst hjt; simp [hTmp, hj]
      · simp [hj, hjt]
  rw [heq] at hr
  simpa using hr

/-- Non-destructive test whether `cStk` is all `true` (`n = 2^w - 1`). -/
def isAllTrueStmt {K Λ : Type} (cStk cTmp : K) (lCheck lRestoreFalse lRestoreTrue : Λ) :
    Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  .pop cStk (fun _ a => a)
    (.branch Option.isSome
      (.branch (fun v => v.getD false)
        (.push cTmp (fun _ => true) (.goto (fun _ => lCheck)))
        (.push cStk (fun _ => false) (.goto (fun _ => lRestoreFalse))))
      (.goto (fun _ => lRestoreTrue)))

private theorem runs_isAllTrue_lt_aux {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (cStk cTmp : K) (hne : cStk ≠ cTmp) (lCheck lRestoreFalse lRestoreTrue lNotMax : Λ)
    (hCheck : m lCheck = isAllTrueStmt cStk cTmp lCheck lRestoreFalse lRestoreTrue)
    (hRestF : m lRestoreFalse = transferStmt cTmp cStk lRestoreFalse lNotMax)
    (w n : ℕ) (hn : n + 1 < 2 ^ w) (k : ℕ) (v : Option Bool) (S : K → Bits)
    (hStk : S cStk = ctrBits w n) (hTmp : S cTmp = List.replicate k true) :
    ∃ steps, steps ≤ 2 * w + k + 3 ∧
      Runs m ⟨some lCheck, v, S⟩
        ⟨some lNotMax, none,
          Function.update (Function.update S cTmp []) cStk (List.replicate k true ++ ctrBits w n)⟩
        steps := by
  induction w generalizing n k v S with
  | zero => omega
  | succ w ih =>
    rw [ctrBits_succ_width] at hStk
    by_cases hmod : n % 2 = 0
    · have hbit : (n % 2 == 1) = false := by simp [hmod]
      rw [hbit] at hStk
      let S1 := Function.update S cStk (false :: ctrBits w (n / 2))
      have h1 : Runs m ⟨some lCheck, v, S⟩ ⟨some lRestoreFalse, some false, S1⟩ 1 := by
        apply Runs.step
        simp only [step, hCheck, isAllTrueStmt, stepAux, hStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
          Function.update_self, Function.update_idem, S1]
      have h2 := runs_transfer m cTmp cStk hne.symm lRestoreFalse lNotMax hRestF (some false) S1
      have hS1_tmp : S1 cTmp = List.replicate k true := by simp [S1, hne.symm, hTmp]
      have hS1_stk : S1 cStk = false :: ctrBits w (n / 2) := by simp [S1]
      have heq : Function.update (Function.update S1 cTmp []) cStk ((S1 cTmp).reverse ++ S1 cStk) =
          Function.update (Function.update S cTmp []) cStk (List.replicate k true ++ ctrBits (w + 1) n) := by
        rw [hS1_tmp, hS1_stk, List.reverse_replicate, ctrBits_succ_width, hbit]
        funext j; by_cases hj : j = cStk
        · subst hj; simp
        · by_cases hjt : j = cTmp
          · subst hjt; simp [hj]
          · simp [S1, hj, hjt]
      rw [heq] at h2
      refine ⟨1 + ((S1 cTmp).length + 1), ?_, h1.trans h2⟩
      rw [hS1_tmp, List.length_replicate]; omega
    · have hmod1 : n % 2 = 1 := by omega
      have hbit : (n % 2 == 1) = true := by simp [hmod1]
      rw [hbit] at hStk
      let S1 := Function.update (Function.update S cStk (ctrBits w (n / 2))) cTmp (true :: S cTmp)
      have h1 : Runs m ⟨some lCheck, v, S⟩ ⟨some lCheck, some true, S1⟩ 1 := by
        apply Runs.step
        simp [step, hCheck, isAllTrueStmt, stepAux, hStk, hne.symm, S1]
      have hdiv_lt : n / 2 + 1 < 2 ^ w := by rw [pow_succ'] at hn; omega
      have hS1_stk : S1 cStk = ctrBits w (n / 2) := by simp [S1, hne]
      have hS1_tmp : S1 cTmp = List.replicate (k + 1) true := by simp [S1, hTmp, List.replicate_succ]
      obtain ⟨steps, hsteps, hrec⟩ := ih (n / 2) hdiv_lt (k + 1) (some true) S1 hS1_stk hS1_tmp
      have heq : Function.update (Function.update S1 cTmp []) cStk
            (List.replicate (k + 1) true ++ ctrBits w (n / 2)) =
          Function.update (Function.update S cTmp []) cStk
            (List.replicate k true ++ ctrBits (w + 1) n) := by
        rw [ctrBits_succ_width, hbit, List.replicate_succ', List.append_assoc, List.singleton_append]
        funext j; by_cases hj : j = cStk
        · subst hj; simp
        · by_cases hjt : j = cTmp
          · subst hjt; simp [hj]
          · simp [S1, hj, hjt]
      rw [heq] at hrec
      exact ⟨1 + steps, by omega, h1.trans hrec⟩

private theorem runs_isAllTrue_max_aux {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (cStk cTmp : K) (hne : cStk ≠ cTmp) (lCheck lRestoreFalse lRestoreTrue lMax : Λ)
    (hCheck : m lCheck = isAllTrueStmt cStk cTmp lCheck lRestoreFalse lRestoreTrue)
    (hRestT : m lRestoreTrue = transferStmt cTmp cStk lRestoreTrue lMax)
    (w k : ℕ) (v : Option Bool) (S : K → Bits)
    (hStk : S cStk = List.replicate w true) (hTmp : S cTmp = List.replicate k true) :
    Runs m ⟨some lCheck, v, S⟩
      ⟨some lMax, none,
        Function.update (Function.update S cTmp []) cStk (List.replicate (w + k) true)⟩
      (2 * w + k + 2) := by
  induction w generalizing k v S with
  | zero =>
    have h1 : Runs m ⟨some lCheck, v, S⟩ ⟨some lRestoreTrue, none, S⟩ 1 := by
      apply Runs.step
      simp only [step, hCheck, isAllTrueStmt, stepAux, hStk, List.replicate_zero, List.head?_nil,
        Option.isSome_none, Bool.cond_false, List.tail_nil]
      congr 2; funext j; by_cases hj : j = cStk
      · subst hj; simp [hStk]
      · simp [hj]
    have h2 := runs_transfer m cTmp cStk hne.symm lRestoreTrue lMax hRestT none S
    have heq : Function.update (Function.update S cTmp []) cStk ((S cTmp).reverse ++ S cStk) =
        Function.update (Function.update S cTmp []) cStk (List.replicate (0 + k) true) := by
      rw [hTmp, hStk, List.reverse_replicate]; simp
    rw [heq, hTmp, List.length_replicate] at h2
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans h2
  | succ w ih =>
    let S1 := Function.update (Function.update S cStk (List.replicate w true)) cTmp (true :: S cTmp)
    have h1 : Runs m ⟨some lCheck, v, S⟩ ⟨some lCheck, some true, S1⟩ 1 := by
      apply Runs.step
      simp [step, hCheck, isAllTrueStmt, stepAux, hStk, List.replicate_succ, hne.symm, S1]
    have hrec := ih (k + 1) (some true) S1 (by simp [S1, hne]) (by simp [S1, hTmp, List.replicate_succ])
    have heq : Function.update (Function.update S1 cTmp []) cStk (List.replicate (w + (k + 1)) true) =
        Function.update (Function.update S cTmp []) cStk (List.replicate (w + 1 + k) true) := by
      rw [show w + (k + 1) = w + 1 + k by omega]
      funext j; by_cases hj : j = cStk
      · subst hj; simp
      · by_cases hjt : j = cTmp
        · subst hjt; simp [hj]
        · simp [S1, hj, hjt]
    rw [heq] at hrec
    simpa [show 1 + (2 * w + (k + 1) + 2) = 2 * (w + 1) + k + 2 by omega] using h1.trans hrec

theorem runs_isAllTrue_lt {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (cStk cTmp : K) (hne : cStk ≠ cTmp) (lCheck lRestoreFalse lRestoreTrue lNotMax : Λ)
    (hCheck : m lCheck = isAllTrueStmt cStk cTmp lCheck lRestoreFalse lRestoreTrue)
    (hRestF : m lRestoreFalse = transferStmt cTmp cStk lRestoreFalse lNotMax)
    (w n : ℕ) (hn : n + 1 < 2 ^ w) (v : Option Bool) (S : K → Bits)
    (hStk : S cStk = ctrBits w n) (hTmp : S cTmp = []) :
    ∃ steps, steps ≤ 2 * w + 3 ∧ Runs m ⟨some lCheck, v, S⟩ ⟨some lNotMax, none, S⟩ steps := by
  obtain ⟨steps, hle, hr⟩ := runs_isAllTrue_lt_aux m cStk cTmp hne lCheck lRestoreFalse
    lRestoreTrue lNotMax hCheck hRestF w n hn 0 v S hStk hTmp
  have heq : Function.update (Function.update S cTmp []) cStk (List.replicate 0 true ++ ctrBits w n) = S := by
    funext j; by_cases hj : j = cStk
    · subst hj; simp [hStk]
    · by_cases hjt : j = cTmp
      · subst hjt; simp [hTmp, hj]
      · simp [hj, hjt]
  rw [heq] at hr
  exact ⟨steps, by omega, hr⟩

theorem runs_isAllTrue_max {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (cStk cTmp : K) (hne : cStk ≠ cTmp) (lCheck lRestoreFalse lRestoreTrue lMax : Λ)
    (hCheck : m lCheck = isAllTrueStmt cStk cTmp lCheck lRestoreFalse lRestoreTrue)
    (hRestT : m lRestoreTrue = transferStmt cTmp cStk lRestoreTrue lMax)
    (w : ℕ) (v : Option Bool) (S : K → Bits)
    (hStk : S cStk = ctrBits w (2 ^ w - 1)) (hTmp : S cTmp = []) :
    Runs m ⟨some lCheck, v, S⟩ ⟨some lMax, none, S⟩ (2 * w + 2) := by
  have hStk' : S cStk = List.replicate w true := by rw [hStk, ctrBits_max]
  have hr := runs_isAllTrue_max_aux m cStk cTmp hne lCheck lRestoreFalse lRestoreTrue lMax
    hCheck hRestT w 0 v S hStk' hTmp
  have heq : Function.update (Function.update S cTmp []) cStk (List.replicate (w + 0) true) = S := by
    funext j; by_cases hj : j = cStk
    · subst hj; simp [hStk']
    · by_cases hjt : j = cTmp
      · subst hjt; simp [hTmp, hj]
      · simp [hj, hjt]
  rw [heq] at hr
  simpa using hr

/-- Non-destructive carry loop emitting `toBitsMSB w (n + 1)` onto `cTmp` while backing up `cStk` onto `cAux`. -/
def succCarryStmt {K Λ : Type} (cStk cAux cTmp : K) (lCarry lCopy lRestore : Λ) :
    Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  .pop cStk (fun _ a => a)
    (.branch Option.isSome
      (.branch (fun v => v.getD false)
        (.push cAux (fun _ => true) (.push cTmp (fun _ => false) (.goto (fun _ => lCarry))))
        (.push cAux (fun _ => false) (.push cTmp (fun _ => true) (.goto (fun _ => lCopy)))))
      (.goto (fun _ => lRestore)))

private theorem runs_succCarry_aux {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (cStk cAux cTmp : K) (h1 : cStk ≠ cAux) (h2 : cStk ≠ cTmp) (h3 : cAux ≠ cTmp)
    (lCarry lCopy lRestore : Λ)
    (hCarry : m lCarry = succCarryStmt cStk cAux cTmp lCarry lCopy lRestore)
    (hCopy : m lCopy = dupStmt cStk cAux cTmp lCopy lRestore)
    (w n : ℕ) (hn : n + 1 < 2 ^ w) (v : Option Bool) (S : K → Bits)
    (hStk : S cStk = ctrBits w n) :
    ∃ steps, steps ≤ w + 2 ∧
      Runs m ⟨some lCarry, v, S⟩
        ⟨some lRestore, none,
          Function.update (Function.update (Function.update S cStk [])
            cAux (toBitsMSB w n ++ S cAux))
            cTmp (toBitsMSB w (n + 1) ++ S cTmp)⟩
        steps := by
  induction w generalizing n v S with
  | zero => omega
  | succ w ih =>
    rw [ctrBits_succ_width] at hStk
    by_cases hmod : n % 2 = 0
    · have hbit : (n % 2 == 1) = false := by simp [hmod]
      rw [hbit] at hStk
      let S1 := Function.update (Function.update (Function.update S cStk (ctrBits w (n / 2)))
        cAux (false :: S cAux)) cTmp (true :: S cTmp)
      have hs1 : Runs m ⟨some lCarry, v, S⟩ ⟨some lCopy, some false, S1⟩ 1 := by
        apply Runs.step
        simp [step, hCarry, succCarryStmt, stepAux, hStk, h1.symm, h2.symm, h3.symm, S1]
      have hs2 := runs_dup m cStk cAux cTmp h1 h2 h3 lCopy lRestore hCopy (some false) S1
      have hS1_stk : S1 cStk = ctrBits w (n / 2) := by simp [S1, h1, h2]
      have h1' : (n + 1) % 2 = 1 := by omega
      have h2' : (n + 1) / 2 = n / 2 := by omega
      have heq : Function.update (Function.update (Function.update S1 cStk [])
            cAux ((S1 cStk).reverse ++ S1 cAux)) cTmp ((S1 cStk).reverse ++ S1 cTmp) =
          Function.update (Function.update (Function.update S cStk [])
            cAux (toBitsMSB (w + 1) n ++ S cAux)) cTmp (toBitsMSB (w + 1) (n + 1) ++ S cTmp) := by
        rw [hS1_stk, ctrBits, List.reverse_reverse]
        funext j; by_cases hjt : j = cTmp
        · subst hjt; simp [S1, h2.symm, h3.symm, toBitsMSB, h1', h2', List.append_assoc]
        · by_cases hja : j = cAux
          · subst hja; simp [S1, h1.symm, hjt, toBitsMSB, hmod, List.append_assoc]
          · by_cases hjs : j = cStk
            · subst hjs; simp [S1, hja, hjt]
            · simp [S1, hjs, hja, hjt]
      rw [heq] at hs2
      refine ⟨1 + ((S1 cStk).length + 1), ?_, hs1.trans hs2⟩
      rw [hS1_stk, ctrBits_length]; omega
    · have hmod1 : n % 2 = 1 := by omega
      have hbit : (n % 2 == 1) = true := by simp [hmod1]
      rw [hbit] at hStk
      let S1 := Function.update (Function.update (Function.update S cStk (ctrBits w (n / 2)))
        cAux (true :: S cAux)) cTmp (false :: S cTmp)
      have hs1 : Runs m ⟨some lCarry, v, S⟩ ⟨some lCarry, some true, S1⟩ 1 := by
        apply Runs.step
        simp [step, hCarry, succCarryStmt, stepAux, hStk, h1.symm, h2.symm, h3.symm, S1]
      have hdiv_lt : n / 2 + 1 < 2 ^ w := by rw [pow_succ'] at hn; omega
      obtain ⟨steps, hle, hrec⟩ := ih (n / 2) hdiv_lt (some true) S1 (by simp [S1, h1, h2])
      have h1' : (n + 1) % 2 = 0 := by omega
      have h2' : (n + 1) / 2 = n / 2 + 1 := by omega
      have heq : Function.update (Function.update (Function.update S1 cStk [])
            cAux (toBitsMSB w (n / 2) ++ S1 cAux)) cTmp (toBitsMSB w (n / 2 + 1) ++ S1 cTmp) =
          Function.update (Function.update (Function.update S cStk [])
            cAux (toBitsMSB (w + 1) n ++ S cAux)) cTmp (toBitsMSB (w + 1) (n + 1) ++ S cTmp) := by
        funext j; by_cases hjt : j = cTmp
        · subst hjt; simp [S1, h2.symm, h3.symm, toBitsMSB, h1', h2', List.append_assoc]
        · by_cases hja : j = cAux
          · subst hja; simp [S1, h1.symm, hjt, toBitsMSB, hmod1, List.append_assoc]
          · by_cases hjs : j = cStk
            · subst hjs; simp [S1, hja, hjt]
            · simp [S1, hjs, hja, hjt]
      rw [heq] at hrec
      exact ⟨1 + steps, by omega, hs1.trans hrec⟩

/-- Non-destructive emission of `toBitsMSB w (n + 1)` onto `outRev` from `cStk = ctrBits w n`. -/
theorem runs_emitCounterSuccMSB {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (cStk cAux cTmp outRev : K)
    (h1 : cStk ≠ cAux) (h2 : cStk ≠ cTmp) (h3 : cAux ≠ cTmp)
    (h4 : cStk ≠ outRev) (h5 : cAux ≠ outRev) (h6 : cTmp ≠ outRev)
    (lCarry lCopy lRestore lEmit lNext : Λ)
    (hCarry : m lCarry = succCarryStmt cStk cAux cTmp lCarry lCopy lRestore)
    (hCopy : m lCopy = dupStmt cStk cAux cTmp lCopy lRestore)
    (hRestore : m lRestore = transferStmt cAux cStk lRestore lEmit)
    (hEmit : m lEmit = transferStmt cTmp outRev lEmit lNext)
    (w n : ℕ) (hn : n + 1 < 2 ^ w) (v : Option Bool) (S : K → Bits)
    (hStk : S cStk = ctrBits w n) (hAux : S cAux = []) (hTmp : S cTmp = []) :
    ∃ steps, steps ≤ 3 * w + 5 ∧
      Runs m ⟨some lCarry, v, S⟩
        ⟨some lNext, none, Function.update S outRev ((toBitsMSB w (n + 1)).reverse ++ S outRev)⟩
        steps := by
  obtain ⟨st1, hst1, hr1⟩ := runs_succCarry_aux m cStk cAux cTmp h1 h2 h3 lCarry lCopy lRestore
    hCarry hCopy w n hn v S hStk
  let S1 := Function.update (Function.update (Function.update S cStk [])
    cAux (toBitsMSB w n ++ S cAux)) cTmp (toBitsMSB w (n + 1) ++ S cTmp)
  have hr2 := runs_transfer m cAux cStk h1.symm lRestore lEmit hRestore none S1
  let S2 := Function.update (Function.update S1 cAux []) cStk ((S1 cAux).reverse ++ S1 cStk)
  have hr3 := runs_transfer m cTmp outRev h6 lEmit lNext hEmit none S2
  have hS1_aux : S1 cAux = toBitsMSB w n := by simp [S1, h3, hAux]
  have hS1_stk : S1 cStk = [] := by simp [S1, h1, h2]
  have hS2_tmp : S2 cTmp = toBitsMSB w (n + 1) := by simp [S2, S1, h2.symm, h3.symm, hTmp]
  have heq : Function.update (Function.update S2 cTmp []) outRev ((S2 cTmp).reverse ++ S2 outRev) =
      Function.update S outRev ((toBitsMSB w (n + 1)).reverse ++ S outRev) := by
    rw [hS2_tmp]
    funext j; by_cases hjo : j = outRev
    · subst hjo; simp [S2, S1, h4.symm, h5.symm, h6.symm]
    · by_cases hjt : j = cTmp
      · subst hjt; simp [hTmp, hjo]
      · by_cases hjs : j = cStk
        · subst hjs; simp [S2, hS1_aux, hS1_stk, hStk, ctrBits, hjo, hjt]
        · by_cases hja : j = cAux
          · subst hja; simp [S2, hAux, hjo, hjt, hjs]
          · simp [S2, S1, hjo, hjt, hjs, hja]
  rw [heq] at hr3
  refine ⟨st1 + ((S1 cAux).length + 1) + ((S2 cTmp).length + 1), ?_, (hr1.trans hr2).trans hr3⟩
  rw [hS1_aux, hS2_tmp, toBitsMSB_length, toBitsMSB_length]; omega

/-- `clog2` subroutine statements. -/
def clogCheckStmt {K Λ : Type} (u uNext : K) (lHalve lDone : Λ) :
    Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  .pop u (fun _ a => a)
    (.branch Option.isSome
      (.pop u (fun _ a => a)
        (.branch Option.isSome
          (.push uNext (fun _ => true) (.goto (fun _ => lHalve)))
          (.goto (fun _ => lDone))))
      (.goto (fun _ => lDone)))

def clogHalveStmt {K Λ : Type} (u uNext mStk : K) (lHalve lRestore : Λ) :
    Stmt (fun _ : K => Bool) Λ (Option Bool) :=
  .pop u (fun _ a => a)
    (.branch Option.isSome
      (.push uNext (fun _ => true)
        (.pop u (fun _ a => a) (.goto (fun _ => lHalve))))
      (.push mStk (fun _ => true) (.goto (fun _ => lRestore))))

private theorem runs_clogHalve {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (u uNext mStk : K) (h1 : u ≠ uNext) (h2 : u ≠ mStk) (h3 : uNext ≠ mStk)
    (lHalve lRestore : Λ)
    (hHalve : m lHalve = clogHalveStmt u uNext mStk lHalve lRestore)
    (n : ℕ) (v : Option Bool) (S : K → Bits) (hu : (S u).length = n) :
    ∃ steps, steps ≤ n + 1 ∧
      Runs m ⟨some lHalve, v, S⟩
        ⟨some lRestore, none,
          Function.update (Function.update (Function.update S u [])
            uNext (List.replicate ((n + 1) / 2) true ++ S uNext))
            mStk (true :: S mStk)⟩
        steps := by
  induction n using Nat.strong_induction_on generalizing v S with
  | ind n ih =>
    cases hSu : S u with
    | nil =>
      have hn0 : n = 0 := by rw [hSu] at hu; simpa using hu.symm
      subst hn0
      refine ⟨1, le_rfl, ?_⟩
      apply Runs.step
      simp only [step, hHalve, clogHalveStmt, stepAux, hSu, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, Nat.zero_add, Nat.div_eq_of_lt (by decide : 1 < 2),
        List.replicate_zero, List.nil_append]
      congr 2; funext j; by_cases hjm : j = mStk
      · subst hjm; simp [h2.symm, h3.symm]
      · by_cases hjn : j = uNext
        · subst hjn; simp [h1.symm, hjm]
        · by_cases hju : j = u
          · subst hju; simp [hSu, hjm, hjn]
          · simp [hju, hjn, hjm]
    | cons a rest =>
      cases rest with
      | nil =>
        have hn1 : n = 1 := by rw [hSu] at hu; simpa using hu.symm
        subst hn1
        let S1 := Function.update (Function.update S u []) uNext (true :: S uNext)
        have hs1 : Runs m ⟨some lHalve, v, S⟩ ⟨some lHalve, none, S1⟩ 1 := by
          apply Runs.step
          simp only [step, hHalve, clogHalveStmt, stepAux, hSu, List.head?_cons, List.tail_cons,
            Option.isSome_some, Bool.cond_true, Function.update_of_ne h1.symm,
            Function.update_of_ne h1, Function.update_self, List.head?_nil, List.tail_nil,
            Function.update_idem, S1]
          congr 2; funext j; by_cases hjn : j = uNext
          · subst hjn; simp [h1.symm]
          · by_cases hju : j = u
            · subst hju; simp [hjn]
            · simp [hju, hjn]
        obtain ⟨st, hst, hr⟩ := ih 0 (by omega) none S1 (by simp [S1, h1])
        have heq : Function.update (Function.update (Function.update S1 u [])
              uNext (List.replicate ((0 + 1) / 2) true ++ S1 uNext)) mStk (true :: S1 mStk) =
            Function.update (Function.update (Function.update S u [])
              uNext (List.replicate ((1 + 1) / 2) true ++ S uNext)) mStk (true :: S mStk) := by
          funext j; by_cases hjm : j = mStk
          · subst hjm; simp [S1, h2.symm, h3.symm]
          · by_cases hjn : j = uNext
            · subst hjn; simp [S1, hjm]
            · by_cases hju : j = u
              · subst hju; simp [S1, hjm, hjn]
              · simp [S1, hju, hjn, hjm]
        rw [heq] at hr
        exact ⟨1 + st, by omega, hs1.trans hr⟩
      | cons b rest' =>
        have hn2 : n = rest'.length + 2 := by rw [hSu] at hu; simpa using hu.symm
        let S1 := Function.update (Function.update S u rest') uNext (true :: S uNext)
        have hs1 : Runs m ⟨some lHalve, v, S⟩ ⟨some lHalve, some b, S1⟩ 1 := by
          apply Runs.step
          simp only [step, hHalve, clogHalveStmt, stepAux, hSu, List.head?_cons, List.tail_cons,
            Option.isSome_some, Bool.cond_true, Function.update_of_ne h1.symm,
            Function.update_of_ne h1, Function.update_self, Function.update_idem, S1]
          congr 2; funext j; by_cases hjn : j = uNext
          · subst hjn; simp [h1.symm]
          · by_cases hju : j = u
            · subst hju; simp [hjn]
            · simp [hju, hjn]
        obtain ⟨st, hst, hr⟩ := ih rest'.length (by omega) (some b) S1 (by simp [S1, h1])
        have hdiv : (n + 1) / 2 = (rest'.length + 1) / 2 + 1 := by omega
        have heq : Function.update (Function.update (Function.update S1 u [])
              uNext (List.replicate ((rest'.length + 1) / 2) true ++ S1 uNext)) mStk (true :: S1 mStk) =
            Function.update (Function.update (Function.update S u [])
              uNext (List.replicate ((n + 1) / 2) true ++ S uNext)) mStk (true :: S mStk) := by
          rw [hdiv, List.replicate_succ', List.append_assoc, List.singleton_append]
          funext j; by_cases hjm : j = mStk
          · subst hjm; simp [S1, h2.symm, h3.symm]
          · by_cases hjn : j = uNext
            · subst hjn; simp [S1, hjm]
            · by_cases hju : j = u
              · subst hju; simp [S1, hjm, hjn]
              · simp [S1, hju, hjn, hjm]
        rw [heq] at hr
        exact ⟨1 + st, by omega, hs1.trans hr⟩

theorem runs_clog2 {K Λ : Type} [DecidableEq K]
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool))
    (u uNext mStk : K) (h1 : u ≠ uNext) (h2 : u ≠ mStk) (h3 : uNext ≠ mStk)
    (lCheck lHalve lRestore lDone : Λ)
    (hCheck : m lCheck = clogCheckStmt u uNext lHalve lDone)
    (hHalve : m lHalve = clogHalveStmt u uNext mStk lHalve lRestore)
    (hRestore : m lRestore = transferStmt uNext u lRestore lCheck)
    (n : ℕ) (hn : 1 ≤ n) (v : Option Bool) (S : K → Bits)
    (hu : (S u).length = n) (huNext : S uNext = []) :
    ∃ steps, steps ≤ 6 * n ∧
      Runs m ⟨some lCheck, v, S⟩
        ⟨some lDone, none,
          Function.update (Function.update S u []) mStk (List.replicate (clog2 n) true ++ S mStk)⟩
        steps := by
  induction n using Nat.strong_induction_on generalizing v S with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      cases hSu : S u with
      | nil => rw [hSu] at hu; simp at hu
      | cons a rest =>
        have hrest : rest = [] := by
          rw [hSu, List.length_cons] at hu
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hrest
        refine ⟨1, by omega, ?_⟩
        apply Runs.step
        simp only [step, hCheck, clogCheckStmt, stepAux, hSu, List.head?_cons, List.tail_cons,
          Option.isSome_some, Bool.cond_true, Function.update_self, List.head?_nil,
          Option.isSome_none, Bool.cond_false, List.tail_nil, Function.update_idem,
          clog2_one, List.replicate_zero, List.nil_append]
        congr 2; funext j; by_cases hjm : j = mStk
        · subst hjm; simp [h2.symm]
        · simp [hjm]
    | n' + 2 =>
      cases hSu : S u with
      | nil => rw [hSu] at hu; simp at hu
      | cons a rest =>
        cases rest with
        | nil => rw [hSu] at hu; simp at hu
        | cons b rest' =>
          have hlen' : rest'.length = n' := by rw [hSu] at hu; simp at hu; omega
          let S1 := Function.update (Function.update S u rest') uNext [true]
          have hs1 : Runs m ⟨some lCheck, v, S⟩ ⟨some lHalve, some b, S1⟩ 1 := by
            apply Runs.step
            simp only [step, hCheck, clogCheckStmt, stepAux, hSu, List.head?_cons, List.tail_cons,
              Option.isSome_some, Bool.cond_true, Function.update_self, Function.update_idem,
              Function.update_of_ne h1.symm, huNext, S1]
          obtain ⟨st2, hst2, hs2⟩ := runs_clogHalve m u uNext mStk h1 h2 h3 lHalve lRestore
            hHalve n' (some b) S1 (by simp [S1, h1, hlen'])
          let S2 := Function.update (Function.update (Function.update S1 u [])
            uNext (List.replicate ((n' + 1) / 2) true ++ S1 uNext)) mStk (true :: S1 mStk)
          have hs3 := runs_transfer m uNext u h1.symm lRestore lCheck hRestore none S2
          let S3 := Function.update (Function.update S2 uNext []) u ((S2 uNext).reverse ++ S2 u)
          have hS2_uNext : S2 uNext = List.replicate ((n' + 3) / 2) true := by
            have hdiv : (n' + 3) / 2 = (n' + 1) / 2 + 1 := by omega
            simp only [S2, S1, Function.update_of_ne h3, Function.update_self, hdiv,
              List.replicate_succ']
          have hS2_u : S2 u = [] := by simp [S2, h1, h2]
          have hS3_u_len : (S3 u).length = (n' + 3) / 2 := by
            simp [S3, hS2_uNext, hS2_u]
          have hS3_uNext : S3 uNext = [] := by simp [S3, h1.symm]
          obtain ⟨st4, hst4, hs4⟩ := ih ((n' + 3) / 2) (by omega) (by omega) none S3 hS3_u_len hS3_uNext
          have heq : Function.update (Function.update S3 u []) mStk
                (List.replicate (clog2 ((n' + 3) / 2)) true ++ S3 mStk) =
              Function.update (Function.update S u []) mStk
                (List.replicate (clog2 (n' + 2)) true ++ S mStk) := by
            rw [clog2_add_two, List.replicate_succ', List.append_assoc, List.singleton_append]
            funext j; by_cases hjm : j = mStk
            · subst hjm; simp [S3, S2, S1, h2.symm, h3.symm]
            · by_cases hju : j = u
              · subst hju; simp [hjm]
              · by_cases hjn : j = uNext
                · subst hjn; simp [S3, hjm, hju, huNext]
                · simp [S3, S2, S1, hjm, hju, hjn]
          rw [heq] at hs4
          refine ⟨1 + st2 + ((S2 uNext).length + 1) + st4, ?_, ((hs1.trans hs2).trans hs3).trans hs4⟩
          rw [hS2_uNext, List.length_replicate]
          omega

end TransducerSubroutines

/-! ### Concrete Cook–Levin Transducer (`purePoly_cookLevinFn`) -/

section CookLevinTransducer

inductive CLStack
  | io | xCopy | xTmp | u | uNext | mStk | tStk | iStk | jStk | cTmp | cAux | outRev
  deriving DecidableEq, Fintype

inductive ListId
  | init0 | k0True1a | k0False1b | k0True1c | k0False1c
  | witness | k0None | otherInit | ctrlTrans | cellTrans | cellTop
  deriving DecidableEq, Fintype

inductive EmitSub
  | start | t1 | t2 | t3 | t4 | i1 | i2 | i3 | i4 | tag
  deriving DecidableEq, Fintype

inductive CLMainLabel
  | copyX | prepClog2 | clogCheck | clogHalve | clogRestore
  | initWidths | buildWidths
  | emitUnaryC | emitUnaryT1 | emitUnaryT2 | emitUnaryS1 | emitUnaryS2 | emitUnaryZero
  | phase1aLoop | phase1aInc | phase1aIncRest | phase1aIncReset
  | phase1bInc | phase1bIncRest | phase1bIncReset
  | phase1cLoop | phase1cInc | phase1cIncRest | phase1cIncReset
  | phase2Loop | phase2IncI | phase2IncIRest | phase2IncIReset
  | phase2IncJ | phase2IncJRest | phase2IncJReset | phase2ClearJ
  | phase3Loop | phase3IncI | phase3IncIRest | phase3IncIReset
  | phase4Loop | phase4IncI | phase4IncIRest | phase4IncIReset
  | phase5CheckT | phase5CheckTRestF | phase5CheckTRestT
  | phase5CheckI | phase5CheckIRestF | phase5CheckIRestT
  | phase5IncI | phase5IncIRest | phase5IncIReset
  | phase5ResetI | phase5ResetIRest | phase5ResetIReset
  | phase5IncT | phase5IncTRest | phase5IncTReset
  | cleanupT | cleanupI | emitOut | halt
  deriving DecidableEq, Fintype

noncomputable def templatesOf (spec : TableauSpec) : ListId → List ClauseTemplate
  | .init0 => spec.init0Templates
  | .k0True1a => spec.k0TrueTemplates
  | .k0False1b => spec.k0FalseTemplates
  | .k0True1c => spec.k0TrueTemplates
  | .k0False1c => spec.k0FalseTemplates
  | .witness => spec.witnessTemplates
  | .k0None => spec.k0NoneTemplates
  | .otherInit => spec.otherInitTemplates
  | .ctrlTrans => spec.ctrlTransTemplates
  | .cellTrans => spec.cellTransTemplates
  | .cellTop => spec.cellTopTemplates

def afterList : ListId → CLMainLabel
  | .init0 => .phase1aLoop
  | .k0True1a => .phase1aInc
  | .k0False1b => .phase1bInc
  | .k0True1c => .phase1cInc
  | .k0False1c => .phase1cInc
  | .witness => .phase2IncI
  | .k0None => .phase3IncI
  | .otherInit => .phase4IncI
  | .ctrlTrans => .phase5CheckI
  | .cellTrans => .phase5IncI
  | .cellTop => .phase5ResetI

abbrev CLLabel (spec : TableauSpec) :=
  CLMainLabel ⊕ (Σ lid : ListId, Fin (templatesOf spec lid).length × Fin 3 × EmitSub)

noncomputable def enterList (spec : TableauSpec) (lid : ListId) : CLLabel spec :=
  if h : 0 < (templatesOf spec lid).length then
    .inr ⟨lid, ⟨0, h⟩, ⟨0, by decide⟩, .start⟩
  else
    .inl (afterList lid)

def clauseLit (ct : ClauseTemplate) (p : Fin 3) : LitTemplate :=
  match p with
  | ⟨0, _⟩ => ct.1
  | ⟨1, _⟩ => ct.2.1
  | ⟨2, _⟩ => ct.2.2

noncomputable def nextAfterLit (spec : TableauSpec) (lid : ListId)
    (idx : Fin (templatesOf spec lid).length) (p : Fin 3) : CLLabel spec :=
  if hp : p.val + 1 < 3 then
    .inr ⟨lid, idx, ⟨p.val + 1, hp⟩, .start⟩
  else if hi : idx.val + 1 < (templatesOf spec lid).length then
    .inr ⟨lid, ⟨idx.val + 1, hi⟩, ⟨0, by decide⟩, .start⟩
  else
    .inl (afterList lid)

noncomputable def clProg (spec : TableauSpec) :
    CLLabel spec → Stmt (fun _ : CLStack => Bool) (CLLabel spec) (Option Bool)
  | .inl .copyX => dupStmt .io .xCopy .u (.inl .copyX) (.inl .prepClog2)
  | .inl .prepClog2 =>
    pushRep .u true 2 (.goto (fun _ => .inl .clogCheck))
  | .inl .clogCheck =>
    clogCheckStmt .u .uNext (.inl .clogHalve) (.inl .initWidths)
  | .inl .clogHalve =>
    clogHalveStmt .u .uNext .mStk (.inl .clogHalve) (.inl .clogRestore)
  | .inl .clogRestore =>
    transferStmt .uNext .u (.inl .clogRestore) (.inl .clogCheck)
  | .inl .initWidths =>
    pushRep .tStk false 2 (pushRep .iStk false 3 (.goto (fun _ => .inl .buildWidths)))
  | .inl .buildWidths =>
    .pop .mStk (fun _ a => a)
      (.branch Option.isSome
        (pushRep .jStk false spec.e
          (pushRep .tStk false spec.d
            (pushRep .iStk false spec.d (.goto (fun _ => .inl .buildWidths)))))
        (.goto (fun _ => .inl .emitUnaryC)))
  | .inl .emitUnaryC =>
    pushRep .outRev true spec.c_bits (.goto (fun _ => .inl .emitUnaryT1))
  | .inl .emitUnaryT1 =>
    transferStmt .tStk .cTmp (.inl .emitUnaryT1) (.inl .emitUnaryT2)
  | .inl .emitUnaryT2 =>
    emitConstBackStmt .cTmp .tStk .outRev true (.inl .emitUnaryT2) (.inl .emitUnaryS1)
  | .inl .emitUnaryS1 =>
    transferStmt .iStk .cTmp (.inl .emitUnaryS1) (.inl .emitUnaryS2)
  | .inl .emitUnaryS2 =>
    emitConstBackStmt .cTmp .iStk .outRev true (.inl .emitUnaryS2) (.inl .emitUnaryZero)
  | .inl .emitUnaryZero =>
    .push .outRev (fun _ => false) (.goto (fun _ => enterList spec .init0))
  | .inl .phase1aLoop =>
    .pop .xCopy (fun _ a => a)
      (.branch Option.isSome
        (.push .xTmp (fun v => v.getD false) (.goto (fun _ => enterList spec .k0True1a)))
        (.goto (fun _ => enterList spec .k0False1b)))
  | .inl .phase1aInc =>
    incCarryStmt .iStk .cTmp (.inl .phase1aInc) (.inl .phase1aIncRest) (.inl .phase1aIncReset)
  | .inl .phase1aIncRest =>
    transferStmt .cTmp .iStk (.inl .phase1aIncRest) (.inl .phase1aLoop)
  | .inl .phase1aIncReset =>
    transferStmt .cTmp .iStk (.inl .phase1aIncReset) (.inl .halt)
  | .inl .phase1bInc =>
    incCarryStmt .iStk .cTmp (.inl .phase1bInc) (.inl .phase1bIncRest) (.inl .phase1bIncReset)
  | .inl .phase1bIncRest =>
    transferStmt .cTmp .iStk (.inl .phase1bIncRest) (.inl .phase1cLoop)
  | .inl .phase1bIncReset =>
    transferStmt .cTmp .iStk (.inl .phase1bIncReset) (.inl .halt)
  | .inl .phase1cLoop =>
    .pop .xTmp (fun _ a => a)
      (.branch Option.isSome
        (.branch (fun v => v.getD false)
          (.goto (fun _ => enterList spec .k0True1c))
          (.goto (fun _ => enterList spec .k0False1c)))
        (.goto (fun _ => .inl .phase2Loop)))
  | .inl .phase1cInc =>
    incCarryStmt .iStk .cTmp (.inl .phase1cInc) (.inl .phase1cIncRest) (.inl .phase1cIncReset)
  | .inl .phase1cIncRest =>
    transferStmt .cTmp .iStk (.inl .phase1cIncRest) (.inl .phase1cLoop)
  | .inl .phase1cIncReset =>
    transferStmt .cTmp .iStk (.inl .phase1cIncReset) (.inl .halt)
  | .inl .phase2Loop =>
    .goto (fun _ => enterList spec .witness)
  | .inl .phase2IncI =>
    incCarryStmt .iStk .cTmp (.inl .phase2IncI) (.inl .phase2IncIRest) (.inl .phase2IncIReset)
  | .inl .phase2IncIRest =>
    transferStmt .cTmp .iStk (.inl .phase2IncIRest) (.inl .phase2IncJ)
  | .inl .phase2IncIReset =>
    transferStmt .cTmp .iStk (.inl .phase2IncIReset) (.inl .halt)
  | .inl .phase2IncJ =>
    incCarryStmt .jStk .cTmp (.inl .phase2IncJ) (.inl .phase2IncJRest) (.inl .phase2IncJReset)
  | .inl .phase2IncJRest =>
    transferStmt .cTmp .jStk (.inl .phase2IncJRest) (.inl .phase2Loop)
  | .inl .phase2IncJReset =>
    transferStmt .cTmp .jStk (.inl .phase2IncJReset) (.inl .phase2ClearJ)
  | .inl .phase2ClearJ =>
    clearStmt .jStk (.inl .phase2ClearJ) (.inl .phase3Loop)
  | .inl .phase3Loop =>
    .goto (fun _ => enterList spec .k0None)
  | .inl .phase3IncI =>
    incCarryStmt .iStk .cTmp (.inl .phase3IncI) (.inl .phase3IncIRest) (.inl .phase3IncIReset)
  | .inl .phase3IncIRest =>
    transferStmt .cTmp .iStk (.inl .phase3IncIRest) (.inl .phase3Loop)
  | .inl .phase3IncIReset =>
    transferStmt .cTmp .iStk (.inl .phase3IncIReset) (.inl .phase4Loop)
  | .inl .phase4Loop =>
    .goto (fun _ => enterList spec .otherInit)
  | .inl .phase4IncI =>
    incCarryStmt .iStk .cTmp (.inl .phase4IncI) (.inl .phase4IncIRest) (.inl .phase4IncIReset)
  | .inl .phase4IncIRest =>
    transferStmt .cTmp .iStk (.inl .phase4IncIRest) (.inl .phase4Loop)
  | .inl .phase4IncIReset =>
    transferStmt .cTmp .iStk (.inl .phase4IncIReset) (.inl .phase5CheckT)
  | .inl .phase5CheckT =>
    isAllTrueStmt .tStk .cTmp (.inl .phase5CheckT) (.inl .phase5CheckTRestF) (.inl .phase5CheckTRestT)
  | .inl .phase5CheckTRestF =>
    transferStmt .cTmp .tStk (.inl .phase5CheckTRestF) (enterList spec .ctrlTrans)
  | .inl .phase5CheckTRestT =>
    transferStmt .cTmp .tStk (.inl .phase5CheckTRestT) (.inl .cleanupT)
  | .inl .phase5CheckI =>
    isAllTrueStmt .iStk .cTmp (.inl .phase5CheckI) (.inl .phase5CheckIRestF) (.inl .phase5CheckIRestT)
  | .inl .phase5CheckIRestF =>
    transferStmt .cTmp .iStk (.inl .phase5CheckIRestF) (enterList spec .cellTrans)
  | .inl .phase5CheckIRestT =>
    transferStmt .cTmp .iStk (.inl .phase5CheckIRestT) (enterList spec .cellTop)
  | .inl .phase5IncI =>
    incCarryStmt .iStk .cTmp (.inl .phase5IncI) (.inl .phase5IncIRest) (.inl .phase5IncIReset)
  | .inl .phase5IncIRest =>
    transferStmt .cTmp .iStk (.inl .phase5IncIRest) (.inl .phase5CheckI)
  | .inl .phase5IncIReset =>
    transferStmt .cTmp .iStk (.inl .phase5IncIReset) (.inl .halt)
  | .inl .phase5ResetI =>
    incCarryStmt .iStk .cTmp (.inl .phase5ResetI) (.inl .phase5ResetIRest) (.inl .phase5ResetIReset)
  | .inl .phase5ResetIRest =>
    transferStmt .cTmp .iStk (.inl .phase5ResetIRest) (.inl .halt)
  | .inl .phase5ResetIReset =>
    transferStmt .cTmp .iStk (.inl .phase5ResetIReset) (.inl .phase5IncT)
  | .inl .phase5IncT =>
    incCarryStmt .tStk .cTmp (.inl .phase5IncT) (.inl .phase5IncTRest) (.inl .phase5IncTReset)
  | .inl .phase5IncTRest =>
    transferStmt .cTmp .tStk (.inl .phase5IncTRest) (.inl .phase5CheckT)
  | .inl .phase5IncTReset =>
    transferStmt .cTmp .tStk (.inl .phase5IncTReset) (.inl .halt)
  | .inl .cleanupT =>
    clearStmt .tStk (.inl .cleanupT) (.inl .cleanupI)
  | .inl .cleanupI =>
    clearStmt .iStk (.inl .cleanupI) (.inl .emitOut)
  | .inl .emitOut =>
    transferStmt .outRev .io (.inl .emitOut) (.inl .halt)
  | .inl .halt => .halt
  | .inr ⟨lid, idx, lpos, sub⟩ =>
    let lt := clauseLit ((templatesOf spec lid)[idx]) lpos
    let mk : EmitSub → CLLabel spec := fun s => .inr ⟨lid, idx, lpos, s⟩
    match sub with
    | .start => .push .outRev (fun _ => lt.sign) (.goto (fun _ => mk .t1))
    | .t1 =>
      match lt.tSlot with
      | .zero | .curT | .maxT => transferStmt .tStk .cTmp (mk .t1) (mk .t2)
      | .nextT => succCarryStmt .tStk .cAux .cTmp (mk .t1) (mk .t2) (mk .t3)
    | .t2 =>
      match lt.tSlot with
      | .zero => emitConstBackStmt .cTmp .tStk .outRev false (mk .t2) (mk .i1)
      | .curT => dupStmt .cTmp .tStk .outRev (mk .t2) (mk .i1)
      | .maxT => emitConstBackStmt .cTmp .tStk .outRev true (mk .t2) (mk .i1)
      | .nextT => dupStmt .tStk .cAux .cTmp (mk .t2) (mk .t3)
    | .t3 => transferStmt .cAux .tStk (mk .t3) (mk .t4)
    | .t4 => transferStmt .cTmp .outRev (mk .t4) (mk .i1)
    | .i1 =>
      match lt.iSlot with
      | .zero | .curI | .maxI => transferStmt .iStk .cTmp (mk .i1) (mk .i2)
      | .nextI => succCarryStmt .iStk .cAux .cTmp (mk .i1) (mk .i2) (mk .i3)
    | .i2 =>
      match lt.iSlot with
      | .zero => emitConstBackStmt .cTmp .iStk .outRev false (mk .i2) (mk .tag)
      | .curI => dupStmt .cTmp .iStk .outRev (mk .i2) (mk .tag)
      | .maxI => emitConstBackStmt .cTmp .iStk .outRev true (mk .i2) (mk .tag)
      | .nextI => dupStmt .iStk .cAux .cTmp (mk .i2) (mk .i3)
    | .i3 => transferStmt .cAux .iStk (mk .i3) (mk .i4)
    | .i4 => transferStmt .cTmp .outRev (mk .i4) (mk .tag)
    | .tag =>
      pushBitsStmt .outRev (toBitsMSB spec.c_bits lt.tag)
        (.load (fun _ => none) (.goto (fun _ => nextAfterLit spec lid idx lpos)))

/-- Validity condition for emitting a literal template at `(t, i)`. -/
def LitOk (b_t b_s c_bits t i : ℕ) (lt : LitTemplate) : Prop :=
  (lt.tSlot = .nextT → t + 1 < 2 ^ b_t) ∧
  (lt.iSlot = .nextI → i + 1 < 2 ^ b_s) ∧
  evalISlot b_s i lt.iSlot < 2 ^ b_s ∧
  lt.tag < 2 ^ c_bits

def ClauseOk (b_t b_s c_bits t i : ℕ) (ct : ClauseTemplate) : Prop :=
  LitOk b_t b_s c_bits t i ct.1 ∧
  LitOk b_t b_s c_bits t i ct.2.1 ∧
  LitOk b_t b_s c_bits t i ct.2.2

private theorem runs_emitLit (spec : TableauSpec) (lid : ListId)
    (idx : Fin (templatesOf spec lid).length) (lpos : Fin 3)
    (b_t b_s t i : ℕ) (ht : t < 2 ^ b_t) (hi : i < 2 ^ b_s)
    (hok : LitOk b_t b_s spec.c_bits t i (clauseLit ((templatesOf spec lid)[idx]) lpos))
    (v : Option Bool) (S : CLStack → Bits)
    (hT : S .tStk = ctrBits b_t t) (hI : S .iStk = ctrBits b_s i)
    (hTmp : S .cTmp = []) (hAux : S .cAux = []) :
    ∃ steps, steps ≤ 3 * (b_t + b_s) + 14 ∧
      Runs (clProg spec) ⟨some (.inr ⟨lid, idx, lpos, .start⟩), v, S⟩
        ⟨some (nextAfterLit spec lid idx lpos), none,
          Function.update S .outRev
            ((encodeLit3 (b_t + b_s + spec.c_bits)
              (evalLitTemplate b_t b_s spec.c_bits t i
                (clauseLit ((templatesOf spec lid)[idx]) lpos))).reverse ++ S .outRev)⟩
        steps := by
  set lt := clauseLit ((templatesOf spec lid)[idx]) lpos
  let mk : EmitSub → CLLabel spec := fun s => .inr ⟨lid, idx, lpos, s⟩
  -- Step 1: push sign
  let S1 := Function.update S .outRev (lt.sign :: S .outRev)
  have h1 : Runs (clProg spec) ⟨some (mk .start), v, S⟩ ⟨some (mk .t1), v, S1⟩ 1 := by
    apply Runs.step
    simp [step, clProg, stepAux, lt, mk, S1]
  -- Step 2: emit tSlot
  have hS1_t : S1 .tStk = ctrBits b_t t := by simp [S1, hT]
  have hS1_tmp : S1 .cTmp = [] := by simp [S1, hTmp]
  have hS1_aux : S1 .cAux = [] := by simp [S1, hAux]
  let S2 := Function.update S1 .outRev ((toBitsMSB b_t (evalTSlot b_t t lt.tSlot)).reverse ++ S1 .outRev)
  have h2 : ∃ st2, st2 ≤ 3 * b_t + 5 ∧
      Runs (clProg spec) ⟨some (mk .t1), v, S1⟩ ⟨some (mk .i1), none, S2⟩ st2 := by
    cases hts : lt.tSlot with
    | zero =>
      have hr1 := runs_transfer (clProg spec) .tStk .cTmp (by decide) (mk .t1) (mk .t2)
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).tSlot = .zero from hts]) v S1
      let S1a := Function.update (Function.update S1 .tStk []) .cTmp ((S1 .tStk).reverse ++ S1 .cTmp)
      have hr2 := runs_emitConstBack (clProg spec) .cTmp .tStk .outRev
        (by decide) (by decide) (by decide) false (mk .t2) (mk .i1)
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).tSlot = .zero from hts]) none S1a
      have hS1a_tmp : S1a .cTmp = toBitsMSB b_t t := by simp [S1a, hS1_t, hS1_tmp, ctrBits]
      have heq : Function.update (Function.update (Function.update S1a .cTmp [])
            .tStk ((S1a .cTmp).reverse ++ S1a .tStk))
            .outRev (List.replicate (S1a .cTmp).length false ++ S1a .outRev) = S2 := by
        rw [hS1a_tmp, toBitsMSB_length]
        funext k; cases k <;> simp [S2, S1a, hS1_t, hS1_tmp, hts, ctrBits, toBitsMSB_zero]
      rw [heq] at hr2
      refine ⟨(S1 .tStk).length + 1 + ((S1a .cTmp).length + 1), ?_, hr1.trans hr2⟩
      rw [hS1_t, hS1a_tmp, ctrBits_length, toBitsMSB_length]; omega
    | curT =>
      have hr1 := runs_transfer (clProg spec) .tStk .cTmp (by decide) (mk .t1) (mk .t2)
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).tSlot = .curT from hts]) v S1
      let S1a := Function.update (Function.update S1 .tStk []) .cTmp ((S1 .tStk).reverse ++ S1 .cTmp)
      have hr2 := runs_dup (clProg spec) .cTmp .tStk .outRev
        (by decide) (by decide) (by decide) (mk .t2) (mk .i1)
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).tSlot = .curT from hts]) none S1a
      have hS1a_tmp : S1a .cTmp = toBitsMSB b_t t := by simp [S1a, hS1_t, hS1_tmp, ctrBits]
      have heq : Function.update (Function.update (Function.update S1a .cTmp [])
            .tStk ((S1a .cTmp).reverse ++ S1a .tStk))
            .outRev ((S1a .cTmp).reverse ++ S1a .outRev) = S2 := by
        rw [hS1a_tmp]
        funext k; cases k <;> simp [S2, S1a, hS1_t, hS1_tmp, hts, ctrBits]
      rw [heq] at hr2
      refine ⟨(S1 .tStk).length + 1 + ((S1a .cTmp).length + 1), ?_, hr1.trans hr2⟩
      rw [hS1_t, hS1a_tmp, ctrBits_length, toBitsMSB_length]; omega
    | maxT =>
      have hr1 := runs_transfer (clProg spec) .tStk .cTmp (by decide) (mk .t1) (mk .t2)
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).tSlot = .maxT from hts]) v S1
      let S1a := Function.update (Function.update S1 .tStk []) .cTmp ((S1 .tStk).reverse ++ S1 .cTmp)
      have hr2 := runs_emitConstBack (clProg spec) .cTmp .tStk .outRev
        (by decide) (by decide) (by decide) true (mk .t2) (mk .i1)
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).tSlot = .maxT from hts]) none S1a
      have hS1a_tmp : S1a .cTmp = toBitsMSB b_t t := by simp [S1a, hS1_t, hS1_tmp, ctrBits]
      have heq : Function.update (Function.update (Function.update S1a .cTmp [])
            .tStk ((S1a .cTmp).reverse ++ S1a .tStk))
            .outRev (List.replicate (S1a .cTmp).length true ++ S1a .outRev) = S2 := by
        rw [hS1a_tmp, toBitsMSB_length]
        funext k; cases k <;> simp [S2, S1a, hS1_t, hS1_tmp, hts, ctrBits, toBitsMSB_max]
      rw [heq] at hr2
      refine ⟨(S1 .tStk).length + 1 + ((S1a .cTmp).length + 1), ?_, hr1.trans hr2⟩
      rw [hS1_t, hS1a_tmp, ctrBits_length, toBitsMSB_length]; omega
    | nextT =>
      have ht1 : t + 1 < 2 ^ b_t := hok.1 hts
      obtain ⟨st, hst, hr⟩ := runs_emitCounterSuccMSB (clProg spec) .tStk .cAux .cTmp .outRev
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (mk .t1) (mk .t2) (mk .t3) (mk .t4) (mk .i1)
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).tSlot = .nextT from hts])
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).tSlot = .nextT from hts])
        (by simp [clProg, mk]) (by simp [clProg, mk])
        b_t t ht1 v S1 hS1_t hS1_aux hS1_tmp
      exact ⟨st, hst, by simpa [S2, hts] using hr⟩
  obtain ⟨st2, hst2, hr2⟩ := h2
  -- Step 3: emit iSlot
  have hS2_i : S2 .iStk = ctrBits b_s i := by simp [S2, S1, hI]
  have hS2_tmp : S2 .cTmp = [] := by simp [S2, S1, hTmp]
  have hS2_aux : S2 .cAux = [] := by simp [S2, S1, hAux]
  let S3 := Function.update S2 .outRev ((toBitsMSB b_s (evalISlot b_s i lt.iSlot)).reverse ++ S2 .outRev)
  have h3 : ∃ st3, st3 ≤ 3 * b_s + 5 ∧
      Runs (clProg spec) ⟨some (mk .i1), none, S2⟩ ⟨some (mk .tag), none, S3⟩ st3 := by
    cases his : lt.iSlot with
    | zero =>
      have hr1 := runs_transfer (clProg spec) .iStk .cTmp (by decide) (mk .i1) (mk .i2)
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).iSlot = .zero from his]) none S2
      let S2a := Function.update (Function.update S2 .iStk []) .cTmp ((S2 .iStk).reverse ++ S2 .cTmp)
      have hr2' := runs_emitConstBack (clProg spec) .cTmp .iStk .outRev
        (by decide) (by decide) (by decide) false (mk .i2) (mk .tag)
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).iSlot = .zero from his]) none S2a
      have hS2a_tmp : S2a .cTmp = toBitsMSB b_s i := by simp [S2a, hS2_i, hS2_tmp, ctrBits]
      have heq : Function.update (Function.update (Function.update S2a .cTmp [])
            .iStk ((S2a .cTmp).reverse ++ S2a .iStk))
            .outRev (List.replicate (S2a .cTmp).length false ++ S2a .outRev) = S3 := by
        rw [hS2a_tmp, toBitsMSB_length]
        funext k; cases k <;> simp [S3, S2a, hS2_i, hS2_tmp, his, ctrBits, toBitsMSB_zero]
      rw [heq] at hr2'
      refine ⟨(S2 .iStk).length + 1 + ((S2a .cTmp).length + 1), ?_, hr1.trans hr2'⟩
      rw [hS2_i, hS2a_tmp, ctrBits_length, toBitsMSB_length]; omega
    | curI =>
      have hr1 := runs_transfer (clProg spec) .iStk .cTmp (by decide) (mk .i1) (mk .i2)
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).iSlot = .curI from his]) none S2
      let S2a := Function.update (Function.update S2 .iStk []) .cTmp ((S2 .iStk).reverse ++ S2 .cTmp)
      have hr2' := runs_dup (clProg spec) .cTmp .iStk .outRev
        (by decide) (by decide) (by decide) (mk .i2) (mk .tag)
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).iSlot = .curI from his]) none S2a
      have hS2a_tmp : S2a .cTmp = toBitsMSB b_s i := by simp [S2a, hS2_i, hS2_tmp, ctrBits]
      have heq : Function.update (Function.update (Function.update S2a .cTmp [])
            .iStk ((S2a .cTmp).reverse ++ S2a .iStk))
            .outRev ((S2a .cTmp).reverse ++ S2a .outRev) = S3 := by
        rw [hS2a_tmp]
        funext k; cases k <;> simp [S3, S2a, hS2_i, hS2_tmp, his, ctrBits]
      rw [heq] at hr2'
      refine ⟨(S2 .iStk).length + 1 + ((S2a .cTmp).length + 1), ?_, hr1.trans hr2'⟩
      rw [hS2_i, hS2a_tmp, ctrBits_length, toBitsMSB_length]; omega
    | maxI =>
      have hr1 := runs_transfer (clProg spec) .iStk .cTmp (by decide) (mk .i1) (mk .i2)
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).iSlot = .maxI from his]) none S2
      let S2a := Function.update (Function.update S2 .iStk []) .cTmp ((S2 .iStk).reverse ++ S2 .cTmp)
      have hr2' := runs_emitConstBack (clProg spec) .cTmp .iStk .outRev
        (by decide) (by decide) (by decide) true (mk .i2) (mk .tag)
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).iSlot = .maxI from his]) none S2a
      have hS2a_tmp : S2a .cTmp = toBitsMSB b_s i := by simp [S2a, hS2_i, hS2_tmp, ctrBits]
      have heq : Function.update (Function.update (Function.update S2a .cTmp [])
            .iStk ((S2a .cTmp).reverse ++ S2a .iStk))
            .outRev (List.replicate (S2a .cTmp).length true ++ S2a .outRev) = S3 := by
        rw [hS2a_tmp, toBitsMSB_length]
        funext k; cases k <;> simp [S3, S2a, hS2_i, hS2_tmp, his, ctrBits, toBitsMSB_max]
      rw [heq] at hr2'
      refine ⟨(S2 .iStk).length + 1 + ((S2a .cTmp).length + 1), ?_, hr1.trans hr2'⟩
      rw [hS2_i, hS2a_tmp, ctrBits_length, toBitsMSB_length]; omega
    | nextI =>
      have hi1 : i + 1 < 2 ^ b_s := hok.2.1 his
      obtain ⟨st, hst, hr⟩ := runs_emitCounterSuccMSB (clProg spec) .iStk .cAux .cTmp .outRev
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (mk .i1) (mk .i2) (mk .i3) (mk .i4) (mk .tag)
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).iSlot = .nextI from his])
        (by dsimp only [clProg, mk]; rw [show (clauseLit (templatesOf spec lid)[idx] lpos).iSlot = .nextI from his])
        (by simp [clProg, mk]) (by simp [clProg, mk])
        b_s i hi1 none S2 hS2_i hS2_aux hS2_tmp
      exact ⟨st, hst, by simpa [S3, his] using hr⟩
  obtain ⟨st3, hst3, hr3⟩ := h3
  -- Step 4: emit tag
  have h4 : Runs (clProg spec) ⟨some (mk .tag), none, S3⟩
      ⟨some (nextAfterLit spec lid idx lpos), none,
        Function.update S3 .outRev ((toBitsMSB spec.c_bits lt.tag).reverse ++ S3 .outRev)⟩ 1 := by
    apply Runs.step
    simp only [step, clProg, mk, lt, stepAux_pushBitsStmt, stepAux]
  have hfinal : Function.update S3 .outRev ((toBitsMSB spec.c_bits lt.tag).reverse ++ S3 .outRev) =
      Function.update S .outRev
        ((encodeLit3 (b_t + b_s + spec.c_bits)
          (evalLitTemplate b_t b_s spec.c_bits t i lt)).reverse ++ S .outRev) := by
    funext k; cases k <;> simp only [S3, S2, S1, Function.update_self, Function.update_of_ne,
      ne_eq, reduceCtorEq, not_false_eq_true]
    simp only [encodeLit3, evalLitTemplate, toBitsMSB_varIdx hok.2.2.1 hok.2.2.2,
      List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append]
  rw [hfinal] at h4
  exact ⟨1 + st2 + st3 + 1, by omega, ((h1.trans hr2).trans hr3).trans h4⟩

private theorem runs_emitListFrom (spec : TableauSpec) (lid : ListId)
    (b_t b_s t i : ℕ) (ht : t < 2 ^ b_t) (hi : i < 2 ^ b_s)
    (hok : ∀ ct ∈ templatesOf spec lid, ClauseOk b_t b_s spec.c_bits t i ct)
    (k : ℕ) (hk : k ≤ (templatesOf spec lid).length) (v : Option Bool) (S : CLStack → Bits)
    (hT : S .tStk = ctrBits b_t t) (hI : S .iStk = ctrBits b_s i)
    (hTmp : S .cTmp = []) (hAux : S .cAux = []) :
    let startLbl : CLLabel spec :=
      if h : k < (templatesOf spec lid).length then .inr ⟨lid, ⟨k, h⟩, ⟨0, by decide⟩, .start⟩
      else .inl (afterList lid)
    ∃ steps, steps ≤ ((templatesOf spec lid).length - k) * (9 * (b_t + b_s) + 42) ∧
      Runs (clProg spec) ⟨some startLbl, v, S⟩
        ⟨some (.inl (afterList lid)), if k = (templatesOf spec lid).length then v else none,
          Function.update S .outRev
            (((evalTemplateList b_t b_s spec.c_bits t i ((templatesOf spec lid).drop k)).map
              (encodeClause3 (b_t + b_s + spec.c_bits))).flatten.reverse ++ S .outRev)⟩
        steps := by
  generalize hrem : (templatesOf spec lid).length - k = rem
  induction rem generalizing k v S with
  | zero =>
    have hkeq : k = (templatesOf spec lid).length := by omega
    subst hkeq
    have hnot : ¬ (templatesOf spec lid).length < (templatesOf spec lid).length := Nat.lt_irrefl _
    simp only [hnot, ↓reduceDIte, ↓reduceIte, List.drop_length, evalTemplateList, List.map_nil,
      List.flatten_nil, List.reverse_nil, List.nil_append, Function.update_eq_self, Nat.zero_mul]
    exact ⟨0, le_rfl, Runs.refl _⟩
  | succ rem ih =>
    have hlt : k < (templatesOf spec lid).length := by omega
    set idx : Fin (templatesOf spec lid).length := ⟨k, hlt⟩
    set ct := (templatesOf spec lid)[idx]
    have hct_ok : ClauseOk b_t b_s spec.c_bits t i ct := hok ct (List.getElem_mem _)
    obtain ⟨st0, hst0, hr0⟩ := runs_emitLit spec lid idx ⟨0, by decide⟩ b_t b_s t i ht hi
      hct_ok.1 v S hT hI hTmp hAux
    let S1 := Function.update S .outRev
      ((encodeLit3 (b_t + b_s + spec.c_bits) (evalLitTemplate b_t b_s spec.c_bits t i ct.1)).reverse ++ S .outRev)
    have hnext0 : nextAfterLit spec lid idx ⟨0, by decide⟩ = .inr ⟨lid, idx, ⟨1, by decide⟩, .start⟩ := by
      simp [nextAfterLit]
    rw [hnext0] at hr0
    obtain ⟨st1, hst1, hr1⟩ := runs_emitLit spec lid idx ⟨1, by decide⟩ b_t b_s t i ht hi
      hct_ok.2.1 none S1 (by simp [S1, hT]) (by simp [S1, hI]) (by simp [S1, hTmp]) (by simp [S1, hAux])
    let S2 := Function.update S1 .outRev
      ((encodeLit3 (b_t + b_s + spec.c_bits) (evalLitTemplate b_t b_s spec.c_bits t i ct.2.1)).reverse ++ S1 .outRev)
    have hnext1 : nextAfterLit spec lid idx ⟨1, by decide⟩ = .inr ⟨lid, idx, ⟨2, by decide⟩, .start⟩ := by
      simp [nextAfterLit]
    rw [hnext1] at hr1
    obtain ⟨st2, hst2, hr2⟩ := runs_emitLit spec lid idx ⟨2, by decide⟩ b_t b_s t i ht hi
      hct_ok.2.2 none S2 (by simp [S2, S1, hT]) (by simp [S2, S1, hI])
      (by simp [S2, S1, hTmp]) (by simp [S2, S1, hAux])
    let S3 := Function.update S2 .outRev
      ((encodeLit3 (b_t + b_s + spec.c_bits) (evalLitTemplate b_t b_s spec.c_bits t i ct.2.2)).reverse ++ S2 .outRev)
    have hnext2 : nextAfterLit spec lid idx ⟨2, by decide⟩ =
        if h : k + 1 < (templatesOf spec lid).length then .inr ⟨lid, ⟨k + 1, h⟩, ⟨0, by decide⟩, .start⟩
        else .inl (afterList lid) := by
      simp [nextAfterLit, idx]
    rw [hnext2] at hr2
    obtain ⟨stRest, hstRest, hrRest⟩ := ih (k + 1) (by omega) none S3
      (by simp [S3, S2, S1, hT]) (by simp [S3, S2, S1, hI])
      (by simp [S3, S2, S1, hTmp]) (by simp [S3, S2, S1, hAux]) (by omega)
    have hne : k ≠ (templatesOf spec lid).length := by omega
    simp only [hlt, ↓reduceDIte, hne, ↓reduceIte]
    have hif_none : (if k + 1 = (templatesOf spec lid).length then (none : Option Bool) else none) = none := by
      split <;> rfl
    rw [hif_none] at hrRest
    have hS3_eq : Function.update S3 .outRev
          (((evalTemplateList b_t b_s spec.c_bits t i ((templatesOf spec lid).drop (k + 1))).map
            (encodeClause3 (b_t + b_s + spec.c_bits))).flatten.reverse ++ S3 .outRev) =
        Function.update S .outRev
          (((evalTemplateList b_t b_s spec.c_bits t i ((templatesOf spec lid).drop k)).map
            (encodeClause3 (b_t + b_s + spec.c_bits))).flatten.reverse ++ S .outRev) := by
      funext s; cases s <;> simp only [S3, S2, S1, Function.update_self, Function.update_of_ne,
        ne_eq, reduceCtorEq, not_false_eq_true]
      rw [List.drop_eq_getElem_cons hlt]
      simp only [evalTemplateList, List.map_cons, List.flatten_cons, List.reverse_append,
        encodeClause3, evalClauseTemplate, List.append_assoc, ct, idx, Fin.getElem_fin]
    rw [hS3_eq] at hrRest
    refine ⟨st0 + st1 + st2 + stRest, ?_, ((hr0.trans hr1).trans hr2).trans hrRest⟩
    calc st0 + st1 + st2 + stRest
        ≤ (3 * (b_t + b_s) + 14) + (3 * (b_t + b_s) + 14) + (3 * (b_t + b_s) + 14) +
          rem * (9 * (b_t + b_s) + 42) := by omega
      _ = (rem + 1) * (9 * (b_t + b_s) + 42) := by ring

private theorem runs_emitList (spec : TableauSpec) (lid : ListId)
    (b_t b_s t i : ℕ) (ht : t < 2 ^ b_t) (hi : i < 2 ^ b_s)
    (hok : ∀ ct ∈ templatesOf spec lid, ClauseOk b_t b_s spec.c_bits t i ct)
    (v : Option Bool) (S : CLStack → Bits)
    (hT : S .tStk = ctrBits b_t t) (hI : S .iStk = ctrBits b_s i)
    (hTmp : S .cTmp = []) (hAux : S .cAux = []) :
    ∃ steps v', steps ≤ (templatesOf spec lid).length * (9 * (b_t + b_s) + 42) ∧
      Runs (clProg spec) ⟨some (enterList spec lid), v, S⟩
        ⟨some (.inl (afterList lid)), v',
          Function.update S .outRev
            (((evalTemplateList b_t b_s spec.c_bits t i (templatesOf spec lid)).map
              (encodeClause3 (b_t + b_s + spec.c_bits))).flatten.reverse ++ S .outRev)⟩
        steps := by
  obtain ⟨steps, hle, hr⟩ := runs_emitListFrom spec lid b_t b_s t i ht hi hok 0 (Nat.zero_le _)
    v S hT hI hTmp hAux
  exact ⟨steps, _, by simpa using hle, by simpa [enterList] using hr⟩

/-- Helper checking `ClauseOk` for all 11 template lists. -/
private theorem templatesOf_ok (spec : TableauSpec) (lid : ListId) (b_t b_s t i : ℕ)
    (ht : t < 2 ^ b_t) (hi : i < 2 ^ b_s)
    (ht1 : (lid = .ctrlTrans ∨ lid = .cellTrans ∨ lid = .cellTop) → t + 1 < 2 ^ b_t)
    (hi1 : (lid = .witness ∨ lid = .cellTrans) → i + 1 < 2 ^ b_s) :
    ∀ ct ∈ templatesOf spec lid, ClauseOk b_t b_s spec.c_bits t i ct := by
  have hposS : 0 < 2 ^ b_s := Nat.two_pow_pos b_s
  have hLitNoNext : ∀ (s : Bool) (ts : TSlot) (is : ISlot) (tag : ℕ),
      (ts = .nextT → t + 1 < 2 ^ b_t) → (is = .nextI → i + 1 < 2 ^ b_s) → tag < 2 ^ spec.c_bits →
      LitOk b_t b_s spec.c_bits t i ⟨s, ts, is, tag⟩ := by
    intro s ts is tag hts his htag
    refine ⟨hts, his, ?_, htag⟩
    cases is with
    | zero => exact hposS
    | curI => exact hi
    | nextI => exact his rfl
    | maxI => simp [hposS]
  intro ct hct
  cases lid with
  | init0 =>
    simp only [templatesOf, TableauSpec.init0Templates, List.mem_cons, List.not_mem_nil, or_false] at hct
    rcases hct with rfl | rfl
    · refine ⟨hLitNoNext _ _ _ _ (by simp) (by simp) (spec.ctrlTag_lt _),
              hLitNoNext _ _ _ _ (by simp) (by simp) (spec.ctrlTag_lt _),
              hLitNoNext _ _ _ _ (by simp) (by simp) (spec.ctrlTag_lt _)⟩
    · refine ⟨hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _),
              hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _),
              hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _)⟩
  | k0True1a | k0True1c =>
    simp only [templatesOf, TableauSpec.k0TrueTemplates, List.mem_singleton] at hct; subst hct
    exact ⟨hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _),
           hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _),
           hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _)⟩
  | k0False1b | k0False1c =>
    simp only [templatesOf, TableauSpec.k0FalseTemplates, List.mem_singleton] at hct; subst hct
    exact ⟨hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _),
           hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _),
           hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _)⟩
  | witness =>
    have hi' := hi1 (Or.inl rfl)
    simp only [templatesOf, TableauSpec.witnessTemplates, List.mem_cons, List.not_mem_nil, or_false] at hct
    rcases hct with rfl | rfl
    · exact ⟨hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _),
             hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _),
             hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _)⟩
    · exact ⟨hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _),
             hLitNoNext _ _ _ _ (by simp) (fun _ => hi') (spec.cellTag_lt _ _),
             hLitNoNext _ _ _ _ (by simp) (fun _ => hi') (spec.cellTag_lt _ _)⟩
  | k0None =>
    simp only [templatesOf, TableauSpec.k0NoneTemplates, List.mem_singleton] at hct; subst hct
    exact ⟨hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _),
           hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _),
           hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _)⟩
  | otherInit =>
    simp only [templatesOf, TableauSpec.otherInitTemplates, List.mem_flatMap] at hct
    rcases hct with ⟨k, _, hct⟩
    split at hct
    · cases hct
    · simp only [List.mem_singleton] at hct; subst hct
      exact ⟨hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _),
             hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _),
             hLitNoNext _ _ _ _ (by simp) (by simp) (spec.cellTag_lt _ _)⟩
  | ctrlTrans =>
    have ht' := ht1 (Or.inl rfl)
    simp only [templatesOf, TableauSpec.ctrlTransTemplates, List.mem_flatMap] at hct
    rcases hct with ⟨⟨pc, v⟩, _, hct⟩
    cases pc with
    | none =>
      simp only [List.mem_singleton] at hct; subst hct
      exact ⟨hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _),
             hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _),
             hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _)⟩
    | some pc =>
      dsimp only at hct
      cases hop : microOpAt spec.tm pc with
      | push k f next =>
        rw [hop] at hct
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hct
        rcases hct with rfl | rfl
        · exact ⟨hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _),
                 hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _),
                 hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _)⟩
        · exact ⟨hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _),
                 hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.cellTag_lt _ _),
                 hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.cellTag_lt _ _)⟩
      | peek k f next =>
        rw [hop] at hct; simp only [List.mem_map] at hct
        rcases hct with ⟨a, _, rfl⟩
        exact ⟨hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _),
               hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.cellTag_lt _ _),
               hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _)⟩
      | pop k f next =>
        rw [hop] at hct; simp only [List.mem_append, List.mem_map, List.mem_singleton] at hct
        rcases hct with ⟨a, _, rfl⟩ | rfl
        · exact ⟨hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _),
                 hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.cellTag_lt _ _),
                 hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _)⟩
        · exact ⟨hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _),
                 hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.cellTag_lt _ _),
                 hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.cellTag_lt _ _)⟩
      | load _ _ | branch _ _ _ | goto _ | halt =>
        rw [hop] at hct; simp only [List.mem_singleton] at hct; subst hct
        exact ⟨hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _),
               hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _),
               hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _)⟩
  | cellTrans =>
    have ht' := ht1 (Or.inr (Or.inl rfl))
    have hi' := hi1 (Or.inr rfl)
    simp only [templatesOf, TableauSpec.cellTransTemplates, List.mem_flatMap, List.mem_map] at hct
    rcases hct with ⟨⟨pc, v⟩, _, k, _, a, _, rfl⟩
    unfold TableauSpec.cellTransOne
    cases pc with
    | none =>
      exact ⟨hLitNoNext _ _ _ _ (fun _ => ht') (fun _ => hi') (spec.ctrlTag_lt _),
             hLitNoNext _ _ _ _ (fun _ => ht') (fun _ => hi') (spec.cellTag_lt _ _),
             hLitNoNext _ _ _ _ (fun _ => ht') (fun _ => hi') (spec.cellTag_lt _ _)⟩
    | some pc =>
      dsimp only
      cases microOpAt spec.tm pc with
      | push k' _ _ | pop k' _ _ =>
        by_cases hk : k = k' <;> simp only [hk, ↓reduceIte] <;>
          exact ⟨hLitNoNext _ _ _ _ (fun _ => ht') (fun _ => hi') (spec.ctrlTag_lt _),
                 hLitNoNext _ _ _ _ (fun _ => ht') (fun _ => hi') (spec.cellTag_lt _ _),
                 hLitNoNext _ _ _ _ (fun _ => ht') (fun _ => hi') (spec.cellTag_lt _ _)⟩
      | _ =>
        exact ⟨hLitNoNext _ _ _ _ (fun _ => ht') (fun _ => hi') (spec.ctrlTag_lt _),
               hLitNoNext _ _ _ _ (fun _ => ht') (fun _ => hi') (spec.cellTag_lt _ _),
               hLitNoNext _ _ _ _ (fun _ => ht') (fun _ => hi') (spec.cellTag_lt _ _)⟩
  | cellTop =>
    have ht' := ht1 (Or.inr (Or.inr rfl))
    simp only [templatesOf, TableauSpec.cellTopTemplates, List.mem_flatMap] at hct
    rcases hct with ⟨q, _, k, _, hct⟩
    cases hmod : spec.modifiesStack q k with
    | true => simp [hmod] at hct
    | false =>
      simp only [hmod, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hct
      rcases hct with ⟨a, _, rfl⟩
      exact ⟨hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.ctrlTag_lt _),
             hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.cellTag_lt _ _),
             hLitNoNext _ _ _ _ (fun _ => ht') (by simp) (spec.cellTag_lt _ _)⟩

/-- Store constructor for the Cook–Levin transducer. -/
def clStore (io xCopy xTmp u uNext mStk tStk iStk jStk cTmp cAux outRev : Bits) : CLStack → Bits
  | .io => io
  | .xCopy => xCopy
  | .xTmp => xTmp
  | .u => u
  | .uNext => uNext
  | .mStk => mStk
  | .tStk => tStk
  | .iStk => iStk
  | .jStk => jStk
  | .cTmp => cTmp
  | .cAux => cAux
  | .outRev => outRev

def encFlat (b : ℕ) (φ : CNF3) : Bits :=
  (φ.map (encodeClause3 b)).flatten

private theorem encFlat_append (b : ℕ) (φ₁ φ₂ : CNF3) :
    encFlat b (φ₁ ++ φ₂) = encFlat b φ₁ ++ encFlat b φ₂ := by
  simp [encFlat]

private theorem encFlat_nil (b : ℕ) : encFlat b [] = [] := rfl

/-- Constant upper bound on the number of clauses in any template list of `spec`. -/
noncomputable def maxTplLen (spec : TableauSpec) : ℕ :=
  Finset.univ.sup (fun lid : ListId => (templatesOf spec lid).length) + 1

private theorem tplLen_le_max (spec : TableauSpec) (lid : ListId) :
    (templatesOf spec lid).length ≤ maxTplLen spec := by
  unfold maxTplLen
  have := Finset.le_sup (f := fun l : ListId => (templatesOf spec l).length) (Finset.mem_univ lid)
  omega

/-- Loop helper: Phase 1a (`xCopy` → `xTmp`, emitting `k0True` for `i = start .. start + |xCopy| - 1`). -/
private theorem runs_phase1a (spec : TableauSpec) (b_t b_s : ℕ) (hbt : 0 < 2 ^ b_t)
    (start : ℕ) (xCopy xTmp outRev : Bits) (hbound : start + xCopy.length < 2 ^ b_s)
    (v : Option Bool) :
    ∃ steps v', steps ≤ (xCopy.length + 1) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 2 * b_s + 5) ∧
      Runs (clProg spec)
        ⟨some (.inl .phase1aLoop), v,
          clStore [] xCopy xTmp [] [] [] (ctrBits b_t 0) (ctrBits b_s start) (ctrBits (spec.e * (b_t - 2) / spec.d) 0) [] [] outRev⟩
        ⟨some (enterList spec .k0False1b), v',
          clStore [] [] (xCopy.reverse ++ xTmp) [] [] [] (ctrBits b_t 0)
            (ctrBits b_s (start + xCopy.length)) (ctrBits (spec.e * (b_t - 2) / spec.d) 0) [] []
            ((encFlat (b_t + b_s + spec.c_bits)
              ((List.range xCopy.length).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits 0 (start + r) spec.k0TrueTemplates)).reverse ++ outRev)⟩
        steps := by
  -- Generalize jStk to an arbitrary `jBits` so we don't carry arithmetic on `jStk`
  suffices ∀ (jBits : Bits) (start : ℕ) (xCopy xTmp outRev : Bits) (v : Option Bool),
      start + xCopy.length < 2 ^ b_s →
      ∃ steps v', steps ≤ (xCopy.length + 1) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 2 * b_s + 5) ∧
        Runs (clProg spec)
          ⟨some (.inl .phase1aLoop), v,
            clStore [] xCopy xTmp [] [] [] (ctrBits b_t 0) (ctrBits b_s start) jBits [] [] outRev⟩
          ⟨some (enterList spec .k0False1b), v',
            clStore [] [] (xCopy.reverse ++ xTmp) [] [] [] (ctrBits b_t 0)
              (ctrBits b_s (start + xCopy.length)) jBits [] []
              ((encFlat (b_t + b_s + spec.c_bits)
                ((List.range xCopy.length).flatMap fun r =>
                  evalTemplateList b_t b_s spec.c_bits 0 (start + r) spec.k0TrueTemplates)).reverse ++ outRev)⟩
          steps from this _ start xCopy xTmp outRev v hbound
  intro jBits start xCopy
  induction xCopy generalizing start with
  | nil =>
    intro xTmp outRev v _
    refine ⟨1, none, by simp, ?_⟩
    apply Runs.step
    simp only [step, clProg, stepAux, clStore, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero,
      List.range_zero, List.flatMap_nil, encFlat_nil]
    congr 2; funext k; cases k <;> rfl
  | cons bit rest ih =>
    intro xTmp outRev v hbd
    let S1 := clStore [] rest (bit :: xTmp) [] [] [] (ctrBits b_t 0) (ctrBits b_s start) jBits [] [] outRev
    have h1 : Runs (clProg spec)
        ⟨some (.inl .phase1aLoop), v,
          clStore [] (bit :: rest) xTmp [] [] [] (ctrBits b_t 0) (ctrBits b_s start) jBits [] [] outRev⟩
        ⟨some (enterList spec .k0True1a), some bit, S1⟩ 1 := by
      apply Runs.step
      simp only [step, clProg, stepAux, clStore, List.head?_cons, List.tail_cons,
        Option.isSome_some, Option.getD_some, Bool.cond_true]
      congr 2; funext k; cases k <;> rfl
    have hst_lt : start < 2 ^ b_s := by simp at hbd; omega
    obtain ⟨stE, vE, hstE, hrE⟩ := runs_emitList spec .k0True1a b_t b_s 0 start hbt hst_lt
      (templatesOf_ok spec .k0True1a b_t b_s 0 start hbt hst_lt (by simp) (by simp))
      (some bit) S1 rfl rfl rfl rfl
    let out1 := (encFlat (b_t + b_s + spec.c_bits)
      (evalTemplateList b_t b_s spec.c_bits 0 start spec.k0TrueTemplates)).reverse ++ outRev
    have hS1' : Function.update S1 .outRev
        (((evalTemplateList b_t b_s spec.c_bits 0 start (templatesOf spec .k0True1a)).map
          (encodeClause3 (b_t + b_s + spec.c_bits))).flatten.reverse ++ S1 .outRev) =
        clStore [] rest (bit :: xTmp) [] [] [] (ctrBits b_t 0) (ctrBits b_s start) jBits [] [] out1 := by
      funext k; cases k <;> rfl
    rw [hS1'] at hrE
    have hst1_lt : start + 1 < 2 ^ b_s := by simp at hbd; omega
    obtain ⟨stI, hstI, hrI⟩ := runs_incCounter_lt (clProg spec) .iStk .cTmp (by decide)
      (.inl .phase1aInc) (.inl .phase1aIncRest) (.inl .phase1aIncReset) (.inl .phase1aLoop)
      rfl rfl b_s start hst1_lt vE
      (clStore [] rest (bit :: xTmp) [] [] [] (ctrBits b_t 0) (ctrBits b_s start) jBits [] [] out1)
      rfl rfl
    have hS2 : Function.update (clStore [] rest (bit :: xTmp) [] [] [] (ctrBits b_t 0)
        (ctrBits b_s start) jBits [] [] out1) .iStk (ctrBits b_s (start + 1)) =
        clStore [] rest (bit :: xTmp) [] [] [] (ctrBits b_t 0) (ctrBits b_s (start + 1)) jBits [] [] out1 := by
      funext k; cases k <;> rfl
    rw [hS2] at hrI
    obtain ⟨stR, vR, hstR, hrR⟩ := ih (start + 1) (bit :: xTmp) out1 none (by simp at hbd; omega)
    have hrange : (List.range (rest.length + 1)).flatMap
          (fun r => evalTemplateList b_t b_s spec.c_bits 0 (start + r) spec.k0TrueTemplates) =
        evalTemplateList b_t b_s spec.c_bits 0 start spec.k0TrueTemplates ++
        (List.range rest.length).flatMap
          (fun r => evalTemplateList b_t b_s spec.c_bits 0 (start + 1 + r) spec.k0TrueTemplates) := by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    have hfin : clStore [] [] (rest.reverse ++ bit :: xTmp) [] [] [] (ctrBits b_t 0)
          (ctrBits b_s (start + 1 + rest.length)) jBits [] []
          ((encFlat (b_t + b_s + spec.c_bits)
            ((List.range rest.length).flatMap fun r =>
              evalTemplateList b_t b_s spec.c_bits 0 (start + 1 + r) spec.k0TrueTemplates)).reverse ++ out1) =
        clStore [] [] ((bit :: rest).reverse ++ xTmp) [] [] [] (ctrBits b_t 0)
          (ctrBits b_s (start + (bit :: rest).length)) jBits [] []
          ((encFlat (b_t + b_s + spec.c_bits)
            ((List.range (bit :: rest).length).flatMap fun r =>
              evalTemplateList b_t b_s spec.c_bits 0 (start + r) spec.k0TrueTemplates)).reverse ++ outRev) := by
      congr 1 <;> try simp [List.reverse_cons, List.append_assoc]
      · congr 1; omega
      · simp only [List.length_cons, hrange, encFlat_append, List.reverse_append, List.append_assoc, out1]
    rw [hfin] at hrR
    have htpl := tplLen_le_max spec .k0True1a
    refine ⟨1 + stE + stI + stR, vR, ?_, ((h1.trans hrE).trans hrI).trans hrR⟩
    have hmul : (templatesOf spec .k0True1a).length * (9 * (b_t + b_s) + 42) ≤
        maxTplLen spec * (9 * (b_t + b_s) + 42) := Nat.mul_le_mul_right _ htpl
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hstR ⊢
    omega

/-- Loop helper: Phase 1c (`xTmp` → `emitBitsCNF`). -/
private theorem runs_phase1c (spec : TableauSpec) (b_t b_s : ℕ) (hbt : 0 < 2 ^ b_t)
    (jBits : Bits) (start : ℕ) (bs outRev : Bits) (hbound : start + bs.length < 2 ^ b_s)
    (v : Option Bool) :
    ∃ steps v', steps ≤ (bs.length + 1) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 2 * b_s + 5) ∧
      Runs (clProg spec)
        ⟨some (.inl .phase1cLoop), v,
          clStore [] [] bs [] [] [] (ctrBits b_t 0) (ctrBits b_s start) jBits [] [] outRev⟩
        ⟨some (.inl .phase2Loop), v',
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (start + bs.length)) jBits [] []
            ((encFlat (b_t + b_s + spec.c_bits) (spec.emitBitsCNF b_t b_s start bs)).reverse ++ outRev)⟩
        steps := by
  induction bs generalizing start outRev v with
  | nil =>
    refine ⟨1, none, by simp, ?_⟩
    apply Runs.step
    simp only [step, clProg, stepAux, clStore, List.head?_nil, List.tail_nil, Option.isSome_none,
      Bool.cond_false, List.length_nil, Nat.add_zero, TableauSpec.emitBitsCNF, encFlat_nil,
      List.reverse_nil, List.nil_append]
    congr 2; funext k; cases k <;> rfl
  | cons bit rest ih =>
    have hst_lt : start < 2 ^ b_s := by simp at hbound; omega
    have hst1_lt : start + 1 < 2 ^ b_s := by simp at hbound; omega
    let lid : ListId := if bit then .k0True1c else .k0False1c
    let S1 := clStore [] [] rest [] [] [] (ctrBits b_t 0) (ctrBits b_s start) jBits [] [] outRev
    have h1 : Runs (clProg spec)
        ⟨some (.inl .phase1cLoop), v,
          clStore [] [] (bit :: rest) [] [] [] (ctrBits b_t 0) (ctrBits b_s start) jBits [] [] outRev⟩
        ⟨some (enterList spec lid), some bit, S1⟩ 1 := by
      apply Runs.step
      cases bit <;>
        (simp only [step, clProg, stepAux, clStore, List.head?_cons, List.tail_cons,
          Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false, lid, ↓reduceIte,
          Bool.false_eq_true];
         congr 2; funext k; cases k <;> rfl)
    obtain ⟨stE, vE, hstE, hrE⟩ := runs_emitList spec lid b_t b_s 0 start hbt hst_lt
      (templatesOf_ok spec lid b_t b_s 0 start hbt hst_lt (by cases bit <;> simp [lid])
        (by cases bit <;> simp [lid]))
      (some bit) S1 rfl rfl rfl rfl
    have hTpls : templatesOf spec lid = if bit then spec.k0TrueTemplates else spec.k0FalseTemplates := by
      cases bit <;> rfl
    have hAfter : afterList lid = .phase1cInc := by cases bit <;> rfl
    rw [hAfter, hTpls] at hrE
    let out1 := (encFlat (b_t + b_s + spec.c_bits)
      (evalTemplateList b_t b_s spec.c_bits 0 start
        (if bit then spec.k0TrueTemplates else spec.k0FalseTemplates))).reverse ++ outRev
    have hS1' : Function.update S1 .outRev
        (((evalTemplateList b_t b_s spec.c_bits 0 start
          (if bit then spec.k0TrueTemplates else spec.k0FalseTemplates)).map
          (encodeClause3 (b_t + b_s + spec.c_bits))).flatten.reverse ++ S1 .outRev) =
        clStore [] [] rest [] [] [] (ctrBits b_t 0) (ctrBits b_s start) jBits [] [] out1 := by
      funext k; cases k <;> rfl
    rw [hS1'] at hrE
    obtain ⟨stI, hstI, hrI⟩ := runs_incCounter_lt (clProg spec) .iStk .cTmp (by decide)
      (.inl .phase1cInc) (.inl .phase1cIncRest) (.inl .phase1cIncReset) (.inl .phase1cLoop)
      rfl rfl b_s start hst1_lt vE
      (clStore [] [] rest [] [] [] (ctrBits b_t 0) (ctrBits b_s start) jBits [] [] out1)
      rfl rfl
    have hS2 : Function.update (clStore [] [] rest [] [] [] (ctrBits b_t 0)
        (ctrBits b_s start) jBits [] [] out1) .iStk (ctrBits b_s (start + 1)) =
        clStore [] [] rest [] [] [] (ctrBits b_t 0) (ctrBits b_s (start + 1)) jBits [] [] out1 := by
      funext k; cases k <;> rfl
    rw [hS2] at hrI
    obtain ⟨stR, vR, hstR, hrR⟩ := ih (start + 1) out1 (by simp at hbound; omega) none
    have hfin : clStore [] [] [] [] [] [] (ctrBits b_t 0)
          (ctrBits b_s (start + 1 + rest.length)) jBits [] []
          ((encFlat (b_t + b_s + spec.c_bits) (spec.emitBitsCNF b_t b_s (start + 1) rest)).reverse ++ out1) =
        clStore [] [] [] [] [] [] (ctrBits b_t 0)
          (ctrBits b_s (start + (bit :: rest).length)) jBits [] []
          ((encFlat (b_t + b_s + spec.c_bits) (spec.emitBitsCNF b_t b_s start (bit :: rest))).reverse ++ outRev) := by
      congr 1
      · congr 1; simp; omega
      · simp only [TableauSpec.emitBitsCNF, encFlat_append, List.reverse_append, List.append_assoc, out1]
    rw [hfin] at hrR
    have htpl := tplLen_le_max spec lid
    refine ⟨1 + stE + stI + stR, vR, ?_, ((h1.trans hrE).trans hrI).trans hrR⟩
    have hmul : (templatesOf spec lid).length * (9 * (b_t + b_s) + 42) ≤
        maxTplLen spec * (9 * (b_t + b_s) + 42) := Nat.mul_le_mul_right _ htpl
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hstR ⊢
    omega

/-- Loop helper: Phase 2 (witness region, `j = j0 .. 2^b_w - 1`). -/
private theorem runs_phase2 (spec : TableauSpec) (b_w b_t b_s : ℕ) (hbt : 0 < 2 ^ b_t)
    (Lp : ℕ) (hbound : Lp + 2 ^ b_w < 2 ^ b_s)
    (j0 : ℕ) (hj0 : j0 < 2 ^ b_w) (outRev : Bits) (v : Option Bool) :
    ∃ steps, steps ≤ (2 ^ b_w - j0) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 2 * b_s + 2 * b_w + 10) ∧
      Runs (clProg spec)
        ⟨some (.inl .phase2Loop), v,
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + j0)) (ctrBits b_w j0) [] [] outRev⟩
        ⟨some (.inl .phase2ClearJ), none,
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + 2 ^ b_w)) (ctrBits b_w 0) [] []
            ((encFlat (b_t + b_s + spec.c_bits)
              ((List.range (2 ^ b_w - j0)).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits 0 (Lp + j0 + r) spec.witnessTemplates)).reverse ++ outRev)⟩
        steps := by
  generalize hrem : 2 ^ b_w - j0 = rem
  induction rem generalizing j0 outRev v with
  | zero => omega
  | succ rem ih =>
    have hi_lt : Lp + j0 < 2 ^ b_s := by omega
    have hi1_lt : Lp + j0 + 1 < 2 ^ b_s := by omega
    have h1 : Runs (clProg spec)
        ⟨some (.inl .phase2Loop), v,
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + j0)) (ctrBits b_w j0) [] [] outRev⟩
        ⟨some (enterList spec .witness), v,
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + j0)) (ctrBits b_w j0) [] [] outRev⟩ 1 := by
      apply Runs.step; simp [step, clProg, stepAux]
    obtain ⟨stE, vE, hstE, hrE⟩ := runs_emitList spec .witness b_t b_s 0 (Lp + j0) hbt hi_lt
      (templatesOf_ok spec .witness b_t b_s 0 (Lp + j0) hbt hi_lt (by simp) (fun _ => hi1_lt))
      v (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + j0)) (ctrBits b_w j0) [] [] outRev)
      rfl rfl rfl rfl
    let out1 := (encFlat (b_t + b_s + spec.c_bits)
      (evalTemplateList b_t b_s spec.c_bits 0 (Lp + j0) spec.witnessTemplates)).reverse ++ outRev
    have hS1 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + j0))
        (ctrBits b_w j0) [] [] outRev) .outRev
        (((evalTemplateList b_t b_s spec.c_bits 0 (Lp + j0) (templatesOf spec .witness)).map
          (encodeClause3 (b_t + b_s + spec.c_bits))).flatten.reverse ++ outRev) =
        clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + j0)) (ctrBits b_w j0) [] [] out1 := by
      funext k; cases k <;> rfl
    simp only [clStore] at hrE
    rw [hS1] at hrE
    obtain ⟨stI, hstI, hrI⟩ := runs_incCounter_lt (clProg spec) .iStk .cTmp (by decide)
      (.inl .phase2IncI) (.inl .phase2IncIRest) (.inl .phase2IncIReset) (.inl .phase2IncJ)
      rfl rfl b_s (Lp + j0) hi1_lt vE
      (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + j0)) (ctrBits b_w j0) [] [] out1)
      rfl rfl
    have hS2 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + j0))
        (ctrBits b_w j0) [] [] out1) .iStk (ctrBits b_s (Lp + j0 + 1)) =
        clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + j0 + 1)) (ctrBits b_w j0) [] [] out1 := by
      funext k; cases k <;> rfl
    rw [hS2] at hrI
    have htpl := tplLen_le_max spec .witness
    have hmul : (templatesOf spec .witness).length * (9 * (b_t + b_s) + 42) ≤
        maxTplLen spec * (9 * (b_t + b_s) + 42) := Nat.mul_le_mul_right _ htpl
    cases rem with
    | zero =>
      have hjmax : j0 = 2 ^ b_w - 1 := by omega
      have hj1 : Lp + j0 + 1 = Lp + 2 ^ b_w := by omega
      have hrJ := runs_incCounter_max (clProg spec) .jStk .cTmp (by decide)
        (.inl .phase2IncJ) (.inl .phase2IncJRest) (.inl .phase2IncJReset) (.inl .phase2ClearJ)
        rfl rfl b_w none
        (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + j0 + 1)) (ctrBits b_w j0) [] [] out1)
        (by simp [clStore, hjmax]) rfl
      have hS3 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t 0)
          (ctrBits b_s (Lp + j0 + 1)) (ctrBits b_w j0) [] [] out1) .jStk (ctrBits b_w 0) =
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + 2 ^ b_w)) (ctrBits b_w 0) [] []
            ((encFlat (b_t + b_s + spec.c_bits)
              ((List.range 1).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits 0 (Lp + j0 + r) spec.witnessTemplates)).reverse ++ outRev) := by
        rw [hj1]; funext k; cases k <;> simp [clStore, out1, encFlat]
      rw [hS3] at hrJ
      exact ⟨1 + stE + stI + (2 * b_w + 2), by omega, ((h1.trans hrE).trans hrI).trans hrJ⟩
    | succ rem' =>
      have hj1_lt : j0 + 1 < 2 ^ b_w := by omega
      obtain ⟨stJ, hstJ, hrJ⟩ := runs_incCounter_lt (clProg spec) .jStk .cTmp (by decide)
        (.inl .phase2IncJ) (.inl .phase2IncJRest) (.inl .phase2IncJReset) (.inl .phase2Loop)
        rfl rfl b_w j0 hj1_lt none
        (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + j0 + 1)) (ctrBits b_w j0) [] [] out1)
        rfl rfl
      have hS3 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t 0)
          (ctrBits b_s (Lp + j0 + 1)) (ctrBits b_w j0) [] [] out1) .jStk (ctrBits b_w (j0 + 1)) =
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + (j0 + 1))) (ctrBits b_w (j0 + 1)) [] [] out1 := by
        rw [show Lp + j0 + 1 = Lp + (j0 + 1) by omega]; funext k; cases k <;> rfl
      rw [hS3] at hrJ
      obtain ⟨stR, hstR, hrR⟩ := ih (j0 + 1) hj1_lt out1 none (by omega)
      have hrange : (List.range (rem' + 2)).flatMap
            (fun r => evalTemplateList b_t b_s spec.c_bits 0 (Lp + j0 + r) spec.witnessTemplates) =
          evalTemplateList b_t b_s spec.c_bits 0 (Lp + j0) spec.witnessTemplates ++
          (List.range (rem' + 1)).flatMap
            (fun r => evalTemplateList b_t b_s spec.c_bits 0 (Lp + (j0 + 1) + r) spec.witnessTemplates) := by
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      have hfin : clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + 2 ^ b_w)) (ctrBits b_w 0) [] []
            ((encFlat (b_t + b_s + spec.c_bits)
              ((List.range (rem' + 1)).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits 0 (Lp + (j0 + 1) + r) spec.witnessTemplates)).reverse ++ out1) =
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + 2 ^ b_w)) (ctrBits b_w 0) [] []
            ((encFlat (b_t + b_s + spec.c_bits)
              ((List.range (rem' + 2)).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits 0 (Lp + j0 + r) spec.witnessTemplates)).reverse ++ outRev) := by
        congr 1
        simp only [hrange, encFlat_append, List.reverse_append, List.append_assoc, out1]
      rw [hfin] at hrR
      refine ⟨1 + stE + stI + stJ + stR, ?_, (((h1.trans hrE).trans hrI).trans hrJ).trans hrR⟩
      have : (rem' + 1 + 1) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 2 * b_s + 2 * b_w + 10) =
          (maxTplLen spec * (9 * (b_t + b_s) + 42) + 2 * b_s + 2 * b_w + 10) +
          (rem' + 1) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 2 * b_s + 2 * b_w + 10) := by ring
      omega

/-- Loop helper: Phase 3 (`i = i0 .. 2^b_s - 1`, emitting `k0None` and resetting `iStk` to `0`). -/
private theorem runs_phase3 (spec : TableauSpec) (b_t b_s : ℕ) (hbt : 0 < 2 ^ b_t)
    (i0 : ℕ) (hi0 : i0 < 2 ^ b_s) (outRev : Bits) (v : Option Bool) :
    ∃ steps, steps ≤ (2 ^ b_s - i0) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 2 * b_s + 5) ∧
      Runs (clProg spec)
        ⟨some (.inl .phase3Loop), v,
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] outRev⟩
        ⟨some (.inl .phase4Loop), none,
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) [] [] []
            ((encFlat (b_t + b_s + spec.c_bits)
              ((List.range (2 ^ b_s - i0)).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits 0 (i0 + r) spec.k0NoneTemplates)).reverse ++ outRev)⟩
        steps := by
  generalize hrem : 2 ^ b_s - i0 = rem
  induction rem generalizing i0 outRev v with
  | zero => omega
  | succ rem ih =>
    have h1 : Runs (clProg spec)
        ⟨some (.inl .phase3Loop), v,
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] outRev⟩
        ⟨some (enterList spec .k0None), v,
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] outRev⟩ 1 := by
      apply Runs.step; simp [step, clProg, stepAux]
    obtain ⟨stE, vE, hstE, hrE⟩ := runs_emitList spec .k0None b_t b_s 0 i0 hbt hi0
      (templatesOf_ok spec .k0None b_t b_s 0 i0 hbt hi0 (by simp) (by simp))
      v (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] outRev)
      rfl rfl rfl rfl
    let out1 := (encFlat (b_t + b_s + spec.c_bits)
      (evalTemplateList b_t b_s spec.c_bits 0 i0 spec.k0NoneTemplates)).reverse ++ outRev
    have hS1 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] outRev)
        .outRev (((evalTemplateList b_t b_s spec.c_bits 0 i0 (templatesOf spec .k0None)).map
          (encodeClause3 (b_t + b_s + spec.c_bits))).flatten.reverse ++ outRev) =
        clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] out1 := by
      funext k; cases k <;> rfl
    simp only [clStore] at hrE
    rw [hS1] at hrE
    have htpl := tplLen_le_max spec .k0None
    have hmul : (templatesOf spec .k0None).length * (9 * (b_t + b_s) + 42) ≤
        maxTplLen spec * (9 * (b_t + b_s) + 42) := Nat.mul_le_mul_right _ htpl
    cases rem with
    | zero =>
      have himax : i0 = 2 ^ b_s - 1 := by omega
      have hrI := runs_incCounter_max (clProg spec) .iStk .cTmp (by decide)
        (.inl .phase3IncI) (.inl .phase3IncIRest) (.inl .phase3IncIReset) (.inl .phase4Loop)
        rfl rfl b_s vE (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] out1)
        (by simp [clStore, himax]) rfl
      have hS2 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] out1)
          .iStk (ctrBits b_s 0) =
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) [] [] []
            ((encFlat (b_t + b_s + spec.c_bits)
              ((List.range 1).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits 0 (i0 + r) spec.k0NoneTemplates)).reverse ++ outRev) := by
        funext k; cases k <;> simp [clStore, out1, encFlat]
      rw [hS2] at hrI
      exact ⟨1 + stE + (2 * b_s + 2), by omega, (h1.trans hrE).trans hrI⟩
    | succ rem' =>
      have hi1_lt : i0 + 1 < 2 ^ b_s := by omega
      obtain ⟨stI, hstI, hrI⟩ := runs_incCounter_lt (clProg spec) .iStk .cTmp (by decide)
        (.inl .phase3IncI) (.inl .phase3IncIRest) (.inl .phase3IncIReset) (.inl .phase3Loop)
        rfl rfl b_s i0 hi1_lt vE (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] out1)
        rfl rfl
      have hS2 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] out1)
          .iStk (ctrBits b_s (i0 + 1)) =
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (i0 + 1)) [] [] [] out1 := by
        funext k; cases k <;> rfl
      rw [hS2] at hrI
      obtain ⟨stR, hstR, hrR⟩ := ih (i0 + 1) hi1_lt out1 none (by omega)
      have hrange : (List.range (rem' + 2)).flatMap
            (fun r => evalTemplateList b_t b_s spec.c_bits 0 (i0 + r) spec.k0NoneTemplates) =
          evalTemplateList b_t b_s spec.c_bits 0 i0 spec.k0NoneTemplates ++
          (List.range (rem' + 1)).flatMap
            (fun r => evalTemplateList b_t b_s spec.c_bits 0 (i0 + 1 + r) spec.k0NoneTemplates) := by
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      have hfin : clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) [] [] []
            ((encFlat (b_t + b_s + spec.c_bits)
              ((List.range (rem' + 1)).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits 0 (i0 + 1 + r) spec.k0NoneTemplates)).reverse ++ out1) =
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) [] [] []
            ((encFlat (b_t + b_s + spec.c_bits)
              ((List.range (rem' + 2)).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits 0 (i0 + r) spec.k0NoneTemplates)).reverse ++ outRev) := by
        congr 1; simp only [hrange, encFlat_append, List.reverse_append, List.append_assoc, out1]
      rw [hfin] at hrR
      refine ⟨1 + stE + stI + stR, ?_, ((h1.trans hrE).trans hrI).trans hrR⟩
      have : (rem' + 1 + 1) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 2 * b_s + 5) =
          (maxTplLen spec * (9 * (b_t + b_s) + 42) + 2 * b_s + 5) +
          (rem' + 1) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 2 * b_s + 5) := by ring
      omega

/-- Loop helper: Phase 4 (`i = i0 .. 2^b_s - 1`, emitting `otherInit` and resetting `iStk` to `0`). -/
private theorem runs_phase4 (spec : TableauSpec) (b_t b_s : ℕ) (hbt : 0 < 2 ^ b_t)
    (i0 : ℕ) (hi0 : i0 < 2 ^ b_s) (outRev : Bits) (v : Option Bool) :
    ∃ steps, steps ≤ (2 ^ b_s - i0) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 2 * b_s + 5) ∧
      Runs (clProg spec)
        ⟨some (.inl .phase4Loop), v,
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] outRev⟩
        ⟨some (.inl .phase5CheckT), none,
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) [] [] []
            ((encFlat (b_t + b_s + spec.c_bits)
              ((List.range (2 ^ b_s - i0)).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits 0 (i0 + r) spec.otherInitTemplates)).reverse ++ outRev)⟩
        steps := by
  generalize hrem : 2 ^ b_s - i0 = rem
  induction rem generalizing i0 outRev v with
  | zero => omega
  | succ rem ih =>
    have h1 : Runs (clProg spec)
        ⟨some (.inl .phase4Loop), v,
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] outRev⟩
        ⟨some (enterList spec .otherInit), v,
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] outRev⟩ 1 := by
      apply Runs.step; simp [step, clProg, stepAux]
    obtain ⟨stE, vE, hstE, hrE⟩ := runs_emitList spec .otherInit b_t b_s 0 i0 hbt hi0
      (templatesOf_ok spec .otherInit b_t b_s 0 i0 hbt hi0 (by simp) (by simp))
      v (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] outRev)
      rfl rfl rfl rfl
    let out1 := (encFlat (b_t + b_s + spec.c_bits)
      (evalTemplateList b_t b_s spec.c_bits 0 i0 spec.otherInitTemplates)).reverse ++ outRev
    have hS1 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] outRev)
        .outRev (((evalTemplateList b_t b_s spec.c_bits 0 i0 (templatesOf spec .otherInit)).map
          (encodeClause3 (b_t + b_s + spec.c_bits))).flatten.reverse ++ outRev) =
        clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] out1 := by
      funext k; cases k <;> rfl
    simp only [clStore] at hrE
    rw [hS1] at hrE
    have htpl := tplLen_le_max spec .otherInit
    have hmul : (templatesOf spec .otherInit).length * (9 * (b_t + b_s) + 42) ≤
        maxTplLen spec * (9 * (b_t + b_s) + 42) := Nat.mul_le_mul_right _ htpl
    cases rem with
    | zero =>
      have himax : i0 = 2 ^ b_s - 1 := by omega
      have hrI := runs_incCounter_max (clProg spec) .iStk .cTmp (by decide)
        (.inl .phase4IncI) (.inl .phase4IncIRest) (.inl .phase4IncIReset) (.inl .phase5CheckT)
        rfl rfl b_s vE (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] out1)
        (by simp [clStore, himax]) rfl
      have hS2 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] out1)
          .iStk (ctrBits b_s 0) =
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) [] [] []
            ((encFlat (b_t + b_s + spec.c_bits)
              ((List.range 1).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits 0 (i0 + r) spec.otherInitTemplates)).reverse ++ outRev) := by
        funext k; cases k <;> simp [clStore, out1, encFlat]
      rw [hS2] at hrI
      exact ⟨1 + stE + (2 * b_s + 2), by omega, (h1.trans hrE).trans hrI⟩
    | succ rem' =>
      have hi1_lt : i0 + 1 < 2 ^ b_s := by omega
      obtain ⟨stI, hstI, hrI⟩ := runs_incCounter_lt (clProg spec) .iStk .cTmp (by decide)
        (.inl .phase4IncI) (.inl .phase4IncIRest) (.inl .phase4IncIReset) (.inl .phase4Loop)
        rfl rfl b_s i0 hi1_lt vE (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] out1)
        rfl rfl
      have hS2 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s i0) [] [] [] out1)
          .iStk (ctrBits b_s (i0 + 1)) =
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (i0 + 1)) [] [] [] out1 := by
        funext k; cases k <;> rfl
      rw [hS2] at hrI
      obtain ⟨stR, hstR, hrR⟩ := ih (i0 + 1) hi1_lt out1 none (by omega)
      have hrange : (List.range (rem' + 2)).flatMap
            (fun r => evalTemplateList b_t b_s spec.c_bits 0 (i0 + r) spec.otherInitTemplates) =
          evalTemplateList b_t b_s spec.c_bits 0 i0 spec.otherInitTemplates ++
          (List.range (rem' + 1)).flatMap
            (fun r => evalTemplateList b_t b_s spec.c_bits 0 (i0 + 1 + r) spec.otherInitTemplates) := by
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      have hfin : clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) [] [] []
            ((encFlat (b_t + b_s + spec.c_bits)
              ((List.range (rem' + 1)).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits 0 (i0 + 1 + r) spec.otherInitTemplates)).reverse ++ out1) =
          clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) [] [] []
            ((encFlat (b_t + b_s + spec.c_bits)
              ((List.range (rem' + 2)).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits 0 (i0 + r) spec.otherInitTemplates)).reverse ++ outRev) := by
        congr 1; simp only [hrange, encFlat_append, List.reverse_append, List.append_assoc, out1]
      rw [hfin] at hrR
      refine ⟨1 + stE + stI + stR, ?_, ((h1.trans hrE).trans hrI).trans hrR⟩
      have : (rem' + 1 + 1) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 2 * b_s + 5) =
          (maxTplLen spec * (9 * (b_t + b_s) + 42) + 2 * b_s + 5) +
          (rem' + 1) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 2 * b_s + 5) := by ring
      omega

/-- Loop helper: Phase 5 inner loop (`i = i0 .. S - 1` emitting `cellTrans`, then at `i = S` emitting `cellTop` and resetting `i` to `0`). -/
private theorem runs_phase5I (spec : TableauSpec) (b_t b_s t : ℕ) (ht1 : t + 1 < 2 ^ b_t)
    (i0 : ℕ) (hi0 : i0 < 2 ^ b_s) (outRev : Bits) (v : Option Bool) :
    ∃ steps, steps ≤ (2 ^ b_s - i0) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 4 * b_s + 8) ∧
      Runs (clProg spec)
        ⟨some (.inl .phase5CheckI), v,
          clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s i0) [] [] [] outRev⟩
        ⟨some (.inl .phase5IncT), none,
          clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s 0) [] [] []
            ((encFlat (b_t + b_s + spec.c_bits)
              (((List.range (2 ^ b_s - 1 - i0)).flatMap fun r =>
                  evalTemplateList b_t b_s spec.c_bits t (i0 + r) spec.cellTransTemplates) ++
               evalTemplateList b_t b_s spec.c_bits t 0 spec.cellTopTemplates)).reverse ++ outRev)⟩
        steps := by
  generalize hrem : 2 ^ b_s - 1 - i0 = rem
  induction rem generalizing i0 outRev v with
  | zero =>
    have himax : i0 = 2 ^ b_s - 1 := by omega
    have hchk := runs_isAllTrue_max (clProg spec) .iStk .cTmp (by decide)
      (.inl .phase5CheckI) (.inl .phase5CheckIRestF) (.inl .phase5CheckIRestT) (enterList spec .cellTop)
      rfl rfl b_s v (clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s i0) [] [] [] outRev)
      (by simp [clStore, himax]) rfl
    obtain ⟨stE, vE, hstE, hrE⟩ := runs_emitList spec .cellTop b_t b_s t i0 (by omega) hi0
      (templatesOf_ok spec .cellTop b_t b_s t i0 (by omega) hi0 (fun _ => ht1) (by simp))
      none (clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s i0) [] [] [] outRev)
      rfl rfl rfl rfl
    have hTopIndep : evalTemplateList b_t b_s spec.c_bits t i0 spec.cellTopTemplates =
        evalTemplateList b_t b_s spec.c_bits t 0 spec.cellTopTemplates := by
      unfold evalTemplateList
      apply List.map_congr_left
      intro ct hct
      simp only [TableauSpec.cellTopTemplates, List.mem_flatMap] at hct
      rcases hct with ⟨q, _, k, _, hct⟩
      cases hmod : spec.modifiesStack q k with
      | true => simp [hmod] at hct
      | false =>
        simp only [hmod, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hct
        rcases hct with ⟨a, _, rfl⟩
        rfl
    let out1 := (encFlat (b_t + b_s + spec.c_bits)
      (evalTemplateList b_t b_s spec.c_bits t 0 spec.cellTopTemplates)).reverse ++ outRev
    have hS1 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s i0) [] [] [] outRev)
        .outRev (((evalTemplateList b_t b_s spec.c_bits t i0 (templatesOf spec .cellTop)).map
          (encodeClause3 (b_t + b_s + spec.c_bits))).flatten.reverse ++ outRev) =
        clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s i0) [] [] [] out1 := by
      funext k; cases k <;> simp [clStore, out1, templatesOf, hTopIndep, encFlat]
    simp only [clStore] at hrE
    rw [hS1] at hrE
    have hrReset := runs_incCounter_max (clProg spec) .iStk .cTmp (by decide)
      (.inl .phase5ResetI) (.inl .phase5ResetIRest) (.inl .phase5ResetIReset) (.inl .phase5IncT)
      rfl rfl b_s vE (clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s i0) [] [] [] out1)
      (by simp [clStore, himax]) rfl
    have hS2 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s i0) [] [] [] out1)
        .iStk (ctrBits b_s 0) =
        clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s 0) [] [] []
          ((encFlat (b_t + b_s + spec.c_bits)
            (((List.range 0).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits t (i0 + r) spec.cellTransTemplates) ++
             evalTemplateList b_t b_s spec.c_bits t 0 spec.cellTopTemplates)).reverse ++ outRev) := by
      funext k; cases k <;> simp [clStore, out1]
    rw [hS2] at hrReset
    have htpl := tplLen_le_max spec .cellTop
    have hmul : (templatesOf spec .cellTop).length * (9 * (b_t + b_s) + 42) ≤
        maxTplLen spec * (9 * (b_t + b_s) + 42) := Nat.mul_le_mul_right _ htpl
    have h1le : 1 ≤ 2 ^ b_s - i0 := by omega
    refine ⟨2 * b_s + 2 + stE + (2 * b_s + 2), ?_, (hchk.trans hrE).trans hrReset⟩
    have : 1 * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 4 * b_s + 8) ≤
        (2 ^ b_s - i0) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 4 * b_s + 8) :=
      Nat.mul_le_mul_right _ h1le
    omega
  | succ rem ih =>
    have hi1_lt : i0 + 1 < 2 ^ b_s := by omega
    obtain ⟨stC, hstC, hchk⟩ := runs_isAllTrue_lt (clProg spec) .iStk .cTmp (by decide)
      (.inl .phase5CheckI) (.inl .phase5CheckIRestF) (.inl .phase5CheckIRestT) (enterList spec .cellTrans)
      rfl rfl b_s i0 hi1_lt v (clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s i0) [] [] [] outRev)
      rfl rfl
    obtain ⟨stE, vE, hstE, hrE⟩ := runs_emitList spec .cellTrans b_t b_s t i0 (by omega) hi0
      (templatesOf_ok spec .cellTrans b_t b_s t i0 (by omega) hi0 (fun _ => ht1) (fun _ => hi1_lt))
      none (clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s i0) [] [] [] outRev)
      rfl rfl rfl rfl
    let out1 := (encFlat (b_t + b_s + spec.c_bits)
      (evalTemplateList b_t b_s spec.c_bits t i0 spec.cellTransTemplates)).reverse ++ outRev
    have hS1 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s i0) [] [] [] outRev)
        .outRev (((evalTemplateList b_t b_s spec.c_bits t i0 (templatesOf spec .cellTrans)).map
          (encodeClause3 (b_t + b_s + spec.c_bits))).flatten.reverse ++ outRev) =
        clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s i0) [] [] [] out1 := by
      funext k; cases k <;> rfl
    simp only [clStore] at hrE
    rw [hS1] at hrE
    obtain ⟨stI, hstI, hrI⟩ := runs_incCounter_lt (clProg spec) .iStk .cTmp (by decide)
      (.inl .phase5IncI) (.inl .phase5IncIRest) (.inl .phase5IncIReset) (.inl .phase5CheckI)
      rfl rfl b_s i0 hi1_lt vE (clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s i0) [] [] [] out1)
      rfl rfl
    have hS2 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s i0) [] [] [] out1)
        .iStk (ctrBits b_s (i0 + 1)) =
        clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s (i0 + 1)) [] [] [] out1 := by
      funext k; cases k <;> rfl
    rw [hS2] at hrI
    obtain ⟨stR, hstR, hrR⟩ := ih (i0 + 1) hi1_lt out1 none (by omega)
    have hrange : (List.range (rem + 1)).flatMap
          (fun r => evalTemplateList b_t b_s spec.c_bits t (i0 + r) spec.cellTransTemplates) =
        evalTemplateList b_t b_s spec.c_bits t i0 spec.cellTransTemplates ++
        (List.range rem).flatMap
          (fun r => evalTemplateList b_t b_s spec.c_bits t (i0 + 1 + r) spec.cellTransTemplates) := by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    have hfin : clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s 0) [] [] []
          ((encFlat (b_t + b_s + spec.c_bits)
            (((List.range rem).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits t (i0 + 1 + r) spec.cellTransTemplates) ++
             evalTemplateList b_t b_s spec.c_bits t 0 spec.cellTopTemplates)).reverse ++ out1) =
        clStore [] [] [] [] [] [] (ctrBits b_t t) (ctrBits b_s 0) [] [] []
          ((encFlat (b_t + b_s + spec.c_bits)
            (((List.range (rem + 1)).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits t (i0 + r) spec.cellTransTemplates) ++
             evalTemplateList b_t b_s spec.c_bits t 0 spec.cellTopTemplates)).reverse ++ outRev) := by
      congr 1
      simp only [hrange, List.append_assoc, encFlat_append, List.reverse_append, out1]
    rw [hfin] at hrR
    have htpl := tplLen_le_max spec .cellTrans
    have hmul : (templatesOf spec .cellTrans).length * (9 * (b_t + b_s) + 42) ≤
        maxTplLen spec * (9 * (b_t + b_s) + 42) := Nat.mul_le_mul_right _ htpl
    refine ⟨stC + stE + stI + stR, ?_, ((hchk.trans hrE).trans hrI).trans hrR⟩
    have hsub : 2 ^ b_s - i0 = (2 ^ b_s - (i0 + 1)) + 1 := by omega
    rw [hsub, Nat.add_mul, Nat.one_mul]
    omega

/-- Loop helper: Phase 5 outer loop (`t = t0 .. T - 1`). -/
private theorem runs_phase5T (spec : TableauSpec) (b_t b_s : ℕ) (hbs : 0 < 2 ^ b_s)
    (t0 : ℕ) (ht0 : t0 < 2 ^ b_t) (outRev : Bits) (v : Option Bool) :
    let B := (2 ^ b_s + 2) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 4 * b_s + 8) + 4 * b_t + 8
    ∃ steps, steps ≤ (2 ^ b_t - t0) * B ∧
      Runs (clProg spec)
        ⟨some (.inl .phase5CheckT), v,
          clStore [] [] [] [] [] [] (ctrBits b_t t0) (ctrBits b_s 0) [] [] [] outRev⟩
        ⟨some (.inl .cleanupT), none,
          clStore [] [] [] [] [] [] (ctrBits b_t (2 ^ b_t - 1)) (ctrBits b_s 0) [] [] []
            ((encFlat (b_t + b_s + spec.c_bits)
              ((List.range (2 ^ b_t - 1 - t0)).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits (t0 + r) 0 spec.ctrlTransTemplates ++
                ((List.range (2 ^ b_s - 1)).flatMap fun i =>
                  evalTemplateList b_t b_s spec.c_bits (t0 + r) i spec.cellTransTemplates) ++
                evalTemplateList b_t b_s spec.c_bits (t0 + r) 0 spec.cellTopTemplates)).reverse ++ outRev)⟩
        steps := by
  intro B
  generalize hrem : 2 ^ b_t - 1 - t0 = rem
  induction rem generalizing t0 outRev v with
  | zero =>
    have htmax : t0 = 2 ^ b_t - 1 := by omega
    have hchk := runs_isAllTrue_max (clProg spec) .tStk .cTmp (by decide)
      (.inl .phase5CheckT) (.inl .phase5CheckTRestF) (.inl .phase5CheckTRestT) (.inl .cleanupT)
      rfl rfl b_t v (clStore [] [] [] [] [] [] (ctrBits b_t t0) (ctrBits b_s 0) [] [] [] outRev)
      (by simp [clStore, htmax]) rfl
    have h1le : 1 ≤ 2 ^ b_t - t0 := by omega
    refine ⟨2 * b_t + 2, ?_, by simpa [htmax, encFlat] using hchk⟩
    have : 1 * B ≤ (2 ^ b_t - t0) * B := Nat.mul_le_mul_right _ h1le
    dsimp only [B] at this ⊢; omega
  | succ rem ih =>
    have ht1_lt : t0 + 1 < 2 ^ b_t := by omega
    obtain ⟨stC, hstC, hchk⟩ := runs_isAllTrue_lt (clProg spec) .tStk .cTmp (by decide)
      (.inl .phase5CheckT) (.inl .phase5CheckTRestF) (.inl .phase5CheckTRestT) (enterList spec .ctrlTrans)
      rfl rfl b_t t0 ht1_lt v (clStore [] [] [] [] [] [] (ctrBits b_t t0) (ctrBits b_s 0) [] [] [] outRev)
      rfl rfl
    obtain ⟨stE, vE, hstE, hrE⟩ := runs_emitList spec .ctrlTrans b_t b_s t0 0 ht0 hbs
      (templatesOf_ok spec .ctrlTrans b_t b_s t0 0 ht0 hbs (fun _ => ht1_lt) (by simp))
      none (clStore [] [] [] [] [] [] (ctrBits b_t t0) (ctrBits b_s 0) [] [] [] outRev)
      rfl rfl rfl rfl
    let out1 := (encFlat (b_t + b_s + spec.c_bits)
      (evalTemplateList b_t b_s spec.c_bits t0 0 spec.ctrlTransTemplates)).reverse ++ outRev
    have hS1 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t t0) (ctrBits b_s 0) [] [] [] outRev)
        .outRev (((evalTemplateList b_t b_s spec.c_bits t0 0 (templatesOf spec .ctrlTrans)).map
          (encodeClause3 (b_t + b_s + spec.c_bits))).flatten.reverse ++ outRev) =
        clStore [] [] [] [] [] [] (ctrBits b_t t0) (ctrBits b_s 0) [] [] [] out1 := by
      funext k; cases k <;> rfl
    simp only [clStore] at hrE
    rw [hS1] at hrE
    obtain ⟨stI, hstI, hrI⟩ := runs_phase5I spec b_t b_s t0 ht1_lt 0 hbs out1 vE
    let out2 := (encFlat (b_t + b_s + spec.c_bits)
      (evalTemplateList b_t b_s spec.c_bits t0 0 spec.ctrlTransTemplates ++
       ((List.range (2 ^ b_s - 1)).flatMap fun i =>
         evalTemplateList b_t b_s spec.c_bits t0 i spec.cellTransTemplates) ++
       evalTemplateList b_t b_s spec.c_bits t0 0 spec.cellTopTemplates)).reverse ++ outRev
    have hS2 : clStore [] [] [] [] [] [] (ctrBits b_t t0) (ctrBits b_s 0) [] [] []
          ((encFlat (b_t + b_s + spec.c_bits)
            (((List.range (2 ^ b_s - 1 - 0)).flatMap fun r =>
                evalTemplateList b_t b_s spec.c_bits t0 (0 + r) spec.cellTransTemplates) ++
             evalTemplateList b_t b_s spec.c_bits t0 0 spec.cellTopTemplates)).reverse ++ out1) =
        clStore [] [] [] [] [] [] (ctrBits b_t t0) (ctrBits b_s 0) [] [] [] out2 := by
      congr 1
      simp only [Nat.sub_zero, Nat.zero_add, encFlat_append, List.reverse_append,
        List.append_assoc, out1, out2]
    rw [hS2] at hrI
    obtain ⟨stT, hstT, hrT⟩ := runs_incCounter_lt (clProg spec) .tStk .cTmp (by decide)
      (.inl .phase5IncT) (.inl .phase5IncTRest) (.inl .phase5IncTReset) (.inl .phase5CheckT)
      rfl rfl b_t t0 ht1_lt none (clStore [] [] [] [] [] [] (ctrBits b_t t0) (ctrBits b_s 0) [] [] [] out2)
      rfl rfl
    have hS3 : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t t0) (ctrBits b_s 0) [] [] [] out2)
        .tStk (ctrBits b_t (t0 + 1)) =
        clStore [] [] [] [] [] [] (ctrBits b_t (t0 + 1)) (ctrBits b_s 0) [] [] [] out2 := by
      funext k; cases k <;> rfl
    rw [hS3] at hrT
    obtain ⟨stR, hstR, hrR⟩ := ih (t0 + 1) ht1_lt out2 none (by omega)
    have hrange : (List.range (rem + 1)).flatMap
          (fun r =>
            evalTemplateList b_t b_s spec.c_bits (t0 + r) 0 spec.ctrlTransTemplates ++
            ((List.range (2 ^ b_s - 1)).flatMap fun i =>
              evalTemplateList b_t b_s spec.c_bits (t0 + r) i spec.cellTransTemplates) ++
            evalTemplateList b_t b_s spec.c_bits (t0 + r) 0 spec.cellTopTemplates) =
        (evalTemplateList b_t b_s spec.c_bits t0 0 spec.ctrlTransTemplates ++
         ((List.range (2 ^ b_s - 1)).flatMap fun i =>
           evalTemplateList b_t b_s spec.c_bits t0 i spec.cellTransTemplates) ++
         evalTemplateList b_t b_s spec.c_bits t0 0 spec.cellTopTemplates) ++
        (List.range rem).flatMap
          (fun r =>
            evalTemplateList b_t b_s spec.c_bits (t0 + 1 + r) 0 spec.ctrlTransTemplates ++
            ((List.range (2 ^ b_s - 1)).flatMap fun i =>
              evalTemplateList b_t b_s spec.c_bits (t0 + 1 + r) i spec.cellTransTemplates) ++
            evalTemplateList b_t b_s spec.c_bits (t0 + 1 + r) 0 spec.cellTopTemplates) := by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    have hfin : clStore [] [] [] [] [] [] (ctrBits b_t (2 ^ b_t - 1)) (ctrBits b_s 0) [] [] []
          ((encFlat (b_t + b_s + spec.c_bits)
            ((List.range rem).flatMap fun r =>
              evalTemplateList b_t b_s spec.c_bits (t0 + 1 + r) 0 spec.ctrlTransTemplates ++
              ((List.range (2 ^ b_s - 1)).flatMap fun i =>
                evalTemplateList b_t b_s spec.c_bits (t0 + 1 + r) i spec.cellTransTemplates) ++
              evalTemplateList b_t b_s spec.c_bits (t0 + 1 + r) 0 spec.cellTopTemplates)).reverse ++ out2) =
        clStore [] [] [] [] [] [] (ctrBits b_t (2 ^ b_t - 1)) (ctrBits b_s 0) [] [] []
          ((encFlat (b_t + b_s + spec.c_bits)
            ((List.range (rem + 1)).flatMap fun r =>
              evalTemplateList b_t b_s spec.c_bits (t0 + r) 0 spec.ctrlTransTemplates ++
              ((List.range (2 ^ b_s - 1)).flatMap fun i =>
                evalTemplateList b_t b_s spec.c_bits (t0 + r) i spec.cellTransTemplates) ++
              evalTemplateList b_t b_s spec.c_bits (t0 + r) 0 spec.cellTopTemplates)).reverse ++ outRev) := by
      congr 1; rw [hrange]; simp only [encFlat_append, List.reverse_append, List.append_assoc, out2]
    rw [hfin] at hrR
    have htpl := tplLen_le_max spec .ctrlTrans
    have hmul : (templatesOf spec .ctrlTrans).length * (9 * (b_t + b_s) + 42) ≤
        maxTplLen spec * (9 * (b_t + b_s) + 42) := Nat.mul_le_mul_right _ htpl
    have hsub : 2 ^ b_t - t0 = (2 ^ b_t - (t0 + 1)) + 1 := by omega
    refine ⟨stC + stE + stI + stT + stR, ?_, (((hchk.trans hrE).trans hrI).trans hrT).trans hrR⟩
    rw [hsub, Nat.add_mul, Nat.one_mul]
    simp only [Nat.sub_zero] at hstI
    have hB : stC + stE + stI + stT ≤ B := by
      dsimp only [B]
      have h1 : (2 ^ b_s + 2) * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 4 * b_s + 8) =
          2 ^ b_s * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 4 * b_s + 8) +
          2 * (maxTplLen spec * (9 * (b_t + b_s) + 42) + 4 * b_s + 8) := by ring
      omega
    omega

/-- Loop helper: `buildWidths` pops `k` elements from `mStk`, pushing `e * k`, `d * k`, `d * k` `false`s. -/
private theorem runs_buildWidths (spec : TableauSpec) (xCopy : Bits) (k j0 t0 i0 : ℕ) (v : Option Bool) :
    Runs (clProg spec)
      ⟨some (.inl .buildWidths), v,
        clStore [] xCopy [] [] [] (List.replicate k true)
          (List.replicate t0 false) (List.replicate i0 false) (List.replicate j0 false) [] [] []⟩
      ⟨some (.inl .emitUnaryC), none,
        clStore [] xCopy [] [] [] []
          (List.replicate (spec.d * k + t0) false)
          (List.replicate (spec.d * k + i0) false)
          (List.replicate (spec.e * k + j0) false) [] [] []⟩
      (k + 1) := by
  induction k generalizing j0 t0 i0 v with
  | zero =>
    apply Runs.step
    simp only [step, clProg, stepAux, clStore, List.replicate_zero, List.head?_nil, List.tail_nil,
      Option.isSome_none, Bool.cond_false, Nat.mul_zero, Nat.zero_add]
    congr 2; funext s; cases s <;> rfl
  | succ k ih =>
    have h1 : Runs (clProg spec)
        ⟨some (.inl .buildWidths), v,
          clStore [] xCopy [] [] [] (List.replicate (k + 1) true)
            (List.replicate t0 false) (List.replicate i0 false) (List.replicate j0 false) [] [] []⟩
        ⟨some (.inl .buildWidths), some true,
          clStore [] xCopy [] [] [] (List.replicate k true)
            (List.replicate (spec.d + t0) false)
            (List.replicate (spec.d + i0) false)
            (List.replicate (spec.e + j0) false) [] [] []⟩ 1 := by
      apply Runs.step
      simp only [step, clProg, stepAux, clStore, List.replicate_succ, List.head?_cons,
        List.tail_cons, Option.isSome_some, Bool.cond_true, stepAux_pushRep]
      congr 2; funext s; cases s <;> simp [clStore]
    have hrec := ih (spec.e + j0) (spec.d + t0) (spec.d + i0) (some true)
    have hmulE : spec.e * k + (spec.e + j0) = spec.e * (k + 1) + j0 := by ring
    have hmulD1 : spec.d * k + (spec.d + t0) = spec.d * (k + 1) + t0 := by ring
    have hmulD2 : spec.d * k + (spec.d + i0) = spec.d * (k + 1) + i0 := by ring
    rw [hmulE, hmulD1, hmulD2] at hrec
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans hrec

/-- Main transducer theorem: `spec.cookLevinFn` is in `PurePoly`. -/
theorem purePoly_cookLevinFn (spec : TableauSpec) : PurePoly spec.cookLevinFn := by
  let M := maxTplLen spec
  let U_const : ℕ := M * (30 * spec.d + 10 * spec.c_bits + 200) + 200
  let C_poly : ℕ := 2 ^ (2 * spec.d + 14) * U_const
  let P : Polynomial ℕ := Polynomial.C C_poly * (Polynomial.X + Polynomial.C 2) ^ (2 * spec.d + 2)
  refine ⟨mkPurePolyComputer .io .io (.inl .copyX) (clProg spec) P (fun x => ?_)⟩
  let m := TableauSpec.mOf x
  let b_w := spec.bwOf x
  let b_t := spec.btOf x
  let b_s := spec.bsOf x
  let b := spec.bOf x
  let T := spec.TOf x
  let S := spec.SOf x
  let Lp := 2 * x.length + 1
  have hposT : 0 < 2 ^ b_t := Nat.two_pow_pos b_t
  have hposS : 0 < 2 ^ b_s := Nat.two_pow_pos b_s
  have hposW : 0 < 2 ^ b_w := Nat.two_pow_pos b_w
  have hLp_T : Lp + 2 ^ b_w < T := spec.lp_add_bw_lt_T x
  have hTS : 2 * T < S := spec.T_mul_two_lt_S x
  have hbt_eq : b_t = spec.d * m + 2 := rfl
  have hbs_eq : b_s = spec.d * m + 3 := rfl
  have hbw_eq : b_w = spec.e * m := rfl
  have hLp_eq : Lp = 2 * x.length + 1 := rfl
  have hT_eq : T + 1 = 2 ^ b_t := by change 2 ^ b_t - 1 + 1 = 2 ^ b_t; omega
  have hS_eq : S + 1 = 2 ^ b_s := by change 2 ^ b_s - 1 + 1 = 2 ^ b_s; omega
  have hTlt : T < 2 ^ b_t := by omega
  have hSlt : S < 2 ^ b_s := by omega
  -- Initial store
  have hS0 : Function.update (fun _ : CLStack => []) .io x =
      clStore x [] [] [] [] [] [] [] [] [] [] [] := by
    funext k; cases k <;> rfl
  rw [hS0]
  -- 1. copyX
  have hCopy := runs_dup (clProg spec) .io .xCopy .u (by decide) (by decide) (by decide)
    (.inl .copyX) (.inl .prepClog2) rfl none (clStore x [] [] [] [] [] [] [] [] [] [] [])
  simp only [clStore] at hCopy
  have hSCopy : Function.update (Function.update (Function.update
      (clStore x [] [] [] [] [] [] [] [] [] [] []) .io []) .xCopy (x.reverse ++ [])) .u (x.reverse ++ []) =
      clStore [] x.reverse [] x.reverse [] [] [] [] [] [] [] [] := by
    funext k; cases k <;> simp [clStore]
  rw [hSCopy] at hCopy
  -- 2. prepClog2
  have hPrep : Runs (clProg spec)
      ⟨some (.inl .prepClog2), none, clStore [] x.reverse [] x.reverse [] [] [] [] [] [] [] []⟩
      ⟨some (.inl .clogCheck), none, clStore [] x.reverse [] (true :: true :: x.reverse) [] [] [] [] [] [] [] []⟩ 1 := by
    apply Runs.step
    simp only [step, clProg, stepAux, stepAux_pushRep]
    congr 2; funext k; cases k <;> simp [clStore]
  -- 3. clog2
  obtain ⟨stClog, hstClog, hClog⟩ := runs_clog2 (clProg spec) .u .uNext .mStk
    (by decide) (by decide) (by decide)
    (.inl .clogCheck) (.inl .clogHalve) (.inl .clogRestore) (.inl .initWidths)
    rfl rfl rfl (x.length + 2) (by omega) none
    (clStore [] x.reverse [] (true :: true :: x.reverse) [] [] [] [] [] [] [] [])
    (by simp [clStore]) rfl
  simp only [clStore] at hClog
  have hSClog : Function.update (Function.update
      (clStore [] x.reverse [] (true :: true :: x.reverse) [] [] [] [] [] [] [] []) .u [])
      .mStk (List.replicate (clog2 (x.length + 2)) true ++ []) =
      clStore [] x.reverse [] [] [] (List.replicate m true) [] [] [] [] [] [] := by
    funext k; cases k <;> simp [clStore, m, TableauSpec.mOf]
  rw [hSClog] at hClog
  -- 4. initWidths + buildWidths
  have hInitW : Runs (clProg spec)
      ⟨some (.inl .initWidths), none, clStore [] x.reverse [] [] [] (List.replicate m true) [] [] [] [] [] []⟩
      ⟨some (.inl .buildWidths), none,
        clStore [] x.reverse [] [] [] (List.replicate m true)
          (List.replicate 2 false) (List.replicate 3 false) (List.replicate 0 false) [] [] []⟩ 1 := by
    apply Runs.step
    simp only [step, clProg, stepAux, stepAux_pushRep]
    congr 2; funext k; cases k <;> simp [clStore]
  have hBuildW := runs_buildWidths spec x.reverse m 0 2 3 none
  have hSBuildW : clStore [] x.reverse [] [] [] []
        (List.replicate (spec.d * m + 2) false)
        (List.replicate (spec.d * m + 3) false)
        (List.replicate (spec.e * m + 0) false) [] [] [] =
      clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) (ctrBits b_w 0) [] [] [] := by
    simp [m, b_t, b_s, b_w, TableauSpec.btOf, TableauSpec.bsOf, TableauSpec.bwOf, ctrBits_zero]
  rw [hSBuildW] at hBuildW
  -- 5. emitUnary b
  have hUnC : Runs (clProg spec)
      ⟨some (.inl .emitUnaryC), none,
        clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) (ctrBits b_w 0) [] [] []⟩
      ⟨some (.inl .emitUnaryT1), none,
        clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) (ctrBits b_w 0) [] []
          (List.replicate spec.c_bits true)⟩ 1 := by
    apply Runs.step
    simp only [step, clProg, stepAux, stepAux_pushRep]
    congr 2; funext k; cases k <;> simp [clStore]
  have hUnT1 := runs_transfer (clProg spec) .tStk .cTmp (by decide)
    (.inl .emitUnaryT1) (.inl .emitUnaryT2) rfl none
    (clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) (ctrBits b_w 0) [] []
      (List.replicate spec.c_bits true))
  simp only [clStore] at hUnT1
  have hSUnT1 : Function.update (Function.update
      (clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) (ctrBits b_w 0) [] []
        (List.replicate spec.c_bits true)) .tStk []) .cTmp ((ctrBits b_t 0).reverse ++ []) =
      clStore [] x.reverse [] [] [] [] [] (ctrBits b_s 0) (ctrBits b_w 0)
        (ctrBits b_t 0).reverse [] (List.replicate spec.c_bits true) := by
    funext k; cases k <;> simp [clStore]
  rw [hSUnT1] at hUnT1
  have hUnT2 := runs_emitConstBack (clProg spec) .cTmp .tStk .outRev
    (by decide) (by decide) (by decide) true (.inl .emitUnaryT2) (.inl .emitUnaryS1) rfl none
    (clStore [] x.reverse [] [] [] [] [] (ctrBits b_s 0) (ctrBits b_w 0)
      (ctrBits b_t 0).reverse [] (List.replicate spec.c_bits true))
  simp only [clStore] at hUnT2
  have hSUnT2 : Function.update (Function.update (Function.update
        (clStore [] x.reverse [] [] [] [] [] (ctrBits b_s 0) (ctrBits b_w 0)
          (ctrBits b_t 0).reverse [] (List.replicate spec.c_bits true)) .cTmp [])
        .tStk ((ctrBits b_t 0).reverse.reverse ++ []))
        .outRev (List.replicate (ctrBits b_t 0).reverse.length true ++ List.replicate spec.c_bits true) =
      clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) (ctrBits b_w 0) [] []
        (List.replicate (b_t + spec.c_bits) true) := by
    funext k; cases k <;> simp [clStore]
  rw [hSUnT2] at hUnT2
  have hUnS1 := runs_transfer (clProg spec) .iStk .cTmp (by decide)
    (.inl .emitUnaryS1) (.inl .emitUnaryS2) rfl none
    (clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) (ctrBits b_w 0) [] []
      (List.replicate (b_t + spec.c_bits) true))
  simp only [clStore] at hUnS1
  have hSUnS1 : Function.update (Function.update
      (clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) (ctrBits b_w 0) [] []
        (List.replicate (b_t + spec.c_bits) true)) .iStk []) .cTmp ((ctrBits b_s 0).reverse ++ []) =
      clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) [] (ctrBits b_w 0)
        (ctrBits b_s 0).reverse [] (List.replicate (b_t + spec.c_bits) true) := by
    funext k; cases k <;> simp [clStore]
  rw [hSUnS1] at hUnS1
  have hUnS2 := runs_emitConstBack (clProg spec) .cTmp .iStk .outRev
    (by decide) (by decide) (by decide) true (.inl .emitUnaryS2) (.inl .emitUnaryZero) rfl none
    (clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) [] (ctrBits b_w 0)
      (ctrBits b_s 0).reverse [] (List.replicate (b_t + spec.c_bits) true))
  simp only [clStore] at hUnS2
  have hSUnS2 : Function.update (Function.update (Function.update
        (clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) [] (ctrBits b_w 0)
          (ctrBits b_s 0).reverse [] (List.replicate (b_t + spec.c_bits) true)) .cTmp [])
        .iStk ((ctrBits b_s 0).reverse.reverse ++ []))
        .outRev (List.replicate (ctrBits b_s 0).reverse.length true ++
          List.replicate (b_t + spec.c_bits) true) =
      clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) (ctrBits b_w 0) [] []
        (List.replicate b true) := by
    have hb_eq : b_s + (b_t + spec.c_bits) = b := by unfold b TableauSpec.bOf; omega
    funext k; cases k <;> simp [clStore, hb_eq]
  rw [hSUnS2] at hUnS2
  have hUnZ : Runs (clProg spec)
      ⟨some (.inl .emitUnaryZero), none,
        clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) (ctrBits b_w 0) [] []
          (List.replicate b true)⟩
      ⟨some (enterList spec .init0), none,
        clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) (ctrBits b_w 0) [] []
          (unary b).reverse⟩ 1 := by
    apply Runs.step
    simp only [step, clProg, stepAux, clStore, unary, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.reverse_replicate]
    congr 2; funext k; cases k <;> rfl
  -- 6. Phase 0: init0
  obtain ⟨st0, v0, hst0, hP0⟩ := runs_emitList spec .init0 b_t b_s 0 0 hposT hposS
    (templatesOf_ok spec .init0 b_t b_s 0 0 hposT hposS (by simp) (by simp))
    none (clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) (ctrBits b_w 0) [] [] (unary b).reverse)
    rfl rfl rfl rfl
  simp only [clStore] at hP0
  let out0 := (encFlat b (evalTemplateList b_t b_s spec.c_bits 0 0 spec.init0Templates)).reverse ++ (unary b).reverse
  have hSP0 : Function.update (clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0)
      (ctrBits b_w 0) [] [] (unary b).reverse) .outRev
      (((evalTemplateList b_t b_s spec.c_bits 0 0 (templatesOf spec .init0)).map
        (encodeClause3 (b_t + b_s + spec.c_bits))).flatten.reverse ++ (unary b).reverse) =
      clStore [] x.reverse [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) (ctrBits b_w 0) [] [] out0 := by
    funext k; cases k <;> rfl
  rw [hSP0] at hP0
  -- 7. Phase 1a
  have hP1a_raw := runs_phase1a spec b_t b_s hposT 0 x.reverse [] out0 (by simp; omega) v0
  have hjb : spec.e * (b_t - 2) / spec.d = b_w := by
    have hd_pos : 0 < spec.d := by have := spec.he; have := spec.hd; omega
    have hbt2 : b_t - 2 = spec.d * m := by omega
    rw [hbt2, show spec.e * (spec.d * m) = (spec.e * m) * spec.d by ring, Nat.mul_div_cancel _ hd_pos]
    exact hbw_eq.symm
  rw [hjb] at hP1a_raw
  obtain ⟨st1a, v1a, hst1a, hP1a⟩ := hP1a_raw
  let out1a := (encFlat b ((List.range x.length).flatMap fun r =>
    evalTemplateList b_t b_s spec.c_bits 0 r spec.k0TrueTemplates)).reverse ++ out0
  have hSP1a : clStore [] [] (x.reverse.reverse ++ []) [] [] [] (ctrBits b_t 0)
        (ctrBits b_s (0 + x.reverse.length)) (ctrBits b_w 0) [] []
        ((encFlat (b_t + b_s + spec.c_bits) ((List.range x.reverse.length).flatMap fun r =>
          evalTemplateList b_t b_s spec.c_bits 0 (0 + r) spec.k0TrueTemplates)).reverse ++ out0) =
      clStore [] [] x [] [] [] (ctrBits b_t 0) (ctrBits b_s x.length) (ctrBits b_w 0) [] [] out1a := by
    simp [out1a, b, TableauSpec.bOf, b_t, b_s]
  rw [hSP1a] at hP1a
  -- 8. Phase 1b
  obtain ⟨st1b, v1b, hst1b, hP1b⟩ := runs_emitList spec .k0False1b b_t b_s 0 x.length hposT (by omega)
    (templatesOf_ok spec .k0False1b b_t b_s 0 x.length hposT (by omega) (by simp) (by simp))
    v1a (clStore [] [] x [] [] [] (ctrBits b_t 0) (ctrBits b_s x.length) (ctrBits b_w 0) [] [] out1a)
    rfl rfl rfl rfl
  simp only [clStore] at hP1b
  let out1b := (encFlat b (evalTemplateList b_t b_s spec.c_bits 0 x.length spec.k0FalseTemplates)).reverse ++ out1a
  have hSP1b : Function.update (clStore [] [] x [] [] [] (ctrBits b_t 0) (ctrBits b_s x.length)
      (ctrBits b_w 0) [] [] out1a) .outRev
      (((evalTemplateList b_t b_s spec.c_bits 0 x.length (templatesOf spec .k0False1b)).map
        (encodeClause3 (b_t + b_s + spec.c_bits))).flatten.reverse ++ out1a) =
      clStore [] [] x [] [] [] (ctrBits b_t 0) (ctrBits b_s x.length) (ctrBits b_w 0) [] [] out1b := by
    funext k; cases k <;> rfl
  rw [hSP1b] at hP1b
  obtain ⟨st1bI, hst1bI, hP1bI⟩ := runs_incCounter_lt (clProg spec) .iStk .cTmp (by decide)
    (.inl .phase1bInc) (.inl .phase1bIncRest) (.inl .phase1bIncReset) (.inl .phase1cLoop)
    rfl rfl b_s x.length (by omega) v1b
    (clStore [] [] x [] [] [] (ctrBits b_t 0) (ctrBits b_s x.length) (ctrBits b_w 0) [] [] out1b)
    rfl rfl
  have hSP1bI : Function.update (clStore [] [] x [] [] [] (ctrBits b_t 0) (ctrBits b_s x.length)
      (ctrBits b_w 0) [] [] out1b) .iStk (ctrBits b_s (x.length + 1)) =
      clStore [] [] x [] [] [] (ctrBits b_t 0) (ctrBits b_s (x.length + 1)) (ctrBits b_w 0) [] [] out1b := by
    funext k; cases k <;> rfl
  rw [hSP1bI] at hP1bI
  -- 9. Phase 1c
  obtain ⟨st1c, v1c, hst1c, hP1c⟩ := runs_phase1c spec b_t b_s hposT (ctrBits b_w 0)
    (x.length + 1) x out1b (by omega) none
  let out1c := (encFlat b (spec.emitBitsCNF b_t b_s (x.length + 1) x)).reverse ++ out1b
  have hSP1c : clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (x.length + 1 + x.length))
      (ctrBits b_w 0) [] [] ((encFlat (b_t + b_s + spec.c_bits) (spec.emitBitsCNF b_t b_s (x.length + 1) x)).reverse ++ out1b) =
      clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s Lp) (ctrBits b_w 0) [] [] out1c := by
    have hlen : x.length + 1 + x.length = Lp := by omega
    rw [hlen]
    rfl
  rw [hSP1c] at hP1c
  -- 10. Phase 2 + clearJ
  obtain ⟨st2, hst2, hP2⟩ := runs_phase2 spec b_w b_t b_s hposT Lp (by omega) 0 hposW out1c v1c
  let out2 := (encFlat b ((List.range (2 ^ b_w)).flatMap fun j =>
    evalTemplateList b_t b_s spec.c_bits 0 (Lp + j) spec.witnessTemplates)).reverse ++ out1c
  have hSP2 : clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + 2 ^ b_w)) (ctrBits b_w 0) [] []
        ((encFlat (b_t + b_s + spec.c_bits) ((List.range (2 ^ b_w - 0)).flatMap fun r =>
          evalTemplateList b_t b_s spec.c_bits 0 (Lp + 0 + r) spec.witnessTemplates)).reverse ++ out1c) =
      clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + 2 ^ b_w)) (ctrBits b_w 0) [] [] out2 := by
    simp [out2, b, TableauSpec.bOf, b_t, b_s]
  rw [hSP2] at hP2
  have hClrJ := runs_clear (clProg spec) .jStk (.inl .phase2ClearJ) (.inl .phase3Loop) rfl none
    (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + 2 ^ b_w)) (ctrBits b_w 0) [] [] out2)
  have hSClrJ : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + 2 ^ b_w))
      (ctrBits b_w 0) [] [] out2) .jStk [] =
      clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s (Lp + 2 ^ b_w)) [] [] [] out2 := by
    funext k; cases k <;> rfl
  rw [hSClrJ] at hClrJ
  -- 11. Phase 3
  obtain ⟨st3, hst3, hP3⟩ := runs_phase3 spec b_t b_s hposT (Lp + 2 ^ b_w) (by omega) out2 none
  let out3 := (encFlat b ((List.range (S + 1 - (Lp + 2 ^ b_w))).flatMap fun r =>
    evalTemplateList b_t b_s spec.c_bits 0 (Lp + 2 ^ b_w + r) spec.k0NoneTemplates)).reverse ++ out2
  have hSP3 : clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) [] [] []
        ((encFlat (b_t + b_s + spec.c_bits) ((List.range (2 ^ b_s - (Lp + 2 ^ b_w))).flatMap fun r =>
          evalTemplateList b_t b_s spec.c_bits 0 (Lp + 2 ^ b_w + r) spec.k0NoneTemplates)).reverse ++ out2) =
      clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) [] [] [] out3 := by
    simp [out3, hS_eq, b, TableauSpec.bOf, b_t, b_s]
  rw [hSP3] at hP3
  -- 12. Phase 4
  obtain ⟨st4, hst4, hP4⟩ := runs_phase4 spec b_t b_s hposT 0 hposS out3 none
  let out4 := (encFlat b ((List.range (S + 1)).flatMap fun i =>
    evalTemplateList b_t b_s spec.c_bits 0 i spec.otherInitTemplates)).reverse ++ out3
  have hSP4 : clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) [] [] []
        ((encFlat (b_t + b_s + spec.c_bits) ((List.range (2 ^ b_s - 0)).flatMap fun r =>
          evalTemplateList b_t b_s spec.c_bits 0 (0 + r) spec.otherInitTemplates)).reverse ++ out3) =
      clStore [] [] [] [] [] [] (ctrBits b_t 0) (ctrBits b_s 0) [] [] [] out4 := by
    simp [out4, hS_eq, b, TableauSpec.bOf, b_t, b_s]
  rw [hSP4] at hP4
  -- 13. Phase 5
  obtain ⟨st5, hst5, hP5⟩ := runs_phase5T spec b_t b_s hposS 0 hposT out4 none
  have hOutFinal : ((encFlat (b_t + b_s + spec.c_bits) ((List.range (2 ^ b_t - 1 - 0)).flatMap fun r =>
        evalTemplateList b_t b_s spec.c_bits (0 + r) 0 spec.ctrlTransTemplates ++
        ((List.range (2 ^ b_s - 1)).flatMap fun i =>
          evalTemplateList b_t b_s spec.c_bits (0 + r) i spec.cellTransTemplates) ++
        evalTemplateList b_t b_s spec.c_bits (0 + r) 0 spec.cellTopTemplates)).reverse ++ out4) =
      (spec.cookLevinFn x).reverse := by
    have hrhs : (spec.cookLevinFn x).reverse = (encFlat b (spec.cookLevinCNF x)).reverse ++ (unary b).reverse := by
      rw [TableauSpec.cookLevinFn, encodeCNF3, List.reverse_append]
      rfl
    rw [hrhs]
    simp only [TableauSpec.cookLevinCNF, encFlat_append, List.reverse_append, List.append_assoc,
      out4, out3, out2, out1c, out1b, out1a, out0, Nat.sub_zero, Nat.zero_add]
    rfl
  rw [hOutFinal] at hP5
  -- 14. Cleanup + emitOut + halt
  have hClrT := runs_clear (clProg spec) .tStk (.inl .cleanupT) (.inl .cleanupI) rfl none
    (clStore [] [] [] [] [] [] (ctrBits b_t (2 ^ b_t - 1)) (ctrBits b_s 0) [] [] [] (spec.cookLevinFn x).reverse)
  have hSClrT : Function.update (clStore [] [] [] [] [] [] (ctrBits b_t (2 ^ b_t - 1)) (ctrBits b_s 0)
      [] [] [] (spec.cookLevinFn x).reverse) .tStk [] =
      clStore [] [] [] [] [] [] [] (ctrBits b_s 0) [] [] [] (spec.cookLevinFn x).reverse := by
    funext k; cases k <;> rfl
  rw [hSClrT] at hClrT
  have hClrI := runs_clear (clProg spec) .iStk (.inl .cleanupI) (.inl .emitOut) rfl none
    (clStore [] [] [] [] [] [] [] (ctrBits b_s 0) [] [] [] (spec.cookLevinFn x).reverse)
  have hSClrI : Function.update (clStore [] [] [] [] [] [] [] (ctrBits b_s 0) [] [] []
      (spec.cookLevinFn x).reverse) .iStk [] =
      clStore [] [] [] [] [] [] [] [] [] [] [] (spec.cookLevinFn x).reverse := by
    funext k; cases k <;> rfl
  rw [hSClrI] at hClrI
  have hEmitOut := runs_transfer (clProg spec) .outRev .io (by decide)
    (.inl .emitOut) (.inl .halt) rfl none
    (clStore [] [] [] [] [] [] [] [] [] [] [] (spec.cookLevinFn x).reverse)
  simp only [clStore] at hEmitOut
  have hSEmitOut : Function.update (Function.update (clStore [] [] [] [] [] [] [] [] [] [] []
      (spec.cookLevinFn x).reverse) .outRev []) .io ((spec.cookLevinFn x).reverse.reverse ++ []) =
      Function.update (fun _ : CLStack => []) .io (spec.cookLevinFn x) := by
    funext k; cases k <;> simp [clStore]
  rw [hSEmitOut] at hEmitOut
  have hHalt : Runs (clProg spec)
      ⟨some (.inl .halt), none, Function.update (fun _ : CLStack => []) .io (spec.cookLevinFn x)⟩
      ⟨none, none, Function.update (fun _ : CLStack => []) .io (spec.cookLevinFn x)⟩ 1 := by
    apply Runs.step; rfl
  -- Combine all phases
  have hAll :=
    (((((((((((((((((((((hCopy.trans hPrep).trans hClog).trans hInitW).trans hBuildW).trans
      hUnC).trans hUnT1).trans hUnT2).trans hUnS1).trans hUnS2).trans hUnZ).trans
      hP0).trans hP1a).trans hP1b).trans hP1bI).trans hP1c).trans hP2).trans hClrJ).trans
      hP3).trans hP4).trans hP5).trans hClrT).trans hClrI |>.trans hEmitOut |>.trans hHalt
  refine ⟨_, hAll, ?_⟩
  -- Polynomial step bound
  have hm_le : m ≤ x.length + 2 := clog2_le (x.length + 2)
  have h2m_lt : 2 ^ m ≤ 2 * (x.length + 2) := le_of_lt (two_pow_clog2_lt (by omega))
  have h2dm : 2 ^ (spec.d * m) ≤ 2 ^ spec.d * (x.length + 2) ^ spec.d := by
    calc 2 ^ (spec.d * m) = (2 ^ m) ^ spec.d := by rw [Nat.mul_comm, pow_mul]
      _ ≤ (2 * (x.length + 2)) ^ spec.d := Nat.pow_le_pow_left h2m_lt spec.d
      _ = 2 ^ spec.d * (x.length + 2) ^ spec.d := Nat.mul_pow 2 (x.length + 2) spec.d
  have h2bt : 2 ^ b_t ≤ 4 * (2 ^ spec.d * (x.length + 2) ^ spec.d) := by
    have : 2 ^ b_t = 4 * 2 ^ (spec.d * m) := by unfold b_t TableauSpec.btOf; rw [pow_add]; ring
    omega
  have h2bs : 2 ^ b_s ≤ 8 * (2 ^ spec.d * (x.length + 2) ^ spec.d) := by
    have : 2 ^ b_s = 8 * 2 ^ (spec.d * m) := by unfold b_s TableauSpec.bsOf; rw [pow_add]; ring
    omega
  have h2bw : 2 ^ b_w ≤ 2 ^ b_t := by
    apply Nat.pow_le_pow_right (by omega)
    have : spec.e * m ≤ spec.d * m := Nat.mul_le_mul_right m (le_of_lt spec.hd)
    omega
  have hbts_le : b_t + b_s ≤ (2 * spec.d + 5) * (x.length + 2) := by
    have h1 : spec.d * m ≤ spec.d * (x.length + 2) := Nat.mul_le_mul_left _ hm_le
    have h2 : (2 * spec.d + 5) * (x.length + 2) = 2 * (spec.d * (x.length + 2)) + 5 * (x.length + 2) := by ring
    omega
  have hbw_le : b_w ≤ spec.d * (x.length + 2) := by
    unfold b_w TableauSpec.bwOf
    exact Nat.mul_le_mul (le_of_lt spec.hd) hm_le
  have hFnLen : (spec.cookLevinFn x).length ≤
      b + 1 + 3 * (b + 1) * ((2 ^ b_t + 4) * (2 ^ b_s + 4) * (3 * M)) := by
    rw [TableauSpec.cookLevinFn, encodeCNF3_length]
    change b + 1 + 3 * (b + 1) * (spec.cookLevinCNF x).length ≤ _
    have hcnf_len : (spec.cookLevinCNF x).length ≤ (2 ^ b_t + 4) * (2 ^ b_s + 4) * (3 * M) := by
      unfold TableauSpec.cookLevinCNF
      simp only [List.length_append, List.length_flatMap, evalTemplateList, List.length_map]
      have hBitsLen : ∀ st bs, (spec.emitBitsCNF (spec.btOf x) (spec.bsOf x) st bs).length ≤ bs.length * M := by
        intro st bs
        induction bs generalizing st with
        | nil => simp [TableauSpec.emitBitsCNF]
        | cons bit rest ih =>
          simp only [TableauSpec.emitBitsCNF, List.length_append, evalTemplateList, List.length_map,
            List.length_cons, Nat.add_mul, Nat.one_mul]
          have h1 : (if bit then spec.k0TrueTemplates else spec.k0FalseTemplates).length ≤ M := by
            cases bit
            · exact tplLen_le_max spec .k0False1b
            · exact tplLen_le_max spec .k0True1a
          have := ih (st + 1)
          omega
      have h0 : spec.init0Templates.length ≤ M := tplLen_le_max spec .init0
      have h1a : ((List.range x.length).map fun _ => spec.k0TrueTemplates.length).sum ≤ x.length * M := by
        simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
        exact Nat.mul_le_mul_left _ (tplLen_le_max spec .k0True1a)
      have h1b : spec.k0FalseTemplates.length ≤ M := tplLen_le_max spec .k0False1b
      have h1c := hBitsLen (x.length + 1) x
      have h2 : ((List.range (2 ^ spec.bwOf x)).map fun _ => spec.witnessTemplates.length).sum ≤ 2 ^ b_w * M := by
        simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
        exact Nat.mul_le_mul_left _ (tplLen_le_max spec .witness)
      have h3 : ((List.range (spec.SOf x + 1 - (2 * x.length + 1 + 2 ^ spec.bwOf x))).map
          fun _ => spec.k0NoneTemplates.length).sum ≤ 2 ^ b_s * M := by
        simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
        calc (spec.SOf x + 1 - (2 * x.length + 1 + 2 ^ spec.bwOf x)) * spec.k0NoneTemplates.length
            ≤ 2 ^ b_s * spec.k0NoneTemplates.length :=
              Nat.mul_le_mul_right _ (by change S + 1 - _ ≤ _; rw [hS_eq]; exact Nat.sub_le _ _)
          _ ≤ 2 ^ b_s * M := Nat.mul_le_mul_left _ (tplLen_le_max spec .k0None)
      have h4 : ((List.range (spec.SOf x + 1)).map fun _ => spec.otherInitTemplates.length).sum ≤ 2 ^ b_s * M := by
        simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
        calc (spec.SOf x + 1) * spec.otherInitTemplates.length
            ≤ 2 ^ b_s * spec.otherInitTemplates.length := Nat.mul_le_mul_right _ (by change S + 1 ≤ _; omega)
          _ ≤ 2 ^ b_s * M := Nat.mul_le_mul_left _ (tplLen_le_max spec .otherInit)
      have h5 : ((List.range (spec.TOf x)).map fun _ =>
          spec.ctrlTransTemplates.length +
          ((List.range (spec.SOf x)).map fun _ => spec.cellTransTemplates.length).sum +
          spec.cellTopTemplates.length).sum ≤ 2 ^ b_t * (2 ^ b_s + 2) * M := by
        simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
        have hc1 : spec.ctrlTransTemplates.length ≤ M := tplLen_le_max spec .ctrlTrans
        have hc2 : spec.cellTransTemplates.length ≤ M := tplLen_le_max spec .cellTrans
        have hc3 : spec.cellTopTemplates.length ≤ M := tplLen_le_max spec .cellTop
        have hmulS : spec.SOf x * spec.cellTransTemplates.length ≤ 2 ^ b_s * M :=
          Nat.mul_le_mul (by change S ≤ _; omega) hc2
        have hinner : spec.ctrlTransTemplates.length + spec.SOf x * spec.cellTransTemplates.length +
            spec.cellTopTemplates.length ≤ (2 ^ b_s + 2) * M := by
          have : (2 ^ b_s + 2) * M = 2 ^ b_s * M + M + M := by ring
          omega
        calc spec.TOf x * (spec.ctrlTransTemplates.length + spec.SOf x * spec.cellTransTemplates.length +
              spec.cellTopTemplates.length)
            ≤ 2 ^ b_t * ((2 ^ b_s + 2) * M) := Nat.mul_le_mul (by change T ≤ _; omega) hinner
          _ = 2 ^ b_t * (2 ^ b_s + 2) * M := by ring
      have h2t_le_2s : 2 ^ b_t ≤ 2 ^ b_s := by
        apply Nat.pow_le_pow_right (by omega); unfold b_t b_s TableauSpec.btOf TableauSpec.bsOf; omega
      have hbw_pos : 0 < 2 ^ spec.bwOf x := Nat.two_pow_pos _
      have hxM : x.length * M ≤ 2 ^ b_s * M := Nat.mul_le_mul_right _ (by omega)
      have hbwM : 2 ^ b_w * M ≤ 2 ^ b_s * M := Nat.mul_le_mul_right _ (by omega)
      have h5_ring : 2 ^ b_t * (2 ^ b_s + 2) * M = (2 ^ b_t * 2 ^ b_s + 2 * 2 ^ b_t) * M := by ring
      have hbig_ring : (2 ^ b_t + 4) * (2 ^ b_s + 4) * (3 * M) =
          (3 * (2 ^ b_t * 2 ^ b_s) + 12 * 2 ^ b_t + 12 * 2 ^ b_s + 48) * M := by ring
      have hsum_le : (2 ^ b_t * 2 ^ b_s + 2 * 2 ^ b_t + 5 * 2 ^ b_s + 2) * M ≤
          (3 * (2 ^ b_t * 2 ^ b_s) + 12 * 2 ^ b_t + 12 * 2 ^ b_s + 48) * M :=
        Nat.mul_le_mul_right M (by omega)
      have hsum_ring : (2 ^ b_t * 2 ^ b_s + 2 * 2 ^ b_t + 5 * 2 ^ b_s + 2) * M =
          (2 ^ b_t * 2 ^ b_s + 2 * 2 ^ b_t) * M + 5 * (2 ^ b_s * M) + 2 * M := by ring
      omega
    have := Nat.mul_le_mul_left (3 * (b + 1)) hcnf_len
    omega
  -- Now bound the total step count by P.eval x.length
  set N := x.length + 2
  have hN2 : 2 ≤ N := by omega
  have hM1 : 1 ≤ M := by unfold M maxTplLen; omega
  have hU_le : M * (9 * (b_t + b_s) + 42) + 4 * b_s + 8 ≤ U_const * N := by
    have h1 : 9 * (b_t + b_s) + 42 ≤ (18 * spec.d + 90) * N := by
      have : (18 * spec.d + 90) * N = 9 * ((2 * spec.d + 5) * N) + 45 * N := by ring
      omega
    have h2 : 4 * b_s + 8 ≤ (4 * spec.d + 20) * N := by
      have : b_s ≤ (spec.d + 3) * N := by
        change spec.d * m + 3 ≤ (spec.d + 3) * N
        have := Nat.mul_le_mul_left spec.d hm_le
        have : (spec.d + 3) * N = spec.d * N + 3 * N := by ring
        omega
      have : (4 * spec.d + 20) * N = 4 * ((spec.d + 3) * N) + 8 * N := by ring
      omega
    have h3 : M * (9 * (b_t + b_s) + 42) ≤ M * ((18 * spec.d + 90) * N) := Nat.mul_le_mul_left M h1
    have h4 : 4 * b_s + 8 ≤ M * ((4 * spec.d + 20) * N) :=
      le_trans h2 (Nat.le_mul_of_pos_left _ hM1)
    have h5 : M * ((18 * spec.d + 90) * N) + M * ((4 * spec.d + 20) * N) ≤ U_const * N := by
      have hr : M * ((18 * spec.d + 90) * N) + M * ((4 * spec.d + 20) * N) =
          (M * (22 * spec.d + 110)) * N := by ring
      rw [hr]
      apply Nat.mul_le_mul_right N
      have : M * (22 * spec.d + 110) ≤ M * (30 * spec.d + 10 * spec.c_bits + 200) :=
        Nat.mul_le_mul_left M (by omega)
      dsimp only [U_const]; omega
    omega
  have hK_le : 2 ^ b_t * 2 ^ b_s ≤ 32 * (2 ^ (2 * spec.d) * N ^ (2 * spec.d)) := by
    calc 2 ^ b_t * 2 ^ b_s
        ≤ (4 * (2 ^ spec.d * N ^ spec.d)) * (8 * (2 ^ spec.d * N ^ spec.d)) := Nat.mul_le_mul h2bt h2bs
      _ = 32 * ((2 ^ spec.d * 2 ^ spec.d) * (N ^ spec.d * N ^ spec.d)) := by ring
      _ = 32 * (2 ^ (2 * spec.d) * N ^ (2 * spec.d)) := by
          rw [← pow_add, ← pow_add, show spec.d + spec.d = 2 * spec.d by ring]
  have hEvalP : P.eval x.length = C_poly * N ^ (2 * spec.d + 2) := by
    simp [P, N]
  rw [hEvalP]
  simp only [clStore, List.length_reverse, ctrBits_length, Nat.sub_zero] at *
  set K := 2 ^ (2 * spec.d) * N ^ (2 * spec.d)
  have hK1 : 1 ≤ K := Nat.mul_pos (Nat.two_pow_pos (2 * spec.d)) (Nat.one_le_pow _ _ (by omega))
  have h2t_le_K : 2 ^ b_t ≤ 32 * K := le_trans (Nat.le_mul_of_pos_right _ hposS) hK_le
  have h2s_le_K : 2 ^ b_s ≤ 32 * K := le_trans (Nat.le_mul_of_pos_left _ hposT) hK_le
  have h2w_le_K : 2 ^ b_w ≤ 32 * K := le_trans h2bw h2t_le_K
  have hBig_eq : C_poly * N ^ (2 * spec.d + 2) = 16384 * (K * (U_const * N) * N) := by
    have h2p : 2 ^ (2 * spec.d + 14) = 16384 * 2 ^ (2 * spec.d) := by rw [pow_add]; norm_num; ring
    have hNp : N ^ (2 * spec.d + 2) = N ^ (2 * spec.d) * N * N := by rw [pow_succ, pow_succ]
    dsimp only [C_poly, K]
    rw [h2p, hNp]; ring
  rw [hBig_eq]
  have hBase : K * (U_const * N) ≤ K * (U_const * N) * N := Nat.le_mul_of_pos_right _ (by omega)
  have hbt_N : b_t ≤ (spec.d + 2) * N := by
    change spec.d * m + 2 ≤ (spec.d + 2) * N
    have := Nat.mul_le_mul_left spec.d hm_le
    have : (spec.d + 2) * N = spec.d * N + 2 * N := by ring
    omega
  have hB5 : 2 ^ b_t * ((2 ^ b_s + 2) * (M * (9 * (b_t + b_s) + 42) + 4 * b_s + 8) + 4 * b_t + 8) ≤
      128 * (K * (U_const * N)) := by
    have h4t : 4 * b_t + 8 ≤ U_const * N := by
      have h1 : 4 * b_t + 8 ≤ (4 * spec.d + 16) * N := by
        have : (4 * spec.d + 16) * N = 4 * ((spec.d + 2) * N) + 8 * N := by ring
        omega
      have h2 : 4 * spec.d + 16 ≤ U_const := by
        have : 30 * spec.d ≤ M * (30 * spec.d + 10 * spec.c_bits + 200) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ hM1)
        dsimp only [U_const]; omega
      exact le_trans h1 (Nat.mul_le_mul_right N h2)
    have hInner : (2 ^ b_s + 2) * (M * (9 * (b_t + b_s) + 42) + 4 * b_s + 8) + 4 * b_t + 8 ≤
        (2 ^ b_s + 3) * (U_const * N) := by
      have hmul := Nat.mul_le_mul_left (2 ^ b_s + 2) hU_le
      have hr : (2 ^ b_s + 3) * (U_const * N) = (2 ^ b_s + 2) * (U_const * N) + U_const * N := by ring
      omega
    calc 2 ^ b_t * ((2 ^ b_s + 2) * (M * (9 * (b_t + b_s) + 42) + 4 * b_s + 8) + 4 * b_t + 8)
        ≤ 2 ^ b_t * ((2 ^ b_s + 3) * (U_const * N)) := Nat.mul_le_mul_left _ hInner
      _ = (2 ^ b_t * 2 ^ b_s + 3 * 2 ^ b_t) * (U_const * N) := by ring
      _ ≤ (128 * K) * (U_const * N) := Nat.mul_le_mul_right _ (by omega)
      _ = 128 * (K * (U_const * N)) := by ring
  have hb1_N : b + 1 ≤ (2 * spec.d + spec.c_bits + 6) * N := by
    unfold b TableauSpec.bOf
    have h1 : spec.c_bits + 1 ≤ (spec.c_bits + 1) * N := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (2 * spec.d + spec.c_bits + 6) * N =
        (2 * spec.d + 5) * N + (spec.c_bits + 1) * N := by ring
    omega
  have hOutBound : (spec.cookLevinFn x).length ≤ 1024 * (K * (U_const * N)) := by
    have hb_le : 3 * (b + 1) * (3 * M) ≤ U_const * N := by
      have h1 : 3 * (b + 1) * (3 * M) = (9 * M) * (b + 1) := by ring
      rw [h1]
      calc (9 * M) * (b + 1)
          ≤ (9 * M) * ((2 * spec.d + spec.c_bits + 6) * N) := Nat.mul_le_mul_left _ hb1_N
        _ = (M * (18 * spec.d + 9 * spec.c_bits + 54)) * N := by ring
        _ ≤ U_const * N := by
            apply Nat.mul_le_mul_right N
            have : M * (18 * spec.d + 9 * spec.c_bits + 54) ≤ M * (30 * spec.d + 10 * spec.c_bits + 200) :=
              Nat.mul_le_mul_left M (by omega)
            dsimp only [U_const]; omega
    have hprod : (2 ^ b_t + 4) * (2 ^ b_s + 4) ≤ 512 * K := by
      have : (2 ^ b_t + 4) * (2 ^ b_s + 4) = 2 ^ b_t * 2 ^ b_s + 4 * 2 ^ b_t + 4 * 2 ^ b_s + 16 := by ring
      omega
    have h1 : 3 * (b + 1) * ((2 ^ b_t + 4) * (2 ^ b_s + 4) * (3 * M)) ≤ 512 * (K * (U_const * N)) := by
      calc 3 * (b + 1) * ((2 ^ b_t + 4) * (2 ^ b_s + 4) * (3 * M))
          = (2 ^ b_t + 4) * (2 ^ b_s + 4) * (3 * (b + 1) * (3 * M)) := by ring
        _ ≤ (512 * K) * (U_const * N) := Nat.mul_le_mul hprod hb_le
        _ = 512 * (K * (U_const * N)) := by ring
    have hb1_le : b + 1 ≤ K * (U_const * N) := by
      have h2 : 2 * spec.d + spec.c_bits + 6 ≤ U_const := by
        have : 2 * spec.d + spec.c_bits + 6 ≤ M * (30 * spec.d + 10 * spec.c_bits + 200) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ hM1)
        dsimp only [U_const]; omega
      exact le_trans (le_trans hb1_N (Nat.mul_le_mul_right N h2)) (Nat.le_mul_of_pos_left _ hK1)
    omega
  have hB1234 : (x.length + 1) * (M * (9 * (b_t + b_s) + 42) + 2 * b_s + 5) ≤ 32 * (K * (U_const * N)) := by
    have hx_le : x.length + 1 ≤ 2 ^ b_t := by
      have : 2 * x.length + 1 + 2 ^ b_w + 1 ≤ T := hLp_T
      omega
    have h1 : x.length + 1 ≤ 32 * K := le_trans hx_le h2t_le_K
    calc (x.length + 1) * (M * (9 * (b_t + b_s) + 42) + 2 * b_s + 5)
        ≤ (32 * K) * (U_const * N) := Nat.mul_le_mul h1 (by omega)
      _ = 32 * (K * (U_const * N)) := by ring
  have hB2 : 2 ^ b_w * (M * (9 * (b_t + b_s) + 42) + 2 * b_s + 2 * b_w + 10) ≤ 64 * (K * (U_const * N)) := by
    have h2bw_le : 2 * b_w + 2 ≤ U_const * N := by
      have h1 : 2 * b_w + 2 ≤ (2 * spec.d + 2) * N := by
        have : (2 * spec.d + 2) * N = 2 * (spec.d * N) + 2 * N := by ring
        omega
      have h2 : 2 * spec.d + 2 ≤ U_const := by
        have : 2 * spec.d + 2 ≤ M * (30 * spec.d + 10 * spec.c_bits + 200) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ hM1)
        dsimp only [U_const]; omega
      exact le_trans h1 (Nat.mul_le_mul_right N h2)
    have h1 : M * (9 * (b_t + b_s) + 42) + 2 * b_s + 2 * b_w + 10 ≤ 2 * (U_const * N) := by omega
    calc 2 ^ b_w * (M * (9 * (b_t + b_s) + 42) + 2 * b_s + 2 * b_w + 10)
        ≤ (32 * K) * (2 * (U_const * N)) := Nat.mul_le_mul h2w_le_K h1
      _ = 64 * (K * (U_const * N)) := by ring
  have hB34 : 2 ^ b_s * (M * (9 * (b_t + b_s) + 42) + 2 * b_s + 5) ≤ 32 * (K * (U_const * N)) := by
    calc 2 ^ b_s * (M * (9 * (b_t + b_s) + 42) + 2 * b_s + 5)
        ≤ (32 * K) * (U_const * N) := Nat.mul_le_mul h2s_le_K (by omega)
      _ = 32 * (K * (U_const * N)) := by ring
  have hSmall : x.length + stClog + m + 3 * b_t + 3 * b_s + b_w + st0 + st1b + st1bI + 100 ≤ 100 * (K * (U_const * N)) := by
    have hst0' : st0 ≤ U_const * N := by
      have := tplLen_le_max spec .init0
      have : (templatesOf spec .init0).length * (9 * (b_t + b_s) + 42) ≤ M * (9 * (b_t + b_s) + 42) :=
        Nat.mul_le_mul_right _ this
      omega
    have hst1b' : st1b ≤ U_const * N := by
      have := tplLen_le_max spec .k0False1b
      have : (templatesOf spec .k0False1b).length * (9 * (b_t + b_s) + 42) ≤ M * (9 * (b_t + b_s) + 42) :=
        Nat.mul_le_mul_right _ this
      omega
    have hUN : 200 * N ≤ U_const * N := Nat.mul_le_mul_right N (by dsimp only [U_const]; omega)
    have hKUN : U_const * N ≤ K * (U_const * N) := Nat.le_mul_of_pos_left _ hK1
    have hbtsw_N : 3 * b_t + 3 * b_s + b_w ≤ U_const * N := by
      have h1 : 3 * b_t + 3 * b_s + b_w ≤ (7 * spec.d + 15) * N := by
        have : (7 * spec.d + 15) * N = 3 * ((2 * spec.d + 5) * N) + spec.d * N := by ring
        omega
      have h2 : 7 * spec.d + 15 ≤ U_const := by
        have : 7 * spec.d + 15 ≤ M * (30 * spec.d + 10 * spec.c_bits + 200) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ hM1)
        dsimp only [U_const]; omega
      exact le_trans h1 (Nat.mul_le_mul_right N h2)
    omega
  have hst3' : st3 ≤ 2 ^ b_s * (M * (9 * (b_t + b_s) + 42) + 2 * b_s + 5) :=
    le_trans hst3 (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  dsimp only [M] at hB5 hB1234 hB2 hB34 hst3'
  omega

end CookLevinTransducer

/-! ## Section 6: Main Theorems (`np_reduces_sat` and `sat_in_p_iff_p_eq_np`) -/

/-- **Cook–Levin Theorem**: every `L ∈ NP` admits a `PurePoly` many-one reduction to `SAT`. -/
theorem np_reduces_sat {L : Set Bits} (hL : L ∈ NP) :
    ∃ f : Bits → Bits, PurePoly f ∧ ∀ x : Bits, x ∈ L ↔ f x ∈ SAT := by
  obtain ⟨e, V, he, hV, hstrict, hspec⟩ := inNPO_exists_strict_exp_verifier hL
  obtain ⟨pc⟩ := purePoly_of_inFPO_emptyOracle hV
  let comp := pc.toComputer
  obtain ⟨k_time, hk_time, htime⟩ := poly_le_pow_add_two comp.time
  let d := max (e + 1) (clog2 (maxDepth comp.tm) + (e + 2) * k_time)
  let spec : TableauSpec := {
    tm := comp.tm
    finΓ := pc.machine.finiteAlphabet
    inputAlphabet := comp.inputAlphabet
    outputAlphabet := comp.outputAlphabet
    e := e
    he := he
    d := d
    hd := by omega }
  refine ⟨spec.cookLevinFn, purePoly_cookLevinFn spec, fun x => ?_⟩
  -- Show spec.computesOn V x
  have hcomp : spec.computesOn V x := by
    intro w hw
    let z := pairCode x w
    let out := comp.outputsFun z
    obtain ⟨n, hn, hrun⟩ := microStep_simulates_run comp.tm out.evals_in_steps
    -- Bound n ≤ spec.TOf x
    have hm := TableauSpec.mOf_pos x
    have hx : x.length + 2 ≤ 2 ^ TableauSpec.mOf x := le_two_pow_clog2 (by omega)
    have hpow_m : 2 ^ TableauSpec.mOf x ≤ 2 ^ spec.bwOf x := by
      apply Nat.pow_le_pow_right (by omega)
      unfold TableauSpec.bwOf; nlinarith
    have hz_len : z.length + 2 ≤ 2 ^ ((e + 2) * TableauSpec.mOf x) := by
      have h1 : z.length + 2 ≤ 4 * 2 ^ spec.bwOf x := by
        simp only [z, pairCode_length]; omega
      calc z.length + 2 ≤ 4 * 2 ^ (e * TableauSpec.mOf x) := h1
        _ = 2 ^ (e * TableauSpec.mOf x + 2) := by rw [pow_add]; ring
        _ ≤ 2 ^ ((e + 2) * TableauSpec.mOf x) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    have htime_le : out.steps ≤ 2 ^ ((e + 2) * k_time * TableauSpec.mOf x) := by
      calc out.steps ≤ comp.time.eval z.length := out.steps_le_m
        _ ≤ (z.length + 2) ^ k_time := htime z.length
        _ ≤ (2 ^ ((e + 2) * TableauSpec.mOf x)) ^ k_time := Nat.pow_le_pow_left hz_len k_time
        _ = 2 ^ ((e + 2) * k_time * TableauSpec.mOf x) := by rw [← pow_mul]; ring_nf
    have hmd_le : maxDepth comp.tm ≤ 2 ^ (clog2 (maxDepth comp.tm) * TableauSpec.mOf x) := by
      have hmd1 : 1 ≤ maxDepth comp.tm := by unfold maxDepth; omega
      calc maxDepth comp.tm ≤ 2 ^ clog2 (maxDepth comp.tm) := le_two_pow_clog2 hmd1
        _ ≤ 2 ^ (clog2 (maxDepth comp.tm) * TableauSpec.mOf x) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ hm)
    have hn_le_T : n ≤ spec.TOf x := by
      have h1 : n ≤ 2 ^ (d * TableauSpec.mOf x) := by
        calc n ≤ maxDepth comp.tm * out.steps := hn
          _ ≤ 2 ^ (clog2 (maxDepth comp.tm) * TableauSpec.mOf x) *
              2 ^ ((e + 2) * k_time * TableauSpec.mOf x) := Nat.mul_le_mul hmd_le htime_le
          _ = 2 ^ ((clog2 (maxDepth comp.tm) + (e + 2) * k_time) * TableauSpec.mOf x) := by
              rw [← pow_add, ← Nat.add_mul]
          _ ≤ 2 ^ (d * TableauSpec.mOf x) :=
              Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (le_max_right _ _))
      have h2 : spec.TOf x = 4 * 2 ^ (d * TableauSpec.mOf x) - 1 := by
        unfold TableauSpec.TOf TableauSpec.btOf
        have : 2 ^ (d * TableauSpec.mOf x + 2) = 4 * 2 ^ (d * TableauSpec.mOf x) := by
          rw [pow_add]; ring
        rw [this]
      have h3 : 1 ≤ 2 ^ (d * TableauSpec.mOf x) := Nat.one_le_two_pow
      omega
    obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hn_le_T
    rw [hrem, Nat.add_comm, Function.iterate_add_apply]
    change ((microStep comp.tm)^[rem] ((microStep comp.tm)^[n]
      (liftCfg comp.tm (initList comp.tm (z.map comp.inputAlphabet.symm))))).2 comp.tm.k₁ = _
    have hrun' : (microStep comp.tm)^[n]
        (liftCfg comp.tm (initList comp.tm (z.map comp.inputAlphabet.symm))) =
        liftCfg comp.tm (haltList comp.tm ([V z].map comp.outputAlphabet.symm)) := hrun
    rw [hrun']
    change ((microStep comp.tm)^[rem] ((none, comp.tm.initialState),
      (haltList comp.tm ([V z].map comp.outputAlphabet.symm)).stk)).2 comp.tm.k₁ = _
    rw [microStep_iterate_halted]
    simp [haltList, z, spec]
  constructor
  · intro hx
    rw [hspec x] at hx
    rcases hx with ⟨w, hw, hVw⟩
    exact spec.cookLevin_complete V x hcomp ⟨w, le_trans hw (spec.le_two_pow_bw x), hVw⟩
  · intro hsat
    obtain ⟨w, _, hVw⟩ := spec.cookLevin_sound V x hcomp hsat
    rw [hspec x]
    exact ⟨w, hstrict x w hVw, hVw⟩

/-- **`SAT ∈ P ↔ P = NP`**: immediate corollary of `sat_in_np`, `po_subset_npo`,
`np_reduces_sat`, and `InFPO.composePrePost`. -/
theorem sat_in_p_iff_p_eq_np : SAT ∈ P ↔ P = NP := by
  constructor
  · intro hSAT
    apply Set.Subset.antisymm (po_subset_npo emptyOracle)
    intro L hL
    obtain ⟨f, hf, hred⟩ := np_reduces_sat hL
    obtain ⟨dSAT, hdSAT_spec, hdSAT_fp⟩ := hSAT
    refine ⟨dSAT ∘ f, fun x => (hred x).trans (hdSAT_spec (f x)), ?_⟩
    have hcomp := InFPO.composePrePost hf hdSAT_fp purePoly_id
    exact inFPO_of_fp_eq (fun x => rfl) hcomp
  · intro hEq
    rw [hEq]
    exact sat_in_np

end Mathproof.FortnowGrochow

