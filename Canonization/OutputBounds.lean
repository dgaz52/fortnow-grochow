module

public import Canonization.Basic
public import PlanarHom.OracleAccounting
public import PlanarHom.OracleReductionComposition
public import PlanarHom.OracleSubstitution
public import PlanarHom.ConstantMachines

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Output-Length Bounds and No-Query Oracle Machine Lifting

This file establishes:
1. **Lemma 1.1 (Bit-Oracle Transducer Output-Length Bound)**: every `OracleTM2`
   computation satisfies an explicit stack-length bound linear in its charged bit
   cost, yielding polynomial output-length bounds for all polynomial-time Turing
   reductions and all functions in `FP^A`.
2. **No-query `OracleTM2` lifting (`PurePoly`)**: oracle-free polynomial-time
   `OracleTM2` computers are oracle-irrelevant, lift into `FP^A` for every
   oracle `A`, and project to Mathlib's `FP`. Conversely, `FP^∅ ⊆ FP` via
   `PlanarHom.OracleSubstitution`.
-/

set_option backward.isDefEq.respectTransparency false

namespace Mathproof.FortnowGrochow

open PlanarHom.Complexity

/-! ### Section 1: Stack-Length and Output-Length Bounds -/

/-- Along any `OracleTM2` run, every stack grows by at most
`(machinePushBound m.core.tm + 1) * cost` symbols. -/
theorem run_stack_length_le {m : OracleTM2} {oracle : Bits → Bits}
    {c d : m.Cfg} {steps cost : ℕ} {qs : OracleTM2.Transcript}
    (hr : m.Run oracle c d steps cost qs) (N : ℕ) (hN : ∀ k, (c.stk k).length ≤ N) :
    ∀ k, (d.stk k).length ≤
      N + (PlanarHom.MachineComposition.machinePushBound m.core.tm + 1) * cost := by
  induction hr generalizing N with
  | refl c =>
      intro k
      simpa using hN k
  | @ordinary c d e steps cost qs hn ht hr ih =>
      have hN' : ∀ k, (d.stk k).length ≤
          N + PlanarHom.MachineComposition.machinePushBound m.core.tm :=
        PlanarHom.MachineComposition.step_length_le m.core.tm ht N hN
      intro k
      have hk := ih (N + PlanarHom.MachineComposition.machinePushBound m.core.tm) hN' k
      simp only [Nat.mul_add, Nat.mul_one] at hk ⊢
      omega
  | @query c e steps cost qs next hq hr ih =>
      have hN' : ∀ k, ((m.answerCfg oracle c next).stk k).length ≤
          N + (oracle (m.queryWord c)).length := by
        intro k
        by_cases hk : k = m.answerStack
        · subst k
          simp only [OracleTM2.answerCfg, Function.update_self, List.length_map]
          omega
        · simpa [OracleTM2.answerCfg, Function.update_of_ne hk] using
            (hN k).trans (Nat.le_add_right N (oracle (m.queryWord c)).length)
      intro k
      have hk := ih (N + (oracle (m.queryWord c)).length) hN' k
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at hk ⊢
      omega

/-- Every `Polynomial ℕ` is bounded above by `C * (n + 1) ^ k` with `1 ≤ C` and `1 ≤ k`. -/
theorem natPolynomial_le_const_mul_pow (p : Polynomial ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℕ, p.eval n ≤ C * (n + 1) ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      obtain ⟨Cp, hCp, kp, hkp, hp⟩ := ihp
      obtain ⟨Cq, hCq, kq, hkq, hq⟩ := ihq
      refine ⟨Cp + Cq, by omega, max kp kq, le_trans hkp (le_max_left _ _), fun n => ?_⟩
      rw [Polynomial.eval_add, Nat.add_mul]
      have h1 : p.eval n ≤ Cp * (n + 1) ^ max kp kq :=
        (hp n).trans (Nat.mul_le_mul_left Cp (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)))
      have h2 : q.eval n ≤ Cq * (n + 1) ^ max kp kq :=
        (hq n).trans (Nat.mul_le_mul_left Cq (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)))
      exact Nat.add_le_add h1 h2
  | monomial m a =>
      refine ⟨a + 1, Nat.succ_pos _, m + 1, Nat.succ_pos _, fun n => ?_⟩
      rw [Polynomial.eval_monomial]
      have hpow : n ^ m ≤ (n + 1) ^ (m + 1) :=
        (Nat.pow_le_pow_left (Nat.le_succ n) m).trans
          (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ m))
      exact Nat.mul_le_mul (Nat.le_succ a) hpow

/-- **Lemma 1.1 (Output-Length Bound for Turing Reductions)**: every function
computed by a `PolyTimeTuringReduction` has polynomially bounded output length. -/
theorem output_length_le_poly {oracle f : Bits → Bits}
    (r : PolyTimeTuringReduction f oracle) :
    ∃ C : ℕ, 1 ≤ C ∧ ∃ k : ℕ, 1 ≤ k ∧ ∀ z : Bits, (f z).length ≤ C * (z.length + 1) ^ k := by
  let B := PlanarHom.MachineComposition.machinePushBound r.machine.core.tm + 1
  let p : Polynomial ℕ := Polynomial.X + Polynomial.C B * r.time
  obtain ⟨C, hC, k, hk, hp⟩ := natPolynomial_le_const_mul_pow p
  refine ⟨C, hC, k, hk, fun z => ?_⟩
  obtain ⟨steps, cost, qs, hr, hcost⟩ := r.computes z
  have hinit : ∀ s, ((r.machine.initial z).stk s).length ≤ z.length :=
    PlanarHom.OracleReductionComposition.initial_length r.machine z
  have hfinal := run_stack_length_le hr z.length hinit r.machine.core.tm.k₁
  have hlen : ((r.machine.final (f z)).stk r.machine.core.tm.k₁).length = (f z).length := by
    simp [OracleTM2.final, Turing.haltList]
  rw [hlen] at hfinal
  have hpeval : z.length + B * cost ≤ p.eval z.length := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left B hcost) z.length
  exact hfinal.trans (hpeval.trans (hp z.length))

/-- **Lemma 1.1 (Bit-Oracle Transducer Output-Length Bound)**: every `f ∈ FP^A`
satisfies `|f(z)| ≤ C · (|z| + 1)^k` for constants `C, k ≥ 1`. -/
theorem bitOracle_output_length_bound {A : Oracle} {f : Bits → Bits}
    (hf : InFPO A f) :
    ∃ C : ℕ, 1 ≤ C ∧ ∃ k : ℕ, 1 ≤ k ∧ ∀ z : Bits, (f z).length ≤ C * (z.length + 1) ^ k := by
  obtain ⟨r⟩ := hf
  exact output_length_le_poly r

/-! ### Section 2: No-Query `OracleTM2` Lifting (`PurePoly`) -/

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

private theorem continuation_none_of_no_queries {m : OracleTM2}
    (hno : ∀ l, m.request l = none) (c : m.Cfg) :
    m.continuation c = none := by
  cases hl : c.l <;> simp [OracleTM2.continuation, hl, hno]

/-- A no-query `OracleTM2` produces the empty transcript on every run. -/
theorem run_qs_nil_of_no_queries {m : OracleTM2} (hno : ∀ l, m.request l = none)
    {oracle : Bits → Bits} {c d : m.Cfg} {steps cost : ℕ} {qs : OracleTM2.Transcript}
    (hr : m.Run oracle c d steps cost qs) : qs = [] := by
  induction hr with
  | refl => rfl
  | ordinary _ _ _ ih => exact ih
  | @query c _ _ _ _ next hq _ _ =>
      rw [continuation_none_of_no_queries hno c] at hq
      cases hq

/-- Runs of a no-query `OracleTM2` are completely independent of the oracle. -/
theorem run_oracle_irrelevant {m : OracleTM2} (hno : ∀ l, m.request l = none)
    {oracle₁ oracle₂ : Bits → Bits} {c d : m.Cfg} {steps cost : ℕ}
    {qs : OracleTM2.Transcript}
    (hr : m.Run oracle₁ c d steps cost qs) :
    m.Run oracle₂ c d steps cost qs := by
  induction hr with
  | refl c => exact OracleTM2.Run.refl c
  | ordinary hn ht _ ih => exact OracleTM2.Run.ordinary hn ht ih
  | @query c _ _ _ _ next hq _ _ =>
      rw [continuation_none_of_no_queries hno c] at hq
      cases hq

/-- A no-query `PurePolyComputer` yields a `PolyTimeTuringReduction` relative to
any oracle. -/
def PurePoly.toReduction {f : Bits → Bits} (c : PurePolyComputer f) (oracle : Bits → Bits) :
    PolyTimeTuringReduction f oracle where
  machine := c.machine
  time := c.time
  computes x := by
    obtain ⟨steps, cost, qs, hr, ht⟩ := c.computes x
    exact ⟨steps, cost, qs, run_oracle_irrelevant c.noQueries hr, ht⟩

/-- Every `PurePoly` function lies in `FP^A` for every oracle `A`. -/
theorem PurePoly.inFPO {f : Bits → Bits} (hf : PurePoly f) (A : Oracle) : InFPO A f := by
  obtain ⟨c⟩ := hf
  exact ⟨PurePoly.toReduction c (bitOracle A)⟩

/-- Every `PurePoly` function lies in Mathlib's `FP`. -/
theorem PurePoly.fp {f : Bits → Bits} (hf : PurePoly f) :
    FP BitEncoding.bits BitEncoding.bits f := by
  obtain ⟨c⟩ := hf
  exact (PurePoly.toReduction c (fun _ => [])).fp_of_no_queries c.noQueries

private theorem iterate_bind_none {α : Type*} (step : α → Option α) (n : ℕ) :
    (flip Option.bind step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih

/-- Any bounded iteration of `m.core.tm.step` on a no-query `OracleTM2` lifts
to a charged `OracleTM2.Run` with empty transcript and `cost = steps`. -/
theorem run_of_iterate_step {m : OracleTM2} (hno : ∀ l, m.request l = none)
    (oracle : Bits → Bits) {c d : m.Cfg} {n : ℕ}
    (h : (flip Option.bind m.core.tm.step)^[n] (some c) = some d) :
    m.Run oracle c d n n [] := by
  induction n generalizing c with
  | zero =>
      simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h
      subst h
      exact OracleTM2.Run.refl c
  | succ n ih =>
      rw [Function.iterate_succ_apply] at h
      change (flip Option.bind m.core.tm.step)^[n] (m.core.tm.step c) = some d at h
      cases hs : m.core.tm.step c with
      | none =>
          rw [hs, iterate_bind_none] at h
          cases h
      | some c' =>
          rw [hs] at h
          exact OracleTM2.Run.ordinary (continuation_none_of_no_queries hno c) hs (ih h)

/-- Any Mathlib `TM2ComputableInPolyTime` on `Bits` whose stack alphabets are
finite lifts directly to a `PurePolyComputer`. -/
def PurePolyComputer.ofFinAlphabetComputer {f : Bits → Bits}
    (c : Turing.TM2ComputableInPolyTime BitEncoding.bits.encode BitEncoding.bits.encode f)
    (hfin : ∀ k, Fintype (c.tm.Γ k)) :
    PurePolyComputer f where
  machine := {
    core := c.toTM2ComputableAux
    finiteAlphabet := hfin
    queryStack := c.tm.k₀
    answerStack := c.tm.k₀
    queryAlphabet := c.inputAlphabet
    answerAlphabet := c.inputAlphabet
    request := fun _ => none }
  noQueries := fun _ => rfl
  time := c.time
  computes x := by
    let out := c.outputsFun x
    refine ⟨out.steps, out.steps, [], ?_, out.steps_le_m⟩
    exact run_of_iterate_step (fun _ => rfl) (fun _ => []) out.evals_in_steps

/-- The identity function `id : Bits → Bits` is in `PurePoly`. -/
theorem purePoly_id : PurePoly id := by
  refine ⟨PurePolyComputer.ofFinAlphabetComputer
    (Turing.idComputableInPolyTime BitEncoding.bits.encode) ?_⟩
  intro k
  exact inferInstanceAs (Fintype Bool)

/-- Every constant function `fun _ => w` on `Bits` is in `PurePoly`. -/
theorem purePoly_const (w : Bits) : PurePoly (fun _ => w) := by
  refine ⟨PurePolyComputer.ofFinAlphabetComputer
    (PlanarHom.ConstantMachines.computer BitEncoding.bits BitEncoding.bits w) ?_⟩
  intro k
  exact inferInstanceAs (Fintype Bool)

/-- `id ∈ FP^A` for every oracle `A`. -/
theorem inFPO_id (A : Oracle) : InFPO A id :=
  purePoly_id.inFPO A

/-- Every constant function `fun _ => w` lies in `FP^A` for every oracle `A`. -/
theorem inFPO_const (A : Oracle) (w : Bits) : InFPO A (fun _ => w) :=
  (purePoly_const w).inFPO A

/-- The bit-oracle `bitOracle A` itself lies in `FP^A`. -/
theorem inFPO_bitOracle (A : Oracle) : InFPO A (bitOracle A) :=
  ⟨directQueryReduction (bitOracle A) 1 (fun x => by simp [bitOracle])⟩

/-- Every function in `FP^∅` lies in Mathlib's `FP` (via oracle substitution
with the constant `[false]` machine). -/
theorem fp_of_inFPO_emptyOracle {f : Bits → Bits} (hf : InFPO emptyOracle f) :
    FP BitEncoding.bits BitEncoding.bits f :=
  hf.fp (fp_const BitEncoding.bits BitEncoding.bits [false])

/-- Transitivity of `FP^A` under polynomial-time Turing reductions. -/
theorem inFPO_trans {A : Oracle} {f g : Bits → Bits}
    (hfg : TuringReduces f g) (hg : InFPO A g) : InFPO A f :=
  hfg.trans hg

/-- Pointwise equality preserves `InFPO A`. -/
theorem inFPO_of_fp_eq {A : Oracle} {f g : Bits → Bits}
    (h : ∀ x, f x = g x) (hg : InFPO A g) : InFPO A f := by
  rwa [show f = g from funext h]

end Mathproof.FortnowGrochow
