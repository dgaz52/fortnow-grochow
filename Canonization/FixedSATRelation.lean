module

public import Canonization.Basic
public import Canonization.ArithmeticBounds
public import Canonization.OutputBounds
public import Canonization.Encodings
public import Canonization.OracleCombinators
public import Canonization.Inclusions
public import Canonization.ShortlexSearch
public import Canonization.PureMachines1
public import Canonization.PureMachines2
public import Canonization.SATCore
public import Canonization.FixedSATDefs

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Fixed SAT Equivalence Relation `R_SAT`: Complexity & Witness Extraction

Proves the core fibre, complexity, and witness-extraction theorems for `R_SAT` and `f_SAT`:

1. Exact fibre characterization (`f_SAT_satAnchor`, `f_SAT_satWitness`,
   `f_SAT_eq_false_header_iff`) and finiteness of every equivalence class (`R_SAT_finite_class`).
2. `PurePoly` computability of `f_SAT` (`purePoly_f_SAT`), membership `R_SAT ∈ Ker`
   (`R_SAT_in_ker`), and `PurePoly` computability of fixed-exponent anchors
   `fun x => satAnchor x d` (`purePoly_satAnchor`).
3. Polynomial-time SAT decision and witness extraction from any `FP` canonical form for `R_SAT`
   (`R_SAT_canonizer_extracts_witness`).
4. Equivalence with `SAT ∈ P` (`R_SAT_in_cf_imp_sat_in_p`, `p_eq_np_imp_R_SAT_in_cf`).
-/

set_option backward.isDefEq.respectTransparency false

namespace Mathproof.FortnowGrochow

open PlanarHom.Complexity
open Turing Turing.TM2

/-! ## Section 1: Exact Fibre Characterization & Finiteness -/

theorem f_SAT_satAnchor (x : Bits) {d : ℕ} (hd : 1 ≤ d) :
    f_SAT (satAnchor x d) = false :: header x d := by
  unfold satAnchor f_SAT
  simp [parseHeader_header_append, hd]

theorem f_SAT_satWitness (x : Bits) {d : ℕ} (hd : 1 ≤ d) {w : Bits}
    (hw : w.length ≤ x.length) (hsat : evalSAT x w = true) :
    f_SAT (satWitness x d w) = false :: header x d := by
  unfold satWitness witness f_SAT
  simp [parseHeader_header_append, hd, hw, hsat]

theorem f_SAT_eq_false_header_iff (z x : Bits) {d : ℕ} (hd : 1 ≤ d) :
    f_SAT z = false :: header x d ↔
      z = satAnchor x d ∨
        ∃ w, w.length ≤ x.length ∧ evalSAT x w = true ∧ z = satWitness x d w := by
  constructor
  · intro hz
    cases z with
    | nil =>
        simp [f_SAT] at hz
    | cons b rest =>
        cases b with
        | false =>
            simp only [f_SAT] at hz
            cases hph : parseHeader rest with
            | none => simp [hph] at hz
            | some t =>
                rcases t with ⟨x', d', tail⟩
                simp only [hph] at hz
                split at hz
                · rename_i hcond
                  rcases hcond with ⟨hd', hzero, hlen⟩
                  simp only [List.cons.injEq, true_and] at hz
                  obtain ⟨hx', hd'eq⟩ := header_injective hz
                  subst hx'; subst hd'eq
                  have hrest : rest = header x' d' ++ tail :=
                    (parseHeader_eq_some_iff rest x' d' tail).mp hph
                  have htail : tail = List.replicate (satPadLen x'.length d') false := by
                    rw [← hlen]
                    exact (isAllZero_eq_true_iff tail).mp hzero
                  left
                  simp [satAnchor, hrest, htail]
                · simp at hz
        | true =>
            simp only [f_SAT] at hz
            cases hph : parseHeader rest with
            | none => simp [hph] at hz
            | some t =>
                rcases t with ⟨x', d', w⟩
                simp only [hph] at hz
                split at hz
                · rename_i hcond
                  rcases hcond with ⟨hd', hw, hsat⟩
                  simp only [List.cons.injEq, true_and] at hz
                  obtain ⟨hx', hd'eq⟩ := header_injective hz
                  subst hx'; subst hd'eq
                  have hrest : rest = header x' d' ++ w :=
                    (parseHeader_eq_some_iff rest x' d' w).mp hph
                  right
                  exact ⟨w, hw, hsat, by simp [satWitness, witness, hrest]⟩
                · simp at hz
  · rintro (rfl | ⟨w, hw, hsat, rfl⟩)
    · exact f_SAT_satAnchor x hd
    · exact f_SAT_satWitness x hd hw hsat

private theorem f_SAT_eq_true_cons_imp {y z : Bits} (h : f_SAT y = true :: z) : y = z := by
  cases y with
  | nil =>
      simp only [f_SAT, List.cons.injEq, true_and] at h
      exact h
  | cons b rest =>
      cases b with
      | false =>
          simp only [f_SAT] at h
          cases hph : parseHeader rest with
          | none =>
              simp only [hph, List.cons.injEq, true_and] at h
              exact h
          | some t =>
              rcases t with ⟨x', d', tail⟩
              simp only [hph] at h
              split at h
              · simp at h
              · simp only [List.cons.injEq, true_and] at h
                exact h
      | true =>
          simp only [f_SAT] at h
          cases hph : parseHeader rest with
          | none =>
              simp only [hph, List.cons.injEq, true_and] at h
              exact h
          | some t =>
              rcases t with ⟨x', d', w⟩
              simp only [hph] at h
              split at h
              · simp at h
              · simp only [List.cons.injEq, true_and] at h
                exact h

private theorem f_SAT_cases (z : Bits) :
    (∃ x d, 1 ≤ d ∧ f_SAT z = false :: header x d) ∨ f_SAT z = true :: z := by
  cases z with
  | nil => exact Or.inr rfl
  | cons b rest =>
      cases b with
      | false =>
          simp only [f_SAT]
          cases hph : parseHeader rest with
          | none => exact Or.inr rfl
          | some t =>
              rcases t with ⟨x, d, tail⟩
              by_cases hc : 1 ≤ d ∧ isAllZero tail = true ∧ tail.length = satPadLen x.length d
              · exact Or.inl ⟨x, d, hc.1, by simp [hc]⟩
              · exact Or.inr (by simp [hc])
      | true =>
          simp only [f_SAT]
          cases hph : parseHeader rest with
          | none => exact Or.inr rfl
          | some t =>
              rcases t with ⟨x, d, w⟩
              by_cases hc : 1 ≤ d ∧ w.length ≤ x.length ∧ evalSAT x w = true
              · exact Or.inl ⟨x, d, hc.1, by simp [hc]⟩
              · exact Or.inr (by simp [hc])

private theorem finite_bits_length_le (n : ℕ) : Set.Finite { w : Bits | w.length ≤ n } := by
  induction n with
  | zero =>
      have hsub : { w : Bits | w.length ≤ 0 } ⊆ {[]} := by
        intro w hw
        simp only [Set.mem_setOf_eq, Nat.le_zero, List.length_eq_zero_iff] at hw
        exact hw
      exact (Set.finite_singleton []).subset hsub
  | succ n ih =>
      have hsub : { w : Bits | w.length ≤ n + 1 } ⊆
          ({[]} ∪ (fun u => false :: u) '' { w : Bits | w.length ≤ n }) ∪
            (fun u => true :: u) '' { w : Bits | w.length ≤ n } := by
        intro w hw
        cases w with
        | nil => exact Or.inl (Or.inl rfl)
        | cons b u =>
            simp only [Set.mem_setOf_eq, List.length_cons, Nat.add_le_add_iff_right] at hw
            cases b with
            | false => exact Or.inl (Or.inr ⟨u, hw, rfl⟩)
            | true => exact Or.inr ⟨u, hw, rfl⟩
      exact (((Set.finite_singleton []).union (ih.image _)).union (ih.image _)).subset hsub

theorem R_SAT_finite_class (z : Bits) : Set.Finite { y | R_SAT z y } := by
  rcases f_SAT_cases z with ⟨x, d, hd, hz⟩ | hz
  · have hsub : { y | R_SAT z y } ⊆
        {satAnchor x d} ∪ (fun w => satWitness x d w) '' { w : Bits | w.length ≤ x.length } := by
      intro y hy
      have hfy : f_SAT y = false :: header x d := hy.symm.trans hz
      rcases (f_SAT_eq_false_header_iff y x hd).mp hfy with rfl | ⟨w, hw, _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w, hw, rfl⟩
    exact ((Set.finite_singleton _).union ((finite_bits_length_le x.length).image _)).subset hsub
  · have hsub : { y | R_SAT z y } ⊆ {z} := by
      intro y hy
      have hfy : f_SAT y = true :: z := hy.symm.trans hz
      exact f_SAT_eq_true_cons_imp hfy
    exact (Set.finite_singleton z).subset hsub

/-! ## Section 2: Generic Unary `2 ^ Nat.clog 2 n` Doubling Subroutine -/

section CeilPow2Subroutine

/-- Configuration of the 4 distinct stacks used by the unary `2 ^ ⌈log₂ n⌉` doubling loop. -/
structure CeilPow2Stacks (K : Type) where
  target : K
  base : K
  tTmp : K
  bTmp : K

structure CeilPow2Stacks.Distinct {K : Type} (P : CeilPow2Stacks K) : Prop where
  target_base : P.target ≠ P.base
  target_tTmp : P.target ≠ P.tTmp
  target_bTmp : P.target ≠ P.bTmp
  base_tTmp : P.base ≠ P.tTmp
  base_bTmp : P.base ≠ P.bTmp
  tTmp_bTmp : P.tTmp ≠ P.bTmp

def CeilPow2Stacks.mem {K : Type} (P : CeilPow2Stacks K) (k : K) : Prop :=
  k = P.target ∨ k = P.base ∨ k = P.tTmp ∨ k = P.bTmp

structure CeilPow2Labels (Λ : Type) where
  lCmp : Λ
  lRestT : Λ
  lDouble : Λ
  lRestB : Λ
  lClearT : Λ
  lDone : Λ

structure CeilPow2Prog {K Λ : Type} (P : CeilPow2Stacks K) (L : CeilPow2Labels Λ)
    (m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool)) : Prop where
  hCmp : m L.lCmp =
    .pop P.target (fun _ a => a)
      (.branch Option.isSome
        (.pop P.base (fun _ a => a)
          (.branch Option.isSome
            (.push P.tTmp (fun _ => false)
              (.push P.bTmp (fun _ => false) (.goto (fun _ => L.lCmp))))
            (.push P.target (fun _ => false) (.goto (fun _ => L.lRestT)))))
        (.goto (fun _ => L.lRestB)))
  hRestT : m L.lRestT = transferStmt P.tTmp P.target L.lRestT L.lDouble
  hDouble : m L.lDouble =
    .pop P.bTmp (fun _ a => a)
      (.branch Option.isSome
        (.push P.base (fun _ => false)
          (.push P.base (fun _ => false) (.goto (fun _ => L.lDouble))))
        (.goto (fun _ => L.lCmp)))
  hRestB : m L.lRestB = transferStmt P.bTmp P.base L.lRestB L.lClearT
  hClearT : m L.lClearT = clearStmt P.tTmp L.lClearT L.lDone

private theorem runs_ceilPow2_double {K Λ : Type} [DecidableEq K]
    {P : CeilPow2Stacks K} (hd : P.Distinct) {L : CeilPow2Labels Λ}
    {m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool)} (hp : CeilPow2Prog P L m)
    (v : Option Bool) (S : K → Bits) :
    Runs m ⟨some L.lDouble, v, S⟩
      ⟨some L.lCmp, none,
        Function.update (Function.update S P.bTmp []) P.base
          (List.replicate (2 * (S P.bTmp).length) false ++ S P.base)⟩
      ((S P.bTmp).length + 1) := by
  generalize hxs : S P.bTmp = xs
  induction xs generalizing v S with
  | nil =>
      apply Runs.step
      simp only [step, hp.hDouble, stepAux, hxs, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, List.length_nil, Nat.mul_zero, List.replicate_zero,
        List.nil_append]
      congr 2
      funext k
      by_cases hkb : k = P.base
      · subst hkb; simp [hd.base_bTmp]
      · by_cases hkbt : k = P.bTmp
        · subst hkbt; simp [hxs, hd.base_bTmp.symm]
        · simp [hkb, hkbt]
  | cons a as ih =>
      let S' := Function.update (Function.update S P.bTmp as) P.base (false :: false :: S P.base)
      have h1 : Runs m ⟨some L.lDouble, v, S⟩ ⟨some L.lDouble, some a, S'⟩ 1 := by
        apply Runs.step
        simp [step, hp.hDouble, stepAux, hxs, hd.base_bTmp, S']
      have h2 := ih (some a) S' (by simp [S', hd.base_bTmp.symm])
      have heq : Function.update (Function.update S' P.bTmp []) P.base
          (List.replicate (2 * as.length) false ++ S' P.base) =
          Function.update (Function.update S P.bTmp []) P.base
            (List.replicate (2 * (a :: as).length) false ++ S P.base) := by
        funext k
        by_cases hkb : k = P.base
        · subst hkb
          simp only [S', Function.update_self, List.length_cons]
          have hrep : List.replicate (2 * (as.length + 1)) false =
              List.replicate (2 * as.length) false ++ [false, false] := by
            rw [show 2 * (as.length + 1) = 2 * as.length + 2 by omega, List.replicate_add]; rfl
          rw [hrep, List.append_assoc]; rfl
        · by_cases hkbt : k = P.bTmp
          · subst hkbt; simp [S', hkb]
          · simp [S', hkb, hkbt]
      rw [heq] at h2
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans h2

private theorem runs_ceilPow2_cmp {K Λ : Type} [DecidableEq K]
    {P : CeilPow2Stacks K} (hd : P.Distinct) {L : CeilPow2Labels Λ}
    {m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool)} (hp : CeilPow2Prog P L m)
    (v : Option Bool) (S : K → Bits) :
    if (S P.base).length < (S P.target).length then
      ∃ S', Runs m ⟨some L.lCmp, v, S⟩ ⟨some L.lRestT, none, S'⟩ ((S P.base).length + 1) ∧
        (S' P.target).length = (S P.target).length - (S P.base).length ∧
        S' P.base = [] ∧
        (S' P.tTmp).length = (S P.tTmp).length + (S P.base).length ∧
        (S' P.bTmp).length = (S P.bTmp).length + (S P.base).length ∧
        (∀ k, ¬ P.mem k → S' k = S k)
    else
      ∃ S', Runs m ⟨some L.lCmp, v, S⟩ ⟨some L.lRestB, none, S'⟩ ((S P.target).length + 1) ∧
        S' P.target = [] ∧
        (S' P.base).length = (S P.base).length - (S P.target).length ∧
        (S' P.tTmp).length = (S P.tTmp).length + (S P.target).length ∧
        (S' P.bTmp).length = (S P.bTmp).length + (S P.target).length ∧
        (∀ k, ¬ P.mem k → S' k = S k) := by
  generalize ht : S P.target = tList
  induction tList generalizing v S with
  | nil =>
      rw [if_neg (by simp)]
      refine ⟨S, ?_, ht, by simp, by simp, by simp, fun _ _ => rfl⟩
      apply Runs.step
      simp only [step, hp.hCmp, stepAux, ht, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      congr 2; funext k
      by_cases hk : k = P.target
      · subst hk; simp [ht]
      · simp [hk]
  | cons a ts ih =>
      cases hb : S P.base with
      | nil =>
          rw [if_pos (by simp)]
          let S₁ := Function.update S P.target (false :: ts)
          refine ⟨S₁, ?_, by simp [S₁], by simp [S₁, hd.target_base.symm, hb],
            by simp [S₁, hd.target_tTmp.symm], by simp [S₁, hd.target_bTmp.symm], ?_⟩
          · apply Runs.step
            simp only [step, hp.hCmp, stepAux, ht, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons, Function.update_of_ne hd.target_base.symm, hb,
              List.head?_nil, Option.isSome_none, Bool.cond_false, List.tail_nil, S₁]
            congr 2; funext k
            by_cases hk1 : k = P.target
            · subst hk1; simp [hd.target_base]
            · by_cases hk2 : k = P.base
              · subst hk2; simp [hb, hk1]
              · simp [hk1, hk2]
          · intro k hk
            simp only [CeilPow2Stacks.mem, not_or] at hk
            simp [S₁, hk.1]
      | cons b bs =>
          let S₁ := Function.update
            (Function.update
              (Function.update
                (Function.update S P.target ts)
                P.base bs)
              P.tTmp (false :: S P.tTmp))
            P.bTmp (false :: S P.bTmp)
          have h1 : Runs m ⟨some L.lCmp, v, S⟩ ⟨some L.lCmp, some b, S₁⟩ 1 := by
            apply Runs.step
            simp only [step, hp.hCmp, stepAux, ht, List.head?_cons, Option.isSome_some,
              Bool.cond_true, List.tail_cons, Function.update_of_ne hd.target_base.symm, hb]
            congr 2; funext k
            by_cases h1 : k = P.bTmp
            · subst h1; simp [S₁, hd.target_bTmp.symm, hd.base_bTmp.symm, hd.tTmp_bTmp.symm]
            · by_cases h2 : k = P.tTmp
              · subst h2; simp [S₁, hd.target_tTmp.symm, hd.base_tTmp.symm, h1]
              · simp [S₁, h1, h2]
          have hS₁_t : S₁ P.target = ts := by
            simp [S₁, hd.target_base, hd.target_tTmp, hd.target_bTmp]
          have hS₁_b : S₁ P.base = bs := by
            simp [S₁, hd.base_tTmp, hd.base_bTmp]
          have hS₁_tt : S₁ P.tTmp = false :: S P.tTmp := by
            simp [S₁, hd.tTmp_bTmp]
          have hS₁_bt : S₁ P.bTmp = false :: S P.bTmp := by
            simp [S₁]
          have hrec := ih (some b) S₁ hS₁_t
          by_cases hlt : bs.length < ts.length
          · have hlt' : (b :: bs).length < (a :: ts).length := by simp; omega
            rw [if_pos hlt']
            rw [hS₁_b, if_pos hlt] at hrec
            obtain ⟨S', hr, ht', hb', htt', hbt', hoth'⟩ := hrec
            refine ⟨S', ?_, ?_, hb', ?_, ?_, ?_⟩
            · simpa [hS₁_b, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans hr
            · rw [ht']; simp
            · rw [htt', hS₁_tt]; simp; omega
            · rw [hbt', hS₁_bt]; simp; omega
            · intro k hk
              rw [hoth' k hk]
              simp only [CeilPow2Stacks.mem, not_or] at hk
              simp [S₁, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
          · have hlt' : ¬ (b :: bs).length < (a :: ts).length := by simp; omega
            rw [if_neg hlt']
            rw [hS₁_b, if_neg hlt] at hrec
            obtain ⟨S', hr, ht', hb', htt', hbt', hoth'⟩ := hrec
            refine ⟨S', ?_, ht', ?_, ?_, ?_, ?_⟩
            · simpa [hS₁_t, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans hr
            · rw [hb']; simp
            · rw [htt', hS₁_tt]; simp; omega
            · rw [hbt', hS₁_bt]; simp; omega
            · intro k hk
              rw [hoth' k hk]
              simp only [CeilPow2Stacks.mem, not_or] at hk
              simp [S₁, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]

private theorem runs_ceilPow2_aux {K Λ : Type} [DecidableEq K]
    {P : CeilPow2Stacks K} (hd : P.Distinct) {L : CeilPow2Labels Λ}
    {m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool)} (hp : CeilPow2Prog P L m)
    (n : ℕ) (hn : 1 ≤ n) :
    ∀ (rem k : ℕ) (v : Option Bool) (S : K → Bits),
      k + rem = Nat.clog 2 n →
      (S P.target).length = n →
      (S P.base).length = 2 ^ k →
      S P.tTmp = [] → S P.bTmp = [] →
      ∃ S' steps, Runs m ⟨some L.lCmp, v, S⟩ ⟨some L.lDone, none, S'⟩ steps ∧
        steps ≤ (rem + 1) * (3 * n + 3) ∧
        S' P.target = [] ∧
        (S' P.base).length = 2 ^ Nat.clog 2 n ∧
        S' P.tTmp = [] ∧ S' P.bTmp = [] ∧
        (∀ k, ¬ P.mem k → S' k = S k) := by
  intro rem
  induction rem with
  | zero =>
      intro k v S hk ht hb htt hbt
      have hk_eq : k = Nat.clog 2 n := by omega
      have hge : n ≤ 2 ^ k := by
        rw [hk_eq]
        exact Nat.le_pow_clog (by decide : 1 < 2) n
      have hcmp := runs_ceilPow2_cmp hd hp v S
      rw [if_neg (by omega)] at hcmp
      obtain ⟨S₁, h1, ht₁, hb₁, htt₁, hbt₁, hoth₁⟩ := hcmp
      have h2 := runs_transfer m P.bTmp P.base hd.base_bTmp.symm L.lRestB L.lClearT hp.hRestB none S₁
      let S₂ := Function.update (Function.update S₁ P.bTmp []) P.base ((S₁ P.bTmp).reverse ++ S₁ P.base)
      have h3 := runs_clear m P.tTmp L.lClearT L.lDone hp.hClearT none S₂
      let S₃ := Function.update S₂ P.tTmp []
      refine ⟨S₃, _, (h1.trans h2).trans h3, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hS₁_bt : (S₁ P.bTmp).length = n := by rw [hbt₁, hbt, ht]; simp
        have hS₂_tt : (S₂ P.tTmp).length = n := by
          simp [S₂, hd.base_tTmp.symm, hd.tTmp_bTmp, htt₁, htt, ht]
        rw [ht, hS₁_bt, hS₂_tt]
        omega
      · simp [S₃, S₂, hd.target_tTmp, hd.target_base, hd.target_bTmp, ht₁]
      · have hS₁_b : (S₁ P.base).length = 2 ^ Nat.clog 2 n - n := by rw [hb₁, hb, ht, hk_eq]
        have hS₁_bt : (S₁ P.bTmp).length = n := by rw [hbt₁, hbt, ht]; simp
        have hle_clog : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
        simp [S₃, S₂, hd.base_tTmp, hS₁_b, hS₁_bt]
        omega
      · simp [S₃]
      · simp [S₃, S₂, hd.tTmp_bTmp.symm, hd.base_bTmp.symm]
      · intro j hj
        simp only [CeilPow2Stacks.mem, not_or] at hj
        simp only [S₃, S₂, Function.update_of_ne hj.2.2.1, Function.update_of_ne hj.2.1,
          Function.update_of_ne hj.2.2.2]
        exact hoth₁ j (by simp [CeilPow2Stacks.mem, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2])
  | succ rem ih =>
      intro k v S hk ht hb htt hbt
      have hlt_pow : 2 ^ k < n := by
        by_contra hge
        push_neg at hge
        have hclog_le : Nat.clog 2 n ≤ k := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
        omega
      have hcmp := runs_ceilPow2_cmp hd hp v S
      rw [if_pos (by omega)] at hcmp
      obtain ⟨S₁, h1, ht₁, hb₁, htt₁, hbt₁, hoth₁⟩ := hcmp
      have h2 := runs_transfer m P.tTmp P.target hd.target_tTmp.symm L.lRestT L.lDouble hp.hRestT none S₁
      let S₂ := Function.update (Function.update S₁ P.tTmp []) P.target ((S₁ P.tTmp).reverse ++ S₁ P.target)
      have h3 := runs_ceilPow2_double hd hp none S₂
      let S₃ := Function.update (Function.update S₂ P.bTmp []) P.base
        (List.replicate (2 * (S₂ P.bTmp).length) false ++ S₂ P.base)
      have hS₁_tt : (S₁ P.tTmp).length = 2 ^ k := by rw [htt₁, htt, hb]; simp
      have hS₁_bt : (S₁ P.bTmp).length = 2 ^ k := by rw [hbt₁, hbt, hb]; simp
      have hS₂_bt : (S₂ P.bTmp).length = 2 ^ k := by
        simp [S₂, hd.target_bTmp.symm, hd.tTmp_bTmp.symm, hS₁_bt]
      have hS₃_t : (S₃ P.target).length = n := by
        simp [S₃, S₂, hd.target_base, hd.target_bTmp, hS₁_tt, ht₁, ht, hb]
        omega
      have hS₃_b : (S₃ P.base).length = 2 ^ (k + 1) := by
        simp [S₃, S₂, hd.target_base.symm, hd.base_tTmp, hb₁, hS₂_bt, pow_succ']
      have hS₃_tt : S₃ P.tTmp = [] := by
        simp [S₃, S₂, hd.base_tTmp.symm, hd.tTmp_bTmp, hd.target_tTmp.symm]
      have hS₃_bt : S₃ P.bTmp = [] := by
        simp [S₃, hd.base_bTmp.symm]
      obtain ⟨S', s', h4, hs', ht', hb', htt', hbt', hoth'⟩ :=
        ih (k + 1) none S₃ (by omega) hS₃_t hS₃_b hS₃_tt hS₃_bt
      refine ⟨S', _, ((h1.trans h2).trans h3).trans h4, ?_, ht', hb', htt', hbt', ?_⟩
      · rw [hb, hS₁_tt, hS₂_bt]
        have hmul : (rem + 1 + 1) * (3 * n + 3) = (rem + 1) * (3 * n + 3) + (3 * n + 3) := by ring
        omega
      · intro j hj
        rw [hoth' j hj]
        simp only [CeilPow2Stacks.mem, not_or] at hj
        simp only [S₃, S₂, Function.update_of_ne hj.2.1, Function.update_of_ne hj.2.2.2,
          Function.update_of_ne hj.1, Function.update_of_ne hj.2.2.1]
        exact hoth₁ j (by simp [CeilPow2Stacks.mem, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2])

/-- Full unary `2 ^ ⌈log₂ n⌉` run theorem: starting at `lCmp` with `(S target).length = n ≥ 1`,
`(S base).length = 1`, `S tTmp = []`, `S bTmp = []`, reaches `lDone` with
`(S' base).length = 2 ^ Nat.clog 2 n` in `≤ (n + 1) * (3 * n + 3)` steps. -/
private theorem runs_ceilPow2 {K Λ : Type} [DecidableEq K]
    {P : CeilPow2Stacks K} (hd : P.Distinct) {L : CeilPow2Labels Λ}
    {m : Λ → Stmt (fun _ : K => Bool) Λ (Option Bool)} (hp : CeilPow2Prog P L m)
    (v : Option Bool) (S : K → Bits)
    (hn : 1 ≤ (S P.target).length) (hb : (S P.base).length = 1)
    (htt : S P.tTmp = []) (hbt : S P.bTmp = []) :
    ∃ S' steps, Runs m ⟨some L.lCmp, v, S⟩ ⟨some L.lDone, none, S'⟩ steps ∧
      steps ≤ ((S P.target).length + 1) * (3 * (S P.target).length + 3) ∧
      S' P.target = [] ∧
      (S' P.base).length = 2 ^ Nat.clog 2 (S P.target).length ∧
      S' P.tTmp = [] ∧ S' P.bTmp = [] ∧
      (∀ k, ¬ P.mem k → S' k = S k) := by
  obtain ⟨S', steps, hr, hs, ht', hb', htt', hbt', hoth'⟩ :=
    runs_ceilPow2_aux hd hp (S P.target).length hn (Nat.clog 2 (S P.target).length) 0 v S
      (by omega) rfl (by simpa using hb) htt hbt
  refine ⟨S', steps, hr, ?_, ht', hb', htt', hbt', hoth'⟩
  have hclog_le : Nat.clog 2 (S P.target).length ≤ (S P.target).length :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (le_of_lt Nat.lt_two_pow_self)
  exact le_trans hs (Nat.mul_le_mul_right _ (by omega))

end CeilPow2Subroutine

/-! ## Section 3: `PurePoly (fun x => satAnchor x d)` -/

section SatAnchorMachine

inductive SatAncStack
  | io | xRev | xLen | target | base | bTmp | exp | acc | next | aTmp
  deriving DecidableEq, Fintype

inductive SatAncLabel
  | copyX | dblCmp | dblRestT | dblDouble | dblRestB | dblClearT
  | powInit | powMulLoop | powAddAcc | powRestoreAcc | powFin1 | powFin2 | powFin3
  | emitClearBase | emitAcc | emitUnaryD | emitX | emitZero | emitXLen | emitTag | halt
  deriving DecidableEq, Fintype

def satAncCeilStacks : CeilPow2Stacks SatAncStack where
  target := .target
  base := .base
  tTmp := .aTmp
  bTmp := .bTmp

private theorem satAncCeilStacks_distinct : satAncCeilStacks.Distinct where
  target_base := by decide
  target_tTmp := by decide
  target_bTmp := by decide
  base_tTmp := by decide
  base_bTmp := by decide
  tTmp_bTmp := by decide

def satAncCeilLabels : CeilPow2Labels SatAncLabel where
  lCmp := .dblCmp
  lRestT := .dblRestT
  lDouble := .dblDouble
  lRestB := .dblRestB
  lClearT := .dblClearT
  lDone := .powInit

def satAncProg (d : ℕ) : SatAncLabel → Stmt (fun _ : SatAncStack => Bool) SatAncLabel (Option Bool)
  | .copyX =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.push .xRev (fun v => v.getD false)
            (.push .xLen (fun _ => true)
              (.push .target (fun _ => false) (.goto (fun _ => .copyX)))))
          (.push .target (fun _ => false)
            (.push .target (fun _ => false)
              (.push .base (fun _ => false)
                (.push .acc (fun _ => false)
                  (pushRep .exp true d (.goto (fun _ => .dblCmp))))))))
  | .dblCmp =>
      .pop .target (fun _ a => a)
        (.branch Option.isSome
          (.pop .base (fun _ a => a)
            (.branch Option.isSome
              (.push .aTmp (fun _ => false)
                (.push .bTmp (fun _ => false) (.goto (fun _ => .dblCmp))))
              (.push .target (fun _ => false) (.goto (fun _ => .dblRestT)))))
          (.goto (fun _ => .dblRestB)))
  | .dblRestT => transferStmt .aTmp .target .dblRestT .dblDouble
  | .dblDouble =>
      .pop .bTmp (fun _ a => a)
        (.branch Option.isSome
          (.push .base (fun _ => false)
            (.push .base (fun _ => false) (.goto (fun _ => .dblDouble))))
          (.goto (fun _ => .dblCmp)))
  | .dblRestB => transferStmt .bTmp .base .dblRestB .dblClearT
  | .dblClearT => clearStmt .aTmp .dblClearT .powInit
  | .powInit =>
      .pop .exp (fun _ a => a)
        (.branch Option.isSome (.goto (fun _ => .powMulLoop)) (.goto (fun _ => .emitClearBase)))
  | .powMulLoop =>
      .pop .base (fun _ a => a)
        (.branch Option.isSome
          (.push .bTmp (fun _ => true) (.goto (fun _ => .powAddAcc)))
          (.goto (fun _ => .powFin1)))
  | .powAddAcc =>
      .pop .acc (fun _ a => a)
        (.branch Option.isSome
          (.push .aTmp (fun _ => false)
            (.push .next (fun _ => false) (.goto (fun _ => .powAddAcc))))
          (.goto (fun _ => .powRestoreAcc)))
  | .powRestoreAcc => transferStmt .aTmp .acc .powRestoreAcc .powMulLoop
  | .powFin1 => transferStmt .bTmp .base .powFin1 .powFin2
  | .powFin2 => clearStmt .acc .powFin2 .powFin3
  | .powFin3 => transferStmt .next .acc .powFin3 .powInit
  | .emitClearBase => clearStmt .base .emitClearBase .emitAcc
  | .emitAcc => transferStmt .acc .io .emitAcc .emitUnaryD
  | .emitUnaryD =>
      .push .io (fun _ => false)
        (pushRep .io true d (.goto (fun _ => .emitX)))
  | .emitX => transferStmt .xRev .io .emitX .emitZero
  | .emitZero => .push .io (fun _ => false) (.goto (fun _ => .emitXLen))
  | .emitXLen => transferStmt .xLen .io .emitXLen .emitTag
  | .emitTag => .push .io (fun _ => false) (.load (fun _ => none) (.goto (fun _ => .halt)))
  | .halt => .halt

private theorem satAncCeilProg (d : ℕ) :
    CeilPow2Prog satAncCeilStacks satAncCeilLabels (satAncProg d) where
  hCmp := rfl
  hRestT := rfl
  hDouble := rfl
  hRestB := rfl
  hClearT := rfl

private theorem satAnc_powAddAcc (d : ℕ) (v : Option Bool) (S : SatAncStack → Bits) :
    Runs (satAncProg d) ⟨some .powAddAcc, v, S⟩
      ⟨some .powRestoreAcc, none,
        Function.update
          (Function.update (Function.update S .acc [])
            .aTmp (List.replicate (S .acc).length false ++ S .aTmp))
          .next (List.replicate (S .acc).length false ++ S .next)⟩
      ((S .acc).length + 1) := by
  generalize hxs : S .acc = xs
  induction xs generalizing v S with
  | nil =>
      apply Runs.step
      simp only [step, satAncProg, stepAux, hxs, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, List.length_nil, List.replicate_zero, List.nil_append]
      congr 2; funext k; cases k <;> simp [hxs]
  | cons a as ih =>
      let S₁ := Function.update (Function.update (Function.update S .acc as)
        .aTmp (false :: S .aTmp)) .next (false :: S .next)
      have h1 : Runs (satAncProg d) ⟨some .powAddAcc, v, S⟩ ⟨some .powAddAcc, some a, S₁⟩ 1 := by
        apply Runs.step; simp [step, satAncProg, stepAux, hxs, S₁]
      have h2 := ih (some a) S₁ (by simp [S₁])
      have heq : Function.update (Function.update (Function.update S₁ .acc [])
            .aTmp (List.replicate as.length false ++ S₁ .aTmp))
          .next (List.replicate as.length false ++ S₁ .next) =
          Function.update (Function.update (Function.update S .acc [])
            .aTmp (List.replicate (a :: as).length false ++ S .aTmp))
          .next (List.replicate (a :: as).length false ++ S .next) := by
        funext k; cases k <;> simp [S₁, List.replicate_succ', List.append_assoc]
      rw [heq] at h2
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans h2

private theorem satAnc_powMulLoop (d : ℕ) (v : Option Bool) (S : SatAncStack → Bits)
    (haTmp : S .aTmp = []) :
    ∃ S', Runs (satAncProg d) ⟨some .powMulLoop, v, S⟩ ⟨some .powFin1, none, S'⟩
        ((S .base).length * (2 * (S .acc).length + 3) + 1) ∧
      S' .base = [] ∧
      (S' .bTmp).length = (S .bTmp).length + (S .base).length ∧
      (S' .acc).length = (S .acc).length ∧
      S' .aTmp = [] ∧
      S' .next = List.replicate ((S .base).length * (S .acc).length) false ++ S .next ∧
      (∀ k, k ≠ .base → k ≠ .bTmp → k ≠ .acc → k ≠ .aTmp → k ≠ .next → S' k = S k) := by
  generalize hb : S .base = bl
  induction bl generalizing v S with
  | nil =>
      refine ⟨S, ?_, hb, by simp, rfl, haTmp, by simp, fun _ _ _ _ _ _ => rfl⟩
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
      apply Runs.step
      simp only [step, satAncProg, stepAux, hb, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      congr 2; funext k; cases k <;> simp [hb]
  | cons b bs ih =>
      let S₁ := Function.update (Function.update S .base bs) .bTmp (true :: S .bTmp)
      have h1 : Runs (satAncProg d) ⟨some .powMulLoop, v, S⟩ ⟨some .powAddAcc, some b, S₁⟩ 1 := by
        apply Runs.step; simp [step, satAncProg, stepAux, hb, S₁]
      have h2 := satAnc_powAddAcc d (some b) S₁
      let S₂ := Function.update
        (Function.update (Function.update S₁ .acc [])
          .aTmp (List.replicate (S₁ .acc).length false ++ S₁ .aTmp))
        .next (List.replicate (S₁ .acc).length false ++ S₁ .next)
      have h3 := runs_transfer (satAncProg d) .aTmp .acc (by decide) .powRestoreAcc .powMulLoop rfl none S₂
      let S₃ := Function.update (Function.update S₂ .aTmp []) .acc ((S₂ .aTmp).reverse ++ S₂ .acc)
      have hS₁_acc : S₁ .acc = S .acc := by simp [S₁]
      have hS₁_aTmp : S₁ .aTmp = [] := by simp [S₁, haTmp]
      have hS₁_next : S₁ .next = S .next := by simp [S₁]
      have hS₃_base : S₃ .base = bs := by simp [S₃, S₂, S₁]
      have hS₃_bTmp : S₃ .bTmp = true :: S .bTmp := by simp [S₃, S₂, S₁]
      have hS₃_acc_len : (S₃ .acc).length = (S .acc).length := by simp [S₃, S₂, hS₁_acc, hS₁_aTmp]
      have hS₃_aTmp : S₃ .aTmp = [] := by simp [S₃]
      have hS₃_next : S₃ .next = List.replicate (S .acc).length false ++ S .next := by
        simp [S₃, S₂, hS₁_acc, hS₁_next]
      obtain ⟨S', h4, hb', hbt', ha', hat', hnx', hoth'⟩ := ih none S₃ hS₃_aTmp hS₃_base
      have hstep : 1 + ((S₁ .acc).length + 1) + ((S₂ .aTmp).length + 1) +
          (bs.length * (2 * (S₃ .acc).length + 3) + 1) =
          (bs.length + 1) * (2 * (S .acc).length + 3) + 1 := by
        simp only [S₂, Function.update_self, Function.update_of_ne, ne_eq, reduceCtorEq,
          not_false_eq_true, hS₁_acc, hS₁_aTmp, List.append_nil, List.length_replicate, hS₃_acc_len]
        ring
      refine ⟨S', ?_, hb', ?_, ?_, hat', ?_, ?_⟩
      · simpa [hstep] using ((h1.trans h2).trans h3).trans h4
      · rw [hbt', hS₃_bTmp]; simp; omega
      · rw [ha', hS₃_acc_len]
      · rw [hnx', hS₃_next, hS₃_acc_len, ← List.append_assoc, ← List.replicate_add]
        simp only [List.length_cons]
        rw [show (bs.length + 1) * (S .acc).length = bs.length * (S .acc).length + (S .acc).length by ring]
      · intro k hk1 hk2 hk3 hk4 hk5
        rw [hoth' k hk1 hk2 hk3 hk4 hk5]
        simp [S₃, S₂, S₁, hk1, hk2, hk3, hk4, hk5]

private theorem satAnc_powStep (d : ℕ) (v : Option Bool) (S : SatAncStack → Bits)
    (eb : Bool) (es : Bits) (hexp : S .exp = eb :: es)
    (hnext : S .next = []) (hbTmp : S .bTmp = []) (haTmp : S .aTmp = []) :
    ∃ S' steps, Runs (satAncProg d) ⟨some .powInit, v, S⟩ ⟨some .powInit, none, S'⟩ steps ∧
      steps = (S .base).length * (2 * (S .acc).length + 4) + (S .acc).length +
        (S .base).length * (S .acc).length + 5 ∧
      (S' .base).length = (S .base).length ∧
      S' .exp = es ∧
      S' .acc = List.replicate ((S .acc).length * (S .base).length) false ∧
      S' .next = [] ∧ S' .bTmp = [] ∧ S' .aTmp = [] ∧
      (∀ k, k ≠ .base → k ≠ .exp → k ≠ .acc → k ≠ .next → k ≠ .bTmp → k ≠ .aTmp → S' k = S k) := by
  let S₁ := Function.update S .exp es
  have h1 : Runs (satAncProg d) ⟨some .powInit, v, S⟩ ⟨some .powMulLoop, some eb, S₁⟩ 1 := by
    apply Runs.step; simp [step, satAncProg, stepAux, hexp, S₁]
  have hS₁_base : S₁ .base = S .base := by simp [S₁]
  have hS₁_acc : S₁ .acc = S .acc := by simp [S₁]
  have hS₁_next : S₁ .next = [] := by simp [S₁, hnext]
  have hS₁_bTmp : S₁ .bTmp = [] := by simp [S₁, hbTmp]
  have hS₁_aTmp : S₁ .aTmp = [] := by simp [S₁, haTmp]
  obtain ⟨S₂, h2, hb2, hbt2, ha2, hat2, hnx2, hoth2⟩ := satAnc_powMulLoop d (some eb) S₁ hS₁_aTmp
  have h3 := runs_transfer (satAncProg d) .bTmp .base (by decide) .powFin1 .powFin2 rfl none S₂
  let S₃ := Function.update (Function.update S₂ .bTmp []) .base ((S₂ .bTmp).reverse ++ S₂ .base)
  have h4 := runs_clear (satAncProg d) .acc .powFin2 .powFin3 rfl none S₃
  let S₄ := Function.update S₃ .acc []
  have h5 := runs_transfer (satAncProg d) .next .acc (by decide) .powFin3 .powInit rfl none S₄
  let S₅ := Function.update (Function.update S₄ .next []) .acc ((S₄ .next).reverse ++ S₄ .acc)
  have hS₂_bTmp_len : (S₂ .bTmp).length = (S .base).length := by
    rw [hbt2, hS₁_bTmp, hS₁_base]; simp
  have hS₂_next : S₂ .next = List.replicate ((S .base).length * (S .acc).length) false := by
    rw [hnx2, hS₁_base, hS₁_acc, hS₁_next, List.append_nil]
  have hS₃_acc_len : (S₃ .acc).length = (S .acc).length := by simp [S₃, ha2, hS₁_acc]
  have hS₄_next : S₄ .next = List.replicate ((S .base).length * (S .acc).length) false := by
    simp [S₄, S₃, hS₂_next]
  refine ⟨S₅, _, (((h1.trans h2).trans h3).trans h4).trans h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS₁_base, hS₁_acc, hS₂_bTmp_len, hS₃_acc_len, hS₄_next, List.length_replicate]; ring
  · simp [S₅, S₄, S₃, hb2, hS₂_bTmp_len]
  · simp only [S₅, S₄, S₃, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hoth2 .exp (by decide) (by decide) (by decide) (by decide) (by decide)]
    simp [S₁]
  · simp [S₅, S₄, S₃, hS₂_next, Nat.mul_comm]
  · simp [S₅]
  · simp [S₅, S₄, S₃]
  · simp [S₅, S₄, S₃, hat2]
  · intro k hk1 hk2 hk3 hk4 hk5 hk6
    simp only [S₅, S₄, S₃, Function.update_of_ne hk3, Function.update_of_ne hk4,
      Function.update_of_ne hk1, Function.update_of_ne hk5]
    rw [hoth2 k hk1 hk5 hk3 hk6 hk4]
    simp [S₁, hk2]

private theorem satAnc_pow (d j : ℕ) (v : Option Bool) (S : SatAncStack → Bits)
    (hb : 1 ≤ (S .base).length) (hexp : (S .exp).length = j)
    (hacc : S .acc = List.replicate (S .acc).length false)
    (hnext : S .next = []) (hbTmp : S .bTmp = []) (haTmp : S .aTmp = []) :
    ∃ S' steps, Runs (satAncProg d) ⟨some .powInit, v, S⟩ ⟨some .emitClearBase, none, S'⟩ steps ∧
      steps ≤ j * ((S .base).length * (3 * ((S .acc).length * (S .base).length ^ j) + 4) +
        (S .acc).length * (S .base).length ^ j + 5) + 1 ∧
      (S' .base).length = (S .base).length ∧
      S' .exp = [] ∧
      S' .acc = List.replicate ((S .acc).length * (S .base).length ^ j) false ∧
      S' .next = [] ∧ S' .bTmp = [] ∧ S' .aTmp = [] ∧
      (∀ k, k ≠ .base → k ≠ .exp → k ≠ .acc → k ≠ .next → k ≠ .bTmp → k ≠ .aTmp → S' k = S k) := by
  induction j generalizing v S with
  | zero =>
      have hexp0 : S .exp = [] := List.eq_nil_of_length_eq_zero hexp
      refine ⟨S, 1, ?_, by simp, rfl, hexp0, by simpa using hacc, hnext, hbTmp, haTmp,
        fun _ _ _ _ _ _ _ => rfl⟩
      apply Runs.step
      simp only [step, satAncProg, stepAux, hexp0, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil]
      congr 2; funext k; cases k <;> simp [hexp0]
  | succ j ih =>
      cases hexp_c : S .exp with
      | nil => rw [hexp_c] at hexp; simp at hexp
      | cons eb es =>
          have hes_len : es.length = j := by rw [hexp_c] at hexp; simp at hexp; exact hexp
          obtain ⟨S₁, s₁, h1, hs₁, hb₁, hexp₁, hacc₁, hnx₁, hbt₁, hat₁, hoth₁⟩ :=
            satAnc_powStep d v S eb es hexp_c hnext hbTmp haTmp
          obtain ⟨S₂, s₂, h2, hs₂, hb₂, hexp₂, hacc₂, hnx₂, hbt₂, hat₂, hoth₂⟩ :=
            ih none S₁ (by omega) (by rw [hexp₁]; exact hes_len)
              (by rw [hacc₁]; simp) hnx₁ hbt₁ hat₁
          have hacc₁_len : (S₁ .acc).length = (S .acc).length * (S .base).length := by
            rw [hacc₁]; simp
          have hpow_eq : (S₁ .acc).length * (S₁ .base).length ^ j =
              (S .acc).length * (S .base).length ^ (j + 1) := by
            rw [hacc₁_len, hb₁, pow_succ', ← Nat.mul_assoc]
          refine ⟨S₂, s₁ + s₂, h1.trans h2, ?_, hb₂.trans hb₁, hexp₂, ?_,
            hnx₂, hbt₂, hat₂, fun k h1 h2 h3 h4 h5 h6 =>
              (hoth₂ k h1 h2 h3 h4 h5 h6).trans (hoth₁ k h1 h2 h3 h4 h5 h6)⟩
          · rw [hpow_eq, hb₁] at hs₂
            have h1_le_pow : 1 ≤ (S .base).length ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
            have ha_le : (S .acc).length ≤ (S .acc).length * (S .base).length ^ (j + 1) :=
              Nat.le_mul_of_pos_right _ (by omega)
            have hstep1_le : s₁ ≤ (S .base).length * (3 * ((S .acc).length * (S .base).length ^ (j + 1)) + 4) +
                (S .acc).length * (S .base).length ^ (j + 1) + 5 := by
              rw [hs₁]
              have h1' : (S .base).length * (2 * (S .acc).length + 4) + (S .base).length * (S .acc).length =
                  (S .base).length * (3 * (S .acc).length + 4) := by ring
              have h2' : (S .base).length * (3 * (S .acc).length + 4) ≤
                  (S .base).length * (3 * ((S .acc).length * (S .base).length ^ (j + 1)) + 4) :=
                Nat.mul_le_mul_left _ (by omega)
              omega
            have hmul_succ : (j + 1) * ((S .base).length * (3 * ((S .acc).length * (S .base).length ^ (j + 1)) + 4) +
                (S .acc).length * (S .base).length ^ (j + 1) + 5) =
                j * ((S .base).length * (3 * ((S .acc).length * (S .base).length ^ (j + 1)) + 4) +
                (S .acc).length * (S .base).length ^ (j + 1) + 5) +
                ((S .base).length * (3 * ((S .acc).length * (S .base).length ^ (j + 1)) + 4) +
                (S .acc).length * (S .base).length ^ (j + 1) + 5) := by ring
            omega
          · rwa [hpow_eq] at hacc₂

def satAncStore (io xRev xLen target base bTmp exp acc next aTmp : Bits) :
    SatAncStack → Bits
  | .io => io
  | .xRev => xRev
  | .xLen => xLen
  | .target => target
  | .base => base
  | .bTmp => bTmp
  | .exp => exp
  | .acc => acc
  | .next => next
  | .aTmp => aTmp

private theorem satAnc_copyX_run (d : ℕ) (xs xRev xLen target : Bits) (v : Option Bool) :
    Runs (satAncProg d)
      ⟨some .copyX, v, satAncStore xs xRev xLen target [] [] [] [] [] []⟩
      ⟨some .dblCmp, none,
        satAncStore [] (xs.reverse ++ xRev) (List.replicate xs.length true ++ xLen)
          (List.replicate (xs.length + 2) false ++ target) [false] []
          (List.replicate d true) [false] [] []⟩
      (xs.length + 1) := by
  induction xs generalizing xRev xLen target v with
  | nil =>
      apply Runs.step
      simp only [step, satAncProg, stepAux, satAncStore, List.head?_nil, Option.isSome_none,
        Bool.cond_false, List.tail_nil, List.reverse_nil, List.nil_append, List.length_nil,
        List.replicate_zero]
      rw [stepAux_pushRep]
      simp only [stepAux]
      congr 2; funext k; cases k <;> simp [satAncStore]
  | cons b bs ih =>
      have h1 : Runs (satAncProg d)
          ⟨some .copyX, v, satAncStore (b :: bs) xRev xLen target [] [] [] [] [] []⟩
          ⟨some .copyX, some b,
            satAncStore bs (b :: xRev) (true :: xLen) (false :: target) [] [] [] [] [] []⟩ 1 := by
        apply Runs.step
        simp only [step, satAncProg, stepAux, satAncStore, List.head?_cons, Option.isSome_some,
          Option.getD_some, Bool.cond_true, List.tail_cons]
        congr 2; funext k; cases k <;> simp [satAncStore]
      have h2 := ih (b :: xRev) (true :: xLen) (false :: target) (some b)
      have heq : satAncStore [] (bs.reverse ++ b :: xRev)
            (List.replicate bs.length true ++ true :: xLen)
            (List.replicate (bs.length + 2) false ++ false :: target)
            [false] [] (List.replicate d true) [false] [] [] =
          satAncStore [] ((b :: bs).reverse ++ xRev)
            (List.replicate (b :: bs).length true ++ xLen)
            (List.replicate ((b :: bs).length + 2) false ++ target)
            [false] [] (List.replicate d true) [false] [] [] := by
        funext k; cases k <;> simp [satAncStore, List.reverse_cons, List.append_assoc,
          List.replicate_succ']
      rw [heq] at h2
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans h2

end SatAnchorMachine

/-- For any fixed `d : ℕ`, the anchor constructor `x ↦ satAnchor x d` is `PurePoly`. -/
theorem purePoly_satAnchor (d : ℕ) : PurePoly (fun x => satAnchor x d) := by
  let P : Polynomial ℕ :=
    Polynomial.C (16 * d + 20) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) ^ (d + 1) +
    Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C 30 * Polynomial.X + Polynomial.C 60
  refine ⟨mkPurePolyComputer .io .io .copyX (satAncProg d) P (fun x => ?_)⟩
  have hInit : Function.update (fun _ : SatAncStack => ([] : Bits)) .io x =
      satAncStore x [] [] [] [] [] [] [] [] [] := by
    funext k; cases k <;> rfl
  rw [hInit]
  -- Phase 1: copyX
  have h1 := satAnc_copyX_run d x [] [] [] none
  simp only [List.append_nil] at h1
  let S₁ := satAncStore [] x.reverse (List.replicate x.length true)
    (List.replicate (x.length + 2) false) [false] [] (List.replicate d true) [false] [] []
  -- Phase 2: ceilPow2
  obtain ⟨S₂, s₂, h2, hs₂, ht₂, hb₂, htt₂, hbt₂, hoth₂⟩ :=
    runs_ceilPow2 satAncCeilStacks_distinct (satAncCeilProg d) none S₁
      (by simp [satAncCeilStacks, S₁, satAncStore]) (by simp [satAncCeilStacks, S₁, satAncStore]) rfl rfl
  have hS₂_base : (S₂ .base).length = 2 ^ Nat.clog 2 (x.length + 2) := by
    simpa [satAncCeilStacks, S₁, satAncStore] using hb₂
  have hS₂_exp : S₂ .exp = List.replicate d true := by
    rw [hoth₂ .exp (by simp [CeilPow2Stacks.mem, satAncCeilStacks])]; rfl
  have hS₂_acc : S₂ .acc = [false] := by
    rw [hoth₂ .acc (by simp [CeilPow2Stacks.mem, satAncCeilStacks])]; rfl
  have hS₂_next : S₂ .next = [] := by
    rw [hoth₂ .next (by simp [CeilPow2Stacks.mem, satAncCeilStacks])]; rfl
  have hS₂_xRev : S₂ .xRev = x.reverse := by
    rw [hoth₂ .xRev (by simp [CeilPow2Stacks.mem, satAncCeilStacks])]; rfl
  have hS₂_xLen : S₂ .xLen = List.replicate x.length true := by
    rw [hoth₂ .xLen (by simp [CeilPow2Stacks.mem, satAncCeilStacks])]; rfl
  have hS₂_io : S₂ .io = [] := by
    rw [hoth₂ .io (by simp [CeilPow2Stacks.mem, satAncCeilStacks])]; rfl
  -- Phase 3: pow
  obtain ⟨S₃, s₃, h3, hs₃, hb₃, hexp₃, hacc₃, hnx₃, hbt₃, hat₃, hoth₃⟩ :=
    satAnc_pow d d none S₂ (by rw [hS₂_base]; exact Nat.one_le_two_pow)
      (by rw [hS₂_exp]; simp) (by rw [hS₂_acc]; rfl) hS₂_next hbt₂ htt₂
  have hS₃_acc : S₃ .acc = List.replicate (satPadLen x.length d) false := by
    rw [hacc₃, hS₂_acc, hS₂_base]
    simp only [List.length_singleton, Nat.one_mul, satPadLen]
    rw [Nat.pow_mul']
  have hS₃_base_len : (S₃ .base).length = 2 ^ Nat.clog 2 (x.length + 2) := by
    rw [hb₃, hS₂_base]
  -- Phase 4: emit
  have h4 := runs_clear (satAncProg d) .base .emitClearBase .emitAcc rfl none S₃
  let S₄ := Function.update S₃ .base []
  have h5 := runs_transfer (satAncProg d) .acc .io (by decide) .emitAcc .emitUnaryD rfl none S₄
  let S₅ := Function.update (Function.update S₄ .acc []) .io ((S₄ .acc).reverse ++ S₄ .io)
  have hS₄_acc : S₄ .acc = List.replicate (satPadLen x.length d) false := by simp [S₄, hS₃_acc]
  have hS₄_io : S₄ .io = [] := by
    simp only [S₄, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hoth₃ .io (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hS₂_io]
  have hS₅_io : S₅ .io = List.replicate (satPadLen x.length d) false := by
    simp [S₅, hS₄_acc, hS₄_io]
  have h6 : Runs (satAncProg d) ⟨some .emitUnaryD, none, S₅⟩
      ⟨some .emitX, none, Function.update S₅ .io (unary d ++ S₅ .io)⟩ 1 := by
    apply Runs.step
    simp only [step, satAncProg, stepAux]
    rw [stepAux_pushRep]
    simp only [stepAux]
    congr 2; funext k; cases k <;> simp [unary, List.append_assoc]
  let S₆ := Function.update S₅ .io (unary d ++ S₅ .io)
  have h7 := runs_transfer (satAncProg d) .xRev .io (by decide) .emitX .emitZero rfl none S₆
  let S₇ := Function.update (Function.update S₆ .xRev []) .io ((S₆ .xRev).reverse ++ S₆ .io)
  have hS₆_xRev : S₆ .xRev = x.reverse := by
    simp only [S₆, S₅, S₄, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hoth₃ .xRev (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hS₂_xRev]
  have h8 : Runs (satAncProg d) ⟨some .emitZero, none, S₇⟩
      ⟨some .emitXLen, none, Function.update S₇ .io (false :: S₇ .io)⟩ 1 := by
    apply Runs.step
    simp only [step, satAncProg, stepAux]
  let S₈ := Function.update S₇ .io (false :: S₇ .io)
  have h9 := runs_transfer (satAncProg d) .xLen .io (by decide) .emitXLen .emitTag rfl none S₈
  let S₉ := Function.update (Function.update S₈ .xLen []) .io ((S₈ .xLen).reverse ++ S₈ .io)
  have hS₈_xLen : S₈ .xLen = List.replicate x.length true := by
    simp only [S₈, S₇, S₆, S₅, S₄, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hoth₃ .xLen (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hS₂_xLen]
  have hS₉_eq : S₉ = Function.update (fun _ => []) .io (header x d ++ List.replicate (satPadLen x.length d) false) := by
    funext k
    cases k with
    | io =>
        change (S₈ .xLen).reverse ++ S₈ .io = header x d ++ List.replicate (satPadLen x.length d) false
        rw [hS₈_xLen]
        change (List.replicate x.length true).reverse ++ (false :: ((S₆ .xRev).reverse ++ (unary d ++ S₅ .io))) = _
        rw [hS₆_xRev, hS₅_io]
        simp [header, unary, List.append_assoc]
    | xRev => simp [S₉, S₈, S₇]
    | xLen => simp [S₉]
    | target =>
        simp only [S₉, S₈, S₇, S₆, S₅, S₄, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
        rw [hoth₃ .target (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact ht₂
    | base => simp [S₉, S₈, S₇, S₆, S₅, S₄]
    | bTmp => simp [S₉, S₈, S₇, S₆, S₅, S₄, hbt₃]
    | exp => simp [S₉, S₈, S₇, S₆, S₅, S₄, hexp₃]
    | acc => simp [S₉, S₈, S₇, S₆, S₅]
    | next => simp [S₉, S₈, S₇, S₆, S₅, S₄, hnx₃]
    | aTmp => simp [S₉, S₈, S₇, S₆, S₅, S₄, hat₃]
  have h10 : Runs (satAncProg d) ⟨some .emitTag, none, S₉⟩
      ⟨some .halt, none, Function.update (fun _ => []) .io (satAnchor x d)⟩ 1 := by
    rw [hS₉_eq]
    apply Runs.step
    simp only [step, satAncProg, stepAux, satAnchor]
    congr 2; funext k; cases k <;> simp
  have h11 : Runs (satAncProg d) ⟨some .halt, none, Function.update (fun _ => []) .io (satAnchor x d)⟩
      ⟨none, none, Function.update (fun _ => []) .io (satAnchor x d)⟩ 1 := by
    apply Runs.step; rfl
  refine ⟨_, (((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11, ?_⟩
  -- Polynomial time bound
  set B := 2 ^ Nat.clog 2 (x.length + 2)
  have hB_le : B ≤ 2 * x.length + 4 := by
    have hpos : 0 < Nat.clog 2 (x.length + 2) := Nat.clog_pos (by decide : 1 < 2) (by omega)
    have hlt' : 2 ^ (Nat.clog 2 (x.length + 2) - 1) < x.length + 2 :=
      Nat.pow_pred_clog_lt_self (b := 2) (x := x.length + 2) (by omega)
    have heq : B = 2 * 2 ^ (Nat.clog 2 (x.length + 2) - 1) := by
      dsimp only [B]
      conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ, Nat.mul_comm]
    omega
  set M := (2 * x.length + 4) ^ (d + 1)
  have hMpos : 1 ≤ M := Nat.one_le_pow (d + 1) (2 * x.length + 4) (by omega)
  have hBd_le : B ^ d ≤ M :=
    le_trans (Nat.pow_le_pow_left hB_le d)
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ d))
  have hBBd_le : B * B ^ d ≤ M := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_left hB_le (d + 1)
  have hB_le_M : B ≤ M :=
    le_trans (Nat.le_mul_of_pos_right B (Nat.one_le_pow d B (by dsimp [B]; exact Nat.one_le_two_pow))) hBBd_le
  have hpad_le : satPadLen x.length d ≤ M := by
    have : satPadLen x.length d = B ^ d := by
      unfold satPadLen; rw [Nat.pow_mul']
    omega
  have hs₂_le : s₂ ≤ 3 * x.length ^ 2 + 20 * x.length + 30 := by
    simp only [satAncCeilStacks, S₁, satAncStore, List.length_replicate] at hs₂
    have hring : (x.length + 2 + 1) * (3 * (x.length + 2) + 3) = 3 * x.length ^ 2 + 18 * x.length + 27 := by ring
    omega
  have hs₃_le : s₃ ≤ 16 * d * M + 1 := by
    rw [hS₂_base, hS₂_acc] at hs₃
    simp only [List.length_singleton, Nat.one_mul] at hs₃
    have hinner : B * (3 * B ^ d + 4) + B ^ d + 5 ≤ 16 * M := by
      have hm : B * (3 * B ^ d + 4) = 3 * (B * B ^ d) + 4 * B := by ring
      omega
    have hmul : d * (B * (3 * B ^ d + 4) + B ^ d + 5) ≤ 16 * d * M := by
      calc d * _ ≤ d * (16 * M) := Nat.mul_le_mul_left d hinner
        _ = 16 * d * M := by ring
    omega
  rw [hS₃_base_len, hS₄_acc, hS₆_xRev, hS₈_xLen]
  simp only [List.length_replicate, List.length_reverse, P, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  change _ ≤ (16 * d + 20) * M + 6 * x.length ^ 2 + 30 * x.length + 60
  have hdist : (16 * d + 20) * M = 16 * d * M + 20 * M := by ring
  have hB_eq : 2 ^ Nat.clog 2 (x.length + 2) = B := rfl
  omega

/-! ## Section 4: `PurePoly f_SAT` and `R_SAT ∈ Ker` -/

section FSatPrepMachine

def fSatBranch (z : Bits) : Bool :=
  match z with
  | true :: rest =>
      match parseHeader rest with
      | some (x, d, w) => decide (1 ≤ d ∧ w.length ≤ x.length)
      | none => false
  | _ => false

def fSatQuery (z : Bits) : Bits :=
  if fSatBranch z then step2Query z else []

def fSatPrepFn (z : Bits) : Bits :=
  fSatBranch z :: BitEncoding.frame (fSatQuery z) ++ z

inductive FSatPrepStack
  | io | zSave | xLen | xLenSave | dCnt | qRev
  deriving DecidableEq, Fintype

inductive FSatPrepLabel
  | copyZ | restoreZ | checkTag | readXLen | readX | readD | checkD | clearD | readW
  | okClearXLen | okRestoreZ | okPushZero | okEmitFrame | okPushTrue
  | failIo | failXLen | failXLenSave | failDCnt | failQRev | failRestoreZ | failPush
  | halt
  deriving DecidableEq, Fintype

def fSatPrepProg : FSatPrepLabel → Stmt (fun _ : FSatPrepStack => Bool) FSatPrepLabel (Option Bool)
  | .copyZ => dupStmt .io .zSave .qRev .copyZ .restoreZ
  | .restoreZ => transferStmt .qRev .io .restoreZ .checkTag
  | .checkTag =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .readXLen))
            (.goto (fun _ => .failIo)))
          (.goto (fun _ => .failIo)))
  | .readXLen =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .xLen (fun _ => true)
              (.push .xLenSave (fun _ => true)
                (.push .qRev (fun _ => true) (.goto (fun _ => .readXLen)))))
            (.push .qRev (fun _ => false) (.goto (fun _ => .readX))))
          (.goto (fun _ => .failIo)))
  | .readX =>
      .pop .xLen (fun _ a => a)
        (.branch Option.isSome
          (.pop .io (fun _ a => a)
            (.branch Option.isSome
              (.push .qRev (fun v => v.getD false) (.goto (fun _ => .readX)))
              (.goto (fun _ => .failIo))))
          (.goto (fun _ => .readD)))
  | .readD =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .dCnt (fun _ => true) (.goto (fun _ => .readD)))
            (.goto (fun _ => .checkD)))
          (.goto (fun _ => .failIo)))
  | .checkD =>
      .pop .dCnt (fun _ a => a)
        (.branch Option.isSome
          (.goto (fun _ => .clearD))
          (.goto (fun _ => .failIo)))
  | .clearD => clearStmt .dCnt .clearD .readW
  | .readW =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.push .qRev (fun v => v.getD false)
            (.pop .xLenSave (fun _ a => a)
              (.branch Option.isSome
                (.goto (fun _ => .readW))
                (.goto (fun _ => .failIo)))))
          (.goto (fun _ => .okClearXLen)))
  | .okClearXLen => clearStmt .xLenSave .okClearXLen .okRestoreZ
  | .okRestoreZ => transferStmt .zSave .io .okRestoreZ .okPushZero
  | .okPushZero => .push .io (fun _ => false) (.goto (fun _ => .okEmitFrame))
  | .okEmitFrame => frameEmitStmt .qRev .io .okEmitFrame .okPushTrue
  | .okPushTrue => .push .io (fun _ => true) (.load (fun _ => none) (.goto (fun _ => .halt)))
  | .failIo => clearStmt .io .failIo .failXLen
  | .failXLen => clearStmt .xLen .failXLen .failXLenSave
  | .failXLenSave => clearStmt .xLenSave .failXLenSave .failDCnt
  | .failDCnt => clearStmt .dCnt .failDCnt .failQRev
  | .failQRev => clearStmt .qRev .failQRev .failRestoreZ
  | .failRestoreZ => transferStmt .zSave .io .failRestoreZ .failPush
  | .failPush =>
      .push .io (fun _ => false)
        (.push .io (fun _ => false) (.load (fun _ => none) (.goto (fun _ => .halt))))
  | .halt => .halt

def fSatPrepStore (io zSave xLen xLenSave dCnt qRev : Bits) : FSatPrepStack → Bits
  | .io => io
  | .zSave => zSave
  | .xLen => xLen
  | .xLenSave => xLenSave
  | .dCnt => dCnt
  | .qRev => qRev

private theorem fSatPrep_halt (v : Bits) :
    Runs fSatPrepProg ⟨some .halt, none, Function.update (fun _ => []) .io v⟩
      ⟨none, none, Function.update (fun _ => []) .io v⟩ 1 := by
  apply Runs.step; rfl

private theorem fSatPrep_fail (v : Option Bool) (z : Bits) (S : FSatPrepStack → Bits)
    (hz : S .zSave = z.reverse) :
    ∃ steps, Runs fSatPrepProg ⟨some .failIo, v, S⟩
      ⟨none, none, Function.update (fun _ => []) .io (false :: false :: z)⟩ steps ∧
      steps = (S .io).length + (S .xLen).length + (S .xLenSave).length +
        (S .dCnt).length + (S .qRev).length + z.length + 8 := by
  have h1 := runs_clear fSatPrepProg .io .failIo .failXLen rfl v S
  let S₁ := Function.update S .io []
  have h2 := runs_clear fSatPrepProg .xLen .failXLen .failXLenSave rfl none S₁
  let S₂ := Function.update S₁ .xLen []
  have h3 := runs_clear fSatPrepProg .xLenSave .failXLenSave .failDCnt rfl none S₂
  let S₃ := Function.update S₂ .xLenSave []
  have h4 := runs_clear fSatPrepProg .dCnt .failDCnt .failQRev rfl none S₃
  let S₄ := Function.update S₃ .dCnt []
  have h5 := runs_clear fSatPrepProg .qRev .failQRev .failRestoreZ rfl none S₄
  let S₅ := Function.update S₄ .qRev []
  have h6 := runs_transfer fSatPrepProg .zSave .io (by decide) .failRestoreZ .failPush rfl none S₅
  let S₆ := Function.update (Function.update S₅ .zSave []) .io ((S₅ .zSave).reverse ++ S₅ .io)
  have hS₅_zSave : S₅ .zSave = z.reverse := by simp [S₅, S₄, S₃, S₂, S₁, hz]
  have hS₅_io : S₅ .io = [] := by simp [S₅, S₄, S₃, S₂, S₁]
  have hS₆_eq : S₆ = Function.update (fun _ => []) .io z := by
    funext k
    dsimp only [S₆]
    rw [hS₅_zSave, hS₅_io]
    cases k <;> simp [S₅, S₄, S₃, S₂, S₁]
  have h7 : Runs fSatPrepProg ⟨some .failPush, none, S₆⟩
      ⟨some .halt, none, Function.update (fun _ => []) .io (false :: false :: z)⟩ 1 := by
    rw [hS₆_eq]
    apply Runs.step
    simp only [step, fSatPrepProg, stepAux]
    congr 2; funext k; cases k <;> simp
  refine ⟨_, ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans
    (fSatPrep_halt _), ?_⟩
  rw [hS₅_zSave]
  simp only [S₄, S₃, S₂, S₁, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
    List.length_reverse]
  omega

private theorem fSatPrep_readXLen (bs z acc : Bits) (v : Option Bool) :
    match parseUnary bs with
    | some (n, rest) =>
        ∃ k, k ≤ bs.length + 1 ∧ n + rest.length ≤ bs.length ∧
          Runs fSatPrepProg
            ⟨some .readXLen, v, fSatPrepStore bs z.reverse acc acc [] acc⟩
            ⟨some .readX, some false,
              fSatPrepStore rest z.reverse (List.replicate n true ++ acc)
                (List.replicate n true ++ acc) [] (false :: (List.replicate n true ++ acc))⟩ k
    | none =>
        ∃ k, k ≤ 4 * bs.length + 3 * acc.length + z.length + 15 ∧
          Runs fSatPrepProg
            ⟨some .readXLen, v, fSatPrepStore bs z.reverse acc acc [] acc⟩
            ⟨none, none, Function.update (fun _ => []) .io (false :: false :: z)⟩ k := by
  induction bs generalizing acc v with
  | nil =>
      simp only [parseUnary]
      have h1 : Runs fSatPrepProg ⟨some .readXLen, v, fSatPrepStore [] z.reverse acc acc [] acc⟩
          ⟨some .failIo, none, fSatPrepStore [] z.reverse acc acc [] acc⟩ 1 := by
        apply Runs.step; simp [step, fSatPrepProg, stepAux, fSatPrepStore]
      obtain ⟨kf, hf, hkf⟩ := fSatPrep_fail none z (fSatPrepStore [] z.reverse acc acc [] acc) rfl
      refine ⟨1 + kf, ?_, h1.trans hf⟩
      simp only [fSatPrepStore, List.length_nil] at hkf ⊢; omega
  | cons b rest ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          refine ⟨1, by simp, by simp, ?_⟩
          apply Runs.step
          simp only [step, fSatPrepProg, stepAux, fSatPrepStore, List.head?_cons, List.tail_cons,
            Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
            List.replicate_zero, List.nil_append]
          congr 2; funext k; cases k <;> simp [fSatPrepStore]
      | true =>
          have h1 : Runs fSatPrepProg
              ⟨some .readXLen, v, fSatPrepStore (true :: rest) z.reverse acc acc [] acc⟩
              ⟨some .readXLen, some true,
                fSatPrepStore rest z.reverse (true :: acc) (true :: acc) [] (true :: acc)⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPrepProg, stepAux, fSatPrepStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true]
            congr 2; funext k; cases k <;> simp [fSatPrepStore]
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

private theorem fSatPrep_readX (n : ℕ) (rest z xLenSave qRev : Bits) (v : Option Bool) :
    if n ≤ rest.length then
      Runs fSatPrepProg
        ⟨some .readX, v, fSatPrepStore rest z.reverse (List.replicate n true) xLenSave [] qRev⟩
        ⟨some .readD, none, fSatPrepStore (rest.drop n) z.reverse [] xLenSave [] ((rest.take n).reverse ++ qRev)⟩
        (n + 1)
    else
      ∃ k, k ≤ n + 2 * rest.length + xLenSave.length + qRev.length + z.length + 15 ∧
        Runs fSatPrepProg
          ⟨some .readX, v, fSatPrepStore rest z.reverse (List.replicate n true) xLenSave [] qRev⟩
          ⟨none, none, Function.update (fun _ => []) .io (false :: false :: z)⟩ k := by
  induction n generalizing rest qRev v with
  | zero =>
      simp only [Nat.zero_le, ↓reduceIte, List.replicate_zero, List.drop_zero, List.take_zero,
        List.reverse_nil, List.nil_append]
      apply Runs.step
      simp only [step, fSatPrepProg, stepAux, fSatPrepStore, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 2; funext k; cases k <;> rfl
  | succ n ih =>
      cases rest with
      | nil =>
          simp only [List.length_nil]
          rw [if_neg (by omega)]
          have h1 : Runs fSatPrepProg
              ⟨some .readX, v, fSatPrepStore [] z.reverse (List.replicate (n + 1) true) xLenSave [] qRev⟩
              ⟨some .failIo, none, fSatPrepStore [] z.reverse (List.replicate n true) xLenSave [] qRev⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPrepProg, stepAux, fSatPrepStore, List.replicate_succ, List.head?_cons,
              List.tail_cons, Option.isSome_some, Bool.cond_true, Function.update_of_ne,
              ne_eq, reduceCtorEq, not_false_eq_true, List.head?_nil, List.tail_nil,
              Option.isSome_none, Bool.cond_false]
            congr 2; funext k; cases k <;> simp [fSatPrepStore]
          obtain ⟨kf, hf, hkf⟩ := fSatPrep_fail none z
            (fSatPrepStore [] z.reverse (List.replicate n true) xLenSave [] qRev) rfl
          refine ⟨1 + kf, ?_, h1.trans hf⟩
          simp only [fSatPrepStore, List.length_nil, List.length_replicate] at hkf ⊢; omega
      | cons b bs =>
          have h1 : Runs fSatPrepProg
              ⟨some .readX, v, fSatPrepStore (b :: bs) z.reverse (List.replicate (n + 1) true) xLenSave [] qRev⟩
              ⟨some .readX, some b, fSatPrepStore bs z.reverse (List.replicate n true) xLenSave [] (b :: qRev)⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPrepProg, stepAux, fSatPrepStore, List.replicate_succ, List.head?_cons,
              List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true,
              Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
            congr 2; funext k; cases k <;> simp [fSatPrepStore]
          have hrec := ih bs (b :: qRev) (some b)
          by_cases hle : n ≤ bs.length
          · have hle' : n + 1 ≤ (b :: bs).length := by simp; omega
            simp only [hle, hle', ↓reduceIte] at hrec ⊢
            simpa [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons,
              List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans hrec
          · have hle' : ¬ n + 1 ≤ (b :: bs).length := by simp; omega
            simp only [hle, hle', ↓reduceIte] at hrec ⊢
            obtain ⟨k, hk, hrun⟩ := hrec
            refine ⟨1 + k, ?_, h1.trans hrun⟩
            simp only [List.length_cons] at hk ⊢; omega

private theorem fSatPrep_readD (bs z xLenSave dAcc qRev : Bits) (v : Option Bool) :
    match parseUnary bs with
    | some (d, tail) =>
        ∃ k, k ≤ bs.length + 1 ∧ d + tail.length ≤ bs.length ∧
          Runs fSatPrepProg
            ⟨some .readD, v, fSatPrepStore bs z.reverse [] xLenSave dAcc qRev⟩
            ⟨some .checkD, some false,
              fSatPrepStore tail z.reverse [] xLenSave (List.replicate d true ++ dAcc) qRev⟩ k
    | none =>
        ∃ k, k ≤ 2 * bs.length + xLenSave.length + dAcc.length + qRev.length + z.length + 15 ∧
          Runs fSatPrepProg
            ⟨some .readD, v, fSatPrepStore bs z.reverse [] xLenSave dAcc qRev⟩
            ⟨none, none, Function.update (fun _ => []) .io (false :: false :: z)⟩ k := by
  induction bs generalizing dAcc v with
  | nil =>
      simp only [parseUnary]
      have h1 : Runs fSatPrepProg ⟨some .readD, v, fSatPrepStore [] z.reverse [] xLenSave dAcc qRev⟩
          ⟨some .failIo, none, fSatPrepStore [] z.reverse [] xLenSave dAcc qRev⟩ 1 := by
        apply Runs.step; simp [step, fSatPrepProg, stepAux, fSatPrepStore]
      obtain ⟨kf, hf, hkf⟩ := fSatPrep_fail none z
        (fSatPrepStore [] z.reverse [] xLenSave dAcc qRev) rfl
      refine ⟨1 + kf, ?_, h1.trans hf⟩
      simp only [fSatPrepStore, List.length_nil] at hkf ⊢; omega
  | cons b rest ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          refine ⟨1, by simp, by simp, ?_⟩
          apply Runs.step
          simp only [step, fSatPrepProg, stepAux, fSatPrepStore, List.head?_cons, List.tail_cons,
            Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
            List.replicate_zero, List.nil_append]
          congr 2; funext k; cases k <;> rfl
      | true =>
          have h1 : Runs fSatPrepProg
              ⟨some .readD, v, fSatPrepStore (true :: rest) z.reverse [] xLenSave dAcc qRev⟩
              ⟨some .readD, some true, fSatPrepStore rest z.reverse [] xLenSave (true :: dAcc) qRev⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPrepProg, stepAux, fSatPrepStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true]
            congr 2; funext k; cases k <;> rfl
          have hrec := ih (true :: dAcc) (some true)
          cases hu : parseUnary rest with
          | none =>
              simp only [parseUnary, hu, Option.map_none] at hrec ⊢
              obtain ⟨k, hk, hrun⟩ := hrec
              refine ⟨1 + k, ?_, h1.trans hrun⟩
              simp only [List.length_cons] at hk ⊢; omega
          | some p =>
              rcases p with ⟨d, tail⟩
              simp only [parseUnary, hu, Option.map_some] at hrec ⊢
              obtain ⟨k, hk, hlen, hrun⟩ := hrec
              refine ⟨1 + k, by simp; omega, by simp; omega, ?_⟩
              have heq : List.replicate d true ++ (true :: dAcc) =
                  List.replicate (d + 1) true ++ dAcc := by
                rw [List.replicate_succ', List.append_assoc, List.singleton_append]
              rw [heq] at hrun
              exact h1.trans hrun

private theorem fSatPrep_readW (w z xLenSave qRev : Bits) (v : Option Bool) :
    if w.length ≤ xLenSave.length then
      Runs fSatPrepProg
        ⟨some .readW, v, fSatPrepStore w z.reverse [] xLenSave [] qRev⟩
        ⟨some .okClearXLen, none,
          fSatPrepStore [] z.reverse [] (xLenSave.drop w.length) [] (w.reverse ++ qRev)⟩
        (w.length + 1)
    else
      ∃ k, k ≤ 2 * w.length + xLenSave.length + qRev.length + z.length + 15 ∧
        Runs fSatPrepProg
          ⟨some .readW, v, fSatPrepStore w z.reverse [] xLenSave [] qRev⟩
          ⟨none, none, Function.update (fun _ => []) .io (false :: false :: z)⟩ k := by
  induction w generalizing xLenSave qRev v with
  | nil =>
      simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.drop_zero, List.reverse_nil, List.nil_append]
      apply Runs.step
      simp only [step, fSatPrepProg, stepAux, fSatPrepStore, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 2; funext k; cases k <;> rfl
  | cons b ws ih =>
      cases xLenSave with
      | nil =>
          simp only [List.length_nil, List.length_cons]
          rw [if_neg (by omega)]
          have h1 : Runs fSatPrepProg
              ⟨some .readW, v, fSatPrepStore (b :: ws) z.reverse [] [] [] qRev⟩
              ⟨some .failIo, none, fSatPrepStore ws z.reverse [] [] [] (b :: qRev)⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPrepProg, stepAux, fSatPrepStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true, Function.update_of_ne,
              ne_eq, reduceCtorEq, not_false_eq_true, List.head?_nil, List.tail_nil,
              Option.isSome_none, Bool.cond_false]
            congr 2; funext k; cases k <;> simp [fSatPrepStore]
          obtain ⟨kf, hf, hkf⟩ := fSatPrep_fail none z
            (fSatPrepStore ws z.reverse [] [] [] (b :: qRev)) rfl
          refine ⟨1 + kf, ?_, h1.trans hf⟩
          simp only [fSatPrepStore, List.length_nil, List.length_cons] at hkf ⊢; omega
      | cons c cs =>
          have h1 : Runs fSatPrepProg
              ⟨some .readW, v, fSatPrepStore (b :: ws) z.reverse [] (c :: cs) [] qRev⟩
              ⟨some .readW, some c, fSatPrepStore ws z.reverse [] cs [] (b :: qRev)⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPrepProg, stepAux, fSatPrepStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true, Function.update_of_ne,
              ne_eq, reduceCtorEq, not_false_eq_true]
            congr 2; funext k; cases k <;> simp [fSatPrepStore]
          have hrec := ih cs (b :: qRev) (some c)
          by_cases hle : ws.length ≤ cs.length
          · have hle' : (b :: ws).length ≤ (c :: cs).length := by simp; omega
            simp only [hle, hle', ↓reduceIte] at hrec ⊢
            simpa [List.length_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc,
              Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans hrec
          · have hle' : ¬ (b :: ws).length ≤ (c :: cs).length := by simp; omega
            simp only [hle, hle', ↓reduceIte] at hrec ⊢
            obtain ⟨k, hk, hrun⟩ := hrec
            refine ⟨1 + k, ?_, h1.trans hrun⟩
            simp only [List.length_cons] at hk ⊢; omega

private theorem purePoly_fSatPrep : PurePoly fSatPrepFn := by
  let P : Polynomial ℕ := Polynomial.C 25 * Polynomial.X + Polynomial.C 40
  refine ⟨mkPurePolyComputer .io .io .copyZ fSatPrepProg P (fun z => ?_)⟩
  have hInit : Function.update (fun _ : FSatPrepStack => ([] : Bits)) .io z =
      fSatPrepStore z [] [] [] [] [] := by
    funext k; cases k <;> rfl
  rw [hInit]
  have hCopy := runs_dup fSatPrepProg .io .zSave .qRev (by decide) (by decide) (by decide)
    .copyZ .restoreZ rfl none (fSatPrepStore z [] [] [] [] [])
  have hSCopy : Function.update (Function.update (Function.update (fSatPrepStore z [] [] [] [] []) .io [])
      .zSave (z.reverse ++ [])) .qRev (z.reverse ++ []) =
      fSatPrepStore [] z.reverse [] [] [] z.reverse := by
    funext k; cases k <;> simp [fSatPrepStore]
  simp only [fSatPrepStore] at hCopy
  rw [hSCopy] at hCopy
  have hRest := runs_transfer fSatPrepProg .qRev .io (by decide) .restoreZ .checkTag rfl none
    (fSatPrepStore [] z.reverse [] [] [] z.reverse)
  have hSRest : Function.update (Function.update (fSatPrepStore [] z.reverse [] [] [] z.reverse) .qRev [])
      .io (z.reverse.reverse ++ []) = fSatPrepStore z z.reverse [] [] [] [] := by
    funext k; cases k <;> simp [fSatPrepStore]
  simp only [fSatPrepStore, List.length_reverse] at hRest
  rw [hSRest] at hRest
  have hPrep := hCopy.trans hRest
  cases z with
  | nil =>
      have h1 : Runs fSatPrepProg ⟨some .checkTag, none, fSatPrepStore [] [].reverse [] [] [] []⟩
          ⟨some .failIo, none, fSatPrepStore [] [].reverse [] [] [] []⟩ 1 := by
        apply Runs.step; simp [step, fSatPrepProg, stepAux, fSatPrepStore]
      obtain ⟨kf, hf, hkf⟩ := fSatPrep_fail none [] (fSatPrepStore [] [].reverse [] [] [] []) rfl
      have hfn : fSatPrepFn [] = false :: false :: [] := rfl
      rw [hfn]
      refine ⟨_, (hPrep.trans h1).trans hf, ?_⟩
      simp only [P, fSatPrepStore, List.length_nil, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at hkf ⊢
      omega
  | cons b0 rest =>
      cases b0 with
      | false =>
          have h1 : Runs fSatPrepProg
              ⟨some .checkTag, none, fSatPrepStore (false :: rest) (false :: rest).reverse [] [] [] []⟩
              ⟨some .failIo, some false, fSatPrepStore rest (false :: rest).reverse [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPrepProg, stepAux, fSatPrepStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false]
            congr 2; funext k; cases k <;> simp [fSatPrepStore]
          obtain ⟨kf, hf, hkf⟩ := fSatPrep_fail (some false) (false :: rest)
            (fSatPrepStore rest (false :: rest).reverse [] [] [] []) rfl
          have hfn : fSatPrepFn (false :: rest) = false :: false :: (false :: rest) := by
            simp [fSatPrepFn, fSatBranch, fSatQuery, BitEncoding.frame]
          rw [hfn]
          refine ⟨_, (hPrep.trans h1).trans hf, ?_⟩
          simp only [P, fSatPrepStore, List.length_nil, List.length_cons, Polynomial.eval_add,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hkf ⊢
          omega
      | true =>
          let z0 := true :: rest
          have h1 : Runs fSatPrepProg
              ⟨some .checkTag, none, fSatPrepStore z0 z0.reverse [] [] [] []⟩
              ⟨some .readXLen, some true, fSatPrepStore rest z0.reverse [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPrepProg, stepAux, fSatPrepStore, z0, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true]
            congr 2; funext k; cases k <;> simp [fSatPrepStore]
          have hReadXL := fSatPrep_readXLen rest z0 [] (some true)
          cases hu1 : parseUnary rest with
          | none =>
              simp only [hu1, List.length_nil] at hReadXL
              obtain ⟨k1, hk1, hr1⟩ := hReadXL
              have hfn : fSatPrepFn z0 = false :: false :: z0 := by
                simp [fSatPrepFn, fSatBranch, fSatQuery, z0, parseHeader, parsePair, hu1, BitEncoding.frame]
              rw [hfn]
              refine ⟨_, (hPrep.trans h1).trans hr1, ?_⟩
              simp only [P, z0, List.length_cons, Polynomial.eval_add, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_X] at hk1 ⊢
              omega
          | some p1 =>
              rcases p1 with ⟨n, r1⟩
              simp only [hu1, List.append_nil] at hReadXL
              obtain ⟨k1, hk1, hlen1, hr1⟩ := hReadXL
              have hReadX := fSatPrep_readX n r1 z0 (List.replicate n true) (false :: List.replicate n true) (some false)
              by_cases hleX : n ≤ r1.length
              · simp only [hleX, ↓reduceIte] at hReadX
                let x := r1.take n
                let afterX := r1.drop n
                have hReadD := fSatPrep_readD afterX z0 (List.replicate n true) []
                  (x.reverse ++ (false :: List.replicate n true)) none
                cases hu2 : parseUnary afterX with
                | none =>
                    simp only [hu2, List.length_nil] at hReadD
                    obtain ⟨kD, hkD, hrD⟩ := hReadD
                    have hph : parseHeader rest = none := by
                      simp [parseHeader, parsePair, hu1, hleX, afterX, hu2]
                    have hfn : fSatPrepFn z0 = false :: false :: z0 := by
                      simp [fSatPrepFn, fSatBranch, fSatQuery, z0, hph, BitEncoding.frame]
                    rw [hfn]
                    refine ⟨_, (((hPrep.trans h1).trans hr1).trans hReadX).trans hrD, ?_⟩
                    simp only [P, z0, x, afterX, List.length_cons, List.length_append,
                      List.length_reverse, List.length_take, List.length_drop, List.length_replicate,
                      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hkD ⊢
                    omega
                | some p2 =>
                    rcases p2 with ⟨d, w⟩
                    simp only [hu2, List.append_nil] at hReadD
                    obtain ⟨kD, hkD, hlenD, hrD⟩ := hReadD
                    have hph : parseHeader rest = some (x, d, w) := by
                      simp [parseHeader, parsePair, hu1, hleX, x, afterX, hu2]
                    have hxlen : x.length = n := by simp [x, Nat.min_eq_left hleX]
                    by_cases hd1 : 1 ≤ d
                    · cases d with
                      | zero => omega
                      | succ d' =>
                          have hChkD : Runs fSatPrepProg
                              ⟨some .checkD, some false,
                                fSatPrepStore w z0.reverse [] (List.replicate n true)
                                  (List.replicate (d' + 1) true) (x.reverse ++ (false :: List.replicate n true))⟩
                              ⟨some .clearD, some true,
                                fSatPrepStore w z0.reverse [] (List.replicate n true)
                                  (List.replicate d' true) (x.reverse ++ (false :: List.replicate n true))⟩ 1 := by
                            apply Runs.step
                            simp only [step, fSatPrepProg, stepAux, fSatPrepStore, List.replicate_succ,
                              List.head?_cons, List.tail_cons, Option.isSome_some, Bool.cond_true]
                            congr 2; funext k; cases k <;> simp [fSatPrepStore]
                          have hClrD := runs_clear fSatPrepProg .dCnt .clearD .readW rfl (some true)
                            (fSatPrepStore w z0.reverse [] (List.replicate n true)
                              (List.replicate d' true) (x.reverse ++ (false :: List.replicate n true)))
                          have hSClrD : Function.update
                              (fSatPrepStore w z0.reverse [] (List.replicate n true)
                                (List.replicate d' true) (x.reverse ++ (false :: List.replicate n true))) .dCnt [] =
                              fSatPrepStore w z0.reverse [] (List.replicate n true) []
                                (x.reverse ++ (false :: List.replicate n true)) := by
                            funext k; cases k <;> rfl
                          simp only [fSatPrepStore, List.length_replicate] at hClrD
                          rw [hSClrD] at hClrD
                          have hReadW := fSatPrep_readW w z0 (List.replicate n true)
                            (x.reverse ++ (false :: List.replicate n true)) none
                          by_cases hwle : w.length ≤ n
                          · simp only [List.length_replicate, hwle, ↓reduceIte] at hReadW
                            have hClrXL := runs_clear fSatPrepProg .xLenSave .okClearXLen .okRestoreZ rfl none
                              (fSatPrepStore [] z0.reverse [] ((List.replicate n true).drop w.length) []
                                (w.reverse ++ (x.reverse ++ (false :: List.replicate n true))))
                            have hSClrXL : Function.update
                                (fSatPrepStore [] z0.reverse [] ((List.replicate n true).drop w.length) []
                                  (w.reverse ++ (x.reverse ++ (false :: List.replicate n true)))) .xLenSave [] =
                                fSatPrepStore [] z0.reverse [] [] []
                                  (w.reverse ++ (x.reverse ++ (false :: List.replicate n true))) := by
                              funext k; cases k <;> rfl
                            simp only [fSatPrepStore, List.length_drop, List.length_replicate] at hClrXL
                            rw [hSClrXL] at hClrXL
                            have hRestZ := runs_transfer fSatPrepProg .zSave .io (by decide) .okRestoreZ .okPushZero rfl none
                              (fSatPrepStore [] z0.reverse [] [] []
                                (w.reverse ++ (x.reverse ++ (false :: List.replicate n true))))
                            have hSRestZ : Function.update
                                (Function.update
                                  (fSatPrepStore [] z0.reverse [] [] []
                                    (w.reverse ++ (x.reverse ++ (false :: List.replicate n true)))) .zSave [])
                                .io (z0.reverse.reverse ++ []) =
                                fSatPrepStore z0 [] [] [] []
                                  (w.reverse ++ (x.reverse ++ (false :: List.replicate n true))) := by
                              funext k; cases k <;> simp [fSatPrepStore]
                            simp only [fSatPrepStore, List.length_reverse] at hRestZ
                            rw [hSRestZ] at hRestZ
                            have hPush0 : Runs fSatPrepProg
                                ⟨some .okPushZero, none,
                                  fSatPrepStore z0 [] [] [] []
                                    (w.reverse ++ (x.reverse ++ (false :: List.replicate n true)))⟩
                                ⟨some .okEmitFrame, none,
                                  fSatPrepStore (false :: z0) [] [] [] []
                                    (w.reverse ++ (x.reverse ++ (false :: List.replicate n true)))⟩ 1 := by
                              apply Runs.step
                              simp only [step, fSatPrepProg, stepAux, fSatPrepStore]
                              congr 2; funext k; cases k <;> simp [fSatPrepStore]
                            have hqRevEq : w.reverse ++ (x.reverse ++ (false :: List.replicate n true)) =
                                (pairCode x w).reverse := by
                              simp [pairCode, unary, hxlen, List.reverse_append, List.append_assoc]
                            have hFrame := runs_frameEmit fSatPrepProg .qRev .io (by decide)
                              .okEmitFrame .okPushTrue rfl none
                              (fSatPrepStore (false :: z0) [] [] [] [] (pairCode x w).reverse)
                            have hSFrame : Function.update
                                (Function.update
                                  (fSatPrepStore (false :: z0) [] [] [] [] (pairCode x w).reverse) .qRev [])
                                .io (frameOnto (pairCode x w).reverse (false :: z0)) =
                                fSatPrepStore (BitEncoding.frame (pairCode x w) ++ z0) [] [] [] [] [] := by
                              funext k; cases k <;> simp [fSatPrepStore, frameOnto_reverse]
                            simp only [fSatPrepStore, List.length_reverse] at hFrame
                            rw [hSFrame, ← hqRevEq] at hFrame
                            have hPushT : Runs fSatPrepProg
                                ⟨some .okPushTrue, none,
                                  fSatPrepStore (BitEncoding.frame (pairCode x w) ++ z0) [] [] [] [] []⟩
                                ⟨some .halt, none,
                                  Function.update (fun _ => []) .io
                                    (true :: BitEncoding.frame (pairCode x w) ++ z0)⟩ 1 := by
                              apply Runs.step
                              simp only [step, fSatPrepProg, stepAux, fSatPrepStore]
                              congr 2; funext k; cases k <;> simp [fSatPrepStore]
                            have hfn : fSatPrepFn z0 = true :: BitEncoding.frame (pairCode x w) ++ z0 := by
                              simp [fSatPrepFn, fSatBranch, fSatQuery, step2Query, z0, hph, hxlen, hwle]
                            rw [hfn]
                            refine ⟨_, (((((((((((hPrep.trans h1).trans hr1).trans hReadX).trans hrD).trans
                              hChkD).trans hClrD).trans hReadW).trans hClrXL).trans hRestZ).trans
                              hPush0).trans hFrame).trans (hPushT.trans (fSatPrep_halt _)), ?_⟩
                            have hafter : afterX.length = r1.length - n := by simp [afterX]
                            simp only [P, z0, pairCode_length, hxlen, List.length_cons,
                              Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                              Polynomial.eval_X] at *
                            omega
                          · simp only [List.length_replicate, hwle, ↓reduceIte] at hReadW
                            obtain ⟨kW, hkW, hrW⟩ := hReadW
                            have hfn : fSatPrepFn z0 = false :: false :: z0 := by
                              simp [fSatPrepFn, fSatBranch, fSatQuery, z0, hph, hxlen, hwle, BitEncoding.frame]
                            rw [hfn]
                            refine ⟨_, ((((((hPrep.trans h1).trans hr1).trans hReadX).trans hrD).trans
                              hChkD).trans hClrD).trans hrW, ?_⟩
                            have hafter : afterX.length = r1.length - n := by simp [afterX]
                            simp only [P, z0, x, List.length_cons, List.length_append, List.length_reverse,
                              List.length_replicate, hxlen, Polynomial.eval_add, Polynomial.eval_mul,
                              Polynomial.eval_C, Polynomial.eval_X] at hkW ⊢
                            omega
                    · have hd0 : d = 0 := by omega
                      subst hd0
                      have hChkD : Runs fSatPrepProg
                          ⟨some .checkD, some false,
                            fSatPrepStore w z0.reverse [] (List.replicate n true)
                              (List.replicate 0 true) (x.reverse ++ (false :: List.replicate n true))⟩
                          ⟨some .failIo, none,
                            fSatPrepStore w z0.reverse [] (List.replicate n true)
                              [] (x.reverse ++ (false :: List.replicate n true))⟩ 1 := by
                        apply Runs.step
                        simp only [step, fSatPrepProg, stepAux, fSatPrepStore, List.replicate_zero,
                          List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
                        congr 2; funext k; cases k <;> simp [fSatPrepStore]
                      obtain ⟨kf, hf, hkf⟩ := fSatPrep_fail none z0
                        (fSatPrepStore w z0.reverse [] (List.replicate n true)
                          [] (x.reverse ++ (false :: List.replicate n true))) rfl
                      have hfn : fSatPrepFn z0 = false :: false :: z0 := by
                        simp [fSatPrepFn, fSatBranch, fSatQuery, z0, hph, BitEncoding.frame]
                      rw [hfn]
                      refine ⟨_, (((((hPrep.trans h1).trans hr1).trans hReadX).trans hrD).trans hChkD).trans hf, ?_⟩
                      have hafter : afterX.length = r1.length - n := by simp [afterX]
                      simp only [P, z0, fSatPrepStore, List.length_nil, List.length_cons,
                        List.length_append, List.length_reverse, List.length_replicate, hxlen,
                        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hkf ⊢
                      omega
              · simp only [hleX, ↓reduceIte] at hReadX
                obtain ⟨kX, hkX, hrX⟩ := hReadX
                have hph : parseHeader rest = none := by simp [parseHeader, parsePair, hu1, hleX]
                have hfn : fSatPrepFn z0 = false :: false :: z0 := by
                  simp [fSatPrepFn, fSatBranch, fSatQuery, z0, hph, BitEncoding.frame]
                rw [hfn]
                refine ⟨_, ((hPrep.trans h1).trans hr1).trans hrX, ?_⟩
                simp only [P, z0, List.length_cons, List.length_replicate, Polynomial.eval_add,
                  Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hkX ⊢
                omega

end FSatPrepMachine

section FSatPostMachine

def fSatOnSkip (z : Bits) : Bits :=
  match z with
  | false :: rest =>
      match parseHeader rest with
      | some (x, d, tail) =>
          if 1 ≤ d ∧ isAllZero tail = true ∧ tail.length = satPadLen x.length d then
            false :: header x d
          else true :: z
      | none => true :: z
  | _ => true :: z

def fSatPostFn : Bits → Bits
  | true :: rest =>
      match BitEncoding.unframe rest with
      | some (ans, z) => step2OnQuery ans z
      | none => []
  | false :: z => fSatOnSkip z
  | [] => []

inductive FSatPostStack
  | io | zSave | prefRev | xLen | target | base | cap | exp | acc | next | bTmp | aTmp | cTmp
  deriving DecidableEq, Fintype

inductive FSatPostLabel
  | start
  | unframeHead | unframeSkipF | unframeSkipT | failClearIo
  | qSave | qRestore | qCheckTag | qReadXLen | qReadX | qReadD | qClearIo | qClearZSave
  | sSave | sRestore | sCheckTag | sReadXLen | sReadX | sReadD | sCheckD | sReadTail
  | dblCmp | dblRestT | dblDouble | dblRestB | dblClearT
  | powInit | powMulLoop | powAddAcc | powRestoreAcc | powFin1 | powFin2 | powFin3 | powFin4
  | cmpPopCap | cmpLoop
  | okClearBase | okClearZSave | okEmitPref | okPushFalse
  | failIo | failPref | failXLen | failTarget | failBase | failCap | failExp | failAcc
  | failNext | failBTmp | failATmp | failCTmp | failRestoreZ | failPushTrue
  | halt
  deriving DecidableEq, Fintype

def fSatPostCeilStacks : CeilPow2Stacks FSatPostStack where
  target := .target
  base := .base
  tTmp := .aTmp
  bTmp := .bTmp

private theorem fSatPostCeilStacks_distinct : fSatPostCeilStacks.Distinct where
  target_base := by decide
  target_tTmp := by decide
  target_bTmp := by decide
  base_tTmp := by decide
  base_bTmp := by decide
  tTmp_bTmp := by decide

def fSatPostCeilLabels : CeilPow2Labels FSatPostLabel where
  lCmp := .dblCmp
  lRestT := .dblRestT
  lDouble := .dblDouble
  lRestB := .dblRestB
  lClearT := .dblClearT
  lDone := .powInit

def fSatPostPowStacks : PowCappedStacks FSatPostStack where
  base := .base
  cap := .cap
  exp := .exp
  acc := .acc
  next := .next
  bTmp := .bTmp
  aTmp := .aTmp
  cTmp := .cTmp

private theorem fSatPostPowStacks_distinct : fSatPostPowStacks.Distinct where
  base_cap := by decide
  base_exp := by decide
  base_acc := by decide
  base_next := by decide
  base_bTmp := by decide
  base_aTmp := by decide
  base_cTmp := by decide
  cap_exp := by decide
  cap_acc := by decide
  cap_next := by decide
  cap_bTmp := by decide
  cap_aTmp := by decide
  cap_cTmp := by decide
  exp_acc := by decide
  exp_next := by decide
  exp_bTmp := by decide
  exp_aTmp := by decide
  exp_cTmp := by decide
  acc_next := by decide
  acc_bTmp := by decide
  acc_aTmp := by decide
  acc_cTmp := by decide
  next_bTmp := by decide
  next_aTmp := by decide
  next_cTmp := by decide
  bTmp_aTmp := by decide
  bTmp_cTmp := by decide
  aTmp_cTmp := by decide

def fSatPostPowLabels : PowCappedLabels FSatPostLabel where
  lInit := .powInit
  lMulLoop := .powMulLoop
  lAddAcc := .powAddAcc
  lRestoreAcc := .powRestoreAcc
  lFin1 := .powFin1
  lFin2 := .powFin2
  lFin3 := .powFin3
  lFin4 := .powFin4
  lDone := .cmpPopCap

def fSatPostProg : FSatPostLabel → Stmt (fun _ : FSatPostStack => Bool) FSatPostLabel (Option Bool)
  | .start =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .unframeHead))
            (.goto (fun _ => .sSave)))
          (.load (fun _ => none) (.goto (fun _ => .halt))))
  | .unframeHead =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.pop .io (fun _ a => a)
              (.branch Option.isSome
                (.branch (fun v => v.getD false)
                  (.goto (fun _ => .unframeSkipT))
                  (.goto (fun _ => .unframeSkipF)))
                (.load (fun _ => none) (.goto (fun _ => .halt)))))
            (.push .io (fun _ => true) (.load (fun _ => none) (.goto (fun _ => .halt)))))
          (.load (fun _ => none) (.goto (fun _ => .halt))))
  | .unframeSkipF =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.pop .io (fun _ a => a)
              (.branch Option.isSome
                (.goto (fun _ => .unframeSkipF))
                (.goto (fun _ => .failClearIo))))
            (.push .io (fun _ => true) (.load (fun _ => none) (.goto (fun _ => .halt)))))
          (.goto (fun _ => .failClearIo)))
  | .unframeSkipT =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.pop .io (fun _ a => a)
              (.branch Option.isSome
                (.goto (fun _ => .unframeSkipT))
                (.goto (fun _ => .failClearIo))))
            (.goto (fun _ => .qSave)))
          (.goto (fun _ => .failClearIo)))
  | .failClearIo => clearStmt .io .failClearIo .halt
  -- Query branch (ans starts with true): emit false :: header x d if z = true :: header x d ++ w, else true :: z
  | .qSave => dupStmt .io .zSave .prefRev .qSave .qRestore
  | .qRestore => transferStmt .prefRev .io .qRestore .qCheckTag
  | .qCheckTag =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .qReadXLen))
            (.goto (fun _ => .failIo)))
          (.goto (fun _ => .failIo)))
  | .qReadXLen =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .xLen (fun _ => true)
              (.push .prefRev (fun _ => true) (.goto (fun _ => .qReadXLen))))
            (.push .prefRev (fun _ => false) (.goto (fun _ => .qReadX))))
          (.goto (fun _ => .failIo)))
  | .qReadX =>
      .pop .xLen (fun _ a => a)
        (.branch Option.isSome
          (.pop .io (fun _ a => a)
            (.branch Option.isSome
              (.push .prefRev (fun v => v.getD false) (.goto (fun _ => .qReadX)))
              (.goto (fun _ => .failIo))))
          (.goto (fun _ => .qReadD)))
  | .qReadD =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .prefRev (fun _ => true) (.goto (fun _ => .qReadD)))
            (.push .prefRev (fun _ => false) (.goto (fun _ => .qClearIo))))
          (.goto (fun _ => .failIo)))
  | .qClearIo => clearStmt .io .qClearIo .qClearZSave
  | .qClearZSave => clearStmt .zSave .qClearZSave .okEmitPref
  -- Skip branch (anchor check)
  | .sSave => dupStmt .io .zSave .prefRev .sSave .sRestore
  | .sRestore => transferStmt .prefRev .io .sRestore .sCheckTag
  | .sCheckTag =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .failIo))
            (.goto (fun _ => .sReadXLen)))
          (.goto (fun _ => .failIo)))
  | .sReadXLen =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .xLen (fun _ => true)
              (.push .target (fun _ => false)
                (.push .prefRev (fun _ => true) (.goto (fun _ => .sReadXLen)))))
            (.push .prefRev (fun _ => false)
              (.push .target (fun _ => false)
                (.push .target (fun _ => false) (.goto (fun _ => .sReadX))))))
          (.goto (fun _ => .failIo)))
  | .sReadX =>
      .pop .xLen (fun _ a => a)
        (.branch Option.isSome
          (.pop .io (fun _ a => a)
            (.branch Option.isSome
              (.push .prefRev (fun v => v.getD false) (.goto (fun _ => .sReadX)))
              (.goto (fun _ => .failIo))))
          (.goto (fun _ => .sReadD)))
  | .sReadD =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.push .exp (fun _ => true)
              (.push .prefRev (fun _ => true) (.goto (fun _ => .sReadD))))
            (.push .prefRev (fun _ => false) (.goto (fun _ => .sCheckD))))
          (.goto (fun _ => .failIo)))
  | .sCheckD =>
      .peek .exp (fun _ a => a)
        (.branch Option.isSome
          (.goto (fun _ => .sReadTail))
          (.goto (fun _ => .failIo)))
  | .sReadTail =>
      .pop .io (fun _ a => a)
        (.branch Option.isSome
          (.branch (fun v => v.getD false)
            (.goto (fun _ => .failIo))
            (.push .cap (fun _ => true) (.goto (fun _ => .sReadTail))))
          (.push .cap (fun _ => true)
            (.push .base (fun _ => false)
              (.push .acc (fun _ => true) (.goto (fun _ => .dblCmp))))))
  -- CeilPow2
  | .dblCmp =>
      .pop .target (fun _ a => a)
        (.branch Option.isSome
          (.pop .base (fun _ a => a)
            (.branch Option.isSome
              (.push .aTmp (fun _ => false)
                (.push .bTmp (fun _ => false) (.goto (fun _ => .dblCmp))))
              (.push .target (fun _ => false) (.goto (fun _ => .dblRestT)))))
          (.goto (fun _ => .dblRestB)))
  | .dblRestT => transferStmt .aTmp .target .dblRestT .dblDouble
  | .dblDouble =>
      .pop .bTmp (fun _ a => a)
        (.branch Option.isSome
          (.push .base (fun _ => false)
            (.push .base (fun _ => false) (.goto (fun _ => .dblDouble))))
          (.goto (fun _ => .dblCmp)))
  | .dblRestB => transferStmt .bTmp .base .dblRestB .dblClearT
  | .dblClearT => clearStmt .aTmp .dblClearT .powInit
  -- PowCapped
  | .powInit =>
      .pop .exp (fun _ a => a)
        (.branch Option.isSome (.goto (fun _ => .powMulLoop)) (.goto (fun _ => .cmpPopCap)))
  | .powMulLoop =>
      .pop .base (fun _ a => a)
        (.branch Option.isSome
          (.push .bTmp (fun _ => true) (.goto (fun _ => .powAddAcc)))
          (.goto (fun _ => .powFin1)))
  | .powAddAcc =>
      .pop .acc (fun _ a => a)
        (.branch Option.isSome
          (.push .aTmp (fun _ => true)
            (.pop .cap (fun _ a => a)
              (.branch Option.isSome
                (.push .cTmp (fun _ => true) (.push .next (fun _ => true) (.goto (fun _ => .powAddAcc))))
                (.goto (fun _ => .powAddAcc)))))
          (.goto (fun _ => .powRestoreAcc)))
  | .powRestoreAcc => transferStmt .aTmp .acc .powRestoreAcc .powMulLoop
  | .powFin1 => transferStmt .bTmp .base .powFin1 .powFin2
  | .powFin2 => transferStmt .cTmp .cap .powFin2 .powFin3
  | .powFin3 => clearStmt .acc .powFin3 .powFin4
  | .powFin4 => transferStmt .next .acc .powFin4 .powInit
  -- Compare acc.length = cap.length - 1
  | .cmpPopCap => .pop .cap (fun _ a => a) (.goto (fun _ => .cmpLoop))
  | .cmpLoop =>
      .pop .acc (fun _ a => a)
        (.branch Option.isSome
          (.pop .cap (fun _ a => a)
            (.branch Option.isSome
              (.goto (fun _ => .cmpLoop))
              (.goto (fun _ => .failIo))))
          (.pop .cap (fun _ a => a)
            (.branch Option.isSome
              (.goto (fun _ => .failIo))
              (.goto (fun _ => .okClearBase)))))
  | .okClearBase => clearStmt .base .okClearBase .okClearZSave
  | .okClearZSave => clearStmt .zSave .okClearZSave .okEmitPref
  | .okEmitPref => transferStmt .prefRev .io .okEmitPref .okPushFalse
  | .okPushFalse => .push .io (fun _ => false) (.load (fun _ => none) (.goto (fun _ => .halt)))
  -- Fail: emit true :: z
  | .failIo => clearStmt .io .failIo .failPref
  | .failPref => clearStmt .prefRev .failPref .failXLen
  | .failXLen => clearStmt .xLen .failXLen .failTarget
  | .failTarget => clearStmt .target .failTarget .failBase
  | .failBase => clearStmt .base .failBase .failCap
  | .failCap => clearStmt .cap .failCap .failExp
  | .failExp => clearStmt .exp .failExp .failAcc
  | .failAcc => clearStmt .acc .failAcc .failNext
  | .failNext => clearStmt .next .failNext .failBTmp
  | .failBTmp => clearStmt .bTmp .failBTmp .failATmp
  | .failATmp => clearStmt .aTmp .failATmp .failCTmp
  | .failCTmp => clearStmt .cTmp .failCTmp .failRestoreZ
  | .failRestoreZ => transferStmt .zSave .io .failRestoreZ .failPushTrue
  | .failPushTrue => .push .io (fun _ => true) (.load (fun _ => none) (.goto (fun _ => .halt)))
  | .halt => .halt

private theorem fSatPostCeilProg :
    CeilPow2Prog fSatPostCeilStacks fSatPostCeilLabels fSatPostProg where
  hCmp := rfl
  hRestT := rfl
  hDouble := rfl
  hRestB := rfl
  hClearT := rfl

private theorem fSatPostPowProg :
    PowCappedProg fSatPostPowStacks fSatPostPowLabels fSatPostProg where
  hInit := rfl
  hMulLoop := rfl
  hAddAcc := rfl
  hRestoreAcc := rfl
  hFin1 := rfl
  hFin2 := rfl
  hFin3 := rfl
  hFin4 := rfl

def fSatPostStore (io zSave prefRev xLen target base cap exp acc next bTmp aTmp cTmp : Bits) :
    FSatPostStack → Bits
  | .io => io
  | .zSave => zSave
  | .prefRev => prefRev
  | .xLen => xLen
  | .target => target
  | .base => base
  | .cap => cap
  | .exp => exp
  | .acc => acc
  | .next => next
  | .bTmp => bTmp
  | .aTmp => aTmp
  | .cTmp => cTmp

private theorem fSatPost_halt (v : Bits) :
    Runs fSatPostProg ⟨some .halt, none, Function.update (fun _ => []) .io v⟩
      ⟨none, none, Function.update (fun _ => []) .io v⟩ 1 := by
  apply Runs.step; rfl

private theorem fSatPost_fail (v : Option Bool) (z : Bits) (S : FSatPostStack → Bits)
    (hz : S .zSave = z.reverse) :
    ∃ steps, Runs fSatPostProg ⟨some .failIo, v, S⟩
      ⟨none, none, Function.update (fun _ => []) .io (true :: z)⟩ steps ∧
      steps = (S .io).length + (S .prefRev).length + (S .xLen).length + (S .target).length +
        (S .base).length + (S .cap).length + (S .exp).length + (S .acc).length +
        (S .next).length + (S .bTmp).length + (S .aTmp).length + (S .cTmp).length +
        z.length + 15 := by
  have h1 := runs_clear fSatPostProg .io .failIo .failPref rfl v S
  let S₁ := Function.update S .io []
  have h2 := runs_clear fSatPostProg .prefRev .failPref .failXLen rfl none S₁
  let S₂ := Function.update S₁ .prefRev []
  have h3 := runs_clear fSatPostProg .xLen .failXLen .failTarget rfl none S₂
  let S₃ := Function.update S₂ .xLen []
  have h4 := runs_clear fSatPostProg .target .failTarget .failBase rfl none S₃
  let S₄ := Function.update S₃ .target []
  have h5 := runs_clear fSatPostProg .base .failBase .failCap rfl none S₄
  let S₅ := Function.update S₄ .base []
  have h6 := runs_clear fSatPostProg .cap .failCap .failExp rfl none S₅
  let S₆ := Function.update S₅ .cap []
  have h7 := runs_clear fSatPostProg .exp .failExp .failAcc rfl none S₆
  let S₇ := Function.update S₆ .exp []
  have h8 := runs_clear fSatPostProg .acc .failAcc .failNext rfl none S₇
  let S₈ := Function.update S₇ .acc []
  have h9 := runs_clear fSatPostProg .next .failNext .failBTmp rfl none S₈
  let S₉ := Function.update S₈ .next []
  have h10 := runs_clear fSatPostProg .bTmp .failBTmp .failATmp rfl none S₉
  let S₁₀ := Function.update S₉ .bTmp []
  have h11 := runs_clear fSatPostProg .aTmp .failATmp .failCTmp rfl none S₁₀
  let S₁₁ := Function.update S₁₀ .aTmp []
  have h12 := runs_clear fSatPostProg .cTmp .failCTmp .failRestoreZ rfl none S₁₁
  let S₁₂ := Function.update S₁₁ .cTmp []
  have h13 := runs_transfer fSatPostProg .zSave .io (by decide) .failRestoreZ .failPushTrue rfl none S₁₂
  let S₁₃ := Function.update (Function.update S₁₂ .zSave []) .io ((S₁₂ .zSave).reverse ++ S₁₂ .io)
  have hS₁₂_zSave : S₁₂ .zSave = z.reverse := by
    simp [S₁₂, S₁₁, S₁₀, S₉, S₈, S₇, S₆, S₅, S₄, S₃, S₂, S₁, hz]
  have hS₁₂_io : S₁₂ .io = [] := by
    simp [S₁₂, S₁₁, S₁₀, S₉, S₈, S₇, S₆, S₅, S₄, S₃, S₂, S₁]
  have hS₁₃_eq : S₁₃ = Function.update (fun _ => []) .io z := by
    funext k
    dsimp only [S₁₃]
    rw [hS₁₂_zSave, hS₁₂_io]
    cases k <;> simp [S₁₂, S₁₁, S₁₀, S₉, S₈, S₇, S₆, S₅, S₄, S₃, S₂, S₁]
  have h14 : Runs fSatPostProg ⟨some .failPushTrue, none, S₁₃⟩
      ⟨some .halt, none, Function.update (fun _ => []) .io (true :: z)⟩ 1 := by
    rw [hS₁₃_eq]
    apply Runs.step
    simp only [step, fSatPostProg, stepAux]
    congr 2; funext k; cases k <;> simp
  refine ⟨_, (((((((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans
    h8).trans h9).trans h10).trans h11).trans h12).trans h13).trans h14).trans (fSatPost_halt _), ?_⟩
  rw [hS₁₂_zSave]
  simp only [S₁₁, S₁₀, S₉, S₈, S₇, S₆, S₅, S₄, S₃, S₂, S₁,
    Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, List.length_reverse]
  omega

private theorem fSatPost_unframeSkipF (v : Option Bool) (rest : Bits) :
    match BitEncoding.unframe rest with
    | some (_, z) =>
        ∃ k, k ≤ rest.length + 2 ∧
          Runs fSatPostProg ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io rest⟩
            ⟨none, none, Function.update (fun _ => []) .io (true :: z)⟩ k
    | none =>
        ∃ k, k ≤ 2 * rest.length + 5 ∧
          Runs fSatPostProg ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io rest⟩
            ⟨none, none, Function.update (fun _ => []) .io []⟩ k := by
  suffices ∀ m (rest : Bits) (v : Option Bool), rest.length ≤ m →
      match BitEncoding.unframe rest with
      | some (_, z) =>
          ∃ k, k ≤ rest.length + 2 ∧
            Runs fSatPostProg ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io rest⟩
              ⟨none, none, Function.update (fun _ => []) .io (true :: z)⟩ k
      | none =>
          ∃ k, k ≤ 2 * rest.length + 5 ∧
            Runs fSatPostProg ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io rest⟩
              ⟨none, none, Function.update (fun _ => []) .io []⟩ k from
    this rest.length rest v le_rfl
  intro m
  induction m with
  | zero =>
      intro rest v hlen
      cases rest with
      | nil =>
          simp only [BitEncoding.unframe]
          have h1 : Runs fSatPostProg ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io []⟩
              ⟨some .failClearIo, none, Function.update (fun _ => []) .io []⟩ 1 := by
            apply Runs.step; simp [step, fSatPostProg, stepAux]
          have h2 := runs_clear fSatPostProg .io .failClearIo .halt rfl none (Function.update (fun _ => []) .io [])
          have hS2 : Function.update (Function.update (fun _ : FSatPostStack => ([] : Bits)) .io []) .io [] =
              Function.update (fun _ => []) .io [] := by funext k; cases k <;> rfl
          rw [hS2] at h2
          exact ⟨_, by simp, (h1.trans h2).trans (fSatPost_halt [])⟩
      | cons _ _ => simp at hlen
  | succ m ih =>
      intro rest v hlen
      cases rest with
      | nil =>
          simp only [BitEncoding.unframe]
          have h1 : Runs fSatPostProg ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io []⟩
              ⟨some .failClearIo, none, Function.update (fun _ => []) .io []⟩ 1 := by
            apply Runs.step; simp [step, fSatPostProg, stepAux]
          have h2 := runs_clear fSatPostProg .io .failClearIo .halt rfl none (Function.update (fun _ => []) .io [])
          have hS2 : Function.update (Function.update (fun _ : FSatPostStack => ([] : Bits)) .io []) .io [] =
              Function.update (fun _ => []) .io [] := by funext k; cases k <;> rfl
          rw [hS2] at h2
          exact ⟨_, by simp, (h1.trans h2).trans (fSatPost_halt [])⟩
      | cons b bs =>
          cases b with
          | false =>
              simp only [BitEncoding.unframe]
              have h1 : Runs fSatPostProg ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io (false :: bs)⟩
                  ⟨some .halt, none, Function.update (fun _ => []) .io (true :: bs)⟩ 1 := by
                apply Runs.step
                simp only [step, fSatPostProg, stepAux, Function.update_self, List.head?_cons,
                  List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false]
                congr 2; funext k; cases k <;> simp
              exact ⟨2, by simp, h1.trans (fSatPost_halt _)⟩
          | true =>
              cases bs with
              | nil =>
                  simp only [BitEncoding.unframe]
                  have h1 : Runs fSatPostProg ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io [true]⟩
                      ⟨some .failClearIo, none, Function.update (fun _ => []) .io []⟩ 1 := by
                    apply Runs.step
                    simp only [step, fSatPostProg, stepAux, Function.update_self, List.head?_cons,
                      List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true,
                      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
                    congr 2; funext k; cases k <;> simp
                  have h2 := runs_clear fSatPostProg .io .failClearIo .halt rfl none (Function.update (fun _ => []) .io [])
                  have hS2 : Function.update (Function.update (fun _ : FSatPostStack => ([] : Bits)) .io []) .io [] =
                      Function.update (fun _ => []) .io [] := by funext k; cases k <;> rfl
                  rw [hS2] at h2
                  exact ⟨_, by simp, (h1.trans h2).trans (fSatPost_halt [])⟩
              | cons c cs =>
                  have h1 : Runs fSatPostProg
                      ⟨some .unframeSkipF, v, Function.update (fun _ => []) .io (true :: c :: cs)⟩
                      ⟨some .unframeSkipF, some c, Function.update (fun _ => []) .io cs⟩ 1 := by
                    apply Runs.step
                    simp only [step, fSatPostProg, stepAux, Function.update_self, List.head?_cons,
                      List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true]
                    congr 2; funext k; cases k <;> simp
                  have hrec := ih cs (some c) (by simp at hlen; omega)
                  cases hu : BitEncoding.unframe cs with
                  | none =>
                      simp only [BitEncoding.unframe, hu, bind, Option.bind_none] at hrec ⊢
                      obtain ⟨k, hk, hr⟩ := hrec
                      exact ⟨1 + k, by simp; omega, h1.trans hr⟩
                  | some p =>
                      rcases p with ⟨ans, z⟩
                      simp only [BitEncoding.unframe, hu, bind, Option.bind_some, pure] at hrec ⊢
                      obtain ⟨k, hk, hr⟩ := hrec
                      exact ⟨1 + k, by simp; omega, h1.trans hr⟩

private theorem fSatPost_unframeSkipT (v : Option Bool) (rest : Bits) :
    match BitEncoding.unframe rest with
    | some (_, z) =>
        ∃ k, k ≤ rest.length + 1 ∧ z.length ≤ rest.length ∧
          Runs fSatPostProg ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io rest⟩
            ⟨some .qSave, some false, Function.update (fun _ => []) .io z⟩ k
    | none =>
        ∃ k, k ≤ 2 * rest.length + 5 ∧
          Runs fSatPostProg ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io rest⟩
            ⟨none, none, Function.update (fun _ => []) .io []⟩ k := by
  suffices ∀ m (rest : Bits) (v : Option Bool), rest.length ≤ m →
      match BitEncoding.unframe rest with
      | some (_, z) =>
          ∃ k, k ≤ rest.length + 1 ∧ z.length ≤ rest.length ∧
            Runs fSatPostProg ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io rest⟩
              ⟨some .qSave, some false, Function.update (fun _ => []) .io z⟩ k
      | none =>
          ∃ k, k ≤ 2 * rest.length + 5 ∧
            Runs fSatPostProg ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io rest⟩
              ⟨none, none, Function.update (fun _ => []) .io []⟩ k from
    this rest.length rest v le_rfl
  intro m
  induction m with
  | zero =>
      intro rest v hlen
      cases rest with
      | nil =>
          simp only [BitEncoding.unframe]
          have h1 : Runs fSatPostProg ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io []⟩
              ⟨some .failClearIo, none, Function.update (fun _ => []) .io []⟩ 1 := by
            apply Runs.step; simp [step, fSatPostProg, stepAux]
          have h2 := runs_clear fSatPostProg .io .failClearIo .halt rfl none (Function.update (fun _ => []) .io [])
          have hS2 : Function.update (Function.update (fun _ : FSatPostStack => ([] : Bits)) .io []) .io [] =
              Function.update (fun _ => []) .io [] := by funext k; cases k <;> rfl
          rw [hS2] at h2
          exact ⟨_, by simp, (h1.trans h2).trans (fSatPost_halt [])⟩
      | cons _ _ => simp at hlen
  | succ m ih =>
      intro rest v hlen
      cases rest with
      | nil =>
          simp only [BitEncoding.unframe]
          have h1 : Runs fSatPostProg ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io []⟩
              ⟨some .failClearIo, none, Function.update (fun _ => []) .io []⟩ 1 := by
            apply Runs.step; simp [step, fSatPostProg, stepAux]
          have h2 := runs_clear fSatPostProg .io .failClearIo .halt rfl none (Function.update (fun _ => []) .io [])
          have hS2 : Function.update (Function.update (fun _ : FSatPostStack => ([] : Bits)) .io []) .io [] =
              Function.update (fun _ => []) .io [] := by funext k; cases k <;> rfl
          rw [hS2] at h2
          exact ⟨_, by simp, (h1.trans h2).trans (fSatPost_halt [])⟩
      | cons b bs =>
          cases b with
          | false =>
              simp only [BitEncoding.unframe]
              refine ⟨1, by simp, by simp, ?_⟩
              apply Runs.step
              simp only [step, fSatPostProg, stepAux, Function.update_self, List.head?_cons,
                List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false]
              congr 2; funext k; cases k <;> simp
          | true =>
              cases bs with
              | nil =>
                  simp only [BitEncoding.unframe]
                  have h1 : Runs fSatPostProg ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io [true]⟩
                      ⟨some .failClearIo, none, Function.update (fun _ => []) .io []⟩ 1 := by
                    apply Runs.step
                    simp only [step, fSatPostProg, stepAux, Function.update_self, List.head?_cons,
                      List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true,
                      List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
                    congr 2; funext k; cases k <;> simp
                  have h2 := runs_clear fSatPostProg .io .failClearIo .halt rfl none (Function.update (fun _ => []) .io [])
                  have hS2 : Function.update (Function.update (fun _ : FSatPostStack => ([] : Bits)) .io []) .io [] =
                      Function.update (fun _ => []) .io [] := by funext k; cases k <;> rfl
                  rw [hS2] at h2
                  exact ⟨_, by simp, (h1.trans h2).trans (fSatPost_halt [])⟩
              | cons c cs =>
                  have h1 : Runs fSatPostProg
                      ⟨some .unframeSkipT, v, Function.update (fun _ => []) .io (true :: c :: cs)⟩
                      ⟨some .unframeSkipT, some c, Function.update (fun _ => []) .io cs⟩ 1 := by
                    apply Runs.step
                    simp only [step, fSatPostProg, stepAux, Function.update_self, List.head?_cons,
                      List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true]
                    congr 2; funext k; cases k <;> simp
                  have hrec := ih cs (some c) (by simp at hlen; omega)
                  cases hu : BitEncoding.unframe cs with
                  | none =>
                      simp only [BitEncoding.unframe, hu, bind, Option.bind_none] at hrec ⊢
                      obtain ⟨k, hk, hr⟩ := hrec
                      exact ⟨1 + k, by simp; omega, h1.trans hr⟩
                  | some p =>
                      rcases p with ⟨ans, z⟩
                      simp only [BitEncoding.unframe, hu, bind, Option.bind_some, pure] at hrec ⊢
                      obtain ⟨k, hk, hzle, hr⟩ := hrec
                      exact ⟨1 + k, by simp; omega, by simp; omega, h1.trans hr⟩

private theorem fSatPost_qReadXLen (bs z acc : Bits) (v : Option Bool) :
    match parseUnary bs with
    | some (n, rest) =>
        ∃ k, k ≤ bs.length + 1 ∧ n + rest.length ≤ bs.length ∧
          Runs fSatPostProg
            ⟨some .qReadXLen, v, fSatPostStore bs z.reverse acc acc [] [] [] [] [] [] [] [] []⟩
            ⟨some .qReadX, some false,
              fSatPostStore rest z.reverse (false :: (List.replicate n true ++ acc))
                (List.replicate n true ++ acc) [] [] [] [] [] [] [] [] []⟩ k
    | none =>
        ∃ k, k ≤ 4 * bs.length + 2 * acc.length + z.length + 20 ∧
          Runs fSatPostProg
            ⟨some .qReadXLen, v, fSatPostStore bs z.reverse acc acc [] [] [] [] [] [] [] [] []⟩
            ⟨none, none, Function.update (fun _ => []) .io (true :: z)⟩ k := by
  induction bs generalizing acc v with
  | nil =>
      simp only [parseUnary]
      have h1 : Runs fSatPostProg
          ⟨some .qReadXLen, v, fSatPostStore [] z.reverse acc acc [] [] [] [] [] [] [] [] []⟩
          ⟨some .failIo, none, fSatPostStore [] z.reverse acc acc [] [] [] [] [] [] [] [] []⟩ 1 := by
        apply Runs.step; simp [step, fSatPostProg, stepAux, fSatPostStore]
      obtain ⟨kf, hf, hkf⟩ := fSatPost_fail none z
        (fSatPostStore [] z.reverse acc acc [] [] [] [] [] [] [] [] []) rfl
      refine ⟨1 + kf, ?_, h1.trans hf⟩
      simp only [fSatPostStore, List.length_nil] at hkf ⊢; omega
  | cons b rest ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          refine ⟨1, by simp, by simp, ?_⟩
          apply Runs.step
          simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_cons, List.tail_cons,
            Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
            List.replicate_zero, List.nil_append]
          congr 2; funext k; cases k <;> simp [fSatPostStore]
      | true =>
          have h1 : Runs fSatPostProg
              ⟨some .qReadXLen, v, fSatPostStore (true :: rest) z.reverse acc acc [] [] [] [] [] [] [] [] []⟩
              ⟨some .qReadXLen, some true,
                fSatPostStore rest z.reverse (true :: acc) (true :: acc) [] [] [] [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          have hrec := ih (true :: acc) (some true)
          cases hu : parseUnary rest with
          | none =>
              simp only [parseUnary, hu, Option.map_none] at hrec ⊢
              obtain ⟨k, hk, hr⟩ := hrec
              refine ⟨1 + k, ?_, h1.trans hr⟩
              simp only [List.length_cons] at hk ⊢; omega
          | some p =>
              rcases p with ⟨n, r⟩
              simp only [parseUnary, hu, Option.map_some] at hrec ⊢
              obtain ⟨k, hk, hlen, hr⟩ := hrec
              refine ⟨1 + k, by simp; omega, by simp; omega, ?_⟩
              have heq : List.replicate n true ++ (true :: acc) =
                  List.replicate (n + 1) true ++ acc := by
                rw [List.replicate_succ', List.append_assoc, List.singleton_append]
              rw [heq] at hr
              exact h1.trans hr

private theorem fSatPost_qReadX (n : ℕ) (rest z prefRev : Bits) (v : Option Bool) :
    if n ≤ rest.length then
      Runs fSatPostProg
        ⟨some .qReadX, v, fSatPostStore rest z.reverse prefRev (List.replicate n true) [] [] [] [] [] [] [] [] []⟩
        ⟨some .qReadD, none,
          fSatPostStore (rest.drop n) z.reverse ((rest.take n).reverse ++ prefRev) [] [] [] [] [] [] [] [] [] []⟩
        (n + 1)
    else
      ∃ k, k ≤ n + 2 * rest.length + prefRev.length + z.length + 20 ∧
        Runs fSatPostProg
          ⟨some .qReadX, v, fSatPostStore rest z.reverse prefRev (List.replicate n true) [] [] [] [] [] [] [] [] []⟩
          ⟨none, none, Function.update (fun _ => []) .io (true :: z)⟩ k := by
  induction n generalizing rest prefRev v with
  | zero =>
      simp only [Nat.zero_le, ↓reduceIte, List.replicate_zero, List.drop_zero, List.take_zero,
        List.reverse_nil, List.nil_append]
      apply Runs.step
      simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 2; funext k; cases k <;> rfl
  | succ n ih =>
      cases rest with
      | nil =>
          simp only [List.length_nil]
          rw [if_neg (by omega)]
          have h1 : Runs fSatPostProg
              ⟨some .qReadX, v, fSatPostStore [] z.reverse prefRev (List.replicate (n + 1) true) [] [] [] [] [] [] [] [] []⟩
              ⟨some .failIo, none, fSatPostStore [] z.reverse prefRev (List.replicate n true) [] [] [] [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.replicate_succ, List.head?_cons,
              List.tail_cons, Option.isSome_some, Bool.cond_true, Function.update_of_ne,
              ne_eq, reduceCtorEq, not_false_eq_true, List.head?_nil, List.tail_nil,
              Option.isSome_none, Bool.cond_false]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          obtain ⟨kf, hf, hkf⟩ := fSatPost_fail none z
            (fSatPostStore [] z.reverse prefRev (List.replicate n true) [] [] [] [] [] [] [] [] []) rfl
          refine ⟨1 + kf, ?_, h1.trans hf⟩
          simp only [fSatPostStore, List.length_nil, List.length_replicate] at hkf ⊢; omega
      | cons b bs =>
          have h1 : Runs fSatPostProg
              ⟨some .qReadX, v, fSatPostStore (b :: bs) z.reverse prefRev (List.replicate (n + 1) true) [] [] [] [] [] [] [] [] []⟩
              ⟨some .qReadX, some b, fSatPostStore bs z.reverse (b :: prefRev) (List.replicate n true) [] [] [] [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.replicate_succ, List.head?_cons,
              List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true,
              Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          have hrec := ih bs (b :: prefRev) (some b)
          by_cases hle : n ≤ bs.length
          · have hle' : n + 1 ≤ (b :: bs).length := by simp; omega
            simp only [hle, hle', ↓reduceIte] at hrec ⊢
            simpa [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons,
              List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans hrec
          · have hle' : ¬ n + 1 ≤ (b :: bs).length := by simp; omega
            simp only [hle, hle', ↓reduceIte] at hrec ⊢
            obtain ⟨k, hk, hr⟩ := hrec
            refine ⟨1 + k, ?_, h1.trans hr⟩
            simp only [List.length_cons] at hk ⊢; omega

private theorem fSatPost_qReadD (bs z prefRev : Bits) (v : Option Bool) :
    match parseUnary bs with
    | some (d, tail) =>
        ∃ k, k ≤ bs.length + 1 ∧ d + tail.length ≤ bs.length ∧
          Runs fSatPostProg
            ⟨some .qReadD, v, fSatPostStore bs z.reverse prefRev [] [] [] [] [] [] [] [] [] []⟩
            ⟨some .qClearIo, some false,
              fSatPostStore tail z.reverse (false :: (List.replicate d true ++ prefRev)) [] [] [] [] [] [] [] [] [] []⟩ k
    | none =>
        ∃ k, k ≤ 2 * bs.length + prefRev.length + z.length + 20 ∧
          Runs fSatPostProg
            ⟨some .qReadD, v, fSatPostStore bs z.reverse prefRev [] [] [] [] [] [] [] [] [] []⟩
            ⟨none, none, Function.update (fun _ => []) .io (true :: z)⟩ k := by
  induction bs generalizing prefRev v with
  | nil =>
      simp only [parseUnary]
      have h1 : Runs fSatPostProg
          ⟨some .qReadD, v, fSatPostStore [] z.reverse prefRev [] [] [] [] [] [] [] [] [] []⟩
          ⟨some .failIo, none, fSatPostStore [] z.reverse prefRev [] [] [] [] [] [] [] [] [] []⟩ 1 := by
        apply Runs.step; simp [step, fSatPostProg, stepAux, fSatPostStore]
      obtain ⟨kf, hf, hkf⟩ := fSatPost_fail none z
        (fSatPostStore [] z.reverse prefRev [] [] [] [] [] [] [] [] [] []) rfl
      refine ⟨1 + kf, ?_, h1.trans hf⟩
      simp only [fSatPostStore, List.length_nil] at hkf ⊢; omega
  | cons b rest ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          refine ⟨1, by simp, by simp, ?_⟩
          apply Runs.step
          simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_cons, List.tail_cons,
            Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
            List.replicate_zero, List.nil_append]
          congr 2; funext k; cases k <;> simp [fSatPostStore]
      | true =>
          have h1 : Runs fSatPostProg
              ⟨some .qReadD, v, fSatPostStore (true :: rest) z.reverse prefRev [] [] [] [] [] [] [] [] [] []⟩
              ⟨some .qReadD, some true, fSatPostStore rest z.reverse (true :: prefRev) [] [] [] [] [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          have hrec := ih (true :: prefRev) (some true)
          cases hu : parseUnary rest with
          | none =>
              simp only [parseUnary, hu, Option.map_none] at hrec ⊢
              obtain ⟨k, hk, hr⟩ := hrec
              refine ⟨1 + k, ?_, h1.trans hr⟩
              simp only [List.length_cons] at hk ⊢; omega
          | some p =>
              rcases p with ⟨d, tail⟩
              simp only [parseUnary, hu, Option.map_some] at hrec ⊢
              obtain ⟨k, hk, hlen, hr⟩ := hrec
              refine ⟨1 + k, by simp; omega, by simp; omega, ?_⟩
              have heq : List.replicate d true ++ (true :: prefRev) =
                  List.replicate (d + 1) true ++ prefRev := by
                rw [List.replicate_succ', List.append_assoc, List.singleton_append]
              rw [heq] at hr
              exact h1.trans hr

private theorem fSatPost_qBranch (v : Option Bool) (z : Bits) :
    ∃ k, k ≤ 12 * z.length + 30 ∧
      Runs fSatPostProg ⟨some .qSave, v, Function.update (fun _ => []) .io z⟩
        ⟨none, none, Function.update (fun _ => []) .io (step2OnQuery [true] z)⟩ k := by
  have hInit : Function.update (fun _ : FSatPostStack => ([] : Bits)) .io z =
      fSatPostStore z [] [] [] [] [] [] [] [] [] [] [] [] := by
    funext k; cases k <;> rfl
  rw [hInit]
  have hDup := runs_dup fSatPostProg .io .zSave .prefRev (by decide) (by decide) (by decide)
    .qSave .qRestore rfl v (fSatPostStore z [] [] [] [] [] [] [] [] [] [] [] [])
  have hSDup : Function.update (Function.update (Function.update
      (fSatPostStore z [] [] [] [] [] [] [] [] [] [] [] []) .io []) .zSave (z.reverse ++ []))
      .prefRev (z.reverse ++ []) =
      fSatPostStore [] z.reverse z.reverse [] [] [] [] [] [] [] [] [] [] := by
    funext k; cases k <;> simp [fSatPostStore]
  simp only [fSatPostStore] at hDup
  rw [hSDup] at hDup
  have hRest := runs_transfer fSatPostProg .prefRev .io (by decide) .qRestore .qCheckTag rfl none
    (fSatPostStore [] z.reverse z.reverse [] [] [] [] [] [] [] [] [] [])
  have hSRest : Function.update (Function.update
      (fSatPostStore [] z.reverse z.reverse [] [] [] [] [] [] [] [] [] []) .prefRev [])
      .io (z.reverse.reverse ++ []) =
      fSatPostStore z z.reverse [] [] [] [] [] [] [] [] [] [] [] := by
    funext k; cases k <;> simp [fSatPostStore]
  simp only [fSatPostStore, List.length_reverse] at hRest
  rw [hSRest] at hRest
  have hPrep := hDup.trans hRest
  cases z with
  | nil =>
      have h1 : Runs fSatPostProg
          ⟨some .qCheckTag, none, fSatPostStore [] [].reverse [] [] [] [] [] [] [] [] [] [] []⟩
          ⟨some .failIo, none, fSatPostStore [] [].reverse [] [] [] [] [] [] [] [] [] [] []⟩ 1 := by
        apply Runs.step; simp [step, fSatPostProg, stepAux, fSatPostStore]
      obtain ⟨kf, hf, hkf⟩ := fSatPost_fail none []
        (fSatPostStore [] [].reverse [] [] [] [] [] [] [] [] [] [] []) rfl
      refine ⟨_, ?_, (hPrep.trans h1).trans hf⟩
      simp only [fSatPostStore, List.length_nil] at hkf ⊢; omega
  | cons b0 rest =>
      cases b0 with
      | false =>
          have h1 : Runs fSatPostProg
              ⟨some .qCheckTag, none, fSatPostStore (false :: rest) (false :: rest).reverse [] [] [] [] [] [] [] [] [] [] []⟩
              ⟨some .failIo, some false, fSatPostStore rest (false :: rest).reverse [] [] [] [] [] [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          obtain ⟨kf, hf, hkf⟩ := fSatPost_fail (some false) (false :: rest)
            (fSatPostStore rest (false :: rest).reverse [] [] [] [] [] [] [] [] [] [] []) rfl
          refine ⟨_, ?_, (hPrep.trans h1).trans hf⟩
          simp only [fSatPostStore, List.length_nil, List.length_cons] at hkf ⊢; omega
      | true =>
          let z0 := true :: rest
          have h1 : Runs fSatPostProg
              ⟨some .qCheckTag, none, fSatPostStore z0 z0.reverse [] [] [] [] [] [] [] [] [] [] []⟩
              ⟨some .qReadXLen, some true, fSatPostStore rest z0.reverse [] [] [] [] [] [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, z0, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          have hRXL := fSatPost_qReadXLen rest z0 [] (some true)
          cases hu1 : parseUnary rest with
          | none =>
              simp only [hu1, List.length_nil] at hRXL
              obtain ⟨k1, hk1, hr1⟩ := hRXL
              have hstep2 : step2OnQuery [true] z0 = true :: z0 := by
                simp [step2OnQuery, z0, parseHeader, parsePair, hu1]
              rw [hstep2]
              exact ⟨_, by simp [z0] at hk1 ⊢; omega, (hPrep.trans h1).trans hr1⟩
          | some p1 =>
              rcases p1 with ⟨n, r1⟩
              simp only [hu1, List.append_nil] at hRXL
              obtain ⟨k1, hk1, hlen1, hr1⟩ := hRXL
              have hRX := fSatPost_qReadX n r1 z0 (false :: List.replicate n true) (some false)
              by_cases hleX : n ≤ r1.length
              · simp only [hleX, ↓reduceIte] at hRX
                let x := r1.take n
                let afterX := r1.drop n
                have hRD := fSatPost_qReadD afterX z0 (x.reverse ++ (false :: List.replicate n true)) none
                cases hu2 : parseUnary afterX with
                | none =>
                    simp only [hu2] at hRD
                    obtain ⟨kD, hkD, hrD⟩ := hRD
                    have hstep2 : step2OnQuery [true] z0 = true :: z0 := by
                      simp [step2OnQuery, z0, parseHeader, parsePair, hu1, hleX, afterX, hu2]
                    rw [hstep2]
                    refine ⟨_, ?_, (((hPrep.trans h1).trans hr1).trans hRX).trans hrD⟩
                    simp only [z0, x, afterX, List.length_cons, List.length_append, List.length_reverse,
                      List.length_take, List.length_drop, List.length_replicate] at hkD ⊢
                    omega
                | some p2 =>
                    rcases p2 with ⟨d, w⟩
                    simp only [hu2] at hRD
                    obtain ⟨kD, hkD, hlenD, hrD⟩ := hRD
                    have hxlen : x.length = n := by simp [x, Nat.min_eq_left hleX]
                    have hpref : false :: (List.replicate d true ++ (x.reverse ++ (false :: List.replicate n true))) =
                        (header x d).reverse := by
                      simp [header, unary, hxlen, List.reverse_append, List.append_assoc]
                    rw [hpref] at hrD
                    have hClrIo := runs_clear fSatPostProg .io .qClearIo .qClearZSave rfl (some false)
                      (fSatPostStore w z0.reverse (header x d).reverse [] [] [] [] [] [] [] [] [] [])
                    have hSClrIo : Function.update
                        (fSatPostStore w z0.reverse (header x d).reverse [] [] [] [] [] [] [] [] [] []) .io [] =
                        fSatPostStore [] z0.reverse (header x d).reverse [] [] [] [] [] [] [] [] [] [] := by
                      funext k; cases k <;> rfl
                    simp only [fSatPostStore] at hClrIo
                    rw [hSClrIo] at hClrIo
                    have hClrZ := runs_clear fSatPostProg .zSave .qClearZSave .okEmitPref rfl none
                      (fSatPostStore [] z0.reverse (header x d).reverse [] [] [] [] [] [] [] [] [] [])
                    have hSClrZ : Function.update
                        (fSatPostStore [] z0.reverse (header x d).reverse [] [] [] [] [] [] [] [] [] []) .zSave [] =
                        fSatPostStore [] [] (header x d).reverse [] [] [] [] [] [] [] [] [] [] := by
                      funext k; cases k <;> rfl
                    simp only [fSatPostStore, List.length_reverse] at hClrZ
                    rw [hSClrZ] at hClrZ
                    have hEmit := runs_transfer fSatPostProg .prefRev .io (by decide) .okEmitPref .okPushFalse rfl none
                      (fSatPostStore [] [] (header x d).reverse [] [] [] [] [] [] [] [] [] [])
                    have hSEmit : Function.update (Function.update
                        (fSatPostStore [] [] (header x d).reverse [] [] [] [] [] [] [] [] [] []) .prefRev [])
                        .io ((header x d).reverse.reverse ++ []) =
                        Function.update (fun _ => []) .io (header x d) := by
                      funext k; cases k <;> simp [fSatPostStore]
                    simp only [fSatPostStore, List.length_reverse] at hEmit
                    rw [hSEmit] at hEmit
                    have hPushF : Runs fSatPostProg
                        ⟨some .okPushFalse, none, Function.update (fun _ => []) .io (header x d)⟩
                        ⟨some .halt, none, Function.update (fun _ => []) .io (false :: header x d)⟩ 1 := by
                      apply Runs.step
                      simp only [step, fSatPostProg, stepAux, Function.update_self]
                      congr 2; funext k; cases k <;> simp
                    have hstep2 : step2OnQuery [true] z0 = false :: header x d := by
                      simp [step2OnQuery, z0, parseHeader, parsePair, hu1, hleX, x, afterX, hu2]
                    rw [hstep2]
                    refine ⟨_, ?_, (((((((hPrep.trans h1).trans hr1).trans hRX).trans hrD).trans
                      hClrIo).trans hClrZ).trans hEmit).trans (hPushF.trans (fSatPost_halt _))⟩
                    have hafter : afterX.length = r1.length - n := by simp [afterX]
                    simp only [z0, header_length, hxlen, List.length_cons] at *
                    omega
              · simp only [hleX, ↓reduceIte] at hRX
                obtain ⟨kX, hkX, hrX⟩ := hRX
                have hstep2 : step2OnQuery [true] z0 = true :: z0 := by
                  simp [step2OnQuery, z0, parseHeader, parsePair, hu1, hleX]
                rw [hstep2]
                refine ⟨_, ?_, ((hPrep.trans h1).trans hr1).trans hrX⟩
                simp only [z0, List.length_cons, List.length_replicate] at hkX ⊢; omega

-- Skip branch helpers
private theorem fSatPost_sReadXLen (bs z acc tAcc : Bits) (v : Option Bool) :
    match parseUnary bs with
    | some (n, rest) =>
        ∃ k, k ≤ bs.length + 1 ∧ n + rest.length ≤ bs.length ∧
          Runs fSatPostProg
            ⟨some .sReadXLen, v, fSatPostStore bs z.reverse acc acc tAcc [] [] [] [] [] [] [] []⟩
            ⟨some .sReadX, some false,
              fSatPostStore rest z.reverse (false :: (List.replicate n true ++ acc))
                (List.replicate n true ++ acc) (List.replicate (n + 2) false ++ tAcc)
                [] [] [] [] [] [] [] []⟩ k
    | none =>
        ∃ k, k ≤ 4 * bs.length + 2 * acc.length + tAcc.length + z.length + 20 ∧
          Runs fSatPostProg
            ⟨some .sReadXLen, v, fSatPostStore bs z.reverse acc acc tAcc [] [] [] [] [] [] [] []⟩
            ⟨none, none, Function.update (fun _ => []) .io (true :: z)⟩ k := by
  induction bs generalizing acc tAcc v with
  | nil =>
      simp only [parseUnary]
      have h1 : Runs fSatPostProg
          ⟨some .sReadXLen, v, fSatPostStore [] z.reverse acc acc tAcc [] [] [] [] [] [] [] []⟩
          ⟨some .failIo, none, fSatPostStore [] z.reverse acc acc tAcc [] [] [] [] [] [] [] []⟩ 1 := by
        apply Runs.step; simp [step, fSatPostProg, stepAux, fSatPostStore]
      obtain ⟨kf, hf, hkf⟩ := fSatPost_fail none z
        (fSatPostStore [] z.reverse acc acc tAcc [] [] [] [] [] [] [] []) rfl
      refine ⟨1 + kf, ?_, h1.trans hf⟩
      simp only [fSatPostStore, List.length_nil] at hkf ⊢; omega
  | cons b rest ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          refine ⟨1, by simp, by simp, ?_⟩
          apply Runs.step
          simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_cons, List.tail_cons,
            Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
            List.replicate_zero, List.nil_append]
          congr 2; funext k; cases k <;> simp [fSatPostStore]
      | true =>
          have h1 : Runs fSatPostProg
              ⟨some .sReadXLen, v, fSatPostStore (true :: rest) z.reverse acc acc tAcc [] [] [] [] [] [] [] []⟩
              ⟨some .sReadXLen, some true,
                fSatPostStore rest z.reverse (true :: acc) (true :: acc) (false :: tAcc) [] [] [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          have hrec := ih (true :: acc) (false :: tAcc) (some true)
          cases hu : parseUnary rest with
          | none =>
              simp only [parseUnary, hu, Option.map_none] at hrec ⊢
              obtain ⟨k, hk, hr⟩ := hrec
              refine ⟨1 + k, ?_, h1.trans hr⟩
              simp only [List.length_cons] at hk ⊢; omega
          | some p =>
              rcases p with ⟨n, r⟩
              simp only [parseUnary, hu, Option.map_some] at hrec ⊢
              obtain ⟨k, hk, hlen, hr⟩ := hrec
              refine ⟨1 + k, by simp; omega, by simp; omega, ?_⟩
              have heq1 : List.replicate n true ++ (true :: acc) =
                  List.replicate (n + 1) true ++ acc := by
                rw [List.replicate_succ', List.append_assoc, List.singleton_append]
              have heq2 : List.replicate (n + 2) false ++ (false :: tAcc) =
                  List.replicate (n + 1 + 2) false ++ tAcc := by
                simp only [show n + 1 + 2 = (n + 2) + 1 by omega, List.replicate_succ',
                  List.append_assoc, List.singleton_append]
              rw [heq1, heq2] at hr
              exact h1.trans hr

private theorem fSatPost_sReadX (n : ℕ) (rest z prefRev target : Bits) (v : Option Bool) :
    if n ≤ rest.length then
      Runs fSatPostProg
        ⟨some .sReadX, v, fSatPostStore rest z.reverse prefRev (List.replicate n true) target [] [] [] [] [] [] [] []⟩
        ⟨some .sReadD, none,
          fSatPostStore (rest.drop n) z.reverse ((rest.take n).reverse ++ prefRev) [] target [] [] [] [] [] [] [] []⟩
        (n + 1)
    else
      ∃ k, k ≤ n + 2 * rest.length + prefRev.length + target.length + z.length + 20 ∧
        Runs fSatPostProg
          ⟨some .sReadX, v, fSatPostStore rest z.reverse prefRev (List.replicate n true) target [] [] [] [] [] [] [] []⟩
          ⟨none, none, Function.update (fun _ => []) .io (true :: z)⟩ k := by
  induction n generalizing rest prefRev v with
  | zero =>
      simp only [Nat.zero_le, ↓reduceIte, List.replicate_zero, List.drop_zero, List.take_zero,
        List.reverse_nil, List.nil_append]
      apply Runs.step
      simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 2; funext k; cases k <;> rfl
  | succ n ih =>
      cases rest with
      | nil =>
          simp only [List.length_nil]
          rw [if_neg (by omega)]
          have h1 : Runs fSatPostProg
              ⟨some .sReadX, v, fSatPostStore [] z.reverse prefRev (List.replicate (n + 1) true) target [] [] [] [] [] [] [] []⟩
              ⟨some .failIo, none, fSatPostStore [] z.reverse prefRev (List.replicate n true) target [] [] [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.replicate_succ, List.head?_cons,
              List.tail_cons, Option.isSome_some, Bool.cond_true, Function.update_of_ne,
              ne_eq, reduceCtorEq, not_false_eq_true, List.head?_nil, List.tail_nil,
              Option.isSome_none, Bool.cond_false]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          obtain ⟨kf, hf, hkf⟩ := fSatPost_fail none z
            (fSatPostStore [] z.reverse prefRev (List.replicate n true) target [] [] [] [] [] [] [] []) rfl
          refine ⟨1 + kf, ?_, h1.trans hf⟩
          simp only [fSatPostStore, List.length_nil, List.length_replicate] at hkf ⊢; omega
      | cons b bs =>
          have h1 : Runs fSatPostProg
              ⟨some .sReadX, v, fSatPostStore (b :: bs) z.reverse prefRev (List.replicate (n + 1) true) target [] [] [] [] [] [] [] []⟩
              ⟨some .sReadX, some b, fSatPostStore bs z.reverse (b :: prefRev) (List.replicate n true) target [] [] [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.replicate_succ, List.head?_cons,
              List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true,
              Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          have hrec := ih bs (b :: prefRev) (some b)
          by_cases hle : n ≤ bs.length
          · have hle' : n + 1 ≤ (b :: bs).length := by simp; omega
            simp only [hle, hle', ↓reduceIte] at hrec ⊢
            simpa [List.take_succ_cons, List.drop_succ_cons, List.reverse_cons,
              List.append_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans hrec
          · have hle' : ¬ n + 1 ≤ (b :: bs).length := by simp; omega
            simp only [hle, hle', ↓reduceIte] at hrec ⊢
            obtain ⟨k, hk, hr⟩ := hrec
            refine ⟨1 + k, ?_, h1.trans hr⟩
            simp only [List.length_cons] at hk ⊢; omega

private theorem fSatPost_sReadD (bs z prefRev target expAcc : Bits) (v : Option Bool) :
    match parseUnary bs with
    | some (d, tail) =>
        ∃ k, k ≤ bs.length + 1 ∧ d + tail.length ≤ bs.length ∧
          Runs fSatPostProg
            ⟨some .sReadD, v, fSatPostStore bs z.reverse prefRev [] target [] [] expAcc [] [] [] [] []⟩
            ⟨some .sCheckD, some false,
              fSatPostStore tail z.reverse (false :: (List.replicate d true ++ prefRev)) [] target
                [] [] (List.replicate d true ++ expAcc) [] [] [] [] []⟩ k
    | none =>
        ∃ k, k ≤ 4 * bs.length + prefRev.length + target.length + expAcc.length + z.length + 20 ∧
          Runs fSatPostProg
            ⟨some .sReadD, v, fSatPostStore bs z.reverse prefRev [] target [] [] expAcc [] [] [] [] []⟩
            ⟨none, none, Function.update (fun _ => []) .io (true :: z)⟩ k := by
  induction bs generalizing prefRev expAcc v with
  | nil =>
      simp only [parseUnary]
      have h1 : Runs fSatPostProg
          ⟨some .sReadD, v, fSatPostStore [] z.reverse prefRev [] target [] [] expAcc [] [] [] [] []⟩
          ⟨some .failIo, none, fSatPostStore [] z.reverse prefRev [] target [] [] expAcc [] [] [] [] []⟩ 1 := by
        apply Runs.step; simp [step, fSatPostProg, stepAux, fSatPostStore]
      obtain ⟨kf, hf, hkf⟩ := fSatPost_fail none z
        (fSatPostStore [] z.reverse prefRev [] target [] [] expAcc [] [] [] [] []) rfl
      refine ⟨1 + kf, ?_, h1.trans hf⟩
      simp only [fSatPostStore, List.length_nil] at hkf ⊢; omega
  | cons b rest ih =>
      cases b with
      | false =>
          simp only [parseUnary]
          refine ⟨1, by simp, by simp, ?_⟩
          apply Runs.step
          simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_cons, List.tail_cons,
            Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false,
            List.replicate_zero, List.nil_append]
          congr 2; funext k; cases k <;> simp [fSatPostStore]
      | true =>
          have h1 : Runs fSatPostProg
              ⟨some .sReadD, v, fSatPostStore (true :: rest) z.reverse prefRev [] target [] [] expAcc [] [] [] [] []⟩
              ⟨some .sReadD, some true,
                fSatPostStore rest z.reverse (true :: prefRev) [] target [] [] (true :: expAcc) [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          have hrec := ih (true :: prefRev) (true :: expAcc) (some true)
          cases hu : parseUnary rest with
          | none =>
              simp only [parseUnary, hu, Option.map_none] at hrec ⊢
              obtain ⟨k, hk, hr⟩ := hrec
              refine ⟨1 + k, ?_, h1.trans hr⟩
              simp only [List.length_cons] at hk ⊢; omega
          | some p =>
              rcases p with ⟨d, tail⟩
              simp only [parseUnary, hu, Option.map_some] at hrec ⊢
              obtain ⟨k, hk, hlen, hr⟩ := hrec
              refine ⟨1 + k, by simp; omega, by simp; omega, ?_⟩
              have heq1 : List.replicate d true ++ (true :: prefRev) =
                  List.replicate (d + 1) true ++ prefRev := by
                rw [List.replicate_succ', List.append_assoc, List.singleton_append]
              have heq2 : List.replicate d true ++ (true :: expAcc) =
                  List.replicate (d + 1) true ++ expAcc := by
                rw [List.replicate_succ', List.append_assoc, List.singleton_append]
              rw [heq1, heq2] at hr
              exact h1.trans hr

private theorem fSatPost_sReadTail (tail z prefRev target capAcc exp : Bits) (v : Option Bool) :
    if isAllZero tail = true then
      Runs fSatPostProg
        ⟨some .sReadTail, v, fSatPostStore tail z.reverse prefRev [] target [] capAcc exp [] [] [] [] []⟩
        ⟨some .dblCmp, none,
          fSatPostStore [] z.reverse prefRev [] target [false]
            (List.replicate (tail.length + 1) true ++ capAcc) exp [true] [] [] [] []⟩
        (tail.length + 1)
    else
      ∃ k, k ≤ 2 * tail.length + prefRev.length + target.length + capAcc.length + exp.length + z.length + 20 ∧
        Runs fSatPostProg
          ⟨some .sReadTail, v, fSatPostStore tail z.reverse prefRev [] target [] capAcc exp [] [] [] [] []⟩
          ⟨none, none, Function.update (fun _ => []) .io (true :: z)⟩ k := by
  induction tail generalizing capAcc v with
  | nil =>
      simp only [isAllZero, List.all_nil, ↓reduceIte, List.length_nil, Nat.zero_add,
        List.replicate_one, List.singleton_append]
      apply Runs.step
      simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_nil, List.tail_nil,
        Option.isSome_none, Bool.cond_false]
      congr 2; funext k; cases k <;> simp [fSatPostStore]
  | cons b bs ih =>
      cases b with
      | true =>
          simp only [isAllZero, List.all_cons, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have h1 : Runs fSatPostProg
              ⟨some .sReadTail, v, fSatPostStore (true :: bs) z.reverse prefRev [] target [] capAcc exp [] [] [] [] []⟩
              ⟨some .failIo, some true, fSatPostStore bs z.reverse prefRev [] target [] capAcc exp [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          obtain ⟨kf, hf, hkf⟩ := fSatPost_fail (some true) z
            (fSatPostStore bs z.reverse prefRev [] target [] capAcc exp [] [] [] [] []) rfl
          refine ⟨1 + kf, ?_, h1.trans hf⟩
          simp only [fSatPostStore, List.length_nil, List.length_cons] at hkf ⊢; omega
      | false =>
          have h1 : Runs fSatPostProg
              ⟨some .sReadTail, v, fSatPostStore (false :: bs) z.reverse prefRev [] target [] capAcc exp [] [] [] [] []⟩
              ⟨some .sReadTail, some false,
                fSatPostStore bs z.reverse prefRev [] target [] (true :: capAcc) exp [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          have hrec := ih (true :: capAcc) (some false)
          have hiz : isAllZero (false :: bs) = isAllZero bs := by simp [isAllZero]
          rw [hiz]
          by_cases hz : isAllZero bs = true
          · simp only [hz, ↓reduceIte] at hrec ⊢
            have heq : List.replicate (bs.length + 1) true ++ (true :: capAcc) =
                List.replicate ((false :: bs).length + 1) true ++ capAcc := by
              simp only [List.length_cons]
              rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
            rw [heq] at hrec
            simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans hrec
          · simp only [hz, ↓reduceIte] at hrec ⊢
            obtain ⟨k, hk, hr⟩ := hrec
            refine ⟨1 + k, ?_, h1.trans hr⟩
            simp only [List.length_cons] at hk ⊢; omega

private theorem fSatPost_cmpLoop (acc cap z prefRev base : Bits) (v : Option Bool) :
    if acc.length = cap.length then
      Runs fSatPostProg
        ⟨some .cmpLoop, v, fSatPostStore [] z.reverse prefRev [] [] base cap [] acc [] [] [] []⟩
        ⟨some .okClearBase, none, fSatPostStore [] z.reverse prefRev [] [] base [] [] [] [] [] [] []⟩
        (acc.length + 1)
    else
      ∃ k, k ≤ 2 * acc.length + 2 * cap.length + prefRev.length + base.length + z.length + 20 ∧
        Runs fSatPostProg
          ⟨some .cmpLoop, v, fSatPostStore [] z.reverse prefRev [] [] base cap [] acc [] [] [] []⟩
          ⟨none, none, Function.update (fun _ => []) .io (true :: z)⟩ k := by
  induction acc generalizing cap v with
  | nil =>
      cases cap with
      | nil =>
          simp only [List.length_nil, ↓reduceIte, Nat.zero_add]
          apply Runs.step
          simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_nil, List.tail_nil,
            Option.isSome_none, Bool.cond_false, Function.update_of_ne, ne_eq, reduceCtorEq,
            not_false_eq_true]
          congr 2; funext k; cases k <;> simp [fSatPostStore]
      | cons c cs =>
          simp only [List.length_nil, List.length_cons, Nat.zero_ne_add_one, ↓reduceIte]
          have h1 : Runs fSatPostProg
              ⟨some .cmpLoop, v, fSatPostStore [] z.reverse prefRev [] [] base (c :: cs) [] [] [] [] [] []⟩
              ⟨some .failIo, some c, fSatPostStore [] z.reverse prefRev [] [] base cs [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_nil, List.tail_nil,
              Option.isSome_none, Bool.cond_false, List.head?_cons, List.tail_cons,
              Option.isSome_some, Bool.cond_true, Function.update_of_ne, ne_eq, reduceCtorEq,
              not_false_eq_true]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          obtain ⟨kf, hf, hkf⟩ := fSatPost_fail (some c) z
            (fSatPostStore [] z.reverse prefRev [] [] base cs [] [] [] [] [] []) rfl
          refine ⟨1 + kf, ?_, h1.trans hf⟩
          simp only [fSatPostStore, List.length_nil, List.length_cons] at hkf ⊢; omega
  | cons a as ih =>
      cases cap with
      | nil =>
          simp only [List.length_cons, List.length_nil, Nat.add_one_ne_zero, ↓reduceIte]
          have h1 : Runs fSatPostProg
              ⟨some .cmpLoop, v, fSatPostStore [] z.reverse prefRev [] [] base [] [] (a :: as) [] [] [] []⟩
              ⟨some .failIo, none, fSatPostStore [] z.reverse prefRev [] [] base [] [] as [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Bool.cond_true, Function.update_of_ne, ne_eq, reduceCtorEq,
              not_false_eq_true, List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          obtain ⟨kf, hf, hkf⟩ := fSatPost_fail none z
            (fSatPostStore [] z.reverse prefRev [] [] base [] [] as [] [] [] []) rfl
          refine ⟨1 + kf, ?_, h1.trans hf⟩
          simp only [fSatPostStore, List.length_nil, List.length_cons] at hkf ⊢; omega
      | cons c cs =>
          have h1 : Runs fSatPostProg
              ⟨some .cmpLoop, v, fSatPostStore [] z.reverse prefRev [] [] base (c :: cs) [] (a :: as) [] [] [] []⟩
              ⟨some .cmpLoop, some c, fSatPostStore [] z.reverse prefRev [] [] base cs [] as [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Bool.cond_true, Function.update_of_ne, ne_eq, reduceCtorEq,
              not_false_eq_true]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          have hrec := ih cs (some c)
          by_cases heq : as.length = cs.length
          · have heq' : (a :: as).length = (c :: cs).length := by simp; omega
            simp only [heq, heq', ↓reduceIte] at hrec ⊢
            simpa [List.length_cons, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans hrec
          · have heq' : (a :: as).length ≠ (c :: cs).length := by simp; omega
            simp only [heq, heq', ↓reduceIte] at hrec ⊢
            obtain ⟨k, hk, hr⟩ := hrec
            refine ⟨1 + k, ?_, h1.trans hr⟩
            simp only [List.length_cons] at hk ⊢; omega

private theorem fSatPost_sBranch (v : Option Bool) (z : Bits) :
    ∃ k, k ≤ 10 * z.length ^ 3 + 50 * z.length ^ 2 + 120 * z.length + 120 ∧
      Runs fSatPostProg ⟨some .sSave, v, Function.update (fun _ => []) .io z⟩
        ⟨none, none, Function.update (fun _ => []) .io (fSatOnSkip z)⟩ k := by
  have hInit : Function.update (fun _ : FSatPostStack => ([] : Bits)) .io z =
      fSatPostStore z [] [] [] [] [] [] [] [] [] [] [] [] := by
    funext k; cases k <;> rfl
  rw [hInit]
  have hDup := runs_dup fSatPostProg .io .zSave .prefRev (by decide) (by decide) (by decide)
    .sSave .sRestore rfl v (fSatPostStore z [] [] [] [] [] [] [] [] [] [] [] [])
  have hSDup : Function.update (Function.update (Function.update
      (fSatPostStore z [] [] [] [] [] [] [] [] [] [] [] []) .io []) .zSave (z.reverse ++ []))
      .prefRev (z.reverse ++ []) =
      fSatPostStore [] z.reverse z.reverse [] [] [] [] [] [] [] [] [] [] := by
    funext k; cases k <;> simp [fSatPostStore]
  simp only [fSatPostStore] at hDup
  rw [hSDup] at hDup
  have hRest := runs_transfer fSatPostProg .prefRev .io (by decide) .sRestore .sCheckTag rfl none
    (fSatPostStore [] z.reverse z.reverse [] [] [] [] [] [] [] [] [] [])
  have hSRest : Function.update (Function.update
      (fSatPostStore [] z.reverse z.reverse [] [] [] [] [] [] [] [] [] []) .prefRev [])
      .io (z.reverse.reverse ++ []) =
      fSatPostStore z z.reverse [] [] [] [] [] [] [] [] [] [] [] := by
    funext k; cases k <;> simp [fSatPostStore]
  simp only [fSatPostStore, List.length_reverse] at hRest
  rw [hSRest] at hRest
  have hPrep := hDup.trans hRest
  cases z with
  | nil =>
      have h1 : Runs fSatPostProg
          ⟨some .sCheckTag, none, fSatPostStore [] [].reverse [] [] [] [] [] [] [] [] [] [] []⟩
          ⟨some .failIo, none, fSatPostStore [] [].reverse [] [] [] [] [] [] [] [] [] [] []⟩ 1 := by
        apply Runs.step; simp [step, fSatPostProg, stepAux, fSatPostStore]
      obtain ⟨kf, hf, hkf⟩ := fSatPost_fail none []
        (fSatPostStore [] [].reverse [] [] [] [] [] [] [] [] [] [] []) rfl
      refine ⟨_, ?_, (hPrep.trans h1).trans hf⟩
      simp only [fSatPostStore, List.length_nil] at hkf ⊢; omega
  | cons b0 rest =>
      cases b0 with
      | true =>
          have h1 : Runs fSatPostProg
              ⟨some .sCheckTag, none, fSatPostStore (true :: rest) (true :: rest).reverse [] [] [] [] [] [] [] [] [] [] []⟩
              ⟨some .failIo, some true, fSatPostStore rest (true :: rest).reverse [] [] [] [] [] [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          obtain ⟨kf, hf, hkf⟩ := fSatPost_fail (some true) (true :: rest)
            (fSatPostStore rest (true :: rest).reverse [] [] [] [] [] [] [] [] [] [] []) rfl
          refine ⟨_, ?_, (hPrep.trans h1).trans hf⟩
          simp only [fSatPostStore, List.length_nil, List.length_cons] at hkf ⊢; omega
      | false =>
          let z0 := false :: rest
          have h1 : Runs fSatPostProg
              ⟨some .sCheckTag, none, fSatPostStore z0 z0.reverse [] [] [] [] [] [] [] [] [] [] []⟩
              ⟨some .sReadXLen, some false, fSatPostStore rest z0.reverse [] [] [] [] [] [] [] [] [] [] []⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, fSatPostStore, z0, List.head?_cons, List.tail_cons,
              Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false]
            congr 2; funext k; cases k <;> simp [fSatPostStore]
          have hRXL := fSatPost_sReadXLen rest z0 [] [] (some false)
          cases hu1 : parseUnary rest with
          | none =>
              simp only [hu1, List.length_nil] at hRXL
              obtain ⟨k1, hk1, hr1⟩ := hRXL
              have hsk : fSatOnSkip z0 = true :: z0 := by
                simp [fSatOnSkip, z0, parseHeader, parsePair, hu1]
              rw [hsk]
              exact ⟨_, by simp [z0] at hk1 ⊢; omega, (hPrep.trans h1).trans hr1⟩
          | some p1 =>
              rcases p1 with ⟨n, r1⟩
              simp only [hu1, List.append_nil] at hRXL
              obtain ⟨k1, hk1, hlen1, hr1⟩ := hRXL
              have hRX := fSatPost_sReadX n r1 z0 (false :: List.replicate n true)
                (List.replicate (n + 2) false) (some false)
              by_cases hleX : n ≤ r1.length
              · simp only [hleX, ↓reduceIte] at hRX
                let x := r1.take n
                let afterX := r1.drop n
                have hRD := fSatPost_sReadD afterX z0 (x.reverse ++ (false :: List.replicate n true))
                  (List.replicate (n + 2) false) [] none
                cases hu2 : parseUnary afterX with
                | none =>
                    simp only [hu2, List.length_nil] at hRD
                    obtain ⟨kD, hkD, hrD⟩ := hRD
                    have hsk : fSatOnSkip z0 = true :: z0 := by
                      simp [fSatOnSkip, z0, parseHeader, parsePair, hu1, hleX, afterX, hu2]
                    rw [hsk]
                    refine ⟨_, ?_, (((hPrep.trans h1).trans hr1).trans hRX).trans hrD⟩
                    simp only [z0, x, afterX, List.length_cons, List.length_append, List.length_reverse,
                      List.length_take, List.length_drop, List.length_replicate] at hkD ⊢
                    omega
                | some p2 =>
                    rcases p2 with ⟨d, tail⟩
                    simp only [hu2, List.append_nil] at hRD
                    obtain ⟨kD, hkD, hlenD, hrD⟩ := hRD
                    have hxlen : x.length = n := by simp [x, Nat.min_eq_left hleX]
                    have hph : parseHeader rest = some (x, d, tail) := by
                      simp [parseHeader, parsePair, hu1, hleX, x, afterX, hu2]
                    have hpref : false :: (List.replicate d true ++ (x.reverse ++ (false :: List.replicate n true))) =
                        (header x d).reverse := by
                      simp [header, unary, hxlen, List.reverse_append, List.append_assoc]
                    rw [hpref] at hrD
                    have hafter : afterX.length = r1.length - n := by simp [afterX]
                    by_cases hd1 : 1 ≤ d
                    · cases d with
                      | zero => omega
                      | succ d' =>
                          have hChkD : Runs fSatPostProg
                              ⟨some .sCheckD, some false,
                                fSatPostStore tail z0.reverse (header x (d' + 1)).reverse []
                                  (List.replicate (n + 2) false) [] [] (List.replicate (d' + 1) true) [] [] [] [] []⟩
                              ⟨some .sReadTail, some true,
                                fSatPostStore tail z0.reverse (header x (d' + 1)).reverse []
                                  (List.replicate (n + 2) false) [] [] (List.replicate (d' + 1) true) [] [] [] [] []⟩ 1 := by
                            apply Runs.step
                            simp only [step, fSatPostProg, stepAux, fSatPostStore, List.replicate_succ,
                              List.head?_cons, Option.isSome_some, Bool.cond_true]
                          have hRT := fSatPost_sReadTail tail z0 (header x (d' + 1)).reverse
                            (List.replicate (n + 2) false) [] (List.replicate (d' + 1) true) (some true)
                          by_cases hzero : isAllZero tail = true
                          · simp only [hzero, ↓reduceIte, List.append_nil] at hRT
                            let S₀ := fSatPostStore [] z0.reverse (header x (d' + 1)).reverse []
                              (List.replicate (n + 2) false) [false]
                              (List.replicate (tail.length + 1) true) (List.replicate (d' + 1) true)
                              [true] [] [] [] []
                            -- CeilPow2
                            obtain ⟨S₁, s₁, hCeil, hs₁, ht₁, hb₁, htt₁, hbt₁, hoth₁⟩ :=
                              runs_ceilPow2 fSatPostCeilStacks_distinct fSatPostCeilProg none S₀
                                (by simp [fSatPostCeilStacks, S₀, fSatPostStore])
                                (by simp [fSatPostCeilStacks, S₀, fSatPostStore]) rfl rfl
                            have hS₁_base : (S₁ .base).length = 2 ^ Nat.clog 2 (n + 2) := by
                              simpa [fSatPostCeilStacks, S₀, fSatPostStore] using hb₁
                            have hS₁_cap : S₁ .cap = List.replicate (tail.length + 1) true := by
                              rw [hoth₁ .cap (by simp [CeilPow2Stacks.mem, fSatPostCeilStacks])]; rfl
                            have hS₁_exp : S₁ .exp = List.replicate (d' + 1) true := by
                              rw [hoth₁ .exp (by simp [CeilPow2Stacks.mem, fSatPostCeilStacks])]; rfl
                            have hS₁_acc : S₁ .acc = [true] := by
                              rw [hoth₁ .acc (by simp [CeilPow2Stacks.mem, fSatPostCeilStacks])]; rfl
                            have hS₁_next : S₁ .next = [] := by
                              rw [hoth₁ .next (by simp [CeilPow2Stacks.mem, fSatPostCeilStacks])]; rfl
                            have hS₁_cTmp : S₁ .cTmp = [] := by
                              rw [hoth₁ .cTmp (by simp [CeilPow2Stacks.mem, fSatPostCeilStacks])]; rfl
                            -- PowCapped
                            obtain ⟨S₂, s₂, hPow, hs₂, hb₂, hcap₂, hexp₂, hacc₂, hnx₂, hbt₂, hat₂, hct₂, hoth₂⟩ :=
                              runs_powCapped fSatPostPowStacks_distinct fSatPostPowProg none S₁
                                (by dsimp [fSatPostPowStacks]; rw [hS₁_base]; exact Nat.one_le_two_pow)
                                (by dsimp [fSatPostPowStacks]; rw [hS₁_acc, hS₁_cap]; simp)
                                hS₁_next hbt₁ htt₁ hS₁_cTmp
                            have hS₂_base_len : (S₂ .base).length = 2 ^ Nat.clog 2 (n + 2) := by
                              dsimp [fSatPostPowStacks] at hb₂; rw [hb₂, hS₁_base]
                            have hS₂_cap_len : (S₂ .cap).length = tail.length + 1 := by
                              dsimp [fSatPostPowStacks] at hcap₂; rw [hcap₂, hS₁_cap]; simp
                            have hS₂_acc_len : (S₂ .acc).length =
                                powCapped (2 ^ Nat.clog 2 (n + 2)) (tail.length + 1) (d' + 1) := by
                              dsimp [fSatPostPowStacks] at hacc₂; rw [hacc₂, hS₁_base, hS₁_cap, hS₁_exp]; simp
                            -- Pop 1 from cap
                            cases hcap_c : S₂ .cap with
                            | nil => rw [hcap_c] at hS₂_cap_len; simp at hS₂_cap_len
                            | cons capHd capTl =>
                                have hcapTl_len : capTl.length = tail.length := by
                                  rw [hcap_c] at hS₂_cap_len; simp at hS₂_cap_len; exact hS₂_cap_len
                                have hPopCap : Runs fSatPostProg ⟨some .cmpPopCap, none, S₂⟩
                                    ⟨some .cmpLoop, some capHd,
                                      fSatPostStore [] z0.reverse (header x (d' + 1)).reverse [] []
                                        (S₂ .base) capTl [] (S₂ .acc) [] [] [] []⟩ 1 := by
                                  apply Runs.step
                                  simp only [step, fSatPostProg, stepAux, hcap_c, List.head?_cons, List.tail_cons]
                                  congr 2; funext k
                                  cases k with
                                  | io =>
                                      simp only [Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, fSatPostStore]
                                      rw [hoth₂ .io (by simp [PowCappedStacks.mem, fSatPostPowStacks]),
                                        hoth₁ .io (by simp [CeilPow2Stacks.mem, fSatPostCeilStacks])]; rfl
                                  | zSave =>
                                      simp only [Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, fSatPostStore]
                                      rw [hoth₂ .zSave (by simp [PowCappedStacks.mem, fSatPostPowStacks]),
                                        hoth₁ .zSave (by simp [CeilPow2Stacks.mem, fSatPostCeilStacks])]; rfl
                                  | prefRev =>
                                      simp only [Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, fSatPostStore]
                                      rw [hoth₂ .prefRev (by simp [PowCappedStacks.mem, fSatPostPowStacks]),
                                        hoth₁ .prefRev (by simp [CeilPow2Stacks.mem, fSatPostCeilStacks])]; rfl
                                  | xLen =>
                                      simp only [Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, fSatPostStore]
                                      rw [hoth₂ .xLen (by simp [PowCappedStacks.mem, fSatPostPowStacks]),
                                        hoth₁ .xLen (by simp [CeilPow2Stacks.mem, fSatPostCeilStacks])]; rfl
                                  | target =>
                                      simp only [Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, fSatPostStore]
                                      rw [hoth₂ .target (by simp [PowCappedStacks.mem, fSatPostPowStacks])]
                                      exact ht₁
                                  | base => simp [fSatPostStore]
                                  | cap => simp [fSatPostStore]
                                  | exp => dsimp [fSatPostPowStacks] at hexp₂; simp [fSatPostStore, hexp₂]
                                  | acc => simp [fSatPostStore]
                                  | next => dsimp [fSatPostPowStacks] at hnx₂; simp [fSatPostStore, hnx₂]
                                  | bTmp => dsimp [fSatPostPowStacks] at hbt₂; simp [fSatPostStore, hbt₂]
                                  | aTmp => dsimp [fSatPostPowStacks] at hat₂; simp [fSatPostStore, hat₂]
                                  | cTmp => dsimp [fSatPostPowStacks] at hct₂; simp [fSatPostStore, hct₂]
                                have hB_le : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * n + 4 := by
                                  have hpos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by decide : 1 < 2) (by omega)
                                  have hlt' : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 :=
                                    Nat.pow_pred_clog_lt_self (b := 2) (x := n + 2) (by omega)
                                  have heq : 2 ^ Nat.clog 2 (n + 2) = 2 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
                                    conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ, Nat.mul_comm]
                                  omega
                                have hs₁_le : s₁ ≤ 3 * z0.length ^ 2 + 20 * z0.length + 30 := by
                                  simp only [fSatPostCeilStacks, S₀, fSatPostStore, List.length_replicate] at hs₁
                                  have hring : (n + 2 + 1) * (3 * (n + 2) + 3) = 3 * n ^ 2 + 18 * n + 27 := by ring
                                  have hn_le : n ≤ z0.length := by simp [z0]; omega
                                  have hsq : n ^ 2 ≤ z0.length ^ 2 := Nat.pow_le_pow_left hn_le 2
                                  omega
                                have hs₂_le : s₂ ≤ 8 * z0.length ^ 3 + 30 * z0.length ^ 2 + 40 * z0.length + 30 := by
                                  dsimp [fSatPostPowStacks] at hs₂
                                  rw [hS₁_exp, hS₁_base, hS₁_cap] at hs₂
                                  simp only [List.length_replicate] at hs₂
                                  have hdz : d' + 1 ≤ z0.length := by simp [z0]; omega
                                  have htz : tail.length ≤ z0.length := by simp [z0]; omega
                                  have hBz : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * z0.length + 4 := by simp [z0]; omega
                                  have h1' : 2 ^ Nat.clog 2 (n + 2) * (2 * (tail.length + 1) + 4) ≤
                                      (2 * z0.length + 4) * (2 * z0.length + 6) :=
                                    Nat.mul_le_mul hBz (by omega)
                                  have h2' : (2 * z0.length + 4) * (2 * z0.length + 6) =
                                      4 * z0.length ^ 2 + 20 * z0.length + 24 := by ring
                                  have h3' : (d' + 1) * (4 * z0.length ^ 2 + 23 * z0.length + 33) ≤
                                      z0.length * (4 * z0.length ^ 2 + 23 * z0.length + 33) :=
                                    Nat.mul_le_mul_right _ hdz
                                  have h4' : z0.length * (4 * z0.length ^ 2 + 23 * z0.length + 33) =
                                      4 * z0.length ^ 3 + 23 * z0.length ^ 2 + 33 * z0.length := by ring
                                  have h5' : (d' + 1) * (2 ^ Nat.clog 2 (n + 2) * (2 * (tail.length + 1) + 4) +
                                      3 * (tail.length + 1) + 6) ≤
                                      (d' + 1) * (4 * z0.length ^ 2 + 23 * z0.length + 33) :=
                                    Nat.mul_le_mul_left _ (by omega)
                                  omega
                                have hpow_iff : (S₂ .acc).length = capTl.length ↔
                                    tail.length = satPadLen x.length (d' + 1) := by
                                  rw [hS₂_acc_len, hcapTl_len,
                                    powCapped_eq_iff (Nat.one_le_two_pow)]
                                  simp only [satPadLen, hxlen]
                                  rw [Nat.pow_mul']
                                have hCmp := fSatPost_cmpLoop (S₂ .acc) capTl z0
                                  (header x (d' + 1)).reverse (S₂ .base) (some capHd)
                                by_cases heqLen : (S₂ .acc).length = capTl.length
                                · simp only [heqLen, ↓reduceIte] at hCmp
                                  have hpad : tail.length = satPadLen x.length (d' + 1) := hpow_iff.mp heqLen
                                  have hClrB := runs_clear fSatPostProg .base .okClearBase .okClearZSave rfl none
                                    (fSatPostStore [] z0.reverse (header x (d' + 1)).reverse [] [] (S₂ .base) [] [] [] [] [] [] [])
                                  have hSClrB : Function.update
                                      (fSatPostStore [] z0.reverse (header x (d' + 1)).reverse [] [] (S₂ .base) [] [] [] [] [] [] []) .base [] =
                                      fSatPostStore [] z0.reverse (header x (d' + 1)).reverse [] [] [] [] [] [] [] [] [] [] := by
                                    funext k; cases k <;> rfl
                                  simp only [fSatPostStore] at hClrB
                                  rw [hSClrB] at hClrB
                                  have hClrZ := runs_clear fSatPostProg .zSave .okClearZSave .okEmitPref rfl none
                                    (fSatPostStore [] z0.reverse (header x (d' + 1)).reverse [] [] [] [] [] [] [] [] [] [])
                                  have hSClrZ : Function.update
                                      (fSatPostStore [] z0.reverse (header x (d' + 1)).reverse [] [] [] [] [] [] [] [] [] []) .zSave [] =
                                      fSatPostStore [] [] (header x (d' + 1)).reverse [] [] [] [] [] [] [] [] [] [] := by
                                    funext k; cases k <;> rfl
                                  simp only [fSatPostStore, List.length_reverse] at hClrZ
                                  rw [hSClrZ] at hClrZ
                                  have hEmit := runs_transfer fSatPostProg .prefRev .io (by decide) .okEmitPref .okPushFalse rfl none
                                    (fSatPostStore [] [] (header x (d' + 1)).reverse [] [] [] [] [] [] [] [] [] [])
                                  have hSEmit : Function.update (Function.update
                                      (fSatPostStore [] [] (header x (d' + 1)).reverse [] [] [] [] [] [] [] [] [] []) .prefRev [])
                                      .io ((header x (d' + 1)).reverse.reverse ++ []) =
                                      Function.update (fun _ => []) .io (header x (d' + 1)) := by
                                    funext k; cases k <;> simp [fSatPostStore]
                                  simp only [fSatPostStore, List.length_reverse] at hEmit
                                  rw [hSEmit] at hEmit
                                  have hPushF : Runs fSatPostProg
                                      ⟨some .okPushFalse, none, Function.update (fun _ => []) .io (header x (d' + 1))⟩
                                      ⟨some .halt, none, Function.update (fun _ => []) .io (false :: header x (d' + 1))⟩ 1 := by
                                    apply Runs.step
                                    simp only [step, fSatPostProg, stepAux, Function.update_self]
                                    congr 2; funext k; cases k <;> simp
                                  have hsk : fSatOnSkip z0 = false :: header x (d' + 1) := by
                                    simp [fSatOnSkip, z0, hph, hzero, hpad]
                                  rw [hsk]
                                  refine ⟨_, ?_, (((((((((((((hPrep.trans h1).trans hr1).trans hRX).trans hrD).trans
                                    hChkD).trans hRT).trans hCeil).trans hPow).trans hPopCap).trans hCmp).trans
                                    hClrB).trans hClrZ).trans hEmit).trans (hPushF.trans (fSatPost_halt _))⟩
                                  rw [hcapTl_len, hS₂_base_len]
                                  simp only [z0, header_length, hxlen, List.length_cons] at *
                                  omega
                                · simp only [heqLen, ↓reduceIte] at hCmp
                                  have hnpad : tail.length ≠ satPadLen x.length (d' + 1) := mt hpow_iff.mpr heqLen
                                  obtain ⟨kC, hkC, hrC⟩ := hCmp
                                  have hsk : fSatOnSkip z0 = true :: z0 := by
                                    simp [fSatOnSkip, z0, hph, hnpad]
                                  rw [hsk]
                                  refine ⟨_, ?_, (((((((((hPrep.trans h1).trans hr1).trans hRX).trans hrD).trans
                                    hChkD).trans hRT).trans hCeil).trans hPow).trans hPopCap).trans hrC⟩
                                  have hacc_le : (S₂ .acc).length ≤ tail.length + 1 := by
                                    rw [hS₂_acc_len, powCapped_eq Nat.one_le_two_pow]
                                    exact Nat.min_le_left _ _
                                  rw [hcapTl_len, hS₂_base_len] at hkC
                                  simp only [z0, header_length, hxlen, List.length_reverse, List.length_cons] at hkC hs₁_le hs₂_le ⊢
                                  omega
                          · simp only [hzero, ↓reduceIte] at hRT
                            obtain ⟨kT, hkT, hrT⟩ := hRT
                            have hsk : fSatOnSkip z0 = true :: z0 := by
                              simp [fSatOnSkip, z0, hph, hzero]
                            rw [hsk]
                            refine ⟨_, ?_, (((((hPrep.trans h1).trans hr1).trans hRX).trans hrD).trans hChkD).trans hrT⟩
                            simp only [z0, header_length, hxlen, List.length_reverse, List.length_replicate,
                              List.length_nil, List.length_cons] at hkT ⊢
                            omega
                    · have hd0 : d = 0 := by omega
                      subst hd0
                      have hChkD : Runs fSatPostProg
                          ⟨some .sCheckD, some false,
                            fSatPostStore tail z0.reverse (header x 0).reverse []
                              (List.replicate (n + 2) false) [] [] (List.replicate 0 true) [] [] [] [] []⟩
                          ⟨some .failIo, none,
                            fSatPostStore tail z0.reverse (header x 0).reverse []
                              (List.replicate (n + 2) false) [] [] [] [] [] [] [] []⟩ 1 := by
                        apply Runs.step
                        simp only [step, fSatPostProg, stepAux, fSatPostStore, List.replicate_zero,
                          List.head?_nil, Option.isSome_none, Bool.cond_false]
                      obtain ⟨kf, hf, hkf⟩ := fSatPost_fail none z0
                        (fSatPostStore tail z0.reverse (header x 0).reverse []
                          (List.replicate (n + 2) false) [] [] [] [] [] [] [] []) rfl
                      have hsk : fSatOnSkip z0 = true :: z0 := by
                        simp [fSatOnSkip, z0, hph]
                      rw [hsk]
                      refine ⟨_, ?_, (((((hPrep.trans h1).trans hr1).trans hRX).trans hrD).trans hChkD).trans hf⟩
                      simp only [z0, fSatPostStore, header_length, hxlen, List.length_nil,
                        List.length_reverse, List.length_replicate, List.length_cons] at hkf ⊢
                      omega
              · simp only [hleX, ↓reduceIte] at hRX
                obtain ⟨kX, hkX, hrX⟩ := hRX
                have hsk : fSatOnSkip z0 = true :: z0 := by
                  simp [fSatOnSkip, z0, parseHeader, parsePair, hu1, hleX]
                rw [hsk]
                refine ⟨_, ?_, ((hPrep.trans h1).trans hr1).trans hrX⟩
                simp only [z0, List.length_cons, List.length_replicate] at hkX ⊢; omega

private theorem purePoly_fSatPost : PurePoly fSatPostFn := by
  let P : Polynomial ℕ :=
    Polynomial.C 10 * Polynomial.X ^ 3 + Polynomial.C 50 * Polynomial.X ^ 2 +
    Polynomial.C 130 * Polynomial.X + Polynomial.C 150
  refine ⟨mkPurePolyComputer .io .io .start fSatPostProg P (fun w => ?_)⟩
  have hPoly : ∀ t, t ≤ 10 * w.length ^ 3 + 50 * w.length ^ 2 + 130 * w.length + 150 →
      t ≤ P.eval w.length := by
    intro t ht
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  cases w with
  | nil =>
      have h1 : Runs fSatPostProg ⟨some .start, none, Function.update (fun _ => []) .io []⟩
          ⟨some .halt, none, Function.update (fun _ => []) .io []⟩ 1 := by
        apply Runs.step; simp [step, fSatPostProg, stepAux]
      exact ⟨2, h1.trans (fSatPost_halt []), hPoly _ (by simp)⟩
  | cons b0 rest =>
      cases b0 with
      | false =>
          have h1 : Runs fSatPostProg ⟨some .start, none, Function.update (fun _ => []) .io (false :: rest)⟩
              ⟨some .sSave, some false, Function.update (fun _ => []) .io rest⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, Function.update_self, List.head?_cons,
              List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false]
            congr 2; funext k; cases k <;> simp
          obtain ⟨k, hk, hr⟩ := fSatPost_sBranch (some false) rest
          refine ⟨_, h1.trans hr, hPoly _ ?_⟩
          have hcube : rest.length ^ 3 ≤ (false :: rest).length ^ 3 :=
            Nat.pow_le_pow_left (by simp) 3
          have hsq : rest.length ^ 2 ≤ (false :: rest).length ^ 2 :=
            Nat.pow_le_pow_left (by simp) 2
          simp only [List.length_cons] at hcube hsq ⊢
          omega
      | true =>
          have h1 : Runs fSatPostProg ⟨some .start, none, Function.update (fun _ => []) .io (true :: rest)⟩
              ⟨some .unframeHead, some true, Function.update (fun _ => []) .io rest⟩ 1 := by
            apply Runs.step
            simp only [step, fSatPostProg, stepAux, Function.update_self, List.head?_cons,
              List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true]
            congr 2; funext k; cases k <;> simp
          cases rest with
          | nil =>
              have h2 : Runs fSatPostProg ⟨some .unframeHead, some true, Function.update (fun _ => []) .io []⟩
                  ⟨some .halt, none, Function.update (fun _ => []) .io []⟩ 1 := by
                apply Runs.step; simp [step, fSatPostProg, stepAux]
              exact ⟨_, (h1.trans h2).trans (fSatPost_halt []), hPoly _ (by simp)⟩
          | cons b1 rest1 =>
              cases b1 with
              | false =>
                  have h2 : Runs fSatPostProg ⟨some .unframeHead, some true, Function.update (fun _ => []) .io (false :: rest1)⟩
                      ⟨some .halt, none, Function.update (fun _ => []) .io (true :: rest1)⟩ 1 := by
                    apply Runs.step
                    simp only [step, fSatPostProg, stepAux, Function.update_self, List.head?_cons,
                      List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false]
                    congr 2; funext k; cases k <;> simp
                  simp only [fSatPostFn, BitEncoding.unframe, step2OnQuery]
                  exact ⟨_, (h1.trans h2).trans (fSatPost_halt _), hPoly _ (by simp)⟩
              | true =>
                  cases rest1 with
                  | nil =>
                      have h2 : Runs fSatPostProg ⟨some .unframeHead, some true, Function.update (fun _ => []) .io [true]⟩
                          ⟨some .halt, none, Function.update (fun _ => []) .io []⟩ 1 := by
                        apply Runs.step
                        simp only [step, fSatPostProg, stepAux, Function.update_self, List.head?_cons,
                          List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true,
                          List.head?_nil, List.tail_nil, Option.isSome_none, Bool.cond_false]
                        congr 2; funext k; cases k <;> simp
                      exact ⟨_, (h1.trans h2).trans (fSatPost_halt []), hPoly _ (by simp)⟩
                  | cons ans0 rest2 =>
                      cases ans0 with
                      | false =>
                          have h2 : Runs fSatPostProg
                              ⟨some .unframeHead, some true, Function.update (fun _ => []) .io (true :: false :: rest2)⟩
                              ⟨some .unframeSkipF, some false, Function.update (fun _ => []) .io rest2⟩ 1 := by
                            apply Runs.step
                            simp only [step, fSatPostProg, stepAux, Function.update_self, List.head?_cons,
                              List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true, Bool.cond_false]
                            congr 2; funext k; cases k <;> simp
                          have huf := fSatPost_unframeSkipF (some false) rest2
                          cases hu : BitEncoding.unframe rest2 with
                          | none =>
                              simp only [fSatPostFn, BitEncoding.unframe, hu, bind, Option.bind_none] at huf ⊢
                              obtain ⟨k, hk, hr⟩ := huf
                              exact ⟨_, (h1.trans h2).trans hr, hPoly _ (by simp; omega)⟩
                          | some p =>
                              rcases p with ⟨ansRest, z⟩
                              simp only [fSatPostFn, BitEncoding.unframe, hu, bind, Option.bind_some, pure, step2OnQuery] at huf ⊢
                              obtain ⟨k, hk, hr⟩ := huf
                              exact ⟨_, (h1.trans h2).trans hr, hPoly _ (by simp; omega)⟩
                      | true =>
                          have h2 : Runs fSatPostProg
                              ⟨some .unframeHead, some true, Function.update (fun _ => []) .io (true :: true :: rest2)⟩
                              ⟨some .unframeSkipT, some true, Function.update (fun _ => []) .io rest2⟩ 1 := by
                            apply Runs.step
                            simp only [step, fSatPostProg, stepAux, Function.update_self, List.head?_cons,
                              List.tail_cons, Option.isSome_some, Option.getD_some, Bool.cond_true]
                            congr 2; funext k; cases k <;> simp
                          have huf := fSatPost_unframeSkipT (some true) rest2
                          cases hu : BitEncoding.unframe rest2 with
                          | none =>
                              simp only [fSatPostFn, BitEncoding.unframe, hu, bind, Option.bind_none] at huf ⊢
                              obtain ⟨k, hk, hr⟩ := huf
                              exact ⟨_, (h1.trans h2).trans hr, hPoly _ (by simp; omega)⟩
                          | some p =>
                              rcases p with ⟨ansRest, z⟩
                              simp only [fSatPostFn, BitEncoding.unframe, hu, bind, Option.bind_some, pure] at huf ⊢
                              obtain ⟨k1, hk1, hzle, hr1⟩ := huf
                              obtain ⟨k2, hk2, hr2⟩ := fSatPost_qBranch (some false) z
                              have hstep2_eq : step2OnQuery (true :: ansRest) z = step2OnQuery [true] z := by
                                cases z with | nil => rfl | cons b _ => cases b <;> rfl
                              rw [hstep2_eq]
                              exact ⟨_, ((h1.trans h2).trans hr1).trans hr2, hPoly _ (by simp; omega)⟩

end FSatPostMachine

theorem purePoly_f_SAT : PurePoly f_SAT := by
  have hf_inFPO : InFPO emptyOracle f_SAT := by
    have hq := InFPO.condQuery purePoly_fSatPrep (purePoly_satVerifier.inFPO emptyOracle) purePoly_fSatPost
    refine inFPO_of_fp_eq (fun z => ?_) hq
    cases z with
    | nil => rfl
    | cons b rest =>
        cases b with
        | false =>
            simp only [fSatBranch, Bool.false_eq_true, ↓reduceIte, fSatOnSkip, f_SAT]
            rfl
        | true =>
            cases hph : parseHeader rest with
            | none => simp [f_SAT, fSatBranch, fSatQuery, fSatOnSkip, hph]
            | some t =>
                rcases t with ⟨x, d, w⟩
                by_cases hc : 1 ≤ d ∧ w.length ≤ x.length
                · cases he : evalSAT x w <;>
                    simp [f_SAT, fSatBranch, fSatQuery, step2Query, fSatOnSkip,
                      satVerifierFn, step2OnQuery, hph, hc, he]
                · simp [f_SAT, fSatBranch, fSatOnSkip, hph, hc]
                  intro hd hw
                  exact absurd ⟨hd, hw⟩ hc
  exact purePoly_of_inFPO_emptyOracle hf_inFPO

theorem R_SAT_in_ker : R_SAT ∈ Ker :=
  ⟨R_SAT_equiv, f_SAT, purePoly_f_SAT.inFPO emptyOracle, fun _ _ => Iff.rfl⟩

/-! ## Section 5: Canonical Form for `R_SAT` Extracts SAT Witnesses -/

theorem R_SAT_canonizer_extracts_witness {c : Bits → Bits}
    (hc_fp : InFPO emptyOracle c)
    (hc_mem : ∀ z, R_SAT z (c z))
    (hc_inv : ∀ x y, R_SAT x y → c x = c y) :
    ∃ (decideFn extractFn : Bits → Bits),
      InFPO emptyOracle decideFn ∧ InFPO emptyOracle extractFn ∧
      (∀ x, (decideFn x = [true] ↔ x ∈ SAT) ∧ (decideFn x = [true] ∨ decideFn x = [false])) ∧
      (∀ x, x ∈ SAT → (extractFn x).length ≤ x.length ∧ evalSAT x (extractFn x) = true) := by
  obtain ⟨C, _, k, _, hbound⟩ := bitOracle_output_length_bound hc_fp
  obtain ⟨d, hd, hgap⟩ := padding_gap C 1 k 10
  let decideFn : Bits → Bits := fun x => firstBit (c (satAnchor x d))
  let extractFn : Bits → Bits := fun x => extractWitness (c (satAnchor x d))
  have hdec_fp : InFPO emptyOracle decideFn :=
    InFPO.composePrePost (purePoly_satAnchor d) hc_fp purePoly_firstBit
  have hext_fp : InFPO emptyOracle extractFn :=
    InFPO.composePrePost (purePoly_satAnchor d) hc_fp purePoly_extractWitness
  refine ⟨decideFn, extractFn, hdec_fp, hext_fp, ?_, ?_⟩
  · intro x
    have hmem : f_SAT (c (satAnchor x d)) = false :: header x d :=
      (hc_mem (satAnchor x d)).symm.trans (f_SAT_satAnchor x hd)
    rcases (f_SAT_eq_false_header_iff (c (satAnchor x d)) x hd).mp hmem with hanc | ⟨w', hw', hsat', hcw'⟩
    · have hnot : x ∉ SAT := by
        rintro ⟨w, hw, hsat⟩
        have hreq : R_SAT (satAnchor x d) (satWitness x d w) :=
          (f_SAT_satAnchor x hd).trans (f_SAT_satWitness x hd hw hsat).symm
        have hceq : c (satAnchor x d) = c (satWitness x d w) := hc_inv _ _ hreq
        have hlen_w : (satWitness x d w).length + 1 < (d + 10) * (x.length + 2) ^ 1 :=
          witness_length_add_one_lt (by omega : 1 ≤ 1) x d w (by simp; omega)
        have hlt : (c (satAnchor x d)).length < (satAnchor x d).length := by
          calc (c (satAnchor x d)).length
              = (c (satWitness x d w)).length := by rw [hceq]
            _ ≤ C * ((satWitness x d w).length + 1) ^ k := hbound (satWitness x d w)
            _ ≤ C * ((d + 10) * (x.length + 2) ^ 1) ^ k :=
                Nat.mul_le_mul_left C (Nat.pow_le_pow_left (le_of_lt hlen_w) k)
            _ = C * (d + 10) ^ k * (x.length + 2) ^ (1 * k) := by
                rw [Nat.mul_pow, ← pow_mul, Nat.mul_assoc]
            _ < (x.length + 2) ^ d := hgap x.length
            _ ≤ satPadLen x.length d := satPadLen_ge_pow x.length d
            _ < (satAnchor x d).length := by rw [satAnchor_length]; omega
        rw [hanc] at hlt
        exact Nat.lt_irrefl _ hlt
      have hdf : decideFn x = [false] := by
        dsimp only [decideFn]
        rw [hanc]
        simp [satAnchor, firstBit]
      exact ⟨⟨fun h => by rw [hdf] at h; exact absurd h (by decide), fun hx => absurd hx hnot⟩, Or.inr hdf⟩
    · have hdt : decideFn x = [true] := by
        simp [decideFn, hcw', satWitness, witness, firstBit]
      exact ⟨⟨fun _ => ⟨w', hw', hsat'⟩, fun _ => hdt⟩, Or.inl hdt⟩
  · intro x hx
    rcases hx with ⟨w, hw, hsat⟩
    have hmem : f_SAT (c (satAnchor x d)) = false :: header x d :=
      (hc_mem (satAnchor x d)).symm.trans (f_SAT_satAnchor x hd)
    rcases (f_SAT_eq_false_header_iff (c (satAnchor x d)) x hd).mp hmem with hanc | ⟨w', hw', hsat', hcw'⟩
    · have hreq : R_SAT (satAnchor x d) (satWitness x d w) :=
        (f_SAT_satAnchor x hd).trans (f_SAT_satWitness x hd hw hsat).symm
      have hceq : c (satAnchor x d) = c (satWitness x d w) := hc_inv _ _ hreq
      have hlen_w : (satWitness x d w).length + 1 < (d + 10) * (x.length + 2) ^ 1 :=
        witness_length_add_one_lt (by omega : 1 ≤ 1) x d w (by simp; omega)
      have hlt : (c (satAnchor x d)).length < (satAnchor x d).length := by
        calc (c (satAnchor x d)).length
            = (c (satWitness x d w)).length := by rw [hceq]
          _ ≤ C * ((satWitness x d w).length + 1) ^ k := hbound (satWitness x d w)
          _ ≤ C * ((d + 10) * (x.length + 2) ^ 1) ^ k :=
              Nat.mul_le_mul_left C (Nat.pow_le_pow_left (le_of_lt hlen_w) k)
          _ = C * (d + 10) ^ k * (x.length + 2) ^ (1 * k) := by
              rw [Nat.mul_pow, ← pow_mul, Nat.mul_assoc]
          _ < (x.length + 2) ^ d := hgap x.length
          _ ≤ satPadLen x.length d := satPadLen_ge_pow x.length d
          _ < (satAnchor x d).length := by rw [satAnchor_length]; omega
      rw [hanc] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
    · have hext : extractFn x = w' := by
        simp [extractFn, hcw', satWitness, witness, extractWitness]
      rw [hext]
      exact ⟨hw', hsat'⟩

/-! ## Section 6: Equivalence with `SAT ∈ P` -/

theorem R_SAT_in_cf_imp_sat_in_p (h : R_SAT ∈ CF) : SAT ∈ P := by
  rcases h with ⟨_, c, hc_fp, hc_mem, hc_inv⟩
  obtain ⟨decideFn, _, hdec_fp, _, hdec_spec, _⟩ :=
    R_SAT_canonizer_extracts_witness hc_fp hc_mem hc_inv
  let dec : Bits → Bool := fun x => decide (decideFn x = [true])
  refine ⟨dec, fun x => ?_, ?_⟩
  · simp [dec, (hdec_spec x).1]
  · refine inFPO_of_fp_eq (fun x => ?_) hdec_fp
    rcases (hdec_spec x).2 with ht | hf
    · simp [dec, ht]
    · simp [dec, hf]

theorem p_eq_np_imp_R_SAT_in_cf (h : P = NP) : R_SAT ∈ CF := by
  have hpeq : PEq = LexEq := po_eq_npo_imp_peqO_eq_lexEqO h
  have hmem : R_SAT ∈ PEq := (class_inclusions emptyOracle).2.2 R_SAT_in_ker
  rw [hpeq] at hmem
  exact (class_inclusions emptyOracle).1 hmem

end Mathproof.FortnowGrochow
