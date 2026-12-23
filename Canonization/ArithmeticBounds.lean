module

public import Canonization.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Fortnow–Grochow Canonization: Arithmetic Bounds & Shortlex Order

This file establishes the elementary arithmetic bounds and shortlex order properties
used in the Fortnow–Grochow oracle construction:

1. **Saturated powering** (`powCapped`): computing `min cap (base ^ j)` without overflow.
2. **Lemma 1.2 (Elementary Padding-Gap Lemma)**: `padding_gap`.
3. **Polynomial domination bounds**: `poly_le_mul_pow` and `poly_le_pow_add_two`.
4. **Shortlex order properties**: strict/non-strict order axioms, well-foundedness,
   existence and uniqueness of shortlex minima, and Boolean decision equivalences.
-/

namespace Mathproof.FortnowGrochow

/-! ## 1. Saturated Powering -/

/-- Saturated powering: computes `min cap (base ^ j)` iteratively while staying bounded by `cap`. -/
def powCapped (base cap : ℕ) : ℕ → ℕ
  | 0 => min cap 1
  | j + 1 => min cap (powCapped base cap j * base)

theorem powCapped_eq (hb : 1 ≤ base) (cap j : ℕ) :
    powCapped base cap j = min cap (base ^ j) := by
  induction j with
  | zero =>
    simp [powCapped]
  | succ j ih =>
    simp only [powCapped, ih, pow_succ]
    rcases le_total cap (base ^ j) with h | h
    · rw [min_eq_left h]
      have h1 : cap ≤ cap * base := Nat.le_mul_of_pos_right cap (by omega)
      have h2 : cap ≤ base ^ j * base := le_trans h (Nat.le_mul_of_pos_right _ (by omega))
      rw [min_eq_left h1, min_eq_left h2]
    · rw [min_eq_right h]

theorem powCapped_eq_iff (hb : 1 ≤ base) (t d : ℕ) :
    powCapped base (t + 1) d = t ↔ t = base ^ d := by
  rw [powCapped_eq hb]
  omega

/-! ## 2. Lemma 1.2 (Elementary Padding-Gap Lemma) -/

private theorem sq_le_two_pow {s : ℕ} (hs : 4 ≤ s) : s ^ 2 ≤ 2 ^ s := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h4 : 4 ≤ s
    · have hih := ih h4
      have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
      nlinarith
    · have hs3 : s = 3 := by omega
      subst hs3
      decide

/-- **Lemma 1.2 (Elementary Padding-Gap Lemma)**: for any `C, e, k, a : ℕ`, there exists
`d ≥ 1` such that `C * (d + a)^k * (n + 2)^(e * k) < (n + 2)^d` for all `n : ℕ`. -/
theorem padding_gap (C e k a : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ n : ℕ, C * (d + a) ^ k * (n + 2) ^ (e * k) < (n + 2) ^ d := by
  set s := C + e * k + k + a + 4
  refine ⟨2 ^ s, Nat.one_le_two_pow, fun n => ?_⟩
  have hs4 : 4 ≤ s := by omega
  have hsq : s ^ 2 ≤ 2 ^ s := sq_le_two_pow hs4
  have h2n : 2 ≤ n + 2 := by omega
  have hC_lt_s : C < s := by omega
  have hs_lt_pow : s < 2 ^ s := Nat.lt_two_pow_self
  have hC_lt_pow : C < (n + 2) ^ s :=
    lt_of_lt_of_le (lt_trans hC_lt_s hs_lt_pow) (Nat.pow_le_pow_left h2n s)
  have ha_le : a ≤ 2 ^ s := le_of_lt (lt_of_le_of_lt (by omega : a ≤ s) hs_lt_pow)
  have hda_le : 2 ^ s + a ≤ 2 ^ (s + 1) := by
    have h2s : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
    omega
  have hda_pow : (2 ^ s + a) ^ k ≤ (n + 2) ^ ((s + 1) * k) := by
    calc (2 ^ s + a) ^ k
        ≤ (2 ^ (s + 1)) ^ k := Nat.pow_le_pow_left hda_le k
      _ = 2 ^ ((s + 1) * k) := by rw [← pow_mul]
      _ ≤ (n + 2) ^ ((s + 1) * k) := Nat.pow_le_pow_left h2n _
  have hda_pos : 0 < (2 ^ s + a) ^ k := Nat.pos_of_ne_zero (by positivity)
  have hnk_pos : 0 < (n + 2) ^ (e * k) := Nat.pos_of_ne_zero (by positivity)
  have hmul1 : C * (2 ^ s + a) ^ k < (n + 2) ^ s * (n + 2) ^ ((s + 1) * k) :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hC_lt_pow hda_pos)
      (Nat.mul_le_mul_left _ hda_pow)
  have hmul2 : C * (2 ^ s + a) ^ k * (n + 2) ^ (e * k) <
      (n + 2) ^ s * (n + 2) ^ ((s + 1) * k) * (n + 2) ^ (e * k) :=
    Nat.mul_lt_mul_of_pos_right hmul1 hnk_pos
  have hexp_sq : s + (s + 1) * k + e * k ≤ s ^ 2 := by
    have hk : k + 4 ≤ s := by omega
    have hek : e * k ≤ s := by omega
    nlinarith
  have hexp : s + (s + 1) * k + e * k ≤ 2 ^ s := le_trans hexp_sq hsq
  calc C * (2 ^ s + a) ^ k * (n + 2) ^ (e * k)
      < (n + 2) ^ s * (n + 2) ^ ((s + 1) * k) * (n + 2) ^ (e * k) := hmul2
    _ = (n + 2) ^ (s + (s + 1) * k + e * k) := by rw [← pow_add, ← pow_add]
    _ ≤ (n + 2) ^ (2 ^ s) := Nat.pow_le_pow_right (by omega) hexp

/-! ## 3. Polynomial Domination Bounds -/

theorem poly_le_mul_pow (p : Polynomial ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∃ k : ℕ, 1 ≤ k ∧ ∀ m : ℕ, p.eval m ≤ C * (m + 1) ^ k := by
  set C := (∑ i ∈ p.support, p.coeff i) + 1
  set k := p.support.sup id + 1
  refine ⟨C, by omega, k, by omega, fun m => ?_⟩
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  calc ∑ i ∈ p.support, p.coeff i * m ^ i
      ≤ ∑ i ∈ p.support, p.coeff i * (m + 1) ^ k := by
        apply Finset.sum_le_sum
        intro i hi
        have hik : i ≤ k := le_trans (Finset.le_sup (f := id) hi) (Nat.le_succ _)
        have hpow : m ^ i ≤ (m + 1) ^ k :=
          le_trans (Nat.pow_le_pow_left (Nat.le_succ m) i)
            (Nat.pow_le_pow_right (Nat.succ_pos m) hik)
        exact Nat.mul_le_mul_left _ hpow
    _ = (∑ i ∈ p.support, p.coeff i) * (m + 1) ^ k := by
        rw [Finset.sum_mul]
    _ ≤ C * (m + 1) ^ k := Nat.mul_le_mul_right _ (by omega)

theorem poly_le_pow_add_two (p : Polynomial ℕ) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ n : ℕ, p.eval n ≤ (n + 2) ^ e := by
  obtain ⟨C, hC, k, hk, hbound⟩ := poly_le_mul_pow p
  refine ⟨C + k, by omega, fun n => ?_⟩
  have hC_le : C ≤ (n + 2) ^ C :=
    le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) C)
  have hk_le : (n + 1) ^ k ≤ (n + 2) ^ k := Nat.pow_le_pow_left (by omega) k
  calc p.eval n
      ≤ C * (n + 1) ^ k := hbound n
    _ ≤ (n + 2) ^ C * (n + 2) ^ k := Nat.mul_le_mul hC_le hk_le
    _ = (n + 2) ^ (C + k) := by rw [← pow_add]

/-! ## 4. Shortlex Order Properties -/

/-- Binary value of a bitstring (big-endian, `false = 0`, `true = 1`). -/
private def bitsVal : Bits → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) * 2 ^ bs.length + bitsVal bs

private theorem bitsVal_lt (u : Bits) : bitsVal u < 2 ^ u.length := by
  induction u with
  | nil => simp [bitsVal]
  | cons b bs ih =>
    simp only [bitsVal, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private theorem bitsVal_lt_of_lex {u v : Bits} (hl : u.length = v.length)
    (h : List.Lex (· < ·) u v) : bitsVal u < bitsVal v := by
  induction h with
  | nil =>
    simp at hl
  | rel hab =>
    rename_i a as b bs
    simp only [List.length_cons, Nat.succ.injEq] at hl
    cases a <;> cases b
    · exact absurd hab (by decide)
    · simp only [bitsVal, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add, one_mul]
      have hlt := bitsVal_lt as
      rw [hl] at hlt
      omega
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
  | cons h ih =>
    rename_i a as bs
    simp only [List.length_cons, Nat.succ.injEq] at hl
    have hlt := ih hl
    simp only [bitsVal, hl]
    omega

/-- Strictly monotone ranking `Bits → ℕ` for the shortlex order. -/
private def slexRank (u : Bits) : ℕ :=
  2 ^ u.length + bitsVal u

private theorem slexRank_lt_of_slexLt {u v : Bits} (h : slexLt u v) :
    slexRank u < slexRank v := by
  rcases h with hlt | ⟨heq, hlex⟩
  · have hu := bitsVal_lt u
    have hpow : 2 ^ (u.length + 1) ≤ 2 ^ v.length := Nat.pow_le_pow_right (by omega) hlt
    simp only [slexRank, pow_succ'] at *
    omega
  · have hval := bitsVal_lt_of_lex heq hlex
    simp only [slexRank, heq]
    omega

theorem slexLt_irrefl (u : Bits) : ¬ slexLt u u := by
  intro h
  exact Nat.lt_irrefl _ (slexRank_lt_of_slexLt h)

private theorem list_lex_trans {u v w : Bits}
    (h1 : List.Lex (· < ·) u v) (h2 : List.Lex (· < ·) v w) :
    List.Lex (· < ·) u w := by
  induction h1 generalizing w with
  | nil =>
    cases h2 with
    | rel _ => exact List.Lex.nil
    | cons _ => exact List.Lex.nil
  | rel hab =>
    cases h2 with
    | rel hbc => exact List.Lex.rel (lt_trans hab hbc)
    | cons _ => exact List.Lex.rel hab
  | cons _ ih =>
    cases h2 with
    | rel hbc => exact List.Lex.rel hbc
    | cons h2' => exact List.Lex.cons (ih h2')

theorem slexLt_trans {u v w : Bits} (h1 : slexLt u v) (h2 : slexLt v w) : slexLt u w := by
  rcases h1 with h1 | ⟨heq1, hlex1⟩
  · rcases h2 with h2 | ⟨heq2, _⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (heq2 ▸ h1)
  · rcases h2 with h2 | ⟨heq2, hlex2⟩
    · exact Or.inl (heq1.symm ▸ h2)
    · exact Or.inr ⟨heq1.trans heq2, list_lex_trans hlex1 hlex2⟩

theorem slexLt_asymm {u v : Bits} (h : slexLt u v) : ¬ slexLt v u := by
  intro h'
  exact slexLt_irrefl u (slexLt_trans h h')

theorem slexLe_refl (u : Bits) : slexLe u u :=
  Or.inl rfl

theorem slexLe_trans {u v w : Bits} (h1 : slexLe u v) (h2 : slexLe v w) : slexLe u w := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (slexLt_trans h1 h2)

theorem slexLe_antisymm {u v : Bits} (h1 : slexLe u v) (h2 : slexLe v u) : u = v := by
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · exact absurd h2 (slexLt_asymm h1)

private theorem list_lex_trichotomy (u v : Bits) (hl : u.length = v.length) :
    u = v ∨ List.Lex (· < ·) u v ∨ List.Lex (· < ·) v u := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact Or.inl rfl
    | cons _ _ => simp at hl
  | cons a as ih =>
    cases v with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      cases a <;> cases b
      · rcases ih bs hl with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (List.Lex.cons h))
        · exact Or.inr (Or.inr (List.Lex.cons h))
      · exact Or.inr (Or.inl (List.Lex.rel (by decide)))
      · exact Or.inr (Or.inr (List.Lex.rel (by decide)))
      · rcases ih bs hl with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (List.Lex.cons h))
        · exact Or.inr (Or.inr (List.Lex.cons h))

theorem slexLe_total (u v : Bits) : slexLe u v ∨ slexLe v u := by
  rcases lt_trichotomy u.length v.length with hlt | heq | hgt
  · exact Or.inl (Or.inr (Or.inl hlt))
  · rcases list_lex_trichotomy u v heq with rfl | h | h
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inr ⟨heq, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, h⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

theorem slexLe_of_lt {u v : Bits} (h : slexLt u v) : slexLe u v :=
  Or.inr h

theorem slexLe_length_le {u v : Bits} (h : slexLe u v) : u.length ≤ v.length := by
  rcases h with rfl | hlt | ⟨heq, _⟩
  · exact le_rfl
  · exact le_of_lt hlt
  · exact le_of_eq heq

theorem slexLt_of_length_lt {u v : Bits} (h : u.length < v.length) : slexLt u v :=
  Or.inl h

theorem slexLt_wf : WellFounded slexLt :=
  Subrelation.wf (r := InvImage (· < ·) slexRank)
    (fun h => slexRank_lt_of_slexLt h)
    (InvImage.wf slexRank Nat.lt_wfRel.wf)

theorem exists_slexMin {S : Set Bits} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ y ∈ S, slexLe m y := by
  obtain ⟨m, hmS, hmin⟩ := slexLt_wf.has_min S hS
  refine ⟨m, hmS, fun y hyS => ?_⟩
  rcases slexLe_total m y with h | h
  · exact h
  · rcases h with rfl | hlt
    · exact slexLe_refl _
    · exact absurd hlt (hmin y hyS)

theorem slexMin_unique {S : Set Bits} {m₁ m₂ : Bits}
    (h₁ : m₁ ∈ S) (hm₁ : ∀ y ∈ S, slexLe m₁ y)
    (h₂ : m₂ ∈ S) (hm₂ : ∀ y ∈ S, slexLe m₂ y) : m₁ = m₂ :=
  slexLe_antisymm (hm₁ m₂ h₂) (hm₂ m₁ h₁)

theorem lexLtBool_eq_true_iff (u v : Bits) (hl : u.length = v.length) :
    lexLtBool u v = true ↔ List.Lex (· < ·) u v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil =>
      simp only [lexLtBool, Bool.false_eq_true, false_iff]
      intro h
      cases h
    | cons _ _ => simp at hl
  | cons a as ih =>
    cases v with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      cases a <;> cases b
      · simp only [lexLtBool, ↓reduceIte, ih bs hl]
        constructor
        · exact List.Lex.cons
        · intro h
          cases h with
          | rel hab => exact absurd hab (by decide)
          | cons h' => exact h'
      · simp only [lexLtBool, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_self,
          true_iff]
        exact List.Lex.rel (by decide)
      · simp only [lexLtBool, Bool.true_eq_false, ↓reduceIte, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, false_iff]
        intro h
        cases h with
        | rel hab => exact absurd hab (by decide)
      · simp only [lexLtBool, ↓reduceIte, ih bs hl]
        constructor
        · exact List.Lex.cons
        · intro h
          cases h with
          | rel hab => exact absurd hab (by decide)
          | cons h' => exact h'

theorem slexLtBool_eq_true_iff (u v : Bits) :
    slexLtBool u v = true ↔ slexLt u v := by
  simp only [slexLtBool, slexLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨heq, hlex⟩)
    · exact Or.inl h
    · exact Or.inr ⟨heq, (lexLtBool_eq_true_iff u v heq).mp hlex⟩
  · rintro (h | ⟨heq, hlex⟩)
    · exact Or.inl h
    · exact Or.inr ⟨heq, (lexLtBool_eq_true_iff u v heq).mpr hlex⟩

end Mathproof.FortnowGrochow
