module

public import Canonization.Basic
public import Canonization.ArithmeticBounds
public import Canonization.OutputBounds
public import Canonization.Encodings
public import Canonization.OracleCombinators
public import Canonization.GreedyShortlexMachine
public import Canonization.PureMachines1
public import Canonization.Inclusions

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Step 4 of Theorem 2.1: Bounded Shortlex Prefix Search (`P^A = NP^A → PEq^A = LexEq^A`)

Formalizes the prefix-feasibility language `prefixFeasLang R`, shows
`R ∈ PEq^A → prefixFeasLang R ∈ NP^A`, proves the inductive correctness and
shortlex-minimality of `greedyShortlexFn`, and concludes
`PO A = NPO A → PEqO A = LexEqO A`.
-/

namespace Mathproof.FortnowGrochow

open PlanarHom.Complexity

/-! ### 1. Prefix-Feasibility Language `prefixFeasLang` -/

/-- Bounded shortlex prefix-feasibility language `Π_R` encoded as `prefixQuery x m p`:
`m ≤ |x|`, `|p| ≤ m`, and there exists `s` of length `m - |p|` with `R x (p ++ s)`. -/
def prefixFeasLang (R : Bits → Bits → Prop) : Set Bits :=
  { q | ∃ x m p, q = prefixQuery x m p ∧ m ≤ x.length ∧ p.length ≤ m ∧
        ∃ s : Bits, s.length + p.length = m ∧ R x (p ++ s) }

/-! ### 2. `prefixFeasLang R ∈ NP^A` for `R ∈ PEq^A` -/

/-- If `R ∈ PEq^A`, then its bounded shortlex prefix-feasibility language `Π_R` lies in `NP^A`. -/
theorem prefixFeasLang_in_NPO {A : Oracle} {R : Bits → Bits → Prop} (hR : R ∈ PEqO A) :
    prefixFeasLang R ∈ NPO A := by
  rcases hR with ⟨_, decR, hdecR_spec, hdecR_fp⟩
  let V : Bits → Bool := fun z =>
    if prefixVerifyBranch z then decR (prefixVerifyQuery z) else false
  refine ⟨Polynomial.X, V, ?_, ?_⟩
  · have hcomp := InFPO.composePrePost purePoly_prefixVerifyPrep
      (InFPO.condDispatch hdecR_fp) purePoly_prefixVerifyPost
    refine inFPO_of_fp_eq (fun z => ?_) hcomp
    cases hb : prefixVerifyBranch z with
    | false =>
        simp [V, hb, condDispatchFn, BitEncoding.unframe_frame_append, prefixVerifyPost]
    | true =>
        simp [V, hb, condDispatchFn, BitEncoding.unframe_frame_append, prefixVerifyPost]
        cases decR (prefixVerifyQuery z) <;> rfl
  · intro q
    constructor
    · rintro ⟨x, m, p, rfl, hm, hp, s, hs, hRxs⟩
      refine ⟨s, ?_, ?_⟩
      · simp only [Polynomial.eval_X, prefixQuery_length]
        omega
      · have hbr : prefixVerifyBranch (pairCode (prefixQuery x m p) s) = true := by
          simp [prefixVerifyBranch, prefixQuery, hm, hp, hs]
        have hqry : prefixVerifyQuery (pairCode (prefixQuery x m p) s) = pairCode x (p ++ s) := by
          simp [prefixVerifyQuery, prefixQuery]
        have hdec : decR (pairCode x (p ++ s)) = true :=
          (hdecR_spec (pairCode x (p ++ s))).mp ⟨x, p ++ s, rfl, hRxs⟩
        simp [V, hbr, hqry, hdec]
    · rintro ⟨s, _, hV⟩
      have hb : prefixVerifyBranch (pairCode q s) = true := by
        cases h : prefixVerifyBranch (pairCode q s)
        · simp [V, h] at hV
        · rfl
      have hdec : decR (prefixVerifyQuery (pairCode q s)) = true := by
        simpa [V, hb] using hV
      simp only [prefixVerifyBranch, parsePair_pairCode] at hb
      cases hph : parseHeader q with
      | none => simp [hph] at hb
      | some t =>
          rcases t with ⟨x, m, p⟩
          simp only [hph, decide_eq_true_eq] at hb
          rcases hb with ⟨hm, hp, hs⟩
          have hq : q = prefixQuery x m p := (parseHeader_eq_some_iff q x m p).mp hph
          have hqry : prefixVerifyQuery (pairCode q s) = pairCode x (p ++ s) := by
            simp [prefixVerifyQuery, parsePair_pairCode, hph]
          rw [hqry] at hdec
          obtain ⟨x', y', hpair, hR'⟩ := (hdecR_spec (pairCode x (p ++ s))).mpr hdec
          have hinj := @pairCode_injective (x, p ++ s) (x', y') hpair
          have hx : x = x' := congrArg Prod.fst hinj
          have hy : p ++ s = y' := congrArg Prod.snd hinj
          subst hx
          rw [← hy] at hR'
          exact ⟨x, m, p, hq, hm, hp, s, hs, hR'⟩

/-! ### 3. Inductive Correctness and Minimality of `greedyShortlexFn` -/

private theorem dec_prefixQuery_iff {R : Bits → Bits → Prop} {dec : Bits → Bool}
    (hdec : ∀ q, q ∈ prefixFeasLang R ↔ dec q = true)
    (x : Bits) (m : ℕ) (p : Bits) :
    dec (prefixQuery x m p) = true ↔
      m ≤ x.length ∧ p.length ≤ m ∧ ∃ s : Bits, s.length + p.length = m ∧ R x (p ++ s) := by
  rw [← hdec]
  constructor
  · rintro ⟨x', m', p', heq, hm, hp, s, hs, hR⟩
    obtain ⟨rfl, rfl, rfl⟩ := prefixQuery_injective heq
    exact ⟨hm, hp, s, hs, hR⟩
  · rintro ⟨hm, hp, s, hs, hR⟩
    exact ⟨x, m, p, rfl, hm, hp, s, hs, hR⟩

private theorem findMinLenAux_spec {R : Bits → Bits → Prop} {dec : Bits → Bool}
    (hdec : ∀ q, q ∈ prefixFeasLang R ↔ dec q = true) (x : Bits) :
    ∀ (rem k : ℕ), k + rem = x.length →
      (∀ w, R x w → k ≤ w.length) →
      (∃ w, w.length ≤ x.length ∧ R x w) →
      ∃ m, findMinLenAux dec x k rem = some m ∧ m ≤ x.length ∧
        (∃ w, w.length = m ∧ R x w) ∧ ∀ w, R x w → m ≤ w.length := by
  intro rem
  induction rem with
  | zero =>
      intro k hkr hmin hex
      obtain ⟨w, hwlen, hRxw⟩ := hex
      have hwk : w.length = k := by
        have := hmin w hRxw
        omega
      have hd : dec (prefixQuery x k []) = true := by
        rw [dec_prefixQuery_iff hdec]
        exact ⟨by omega, Nat.zero_le k, w, by simp [hwk], by simpa using hRxw⟩
      exact ⟨k, by simp [findMinLenAux, hd], by omega, ⟨w, hwk, hRxw⟩, hmin⟩
  | succ rem ih =>
      intro k hkr hmin hex
      cases hd : dec (prefixQuery x k []) with
      | true =>
          obtain ⟨hkx, _, s, hs, hRxs⟩ := (dec_prefixQuery_iff hdec x k []).mp hd
          simp only [List.length_nil, Nat.add_zero] at hs
          simp only [List.nil_append] at hRxs
          exact ⟨k, by simp [findMinLenAux, hd], hkx, ⟨s, hs, hRxs⟩, hmin⟩
      | false =>
          have hmin' : ∀ w, R x w → k + 1 ≤ w.length := by
            intro w hRxw
            have hkw := hmin w hRxw
            by_contra hlt
            have hwk : w.length = k := by omega
            have hd' : dec (prefixQuery x k []) = true := by
              rw [dec_prefixQuery_iff hdec]
              exact ⟨by omega, Nat.zero_le k, w, by simp [hwk], by simpa using hRxw⟩
            rw [hd] at hd'
            cases hd'
          obtain ⟨m, hfind, hmx, hex', hminm⟩ := ih (k + 1) (by omega) hmin' hex
          exact ⟨m, by simp [findMinLenAux, hd, hfind], hmx, hex', hminm⟩

private theorem list_lex_append {a b c d : Bits}
    (hl : a.length = b.length) (h : List.Lex (· < ·) a b) :
    List.Lex (· < ·) (a ++ c) (b ++ d) := by
  induction h with
  | nil => simp at hl
  | rel hab => exact List.Lex.rel hab
  | cons _ ih =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      exact List.Lex.cons (ih hl)

private theorem list_lex_append_singleton (p : Bits) {a b : Bool} (hab : a < b) :
    List.Lex (· < ·) (p ++ [a]) (p ++ [b]) := by
  induction p with
  | nil => exact List.Lex.rel hab
  | cons _ _ ih => exact List.Lex.cons ih

private theorem take_succ_eq_append_getElem (u : Bits) (j : ℕ) (hj : j < u.length) :
    u.take (j + 1) = u.take j ++ [u[j]] := by
  induction u generalizing j with
  | nil => simp at hj
  | cons a as ih =>
      cases j with
      | zero => simp
      | succ j =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
          simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append, ih j hj]

private theorem greedyCompleteAux_spec {R : Bits → Bits → Prop} {dec : Bits → Bool}
    (hdec : ∀ q, q ∈ prefixFeasLang R ↔ dec q = true)
    (x : Bits) (m : ℕ) (hm : m ≤ x.length) :
    ∀ (rem : ℕ) (p : Bits),
      p.length + rem = m →
      (∃ s : Bits, s.length = rem ∧ R x (p ++ s)) →
      (∀ u : Bits, u.length = m → R x u →
        p = u.take p.length ∨ List.Lex (· < ·) p (u.take p.length)) →
      let y := greedyCompleteAux dec x m rem p
      y.length = m ∧ R x y ∧ ∀ u : Bits, u.length = m → R x u → slexLe y u := by
  intro rem
  induction rem with
  | zero =>
      intro p hlen hex hmin
      dsimp only [greedyCompleteAux]
      obtain ⟨s, hslen, hRxs⟩ := hex
      have hs : s = [] := List.eq_nil_of_length_eq_zero hslen
      subst hs
      simp only [List.append_nil] at hRxs
      refine ⟨by omega, hRxs, fun u hu hRxu => ?_⟩
      have htake : u.take p.length = u := by
        rw [List.take_of_length_le (by omega)]
      rcases hmin u hu hRxu with heq | hlex
      · rw [htake] at heq
        exact Or.inl heq
      · rw [htake] at hlex
        exact Or.inr (Or.inr ⟨by omega, hlex⟩)
  | succ rem ih =>
      intro p hlen hex hmin
      dsimp only [greedyCompleteAux]
      cases hd : dec (prefixQuery x m (p ++ [false])) with
      | true =>
          simp only [Bool.not_true]
          obtain ⟨_, _, s, hs, hRxs⟩ := (dec_prefixQuery_iff hdec x m (p ++ [false])).mp hd
          have hslen : s.length = rem := by
            simp only [List.length_append, List.length_singleton] at hs
            omega
          refine ih (p ++ [false]) (by simp; omega) ⟨s, hslen, hRxs⟩ ?_
          intro u hu hRxu
          have hj : p.length < u.length := by omega
          have htake : u.take (p ++ [false]).length = u.take p.length ++ [u[p.length]] := by
            simp only [List.length_append, List.length_singleton]
            exact take_succ_eq_append_getElem u p.length hj
          rw [htake]
          rcases hmin u hu hRxu with heq | hlex
          · rw [← heq]
            cases hu_bit : u[p.length] with
            | false => exact Or.inl rfl
            | true => exact Or.inr (list_lex_append_singleton p (by decide))
          · have hlen_take : p.length = (u.take p.length).length := by
              rw [List.length_take]
              omega
            exact Or.inr (list_lex_append hlen_take hlex)
      | false =>
          simp only [Bool.not_false]
          obtain ⟨s, hslen, hRxs⟩ := hex
          cases s with
          | nil => simp at hslen
          | cons c s' =>
              simp only [List.length_cons, Nat.succ.injEq] at hslen
              have hRx' : R x ((p ++ [c]) ++ s') := by
                simpa [List.append_assoc] using hRxs
              have hc : c = true := by
                cases c with
                | true => rfl
                | false =>
                    have hd' : dec (prefixQuery x m (p ++ [false])) = true := by
                      rw [dec_prefixQuery_iff hdec]
                      exact ⟨hm, by simp; omega, s', by simp; omega, hRx'⟩
                    rw [hd] at hd'
                    cases hd'
              subst hc
              refine ih (p ++ [true]) (by simp; omega) ⟨s', hslen, hRx'⟩ ?_
              intro u hu hRxu
              have hj : p.length < u.length := by omega
              have htake : u.take (p ++ [true]).length = u.take p.length ++ [u[p.length]] := by
                simp only [List.length_append, List.length_singleton]
                exact take_succ_eq_append_getElem u p.length hj
              rw [htake]
              rcases hmin u hu hRxu with heq | hlex
              · cases hu_bit : u[p.length] with
                | true =>
                    rw [← heq]
                    exact Or.inl rfl
                | false =>
                    have hsplit : u = (p ++ [false]) ++ u.drop (p.length + 1) := by
                      have htd := List.take_append_drop (p.length + 1) u
                      rw [take_succ_eq_append_getElem u p.length hj, hu_bit, ← heq] at htd
                      exact htd.symm
                    have hRu' : R x ((p ++ [false]) ++ u.drop (p.length + 1)) := by
                      rwa [← hsplit]
                    have hd' : dec (prefixQuery x m (p ++ [false])) = true := by
                      rw [dec_prefixQuery_iff hdec]
                      exact ⟨hm, by simp; omega, u.drop (p.length + 1), by simp; omega, hRu'⟩
                    rw [hd] at hd'
                    cases hd'
              · have hlen_take : p.length = (u.take p.length).length := by
                  rw [List.length_take]
                  omega
                exact Or.inr (list_lex_append hlen_take hlex)

/-- Correctness and shortlex-minimality of `greedyShortlexFn`: given a decider for
`prefixFeasLang R` and an equivalence relation `R`, `greedyShortlexFn dec x` is the
shortlex-least string equivalent to `x`. -/
theorem greedyShortlexFn_spec {R : Bits → Bits → Prop} (hEq : Equivalence R)
    {dec : Bits → Bool} (hdec : ∀ q, q ∈ prefixFeasLang R ↔ dec q = true) (x : Bits) :
    R x (greedyShortlexFn dec x) ∧ ∀ y, R x y → slexLe (greedyShortlexFn dec x) y := by
  have hfind := findMinLenAux_spec hdec x x.length 0 (by omega)
    (fun _ _ => Nat.zero_le _) ⟨x, le_refl _, hEq.refl x⟩
  obtain ⟨m, hm_eq, hmx, ⟨w, hwlen, hRxw⟩, hmin_len⟩ := hfind
  unfold greedyShortlexFn
  rw [hm_eq]
  dsimp only
  have hcomp := greedyCompleteAux_spec hdec x m hmx m [] (by simp)
    ⟨w, hwlen, by simpa using hRxw⟩ (fun u _ _ => Or.inl rfl)
  obtain ⟨hylen, hRxy, hmin_eq⟩ := hcomp
  refine ⟨hRxy, fun y hRxy' => ?_⟩
  have hle : m ≤ y.length := hmin_len y hRxy'
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · exact hmin_eq y heq.symm hRxy'
  · exact Or.inr (Or.inl (by omega))

/-! ### 4. Main Theorem for Step 4 (`P^A = NP^A → PEq^A = LexEq^A`) -/

/-- **Step 4 of Theorem 2.1**: for every oracle `A`, if `P^A = NP^A`, then `PEq^A = LexEq^A`. -/
theorem po_eq_npo_imp_peqO_eq_lexEqO {A : Oracle} (h : PO A = NPO A) :
    PEqO A = LexEqO A := by
  refine Set.Subset.antisymm ?_ ?_
  · intro R hR
    have hnp : prefixFeasLang R ∈ NPO A := prefixFeasLang_in_NPO hR
    rw [← h] at hnp
    obtain ⟨dec, hdec_spec, hdec_fp⟩ := hnp
    exact ⟨hR.1, greedyShortlexFn dec, inFPO_greedyShortlex hdec_fp,
      fun x => greedyShortlexFn_spec hR.1 hdec_spec x⟩
  · exact (lexEqO_subset_cfo A).trans ((cfo_subset_kerO A).trans (kerO_subset_peqO A))

end Mathproof.FortnowGrochow
