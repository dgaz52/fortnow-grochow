module

public import Canonization.Basic
public import Canonization.ArithmeticBounds
public import Canonization.OutputBounds
public import Canonization.Encodings
public import Canonization.OracleCombinators
public import Canonization.Inclusions
public import Canonization.NPNormalForm
public import Canonization.PureMachines1
public import Canonization.PureMachines2

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Fortnow–Grochow Theorem 2.1: Steps 2 and 3 (Padded-Anchor Constructions)

This file formalizes Steps 2 and 3 of Fortnow–Grochow Theorem 2.1:

1. **Step 2 (`CF^A = Ker^A → P^A = NP^A`)**:
   - The variable-padding anchor invariant `paddedAnchorInv e V` and its kernel
     equivalence relation `paddedAnchorRel e V ∈ Ker^A`.
   - Exact characterization of equivalence classes and finiteness of every class.
   - Witness-extraction theorem `paddedAnchor_canonizer_extracts_witness`: any
     `FP^A` canonical form for `paddedAnchorRel e V` yields both an `FP^A`
     decision procedure and an `FP^A` witness extractor for the `NP^A` verifier `V`.
   - Main theorem `cfo_eq_kerO_imp_po_eq_npo`.

2. **Step 3 (`LexEq^A = CF^A → P^A = NP^A`)**:
   - The fixed-padding anchor canonical form `fixedAnchorCan e V` and its
     equivalence relation `fixedAnchorRel e V ∈ CF^A`.
   - Any `FP^A` shortlex canonical form for `fixedAnchorRel e V` decides the
     `NP^A` verifier `V` in `P^A`.
   - Main theorem `lexEqO_eq_cfo_imp_po_eq_npo`.
-/

namespace Mathproof.FortnowGrochow

/-! ## Helper: Finiteness of Bounded-Length Bitstrings -/

def allBitsLen : ℕ → Finset Bits
  | 0 => {[]}
  | n + 1 => (allBitsLen n).image (false :: ·) ∪ (allBitsLen n).image (true :: ·)

private theorem mem_allBitsLen {n : ℕ} {u : Bits} : u ∈ allBitsLen n ↔ u.length = n := by
  induction n generalizing u with
  | zero =>
    simp [allBitsLen]
  | succ n ih =>
    simp only [allBitsLen, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> simp [hv]
    · intro h
      cases u with
      | nil => simp at h
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        cases b with
        | false => exact Or.inl ⟨bs, h, rfl⟩
        | true => exact Or.inr ⟨bs, h, rfl⟩

def allBitsLe (B : ℕ) : Finset Bits :=
  (Finset.range (B + 1)).biUnion allBitsLen

private theorem finite_bits_length_le (B : ℕ) : Set.Finite { y : Bits | y.length ≤ B } := by
  refine (allBitsLe B).finite_toSet.subset ?_
  intro y hy
  change y.length ≤ B at hy
  simp only [Finset.mem_coe, allBitsLe, Finset.mem_biUnion, Finset.mem_range, mem_allBitsLen]
  exact ⟨y.length, by omega, rfl⟩

/-! ## Part 1: Step 2 (`CF^A = Ker^A → P^A = NP^A`) -/

/-- Complete invariant for the variable-padding anchor equivalence relation. -/
def paddedAnchorInv (e : ℕ) (V : Bits → Bool) (z : Bits) : Bits :=
  if step2Branch e z then step2OnQuery [V (step2Query z)] z else step2OnSkip z

/-- Kernel equivalence relation induced by `paddedAnchorInv e V`. -/
def paddedAnchorRel (e : ℕ) (V : Bits → Bool) (x y : Bits) : Prop :=
  paddedAnchorInv e V x = paddedAnchorInv e V y

theorem paddedAnchorRel_equiv (e : ℕ) (V : Bits → Bool) :
    Equivalence (paddedAnchorRel e V) where
  refl _ := rfl
  symm h := h.symm
  trans h1 h2 := h1.trans h2

theorem paddedAnchorInv_inFPO {A : Oracle} {e : ℕ} {V : Bits → Bool}
    (hV : InFPO A (fun z => [V z])) : InFPO A (paddedAnchorInv e V) :=
  InFPO.condQuery (purePoly_step2Prep e) hV purePoly_step2Post

theorem paddedAnchorRel_in_kerO {A : Oracle} {e : ℕ} {V : Bits → Bool}
    (hV : InFPO A (fun z => [V z])) : paddedAnchorRel e V ∈ KerO A :=
  ⟨paddedAnchorRel_equiv e V, paddedAnchorInv e V, paddedAnchorInv_inFPO hV, fun _ _ => Iff.rfl⟩

theorem paddedAnchorInv_anchor (e : ℕ) (V : Bits → Bool) (x : Bits) {d : ℕ} (hd : 1 ≤ d) :
    paddedAnchorInv e V (anchor x d) = false :: header x d := by
  unfold paddedAnchorInv anchor
  rw [List.cons_append]
  have hpow : powCapped (x.length + 2) ((x.length + 2) ^ d + 1) d = (x.length + 2) ^ d :=
    (powCapped_eq_iff (by omega) ((x.length + 2) ^ d) d).mpr rfl
  simp [step2Branch, step2OnSkip, parseHeader_header_append, hd, hpow]

theorem paddedAnchorInv_witness (e : ℕ) (V : Bits → Bool) (x : Bits) {d : ℕ} (hd : 1 ≤ d)
    {w : Bits} (hw : w.length ≤ (x.length + 2) ^ e) (hv : V (pairCode x w) = true) :
    paddedAnchorInv e V (witness x d w) = false :: header x d := by
  unfold paddedAnchorInv witness
  rw [List.cons_append]
  have hbr : step2Branch e (true :: (header x d ++ w)) = true := by
    simp [step2Branch, hd, hw]
  have hq : step2Query (true :: (header x d ++ w)) = pairCode x w := by
    simp [step2Query]
  rw [hbr, if_pos rfl, hq, hv]
  simp [step2OnQuery]

theorem paddedAnchorInv_eq_false_header_iff (e : ℕ) (V : Bits → Bool) (z x : Bits) {d : ℕ}
    (hd : 1 ≤ d) :
    paddedAnchorInv e V z = false :: header x d ↔
      z = anchor x d ∨
      ∃ w, w.length ≤ (x.length + 2) ^ e ∧ V (pairCode x w) = true ∧ z = witness x d w := by
  constructor
  · intro hz
    unfold paddedAnchorInv at hz
    cases z with
    | nil =>
      simp [step2Branch, step2OnSkip] at hz
    | cons b rest =>
      cases b with
      | false =>
        simp only [step2Branch, Bool.false_eq_true, ↓reduceIte, step2OnSkip] at hz
        cases hp : parseHeader rest with
        | none =>
          simp [hp] at hz
        | some p =>
          rcases p with ⟨x', d', tail⟩
          simp only [hp] at hz
          split at hz
          · rename_i hcond
            rcases hcond with ⟨hd', hzero, hpow⟩
            simp only [List.cons.injEq, true_and] at hz
            obtain ⟨rfl, rfl⟩ := header_injective hz
            have htlen : tail.length = (x'.length + 2) ^ d' :=
              (powCapped_eq_iff (by omega) tail.length d').mp hpow
            have htail : tail = List.replicate ((x'.length + 2) ^ d') false := by
              rw [← htlen]
              exact (isAllZero_eq_true_iff tail).mp hzero
            have hrest : rest = header x' d' ++ tail :=
              (parseHeader_eq_some_iff rest x' d' tail).mp hp
            left
            rw [hrest, htail]
            rfl
          · simp at hz
      | true =>
        by_cases hbr : step2Branch e (true :: rest) = true
        · rw [if_pos hbr] at hz
          simp only [step2Branch] at hbr
          cases hp : parseHeader rest with
          | none =>
            simp [hp] at hbr
          | some p =>
            rcases p with ⟨x', d', w⟩
            simp only [hp, decide_eq_true_eq] at hbr
            rcases hbr with ⟨hd', hw⟩
            have hq : step2Query (true :: rest) = pairCode x' w := by
              simp [step2Query, hp]
            rw [hq] at hz
            cases hv : V (pairCode x' w) with
            | false =>
              simp [hv, step2OnQuery] at hz
            | true =>
              simp only [hv, step2OnQuery, hp, List.cons.injEq, true_and] at hz
              obtain ⟨rfl, rfl⟩ := header_injective hz
              have hrest : rest = header x' d' ++ w :=
                (parseHeader_eq_some_iff rest x' d' w).mp hp
              right
              exact ⟨w, hw, hv, by rw [hrest]; rfl⟩
        · rw [if_neg hbr] at hz
          simp [step2OnSkip] at hz
  · rintro (rfl | ⟨w, hw, hv, rfl⟩)
    · exact paddedAnchorInv_anchor e V x hd
    · exact paddedAnchorInv_witness e V x hd hw hv

private theorem paddedAnchorInv_cases (e : ℕ) (V : Bits → Bool) (z : Bits) :
    paddedAnchorInv e V z = true :: z ∨
    ∃ x d, 1 ≤ d ∧ paddedAnchorInv e V z = false :: header x d := by
  unfold paddedAnchorInv
  cases z with
  | nil =>
    left; simp [step2Branch, step2OnSkip]
  | cons b rest =>
    cases b with
    | false =>
      simp only [step2Branch, Bool.false_eq_true, ↓reduceIte, step2OnSkip]
      cases hp : parseHeader rest with
      | none => left; rfl
      | some p =>
        rcases p with ⟨x, d, tail⟩
        simp only
        split
        · rename_i hcond
          exact Or.inr ⟨x, d, hcond.1, rfl⟩
        · left; rfl
    | true =>
      by_cases hbr : step2Branch e (true :: rest) = true
      · rw [if_pos hbr]
        simp only [step2Branch] at hbr
        cases hp : parseHeader rest with
        | none => simp [hp] at hbr
        | some p =>
          rcases p with ⟨x, d, w⟩
          simp only [hp, decide_eq_true_eq] at hbr
          cases hv : V (step2Query (true :: rest)) with
          | false => left; simp [step2OnQuery]
          | true => exact Or.inr ⟨x, d, hbr.1, by simp [step2OnQuery, hp]⟩
      · rw [if_neg hbr]
        left; simp [step2OnSkip]

theorem paddedAnchorRel_finite_class (e : ℕ) (V : Bits → Bool) (z : Bits) :
    Set.Finite { y | paddedAnchorRel e V z y } := by
  rcases paddedAnchorInv_cases e V z with hz | ⟨x, d, hd, hz⟩
  · refine (Set.finite_singleton z).subset ?_
    intro y hy
    have hy' : paddedAnchorInv e V y = true :: z := hy.symm.trans hz
    rcases paddedAnchorInv_cases e V y with hyt | ⟨x', d', _, hyf⟩
    · rw [hyt] at hy'
      exact (List.cons.inj hy').2
    · rw [hyf] at hy'
      cases hy'
  · let B := max (anchor x d).length (2 * x.length + d + 3 + (x.length + 2) ^ e)
    refine (finite_bits_length_le B).subset ?_
    intro y hy
    have hy' : paddedAnchorInv e V y = false :: header x d := hy.symm.trans hz
    rcases (paddedAnchorInv_eq_false_header_iff e V y x hd).mp hy' with rfl | ⟨w, hw, _, rfl⟩
    · exact show (anchor x d).length ≤ B from le_max_left _ _
    · change (witness x d w).length ≤ B
      rw [witness_length]
      exact le_trans (by omega) (le_max_right _ _)

private theorem extractWitness_witness (x : Bits) (d : ℕ) (w : Bits) :
    extractWitness (witness x d w) = w := by
  unfold extractWitness witness
  rw [List.cons_append]
  simp [parseHeader_header_append]

private theorem firstBit_anchor (x : Bits) (d : ℕ) :
    firstBit (anchor x d) = [false] := by
  unfold firstBit anchor
  rw [List.cons_append]

private theorem firstBit_witness (x : Bits) (d : ℕ) (w : Bits) :
    firstBit (witness x d w) = [true] := by
  unfold firstBit witness
  rw [List.cons_append]

/-- Any `FP^A` canonical form for `paddedAnchorRel e V` yields both an `FP^A` decision
procedure and an `FP^A` witness extractor for `V` with witness bound `(|x| + 2)^e`. -/
theorem paddedAnchor_canonizer_extracts_witness {A : Oracle} {e : ℕ} (he : 1 ≤ e)
    {V : Bits → Bool} {c : Bits → Bits}
    (hc_fp : InFPO A c)
    (hc_mem : ∀ z, paddedAnchorRel e V z (c z))
    (hc_inv : ∀ x y, paddedAnchorRel e V x y → c x = c y) :
    ∃ (decideFn extractFn : Bits → Bits),
      InFPO A decideFn ∧ InFPO A extractFn ∧
      (∀ x, (decideFn x = [true] ↔ ∃ w, w.length ≤ (x.length + 2) ^ e ∧ V (pairCode x w) = true) ∧
            (decideFn x = [true] ∨ decideFn x = [false])) ∧
      (∀ x, (∃ w, w.length ≤ (x.length + 2) ^ e ∧ V (pairCode x w) = true) →
        (extractFn x).length ≤ (x.length + 2) ^ e ∧ V (pairCode x (extractFn x)) = true) := by
  obtain ⟨C, _, k, _, hc_len⟩ := bitOracle_output_length_bound hc_fp
  obtain ⟨d, hd, hgap⟩ := padding_gap C e k 10
  let decideFn : Bits → Bits := fun x => firstBit (c (anchor x d))
  let extractFn : Bits → Bits := fun x => extractWitness (c (anchor x d))
  have hdec_fp : InFPO A decideFn :=
    InFPO.composePrePost (purePoly_mkAnchor d) hc_fp purePoly_firstBit
  have hext_fp : InFPO A extractFn :=
    InFPO.composePrePost (purePoly_mkAnchor d) hc_fp purePoly_extractWitness
  have hclass : ∀ x,
      c (anchor x d) = anchor x d ∨
      ∃ w, w.length ≤ (x.length + 2) ^ e ∧ V (pairCode x w) = true ∧
        c (anchor x d) = witness x d w := by
    intro x
    have hrel := hc_mem (anchor x d)
    have hinv : paddedAnchorInv e V (c (anchor x d)) = false :: header x d :=
      hrel.symm.trans (paddedAnchorInv_anchor e V x hd)
    exact (paddedAnchorInv_eq_false_header_iff e V (c (anchor x d)) x hd).mp hinv
  have hex_wit : ∀ x, (∃ w, w.length ≤ (x.length + 2) ^ e ∧ V (pairCode x w) = true) →
      ∃ w₀, w₀.length ≤ (x.length + 2) ^ e ∧ V (pairCode x w₀) = true ∧
        c (anchor x d) = witness x d w₀ := by
    intro x ⟨w, hw, hv⟩
    rcases hclass x with hanc | hwit
    · exfalso
      have hrel : paddedAnchorRel e V (anchor x d) (witness x d w) := by
        unfold paddedAnchorRel
        rw [paddedAnchorInv_anchor e V x hd, paddedAnchorInv_witness e V x hd hw hv]
      have hceq : c (anchor x d) = c (witness x d w) := hc_inv _ _ hrel
      have hlen_le : (anchor x d).length ≤ C * ((witness x d w).length + 1) ^ k := by
        rw [← hanc, hceq]
        exact hc_len (witness x d w)
      have hwlt : (witness x d w).length + 1 < (d + 10) * (x.length + 2) ^ e :=
        witness_length_add_one_lt he x d w hw
      have hpow_le : ((witness x d w).length + 1) ^ k ≤
          (d + 10) ^ k * (x.length + 2) ^ (e * k) := by
        calc ((witness x d w).length + 1) ^ k
            ≤ ((d + 10) * (x.length + 2) ^ e) ^ k := Nat.pow_le_pow_left (le_of_lt hwlt) k
          _ = (d + 10) ^ k * ((x.length + 2) ^ e) ^ k := Nat.mul_pow _ _ _
          _ = (d + 10) ^ k * (x.length + 2) ^ (e * k) := by rw [← pow_mul]
      have hlt_pow : (anchor x d).length < (x.length + 2) ^ d := by
        calc (anchor x d).length
            ≤ C * ((witness x d w).length + 1) ^ k := hlen_le
          _ ≤ C * ((d + 10) ^ k * (x.length + 2) ^ (e * k)) := Nat.mul_le_mul_left C hpow_le
          _ = C * (d + 10) ^ k * (x.length + 2) ^ (e * k) := by rw [← Nat.mul_assoc]
          _ < (x.length + 2) ^ d := hgap x.length
      simp only [anchor_length] at hlt_pow
      omega
    · exact hwit
  refine ⟨decideFn, extractFn, hdec_fp, hext_fp, ?_, ?_⟩
  · intro x
    by_cases hex : ∃ w, w.length ≤ (x.length + 2) ^ e ∧ V (pairCode x w) = true
    · obtain ⟨w₀, _, _, hcw⟩ := hex_wit x hex
      have hdec : decideFn x = [true] := by
        simp [decideFn, hcw, firstBit_witness]
      exact ⟨by simp [hdec, hex], Or.inl hdec⟩
    · rcases hclass x with hanc | ⟨w, hw, hv, _⟩
      · have hdec : decideFn x = [false] := by
          simp [decideFn, hanc, firstBit_anchor]
        exact ⟨by simp [hdec, hex], Or.inr hdec⟩
      · exact absurd ⟨w, hw, hv⟩ hex
  · intro x hex
    obtain ⟨w₀, hw₀, hv₀, hcw⟩ := hex_wit x hex
    have hext : extractFn x = w₀ := by
      simp [extractFn, hcw, extractWitness_witness]
    rw [hext]
    exact ⟨hw₀, hv₀⟩

/-- **Step 2 of Theorem 2.1**: `CF^A = Ker^A → P^A = NP^A`. -/
theorem cfo_eq_kerO_imp_po_eq_npo {A : Oracle} (h : CFO A = KerO A) : PO A = NPO A := by
  refine Set.Subset.antisymm (po_subset_npo A) ?_
  intro L hL
  obtain ⟨e, V, he, hV, hLspec⟩ := inNPO_exists_exp_verifier hL
  have hker : paddedAnchorRel e V ∈ KerO A := paddedAnchorRel_in_kerO hV
  rw [← h] at hker
  obtain ⟨_, c, hc_fp, hc_mem, hc_inv⟩ := hker
  obtain ⟨decideFn, _, hdec_fp, _, hdec_spec, _⟩ :=
    paddedAnchor_canonizer_extracts_witness he hc_fp hc_mem hc_inv
  let d : Bits → Bool := fun x => decide (decideFn x = [true])
  refine ⟨d, ?_, ?_⟩
  · intro x
    rw [hLspec x, ← (hdec_spec x).1]
    simp [d]
  · refine inFPO_of_fp_eq (fun x => ?_) hdec_fp
    rcases (hdec_spec x).2 with h' | h' <;> simp [d, h']

/-! ## Part 2: Step 3 (`LexEq^A = CF^A → P^A = NP^A`) -/

/-- Canonical form for the fixed-padding anchor equivalence relation. -/
def fixedAnchorCan (e : ℕ) (V : Bits → Bool) (z : Bits) : Bits :=
  if step3Branch e z then step3OnQuery e [V (step3Query z)] z else z

/-- Equivalence relation induced by `fixedAnchorCan e V`. -/
def fixedAnchorRel (e : ℕ) (V : Bits → Bool) (x y : Bits) : Prop :=
  fixedAnchorCan e V x = fixedAnchorCan e V y

theorem fixedAnchorRel_equiv (e : ℕ) (V : Bits → Bool) :
    Equivalence (fixedAnchorRel e V) where
  refl _ := rfl
  symm h := h.symm
  trans h1 h2 := h1.trans h2

theorem fixedAnchorCan_inFPO {A : Oracle} {e : ℕ} {V : Bits → Bool}
    (hV : InFPO A (fun z => [V z])) : InFPO A (fixedAnchorCan e V) :=
  InFPO.condQuery (purePoly_step3Prep e) hV (purePoly_step3Post e)

theorem fixedAnchorCan_fixedAnchor (e : ℕ) (V : Bits → Bool) (x : Bits) :
    fixedAnchorCan e V (fixedAnchor e x) = fixedAnchor e x := by
  unfold fixedAnchorCan fixedAnchor
  simp [step3Branch]

private theorem fixedWitness_eq_cons_pairCode (x w : Bits) :
    fixedWitness x w = true :: pairCode x w := by
  simp [fixedWitness, pairCode, List.append_assoc]

theorem fixedAnchorCan_fixedWitness (e : ℕ) (V : Bits → Bool) (x w : Bits)
    (hw : w.length ≤ (x.length + 2) ^ e) (hv : V (pairCode x w) = true) :
    fixedAnchorCan e V (fixedWitness x w) = fixedAnchor e x := by
  rw [fixedWitness_eq_cons_pairCode]
  unfold fixedAnchorCan
  have hbr : step3Branch e (true :: pairCode x w) = true := by
    simp [step3Branch, hw]
  rw [if_pos hbr]
  simp [step3Query, hv, step3OnQuery]

theorem fixedAnchorCan_idempotent (e : ℕ) (V : Bits → Bool) (z : Bits) :
    fixedAnchorCan e V (fixedAnchorCan e V z) = fixedAnchorCan e V z := by
  unfold fixedAnchorCan
  by_cases hbr : step3Branch e z = true
  · rw [if_pos hbr]
    cases z with
    | nil => simp [step3Branch] at hbr
    | cons b rest =>
      cases b with
      | false => simp [step3Branch] at hbr
      | true =>
        simp only [step3Branch] at hbr
        cases hp : parsePair rest with
        | none => simp [hp] at hbr
        | some p =>
          rcases p with ⟨x, w⟩
          cases hv : V (step3Query (true :: rest)) with
          | false =>
            simp [step3OnQuery, hv]
          | true =>
            have hq : step3OnQuery e [true] (true :: rest) = fixedAnchor e x := by
              simp [step3OnQuery, hp]
            rw [hq]
            exact fixedAnchorCan_fixedAnchor e V x
  · rw [if_neg hbr, if_neg hbr]

theorem fixedAnchorRel_in_cfo {A : Oracle} {e : ℕ} {V : Bits → Bool}
    (hV : InFPO A (fun z => [V z])) : fixedAnchorRel e V ∈ CFO A :=
  ⟨fixedAnchorRel_equiv e V, fixedAnchorCan e V, fixedAnchorCan_inFPO hV,
    fun x => (fixedAnchorCan_idempotent e V x).symm, fun _ _ h => h⟩

theorem fixedAnchorCan_eq_fixedAnchor_iff (e : ℕ) (V : Bits → Bool) (z x : Bits) :
    fixedAnchorCan e V z = fixedAnchor e x ↔
      z = fixedAnchor e x ∨
      ∃ w, w.length ≤ (x.length + 2) ^ e ∧ V (pairCode x w) = true ∧ z = fixedWitness x w := by
  constructor
  · intro hz
    unfold fixedAnchorCan at hz
    by_cases hbr : step3Branch e z = true
    · rw [if_pos hbr] at hz
      cases z with
      | nil => simp [step3Branch] at hbr
      | cons b rest =>
        cases b with
        | false => simp [step3Branch] at hbr
        | true =>
          simp only [step3Branch] at hbr
          cases hp : parsePair rest with
          | none => simp [hp] at hbr
          | some p =>
            rcases p with ⟨x', w⟩
            simp only [hp, decide_eq_true_eq] at hbr
            have hrest : rest = pairCode x' w := (parsePair_eq_some_iff rest x' w).mp hp
            have hq : step3Query (true :: rest) = pairCode x' w := by
              simp [step3Query, hrest]
            rw [hq] at hz
            cases hv : V (pairCode x' w) with
            | false =>
              simp only [hv, step3OnQuery] at hz
              have hfw : true :: rest = fixedWitness x' w := by
                rw [hrest, fixedWitness_eq_cons_pairCode]
              rw [hfw] at hz
              exact absurd hz.symm (fixedAnchor_ne_fixedWitness e x x' w)
            | true =>
              simp only [hv, step3OnQuery, hp] at hz
              obtain rfl := fixedAnchor_injective hz
              right
              exact ⟨w, hbr, hv, by rw [hrest, fixedWitness_eq_cons_pairCode]⟩
    · rw [if_neg hbr] at hz
      exact Or.inl hz
  · rintro (rfl | ⟨w, hw, hv, rfl⟩)
    · exact fixedAnchorCan_fixedAnchor e V x
    · exact fixedAnchorCan_fixedWitness e V x w hw hv

private theorem firstBit_fixedAnchor (e : ℕ) (x : Bits) :
    firstBit (fixedAnchor e x) = [false] := by
  unfold firstBit fixedAnchor
  simp

private theorem firstBit_fixedWitness (x w : Bits) :
    firstBit (fixedWitness x w) = [true] := by
  unfold firstBit fixedWitness
  simp

/-- **Step 3 of Theorem 2.1**: `LexEq^A = CF^A → P^A = NP^A`. -/
theorem lexEqO_eq_cfo_imp_po_eq_npo {A : Oracle} (h : LexEqO A = CFO A) : PO A = NPO A := by
  refine Set.Subset.antisymm (po_subset_npo A) ?_
  intro L hL
  obtain ⟨e, V, _, hV, hLspec⟩ := inNPO_exists_exp_verifier hL
  have hcfo : fixedAnchorRel e V ∈ CFO A := fixedAnchorRel_in_cfo hV
  rw [← h] at hcfo
  obtain ⟨_, c, hc_fp, hmin⟩ := hcfo
  let decideFn : Bits → Bits := fun x => firstBit (c (fixedAnchor e x))
  have hdec_fp : InFPO A decideFn :=
    InFPO.composePrePost (purePoly_mkFixedAnchor e) hc_fp purePoly_firstBit
  have hdec_spec : ∀ x,
      (decideFn x = [true] ↔ ∃ w, w.length ≤ (x.length + 2) ^ e ∧ V (pairCode x w) = true) ∧
      (decideFn x = [true] ∨ decideFn x = [false]) := by
    intro x
    have hrel : fixedAnchorRel e V (fixedAnchor e x) (c (fixedAnchor e x)) :=
      (hmin (fixedAnchor e x)).1
    have hcan : fixedAnchorCan e V (c (fixedAnchor e x)) = fixedAnchor e x :=
      hrel.symm.trans (fixedAnchorCan_fixedAnchor e V x)
    have hmem := (fixedAnchorCan_eq_fixedAnchor_iff e V (c (fixedAnchor e x)) x).mp hcan
    by_cases hex : ∃ w, w.length ≤ (x.length + 2) ^ e ∧ V (pairCode x w) = true
    · obtain ⟨w, hw, hv⟩ := hex
      have hrelW : fixedAnchorRel e V (fixedAnchor e x) (fixedWitness x w) := by
        unfold fixedAnchorRel
        rw [fixedAnchorCan_fixedAnchor e V x, fixedAnchorCan_fixedWitness e V x w hw hv]
      have hslex : slexLe (c (fixedAnchor e x)) (fixedWitness x w) :=
        (hmin (fixedAnchor e x)).2 (fixedWitness x w) hrelW
      have hlt : (c (fixedAnchor e x)).length < (fixedAnchor e x).length :=
        lt_of_le_of_lt (slexLe_length_le hslex) (fixedWitness_length_lt_fixedAnchor e x w hw)
      rcases hmem with hanc | ⟨w', _, _, hcw⟩
      · rw [hanc] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
      · have hdec : decideFn x = [true] := by
          simp [decideFn, hcw, firstBit_fixedWitness]
        exact ⟨by simp only [hdec, true_iff]; exact ⟨w, hw, hv⟩, Or.inl hdec⟩
    · rcases hmem with hanc | ⟨w, hw, hv, _⟩
      · have hdec : decideFn x = [false] := by
          simp [decideFn, hanc, firstBit_fixedAnchor]
        exact ⟨by simp [hdec, hex], Or.inr hdec⟩
      · exact absurd ⟨w, hw, hv⟩ hex
  let d : Bits → Bool := fun x => decide (decideFn x = [true])
  refine ⟨d, ?_, ?_⟩
  · intro x
    rw [hLspec x, ← (hdec_spec x).1]
    simp [d]
  · refine inFPO_of_fp_eq (fun x => ?_) hdec_fp
    rcases (hdec_spec x).2 with h' | h' <;> simp [d, h']

end Mathproof.FortnowGrochow
