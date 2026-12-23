module

public import Canonization.Basic
public import Canonization.Inclusions
public import Canonization.PaddedAnchor
public import Canonization.ShortlexSearch
public import Mathlib.Data.List.TFAE

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Theorem 2.1: Complete Resolution of Fortnow–Grochow Open Question 5.10

This module assembles the complete relativized equivalence of Theorem 2.1 from
*Invariants versus Canonical Forms* (Hexagon 2612.00981, v2):

For EVERY decision oracle `A : Bits → Bool`, the following four statements are equivalent:
1. `P^A = NP^A`
2. `PEq^A = LexEq^A`
3. `CF^A = Ker^A`
4. `LexEq^A = CF^A`

We also establish:
- The unrelativized corollary (`A = emptyOracle`), in particular `CF = Ker ↔ P = NP`.
- The complete resolution of all three clauses of Fortnow–Grochow Open Question 5.10
  (`arXiv:0907.4775`, *Complexity Classes of Equivalence Problems Revisited*):
  - Clause 1 (affirmative): `CF = Ker → P = NP`.
  - Clause 2 (negative): there is no oracle `A` with `CF^A = Ker^A` and `P^A ≠ NP^A`.
  - Clause 3 (negative): there is no oracle `A` with `P^A ≠ NP^A` and `CF^A = Ker^A = PEq^A`.
-/

namespace Mathproof.FortnowGrochow

/-- `(2) → (3)`: From `PEq^A = LexEq^A` and the unconditional chain
`LexEq^A ⊆ CF^A ⊆ Ker^A ⊆ PEq^A`, it follows immediately that `CF^A = Ker^A`. -/
theorem peqO_eq_lexEqO_imp_cfo_eq_kerO {A : Oracle} (h : PEqO A = LexEqO A) :
    CFO A = KerO A := by
  have ⟨h1, h2, h3⟩ := class_inclusions A
  exact Set.Subset.antisymm h2 (fun R hR => h1 (h ▸ h3 hR))

/-- `(2) → (4)`: From `PEq^A = LexEq^A` and the unconditional chain
`LexEq^A ⊆ CF^A ⊆ Ker^A ⊆ PEq^A`, it follows immediately that `LexEq^A = CF^A`. -/
theorem peqO_eq_lexEqO_imp_lexEqO_eq_cfo {A : Oracle} (h : PEqO A = LexEqO A) :
    LexEqO A = CFO A := by
  have ⟨h1, h2, h3⟩ := class_inclusions A
  exact Set.Subset.antisymm h1 (fun R hR => h ▸ h3 (h2 hR))

/-- **Theorem 2.1 (Unrestricted Canonization Equivalence, Relativized)**:
For every oracle `A : Bits → Bool`, the four statements
`P^A = NP^A`, `PEq^A = LexEq^A`, `CF^A = Ker^A`, and `LexEq^A = CF^A`
are pairwise equivalent. -/
theorem fortnow_grochow_relativized (A : Oracle) :
    List.TFAE [PO A = NPO A, PEqO A = LexEqO A, CFO A = KerO A, LexEqO A = CFO A] := by
  tfae_have 1 → 2 := po_eq_npo_imp_peqO_eq_lexEqO
  tfae_have 2 → 3 := peqO_eq_lexEqO_imp_cfo_eq_kerO
  tfae_have 3 → 1 := cfo_eq_kerO_imp_po_eq_npo
  tfae_have 2 → 4 := peqO_eq_lexEqO_imp_lexEqO_eq_cfo
  tfae_have 4 → 1 := lexEqO_eq_cfo_imp_po_eq_npo
  tfae_finish

theorem po_eq_npo_iff_peqO_eq_lexEqO (A : Oracle) :
    PO A = NPO A ↔ PEqO A = LexEqO A :=
  (fortnow_grochow_relativized A).out 1 2

theorem po_eq_npo_iff_cfo_eq_kerO (A : Oracle) :
    PO A = NPO A ↔ CFO A = KerO A :=
  (fortnow_grochow_relativized A).out 1 3

theorem po_eq_npo_iff_lexEqO_eq_cfo (A : Oracle) :
    PO A = NPO A ↔ LexEqO A = CFO A :=
  (fortnow_grochow_relativized A).out 1 4

theorem cfo_eq_kerO_iff_po_eq_npo (A : Oracle) :
    CFO A = KerO A ↔ PO A = NPO A :=
  (po_eq_npo_iff_cfo_eq_kerO A).symm

/-! ### Unrelativized Corollaries (`A = emptyOracle`) -/

/-- **Theorem 2.1 (Unrelativized Corollary)**:
`P = NP`, `PEq = LexEq`, `CF = Ker`, and `LexEq = CF` are pairwise equivalent. -/
theorem fortnow_grochow_unrelativized :
    List.TFAE [P = NP, PEq = LexEq, CF = Ker, LexEq = CF] :=
  fortnow_grochow_relativized emptyOracle

/-- **Headline Unrelativized Equivalence**: `CF = Ker ↔ P = NP`. -/
theorem cf_eq_ker_iff_p_eq_np : CF = Ker ↔ P = NP :=
  cfo_eq_kerO_iff_po_eq_npo emptyOracle

theorem peq_eq_lexeq_iff_p_eq_np : PEq = LexEq ↔ P = NP :=
  (po_eq_npo_iff_peqO_eq_lexEqO emptyOracle).symm

theorem lexeq_eq_cf_iff_p_eq_np : LexEq = CF ↔ P = NP :=
  (po_eq_npo_iff_lexEqO_eq_cfo emptyOracle).symm

/-! ### Complete Resolution of Fortnow–Grochow Open Question 5.10 (`arXiv:0907.4775`) -/

/-- **Fortnow–Grochow Open Question 5.10, Clause 1 (Affirmative)**:
Does `CF = Ker` imply `P = NP`? Yes. -/
theorem fg_open_question_5_10_clause1 : CF = Ker → P = NP :=
  cf_eq_ker_iff_p_eq_np.mp

/-- **Fortnow–Grochow Open Question 5.10, Clause 2 (Negative)**:
Is there an oracle relative to which `CF^A = Ker^A` while `P^A ≠ NP^A`? No. -/
theorem fg_open_question_5_10_clause2 :
    ¬ ∃ A : Oracle, CFO A = KerO A ∧ PO A ≠ NPO A := by
  rintro ⟨A, hcf, hne⟩
  exact hne ((cfo_eq_kerO_iff_po_eq_npo A).mp hcf)

/-- **Fortnow–Grochow Open Question 5.10, Clause 3 (Negative)**:
Is there an oracle relative to which `P^A ≠ NP^A` while `CF^A = Ker^A = PEq^A`? No. -/
theorem fg_open_question_5_10_clause3 :
    ¬ ∃ A : Oracle, PO A ≠ NPO A ∧ CFO A = KerO A ∧ KerO A = PEqO A := by
  rintro ⟨A, hne, hcf, _⟩
  exact hne ((cfo_eq_kerO_iff_po_eq_npo A).mp hcf)

/-- **Combined Resolution of All Three Clauses of Fortnow–Grochow Open Question 5.10**. -/
theorem fg_open_question_5_10_resolution :
    (CF = Ker ↔ P = NP) ∧
    (¬ ∃ A : Oracle, CFO A = KerO A ∧ PO A ≠ NPO A) ∧
    (¬ ∃ A : Oracle, PO A ≠ NPO A ∧ CFO A = KerO A ∧ KerO A = PEqO A) :=
  ⟨cf_eq_ker_iff_p_eq_np, fg_open_question_5_10_clause2, fg_open_question_5_10_clause3⟩

end Mathproof.FortnowGrochow
