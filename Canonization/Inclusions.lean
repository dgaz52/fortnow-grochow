module

public import Canonization.Basic
public import Canonization.ArithmeticBounds
public import Canonization.OutputBounds
public import Canonization.Encodings
public import Canonization.OracleCombinators

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Complexity-Class Inclusions and NP Normal Form

Establishes the unconditional inclusion chain
`LexEq^A ⊆ CF^A ⊆ Ker^A ⊆ PEq^A`
for every oracle `A : Oracle`, as well as the normal form of `NP^A` with witness
length bound `(|x| + 2)^e` (`e ≥ 1`).
-/

namespace Mathproof.FortnowGrochow

/-- Every `LexEq^A` relation lies in `CF^A`: the shortlex-least representative of
each equivalence class is in particular a canonical form. -/
theorem lexEqO_subset_cfo (A : Oracle) : LexEqO A ⊆ CFO A := by
  rintro R ⟨hR, c, hc, hmin⟩
  refine ⟨hR, c, hc, fun x => (hmin x).1, fun x y hxy => ?_⟩
  have h1 : slexLe (c x) (c y) := (hmin x).2 (c y) (hR.trans hxy (hmin y).1)
  have h2 : slexLe (c y) (c x) := (hmin y).2 (c x) (hR.trans (hR.symm hxy) (hmin x).1)
  exact slexLe_antisymm h1 h2

/-- Every `CF^A` relation lies in `Ker^A`: every canonical form is a complete invariant. -/
theorem cfo_subset_kerO (A : Oracle) : CFO A ⊆ KerO A := by
  rintro R ⟨hR, c, hc, hmem, hinv⟩
  refine ⟨hR, c, hc, fun x y => ⟨hinv x y, fun h => ?_⟩⟩
  exact hR.trans (hmem x) (h.symm ▸ hR.symm (hmem y))

/-- Every `Ker^A` relation lies in `PEq^A`: given a complete invariant `f ∈ FP^A`,
the pair language `{⟨x, y⟩ : R x y}` is decided in `P^A` via `InFPO.eqOfInvariant`. -/
theorem kerO_subset_peqO (A : Oracle) : KerO A ⊆ PEqO A := by
  rintro R ⟨hR, f, hf, hinv⟩
  refine ⟨hR, ?_⟩
  refine ⟨fun z => match parsePair z with
      | some (x, y) => decide (f x = f y)
      | none => false, ?_, ?_⟩
  · intro z
    constructor
    · rintro ⟨x, y, rfl, hxy⟩
      simp [parsePair_pairCode, (hinv x y).mp hxy]
    · intro h
      cases hp : parsePair z with
      | none => simp [hp] at h
      | some p =>
          rcases p with ⟨x, y⟩
          simp [hp] at h
          exact ⟨x, y, (parsePair_eq_some_iff z x y).mp hp, (hinv x y).mpr h⟩
  · have heq := InFPO.eqOfInvariant hf
    have hfun : (fun z => [match parsePair z with
        | some (x, y) => decide (f x = f y)
        | none => false]) = eqOfInvariantFn f := by
      funext z
      unfold eqOfInvariantFn
      cases parsePair z <;> rfl
    rw [hfun]
    exact heq

/-- Complete unconditional inclusion chain `LexEq^A ⊆ CF^A ⊆ Ker^A ⊆ PEq^A`. -/
theorem class_inclusions (A : Oracle) :
    LexEqO A ⊆ CFO A ∧ CFO A ⊆ KerO A ∧ KerO A ⊆ PEqO A :=
  ⟨lexEqO_subset_cfo A, cfo_subset_kerO A, kerO_subset_peqO A⟩

end Mathproof.FortnowGrochow
