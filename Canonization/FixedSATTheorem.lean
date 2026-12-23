module

public import Canonization.MainTheorem
public import Canonization.CookLevin
public import Canonization.FixedSATRelation
public import Canonization.FixedSATLogSpace
public import Canonization.CircuitConclusion

@[expose] public section
set_option backward.isDefEq.respectTransparency false


/-!
# Theorem 2.1 ("Moreover" clause): the fixed relation `R_SAT`

There is a single fixed equivalence relation `R_SAT` on `Σ*` such that
* every equivalence class of `R_SAT` is finite;
* `R_SAT` has a complete invariant `f_SAT` computable in deterministic logspace (`FL`)
  and in DLOGTIME-uniform `AC⁰` (and hence `R_SAT ∈ Ker`);
* `R_SAT ∈ CF ↔ P = NP`;
* any polynomial-time canonical form for `R_SAT` yields a deterministic polynomial-time
  witness-finding algorithm for `SAT`.
-/

namespace Mathproof.FortnowGrochow

/-- `R_SAT ∈ CF ↔ P = NP`. -/
theorem R_SAT_in_cf_iff_p_eq_np : R_SAT ∈ CF ↔ P = NP :=
  ⟨fun h => sat_in_p_iff_p_eq_np.mp (R_SAT_in_cf_imp_sat_in_p h), p_eq_np_imp_R_SAT_in_cf⟩

/-- **Theorem 2.1, strengthened fixed-relation clause.** -/
theorem fortnow_grochow_fixed_SAT_relation :
    Equivalence R_SAT ∧
    (∀ z, Set.Finite {y | R_SAT z y}) ∧
    (∀ x y, R_SAT x y ↔ f_SAT x = f_SAT y) ∧
    InFL f_SAT ∧
    InDLOGTIMEUniformAC0 f_SAT ∧
    R_SAT ∈ Ker ∧
    (R_SAT ∈ CF ↔ P = NP) ∧
    (∀ c : Bits → Bits, InFPO emptyOracle c → (∀ z, R_SAT z (c z)) →
      (∀ x y, R_SAT x y → c x = c y) →
      ∃ extractFn : Bits → Bits, InFPO emptyOracle extractFn ∧
        ∀ x, x ∈ SAT → (extractFn x).length ≤ x.length ∧ evalSAT x (extractFn x) = true) :=
  ⟨R_SAT_equiv, R_SAT_finite_class, fun _ _ => Iff.rfl, f_SAT_in_FL,
    f_SAT_in_DLOGTIMEUniformAC0, R_SAT_in_ker, R_SAT_in_cf_iff_p_eq_np,
    fun c hfp hmem hinv => by
      obtain ⟨_, ex, _, hex, _, hspec⟩ := R_SAT_canonizer_extracts_witness hfp hmem hinv
      exact ⟨ex, hex, hspec⟩⟩

end Mathproof.FortnowGrochow
