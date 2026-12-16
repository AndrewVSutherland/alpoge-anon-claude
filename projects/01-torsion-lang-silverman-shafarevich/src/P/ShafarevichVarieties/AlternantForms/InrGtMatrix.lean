import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.SuccAboveCurry

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties
open MvPowerSeriesMonomialCondition in
theorem inrGtMatrix : IsHomogeneousInrGtCondition := by
  intro s N d A _ G h
  have t : ∀ β, valueEqZero_11 d (inrGt_2 G) β = _ := fun β => evalEqSuccAbove G β.1
  refine ⟨fun γ m => ?_, evalEqCoeff_2 G, fun β => ?_, fun γ r => ?_, fun α => ⟨detNeAlgebraMap α, (contDiffAtEqFderiv G _).trans (congrArg Matrix.det (Matrix.ext fun j l => ?_))⟩, natDegreeNeEval G, fun _ _ => aevalEquivEqMinpoly G, ac G,
    fun _ _ _ D => supportEqUpdate G D⟩
  · have e := asIdealEqP G h (((contDiffAtEqFderiv G γ).symm.trans_ne (mem_support_iff.1 m)))
    refine Finset.mem_filter.2 ⟨Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩, e⟩
    rw [Fintype.sum_prod_type]
    simp [e]
  · rw [t]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [show (inrGt_2 G).coeff γ = _ from contDiffAtEqFderiv G γ]
    by_cases z : (comapIffValuation_2 G γ).det = 0
    · rw [z, zero_smul]
      exact zero_mem _
    · rw [countableLeIntermediateField]
      refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨detNeAlgebraMap fun i => γ.curry (l.succAbove i),
        Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩⟩, t _⟩)
      have e : ∀ i, ∑ x, (detNeAlgebraMap fun i => γ.curry (l.succAbove i)) (i, x) = d := fun i =>
        (Finset.sum_congr rfl fun x _ => DFunLike.congr_fun (curryIdentity_2 (fun i => γ.curry (l.succAbove i)) i) x).trans (asIdealEqP G h z _)
      rw [Fintype.sum_prod_type]
      simp [e]
  · rw [comapIffValuation_2, Matrix.of_apply, curryIdentity_2, Matrix.of_apply]
end ProjectiveVarieties
