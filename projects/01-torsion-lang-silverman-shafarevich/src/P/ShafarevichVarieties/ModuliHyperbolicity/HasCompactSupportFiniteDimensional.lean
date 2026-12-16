import P.ShafarevichVarieties.ModuliHyperbolicity.Frames
import P.ShafarevichVarieties.ModuliHyperbolicity.MvPolynomialEqAdjoin
set_option autoImplicit false

namespace SmoothHypersurfaces.Hodge
open Filter
theorem hasCompactSupportFiniteDimensional : ModelCondition → valuationInProof → MonomialFactorialCondition → AddSubmonoidTendstoCondition → AddSubmonoidEvalCondition := by
  intro bGt valuationBound_15 degreeEqMonomial cyc n S _ _ M g h a b le u
  obtain ⟨μ, hμ⟩ := valuationBound_15 n
  obtain ⟨fin, lim⟩ := cyc n S M
  have t := fun P => (lim P u).norm.pow 2
  have := le_of_tendsto_of_tendsto' (t g) (((tendsto_finsetSum Finset.univ fun i _ => t (h i)).const_mul a).add ((t 1).const_mul b)) fun k => by
    obtain ⟨s, p, q, v, hvImpl, e⟩ := fin k u
    obtain ⟨f, pairIdentity, hf⟩ := AdjInnerConjSymmTheory.idealEqLog (μ := μ) (m := M.m) (m' := M.m') M.eMembership (fun g h => ((bGt n S M).mm g h).2.1) p q v fun i j => AdjInnerConjSymmTheory.evalEqZero fun α β =>
      ⟨(hμ α β).1, by rw [degreeEqMonomial n S M α β _ _ (hvImpl j) (hvImpl i), (hμ α β).2]; simp only [DFunLike.coe_fn_eq]⟩
    rw [← e] at hf
    exact AdjInnerConjSymmTheory.mvPolynomialEqAdjoin pairIdentity hf le
  simpa using this
end SmoothHypersurfaces.Hodge
