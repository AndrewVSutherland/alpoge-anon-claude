import P.TranscendenceValuations.PrimeReductionFilters.HImageDisjoint
import P.TranscendenceValuations.ResidueMaps.TransitionMap
import P.TranscendenceValuations.ResidueMaps.GLePow
import P.TranscendenceValuations.ReductionModPrimes.Fin

set_option autoImplicit false
noncomputable section
namespace UniformBounds.MulLeMulIffLeftMemVarsRenameTheory
open UniformBoundedness.ReductionModP.J
open UniformBoundedness.ReductionModP (frameInProof arithmeticEqMvPolynomial)
open DynamicalSetting (AlgebraicClosureCarrier)

theorem mvPolynomialIffHyperfilter (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) : UniformBounds.SubringCharZeroCondition_2 := by
  intro W R L σ _ _ _ _ _ z s r G H s0 subgroupInProof_16 frameIsForm D isHomogeneousIdentity
  have fr : ∀ {z : σ → L} {D}, subringInProof_4 (k := AlgebraicClosureCarrier) z D → frameInProof (k := AlgebraicClosureCarrier) z D := fun h => ⟨h.dual, h.tb.1, h.fin, h.totalDegreeEqAeval_2⟩
  obtain ⟨M, ptsImage, intermediateFieldInProof_7, aevalEqZero⟩ := natDegreeEqZeroLocus (fun M : Submodule AlgebraicClosureCarrier L => UniformBoundedness.RelativeReductionModP.ValuationCondition W z s G {r} (fun _ => H) M)
    (UniformBoundedness.RelativeReductionModP.isIntegralToSubring UniformBoundedness.RelativeReductionModP.evalEqPow UniformBoundedness.RelativeReductionModP.indFinBasis W R L σ z D s G {r} (fun _ => H) (fr isHomogeneousIdentity) s0 subgroupInProof_16 fun _ => frameIsForm)
  refine ⟨M, ptsImage, intermediateFieldInProof_7, fun Ω _ _ _ _ _ U fU hMemOfMemNhdsWithinIdentity => ?_, fun O comapInProof a β hβ hy g hg => ?_⟩
  · have h := UniformBoundedness.RelativeReductionModP.aevalEqRange W R L σ z D s G {r} (fun _ => H) (fr isHomogeneousIdentity) s0 subgroupInProof_16 (fun _ => frameIsForm) M Ω U ptsImage fU intermediateFieldInProof_7 hMemOfMemNhdsWithinIdentity
    by_contra hc
    refine aevalEqZero (M ⊓ U.restrictScalars AlgebraicClosureCarrier) (lt_of_le_of_ne inf_le_left fun e => hc fun x hx => ?_) h
    have : x ∈ M ⊓ U.restrictScalars AlgebraicClosureCarrier := by rw [e]; exact hx
    exact this.2
  rcases valuationIff AlgebraicClosureCarrier L isHomogeneousIdentity.fg σ z D isHomogeneousIdentity O comapInProof with h | ⟨u, i, natDegreeBound, un⟩
  · have := (((h 1).pow a).mul (h (g / β))).smul (g' := β) (γ' := O.valuation β) (by simp)
    rwa [mul_one, one_pow, one_mul, mul_div_cancel₀ _ hβ] at this
  obtain ⟨⟨D', hUniformBoundsEqBy, -⟩, ch⟩ := vEqZero AlgebraicClosureCarrier L isHomogeneousIdentity.fg σ u natDegreeBound.1
  obtain ⟨hJImpl, ch⟩ := ch z D isHomogeneousIdentity
  have e1 : evalInProof D z = 1 := by
    rw [evalInProof, ← Matrix.det_one (n := σ) (R := L)]
    exact congrArg _ (Matrix.ext fun a b => (isHomogeneousIdentity.dual a b).trans Matrix.one_apply.symm)
  have e2 : arithmeticEqMvPolynomial D' z = (evalInProof D u)⁻¹ := eq_inv_of_mul_eq_one_right ((ch D' hUniformBoundsEqBy z).symm.trans e1)
  have polynomialInProof := fun m g γ => (uniformBounds_2 AlgebraicClosureCarrier L isHomogeneousIdentity.fg σ z D isHomogeneousIdentity O comapInProof).2.1 u i m g γ natDegreeBound un
  have matrixIdentity_263 := (map_ne_zero O.valuation).2 hJImpl
  have hMapNeZeroIdentity_2 := (map_ne_zero O.valuation).2 hβ
  have mvPolynomialInProof_181 : UniformBoundedness.RelativeReductionModP.Dv AlgebraicClosureCarrier O u i := ⟨comapInProof.2, natDegreeBound.2.1, fun P hP => by
    have := natDegreeBound.2.2 (MvPolynomial.rename Subtype.val P) (fun e => hP (MvPolynomial.rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) fun m => by
      obtain ⟨j, -, hj⟩ := MvPolynomial.mem_vars_rename _ _ m
      exact j.2 hj
    rwa [MvPolynomial.aeval_rename] at this⟩
  have := UniformBoundedness.RelativeReductionModP.val AlgebraicClosureCarrier UniformBoundedness.RelativeReductionModP.evalEqPow UniformBoundedness.RelativeReductionModP.indFinBasis UniformBoundedness.ReductionModP.charPOfInjectiveAlgebraMapAlgebra UniformBoundedness.ReductionModP.differentiableAtEqToP UniformBoundedness.ReductionModP.isMaximalIffAlgebraMap W R L σ z D s G {r} (fun _ => H) (fr isHomogeneousIdentity) s0 subgroupInProof_16 (fun _ => frameIsForm)
    M O u i D' (evalInProof D u ^ (s * a) * β ^ s) ptsImage intermediateFieldInProof_7 (fr hUniformBoundsEqBy) mvPolynomialInProof_181 (mul_ne_zero (pow_ne_zero _ hJImpl) (pow_ne_zero _ hβ)) ?_ g hg
  · rcases this with h | ⟨M', l, p⟩
    · rw [e2] at h
      simp only [map_mul, map_pow, map_inv₀] at h
      have h2 := un.2.2 (g * (evalInProof D u)⁻¹ * u i / (evalInProof D u ^ a * β)) (by
        simp only [map_mul, map_pow, map_inv₀, map_div₀]
        exact powLtOne_2 matrixIdentity_263 hMapNeZeroIdentity_2 h)
      simp only [map_mul, map_pow, map_inv₀, map_div₀] at h2
      exact (polynomialInProof _ _ _).2 (gLePow matrixIdentity_263 hMapNeZeroIdentity_2 ((map_ne_zero O.valuation).2 un.1) h2)
    · exact (aevalEqZero M' l p).elim
  · rw [e2]
    simp only [map_mul, map_pow, map_inv₀]
    rcases hy with ⟨γ, l, h⟩ | ⟨h, h'⟩
    · exact .inl fun g hg => valuationEqOne_9 matrixIdentity_263 l ((polynomialInProof _ _ _).1 (h g hg))
    · refine .inr ⟨fun g hg => ((polynomialInProof _ _ _).1 (h g hg)).trans_eq (mul_comm _ _), fun r' hr η hη => ?_⟩
      rw [Finset.mem_singleton.1 hr]
      exact matrixGt_12 matrixIdentity_263 hMapNeZeroIdentity_2 un.2.1 s0 ((polynomialInProof _ _ _).1 (h' η hη))
end UniformBounds.MulLeMulIffLeftMemVarsRenameTheory
