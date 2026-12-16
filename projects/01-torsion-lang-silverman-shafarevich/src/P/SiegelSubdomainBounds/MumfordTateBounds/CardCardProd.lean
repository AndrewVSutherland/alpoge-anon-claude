import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearLieCondition2
import P.MumfordTateHeights.ThetaFunctions.WithReducibleRepeat
import P.SiegelModularVarieties.SiegelComplexStructures.Bound

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix MapTraceTraceTheory
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem cardCardProd (h1 : coefficientNormImpl) (h3 : SubmoduleFinrankCondition) (h5 : LieSubmoduleCondition) : ContainsSpecialLinearLieCondition_2 := by
  intro g R₀ hR hκ
  refine ⟨(8 * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) + 4) * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g), SiegelOptimalBounds.integralBoundEqMin hR (by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (by with_reducible assumption) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.polynomialInProof (by with_reducible assumption) (by positivity) | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.sqrtInProof_2 (by with_reducible assumption) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.evalLePow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.intermediateFieldGt | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulIdentityNatAbs | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.valuationBound_8 | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mulInvRoot | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvPow | apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.rootInvDiv) | exact SiegelOptimalBounds.Le.ackBound | exact SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ackBound), ?_⟩
  clear hκ hR
  intro 𝔥 𝔫 τ N hLowIff hRingHomIdentity_2 hle hidImpl perfectFieldIsLocalRing hN
  obtain ⟨hcc, -, hQ, hdetImpl, -⟩ := (h1 g).1 τ hLowIff.1
  obtain ⟨P, hP⟩ := sIdentity_4 _ hQ
  have hNatDegreeLeN : IsUnit P.det := by
    rw [← hP, Matrix.det_mul] at hdetImpl
    exact IsUnit.of_mul_eq_one_right _ hdetImpl
  obtain ⟨st, b, I, hst⟩ := matrixEqMul_5 P P⁻¹ (Matrix.mul_nonsing_inv P hNatDegreeLeN) (Matrix.nonsing_inv_mul P hNatDegreeLeN)
  rw [hP] at hst
  have hstab : ∀ 𝔩 : Lie g, SubSubmoduleCondition 𝔩 τ → ∀ x ∈ submoduleInProof_2 𝔩, st x ∈ submoduleInProof_2 𝔩 := by
    intro 𝔩 parameterInProof_2 x hx
    have hspImpl : xᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * x) := eq_neg_of_add_eq_zero_left (submoduleInProof_147 parameterInProof_2.2.1 x hx)
    have e : matrixInProof_17 τ * st x = matrixInProof_17 τ * (ofRealIdentity τ * x * ofRealIdentity τ) := by
      rw [hst, matrixInProof_17, Matrix.mul_neg, ← Matrix.mul_assoc, hspImpl, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc (ofRealIdentity τ) x, Matrix.mul_assoc _ (ofRealIdentity τ), ← Matrix.mul_assoc (ofRealIdentity τ) (ofRealIdentity τ), hcc,
        Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hQ.isUnit.mul_left_cancel e]
    exact (h5 g 𝔩 τ parameterInProof_2).1 x hx
  obtain ⟨-, -, -, hvImpl, -, hpr⟩ := h5 g 𝔥 τ hLowIff
  obtain ⟨-, -, ⟨N₀, hN₀⟩, hv₀, -, hWithReducible_7⟩ := h5 g 𝔫 τ hRingHomIdentity_2
  obtain ⟨v, hvImpl⟩ := (hvImpl N).1 hN
  obtain ⟨v₀, hv₀⟩ := (hv₀ N₀).1 hN₀
  obtain ⟨e1, e2, e3Impl, -⟩ := hpr N v hvImpl
  obtain ⟨p1, p2, p3Impl, -⟩ := hWithReducible_7 N₀ v₀ hv₀
  have he : PrImpl (submoduleInProof_2 𝔥) N (v.map (Int.castRingHom ℝ)) := ⟨e1, e2, e3Impl⟩
  have hp₀ : PrImpl (submoduleInProof_2 𝔫) N₀ (v₀.map (Int.castRingHom ℝ)) := ⟨p1, p2, p3Impl⟩
  have inlInr : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN₀.1.ne'
  have hp : PrImpl (submoduleInProof_2 𝔫) 1 ((N₀ : ℝ)⁻¹ • v₀.map (Int.castRingHom ℝ)) := by
    refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
    · rw [matrixIdentity_71]; exact Submodule.smul_mem _ _ (hp₀.mem x)
    · rw [matrixIdentity_71, hp₀.id x hx, smul_smul, inv_mul_cancel₀ inlInr]
    · rw [matrixIdentity_71, matrixIdentity_71, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hp₀.sym]
  obtain ⟨D, hD, hDle, hB⟩ := I.den hN.1 he hp (hstab 𝔥 hLowIff) (hstab 𝔫 hRingHomIdentity_2)
    (submoduleLeW_2 _ fun A hA => toRMemSubmodule_2 (hle hA)) (submoduleMembership_17 hidImpl) (traceEqZero_12 perfectFieldIsLocalRing)
  refine ⟨D, hDle.trans (bound _ N), hD, fun A => ?_⟩
  obtain ⟨B, hB1, hB2⟩ := hB A
  refine ⟨B, (((h3 g).2.2 𝔫).2.1 _).1 (by rwa [toRCast]), fun Y hY => ?_⟩
  have h := hB2 _ (toRMemSubmodule_2 hY)
  rw [← toRCast, ← toRCast, ← Rat.cast_natCast, ← toRIdentity_3, ← toRIdentity_5, ← toRIdentity_2, toREqTrace] at h
  exact_mod_cast h

end SiegelModularVarieties
