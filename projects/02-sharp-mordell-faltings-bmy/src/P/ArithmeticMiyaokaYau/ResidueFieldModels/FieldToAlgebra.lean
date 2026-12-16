import P.ArithmeticMiyaokaYau.ResidueFieldModels.ValuationConditionIff
import P.ArithmeticMiyaokaYau.ResidueFieldModels.IffFinitePlaceValuationSubring
import P.ArithmeticMiyaokaYau.ResidueFieldModels.IsDiscreteValuationRingHrestMap
import P.ArithmeticMiyaokaYau.ResidueFieldModels.SchemeDone

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme
open scoped Classical TensorProduct

open Polynomial in
theorem fieldToAlgebra_2 (k : CMFieldPropertiesCentreSmoothCurve) (c : CardInjectiveSupportMonomialPrimes) (hS : ToLinearMapSmulEqZModAddRightData.ProjectiveVarietiesCondition_6) : FrameFinitePlaceCondition_2 := by
  intro F K _ _ _ _ _ _ C j hcongInProof_4 X l μ q v hg ⟨t, ht⟩ hvImpl q0 q1Impl hq hM
  let _ : Algebra C.field K := j.toAlgebra
  let _ : Algebra F K := ((algebraMap AlgebraicClosureCarrier K).comp (algebraMap F AlgebraicClosureCarrier)).toAlgebra
  have _ : IsScalarTower F C.field K := IsScalarTower.of_algebraMap_eq fun a => (hcongInProof_4.1 a).symm
  have _ : IsScalarTower F AlgebraicClosureCarrier K := IsScalarTower.of_algebraMap_eq fun a => rfl
  have hj : ∀ a, algebraMap C.field K a = j a := fun a => rfl
  let δ : Derivation F C.field K := (X.D.restrictScalars F).compAlgebraMap C.field
  have hδ : ∀ a, δ a = X.D (j a) := fun a => rfl
  have hOneIdentity_18 : δ t = 1 := by rw [hδ, ht, X.hD]
  have htrImpl : Transcendental F t := by
    intro halg
    have hint : IsIntegral F t := halg.isIntegral
    have hsep : (minpoly F t).Separable := (minpoly.irreducible hint).separable
    have h0 := congrArg δ (minpoly.aeval F t)
    rw [Derivation.map_aeval, map_zero, hOneIdentity_18] at h0
    have h1 : aeval t (derivative (minpoly F t)) = 0 := by
      have h2 : j (aeval t (derivative (minpoly F t))) = 0 := by
        rw [← hj, ← mul_one (algebraMap C.field K _), ← Algebra.smul_def]; exact h0
      exact (map_eq_zero_iff j j.injective).1 h2
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval F t) h1
  obtain ⟨d, hdt, hDBound, -⟩ := mvPolynomialField k F C t htrImpl
  have hXD : ∀ a, X.D (algebraMap C.field K a) = algebraMap C.field K (d a) := by
    intro a
    have h := congrArg δ.liftKaehlerDifferential (hDBound a)
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, hOneIdentity_18, Algebra.smul_def, mul_one] at h
    rw [hj, ← hδ]; exact h
  set O := (l.maximalIdeal.valuation F).valuationSubring with hO
  have hPowEqMapMul : ∀ a, a ∈ O ↔ l a ≤ 1 := by
    intro a
    rw [hO, Valuation.mem_valuationSubring_iff, ← FinitePlace.norm_embedding_eq,
      FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
      NNReal.coe_le_one, WithZeroMulInt.toNNReal_le_one_iff 
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  have hONeTop : O ≠ ⊤ := by
    intro hT
    obtain ⟨π, hπ⟩ := (l.maximalIdeal).valuation_exists_uniformizer F
    have hmem : π⁻¹ ∈ O := hT ▸ ValuationSubring.mem_top _
    rw [hO, Valuation.mem_valuationSubring_iff, map_inv₀, hπ] at hmem
    exact absurd hmem (by simp)
  have hd : d ≠ 0 := by
    intro h0; rw [h0, Derivation.zero_apply] at hdt; exact zero_ne_one hdt
  have := (closedCondition F O hONeTop).1
  obtain ⟨n, B, θ, hA, hN⟩ :=
    valuationConditionIff k (isDiscreteValuationRingHrestMap k closedCondition (closedCondition_6 k) (closedCondition_5 k) rootArithmetic (hrangeToAlgebra k)) hS hONeTop hd hM
  exact iffFinitePlaceValuationSubring closedCondition (hdiscConst k closedCondition) (evalEqUniv_2 k c).schemeInProof_3
    (closedCondition_10 closedCondition closedCondition_7 (closedCondition_3 k) closedCondition_12) F C.field (k.uniformMordellCountSharpEqRoot F C).1 K X d hcongInProof_4.2 ⟨t, ht⟩ hXD l O n B θ μ q v
    hONeTop hd hg hPowEqMapMul hvImpl q0 q1Impl hq hA hN

end Arithmetic.Parshin.SlopeInequality
