import P.ArithmeticMiyaokaYau.ResidueFieldModels.FrameFinitePlaceCondition

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

open Polynomial in
theorem fieldToAlgebraMap : CMFieldPropertiesCentreSmoothCurve → UnitIsUnitPosEuclideanDomainData → NumberFieldSmoothCurveCondition_11 → NumberFieldSmoothCurveCondition_40 → FinitePlaceValuationSubringCondition_2 → FrameFinitePlaceCondition := by
  intro interCondition_5 hDi schemeInProof_21 pderivInProof_11 hCA F K _ _ _ _ _ _ C j hcongInProof_4 n P X l ν hg toSInProof hx fieldInProof_16
  obtain ⟨t, ht⟩ := (toSInProof X.x).1 hx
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
  obtain ⟨d, hdt, hDBound, -⟩ := schemeInProof_21 F C t htrImpl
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
  have := (hDi F O hONeTop).1
  obtain ⟨n', B, θ, ch, hA⟩ := pderivInProof_11 F C O ν d hONeTop hd fieldInProof_16
  have logHeightInProof_9 := (interCondition_5.uniformMordellCountSharpEqRoot F C).1
  exact hCA F C.field logHeightInProof_9 K X d hcongInProof_4.2 ⟨t, ht⟩ hXD n P l O n' B θ ch ν hONeTop hd hg hPowEqMapMul toSInProof hA

end Arithmetic.Parshin.Scheme
