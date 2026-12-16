import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace closedCondition

theorem oMembership_11 {F : Type} [Field F] [NumberField F] (O : ValuationSubring F) (x : 𝓞 F) :
    (x : F) ∈ O := by
  have h : IsIntegral O (x : F) := (RingOfIntegers.isIntegral_coe x).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hy]
  exact y.2

def toidealMvPowerSeries {F : Type} [Field F] [NumberField F] (O : ValuationSubring F) : 𝓞 F →+* O where
  toFun x := ⟨x, oMembership_11 O x⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem detDistinct {F : Type} [Field F] [NumberField F] (O : ValuationSubring F) (s : 𝓞 F)
    (hs : toidealMvPowerSeries O s ∉ IsLocalRing.maximalIdeal O) : (s : F)⁻¹ ∈ O := by
  have hu : IsUnit (toidealMvPowerSeries O s) := by
    by_contra h
    exact hs ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h))
  obtain ⟨u, hu⟩ := hu
  have h1 : (s : F) * (((u⁻¹ : Oˣ) : O) : F) = 1 := by
    have h2 := congrArg (fun z : O => (z : F)) u.mul_inv
    simp only [hu] at h2
    simpa [toidealMvPowerSeries] using h2
  rw [inv_eq_of_mul_eq_one_right h1]
  exact ((u⁻¹ : Oˣ) : O).2

open IsDedekindDomain in
theorem rangeEqIdeal (F : Type) [Field F] [NumberField F] (O : ValuationSubring F) (hO : O ≠ ⊤) :
    IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O) := by
  have hpb : (IsLocalRing.maximalIdeal O).comap (toidealMvPowerSeries O) ≠ ⊥ := by
    intro hbot
    apply hO
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
    have hb' : toidealMvPowerSeries O b ∉ IsLocalRing.maximalIdeal O := by
      intro h
      have hmem : b ∈ (IsLocalRing.maximalIdeal O).comap (toidealMvPowerSeries O) := h
      rw [hbot, Ideal.mem_bot] at hmem
      exact nonZeroDivisors.ne_zero hb hmem
    rw [div_eq_mul_inv]
    exact O.mul_mem _ _ (oMembership_11 O a) (detDistinct O b hb')
  let v : HeightOneSpectrum (𝓞 F) :=
    ⟨(IsLocalRing.maximalIdeal O).comap (toidealMvPowerSeries O), inferInstance, hpb⟩
  have hle : HeightOneSpectrum.valuationSubringAtPrime F v ≤ O := by
    rintro x ⟨a, s, hs, rfl⟩
    exact O.mul_mem _ _ (oMembership_11 O a) (detDistinct O s hs)
  have hEqImpl := ValuationSubring.eq_of_le_of_ne_top _ hle hO
  have key : IsDiscreteValuationRing (HeightOneSpectrum.valuationSubringAtPrime F v) ∧
      Finite (IsLocalRing.ResidueField (HeightOneSpectrum.valuationSubringAtPrime F v)) := by
    have := v.isMaximal
    have : IsLocalization.AtPrime (HeightOneSpectrum.valuationSubringAtPrime F v) v.asIdeal :=
      Localization.subalgebra.isLocalization_ofField F v.asIdeal.primeCompl _
    refine ⟨IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 F) v.ne_bot _, ?_⟩
    exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal _).toEquiv
  rw [← hEqImpl]
  exact key

end closedCondition

theorem closedCondition : ClosedCondition_7 := by
  intro F _ _ O hO
  exact closedCondition.rangeEqIdeal F O hO

end Arithmetic.Parshin.Scheme
