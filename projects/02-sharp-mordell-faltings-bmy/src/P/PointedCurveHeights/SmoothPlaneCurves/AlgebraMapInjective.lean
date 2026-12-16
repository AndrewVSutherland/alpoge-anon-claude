import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.RangeIffPresheaf
import P.PointedCurveHeights.SmoothPlaneCurves.ExceptionalDivisorEqComap
import P.PointedCurveHeights.SmoothPlaneCurves.AlgebraMapPowerSeries
import P.PointedCurveHeights.SmoothPlaneCurves.CrossProductIdentity

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves

private lemma mvPolynomialIdentity_27 {O S : Type} [CommRing O] [CommRing S] {P : SubfieldWittVectorCondition O} {n : ℕ}
    (h : P.IsHomogeneous n) (g : O →+* S) (c : S) (y : Fin 3 → S) :
    eval₂ g (fun k => c * y k) P = c ^ n * eval₂ g y P := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private lemma valueIdentity_44 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : SubfieldWittVectorCondition A) : valueImpl Δ (map f G) = f (valueImpl Δ G) := by
  simp only [valueImpl, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private lemma evalIdentity_457 {O E S : Type} [CommRing O] [CommRing E] [CommRing S] [Algebra E S]
    (f : O →+* E) (G : SubfieldWittVectorCondition O) (y : Fin 3 → S) (l : Fin 3) :
    evalLeUniv (map f G) y l = eval₂ ((algebraMap E S).comp f) y (pderiv l G) := by
  rw [evalLeUniv, pderiv_map, aeval_def, eval₂_map]

theorem algebraMapInjective_4 : ArithmeticCondition_437 := by
  intro hsq δ Δ hδ hΔ O E _ _ _ _ _ _ G x X ρ c i hG powerSeries_71 hx hB hc hW
  obtain ⟨hMvPolynomialEqDegree, hClosedBallMembership, hPowerSeries_16, -, hPowIdentity_9⟩ := hB
  set f := algebraMap O E with eNNReal_17
  have hf : Function.Injective f := IsFractionRing.injective O E
  set κ := HahnSeries.ofPowerSeries ℤ E with algebraMapIntermediateField_7
  have hκ : Function.Injective κ := HahnSeries.ofPowerSeries_injective
  set m : (PowerSeries O) →+* PowerSeries E := PowerSeries.map f with hMulEqUnits
  have hm : Function.Injective m := PowerSeries.map_injective f hf
  set ι : (PowerSeries O) →+* E⸨X⸩ := κ.comp m with powerSeries_65
  have hι : Function.Injective ι := hκ.comp hm
  set gBImpl : O →+* PowerSeries E := (algebraMap E (PowerSeries E)).comp f with powerSeriesAlgebraMap_3
  choose P hP using fun j => StepProofs.IsDomainIsDiscreteValuationRing.CrossApplyChooseOneRightTheory.hahnSeriesEqX (X j) (hClosedBallMembership j).2
  obtain ⟨r, hr⟩ := StepProofs.IsDomainIsDiscreteValuationRing.CrossApplyChooseOneRightTheory.hahnSeriesEqX ρ hPowerSeries_16
  have hP0 : ∀ j, PowerSeries.constantCoeff (P j) = x j := fun j => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← LaurentSeries.coeff_coe_powerSeries, hP]
    exact (hClosedBallMembership j).1
  have hr0 : PowerSeries.constantCoeff r = ρ.coeff 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← LaurentSeries.coeff_coe_powerSeries, hr]
    rfl
  have hPowerSeries_7 : ∀ (y : Fin 3 → PowerSeries E) (F : SubfieldWittVectorCondition O),
      κ (eval₂ gBImpl y F) = eval₂ ((algebraMap E E⸨X⸩).comp f) (fun j => κ (y j)) F := by
    intro y F
    rw [eval₂_comp_left]
    congr 1
  have polynomialInProof_119 : X = fun j => κ (P j) := funext fun j => (hP j).symm
  subst polynomialInProof_119
  have hPG : eval₂ gBImpl P G = 0 := by
    apply hκ
    rw [hPowerSeries_7, map_zero, ← hMvPolynomialEqDegree, aeval_def, eval₂_map]
  have hPowerSeriesIdentity_21 : ∀ l, (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) l =
      r * eval₂ gBImpl P (pderiv l G) := by
    intro l
    apply hκ
    have h1 := congrFun hPowIdentity_9 l
    have h2 := congrFun (StepProofs.IsDomainIsDiscreteValuationRing.CrossApplyChooseOneRightTheory.crossProductIdentity κ P fun k => PowerSeries.derivative (R := E) (P k)) l
    have h3 : (fun k => LaurentSeries.derivative E (κ (P k))) =
        ⇑κ ∘ fun k => PowerSeries.derivative (R := E) (P k) :=
      funext fun k => StepProofs.IsDomainIsDiscreteValuationRing.CrossApplyChooseOneRightTheory.laurentSeriesEqHahnSeries_2 (P k)
    rw [map_mul, hPowerSeries_7, hr, ← evalIdentity_457]
    rw [h2, ← h3]
    exact h1
  set c₀ := c.powerSeriesPart with wittVectorAlgebraMap_4
  have hcc : c = HahnSeries.single c.order 1 * κ c₀ :=
    (LaurentSeries.single_order_mul_powerSeriesPart c).symm
  have hPowerSeriesDistinct_2 : PowerSeries.constantCoeff c₀ ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff]
    simpa using HahnSeries.coeff_order_eq_zero.not.mpr hc
  have hZc : ∀ j (n : ℕ), ∃ a, f a = PowerSeries.coeff n (c₀ * P j) := by
    intro j n
    have h : (c * κ (P j)).coeff ((n : ℤ) + c.order) ∈ (f.range : Set E) := hW j _
    have hcXImpl : c * κ (P j) = HahnSeries.single c.order 1 * κ (c₀ * P j) := by
      rw [map_mul, ← mul_assoc, ← hcc]
    rw [hcXImpl, HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.coeff_coe_powerSeries] at h
    exact RingHom.mem_range.mp h
  choose z hz using hZc
  set Z : Fin 3 → (PowerSeries O) := fun j => PowerSeries.mk (z j) with powerSeries_62
  have realInProof_34 : ∀ j, m (Z j) = c₀ * P j := by
    intro j
    ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hz]
  obtain ⟨j0Impl, hj0⟩ := Function.ne_iff.mp hx
  have hZ0 : Z ≠ 0 := by
    intro hZImpl
    have h := congrArg PowerSeries.constantCoeff (realInProof_34 j0Impl)
    rw [hZImpl, Pi.zero_apply, map_zero, map_zero, map_mul, hP0] at h
    exact mul_ne_zero hPowerSeriesDistinct_2 hj0 h.symm
  obtain ⟨g, hg0, Y, hPowerSeries_22, hZY⟩ := StepProofs.IsDomainIsDiscreteValuationRing.ToGCDMonoidInductionOnPrimeTheory.dEqNatDegree Z hZ0
  have hY0Impl : Y ≠ 0 := by
    rintro rfl
    apply hZ0
    funext j
    simp [hZY j]
  set v := m g with gramSchmidtNormedInProof_2
  have hvImpl : v ≠ 0 := (map_ne_zero_iff m hm).mpr hg0
  set Ŷ : Fin 3 → PowerSeries E := fun j => m (Y j) with powerSeries_66
  have hSmulMemIdentity : (fun k => v * Ŷ k) = fun k => c₀ * P k :=
    funext fun k => by simp only [v, Ŷ, ← map_mul, ← hZY k, realInProof_34]
  have hEvalIdentity_45 : ∀ F : SubfieldWittVectorCondition O, m (eval Y (map (algebraMap O (PowerSeries O)) F)) = eval₂ gBImpl Ŷ F := by
    intro F
    rw [eval_map, eval₂_comp_left]
    congr 1
    ext a n
    simp [m, gBImpl, PowerSeries.coeff_C]
  have evalAlgebraMapInProof_5 : eval Y (map (algebraMap O (PowerSeries O)) G) = 0 := by
    apply hm
    rw [hEvalIdentity_45, map_zero]
    have h := mvPolynomialIdentity_27 hG gBImpl v Ŷ
    rw [hSmulMemIdentity, mvPolynomialIdentity_27 hG, hPG, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hvImpl)
  have hEvalIdentity_66 : ∀ l, v ^ (δ - 1) * eval₂ gBImpl Ŷ (pderiv l G) =
      c₀ ^ (δ - 1) * eval₂ gBImpl P (pderiv l G) := by
    intro l
    rw [← mvPolynomialIdentity_27 hG.pderiv, ← mvPolynomialIdentity_27 hG.pderiv, hSmulMemIdentity]
  have hPowerSeriesIdentity_23 : v ^ 2 • (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) =
      c₀ ^ 2 • (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) := by
    have h := congrArg (fun w : Fin 3 → PowerSeries E =>
      w ⨯₃ fun k => PowerSeries.derivative (R := E) (w k)) hSmulMemIdentity
    rw [StepProofs.IsDomainIsDiscreteValuationRing.CrossApplyChooseOneRightTheory.mulEqPow_35, StepProofs.IsDomainIsDiscreteValuationRing.CrossApplyChooseOneRightTheory.mulEqPow_35] at h
    exact h
  set τ := P i ^ (δ - 3) * r with detInProof_25
  have hkeyImpl : ∀ l, τ * eval₂ gBImpl Ŷ (pderiv l G) =
      Ŷ i ^ (δ - 3) * (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) l := by
    intro l
    obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
    have e1 := hEvalIdentity_66 l
    have e2 := hPowerSeriesIdentity_21 l
    have e3Impl := congrFun hPowerSeriesIdentity_23 l
    have e4 : v * Ŷ i = c₀ * P i := congrFun hSmulMemIdentity i
    have hPowIdentity_645 : (v * Ŷ i) ^ k = (c₀ * P i) ^ k := by rw [e4]
    simp only [Pi.smul_apply, smul_eq_mul, show k + 3 - 1 = k + 2 by omega] at e1 e3Impl
    simp only [τ, show k + 3 - 3 = k by omega]
    apply mul_left_cancel₀ (pow_ne_zero (k + 2) hvImpl)
    linear_combination (P i ^ k * r) * e1 - (v ^ k * Ŷ i ^ k) * e3Impl -
      (c₀ ^ 2 * (P ⨯₃ fun k => PowerSeries.derivative (R := E) (P k)) l) * hPowIdentity_645 -
      (P i ^ k * c₀ ^ (k + 2)) * e2
  set t := κ τ with adicAbvAddLeMax_2
  have hEvalIdentity_52 : ∀ l, m (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      eval₂ gBImpl Ŷ (pderiv l G) := by
    intro l
    rw [pderiv_map, hEvalIdentity_45]
  have hPowerSeriesIdentity_20 : ∀ l, m ((Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l) =
      (Ŷ ⨯₃ fun k => PowerSeries.derivative (R := E) (Ŷ k)) l := by
    intro l
    have h := congrFun (StepProofs.IsDomainIsDiscreteValuationRing.CrossApplyChooseOneRightTheory.crossProductIdentity m Y fun k => PowerSeries.derivative (R := O) (Y k)) l
    have hd : (⇑m ∘ fun k => PowerSeries.derivative (R := O) (Y k)) =
        fun k => PowerSeries.derivative (R := E) (Ŷ k) :=
      funext fun k => (StepProofs.IsDomainIsDiscreteValuationRing.CrossApplyChooseOneRightTheory.laurentSeriesIdentity_2 f (Y k)).symm
    rw [hd] at h
    exact h
  have ht : ∀ l, t * ι (eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G))) =
      ι (Y i ^ (δ - 3) * (Y ⨯₃ fun k => PowerSeries.derivative (R := O) (Y k)) l) := by
    intro l
    show κ τ * κ (m _) = κ (m _)
    rw [hEvalIdentity_52, ← map_mul, hkeyImpl, map_mul m, map_pow m, hPowerSeriesIdentity_20]
  obtain ⟨l, hl⟩ : ∃ l, eval₂ f x (pderiv l G) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    set mvPolynomialEval_46 : O →+* AlgebraicClosure E := (algebraMap E (AlgebraicClosure E)).comp f
    have algebraMapCoordBlowupChartRing : Function.Injective mvPolynomialEval_46 := (algebraMap E (AlgebraicClosure E)).injective.comp hf
    have hvalImpl : valueImpl Δ (map mvPolynomialEval_46 G) ≠ 0 := by
      rw [valueIdentity_44]
      exact (map_ne_zero_iff mvPolynomialEval_46 algebraMapCoordBlowupChartRing).mpr powerSeries_71
    apply hvalImpl
    refine (hΔ.2.2 (AlgebraicClosure E) (map mvPolynomialEval_46 G) (hG.map mvPolynomialEval_46)).mpr
      ⟨fun j => algebraMap E (AlgebraicClosure E) (x j), ?_, ?_⟩
    · intro h0
      apply hx
      funext j
      exact (algebraMap E (AlgebraicClosure E)).injective (by simpa using congrFun h0 j)
    · funext l
      have h := congrArg (algebraMap E (AlgebraicClosure E)) (hcon l)
      rw [map_zero, eval₂_comp_left] at h
      rw [evalIdentity_457, Algebra.algebraMap_self, RingHom.id_comp]
      exact h
  have evalPderiv_4 : ∃ l, eval Y (pderiv l (map (algebraMap O (PowerSeries O)) G)) ≠ 0 := by
    refine ⟨l, fun h0 => hl ?_⟩
    have h1 := congrArg PowerSeries.constantCoeff (hEvalIdentity_66 l)
    have h2 : PowerSeries.constantCoeff (eval₂ gBImpl P (pderiv l G)) = eval₂ f x (pderiv l G) := by
      rw [eval₂_comp_left]
      have hx' : (⇑PowerSeries.constantCoeff ∘ P) = x := funext hP0
      rw [hx']
      congr 1
    rw [← hEvalIdentity_52, h0, map_zero, mul_zero, map_zero, map_mul, map_pow, h2] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hPowerSeriesDistinct_2)
  have hsq2 := fun j => StepProofs.IsDomainIsDiscreteValuationRing.MemPowersIffInvSelfTheory.exceptionalDivisorEqComap hsq hδ hΔ ι (hG.map (algebraMap O (PowerSeries O))) evalAlgebraMapInProof_5 (t := t)
    (fun k => ⟨_, (ht k).symm⟩) j
  have hIsUniformInducingValIdentity : valueImpl Δ (map (algebraMap O (PowerSeries O)) G) =
      algebraMap O (PowerSeries O) (valueImpl Δ G) := valueIdentity_44 _ _ _
  have hsqrImpl : t ^ 2 * ι (valueImpl Δ (map (algebraMap O (PowerSeries O)) G)) ∈ ι.range :=
    StepProofs.IsDomainIsDiscreteValuationRing.ToGCDMonoidInductionOnPrimeTheory.rangeIffPresheaf ι hι hPowerSeries_22 hY0Impl fun j => (hsq2 j).1
  have hlinImpl : t * ι (valueImpl Δ (map (algebraMap O (PowerSeries O)) G)) ∈ ι.range :=
    StepProofs.IsDomainIsDiscreteValuationRing.ToGCDMonoidInductionOnPrimeTheory.rangeIffPresheaf ι hι hPowerSeries_22 hY0Impl fun j => (hsq2 j).2
  have hconst : ∀ b : PowerSeries E, κ b ∈ ι.range → PowerSeries.constantCoeff b ∈ f.range := by
    rintro b ⟨q, hq⟩
    have hb : m q = b := hκ hq
    refine ⟨PowerSeries.constantCoeff q, ?_⟩
    rw [← hb, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map]
  have inlInProof_57 : PowerSeries.constantCoeff τ = x i ^ (δ - 3) * ρ.coeff 0 := by
    simp [τ, hP0, hr0]
  have hAlgebraMapEqPowerSeries : ∀ a : O, ι (algebraMap O (PowerSeries O) a) = κ (PowerSeries.C (f a)) := by
    intro a
    show κ (m _) = _
    congr 1
    ext n
    simp [m, PowerSeries.coeff_C]
  refine ⟨?_, fun isLocalRingResidue_6 => ?_⟩
  · have h := hconst (τ ^ 2 * PowerSeries.C (f (valueImpl Δ G)))
      (by rw [map_mul, map_pow, ← hAlgebraMapEqPowerSeries, ← hIsUniformInducingValIdentity]; exact hsqrImpl)
    simpa [inlInProof_57] using h
  · have h := StepProofs.IsDomainIsDiscreteValuationRing.PowDvdOfDvdMulRightOfNotIsUnitTheory.algebraMapPowerSeries ι hι hG isLocalRingResidue_6 hPowerSeries_22 evalAlgebraMapInProof_5 evalPderiv_4 i ht powerSeries_71 (by rw [← hIsUniformInducingValIdentity]; exact hlinImpl)
    have h' := hconst τ h
    rwa [inlInProof_57] at h'

end Arithmetic.MilnorWood.PlaneCurves
