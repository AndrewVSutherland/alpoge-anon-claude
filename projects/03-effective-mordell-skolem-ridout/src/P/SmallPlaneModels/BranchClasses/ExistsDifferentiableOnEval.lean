module
public import P.SmallPlaneModels.BranchClasses.SizeLePow2
public import P.SmallPlaneModels.BranchClasses.TransitionMap
public import P.SmallPlaneModels.BranchClasses.ForallIrred

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : ProjectiveVarietiesCondition_2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {σ : DepTauCardDepData}

private theorem mapRingHomIdentity_31 {S : Type} [CommRing S] (f : R →+* S) (x : σ.EqnNumUnitIrredCases → R) (t : σ.mvPowerSeries_2) :
    DepTauCardDepData.chartSize_2 (fun l => f (x l)) t %ₘ DepTauCardDepData.polynomialMvPolynomial_12 (fun l => f (x l)) =
      (DepTauCardDepData.chartSize_2 x t %ₘ DepTauCardDepData.polynomialMvPolynomial_12 x).map (mapRingHom f) := by
  simp only [DepTauCardDepData.chartSize_2, DepTauCardDepData.polynomialMvPolynomial_12]
  rw [DepTauCardDepData.mapRingHomIdentity_6, DepTauCardDepData.mapRingHomIdentity_4, map_modByMonic _ (DepTauCardDepData.monicInProof x _)]

include hG

theorem UnivSupCondition_2.algebraicIndependentGtAlgebraMap (h : UnivSupCondition_2 ν (G^[i + 30] b) π ρ) (hσ : σ.SizePolyCentreClassesData (G^[i] b)) {x : σ.EqnNumUnitIrredCases → R}
    (hx : ∀ l, ν.size (x l) ≤ G^[i] b) {α : Type} [DecidableEq α] {d : ℕ} (hd : d ≤ G^[i] b) {e : α → σ.mvPowerSeries_2}
    {L : α → ArithmeticCarrier_4 d → R} (hL : ∀ a q, ν.size (L a q) ≤ G^[i] b)
    (H : DepTauCardDepData.LinearIndependentAdjoinCondition (fun l => ρ (x l)) e fun a q => ρ (L a q)) :
    DepTauCardDepData.LinearIndependentAdjoinCondition (fun l => π (x l)) e fun a q => π (L a q) := by
  have hvImpl : ∀ a, ν.finsuppEqAdd.size (DepTauCardDepData.chartSize_2 x (e a) %ₘ DepTauCardDepData.polynomialMvPolynomial_12 x) ≤ G^[i + 18] b := fun a =>
    ν.starRingEndEqPadicAlgCl.sizeLePow_7 hG (hσ.sizeLePow_9 hG hx _ _) (hσ.sizeLePow_8 hG hx _)
  have H' := (h.transitionMapImpl hG (i := i + 18 + 6) (by omega)).mapRingHomGt_2 hG (hG.up hd (by omega))
    (fun a q => hG.up (hL a q) (by omega)) hvImpl (by simpa only [DepTauCardDepData.LinearIndependentAdjoinCondition, mapRingHomIdentity_31] using H)
  simpa only [DepTauCardDepData.LinearIndependentAdjoinCondition, mapRingHomIdentity_31] using H'

theorem UnivSupCondition_2.existsDifferentiableOnEval (h : UnivSupCondition_2 ν (G^[i + 40] b) π ρ) (hσ : σ.SizePolyCentreClassesData (G^[i] b)) {β : DPosEtaTopIrredData σ}
    (hβ : β.SizePolyCentreClassesData (G^[i] b)) {x : σ.EqnNumUnitIrredCases → R} (hx : ∀ l, ν.size (x l) ≤ G^[i] b) {y : β.CoeffValueInverseIrredCases → R}
    (hy : ∀ l, ν.size (y l) ≤ G^[i] b) (H : DPosEtaTopIrredData.AnalyticOnNhdSubfieldCondition (fun l => ρ (y l)) fun l => ρ (x l)) :
    DPosEtaTopIrredData.AnalyticOnNhdSubfieldCondition (fun l => π (y l)) fun l => π (x l) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := H
  have hm := DepTauCardDepData.monicInProof x σ.chartSize
  have hP : ν.finsuppEqAdd.size (DepTauCardDepData.polynomialMvPolynomial_12 x) ≤ G^[i + 10] b := hσ.sizeLePow_8 hG hx _
  have hN : ∀ t, ν.finsuppEqAdd.size (DepTauCardDepData.chartSize_2 x t) ≤ G^[i + 10] b := hσ.sizeLePow_9 hG hx _
  have hp := hβ.sizeLePow_26 hG hy
  have hF : ∀ k, ν.finsuppEqAdd.size (C (DPosEtaTopIrredData.monomialCoeff y - C (DPosEtaTopIrredData.valueInProof y k))) ≤ G^[i + 6] b :=
    fun k => ν.starRingEndEqPadicAlgCl.sizeLePow_2 hG (ν.starRingEndEqPadicAlgCl.coordLeWithZero hG hp (ν.sizeLePow_2 hG (hG.up (hy _) (by omega))))
  have hr : (Finset.univ : Finset (Fin β.r)).card ≤ G^[i + 6] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up hβ.values (by omega)
  have hde : β.d ≤ G^[i + 3] b := hG.up hβ.degree (by omega)
  have hpd : σ.irredInProof * β.d ≤ G^[i + 4] b := hG.mulLeMax (hσ.powBoundInProof_39 hG) hde
  refine ⟨⟨?_, fun k e => ?_, fun k => ?_⟩, fun k l existsDenCast => ?_⟩
  · have hE : ν.finsuppEqAdd.size ((∏ k, C (DPosEtaTopIrredData.monomialCoeff y - C (DPosEtaTopIrredData.valueInProof y k))) *
        DepTauCardDepData.chartSize_2 x (σ.s σ.chartSize 0) ^ β.m - DepTauCardDepData.chartSize_2 x β.eta *
        (C (derivative (DPosEtaTopIrredData.monomialCoeff y)) * derivative (DepTauCardDepData.polynomialMvPolynomial_12 x) ^ σ.irredInProof)) ≤
        G^[i + 18] b := by
      refine ν.finsuppEqAdd.coordLeWithZero hG (hG.up (ν.finsuppEqAdd.mulLeMax hG (hG.up (ν.finsuppEqAdd.logLeCard hG hr fun k _ => hF k) (by omega))
        (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (hN _) (hG.up hβ.eta (by omega)))) (by omega)) (ν.finsuppEqAdd.mulLeMax hG
        (hG.up (hN _) (by omega)) (ν.finsuppEqAdd.mulLeMax hG (hG.up (ν.starRingEndEqPadicAlgCl.sizeLePow_2 hG (ν.sizeLePow_3 hG hp)) (by omega))
        (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (ν.starRingEndEqPadicAlgCl.sizeLePow_3 hG hP) (hG.up (hσ.powBoundInProof_39 hG) (by omega)))))
    have hd := (h.transitionMapImpl hG (i := i + 18 + 10) (by omega)).mapRingHomDivisibility hG hm (hG.up hP (by omega)) hE
      (by simpa only [DepTauCardDepData.polynomialMvPolynomial_12, DepTauCardDepData.chartSize_2, DepTauCardDepData.mapRingHomIdentity_4, DepTauCardDepData.mapRingHomIdentity_6,
        DPosEtaTopIrredData.polynomialMapAddGt, DPosEtaTopIrredData.valueInProof, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h1)
    simpa only [DepTauCardDepData.polynomialMvPolynomial_12, DepTauCardDepData.chartSize_2, DepTauCardDepData.mapRingHomIdentity_4, DepTauCardDepData.mapRingHomIdentity_6,
        DPosEtaTopIrredData.polynomialMapAddGt, DPosEtaTopIrredData.valueInProof, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have he : e.val + 1 ≤ G^[i + 4] b := by have := e.isLt; omega
    have hE : ν.finsuppEqAdd.size (C (DPosEtaTopIrredData.monomialCoeff y - C (DPosEtaTopIrredData.valueInProof y k)) *
        DepTauCardDepData.chartSize_2 x (β.bot k e) - DepTauCardDepData.chartSize_2 x (β.top k e) * DepTauCardDepData.chartSize_2 x β.eta ^ (e.val + 1)) ≤
        G^[i + 13] b := by
      refine ν.finsuppEqAdd.coordLeWithZero hG (hG.up (ν.finsuppEqAdd.mulLeMax hG (hG.up (hF k) (by omega)) (hN _)) (by omega))
        (ν.finsuppEqAdd.mulLeMax hG (hG.up (hN _) (by omega)) (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (hN _) (hG.up he (by omega))))
    have hd := (h.transitionMapImpl hG (i := i + 13 + 10) (by omega)).mapRingHomDivisibility hG hm (hG.up hP (by omega)) hE
      (by simpa only [DepTauCardDepData.polynomialMvPolynomial_12, DepTauCardDepData.chartSize_2, DepTauCardDepData.mapRingHomIdentity_4, DepTauCardDepData.mapRingHomIdentity_6,
        DPosEtaTopIrredData.polynomialMapAddGt, DPosEtaTopIrredData.valueInProof,    Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h2 k e)
    simpa only [DepTauCardDepData.polynomialMvPolynomial_12, DepTauCardDepData.chartSize_2, DepTauCardDepData.mapRingHomIdentity_4, DepTauCardDepData.mapRingHomIdentity_6,
        DPosEtaTopIrredData.polynomialMapAddGt, DPosEtaTopIrredData.valueInProof,    Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have hc : (Finset.univ : Finset (Fin (σ.irredInProof * β.d))).card ≤ G^[i + 12] b := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hG.up hpd (by omega)
    have hE : ν.finsuppEqAdd.size (DepTauCardDepData.chartSize_2 x (σ.s σ.chartSize 0) ^ β.M -
        (C (DPosEtaTopIrredData.monomialCoeff y - C (DPosEtaTopIrredData.valueInProof y k)) * DepTauCardDepData.chartSize_2 x (β.finiteIndexInProof_3 k) +
          ∑ e, DepTauCardDepData.chartSize_2 x (β.irredInProof_4 k e) * (DepTauCardDepData.chartSize_2 x (β.top k e) * DepTauCardDepData.chartSize_2 x (β.bot k e)))) ≤
        G^[i + 15] b := by
      refine ν.finsuppEqAdd.coordLeWithZero hG (hG.up (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (hN _) (hG.up hβ.normIdentity_2 (by omega))) (by omega))
        (ν.finsuppEqAdd.add_memInProof hG (hG.up (ν.finsuppEqAdd.mulLeMax hG (hG.up (hF k) (by omega)) (hN _)) (by omega))
        (ν.finsuppEqAdd.infinitePlaceLeLogHeight hG hc fun e _ => ν.finsuppEqAdd.mulLeMax hG (hG.up (hN _) (by omega))
          (ν.finsuppEqAdd.mulLeMax hG (hN _) (hN _))))
    have hd := (h.transitionMapImpl hG (i := i + 15 + 10) (by omega)).mapRingHomDivisibility hG hm (hG.up hP (by omega)) hE
      (by simpa only [DepTauCardDepData.polynomialMvPolynomial_12, DepTauCardDepData.chartSize_2, DepTauCardDepData.mapRingHomIdentity_4, DepTauCardDepData.mapRingHomIdentity_6,
        DPosEtaTopIrredData.polynomialMapAddGt, DPosEtaTopIrredData.valueInProof, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h3 k)
    simpa only [DepTauCardDepData.polynomialMvPolynomial_12, DepTauCardDepData.chartSize_2, DepTauCardDepData.mapRingHomIdentity_4, DepTauCardDepData.mapRingHomIdentity_6,
        DPosEtaTopIrredData.polynomialMapAddGt, DPosEtaTopIrredData.valueInProof, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have hz : ν.size ((y (.value k) - y (.value l)) * y (.inverse k l)) ≤ G^[i + 2] b :=
      ν.mulLeMax hG (ν.coordLeWithZero hG (hy _) (hy _)) (hG.up (hy _) (by omega))
    have hk := (h.transitionMapImpl hG (i := i + 2 + 1) (by omega)).eq hG hz (ν.logBound_2 hG)
      (by rw [map_mul, map_sub, map_one]; exact h4 k l existsDenCast)
    rw [map_mul, map_sub, map_one] at hk
    exact hk

end Arithmetic.CurveReduction
