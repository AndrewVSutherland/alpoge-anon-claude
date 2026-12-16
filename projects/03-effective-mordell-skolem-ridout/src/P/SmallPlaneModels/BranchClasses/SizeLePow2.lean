module
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.ChartEquations.SizeLePow

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R : Type} [CommRing R] {ν : ProjectiveVarietiesCondition_2 R} {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {σ : DepTauCardDepData}
include hG

namespace DepTauCardDepData.SizePolyCentreClassesData

section Point
variable (h : σ.SizePolyCentreClassesData (G^[i] b)) {x : σ.EqnNumUnitIrredCases → R} (hx : ∀ l, ν.size (x l) ≤ G^[i] b)
include h hx

theorem sizeLePow_8 (c : σ.Γ) : ν.finsuppEqAdd.size (DepTauCardDepData.kerEqIdeal x c) ≤ G^[i + 10] b :=
  hG.up (ν.sizeLePow_19 hG (h.powBoundInProof_39 hG) fun _ => hG.up (hx _) (by omega)) (by omega)

theorem sizeLePow_9 (c : σ.Γ) (t : σ.mvPowerSeries_2) : ν.finsuppEqAdd.size (DepTauCardDepData.polynomialMvPolynomial_4 x c t) ≤ G^[i + 10] b :=
  hG.up (ν.sizeLePow_43 hG (h.powBoundInProof_933 hG t) fun _ => hG.up (hx _) (by omega)) (by omega)

theorem sizeLePow_37 (c : σ.Γ) : ν.finsuppEqAdd.size (DepTauCardDepData.arithmeticGtUnit x c) ≤ G^[i + 10] b :=
  hG.up (ν.sizeLePow_43 hG (hG.add_memInProof (h.powBoundInProof_39 hG) (hG.subalgebraBound (i := i + 1) (by norm_num)))
    fun _ => hG.up (hx _) (by omega)) (by omega)

theorem sizeLePow_34 (k : Fin 2) (j : Fin 3) (k' : Fin 2) :
    ν.finsuppEqAdd.size (DepTauCardDepData.arithmeticGtCover x k j k') ≤ G^[i + 10] b :=
  hG.up (ν.sizeLePow_43 hG (hG.succLeCastSucc (hG.mulLeMax (hG.subalgebraBound (i := i + 1) (by norm_num)) (h.powBoundInProof_39 hG)))
    fun _ => hG.up (hx _) (by omega)) (by omega)

end Point

end DepTauCardDepData.SizePolyCentreClassesData

theorem DepTauCardDepData.sizeLePow_31 {N : σ.mvPowerSeries_2 → R[X][Y]} (hN : ∀ t, ν.finsuppEqAdd.size (N t) ≤ G^[i] b) (c : σ.Γ) {d : ℕ}
    (hd : d ≤ G^[i] b) {q : R[X][Y]} (hq : ν.finsuppEqAdd.size q ≤ G^[i] b) :
    ν.finsuppEqAdd.size (σ.irredInProof_2 N c d q) ≤ G^[i + 8] b :=
  ν.sizeLePow_30 hG hd hq (hN _) (hN _) (hN _)

theorem DepTauCardDepData.SizePolyCentreClassesData.sizeLePow_25 (h : σ.SizePolyCentreClassesData (G^[i] b)) {E : σ.Γ → R[X][Y]} {N : σ.mvPowerSeries_2 → R[X][Y]}
    (hE : ∀ c, ν.finsuppEqAdd.size (E c) ≤ G^[i] b) (hN : ∀ t, ν.finsuppEqAdd.size (N t) ≤ G^[i] b) (c : σ.Γ) :
    ν.finsuppEqAdd.size (σ.derivativeInProof_3 E N c) ≤ G^[i + 14] b :=
  hG.up (DepTauCardDepData.sizeLePow_31 (i := i + 4) hG (fun t => hG.up (hN t) (by omega)) c
    (hG.coordLeWithZero (hG.up (h.powBoundInProof_39 hG) (by omega))) (ν.starRingEndEqPadicAlgCl.sizeLePow_3 hG (hE c))) (by omega)

theorem DepTauCardDepData.sizeLePow_36 {E : σ.Γ → R[X][Y]} {N : σ.mvPowerSeries_2 → R[X][Y]}
    (hE : ∀ c, ν.finsuppEqAdd.size (E c) ≤ G^[i] b) (hN : ∀ t, ν.finsuppEqAdd.size (N t) ≤ G^[i] b) (c : σ.Γ) :
    ν.finsuppEqAdd.size (σ.arithmeticGtChartSize E N c) ≤ G^[i + 20] b :=
  ν.sizeLePow_15 hG (hE _) (hN _) (hN _)

theorem DPosEtaTopIrredData.SizePolyCentreClassesData.sizeLePow_26 {β : DPosEtaTopIrredData σ} (h : β.SizePolyCentreClassesData (G^[i] b)) {y : β.CoeffValueInverseIrredCases → R}
    (hy : ∀ l, ν.size (y l) ≤ G^[i] b) : ν.starRingEndEqPadicAlgCl.size (DPosEtaTopIrredData.monomialCoeff y) ≤ G^[i + 5] b := by
  unfold DPosEtaTopIrredData.monomialCoeff
  have hd : (Finset.univ : Finset (Fin β.d)).card ≤ G^[i + 1] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up h.degree (by omega)
  have hs := ν.starRingEndEqPadicAlgCl.infinitePlaceLeLogHeight hG hd fun j _ =>
    ν.sizeLePow_6 hG (hG.up (i := i) (j.isLt.le.trans h.degree) le_rfl) (hy (.coeff j))
  have hp := ν.starRingEndEqPadicAlgCl.derivIdealSheafIterate_pow_le hG (ν.sizeLePow_4 hG (i := i)) (hG.up h.degree (by omega))
  exact hG.up (ν.starRingEndEqPadicAlgCl.add_memInProof hG hp (hG.up hs (by omega))) (by omega)

end Arithmetic.CurveReduction
