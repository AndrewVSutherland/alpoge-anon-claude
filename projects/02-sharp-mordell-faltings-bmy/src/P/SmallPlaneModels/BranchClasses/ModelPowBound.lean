module
public import P.SmallPlaneModels.BranchClasses.SMemEval
public import P.SmallPlaneModels.BranchClasses.ExistsDifferentiableOnEval
public import P.SmallPlaneModels.BranchClasses.SizeLePow
public import P.SmallPlaneModels.BranchClasses.BranchCore
import all P.SmallPlaneModels.BranchClasses.BranchCore

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : ProjectiveVarietiesCondition_2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {s : BasisBranchData}
include hG

private theorem UnivSupCondition_2.mvPolynomialIdentity (h : UnivSupCondition_2 ν (G^[i + 2] b) π ρ) {u v : R} (hu : ν.size u ≤ G^[i] b)
    (hvImpl : ν.size v ≤ G^[i] b) (H : ρ u * ρ v = 1) : π u * π v = 1 := by
  have hk := h.eq hG (i := i + 1) (ν.mulLeMax hG hu hvImpl) (ν.logBound_2 hG) (by rw [map_mul, map_one]; exact H)
  rwa [map_mul, map_one] at hk

theorem UnivSupCondition_2.modelPowBound (h : UnivSupCondition_2 ν (G^[i + 60] b) π ρ) (hs : s.SizePolyCentreClassesData (G^[i] b)) {t : CoreBranchComputableGtBranchData s R}
    (ht : t.SizePolyCentreClassesData ν (G^[i] b)) (H : (t.toFunAdditive ρ).LeadingDenominatorCondition) : (t.toFunAdditive π).LeadingDenominatorCondition := by
  have hp := hs.model.powBoundInProof_39 hG
  have hp2 : s.σ.irredInProof ^ 2 ≤ G^[i + 4] b := by
    rw [pow_two]
    exact hG.mulLeMax hp hp
  refine ⟨h.sMemEval hG hs.model ht.core H.core,
    (h.transitionMapImpl hG (i := i + 40) (by omega)).existsDifferentiableOnEval hG hs.model hs.branch ht.core ht.branch H.branch, fun k => ?_,
    (h.transitionMapImpl hG (by omega)).mvPolynomialIdentity hG ht.U ht.hSizeLeN H.hMulEqOne, (h.transitionMapImpl hG (by omega)).mvPolynomialIdentity hG ht.q ht.computableGt_4 H.hComputableGtEqOne,
    fun η => (h.transitionMapImpl hG (i := i + 3) (by omega)).unfoldPolynomial hG (ht.hSizeLeN_5 η) (ht.denom η) (H.nonzero η),
    fun η => ?_⟩
  · have hd : k.1 * s.σ.irredInProof ^ 2 ≤ G^[i + 6] b :=
      hG.mulLeMax (hG.up (finsuppBound hG hs.model.genusImpl k) (by omega)) (hG.up hp2 (by omega))
    exact (h.transitionMapImpl hG (i := i + 6 + 30) (by omega)).algebraicIndependentGtAlgebraMap hG (hs.model.mono (hG.powLeSize (by omega) le_rfl))
      (fun l => hG.up (ht.core l) (by omega)) hd (fun a q => hG.up (ht.left k a q) (by omega)) (H.independent k)
  · have hm := DepTauCardDepData.monicInProof t.core (s.opensInProof_2 η)
    have hP : ν.finsuppEqAdd.size (t.kerEqIdeal (s.opensInProof_2 η)) ≤ G^[i + 19] b := hG.up (ht.sizeLePow_8 hG hs _) (by omega)
    have hE : ν.finsuppEqAdd.size (t.polynomialMvPolynomial_7 η * (derivative (t.kerEqIdeal (s.opensInProof_2 η)) ^ s.σ.irredInProof *
        C (derivative (t.mvPolynomialZMod η))) - C (C (t.finrankExp_2 η)) * t.inlDerivative η * C ((t.denom η).comp (t.toAffinePoint_8 η))) ≤
        G^[i + 19] b := by
      have hD := ν.starRingEndEqPadicAlgCl.sizeLePow_3 hG (ht.sizeLePow_8 hG hs (s.opensInProof_2 η))
      have hL := ν.starRingEndEqPadicAlgCl.sizeLePow_2 hG (ν.sizeLePow_3 hG (ht.sizeLePow_41 hG hs η))
      have hK := ν.starRingEndEqPadicAlgCl.sizeLePow_2 hG (ν.sizeLePow_5 hG (hG.up (ht.denom η) (by omega)) (ht.sizeLePow_20 hG hs η))
      have hR := ν.starRingEndEqPadicAlgCl.sizeLePow_2 hG (ν.sizeLePow_2 hG (ht.sizeLePow_39 hG η))
      refine ν.finsuppEqAdd.coordLeWithZero hG (hG.up (ν.finsuppEqAdd.mulLeMax hG (hG.up (ht.polynomialMvPolynomial_7 η) (by omega))
        (ν.finsuppEqAdd.mulLeMax hG (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG hD (hG.up hp (by omega))) (hG.up hL (by omega)))) (by omega))
        (ν.finsuppEqAdd.mulLeMax hG (ν.finsuppEqAdd.mulLeMax hG (hG.up hR (by omega)) (ht.sizeLePow_32 hG hs η)) (hG.up hK (by omega)))
    have hc := H.polynomialMvPolynomial_7 η
    rw [← CoreBranchComputableGtBranchData.derivativeIdentity_13, CoreBranchComputableGtBranchData.mapRingHomIdentity] at hc
    have hd := (h.transitionMapImpl hG (i := i + 19 + 10) (by omega)).mapRingHomDivisibility hG hm hP hE hc
    rwa [CoreBranchComputableGtBranchData.derivativeIdentity_13, ← CoreBranchComputableGtBranchData.mapRingHomIdentity] at hd

end Arithmetic.CurveReduction
