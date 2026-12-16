module
public import P.SmallPlaneModels.BranchClasses.SizeLePow
public import P.SmallPlaneModels.BranchClasses.TransitionMap
public import P.SmallPlaneModels.BranchClasses.UnionLcInv

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

private theorem mulCommCoeffPowOfNatDegreeLe {T : Type} [CommRing T] {n : ℕ} {q : T[X]} (h : CoeffNatDegreeCondition n q) (e : ℕ) :
    CoeffNatDegreeCondition (n * e) (q ^ e) := by
  refine ⟨?_, ?_⟩
  · rw [mul_comm, coeff_pow_of_natDegree_le h.2, h.1, one_pow]
  · exact natDegree_pow_le.trans ((Nat.mul_le_mul_left e h.2).trans_eq (mul_comm e n))

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : ProjectiveVarietiesCondition_2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {s : BasisBranchData}
include hG

theorem UnivSupCondition_2.modelPowBound_2 (h : UnivSupCondition_2 ν (G^[i + 60] b) π ρ) (hs : s.SizePolyCentreClassesData (G^[i] b)) {u : CoreBranchComputableGtBranchData s R}
    (hu : u.SizePolyCentreClassesData ν (G^[i] b)) {P : ModelMvPolynomialDualIsHomogeneous R} (hP : P.SizePolyCentreClassesData ν (G^[i] b)) {c c' : s.σ.Γ} {e : ℕ}
    (he : e ≤ G^[i] b) (H : (P.toFunAdditive ρ).LeadingDenominatorCondition (u.toFunAdditive ρ) c c' e) :
    (P.toFunAdditive π).LeadingDenominatorCondition (u.toFunAdditive π) c c' e := by
  have hpd : s.σ.irredInProof ≤ G^[i + 3] b := hs.model.powBoundInProof_39 hG
  have hE (d : s.σ.Γ) : ν.finsuppEqAdd.size (u.kerEqIdeal d) ≤ G^[i + 10] b := hu.sizeLePow_8 hG hs d
  have hN (t : s.σ.mvPowerSeries_2) : ν.finsuppEqAdd.size (u.polynomialMvPolynomial_4 c t) ≤ G^[i + 10] b := hu.sizeLePow_9 hG hs c t
  have hnorm : ν.starRingEndEqPadicAlgCl.size P.lcInvCoeff ≤ G^[i + 2] b := hP.sizeLePow_13 hG
  have hm : (u.kerEqIdeal c).Monic := DepTauCardDepData.monicInProof u.core c
  have hEqImpl {T : Type} [CommRing T] (f : R →+* T) :
      (u.toFunAdditive f).kerEqIdeal = fun d => (u.kerEqIdeal d).map (mapRingHom f) :=
    funext (CoreBranchComputableGtBranchData.mapRingHomIdentity u f)
  have hLogBound_45 {T : Type} [CommRing T] (f : R →+* T) :
      (u.toFunAdditive f).polynomialMvPolynomial_4 c = fun t => (u.polynomialMvPolynomial_4 c t).map (mapRingHom f) :=
    funext (CoreBranchComputableGtBranchData.mapRingHomIdentity_5 u f c)
  have hD {x : R[X][Y]} (hx : ν.finsuppEqAdd.size x ≤ G^[i + 40] b)
      (hd : (u.kerEqIdeal c).map (mapRingHom ρ) ∣ x.map (mapRingHom ρ)) :
      (u.kerEqIdeal c).map (mapRingHom π) ∣ x.map (mapRingHom π) :=
    (h.transitionMapImpl hG (i := i + 50) (by omega)).mapRingHomDivisibility hG (i := i + 40) hm (hG.up (hE c) (by omega)) hx hd
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j => ?_, ?_, ?_, ?_⟩
  ·
    have hx : ν.finsuppEqAdd.size (u.polynomialMvPolynomial_4 c (s.σ.s c' 1) * P.den - u.polynomialMvPolynomial_4 c (s.σ.s c' 0) * P.num) ≤
        G^[i + 12] b :=
      ν.finsuppEqAdd.coordLeWithZero hG (ν.finsuppEqAdd.mulLeMax hG (hN _) (hG.up hP.den (by omega)))
        (ν.finsuppEqAdd.mulLeMax hG (hN _) (hG.up hP.num (by omega)))
    have h1 := H.fraction
    rw [hEqImpl, hLogBound_45] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive] using h1)
    rw [hEqImpl, hLogBound_45]
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive] using h2
  ·
    have h2 := (h.transitionMapImpl hG (i := i + 3) (by omega)).unfoldPolynomial hG hP.hSizeLeN_4 hP.poly
      (by simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive] using H.nonzero)
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive] using h2
  ·
    have hderImpl : ν.finsuppEqAdd.size (derivative (u.kerEqIdeal c)) ≤ G^[i + 14] b := ν.starRingEndEqPadicAlgCl.sizeLePow_3 hG (hE c)
    have hx : ν.finsuppEqAdd.size (derivative (u.kerEqIdeal c) ^ s.σ.irredInProof * P.hSizeLeN_2 - C P.n) ≤
        G^[i + 17] b :=
      ν.finsuppEqAdd.coordLeWithZero hG (ν.finsuppEqAdd.mulLeMax hG (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG hderImpl (hG.up hpd (by omega)))
        (hG.up hP.hSizeLeN_2 (by omega))) (ν.starRingEndEqPadicAlgCl.sizeLePow_2 hG (hG.up hP.poly (by omega)))
    have h1 := H.polar
    rw [hEqImpl] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, derivative_map] using h1)
    rw [hEqImpl]
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, derivative_map] using h2
  ·
    have hw : ν.finsuppEqAdd.size (arithmeticGt (u.kerEqIdeal c) P.den P.num) ≤ G^[i + 30] b :=
      ν.sizeLePow_15 hG (hE c) (hG.up hP.den (by omega)) (hG.up hP.num (by omega))
    have hp : ν.starRingEndEqPadicAlgCl.size (P.n * P.lcInvCoeff ^ e) ≤ G^[i + 4] b :=
      ν.starRingEndEqPadicAlgCl.mulLeMax hG (hG.up hP.poly (by omega)) (ν.starRingEndEqPadicAlgCl.derivIdealSheafIterate_pow_le hG hnorm (hG.up he (by omega)))
    have hx : ν.finsuppEqAdd.size (arithmeticGt (u.kerEqIdeal c) P.den P.num * P.hSizeLeN_3 -
        C (P.n * P.lcInvCoeff ^ e)) ≤ G^[i + 32] b :=
      ν.finsuppEqAdd.coordLeWithZero hG (ν.finsuppEqAdd.mulLeMax hG hw (hG.up hP.hSizeLeN_3 (by omega)))
        (ν.starRingEndEqPadicAlgCl.sizeLePow_2 hG (hG.up hp (by omega)))
    have h1 := H.wronskian
    rw [hEqImpl, ModelMvPolynomialDualIsHomogeneous.coeffMapCoeMapRingHomEq] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, mapRingHomIdentity_2] using h1)
    rw [hEqImpl, ModelMvPolynomialDualIsHomogeneous.coeffMapCoeMapRingHomEq]
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, mapRingHomIdentity_2] using h2
  ·
    have h2 := ((h.transitionMapImpl hG (i := i + 3) (by omega)).starRingEndEqPadicAlgCl hG (i := i + 2)).transitionMapMinpolyBound hG (i := i) hP.eqn
      (by simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive] using H.lcInvInProof)
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive] using h2
  ·
    have h2 := (h.transitionMapImpl hG (i := i + 2) (by omega)).minpolyBound hG (i := i + 1) (ν.starRingEndEqPadicAlgCl.aevalIdentityLeMax hG hP.eqn j)
      (by simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, coeff_map] using H.hCoeffLeMul j)
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, coeff_map] using h2
  ·
    have fMembership : ν.finsuppEqAdd.size (s.σ.derivativeInProof_3 u.kerEqIdeal (u.polynomialMvPolynomial_4 c) c') ≤ G^[i + 24] b :=
      (hs.model.mono (hG.powLeSize (by omega) le_rfl)).sizeLePow_25 hG hE hN c'
    have hx : ν.finsuppEqAdd.size (∑ j ∈ Finset.range (s.σ.irredInProof + 1), C (P.χ.coeff j) *
        (u.polynomialMvPolynomial_4 c (s.σ.s c' 0) * s.σ.derivativeInProof_3 u.kerEqIdeal (u.polynomialMvPolynomial_4 c) c') ^ j *
          u.polynomialMvPolynomial_4 c (s.σ.s c 0) ^ (s.σ.irredInProof * (s.σ.irredInProof - j))) ≤ G^[i + 29] b := by
      refine ν.finsuppEqAdd.infinitePlaceLeLogHeight hG (hG.rangeLePow_9 (hG.up (hG.succLeCastSucc hpd) (by omega))) fun j hj => ?_
      have hj' : j ≤ G^[i + 25] b := hG.up (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj) |>.trans hpd) (by omega)
      have hk : s.σ.irredInProof * (s.σ.irredInProof - j) ≤ G^[i + 10] b :=
        hG.up ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (hG.mulLeMax hpd hpd)) (by omega)
      have hC : ν.finsuppEqAdd.size (C (P.χ.coeff j)) ≤ G^[i + 26] b :=
        hG.up (ν.starRingEndEqPadicAlgCl.sizeLePow_2 hG (ν.starRingEndEqPadicAlgCl.aevalIdentityLeMax hG hP.eqn j)) (by omega)
      have hAevalEqPow := ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (ν.finsuppEqAdd.mulLeMax hG (hG.up (hN (s.σ.s c' 0)) (by omega)) fMembership) hj'
      have hValuationEqBy_12 := ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (hN (s.σ.s c 0)) hk
      exact ν.finsuppEqAdd.mulLeMax hG (ν.finsuppEqAdd.mulLeMax hG hC hAevalEqPow) (hG.up hValuationEqBy_12 (by omega))
    have h1 := H.eqn
    rw [hEqImpl, hLogBound_45] at h1
    have h2 := hD (hG.up hx (by omega))
      (by simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, Polynomial.map_sum, DepTauCardDepData.mapRingHomIdentity_3] using h1)
    rw [hEqImpl, hLogBound_45]
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, Polynomial.map_sum, DepTauCardDepData.mapRingHomIdentity_3] using h2
  ·
    have h1 := H.matrixDet_4
    rw [ModelMvPolynomialDualIsHomogeneous.coeffMapCoeMapRingHomEq] at h1
    rw [ModelMvPolynomialDualIsHomogeneous.coeffMapCoeMapRingHomEq]
    exact (h.transitionMapImpl hG (i := i + 4) (by omega)).transitionMapMinpolyBound hG (i := i + 2) hnorm h1
  ·
    have h1 := H.normIdentity_2
    have hmn := H.matrixDet_4
    rw [ModelMvPolynomialDualIsHomogeneous.coeffMapCoeMapRingHomEq] at h1 hmn
    have hn : s.σ.irredInProof * s.σ.irredInProof * e ≤ G^[i + 5] b :=
      hG.mulLeMax (hG.mulLeMax hpd hpd) (hG.up he (by omega))
    have hq : ν.starRingEndEqPadicAlgCl.size (P.lcInvCoeff ^ e) ≤ G^[i + 5] b :=
      hG.up (ν.starRingEndEqPadicAlgCl.derivIdealSheafIterate_pow_le hG hnorm (hG.up he (by omega))) (by omega)
    have hr : ν.starRingEndEqPadicAlgCl.size (1 - P.a * P.n) ≤ G^[i + 5] b :=
      hG.up (ν.starRingEndEqPadicAlgCl.coordLeWithZero hG (ν.starRingEndEqPadicAlgCl.logBound_2 hG) (ν.starRingEndEqPadicAlgCl.mulLeMax hG hP.inverse hP.poly)) (by omega)
    have h2 := (h.transitionMapImpl hG (i := i + 19) (by omega)).transitionMapHPDvd hG (i := i + 5)
      (by rw [Polynomial.map_pow]; exact mulCommCoeffPowOfNatDegreeLe hmn e) hn hq hr
      (by simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive] using h1)
    rw [ModelMvPolynomialDualIsHomogeneous.coeffMapCoeMapRingHomEq]
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive] using h2

end Arithmetic.CurveReduction
