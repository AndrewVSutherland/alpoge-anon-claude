module
public import P.SmallPlaneModels.BranchClasses.SizeLePow
public import P.SmallPlaneModels.ChartEquations.RangeCoeffLePow

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R : Type} [CommRing R] {ν : ProjectiveVarietiesCondition_2 R} {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {s : BasisBranchData} {ψ φ : Type}
include hG

theorem NumData.SizePolyCentreClassesData.matrixLePow_33 {t : NumData (BranchCarrierCarrier s.σ.g) s.branchInProof_2 R}
    (ht : t.SizePolyCentreClassesData ν (G^[i] b)) (hs : s.SizePolyCentreClassesData (G^[i] b)) : t.matrixInProof_74.encard ≤ (G^[i + 15] b : ℕ) := by
  have hκ : Nat.card (BranchCarrierCarrier s.σ.g) ≤ G^[i + 12] b := hG.up (cardLePow_12 hG hs.model.genusImpl) (by omega)
  have hχ : (⋃ c, rangeCoeff_4 (t.χ c)).encard ≤ (G^[i + 13] b : ℕ) :=
    hG.encardLeCard hκ fun c => hG.encardLePow_2 (ν.rangeCoeffLePow hG (ht.eqn c)) (by omega)
  have hτ : (⋃ γ, biUnionSupport (t.τ γ)).encard ≤ (G^[i + 13] b : ℕ) :=
    hG.encardLeCard (BasisBranchData.SizePolyCentreClassesData.powBoundInProof_443 hG hs) fun γ =>
      hG.encardLePow_2 (ν.encardLePow_3 hG (ht.trace γ)) (by omega)
  exact hG.encardLePow_2 (hG.encardLePow hχ hτ) (by omega)

theorem PadicValNatData.SizePolyCentreClassesData.encardLePow_6 {t : PadicValNatData s φ R} (ht : t.SizePolyCentreClassesData ν (G^[i] b))
    (hs : s.SizePolyCentreClassesData (G^[i] b)) (c : LinesBranchData s φ) (u : CoreBranchComputableGtBranchData s R) (f : φ) :
    (t.cardLeN c u f).encard ≤ (G^[i + 18] b : ℕ) := by
  have hL : Nat.card s.ArithmeticCarrierCarrier ≤ G^[i + 16] b := hG.up (BasisBranchData.SizePolyCentreClassesData.cardLePow_15 hG hs) (by omega)
  have hU : (⋃ η ∈ c.lines f, (t.table f η).matrixInProof_74).encard ≤ (G^[i + 17] b : ℕ) :=
    hG.encardLeCard_2 hL _ fun η =>
      hG.encardLePow_2 (NumData.SizePolyCentreClassesData.matrixLePow_33 hG (ht.table f η) hs) (by omega)
  exact hG.insertLePow _ hU

theorem ModelMvPolynomialDualIsHomogeneous.SizePolyCentreClassesData.encardLePow_6 {P : ModelMvPolynomialDualIsHomogeneous R} {u : CoreBranchComputableGtBranchData s R} (hP : P.SizePolyCentreClassesData ν (G^[i] b))
    (hu : u.SizePolyCentreClassesData ν (G^[i] b)) (hs : s.SizePolyCentreClassesData (G^[i] b)) (A : s.σ.Γ) {e : ℕ} (he : e ≤ G^[i] b) :
    (P.cardLeN u A e).encard ≤ (G^[i + 36] b : ℕ) := by
  have hE := CoreBranchComputableGtBranchData.SizePolyCentreClassesData.sizeLePow_8 hG hu hs A
  have hN := ν.starRingEndEqPadicAlgCl.derivIdealSheafIterate_pow_le hG (i := i + 2) (ModelMvPolynomialDualIsHomogeneous.SizePolyCentreClassesData.sizeLePow_13 hG hP) (hG.up he (by omega))
  have hB : Nat.card (BranchCarrier s.σ.g) ≤ G^[i + 23] b := hG.up (cardLePow_34 hG hs.model.genusImpl) (by omega)
  have hI : (⋃ k, rangeCoeff_4 (u.polynomialMvPolynomial_4 A (s.basis k) %ₘ u.kerEqIdeal A)).encard ≤ (G^[i + 24] b : ℕ) :=
    hG.encardLeCard hB fun k =>
      ν.rangeCoeffLePow hG (ν.starRingEndEqPadicAlgCl.sizeLePow_7 hG (CoreBranchComputableGtBranchData.SizePolyCentreClassesData.sizeLePow_9 hG hu hs A (s.basis k)) hE)
  have h₁ := ν.rangeCoeffLePow hG hE
  have h₂ := hG.encardLePow h₁ (hG.encardLePow_2 (ν.rangeCoeffLePow hG hP.num) (by omega))
  have h₃ := hG.encardLePow h₂ (hG.encardLePow_2 (ν.rangeCoeffLePow hG hP.den) (by omega))
  have h₄ := hG.encardLePow h₃ (hG.encardLePow_2 (ν.rangeCoeffLePow hG hP.hSizeLeN_2) (by omega))
  have h₅ := hG.encardLePow h₄ (hG.encardLePow_2 (ν.rangeCoeffLePow hG hP.hSizeLeN_3) (by omega))
  have h₆ := hG.encardLePow h₅ (hG.encardLePow_2 (ν.encardLePow_3 hG hP.poly) (by omega))
  have h₇ := hG.encardLePow h₆ (hG.encardLePow_2 (ν.encardLePow_3 hG hP.inverse) (by omega))
  have h₈ := hG.encardLePow h₇ (hG.encardLePow_2 (ν.encardLePow_3 hG hN) (by omega))
  have h₉ := hG.encardLePow (hG.encardLePow_2 h₈ (by omega)) hI
  exact hG.encardLePow_2 (hG.insertLePow _ h₉) (by omega)

theorem BaseClassesClassesData.SizePolyCentreClassesData.encardLePow_6 {t : BaseClassesClassesData s φ R} (ht : t.SizePolyCentreClassesData ν (G^[i] b))
    (hs : s.SizePolyCentreClassesData (G^[i] b)) (c : PivotLineConeClassesData s φ) (f : φ) : (t.cardLeN c f).encard ≤ (G^[i + 40] b : ℕ) := by
  have hd : Nat.card (Fin (branchInProof s.σ.g 4)) ≤ G^[i + 18] b :=
    hG.cardLePow_4 (hG.up (powBoundInProof_100 hG (i := i + 2) (hG.up hs.model.genusImpl (by omega))
      (hG.subalgebraBound (by norm_num))) (by omega))
  have h₁ := hG.encardLePow (PadicValNatData.SizePolyCentreClassesData.encardLePow_6 hG ht.classes hs c.toLinesBranchData t.base f)
    (hG.rangeLeG hd (t.θ f))
  have h₂ := hG.encardLePow h₁ (hG.encardLePow_2 (hG.rangeLeG hd (t.M f)) (by omega))
  exact hG.encardLePow_2 h₂ (by omega)

theorem BaseClassesPairLcInvData.SizePolyCentreClassesData.encardLePow_6 {t : BaseClassesPairLcInvData s ψ φ R} (ht : t.SizePolyCentreClassesData ν (G^[i] b))
    (hs : s.SizePolyCentreClassesData (G^[i] b)) {c : PivotSecondPowerLcInvData s ψ φ} (hc : c.SizePolyCentreClassesData (G^[i] b)) (f : ψ ⊕ φ) :
    (t.cardLeN c f).encard ≤ (G^[i + 40] b : ℕ) := by
  rcases f with f | f
  · exact hG.encardLePow_2 (ModelMvPolynomialDualIsHomogeneous.SizePolyCentreClassesData.encardLePow_6 hG (ht.pair f) ht.base hs (c.first f) hc.power) (by omega)
  · have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.cardLePow_4 hs.branch.values
    have hq : Nat.card (arithmeticAbelianHeights_3 (Fin s.β.r)) ≤ G^[i + 18] b :=
      hG.up (BasisBranchData.SizePolyCentreClassesData.cardLePow_35 hG hs) (by omega)
    have hrrImpl : Nat.card (Fin s.β.r × Fin s.β.r) ≤ G^[i + 19] b := hG.up (hG.cardBound_20 hr hr) (by omega)
    have h₁ := hG.encardLePow (PadicValNatData.SizePolyCentreClassesData.encardLePow_6 hG ht.classes hs c.toLinesBranchData t.base f)
      (hG.encardLePow_5 hq t.base.matrixIdentity_3 (c.setInProof f))
    have h₂ := hG.encardLePow h₁ (hG.rangeLeG hrrImpl fun ijImpl => t.part f ijImpl.1 ijImpl.2)
    have h₃ := hG.encardLePow h₂ (hG.encardLePow_2 (hG.rangeLeG hrrImpl fun ijImpl => t.hPartEqSmall f ijImpl.1 ijImpl.2) (by omega))
    exact hG.encardLePow_2 (hG.insertLePow (t.small c f) h₃) (by omega)

end Arithmetic.CurveReduction
