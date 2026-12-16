module
public import P.SmallPlaneModels.BranchClasses.SizeLePow2
public import P.SmallPlaneModels.BranchClasses.ClassesLcInv

@[expose] public section

noncomputable section

open Arithmetic.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R : Type} [CommRing R] {ν : ProjectiveVarietiesCondition_2 R} {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {s : BasisBranchData}
include hG

namespace CoreBranchComputableGtBranchData.SizePolyCentreClassesData

variable {t : CoreBranchComputableGtBranchData s R} (ht : t.SizePolyCentreClassesData ν (G^[i] b))
include ht

theorem logHeightBound_3 (q : arithmeticAbelianHeights_3 (Fin s.β.r)) : ν.size (t.matrixIdentity_3 q) ≤ G^[i + 2] b := by
  unfold CoreBranchComputableGtBranchData.matrixIdentity_3 CoreBranchComputableGtBranchData.valueImpl DPosEtaTopIrredData.valueInProof
  exact ν.mulLeMax hG (ν.coordLeWithZero hG (ht.branch _) (ht.branch _)) (hG.up (ht.branch _) (by omega))

theorem sizeLePow_14 (η : s.ArithmeticCarrierCarrier) : ν.size (t.valuationLtOne_4 η) ≤ G^[i] b := by
  cases η with
  | inl c => exact ν.sizeLePow hG
  | inr v => exact ht.branch _

theorem sizeLePow_39 (η : s.ArithmeticCarrierCarrier) : ν.size (t.finrankExp_2 η) ≤ G^[i + 1] b := by
  cases η with
  | inl c => exact ν.logBound_2 hG
  | inr v => exact ν.coordLeWithZero hG (ht.branch _) (ht.branch _)

theorem sizeLePow_50 (η : s.ArithmeticCarrierCarrier) : ν.size (t.elimBranch η) ≤ G^[i] b := by
  cases η with
  | inl c => exact ν.logBound_2 hG
  | inr v => exact ht.branch _

variable (hs : s.SizePolyCentreClassesData (G^[i] b))
include hs

theorem sizeLePow_8 (c : s.σ.Γ) : ν.finsuppEqAdd.size (t.kerEqIdeal c) ≤ G^[i + 10] b :=
  hs.model.sizeLePow_8 hG ht.core c

theorem sizeLePow_9 (c : s.σ.Γ) (a : s.σ.mvPowerSeries_2) : ν.finsuppEqAdd.size (t.polynomialMvPolynomial_4 c a) ≤ G^[i + 10] b :=
  hs.model.sizeLePow_9 hG ht.core c a

theorem sizeLePow_41 (η : s.ArithmeticCarrierCarrier) : ν.starRingEndEqPadicAlgCl.size (t.mvPolynomialZMod η) ≤ G^[i + 5] b := by
  cases η with
  | inl c => exact hG.up (ν.sizeLePow_4 hG (i := i)) (by omega)
  | inr v => exact hs.branch.sizeLePow_26 hG ht.branch

theorem sizeLePow_20 (η : s.ArithmeticCarrierCarrier) : ν.starRingEndEqPadicAlgCl.size (t.toAffinePoint_8 η) ≤ G^[i + 7] b := by
  unfold CoreBranchComputableGtBranchData.toAffinePoint_8
  refine ν.starRingEndEqPadicAlgCl.mulLeMax hG (hG.up (ν.sizeLePow_2 hG (ht.sizeLePow_50 hG η)) (by omega)) ?_
  exact ν.starRingEndEqPadicAlgCl.coordLeWithZero hG (ht.sizeLePow_41 hG hs η) (hG.up (ν.sizeLePow_2 hG (ht.sizeLePow_14 hG η)) (by omega))

theorem sizeLePow_32 (η : s.ArithmeticCarrierCarrier) : ν.finsuppEqAdd.size (t.inlDerivative η) ≤ G^[i + 16] b := by
  cases η with
  | inl c =>
    simp only [CoreBranchComputableGtBranchData.inlDerivative]
    have hd := ν.starRingEndEqPadicAlgCl.sizeLePow_3 hG (ht.sizeLePow_8 hG hs c)
    exact hG.up (ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG hd (hG.up (hs.model.powBoundInProof_39 hG) (by omega))) (by omega)
  | inr v =>
    simp only [CoreBranchComputableGtBranchData.inlDerivative]
    have hvImpl := ν.sizeLePow_18 hG (hG.cardLePow_4 (hG.up hs.branch.values (show i ≤ i + 2 by omega)))
      (ht.logHeightBound_3 hG) v
    have hc := ν.sizeLePow_5 hG hvImpl (ht.sizeLePow_20 hG hs (.inr v))
    exact hG.up (ν.starRingEndEqPadicAlgCl.sizeLePow_2 hG hc) (by omega)

theorem fieldIdentity {sc : BranchCarrierCarrier s.σ.g → R} (hscImpl : ∀ c, ν.size (sc c) ≤ G^[i] b) (η : s.ArithmeticCarrierCarrier) :
    (t.fieldIdentity sc η).SizePolyCentreClassesData ν (G^[i + 20] b) where
  kerEqIdeal := hG.up (ht.sizeLePow_8 hG hs _) (by omega)
  poly := hG.up (ht.sizeLePow_41 hG hs η) (by omega)
  centre := hG.up (ht.sizeLePow_14 hG η) (by omega)
  radius := hG.up (ht.sizeLePow_39 hG η) (by omega)
  elimBranch := hG.up (ht.sizeLePow_50 hG η) (by omega)
  denom := hG.up (ht.denom η) (by omega)
  num c := by
    have hC : ν.finsuppEqAdd.size (C (C (sc c))) ≤ G^[i + 17] b :=
      hG.up (ν.starRingEndEqPadicAlgCl.sizeLePow_2 hG (ν.sizeLePow_2 hG (hscImpl c))) (by omega)
    refine hG.up (ν.finsuppEqAdd.mulLeMax hG hC ?_) (show i + 18 ≤ i + 20 by omega)
    rcases c with k | _ | _
    · have hw : k.1.1 ≤ G^[i + 10] b := hG.up (finsuppBound hG hs.model.genusImpl k.1) (by omega)
      have hp := ν.finsuppEqAdd.derivIdealSheafIterate_pow_le hG (hG.up (ht.polynomialMvPolynomial_7 η) (show i ≤ i + 10 by omega)) hw
      exact hG.up (ν.finsuppEqAdd.mulLeMax hG (hG.up (ht.sizeLePow_9 hG hs _ _) (by omega)) hp) (by omega)
    · exact hG.up (ν.starRingEndEqPadicAlgCl.sizeLePow_4 hG (i := i)) (by omega)
    · exact hG.up (ht.sizeLePow_32 hG hs η) (by omega)
  weight c := hG.up (hs.powBoundInProof_576 hG c) (by omega)

end CoreBranchComputableGtBranchData.SizePolyCentreClassesData

theorem SubgroupZModOnePointZModPairAddData.SizePolyCentreClassesData.sizeLePow_20 {κ : Type} {L : SubgroupZModOnePointZModPairAddData κ R} (h : L.SizePolyCentreClassesData ν (G^[i] b)) :
    ν.starRingEndEqPadicAlgCl.size L.toAffinePoint_8 ≤ G^[i + 2] b := by
  unfold SubgroupZModOnePointZModPairAddData.toAffinePoint_8
  exact ν.starRingEndEqPadicAlgCl.mulLeMax hG (hG.up (ν.sizeLePow_2 hG h.elimBranch) (by omega)) (ν.starRingEndEqPadicAlgCl.coordLeWithZero hG h.poly (ν.sizeLePow_2 hG h.centre))

theorem ModelMvPolynomialDualIsHomogeneous.SizePolyCentreClassesData.sizeLePow_13 {P : ModelMvPolynomialDualIsHomogeneous R} (h : P.SizePolyCentreClassesData ν (G^[i] b)) :
    ν.starRingEndEqPadicAlgCl.size P.lcInvCoeff ≤ G^[i + 2] b := by
  unfold ModelMvPolynomialDualIsHomogeneous.lcInvCoeff
  exact ν.starRingEndEqPadicAlgCl.mulLeMax hG (hG.up (ν.sizeLePow_2 hG h.lcInv) (by omega)) (ν.starRingEndEqPadicAlgCl.aevalIdentityLeMax hG h.eqn 0)

end Arithmetic.CurveReduction
