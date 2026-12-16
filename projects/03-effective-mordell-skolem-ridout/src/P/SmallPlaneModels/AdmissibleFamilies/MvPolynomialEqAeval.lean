module
public import P.SmallPlaneModels.AdmissibleFamilies.AevalAevalPoly
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.BranchClasses.ClassesLcInv
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic
public import P.SmallPlaneModels.AdmissibleFamilies.IsHomogeneousEvalCondition
public import P.SmallPlaneModels.AdmissibleFamilies.ValueTriv
public import P.SmallPlaneModels.AdmissibleFamilies.SizeMaxLeJump4
public import P.SmallPlaneModels.AdmissibleFamilies.SizeAevalAeval

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {G : ℕ → ℕ} {hT : LogConditionLeafData} {s : BasisBranchData} {d b : ℕ} {Ω : Type}

theorem LamLogCardBoundAdmissibleData.SizePolyCentreClassesData.mvPolynomialEqAeval_3 (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (hd : d ≤ b) {V : LamLogCardBoundAdmissibleData hT s d Ω}
    (hV : V.SizePolyCentreClassesData b) (o : Ω) (η : s.ArithmeticCarrierCarrier) {sc : BranchCarrierCarrier s.σ.g → (V.X o).F}
    (hscImpl : ∀ c, (sizeMax (V.X o).F (V.J o)).size (sc c) ≤ b)
    {t : NumData (BranchCarrierCarrier s.σ.g) s.branchInProof_2 (V.X o).F}
    (ht : t.IsHomogeneousEvalCondition ((V.C o).fieldIdentity η) fun c => sc c • (V.C o).jumpInProof (V.f o) η c) :
    t.SizePolyCentreClassesData (sizeMax (V.X o).F (V.J o)) (jump^[6] G b) := by
  have hH : ValuationCondition (jump^[5] G) := hG.valuationConditionEffectiveForm 5
  have hC : (V.C o).ValuationFilterCondition_3 (V.J o) ((jump^[5] G)^[1] b) := by
    rw [Function.iterate_one]
    exact SizeLeSizeAdmissibleAdmissibleData.SizePolyCentreClassesData.jumpInProof_6 hG hs hd hV.aevalAevalInProof o
  have h1 : b ≤ (jump^[5] G)^[1] b := hH.lamInProof_2 1 le_rfl
  have h12 : (jump^[5] G)^[1] b ≤ (jump^[5] G)^[12] b := hH.powLeSize (by norm_num) le_rfl
  have hL : ∀ c, (V.C o).PolyCondition (V.J o) (s.opensInProof_2 η) ((jump^[5] G)^[2] b)
      ((V.C o).jumpInProof (V.f o) η c) := fun c =>
    (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.jumpInProof hG (hs.mono h1) hC (s.opensInProof_2 η) η (fun a => (hV.basis o a).mono h1) c).mono
      (hG.xLeEffectiveForm_4 (k := 4) (l := 5) (i := 1) (by norm_num) le_rfl)
  have hu : ∀ c, (V.C o).PolyCondition (V.J o) (s.opensInProof_2 η) ((jump^[5] G)^[12] b)
      (sc c • (V.C o).jumpInProof (V.f o) η c) :=
    fun c => (SizeMaxSizeCondition.smul hH (hL c) (hH.lamInProof_2 2 (hscImpl c))).up hH (by norm_num)
  have hreg : ∀ c, ((V.C o).fieldIdentity η).RelIndexCondition (sc c • (V.C o).jumpInProof (V.f o) η c) := fun c =>
    (((V.C o).fieldIdentity_4 (fun i => (hV.basis o i).mem) η c).smul (sc c)).1
  have hPowEqMulNonneg_2 := hC.mono h12
  have hUnionIdentity : s.SizePolyCentreClassesData ((jump^[5] G)^[12] b) := hs.mono (h1.trans h12)
  have hκ : Nat.card (BranchCarrierCarrier s.σ.g) ≤ (jump^[5] G)^[12] b :=
    hH.up (cardLePow_12 hH (i := 0) hs.model.genusImpl) (by norm_num)
  have hT : s.branchInProof_2 ≤ (jump^[5] G)^[12] b := hH.up (BasisBranchData.SizePolyCentreClassesData.powBoundInProof_240 hH (i := 0) hs) (by norm_num)
  refine ⟨fun c => ?_, fun γ => ?_⟩
  · rw [ht.eqn c]
    exact hG.xLeEffectiveForm_3 (k := 5) (n := 13) (by norm_num)
      (hG.xLeEffectiveForm_4 (k := 2) (l := 5) (i := 12) (by norm_num)
        (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump hG hUnionIdentity hPowEqMulNonneg_2 η (hu c) (hreg c)))
  · rw [ht.trace γ]
    exact hG.xLeEffectiveForm_3 (k := 5) (n := 13) (by norm_num)
      (hG.xLeEffectiveForm_4 (k := 2) (l := 5) (i := 12) (by norm_num)
        (PairHeightOneSpectrumRangeLaData.ValuationFilterCondition_3.sizeMaxLeJump_4 hG hPowEqMulNonneg_2 η hκ hu hreg (γ := fun c => (γ c : ℕ))
          fun c => (γ c).isLt.le.trans hT))

end Arithmetic.CurveReduction
