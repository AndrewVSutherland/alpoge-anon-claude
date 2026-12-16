import P.AbcPolynomialMethod.SubspaceTheoremHeights.ComputableConditionCondition
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
def kappa39 (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 C₇ : ℕ → ℕ → ℕ → ℕ) (naturalInProof_49 : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun n d t => kappa38 (kappa37 IsUnitSubmonoidCondition C₃ finitePlace_24) C₃ C₇ (fun _ _ _ => 0) naturalInProof_49 n (n + 1) d t

theorem computableCondition_4 {IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {naturalInProof_49 : ℕ
    → ℕ}
    (hH : NumberFieldFinrankCondition_25 IsUnitSubmonoidCondition) (hG : ArithmeticRothCondition_7) (hE : ComputableConditionArithmeticRoth)
    (h1 : NumberFieldFinitePlaceCondition_6) (h3 : NumberFieldFinrankCondition_31 C₃) (he : NumberFieldFinrankCondition_38 finitePlace_24) (hcb :
        MatrixMatrixCondition_4) (hdm : AbsoluteValueMatrixCondition_4)
    (hdu : AbsoluteValueMaxCondition_2) (hw : NumberFieldLinearIndependent) (h7 : NumberFieldFinrankCondition_32 C₇) (hrh :
        NumberFieldSubmoduleCondition_2) (hn : NumberFieldSubmoduleCondition_4)
    (hs : NumberFieldFinrankCondition_47 Cₛ) (hp : NumberFieldFinrankCondition_41
        naturalInProof_49) : ComputableCondition_11 (matrixBlockSize IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49) arithmeticRoth_21 :=
  hE _ C₃ C₇ Cₛ naturalInProof_49 h1 h3 h7 hrh hn hs hp (hG IsUnitSubmonoidCondition C₃ finitePlace_24 hH h3 he hcb hdm hdu hw)

theorem computableConditionGtMax_2 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {B : ℕ → ℕ} (h : ComputableCondition_11 A B)
    (hF : NumberFieldAffineHeightCondition_2) : ComputableCondition_12 fun n R d t => max (A n R d t) (B n) := by
  intro n R d t hn K _ _ hd L x hx hy hA T infinitePlaceInProof_42 submoduleZMod_2 hLinearIndependentGt
  beta_reduce at hy hA
  have hD0 : 0 ≤ Real.log |(NumberField.discr K : ℝ)| := (hF.2.2.2.2.2.2.1 K n R L ∅).1
  have hL0Impl : 0 ≤ listHeight L := (hF.2.2.2.2.2.2.1 K n R L ∅).2.2.1
  have hmAImpl : ((A n R d t : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) :
      ℝ) := Nat.cast_le.mpr (le_max_left _ _)
  have hmBImpl : ((B n : ℕ) : ℝ) ≤ ((max (A n R d t) (B n) : ℕ) :
      ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hB0 : (0 : ℝ) ≤ (B n : ℝ) := Nat.cast_nonneg _
  have hh : 1 + listHeight L ≤ listHeightLog L := by unfold listHeightLog; linarith
  have hh1Impl : 0 ≤ listHeightLog L := by linarith
  refine h n R d t hn K hd L x hx (fun y hy0 hyBImpl => hy y hy0 ?_) ?_ T infinitePlaceInProof_42 submoduleZMod_2 hLinearIndependentGt
  · calc affineHeight y ≤ (B n : ℝ) * (1 + listHeight L) := hyBImpl
      _ ≤ ((max (A n R d t) (B n) : ℕ) : ℝ) * listHeightLog L :=
        mul_le_mul hmBImpl hh (by linarith) (hB0.trans hmBImpl)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmAImpl hh1Impl) hA

theorem computableConditionGtMax {IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {naturalInProof_49 : ℕ → ℕ}
    (hH : NumberFieldFinrankCondition_25 IsUnitSubmonoidCondition) (hG : ArithmeticRothCondition_7) (hE : ComputableConditionArithmeticRoth)
    (h1 : NumberFieldFinitePlaceCondition_6) (h3 : NumberFieldFinrankCondition_31 C₃) (he : NumberFieldFinrankCondition_38 finitePlace_24) (hcb :
        MatrixMatrixCondition_4) (hdm : AbsoluteValueMatrixCondition_4)
    (hdu : AbsoluteValueMaxCondition_2) (hw : NumberFieldLinearIndependent) (h7 : NumberFieldFinrankCondition_32 C₇) (hrh :
        NumberFieldSubmoduleCondition_2) (hn : NumberFieldSubmoduleCondition_4)
    (hs : NumberFieldFinrankCondition_47 Cₛ) (hp : NumberFieldFinrankCondition_41 naturalInProof_49) (hF : NumberFieldAffineHeightCondition_2) :
    ComputableCondition_12 fun n R d t => max (matrixBlockSize IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49 n R d t) (arithmeticRoth_21 n) :=
  computableConditionGtMax_2
    (computableCondition_4 hH hG hE h1 h3 he hcb hdm hdu hw h7 hrh hn hs hp) hF

theorem computableCondition_2 {IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ : ℕ → ℕ → ℕ → ℕ} {naturalInProof_49 : ℕ → ℕ}
    (hH : NumberFieldFinrankCondition_25 IsUnitSubmonoidCondition) (hG : ArithmeticRothCondition_7) (hE : ComputableConditionCondition_2)
    (h1 : NumberFieldFinitePlaceCondition_6) (h3 : NumberFieldFinrankCondition_31 C₃) (he : NumberFieldFinrankCondition_38 finitePlace_24) (hcb :
        MatrixMatrixCondition_4) (hdm : AbsoluteValueMatrixCondition_4)
    (hdu : AbsoluteValueMaxCondition_2) (hw : NumberFieldLinearIndependent) (h7 : NumberFieldFinrankCondition_32 C₇) (hp :
        NumberFieldFinrankCondition_41 naturalInProof_49)
    (hsub : NumberFieldSubmoduleCondition_12) : ComputableCondition_6 (kappa39 IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ naturalInProof_49) :=
  hE _ C₃ C₇ naturalInProof_49 h1 h3 h7 hp (hG IsUnitSubmonoidCondition C₃ finitePlace_24 hH h3 he hcb hdm hdu hw) hsub

end ExplicitBounds.SubspaceTheorem
