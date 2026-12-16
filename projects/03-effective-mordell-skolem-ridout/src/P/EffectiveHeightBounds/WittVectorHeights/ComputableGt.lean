module
public import P.EffectiveHeightBounds.WittVectorHeights.HcomapEqBound
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableHsize
public import P.EffectiveHeightBounds.WittVectorHeights.ComputablePrimrec
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCard
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition5
public import P.EffectiveHeightBounds.WittVectorHeights.Factorial
public import P.EffectiveHeightBounds.WittVectorHeights.LogMaxHsize
public import P.EffectiveHeightBounds.PrimrecPolynomials.DeltaFoldrAndEqTrue
public import P.EffectiveHeightBounds.PrimrecPolynomials.HconstDeltaFoldr
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition6
public import P.EffectiveHeightBounds.WittVectorHeights.HgoodDivNonneg
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.ComputableLogBound
public import P.EffectiveHeightBounds.WittVectorHeights.ArithmeticAbelianHeights3
public import P.EffectiveHeightBounds.PrimrecPolynomials.ComputableHprim
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableLeAddOfNonnegRight
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.FactorialArithmetic
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition4
public import P.EffectiveHeightBounds.WittVectorHeights.PrimrecToComp
public import P.EffectiveHeightBounds.PrimrecPolynomials.ComputableGtComputable
public import P.EffectiveHeightBounds.PrimrecPolynomials.ConstIdentityLam
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableGtComputable
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableGtIntermediateField
public import P.EffectiveHeightBounds.WittVectorHeights.HclosureComputable
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableHdFinrank
public import P.EffectiveHeightBounds.PrimrecPolynomials.HcompleteHcomp
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition3
public import P.EffectiveHeightBounds.WittMinpolySplitting.HRHunit
public import P.EffectiveHeightBounds.WittVectorHeights.HunitHsplit
public import P.EffectiveHeightBounds.WittVectorHeights.HsizeHsplit
public import P.EffectiveHeightBounds.WittVectorHeights.HunitHcast
public import P.EffectiveHeightBounds.WittVectorHeights.ArithmeticAbelianHeights2
public import P.EffectiveHeightBounds.PrimrecPolynomials.AddGtComputable
public import P.EffectiveHeightBounds.PrimrecPolynomials.ComputableCondition2
public import P.EffectiveHeightBounds.WittVectorHeights.ValueMonic
public import P.EffectiveHeightBounds.WittVectorHeights.HPdimT
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableInlInr
public import P.EffectiveHeightBounds.EffectiveElimination.HcompleteHcode2
public import P.EffectiveHeightBounds.WittMinpolySplitting.ConeCondition
public import P.ThetaNullHeights.SiegelMatrices.ArithmeticAbelianHeights

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem computableCondition_137 : ComputableCondition_100 :=
  hPdimT_3 computableInlInr
    (hcomapEqBound computablePrimrec_2 computableCard
      computableCondition_76 computableLeAddOfNonnegRight computableLogBound)
    (computableHsize logMaxHsize computableCondition_85)
    (computableGtIntermediateField computableCondition_85)
    (computableGtComputable_6 factorialArithmetic computableHdFinrank
      factorialComputableFactorial computableLeAddOfNonnegRight computableLogBound)
    (hclosureComputable logMaxHsize computableCondition_85)
    (hgoodDivNonneg computableCondition_85) unfoldInProof_8
    (primrecToComp_3 computableCondition_85) computableCondition_62
    hgoodDen

theorem computableCondition_98 : ComputableCondition_124 :=
  hcompleteHcomp (deltaFoldrAndEqTrue constIdentityLam)
    hcompleteHcode_2 (hconstDeltaFoldr computableGtComputable_4)

theorem computableCondition_138 (B : ℕ → ℕ) (hB : Computable B) (hC : Arithmetic.CardCondition_5 B) :
    ComputableCondition_65 :=
  addGtComputable
    (computableHprim B hB hC computableCondition_86 computableCondition_82)
    computableCondition_98

theorem computableConditionHRHunit (B : ℕ → ℕ) (hB : Computable B) (hC : Arithmetic.CardCondition_5 B) :
    ComputableConeConditionCondition_2 :=
  hsizeHsplit (computableCondition_138 B hB hC) hunitHcast
    computableCondition_41 hrootsHunit computableCondition_52
    hRHunit hunitHsplit subsingletonOrNontrivial_5
    computableCondition_137 coneCondition_2 computableInlInr

theorem computableGt_292 (B : ℕ → ℕ) (hB : Computable B) (hC : Arithmetic.CardCondition_5 B)
    (hθ : ComputableConeConditionCondition) :
    ∃ (M₀ : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ), Computable M₀ ∧
      Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ ArithmeticAbelianHeightsCondition_37 M₀ C :=
  computableCondition_79 hθ (computableConditionHRHunit B hB hC) valueMonic
    finrankIdentityIntermediateField

theorem computableGt_82 (B : ℕ → ℕ) (hB : Computable B) (hC : Arithmetic.CardCondition_5 B)
    (hθ : ComputableConeConditionCondition) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ : ℕ → ℕ}
    (computableInProof_153 : Computable₂ M₁) (hComputableGt_8 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (computableInProof_151 : Computable M₂) (h₁ : ArithmeticAbelianHeightsCondition_32 M₁ C₁) (h₂ : ConeCondition_4 M₂)
    (hd : MatrixSiegelCondition_47) : ComputableCondition_16 := by
  obtain ⟨naturalInProof_74, C₈, computableInProof_156, hComputableGt_10, h₈⟩ := computableGt_292 B hB hC hθ
  exact computableComputableGt_2 computableInProof_153 hComputableGt_8 computableInProof_151 computableInProof_156 hComputableGt_10 h₁ h₂ h₈ hd

end Arithmetic.AbelianHeights
