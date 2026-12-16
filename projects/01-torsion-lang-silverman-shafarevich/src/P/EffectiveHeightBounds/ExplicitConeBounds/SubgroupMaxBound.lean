module
public import P.EffectiveHeightBounds.ExplicitConeBounds.ArithmeticCondition
public import P.EffectiveHeightBounds.EffectiveElimination.OutPrime
public import P.EffectiveHeightBounds.ExplicitConeBounds.EqnSupLeSup
public import P.EffectiveHeightBounds.ExplicitConeBounds.LtTwoPowSelfHsize
public import P.EffectiveHeightBounds.ExplicitConeBounds.HDrestrict
public import P.EffectiveHeightBounds.ExplicitConeBounds.SubgroupEval
public import P.EffectiveHeightBounds.ExplicitConeBounds.HsplitBound
public import P.EffectiveHeightBounds.ExplicitConeBounds.HsizeValue
public import P.EffectiveHeightBounds.ExplicitConeBounds.InlInrCastNonneg
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.LogBoundCard
public import P.EffectiveHeightBounds.ExplicitConeBounds.CardCastNonneg
public import P.EffectiveHeightBounds.ExplicitConeBounds.HdFinrank
public import P.EffectiveHeightBounds.DiscriminantHeightBounds.FactorialCondition
public import P.EffectiveHeightBounds.ExplicitConeBounds.FinrankUnfold
public import P.EffectiveHeightBounds.ExplicitConeBounds.LogBoundCard
public import P.EffectiveHeightBounds.ExplicitConeBounds.UnfoldLeAddOfNonnegRight
public import P.EffectiveHeightBounds.ExplicitConeBounds.LogMaxHsize
public import P.EffectiveHeightBounds.ExplicitConeBounds.ArithmeticAbelianHeights
public import P.EffectiveHeightBounds.ExplicitConeBounds.UnfoldValue
public import P.EffectiveHeightBounds.PrimrecPolynomials.UnfoldLogBound
public import P.EffectiveHeightBounds.WittVectorHeights.MulLeMulMulLeMulLeft
public import P.EffectiveHeightBounds.ExplicitConeBounds.BoundCondition
public import P.EffectiveHeightBounds.ExplicitConeBounds.HsizeMax
public import P.EffectiveHeightBounds.ExplicitConeBounds.IntermediateFieldHsize
public import P.EffectiveHeightBounds.ExplicitConeBounds.HsizeAbsOfNonneg
public import P.EffectiveHeightBounds.ExplicitConeBounds.HsizeHgood2
public import P.EffectiveHeightBounds.ExplicitConeBounds.UnfoldHgood
public import P.EffectiveHeightBounds.ExplicitConeBounds.HsizeHgood
public import P.EffectiveHeightBounds.ExplicitConeBounds.HgoodHprim
public import P.EffectiveHeightBounds.ExplicitConeBounds.HPdimTHL
public import P.EffectiveHeightBounds.WittMinpolySplitting.IdealQuotient
public import P.EffectiveHeightBounds.WittVectorHeights.HunitHcast
public import P.EffectiveHeightBounds.WittVectorHeights.ArithmeticAbelianHeights2
public import P.EffectiveHeightBounds.WittMinpolySplitting.HRHunit
public import P.EffectiveHeightBounds.WittVectorHeights.HunitHsplit
public import P.EffectiveHeightBounds.WittVectorHeights.Factorial
public import P.EffectiveHeightBounds.WittVectorHeights.Unfold
public import P.EffectiveHeightBounds.WittVectorHeights.HgoodDen
public import P.EffectiveHeightBounds.WittVectorHeights.ValueMonic
public import P.EffectiveHeightBounds.WittMinpolySplitting.ConeCondition
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableGt
public import P.ThetaNullHeights.SiegelMatrices.ArithmeticAbelianHeights
public import P.EffectiveHeightBounds.ExplicitConeBounds.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

def arithmeticAbelianHeights_151 (G : ℕ → ℕ) (s : ℕ) : ℕ := G (2 * s) + 1

def arithmeticAbelianHeights_201 (G : ℕ → ℕ) (s : ℕ) : ℕ := G (2 * s) + (G (2 * s) + 1) * s

def dependentInProof_9 (B G : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  arithmeticAbelianHeights_84 B (dependentInProof_2 (arithmeticAbelianHeights_151 G))
    (dependentInProof (arithmeticAbelianHeights_151 G) (arithmeticAbelianHeights_201 G))
    (fun _ _ => 0) arithmeticAbelianHeights_56 (fun _ => 0) arithmeticAbelianHeights_67

def subgroupInProof_85 (B G G₁ G₂ : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  subgroupInProof_53 (arithmeticAbelianHeights_93 G₁ G₂ (arithmeticAbelianHeights_151 G))
    (dependentInProof_9 B G)

def maxBound_47 (N _n a a' : ℕ) : ℕ :=
  maxInProof_49 arithmeticAbelianHeights_71
    (LtAddOneIffLogHeightSwapTheory.bound arithmeticAbelianHeights_64 arithmeticAbelianHeights_72
      arithmeticAbelianHeights_76 arithmeticAbelianHeights_50 arithmeticAbelianHeights_26)
    (arithmeticAbelianHeights_59 arithmeticAbelianHeights_110 arithmeticAbelianHeights_47)
    (fun N => arithmeticAbelianHeights_91 (arithmeticAbelianHeights_47 N) N) factorialInProof_130
    (fun N => arithmeticAbelianHeights_96 N (factorialInProof_127 N) (arithmeticAbelianHeights_82 N)
      (factorialInProof_120 N) (arithmeticAbelianHeights_26 N))
    (arithmeticAbelianHeights_73 arithmeticAbelianHeights_47)
    (fun N => arithmeticAbelianHeights_52 (N, arithmeticAbelianHeights_47 N))
    (fun N _ => arithmeticAbelianHeights_130 arithmeticAbelianHeights_47 N) arithmeticAbelianHeights_43 N a a'

def subgroupMaxBound (B G G₁ G₂ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  arithmeticAbelianHeights_78 (subgroupInProof_85 B G G₁ G₂) arithmeticAbelianHeights_133
    arithmeticAbelianHeights_51 (fun _ _ => 0) (fun n => 2 * (n + 1)) maxBound_47
    arithmeticAbelianHeights_71

theorem maxBoundGt :
    ConeNumberFieldCondition_4 (fun n => 2 * (n + 1)) maxBound_47 :=
  hPdimTHL _ _ _ _ _ _ _ _ _ _ inlInrCastNonneg
    (boundCondition_3 _ _ _ _ _ finrankUnfold
      cardCastNonneg logBoundCard_2
      unfoldLeAddOfNonnegRight logBoundCard)
    (hsizeMax _ _ logMaxHsize_2
      arithmeticAbelianHeights_216)
    (intermediateFieldHsize _ arithmeticAbelianHeights_216)
    (hsizeAbsOfNonneg _ _ _ _ _ _ factorialCondition_5
      hdFinrank factorialInProof_157 unfoldLeAddOfNonnegRight
      logBoundCard)
    (hsizeHgood_2 _ _ logMaxHsize_2
      arithmeticAbelianHeights_216)
    (unfoldHgood _ arithmeticAbelianHeights_216) unfoldInProof_8
    (hsizeHgood _ arithmeticAbelianHeights_216) hgoodHprim
    hgoodDen

theorem subgroupInProof_97 {B G G₁ G₂ : ℕ → ℕ} (hB : Arithmetic.CardCondition_5 B)
    (hS : Arithmetic.EffectiveAlgebra.CharZeroIsAlgClosedCondition_21 G) (arithmeticInProof_372 : Arithmetic.EffectiveAlgebra.MatrixMvPolynomialCondition_5 G₂)
    (arithmeticEffectiveForm_62 : Arithmetic.CurveReduction.EffectiveFormImpl.ArithmeticConditionCondition_2 G₁) :
    MvPolynomialTotalDegreeCondition_28 (subgroupInProof_85 B G G₁ G₂) := by
  have hM := arithmeticCondition_75 idealQuotient_6 G hS
  have hJImpl := outPrime_19 _ _ hM
  have hL := hNInProof_2 B _ _ _ _ _ _ hB hJImpl unfoldLogBound
  have hT := hDrestrict_3 G₁ G₂ _ _ arithmeticEffectiveForm_62 ltTwoPowSelfHsize hM arithmeticInProof_372
  exact subgroupEval _ _ hT hL

theorem coneCondition_12 {B G G₁ G₂ : ℕ → ℕ} (hB : Arithmetic.CardCondition_5 B)
    (hS : Arithmetic.EffectiveAlgebra.CharZeroIsAlgClosedCondition_21 G) (arithmeticInProof_372 : Arithmetic.EffectiveAlgebra.MatrixMvPolynomialCondition_5 G₂)
    (arithmeticEffectiveForm_62 : Arithmetic.CurveReduction.EffectiveFormImpl.ArithmeticConditionCondition_2 G₁) :
    ConeCondition_7 (subgroupMaxBound B G G₁ G₂) :=
  hsplitBound _ _ _ _ _ _ _ (subgroupInProof_97 hB hS arithmeticInProof_372 arithmeticEffectiveForm_62)
    hunitHcast hdHMdef hrootsHunit
    mulLeMulMulLeMulLeft hRHunit
    hunitHsplit subsingletonOrNontrivial_5 maxBoundGt
    coneCondition_2 inlInrCastNonneg

theorem hsizeValueConeCondition {B G G₁ G₂ G' M₀ : ℕ → ℕ} (hB : Arithmetic.CardCondition_5 B)
    (hS : Arithmetic.EffectiveAlgebra.CharZeroIsAlgClosedCondition_21 G) (arithmeticInProof_372 : Arithmetic.EffectiveAlgebra.MatrixMvPolynomialCondition_5 G₂)
    (arithmeticEffectiveForm_62 : Arithmetic.CurveReduction.EffectiveFormImpl.ArithmeticConditionCondition_2 G₁) (hθ : ConeCondition_8 G' M₀) :
    ArithmeticAbelianHeightsCondition_37 M₀ (arithmeticAbelianHeights_70 G' arithmeticAbelianHeights_31
      (subgroupMaxBound B G G₁ G₂)) :=
  hsizeValue _ _ _ _ hθ (coneCondition_12 hB hS arithmeticInProof_372 arithmeticEffectiveForm_62)
    unfoldValue_2 finrankIdentityIntermediateField

theorem constantZeroInProof_8 {B G G₁ G₂ G' M₀ M₂ : ℕ → ℕ} {M₁ : ℕ → ℕ → ℕ}
    {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : Arithmetic.CardCondition_5 B) (hS : Arithmetic.EffectiveAlgebra.CharZeroIsAlgClosedCondition_21 G)
    (arithmeticInProof_372 : Arithmetic.EffectiveAlgebra.MatrixMvPolynomialCondition_5 G₂) (arithmeticEffectiveForm_62 : Arithmetic.CurveReduction.EffectiveFormImpl.ArithmeticConditionCondition_2 G₁)
    (hθ : ConeCondition_8 G' M₀) (h₁ : ArithmeticAbelianHeightsCondition_32 M₁ C₁) (h₂ : ConeCondition_4 M₂)
    (hd : MatrixSiegelCondition_47) :
    MatrixSiegelCondition_21 (arithmeticAbelianHeights_89 M₁ M₂ M₀)
      (arithmeticAbelianHeights_90 C₁ (arithmeticAbelianHeights_70 G' arithmeticAbelianHeights_31
        (subgroupMaxBound B G G₁ G₂))) :=
  constantZeroInProof_3 h₁ h₂ (hsizeValueConeCondition hB hS arithmeticInProof_372 arithmeticEffectiveForm_62 hθ) hd

theorem computableGt_213 {G F : ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ} (hG : Computable G)
    (hF : Computable F) (hC : Computable fun x : ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2) :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => arithmeticAbelianHeights_70 G F C x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold arithmeticAbelianHeights_70
  have add := Primrec.nat_add.to_comp
  have mul := Primrec.nat_mul.to_comp
  have hg : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hn : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hM : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hd : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hGLeMul : Computable fun x : ℕ × ℕ × ℕ × ℕ => G (x.1 + x.2.2.1) := hG.comp (add.comp hg hM)
  have hN : Computable fun x : ℕ × ℕ × ℕ × ℕ =>
      G (x.1 + x.2.2.1) + x.1 + x.1 * G (x.1 + x.2.2.1) + 1 :=
    add.comp (add.comp (add.comp hGLeMul hg) (mul.comp hg hGLeMul)) (Computable.const 1)
  have hD : Computable fun x : ℕ × ℕ × ℕ × ℕ => F (G (x.1 + x.2.2.1)) * x.2.2.2 :=
    mul.comp (hF.comp hGLeMul) hd
  have hValueNonneg_34 : Computable fun x : ℕ × ℕ × ℕ × ℕ =>
      C (G (x.1 + x.2.2.1) + x.1 + x.1 * G (x.1 + x.2.2.1) + 1)
        (F (G (x.1 + x.2.2.1)) * x.2.2.2) x.2.1 :=
    hC.comp (Computable.pair hN (Computable.pair hD hn))
  exact mul.comp hd hValueNonneg_34

theorem hsizeValueComputableGt (B : ℕ → ℕ) (hB : Computable B) (hC : Arithmetic.CardCondition_5 B)
    {G' M₀ : ℕ → ℕ} (computableInProof_144 : Computable G') (computableInProof_170 : Computable M₀) (hθ : ConeCondition_8 G' M₀)
    {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ : ℕ → ℕ} (computableInProof_153 : Computable₂ M₁)
    (hComputableGt_8 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (computableInProof_151 : Computable M₂) (h₁ : ArithmeticAbelianHeightsCondition_32 M₁ C₁) (h₂ : ConeCondition_4 M₂)
    (hd : MatrixSiegelCondition_47) : ComputableCondition_16 := by
  obtain ⟨C, mvPolynomialBound, hS⟩ := computableConditionHRHunit B hB hC
  obtain ⟨F, cF, hF⟩ := valueMonic
  have h₈ := hsizeValue G' M₀ F C hθ hS hF finrankIdentityIntermediateField
  exact computableComputableGt_2 computableInProof_153 hComputableGt_8 computableInProof_151 computableInProof_170 (computableGt_213 computableInProof_144 cF mvPolynomialBound) h₁ h₂ h₈ hd

end Arithmetic.AbelianHeights
