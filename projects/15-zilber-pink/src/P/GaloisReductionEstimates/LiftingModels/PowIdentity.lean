module
public import P.GaloisPrimeEstimates.WitnessUpdates.LoUpdate
public import P.GaloisPrimeEstimates.WitnessUpdates.AlgebraicNumbersIdentity
public import P.GaloisReductionEstimates.LiftingModels.ResTop
public import P.GaloisReductionEstimates.LiftingModels.TopToExt
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
public import P.Framework.PointHyperplaneModels.ModelAxioms.HzBox
public import P.GaloisReductionEstimates.LiftingModels.Height

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ValuationSubringAlgebraicNumbersNe_2.ZpowNonnegKerDefTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem spanInProof_4 {K : Type} [Field K] {W : GaussianGeometry K} {Ξ hyInProof_2 : W.M.F} (powerSeriesCoeff_13 : L2Filtration.IsOpposite Ξ hyInProof_2) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (u i)) : L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (boxSum s u) := by
  apply L2Filtration.IsOpposite.comapBoundHA powerSeriesCoeff_13
  have h₁ := matrixBound_2 Ξ s u
  have h₂ := matrixBound_2 hyInProof_2 s u
  have h₀ : ∑ i ∈ s, (conePairing Ξ (u i) + conePairing hyInProof_2 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [matrixIdentity Ξ, matrixIdentity hyInProof_2]; exact L2Filtration.IsOpposite.evalIffAeval powerSeriesCoeff_13 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [matrixIdentity (boxSum s u) Ξ, matrixIdentity (boxSum s u) hyInProof_2]
  linarith

theorem matrixIdentity_265 {K : Type} [Field K] {W : GaussianGeometry K} {Ξ hyInProof_2 : W.M.F} (powerSeriesCoeff_13 : L2Filtration.IsOpposite Ξ hyInProof_2) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, L2Filtration.PairingsCancelOnSteps Ξ hyInProof_2 (u i)) :
    conePairing Ξ (boxSum s u) = ∑ i ∈ s, conePairing Ξ (u i) := by
  have h₁ := matrixBound_2 Ξ s u
  have h₂ := matrixBound_2 hyInProof_2 s u
  have h₀ : ∑ i ∈ s, (conePairing Ξ (u i) + conePairing hyInProof_2 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [matrixIdentity Ξ, matrixIdentity hyInProof_2]; exact L2Filtration.IsOpposite.evalIffAeval powerSeriesCoeff_13 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  have hb : conePairing (boxSum s u) Ξ + conePairing (boxSum s u) hyInProof_2 = 0 := L2Filtration.IsOpposite.evalIffAeval powerSeriesCoeff_13 (spanInProof_4 powerSeriesCoeff_13 s h)
  rw [matrixIdentity (boxSum s u) Ξ, matrixIdentity (boxSum s u) hyInProof_2] at hb
  linarith

theorem topEqMatrix_3 (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbersImpl : ν → ℕ}
    [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ} (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a o)
    {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} (hU : ∀ γ, IsUniformLocal (X γ)) (z : ν) {B : FamElimInrDepNilData} (hB : B.Is (X z))
    (hoff : B.LocSetoidCondition (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :
    L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (Λ.mvPolynomialEqAeval X) ∧ conePairing (B.existsCharZeroIsAlgClosed w.W) (Λ.mvPolynomialEqAeval X) = conePairing (B.existsCharZeroIsAlgClosed w.W) (Λ.part z (X z)) := by
  classical
  haveI : w.W.IsDense := w.isDense
  have ihInProof_2 : L2Filtration.IsOpposite (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) := topInProof_6 w.toSubmoduleMaskElimMaskData B
  have nonnegativeLeMax : ∀ γ, L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (Λ.part γ (X γ)) ∧
      (γ ≠ z → conePairing (B.existsCharZeroIsAlgClosed w.W) (Λ.part γ (X γ)) = 0) := by
    intro γ
    by_cases hγ : γ = z
    · subst hγ
      exact ⟨topInProof_7 w.toSubmoduleMaskElimMaskData B (LevelLift.subringInProof_29 hB (Λ.fix _ _ (hU _))), fun h => absurd rfl h⟩
    · have hfix : ResidueGeometry.IsFixedByStabilizer (fun o (γ' : {γ // γ ≠ z}) => X γ'.1 o) (Λ.part γ (X γ)) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h ⟨γ, hγ⟩
      have hk := topEqMatrix w.toSubmoduleMaskElimMaskData B (Λ.topInProof_2 _ _ (hU _)) (hfix.existsMvPolynomialAeval hoff)
      exact ⟨hk.1, fun _ => hk.2.2⟩
  have hk : L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) (Λ.mvPolynomialEqAeval X) := spanInProof_4 ihInProof_2 _ fun γ _ => (nonnegativeLeMax γ).1
  refine ⟨hk, ?_⟩
  have hip := matrixIdentity_265 (L2Filtration.IsOpposite.symm ihInProof_2) Finset.univ (u := fun γ => Λ.part γ (X γ))
    fun γ _ => L2Filtration.PairingsCancelOnSteps.symm (nonnegativeLeMax γ).1
  simp only [PairMemDomUpperData.FamImpl.mvPolynomialEqAeval]
  rw [hip, Finset.sum_eq_single z (fun γ _ hγ => (nonnegativeLeMax γ).2 hγ) (fun h => absurd (Finset.mem_univ z) h)]

theorem finrankIdentityGt (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {Γ : Type} {Z : MixedSampleSpace → Γ} {B : FamElimInrDepNilData} (hB : B.Is Z) {y : w.W.M.F}
    (hk : L2Filtration.PairingsCancelOnSteps (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) y) :
    L2Filtration.PairingsCancelOnSteps (w.resInProof p (B.top w.W)) (w.resInProof p (B.existsCharZeroIsAlgClosed w.W)) (w.resInProof p y) ∧
      conePairing (w.resInProof p y) (w.resInProof p (B.existsCharZeroIsAlgClosed w.W)) = conePairing y (B.existsCharZeroIsAlgClosed w.W) := by
  have ihInProof_2 : L2Filtration.IsOpposite (B.top w.W) (B.existsCharZeroIsAlgClosed w.W) := topInProof_6 w.toSubmoduleMaskElimMaskData B
  have htop : entropyFiltration w.W Z = B.top w.W := by
    simp only [entropyFiltration, FamElimInrDepNilData.top]
    rw [show Setoid.ker Z = B.existsArithmeticAbelianHeights from hB]
  have hpu : QuantitativeCondition w.toSubmoduleMaskElimMaskData (B.top w.W) := htop ▸ setoidKer_2 (h := w.toSubmoduleMaskElimMaskData) (FamElimInrDepNilData.Is.detLog hB)
  have hr := resTop w.toSubmoduleMaskElimMaskData p B 1
  simp only [one_smul] at hr
  refine ⟨(resEqMatrix w.toSubmoduleMaskElimMaskData p hpu (renamingConditionSubmodule B) ihInProof_2 ihInProof_2 hk hr).1, ?_⟩
  exact (resEqMatrix w.toSubmoduleMaskElimMaskData p (renamingConditionSubmodule B) hpu (L2Filtration.IsOpposite.symm ihInProof_2) (L2Filtration.IsOpposite.symm ihInProof_2) (L2Filtration.PairingsCancelOnSteps.symm hk)
    (L2Filtration.IsOpposite.symm hr)).2.1

theorem existsSubmoduleIndepEquiv {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    {X : ∀ γ, MixedSampleSpace → Γ γ} (hX : IsUniformLocal (fun o γ => X γ o)) (z : ν) :
    ∃ B : FamElimInrDepNilData, B.Is (X z) ∧ B.LocSetoidCondition (fun o (γ : {γ // γ ≠ z}) => X γ.1 o) := by
  have hu : IsUniformLocal (pairVariables (X z) (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :=
    ExportDependsOnTheory.submoduleIndep hX (Equiv.piSplitAt z Γ)
  obtain ⟨hUNotMemP, -, qParamInProof_5⟩ := indepIff.mp hu
  exact IsUniformLocal.rangeIdentity hUNotMemP qParamInProof_5

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.ValuationSubringAlgebraicNumbersNe_2.ZpowNonnegKerDefTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ValuationSubringAlgebraicNumbersNe_2

variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ} {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof}
  {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi'} {hLEquiv : L ≃ₐ[ℚ] L} (Bd : ValuationSubringAlgebraicNumbersNe_2 I hLEquiv)

theorem powIdentity_45 : ∃ B TrdegSubmoduleCondition matrixInProof_129 : FamElimInrDepNilData, (B.Is fun o => (Bd.D.divisorsImage.X o, Bd.D.divisorsImage.T₀ o, Bd.D.Y o)) ∧ TrdegSubmoduleCondition.Is Bd.D.divisorsImage.X ∧
    matrixInProof_129.Is Bd.D.Y ∧
    -realInProof ^ (-145 : ℤ) ≤ conePairing (w.resInProof p Bd.u') (w.resInProof p (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W)) ∧
    -(Bd.D.divisorsImageInr + realInProof ^ (-145 : ℤ)) ≤ conePairing (w.resInProof p (Bd.singleInProof Bd.D.c₀)) (w.resInProof p (matrixInProof_129.existsCharZeroIsAlgClosed w.W)) ∧
    L2Filtration.IsOpposite (w.resInProof p (B.top w.W)) (w.resInProof p (B.existsCharZeroIsAlgClosed w.W)) ∧
    L2Filtration.IsOpposite (w.resInProof p (TrdegSubmoduleCondition.top w.W)) (w.resInProof p (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W)) ∧
    L2Filtration.IsOpposite (w.resInProof p (matrixInProof_129.top w.W)) (w.resInProof p (matrixInProof_129.existsCharZeroIsAlgClosed w.W)) ∧
    L2Filtration.PairingsCancelOnSteps (w.resInProof p (matrixInProof_129.top w.W)) (w.resInProof p (matrixInProof_129.existsCharZeroIsAlgClosed w.W)) (w.resInProof p Bd.u') ∧
    L2Filtration.PairingsCancelOnSteps (w.resInProof p (TrdegSubmoduleCondition.top w.W)) (w.resInProof p (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W)) (w.resInProof p (Bd.singleInProof Bd.D.c₀)) := by
  classical
  obtain ⟨-, -, hX, hT₀, -, hUy, -, ha⟩ := Bd.hD
  have hY : Bd.D.Y = X y := hUy
  have hU : ∀ γ, IsUniformLocal (X γ) := (iffCardSubmoduleIndep.1 I.valuationIdentity_2).1
  have coefficientNormInProof : (1 : ℝ) ≤ realInProof := by linarith [K.hRealBound]
  have hT0Impl : (0 : ℝ) ≤ realInProof := by linarith
  obtain ⟨B, hB⟩ := IsUniformLocal.existsIndRangeIdentity I.valuationIdentity_2
  obtain ⟨TrdegSubmoduleCondition, hBX, hRangeGt⟩ := ZpowNonnegKerDefTheory.existsSubmoduleIndepEquiv I.valuationIdentity_2 x
  obtain ⟨matrixInProof_129, matrixInProof_88, hMatrixValuationIdentity⟩ := ZpowNonnegKerDefTheory.existsSubmoduleIndepEquiv I.valuationIdentity_2 y
  have hBt : B.Is fun o => (Bd.D.divisorsImage.X o, Bd.D.divisorsImage.T₀ o, Bd.D.Y o) := by
    rw [hY, hX, hT₀]
    show Setoid.ker _ = B.existsArithmeticAbelianHeights
    rw [← show Setoid.ker (fun o γ => X γ o) = B.existsArithmeticAbelianHeights from hB]
    ext o o'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      have h1 : X x o = X x o' := congrArg (fun t => t.1) h
      have h2 : ∀ γ : TopGoodCutEqnData x y, X γ.1 o = X γ.1 o' := fun γ => congrFun (congrArg (fun t => t.2.1) h) γ
      have h3 : X y o = X y o' := congrArg (fun t => t.2.2) h
      funext γ
      by_cases hγx : γ = x
      · subst hγx; exact h1
      · by_cases memIntegerIff : γ = y
        · subst memIntegerIff; exact h3
        · exact h2 ⟨γ, hγx, memIntegerIff⟩
    · intro h
      rw [Prod.mk.injEq]
      refine ⟨congrFun h x, ?_⟩
      exact Prod.ext (funext fun γ => congrFun h γ.1) (congrFun h y)
  have hxr : x ∉ Set.range (Function.update pos α₀ y) := by
    rintro ⟨α, hα⟩
    by_cases h : α = α₀
    · subst h; rw [Function.update_self] at hα; exact I.hxy hα.symm
    · rw [Function.update_of_ne h] at hα
      exact h (I.aEqB_7 (hα.trans I.hPosEqX.symm))
  have hu' : Bd.u' = Bd.famAlgebraicNumbers.mvPolynomialEqAeval X := rfl
  obtain ⟨hPart_6, hPart_5⟩ := ZpowNonnegKerDefTheory.topEqMatrix_3 w Bd.famAlgebraicNumbers hU x hBX hRangeGt
  obtain ⟨hMatrix_29, -⟩ := ZpowNonnegKerDefTheory.topEqMatrix_3 w Bd.famAlgebraicNumbers hU y matrixInProof_88 hMatrixValuationIdentity
  obtain ⟨hPart_7, -⟩ := ZpowNonnegKerDefTheory.topEqMatrix_3 w Λ hU x hBX hRangeGt
  obtain ⟨hMatrix_34, hMatrix_37⟩ := ZpowNonnegKerDefTheory.topEqMatrix_3 w Λ hU y matrixInProof_88 hMatrixValuationIdentity
  have hPart_3 := ZpowNonnegKerDefTheory.finrankIdentityGt w p hBX hPart_6
  have hMatrixIdentity_115 := ZpowNonnegKerDefTheory.finrankIdentityGt w p matrixInProof_88 hMatrix_29
  have hPart_2 := ZpowNonnegKerDefTheory.finrankIdentityGt w p hBX hPart_7
  have hMatrixIdentity_111 := ZpowNonnegKerDefTheory.finrankIdentityGt w p matrixInProof_88 hMatrix_34
  have ihInProof_2 : ∀ B' : FamElimInrDepNilData, L2Filtration.IsOpposite (w.resInProof p (B'.top w.W)) (w.resInProof p (B'.existsCharZeroIsAlgClosed w.W)) := fun B' => by
    have hr := resTop w.toSubmoduleMaskElimMaskData p B' 1
    simp only [one_smul] at hr
    exact hr
  have hBindLeSubmoduleZMod : bindInProof ≤ realInProof ^ (-145 : ℤ) := by
    have h1 : (sc.T ^ 5)⁻¹ = realInProof ^ (-150 : ℤ) := by
      rw [K.T_eq, ← pow_mul, zpow_neg]
      norm_cast
    have h2 : realInProof ^ (-150 : ℤ) ≤ realInProof ^ (-145 : ℤ) := zpow_le_zpow_right₀ coefficientNormInProof (by norm_num)
    linarith [I.hBindLePow]
  have sqrtLog_7 : radius (matrixInProof_129.top w.W) ^ 2 ≤ sc.T ^ 2 := by
    have htop : entropyFiltration w.W (X y) = matrixInProof_129.top w.W := by
      simp only [entropyFiltration, FamElimInrDepNilData.top]
      rw [show Setoid.ker (X y) = matrixInProof_129.existsArithmeticAbelianHeights from matrixInProof_88]
    rw [← htop, radius_sq_entropyFiltration_eq_entropy (W := w.W) (hU y).1, (hU y).H]
    have hcard : (Fintype.card (expIdentity w.D (AlgebraicNumbersImpl y)) : ℝ) = (AlgebraicNumbersImpl y : ℝ) ^ Fintype.card w.D := by
      simp [expIdentity, Fintype.card_fun, ZMod.card]
    rw [hcard, Real.log_pow]
    have hs := I.algebraicNumbers.2.2.2
    have relIndexInProof_2 : realInProof ≤ realInProof ^ (30 * 2) := le_self_pow₀ coefficientNormInProof (by norm_num)
    rw [K.T_eq, ← pow_mul]
    linarith
  have hMBound_7 : Bd.D.divisorsImageInr = PairMemDomUpperData.rangeIoi_11 sc a y := by
    simp only [NeZeroAlgebraicNumbersCurData.divisorsImageInr, PairMemDomUpperData.rangeIoi_11, ha]
    rfl
  have hx0 : Bd.famAlgebraicNumbers.part x (X x) = 0 := by rw [Bd.hPartEqZero x hxr]; rfl
  refine ⟨B, TrdegSubmoduleCondition, matrixInProof_129, hBt, hX ▸ hBX, hY ▸ matrixInProof_88, ?_, ?_, ihInProof_2 B, ihInProof_2 TrdegSubmoduleCondition, ihInProof_2 matrixInProof_129, ?_, ?_⟩
  · rw [hu', hPart_3.2, matrixIdentity, hPart_5, hx0, matrixEqZero]
    exact neg_nonpos.2 (zpow_nonneg hT0Impl _)
  · rw [Bd.singleIdentity_19, hMatrixIdentity_111.2, matrixIdentity, hMatrix_37, matrixIdentity, hMBound_7]
    have := Λ.neg_le y (X y) (hU y) matrixInProof_129 sqrtLog_7
    linarith
  · rw [hu']; exact hMatrixIdentity_115.1
  · rw [Bd.singleIdentity_19]; exact hPart_2.1

end ValuationSubringAlgebraicNumbersNe_2

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
