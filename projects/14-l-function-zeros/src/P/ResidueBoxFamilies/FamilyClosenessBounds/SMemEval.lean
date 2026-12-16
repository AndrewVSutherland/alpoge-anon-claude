module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.XIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.TruncatedTowers.MulBound2
public import P.ResidueGeometry.ResidueApproximation.ZModInr
public import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.LeSqrtPowLePowIffLeftTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q Q : ℕ} [NeZero q] [NeZero Q] {a : ℕ → ℝ → ℝ≥0}

theorem sMemEval {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {q' : ℕ} [NeZero q'] {δ : ℝ}
    (hTBound_2 : (100 : ℝ) ≤ sc.T) (he : 100 * sc.e * sc.T ≤ 1 / sc.T) (hLogBound_77 : Real.log Q ≤ sc.T / 2)
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q)
    (differentiableOnEqExp : Real.log (Fintype.card (ZMod Q × Γ)) ≤ sc.T)
    (J : w.AtTopMeasureCondition sc Q a) {ζ : NeZeroFamZModCellData w sc q a} {ζ' : NeZeroFamZModCellData w sc q' a} (hζ : NeZeroSubmoduleZModData ζ) (hζ' : NeZeroSubmoduleZModData ζ')
    {P : MixedSampleSpace → Γ} {X : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} {B₁ B' : MixedSampleSpace → ZMod Q}
    (iBInProof_2 : IsUniformLocal (pairVariables P X')) (evalInProof_31 : IsUniformLocal X) (hXc : IsDeterminedBy X (pairVariables P X'))
    (iBInProof : IsUniformLocal B₁) (indepInProof_57 : Indep B₁ (pairVariables P X')) (iBInProof_3 : IsUniformLocal B') (indepInProof_48 : Indep B' (pairVariables P X'))
    (hU : mvPolynomialPolynomial_2 B₁ (lieLeNorm X) = mvPolynomialPolynomial_2 B' (lieLeNorm X'))
    (hδ : dist (entropyFiltration w.A.toGaussianGeometry B₁ ⊞₂ entropyFiltration w.A.toGaussianGeometry P)
      (entropyFiltration w.A.toGaussianGeometry B' ⊞₂ entropyFiltration w.A.toGaussianGeometry P) ≤ δ) :
    dist (ζ.Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry P) (ζ'.Y X' ⊞₂ entropyFiltration w.A.toGaussianGeometry P) ≤
      2 / sc.T + 2 * δ +
        √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) := by
  classical
  set W := w.A.toGaussianGeometry with hW
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hValueNonneg : 0 ≤ δ := le_trans dist_nonneg hδ
  have hP : IsUniformLocal P := ExportDependsOnTheory.submoduleSubmoduleHA iBInProof_2
  have hX' : IsUniformLocal X' := ExportDependsOnTheory.submoduleHASubmodule iBInProof_2
  have hIndepEqIndepIff_16 : Indep P X' := ((indepIff).1 iBInProof_2).2.2
  have hIBInProof_3 : IsUniformLocal fun o => (B₁ o, X o) :=
    (indepIff).2 ⟨iBInProof, evalInProof_31, Indep.mono indepInProof_57 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) hXc⟩
  have hIBInProof_4 : IsUniformLocal fun o => (B' o, X' o) :=
    (indepIff).2 ⟨iBInProof_3, hX', Indep.mono indepInProof_48 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective_2 P X')⟩
  have h1 := ζ.cell Q hQ hLogBound_77 J B₁ X hIBInProof_3
  have h2 := ζ'.cell Q hQ' hLogBound_77 J B' X' hIBInProof_4
  rw [hU] at h1
  set U : MixedSampleSpace → ZMod Q := mvPolynomialPolynomial_2 B' (lieLeNorm X') with continuousLinearEquivInProof
  have hByIdentity_548 : IsDeterminedBy U (pairVariables B' X') := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [U, mvPolynomialPolynomial_2, lieLeNorm, h1, h2]
  have hIndepEqIndepIff_15 : Indep B' X' := ((indepIff).1 hIBInProof_4).2.2
  have hAddGt : IsUniformLocal U :=
    (Indep.mvPolynomialDvdAeval iBInProof_3 hIndepEqIndepIff_15 fun x : ZMod q' => Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have hAddLeZ : Indep (pairVariables B' X') P := by
    have h0 : Indep B' (pairVariables X' P) := Indep.mono indepInProof_48 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (by
      intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      simp only [pairVariables, h1, h2])
    exact (Indep.elimInProof h0 hIndepEqIndepIff_16.symm).1
  have hCardEqCardLeUniv_2 : Indep U P := Indep.mono hAddLeZ hByIdentity_548 (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  have hIndepIdentity_51 : Indep B₁ P := Indep.mono indepInProof_57 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective P X')
  have hIndepIdentity_4 : Indep B' P := Indep.mono indepInProof_48 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective P X')
  have hIndepIdentity_136 : Indep X B₁ := Indep.mono indepInProof_57.symm hXc (ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  have hIndepIdentity_159 : Indep X' B' := hIndepEqIndepIff_15.symm
  have hSubmoduleMatrixEqFix_9 : IsFixedByStabilizer (pairVariables P X') (ζ.Y X) := submoduleMatrix_45 hXc (ζ.fix X evalInProof_31)
  have mvPolynomialPowerSeries : IsFixedByStabilizer P (entropyFiltration W P) := submoduleMatrix_3 hP.1
  have hSubmoduleMatrixEqSubmodule_5 : IsFixedByStabilizer (pairVariables P X') (entropyFiltration W P) := submoduleMatrix_45 (ExportDependsOnTheory.submoduleInjective P X') mvPolynomialPowerSeries
  have hSubmoduleMatrixEqSubmodule_3 : IsFixedByStabilizer (pairVariables P X') (ζ'.Y X') := submoduleMatrix_45 (ExportDependsOnTheory.submoduleInjective_2 P X') (ζ'.fix X' hX')
  have hAddIdentity_50 : IsFixedByStabilizer B₁ (entropyFiltration W B₁) := submoduleMatrix_3 iBInProof.1
  have hByIdentity_127 : IsFixedByStabilizer B' (entropyFiltration W B') := submoduleMatrix_3 iBInProof_3.1
  have hSubmoduleMatrixEqFix_5 : IsFixedByStabilizer (pairVariables B' X') (J.Y U) := submoduleMatrix_45 hByIdentity_548 (J.fix U hAddGt)
  have hSubmoduleMatrixEqSubmodule_7 : IsFixedByStabilizer (pairVariables B' X') (entropyFiltration W B') := submoduleMatrix_45 (ExportDependsOnTheory.submoduleInjective B' X') hByIdentity_127
  have hMeanIdentity : (ζ.Y X).firstMoment = 0 := ζ.mean X evalInProof_31
  have hMeanIdentity_8 : (ζ'.Y X').firstMoment = 0 := ζ'.mean X' hX'
  have prodApply : (J.Y U).firstMoment = 0 := J.mean U hAddGt
  have mZ : (entropyFiltration W P).firstMoment = 0 := valueEqZero_63 P hP.1
  have hIBInProof_5 : (entropyFiltration W B').firstMoment = 0 := valueEqZero_63 B' iBInProof_3.1
  have nN : ∀ y : w.A.M.F, y.firstMoment = 0 → IsPolarToInvariants y := fun y h => matrixCondition_2 h
  have hAddIdentityIdentity_4 : ∀ x y : w.A.M.F, (x ⊞₂ y).firstMoment = x.firstMoment + y.firstMoment := fun x y => L2Filtration.addIdentity x y
  have hIBInProof_2 := nN _ hMeanIdentity
  have hIBInProof_8 := nN _ hMeanIdentity_8
  have hInsertEqImage := nN _ prodApply
  have iZ := nN _ mZ
  have iB' := nN _ hIBInProof_5
  have i1Impl : IsPolarToInvariants (ζ.Y X ⊞₂ entropyFiltration W P) := nN _ (by rw [hAddIdentityIdentity_4, hMeanIdentity, mZ]; ring)
  have i2Impl : IsPolarToInvariants (ζ'.Y X' ⊞₂ entropyFiltration W P) := nN _ (by rw [hAddIdentityIdentity_4, hMeanIdentity_8, mZ]; ring)
  have oneBound_20 : IsPolarToInvariants ((ζ.Y X ⊞₂ entropyFiltration W P) ⊞₂ (ζ'.Y X' ⊞₂ entropyFiltration W P)) :=
    nN _ (by rw [hAddIdentityIdentity_4, hAddIdentityIdentity_4, hAddIdentityIdentity_4, hMeanIdentity, hMeanIdentity_8, mZ]; ring)
  have hMatrixConditionIdentity_32 : IsPolarToInvariants (J.Y U ⊞₂ entropyFiltration W B') := nN _ (by rw [hAddIdentityIdentity_4, prodApply, hIBInProof_5]; ring)
  have hMatrixConditionIdentity_54 : IsPolarToInvariants (J.Y U ⊞₂ 0) := by rw [boxEqTop]; exact hInsertEqImage
  have i0 : IsPolarToInvariants (0 : w.A.M.F) := nN _ (by rw [L2Filtration.valueEqZero_6])
  have hIndepIdentity_135 : Indep (pairVariables P X') B₁ := indepInProof_57.symm
  have hUnivEqBy_2 : Indep (pairVariables P X') B' := indepInProof_48.symm
  have submoduleMatrix := distIdentity_2 (W := W) hIndepIdentity_135 i1Impl i2Impl oneBound_20 (ShareDistSmulTheory.submoduleMatrixGt hSubmoduleMatrixEqFix_9 hSubmoduleMatrixEqSubmodule_5) (ShareDistSmulTheory.submoduleMatrixGt hSubmoduleMatrixEqSubmodule_3 hSubmoduleMatrixEqSubmodule_5) hAddIdentity_50 hAddIdentity_50
  have N2 := (distIdentity_2 (W := W) hIndepIdentity_135 hIBInProof_2 iZ i1Impl hSubmoduleMatrixEqFix_9 hSubmoduleMatrixEqSubmodule_5 hAddIdentity_50 (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 B₁)).2.2
  have onePoint_2 := distIdentity_2 (W := W) hAddLeZ hInsertEqImage iB' hMatrixConditionIdentity_32 hSubmoduleMatrixEqFix_5 hSubmoduleMatrixEqSubmodule_7 (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 P) mvPolynomialPowerSeries
  have AlgebraicNumbersIsCMCondition_2 := (distIdentity_2 (W := W) hUnivEqBy_2 hIBInProof_8 iZ i2Impl hSubmoduleMatrixEqSubmodule_3 hSubmoduleMatrixEqSubmodule_5 hByIdentity_127 (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 B')).2.2
  have SubmoduleSubmonoidMatrixCondition := (distIdentity_2 (W := W) hUnivEqBy_2 hIBInProof_8 iZ i2Impl hSubmoduleMatrixEqSubmodule_3 hSubmoduleMatrixEqSubmodule_5 (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 B') hByIdentity_127).2.2
  have hMinInProof := (distIdentity_2 (W := W) hIndepIdentity_135 hIBInProof_8 iZ i2Impl hSubmoduleMatrixEqSubmodule_3 hSubmoduleMatrixEqSubmodule_5 (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 B₁) hAddIdentity_50).2.2
  have SubmoduleSubmonoidMatrixCondition_4 := (distIdentity_2 (W := W) hCardEqCardLeUniv_2 hInsertEqImage i0 hMatrixConditionIdentity_54 (J.fix U hAddGt) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 U) (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 P) mvPolynomialPowerSeries).2.1
  simp only [boxEqTop, xIdentity] at N2 onePoint_2 AlgebraicNumbersIsCMCondition_2 SubmoduleSubmonoidMatrixCondition hMinInProof SubmoduleSubmonoidMatrixCondition_4
  rw [dist_self] at submoduleMatrix
  have iooCarrier_6 : conePairing (J.Y U) (entropyFiltration W P) = 0 := by rw [SubmoduleSubmonoidMatrixCondition_4, matrixEqZero_2, matrixEqZero]; ring
  have argumentInProof_8 : conePairing (J.Y U) (entropyFiltration W B' ⊞₂ entropyFiltration W P) = conePairing (J.Y U) (entropyFiltration W B') := by
    rw [onePoint_2.2.1, matrixEqZero_2]; ring
  have hJn := J.rangeIoiLeMul w hAddGt
  have hIdealEqBy_2 := J.filterLeB w hAddGt
  have hIsPrimitiveRootEqPowOfCoprime := hζ.powEqFinrank X evalInProof_31
  have hHXIdentity_4 := hζ'.powEqFinrank X' hX'
  have hiTImpl : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hTBound_2
  have hMulEqGcongr_6 : 2 * √sc.T ≤ 2 * √(2 * sc.T) := by gcongr; linarith
  have hsq2 : (2 * √(2 * sc.T)) ^ 2 = 8 * sc.T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hJ2 : radius (J.Y U) ^ 2 ≤ 4 * sc.T := by
    have := pow_le_pow_left₀ (valueNonneg _) hIdealEqBy_2 2
    rw [mul_pow, Real.sq_sqrt hT0Impl.le] at this
    linarith
  have realInProof_56 : radius (J.Y U) ≤ 2 * √(2 * sc.T) := hIdealEqBy_2.trans hMulEqGcongr_6
  have hMulLeOne_7 : radius (ζ.Y X) ≤ 2 * √(2 * sc.T) := by
    have : radius (ζ.Y X) ^ 2 ≤ (2 * √(2 * sc.T)) ^ 2 := by
      rw [hsq2]
      have a1 := abs_le.1 hJn
      have a2 := abs_le.1 hIsPrimitiveRootEqPowOfCoprime
      linarith
    exact (pow_le_pow_iff_left₀ (valueNonneg _) (by positivity) two_ne_zero).1 this
  have hMulEqBy_118 : radius (ζ'.Y X') ≤ 2 * √(2 * sc.T) := by
    have : radius (ζ'.Y X') ^ 2 ≤ (2 * √(2 * sc.T)) ^ 2 := by
      rw [hsq2]
      have a1 := abs_le.1 hJn
      have a2 := abs_le.1 hHXIdentity_4
      linarith
    exact (pow_le_pow_iff_left₀ (valueNonneg _) (by positivity) two_ne_zero).1 this
  have hn1 : |radius (J.Y U) ^ 2 - radius (ζ.Y X) ^ 2| ≤ 2 / sc.T := by
    have a1 := abs_le.1 hJn
    have a2 := abs_le.1 hIsPrimitiveRootEqPowOfCoprime
    have hPowEqLeTrans_3 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, hPowEqLeTrans_3]
    constructor <;> linarith
  have hn2 : |radius (J.Y U) ^ 2 - radius (ζ'.Y X') ^ 2| ≤ 2 / sc.T := by
    have a1 := abs_le.1 hJn
    have a2 := abs_le.1 hHXIdentity_4
    have hPowEqLeTrans_3 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, hPowEqLeTrans_3]
    constructor <;> linarith
  have hAevalIdentity_37 : ∀ V : MixedSampleSpace → ZMod Q, Loc V → H V ≤ 2 * sc.T := fun V hV =>
    (ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.logBound_28 hV).trans (by rw [ZMod.card]; linarith)
  have R1Impl := ArtinLSeries.MatrixDimDimData.matrixSqrt W iBInProof.1 evalInProof_31.1 hIndepIdentity_136 prodApply hMeanIdentity hIBInProof_2 (ζ.fix X evalInProof_31) (hAevalIdentity_37 B₁ iBInProof.1) realInProof_56 hMulLeOne_7 h1 hn1
  have R2Impl := ArtinLSeries.MatrixDimDimData.matrixSqrt W iBInProof_3.1 hX'.1 hIndepIdentity_159 prodApply hMeanIdentity_8 hIBInProof_8 (ζ'.fix X' hX') (hAevalIdentity_37 B' iBInProof_3.1) realInProof_56 hMulEqBy_118
    h2 hn2
  have hMatrixIdentityIdentity_4 := (entropyFiltration_pair_and_orthogonal_of_indep (W := W) hIndepIdentity_51).1
  have hMatrixIdentityIdentity_5 := (entropyFiltration_pair_and_orthogonal_of_indep (W := W) hIndepIdentity_4).1
  have hIndepIffIdentity_18 : IsUniformLocal (pairVariables B' P) := (indepIff).2 ⟨iBInProof_3, hP, hIndepIdentity_4⟩
  have hIndepIffIdentity_31 : IsUniformLocal (pairVariables B₁ P) := (indepIff).2 ⟨iBInProof, hP, hIndepIdentity_51⟩
  have hMaxEqMaxLe : ∀ V : MixedSampleSpace → ZMod Q, Loc (pairVariables V P) → radius (entropyFiltration W (pairVariables V P)) ≤ √sc.T := by
    intro V hV
    rw [Real.le_sqrt (valueNonneg _) hT0Impl.le, radius_sq_entropyFiltration_eq_entropy hV]
    exact (ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.logBound_28 hV).trans differentiableOnEqExp
  have hIBInProof_6 : radius (entropyFiltration W B₁ ⊞₂ entropyFiltration W P) ≤ √sc.T := by rw [← hMatrixIdentityIdentity_4]; exact hMaxEqMaxLe B₁ hIndepIffIdentity_31.1
  have hNLeAdd : radius (entropyFiltration W B' ⊞₂ entropyFiltration W P) ≤ √sc.T := by rw [← hMatrixIdentityIdentity_5]; exact hMaxEqMaxLe B' hIndepIffIdentity_18.1
  have hIBInProof_7 := matrixLeDist_4 (J.Y U) (entropyFiltration W B₁ ⊞₂ entropyFiltration W P) (entropyFiltration W B' ⊞₂ entropyFiltration W P)
  have hΔ : conePairing (J.Y U) (entropyFiltration W B₁ ⊞₂ entropyFiltration W P) - conePairing (J.Y U) (entropyFiltration W B' ⊞₂ entropyFiltration W P) ≤ δ * (6 * √sc.T) := by
    have hfac : 2 * radius (J.Y U) + radius (entropyFiltration W B₁ ⊞₂ entropyFiltration W P) + radius (entropyFiltration W B' ⊞₂ entropyFiltration W P) ≤ 6 * √sc.T := by
      linarith
    have hLogIdentity_29 : 0 ≤ 2 * radius (J.Y U) + radius (entropyFiltration W B₁ ⊞₂ entropyFiltration W P) + radius (entropyFiltration W B' ⊞₂ entropyFiltration W P) := by
      have := valueNonneg (J.Y U)
      have := valueNonneg (entropyFiltration W B₁ ⊞₂ entropyFiltration W P)
      have := valueNonneg (entropyFiltration W B' ⊞₂ entropyFiltration W P)
      linarith
    exact hIBInProof_7.trans (mul_le_mul hδ hfac hLogIdentity_29 hValueNonneg)
  have hreg := distLeMatrix_15 (J.Y U) (entropyFiltration W B₁) (entropyFiltration W P)
  have hAbsLeIdentity_15 := abs_le.1 R1Impl
  have hAbsLeIdentity_23 := abs_le.1 R2Impl
  have hr2Impl : dist ((J.Y U ⊞₂ entropyFiltration W B₁) ⊞₂ entropyFiltration W P) (J.Y U ⊞₂ (entropyFiltration W B₁ ⊞₂ entropyFiltration W P)) ^ 2 ≤
      2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T)) := by
    rw [argumentInProof_8] at hΔ
    linarith [hAbsLeIdentity_15.1, hAbsLeIdentity_23.2, iooCarrier_6]
  have hr : dist ((J.Y U ⊞₂ entropyFiltration W B₁) ⊞₂ entropyFiltration W P) (J.Y U ⊞₂ (entropyFiltration W B₁ ⊞₂ entropyFiltration W P)) ≤
      √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hr2Impl)
  have hDistEqBy_42 : dist ((ζ.Y X ⊞₂ entropyFiltration W B₁) ⊞₂ entropyFiltration W P) ((J.Y U ⊞₂ entropyFiltration W B₁) ⊞₂ entropyFiltration W P) ≤ 1 / sc.T := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    exact h1
  have hDistEqBy_41 : dist (J.Y U ⊞₂ (entropyFiltration W B₁ ⊞₂ entropyFiltration W P)) (J.Y U ⊞₂ (entropyFiltration W B' ⊞₂ entropyFiltration W P)) ≤ δ := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, zero_add]
    exact hδ
  have hDistEqBy_33 : dist ((J.Y U ⊞₂ entropyFiltration W B') ⊞₂ entropyFiltration W P) ((ζ'.Y X' ⊞₂ entropyFiltration W B') ⊞₂ entropyFiltration W P) ≤ 1 / sc.T := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2
  have hDistEqBy_36 : dist ((ζ'.Y X' ⊞₂ entropyFiltration W P) ⊞₂ entropyFiltration W B') ((ζ'.Y X' ⊞₂ entropyFiltration W P) ⊞₂ entropyFiltration W B₁) ≤ δ := by
    rw [← SubmoduleSubmonoidMatrixCondition, ← hMinInProof]
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, zero_add, boxMidIdentityEq (entropyFiltration W P) (entropyFiltration W B'), boxMidIdentityEq (entropyFiltration W P) (entropyFiltration W B₁), dist_comm]
    exact hδ
  have coeffInProof_52 : dist ((ζ.Y X ⊞₂ entropyFiltration W P) ⊞₂ entropyFiltration W B₁) ((ζ'.Y X' ⊞₂ entropyFiltration W P) ⊞₂ entropyFiltration W B₁) ≤
      2 / sc.T + 2 * δ +
        √(2 * (2 * ((2 / sc.T + 1 / sc.T * (6 * √(2 * sc.T) + 1 / sc.T)) / 2) + δ * (6 * √sc.T))) := by
    rw [← N2]
    have t1 := dist_triangle ((ζ.Y X ⊞₂ entropyFiltration W B₁) ⊞₂ entropyFiltration W P) ((J.Y U ⊞₂ entropyFiltration W B₁) ⊞₂ entropyFiltration W P)
      ((ζ'.Y X' ⊞₂ entropyFiltration W P) ⊞₂ entropyFiltration W B₁)
    have t2 := dist_triangle ((J.Y U ⊞₂ entropyFiltration W B₁) ⊞₂ entropyFiltration W P) (J.Y U ⊞₂ (entropyFiltration W B₁ ⊞₂ entropyFiltration W P))
      ((ζ'.Y X' ⊞₂ entropyFiltration W P) ⊞₂ entropyFiltration W B₁)
    have t3Impl := dist_triangle (J.Y U ⊞₂ (entropyFiltration W B₁ ⊞₂ entropyFiltration W P)) (J.Y U ⊞₂ (entropyFiltration W B' ⊞₂ entropyFiltration W P))
      ((ζ'.Y X' ⊞₂ entropyFiltration W P) ⊞₂ entropyFiltration W B₁)
    have univPiFinset := dist_triangle ((J.Y U ⊞₂ entropyFiltration W B') ⊞₂ entropyFiltration W P) ((ζ'.Y X' ⊞₂ entropyFiltration W B') ⊞₂ entropyFiltration W P)
      ((ζ'.Y X' ⊞₂ entropyFiltration W P) ⊞₂ entropyFiltration W B₁)
    rw [onePoint_2.2.2] at t3Impl hDistEqBy_41
    rw [AlgebraicNumbersIsCMCondition_2] at univPiFinset hDistEqBy_33
    rw [show 2 / sc.T + 2 * δ = 1 / sc.T + δ + 1 / sc.T + δ by ring]
    linarith
  have hd := dist_nonneg (x := ζ.Y X ⊞₂ entropyFiltration W P) (y := ζ'.Y X' ⊞₂ entropyFiltration W P)
  have hd' := dist_nonneg (x := (ζ.Y X ⊞₂ entropyFiltration W P) ⊞₂ entropyFiltration W B₁) (y := (ζ'.Y X' ⊞₂ entropyFiltration W P) ⊞₂ entropyFiltration W B₁)
  have hsq : dist (ζ.Y X ⊞₂ entropyFiltration W P) (ζ'.Y X' ⊞₂ entropyFiltration W P) ^ 2 ≤
      dist ((ζ.Y X ⊞₂ entropyFiltration W P) ⊞₂ entropyFiltration W B₁) ((ζ'.Y X' ⊞₂ entropyFiltration W P) ⊞₂ entropyFiltration W B₁) ^ 2 := by
    exact le_of_eq (by rw [submoduleMatrix.1]; ring)
  exact ((pow_le_pow_iff_left₀ hd hd' two_ne_zero).1 hsq).trans coeffInProof_52

end ArtinLSeries.ResidueFamilyEstimates.LeSqrtPowLePowIffLeftTheory
