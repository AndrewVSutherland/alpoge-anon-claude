module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.HXApprox
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.DistIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.FxSubRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.InvLeInvAddLeftTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {a b : ℕ → ℝ → ℝ≥0}


private theorem distLeAdd_53 (hab : ∀ m μ, a m μ ≤ b m μ) {Q q Q₂ : ℕ} [NeZero Q] [NeZero q]
    [NeZero Q₂] (Jb : w.AtTopMeasureCondition sc Q b) (J₂ : w.AtTopMeasureCondition sc Q₂ a) {ζ : NeZeroFamZModCellData w sc q b}
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T / 2) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (hT : TendstoNhdsCondition sc) {Z : MixedSampleSpace → ZMod Q₂} {X : MixedSampleSpace → ZMod q} (setoidInProof_19 : IsUniformLocal (pairVariables Z X)) :
    dist (J₂.Y Z ⊞₂ ζ.Y X) (J₂.Y (mvPolynomialPolynomial_2 Z (lieLeNorm X)) ⊞₂ ζ.Y X) ≤
      2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) + (20 * sc.e + 20 * (4 / sc.T)) := by
  classical
  obtain ⟨hZImpl, hX, hIndepIff_29⟩ := indepIff.1 setoidInProof_19
  obtain ⟨B, hB, hZModLoc_3⟩ := isRatLeSqrt (ZMod Q) (Loc.evalEqZero hZImpl.1 hX.1)
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hCastPosIdentity_3 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have hBX : Indep B X := Indep.mono hZModLoc_3 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective_2 Z X)
  have hIndepIdentity_119 : Indep Z (pairVariables B X) := (Indep.elimInProof hZModLoc_3 hIndepIff_29).2
  have hIndepIffIdentity_6 : IsUniformLocal (pairVariables B X) := indepIff.2 ⟨hB, hX, hBX⟩
  obtain ⟨hCuImpl, -⟩ := Indep.mvPolynomialDvdAeval hB hBX fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
  set C : MixedSampleSpace → ZMod Q := mvPolynomialPolynomial_2 B (lieLeNorm X) with hvalidInProof
  have hByIdentity_445 : IsDeterminedBy C (pairVariables B X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [C, mvPolynomialPolynomial_2, lieLeNorm, h1, h2]
  obtain ⟨hIndepZMod_3, hIndepZMod_2⟩ := Indep.mvPolynomialDvdAeval hZImpl hIndepIdentity_119 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.2.val : ℤ)) : ZMod Q₂)
  set addSubgroupSized : MixedSampleSpace → ZMod Q₂ := mvPolynomialPolynomial_2 Z (lieLeNorm X) with submoduleZMod_165
  have hIndepIdentity_117 : Indep addSubgroupSized (pairVariables B X) := hIndepZMod_2
  have hByIdentity_833 : IsDeterminedBy addSubgroupSized (pairVariables Z X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [addSubgroupSized, mvPolynomialPolynomial_2, lieLeNorm, h1, h2]
  obtain ⟨hValuationEqOne, hDi⟩ := Indep.mvPolynomialDvdAeval hIndepZMod_3 hIndepIdentity_117 fun p : ZMod Q × ZMod q =>
    Equiv.subRight (((((p.1 + (((p.2.val : ℤ)) : ZMod Q)).val : ℤ)) : ZMod Q₂))
  set D : MixedSampleSpace → ZMod Q₂ := fun ω => addSubgroupSized ω - (((C ω).val : ℤ) : ZMod Q₂) with discrInProof_5
  have hDistLast : Indep D (pairVariables B X) := hDi
  have hIsUnitIdentity : IsUniformLocal D := hValuationEqOne
  have nextCoeffInProof : Indep D C := Indep.mono hDistLast (ExportDependsOnTheory.submoduleInjectiveSubmodule _) hByIdentity_445
  have hbal : Indep D B := Indep.mono hDistLast (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective B X)
  have hIndepIffIdentity_45 : IsUniformLocal (pairVariables D C) := indepIff.2 ⟨hIsUnitIdentity, hCuImpl, nextCoeffInProof⟩
  have hIndep : mvPolynomialPolynomial_2 D (lieLeNorm C) = addSubgroupSized := by
    funext ω
    simp only [mvPolynomialPolynomial_2, lieLeNorm, D]
    ring
  obtain ⟨squarefreeInProof_10, hEi⟩ := Indep.mvPolynomialDvdAeval hIsUnitIdentity hDistLast fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set infinitePlaceInProof : ZMod Q → ℤ := fun x => (x.val : ℤ) with hInfinitePlaceNonneg
  set E : MixedSampleSpace → ZMod Q₂ := mvPolynomialPolynomial_2 D (infinitePlaceInProof ∘ B) with polynomialAeval_29
  have hIndepIdentity_71 : Indep E (pairVariables B X) := hEi
  have hScIdentity_7 : IsUniformLocal E := squarefreeInProof_10
  set MvPolynomialSubringCondition_2 := entropyFiltration w.A.toGaussianGeometry B with distCone
  have hArtinLSeriesIdentity_21 : MvPolynomialSubringCondition_2.firstMoment = 0 := ArtinLSeries.FamilyOperations.valueEqZero_63 B hB.1
  have hSubmoduleMatrixEqSubmodule_6 : IsFixedByStabilizer (pairVariables B X) MvPolynomialSubringCondition_2 := LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 (ExportDependsOnTheory.submoduleInjective B X) (submoduleMatrix_3 hB.1)
  have hPrimeIdentity : IsFixedByStabilizer (pairVariables B X) (ζ.Y X) := LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 (ExportDependsOnTheory.submoduleInjective_2 B X) (ζ.fix X hX)
  have hSubmoduleMatrixEqFix_7 : IsFixedByStabilizer (pairVariables B X) (Jb.Y C) := LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 hByIdentity_445 (Jb.fix C hCuImpl)
  have aIdentity_5 : IsFixedByStabilizer (pairVariables Z X) (J₂.Y Z ⊞₂ ζ.Y X) :=
    ShareDistSmulTheory.submoduleMatrixGt (LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 (ExportDependsOnTheory.submoduleInjective Z X) (J₂.fix Z hZImpl))
      (LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 (ExportDependsOnTheory.submoduleInjective_2 Z X) (ζ.fix X hX))
  have hSubmoduleMatrixIdentity_112 : IsFixedByStabilizer (pairVariables Z X) (J₂.Y addSubgroupSized ⊞₂ ζ.Y X) :=
    ShareDistSmulTheory.submoduleMatrixGt (LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 hByIdentity_833 (J₂.fix addSubgroupSized hIndepZMod_3))
      (LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 (ExportDependsOnTheory.submoduleInjective_2 Z X) (ζ.fix X hX))
  have valuationBoundEqInr : (J₂.Y Z ⊞₂ ζ.Y X).firstMoment = 0 := by rw [L2Filtration.addIdentity, J₂.mean Z hZImpl, ζ.mean X hX]; ring
  have valuationBoundEqPderiv : (J₂.Y addSubgroupSized ⊞₂ ζ.Y X).firstMoment = 0 := by rw [L2Filtration.addIdentity, J₂.mean addSubgroupSized hIndepZMod_3, ζ.mean X hX]; ring
  have c1 := distIdentity_89 (w := w) hZModLoc_3.symm valuationBoundEqInr valuationBoundEqPderiv aIdentity_5 hSubmoduleMatrixIdentity_112 (submoduleMatrix_3 hB.1)
  rw [← c1]
  have r1 : (J₂.Y Z ⊞₂ ζ.Y X) ⊞₂ MvPolynomialSubringCondition_2 = J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ MvPolynomialSubringCondition_2) :=
    matrixConditionMatrixConditionEq hIndepIdentity_119 (J₂.mean Z hZImpl) (J₂.fix Z hZImpl) hPrimeIdentity hSubmoduleMatrixEqSubmodule_6
  have r2 : (J₂.Y addSubgroupSized ⊞₂ ζ.Y X) ⊞₂ MvPolynomialSubringCondition_2 = J₂.Y addSubgroupSized ⊞₂ (ζ.Y X ⊞₂ MvPolynomialSubringCondition_2) :=
    matrixConditionMatrixConditionEq hIndepIdentity_117 (J₂.mean addSubgroupSized hIndepZMod_3) (J₂.fix addSubgroupSized hIndepZMod_3) hPrimeIdentity hSubmoduleMatrixEqSubmodule_6
  rw [r1, r2]
  have hcell : dist (Jb.Y C ⊞₂ MvPolynomialSubringCondition_2) (ζ.Y X ⊞₂ MvPolynomialSubringCondition_2) ≤ 1 / sc.T := ζ.cell Q hQ hLogLePow_11 Jb B X hIndepIffIdentity_6
  have s1 : dist (J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ MvPolynomialSubringCondition_2)) (J₂.Y Z ⊞₂ (Jb.Y C ⊞₂ MvPolynomialSubringCondition_2)) ≤ 1 / sc.T := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, zero_add, dist_comm]; exact hcell
  have s2 : dist (J₂.Y addSubgroupSized ⊞₂ (Jb.Y C ⊞₂ MvPolynomialSubringCondition_2)) (J₂.Y addSubgroupSized ⊞₂ (ζ.Y X ⊞₂ MvPolynomialSubringCondition_2)) ≤ 1 / sc.T := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, zero_add]; exact hcell
  have hMapSubLeIdentity : (Q : ℝ) * sc.T ^ 4 ≤ Q₂ := by
    have : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have t1 : J₂.Y addSubgroupSized ⊞₂ (Jb.Y C ⊞₂ MvPolynomialSubringCondition_2) = (J₂.Y addSubgroupSized ⊞₂ Jb.Y C) ⊞₂ MvPolynomialSubringCondition_2 :=
    (matrixConditionMatrixConditionEq hIndepIdentity_117 (J₂.mean addSubgroupSized hIndepZMod_3) (J₂.fix addSubgroupSized hIndepZMod_3) hSubmoduleMatrixEqFix_7 hSubmoduleMatrixEqSubmodule_6).symm
  have hsh := distLeAdd_45 hT J₂ Jb hab hIndepIffIdentity_45 hMapSubLeIdentity
  rw [hIndep] at hsh
  have t2 : dist ((J₂.Y addSubgroupSized ⊞₂ Jb.Y C) ⊞₂ MvPolynomialSubringCondition_2) ((J₂.Y D ⊞₂ Jb.Y C) ⊞₂ MvPolynomialSubringCondition_2) ≤ 24 * sc.e + 16 / sc.T := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact hsh
  have t3Impl : (J₂.Y D ⊞₂ Jb.Y C) ⊞₂ MvPolynomialSubringCondition_2 = (J₂.Y D ⊞₂ MvPolynomialSubringCondition_2) ⊞₂ Jb.Y C := by
    rw [matrixConditionMatrixConditionEq hDistLast (J₂.mean D hIsUnitIdentity) (J₂.fix D hIsUnitIdentity) hSubmoduleMatrixEqFix_7 hSubmoduleMatrixEqSubmodule_6, boxMidIdentityEq (Jb.Y C) MvPolynomialSubringCondition_2,
      ← matrixConditionMatrixConditionEq hDistLast (J₂.mean D hIsUnitIdentity) (J₂.fix D hIsUnitIdentity) hSubmoduleMatrixEqSubmodule_6 hSubmoduleMatrixEqFix_7]
  obtain ⟨hs1, hs2Impl, hEquivIdentity⟩ := expLePow hQ₂
  have independentInProof_2 : H B ≤ sc.G := by
    have h1 := ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.logBound_28 hB.1
    rw [ZMod.card] at h1
    linarith [sc.maxBound]
  have hκ : ∀ c : ZMod Q, |((infinitePlaceInProof c : ℤ) : ℝ)| ≤ (Q : ℝ) / Q₂ * Q₂ := by
    intro c
    rw [div_mul_cancel₀ _ hCastPosIdentity_3.ne', hInfinitePlaceNonneg]
    simp only [Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt c).le
  have hparImpl := ZeroFreeHalfPlane.PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_4 w J₂ hIsUnitIdentity hB.1 hbal independentInProof_2 infinitePlaceInProof hs1 hκ
  have hfp := leTransPowLePowRightLe_2 hT hs2Impl hEquivIdentity
  have univPiFinset : dist ((J₂.Y D ⊞₂ MvPolynomialSubringCondition_2) ⊞₂ Jb.Y C) ((J₂.Y E ⊞₂ MvPolynomialSubringCondition_2) ⊞₂ Jb.Y C) ≤ 50 * sc.e + 20 * (4 / sc.T) := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    refine hparImpl.trans ?_
    linarith
  have ltOfLeOfNeSubAddCancel : (J₂.Y E ⊞₂ MvPolynomialSubringCondition_2) ⊞₂ Jb.Y C = J₂.Y E ⊞₂ (Jb.Y C ⊞₂ MvPolynomialSubringCondition_2) := by
    rw [matrixConditionMatrixConditionEq hIndepIdentity_71 (J₂.mean E hScIdentity_7) (J₂.fix E hScIdentity_7) hSubmoduleMatrixEqSubmodule_6 hSubmoduleMatrixEqFix_7, boxMidIdentityEq MvPolynomialSubringCondition_2 (Jb.Y C)]
  have hByIdentity_565 : ∀ ω, |((lieLeNorm X ω : ℤ) : ℝ)| ≤ (q : ℝ) := by
    intro ω
    simp only [lieLeNorm, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt (X ω)).le
  have hIndepIdentity_50 : Indep B (lieLeNorm X) := Indep.mono hBX (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (by
    intro ω ω' h; simp only [lieLeNorm, h])
  have hInrGt_2 := submoduleZModLePow hB hIndepIdentity_50 hByIdentity_565
  have hEZ : ∀ ω, lieLeNorm C ω = lieLeNorm B ω + lieLeNorm X ω → E ω = Z ω := by
    intro ω hω
    have hScIdentity_4 : (((C ω).val : ℤ) : ZMod Q₂) = (((B ω).val : ℤ) : ZMod Q₂) + (((X ω).val : ℤ) : ZMod Q₂) := by
      have := congrArg (fun z : ℤ => (z : ZMod Q₂)) hω
      simpa [lieLeNorm] using this
    simp only [E, D, addSubgroupSized, mvPolynomialPolynomial_2, lieLeNorm, Function.comp, infinitePlaceInProof]
    rw [hScIdentity_4]
    ring
  have hByIdentity_474 : eventProbability (fun ω => lieLeNorm E ω ≠ lieLeNorm Z ω) ≤ (q : ℝ) / Q := by
    refine le_trans (ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.measureRealMonoSubmoduleLe fun ω h => ?_) hInrGt_2
    intro hω
    apply h
    simp only [lieLeNorm] at hω ⊢
    rw [hEZ ω hω]
  obtain ⟨hq1Impl, hq2Impl, hq3⟩ := expLePow hQ
  have hmodImpl := ZeroFreeHalfPlane.PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_3 w J₂ J₂ hScIdentity_7 hZImpl hq1Impl hByIdentity_474
  have hfq := leTransPowLePowRightLe_2 hT hq2Impl hq3
  have powBoundInProof_10 : dist (J₂.Y E ⊞₂ (Jb.Y C ⊞₂ MvPolynomialSubringCondition_2)) (J₂.Y Z ⊞₂ (Jb.Y C ⊞₂ MvPolynomialSubringCondition_2)) ≤ 20 * sc.e + 20 * (4 / sc.T) := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine hmodImpl.trans ?_
    linarith
  rw [t1] at s2
  rw [t3Impl] at t2
  rw [← ltOfLeOfNeSubAddCancel] at powBoundInProof_10
  have d1 := dist_triangle (J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ MvPolynomialSubringCondition_2)) (J₂.Y Z ⊞₂ (Jb.Y C ⊞₂ MvPolynomialSubringCondition_2)) (J₂.Y addSubgroupSized ⊞₂ (ζ.Y X ⊞₂ MvPolynomialSubringCondition_2))
  have d2 := dist_triangle (J₂.Y Z ⊞₂ (Jb.Y C ⊞₂ MvPolynomialSubringCondition_2)) ((J₂.Y E ⊞₂ MvPolynomialSubringCondition_2) ⊞₂ Jb.Y C)
    (J₂.Y addSubgroupSized ⊞₂ (ζ.Y X ⊞₂ MvPolynomialSubringCondition_2))
  have d3 := dist_triangle ((J₂.Y E ⊞₂ MvPolynomialSubringCondition_2) ⊞₂ Jb.Y C) ((J₂.Y D ⊞₂ MvPolynomialSubringCondition_2) ⊞₂ Jb.Y C)
    (J₂.Y addSubgroupSized ⊞₂ (ζ.Y X ⊞₂ MvPolynomialSubringCondition_2))
  have mulLePow := dist_triangle ((J₂.Y D ⊞₂ MvPolynomialSubringCondition_2) ⊞₂ Jb.Y C) ((J₂.Y addSubgroupSized ⊞₂ Jb.Y C) ⊞₂ MvPolynomialSubringCondition_2)
    (J₂.Y addSubgroupSized ⊞₂ (ζ.Y X ⊞₂ MvPolynomialSubringCondition_2))
  rw [dist_comm] at powBoundInProof_10 univPiFinset t2
  have hallImpl := le_trans d1 (add_le_add s1 (le_trans d2 (add_le_add powBoundInProof_10 (le_trans d3 (add_le_add univPiFinset
    (le_trans mulLePow (add_le_add t2 s2)))))))
  refine hallImpl.trans (le_of_eq ?_)
  ring

theorem equivAddRight (hab : ∀ m μ, a m μ ≤ b m μ) {Q q : ℕ} [NeZero Q] [NeZero q] (J : w.AtTopMeasureCondition sc Q a)
    (indepInProof_52 : w.AtTopMeasureCondition sc Q b)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (hLogLePow_18 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (indepInProof_51 : w.AtTopMeasureCondition sc Q₂ a)
    {ζ : NeZeroFamZModCellData w sc q b} (hζ : NeZeroSubmoduleZModData ζ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : TendstoNhdsCondition sc) :
    Le (zMod_29 Q q) J.toNeZeroSubmoduleZModDigitsData.toFamImpl ζ.toFamImpl (oneInProof sc 1) := by
  classical
  refine ⟨fun d => (Equiv.addRight (((d.val : ℕ) : ZMod Q))).bijective, fun A X modInProof => ?_⟩
  have hsh : (fun o => zMod_29 Q q (A o) (X o)) = mvPolynomialPolynomial_2 A (lieLeNorm X) := by
    funext o; simp [zMod_29, mvPolynomialPolynomial_2, lieLeNorm]
  show dist (J.Y A ⊞₂ ζ.Y X) (J.Y (fun o => zMod_29 Q q (A o) (X o)) ⊞₂ ζ.Y X) ≤ oneInProof sc 1
  rw [hsh]
  obtain ⟨hTBound_2, -, hLogBound_77⟩ := LeSqrtPowLePowIffLeftTheory.logBound_205 hT hLogLePow_11
  obtain ⟨-, -, hLogBound_134⟩ := LeSqrtPowLePowIffLeftTheory.logBound_205 hT hLogLePow_18
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  obtain ⟨hIndep_13, hArithmeticIdentity_4, -⟩ := existsOneDivInvAnti hT hLogLePow_11 J
  have hY : ∀ V, hIndep_13.Y V = J.Y V := fun V => congrFun (congrArg FamImpl.Y hArithmeticIdentity_4) V
  have hActIdentity_2 : IsUniformLocal (pairVariables A X) := modInProof
  obtain ⟨hA, hX, hIndepIff_5⟩ := indepIff.1 hActIdentity_2
  obtain ⟨W₀, hW, hZModLoc⟩ := isRatLeSqrt (ZMod Q₂) (Loc.evalEqZero hA.1 hX.1)
  obtain ⟨hIndepZMod_4, hEuclideanSpaceIdentity⟩ := Indep.mvPolynomialDvdAeval hA hIndepIff_5 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
  set A' : MixedSampleSpace → ZMod Q := mvPolynomialPolynomial_2 A (lieLeNorm X) with adjoinInProof_16
  have hIndep_8 : IsUniformLocal A' := hIndepZMod_4
  have hIndepIdentity_94 : Indep A' X := hEuclideanSpaceIdentity
  have hByIdentity_432 : IsDeterminedBy A' (pairVariables A X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [A', mvPolynomialPolynomial_2, lieLeNorm, h1, h2]
  have hByIdentity_357 : IsDeterminedBy (pairVariables A' X) (pairVariables A X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    show (A' ω, X ω) = (A' ω', X ω')
    simp only [A', mvPolynomialPolynomial_2, lieLeNorm, h1, h2]
  have hIndepIdentity_109 : Indep W₀ (pairVariables A' X) := Indep.mono hZModLoc (ExportDependsOnTheory.submoduleInjectiveSubmodule _) hByIdentity_357
  have hIndepIdentity_143 : Indep (pairVariables W₀ A) X := (Indep.elimInProof hZModLoc hIndepIff_5).1
  have hIndepIdentity_111 : Indep (pairVariables W₀ A') X := (Indep.elimInProof hIndepIdentity_109 hIndepIdentity_94).1
  have hAMembership : Indep W₀ A := Indep.mono hZModLoc (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective A X)
  have hIndepIdentity_19 : Indep W₀ A' := Indep.mono hIndepIdentity_109 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective A' X)
  have hIndepIffIdentity_34 : IsUniformLocal (pairVariables W₀ A) := indepIff.2 ⟨hW, hA, hAMembership⟩
  have hIndepIffIdentity_24 : IsUniformLocal (pairVariables W₀ A') := indepIff.2 ⟨hW, hIndep_8, hIndepIdentity_19⟩
  set submoduleInProof_72 := entropyFiltration w.A.toGaussianGeometry W₀ with hFW
  have hSubmoduleEqArtinLSeries : submoduleInProof_72.firstMoment = 0 := ArtinLSeries.FamilyOperations.valueEqZero_63 W₀ hW.1
  have hSubmoduleMatrixEqSubmodule : IsFixedByStabilizer (pairVariables W₀ A) submoduleInProof_72 := LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 (ExportDependsOnTheory.submoduleInjective W₀ A) (submoduleMatrix_3 hW.1)
  have hSubmoduleMatrixEqSubmodule_2 : IsFixedByStabilizer (pairVariables W₀ A') submoduleInProof_72 := LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 (ExportDependsOnTheory.submoduleInjective W₀ A') (submoduleMatrix_3 hW.1)
  have fx : IsFixedByStabilizer (pairVariables A X) (J.Y A ⊞₂ ζ.Y X) :=
    ShareDistSmulTheory.submoduleMatrixGt (LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 (ExportDependsOnTheory.submoduleInjective A X) (J.fix A hA))
      (LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 (ExportDependsOnTheory.submoduleInjective_2 A X) (ζ.fix X hX))
  have fx' : IsFixedByStabilizer (pairVariables A X) (J.Y A' ⊞₂ ζ.Y X) :=
    ShareDistSmulTheory.submoduleMatrixGt (LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 hByIdentity_432 (J.fix A' hIndep_8))
      (LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 (ExportDependsOnTheory.submoduleInjective_2 A X) (ζ.fix X hX))
  have valuationBound : (J.Y A ⊞₂ ζ.Y X).firstMoment = 0 := by rw [L2Filtration.addIdentity, J.mean A hA, ζ.mean X hX]; ring
  have hMem_32 : (J.Y A' ⊞₂ ζ.Y X).firstMoment = 0 := by rw [L2Filtration.addIdentity, J.mean A' hIndep_8, ζ.mean X hX]; ring
  have c0 := distIdentity_89 (w := w) hZModLoc.symm valuationBound hMem_32 fx fx' (submoduleMatrix_3 hW.1)
  rw [← c0]
  have g1 : (J.Y A ⊞₂ ζ.Y X) ⊞₂ submoduleInProof_72 = (J.Y A ⊞₂ submoduleInProof_72) ⊞₂ ζ.Y X :=
    matrixConditionMatrixConditionEq_3 hIndepIdentity_143 (J.mean A hA) hSubmoduleEqArtinLSeries
      (LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 (ExportDependsOnTheory.submoduleInjective_2 W₀ A) (J.fix A hA)) hSubmoduleMatrixEqSubmodule (ζ.fix X hX)
  have g2 : (J.Y A' ⊞₂ ζ.Y X) ⊞₂ submoduleInProof_72 = (J.Y A' ⊞₂ submoduleInProof_72) ⊞₂ ζ.Y X :=
    matrixConditionMatrixConditionEq_3 hIndepIdentity_111 (J.mean A' hIndep_8) hSubmoduleEqArtinLSeries
      (LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 (ExportDependsOnTheory.submoduleInjective_2 W₀ A') (J.fix A' hIndep_8)) hSubmoduleMatrixEqSubmodule_2 (ζ.fix X hX)
  rw [g1, g2]
  have hc1 := hIndep_13.cell Q₂ hQ₂ hLogBound_134 indepInProof_51 W₀ A hIndepIffIdentity_34
  have hc2Impl := hIndep_13.cell Q₂ hQ₂ hLogBound_134 indepInProof_51 W₀ A' hIndepIffIdentity_24
  rw [hY] at hc1 hc2Impl
  obtain ⟨hZu, hAlgebraicIndependentGt⟩ := Indep.mvPolynomialDvdAeval hW hZModLoc fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set Z : MixedSampleSpace → ZMod Q₂ := mvPolynomialPolynomial_2 W₀ (lieLeNorm A) with powerSeries_62
  have hIndep_5 : IsUniformLocal Z := hZu
  have hIndepIdentity_98 : Indep Z (pairVariables A X) := hAlgebraicIndependentGt
  have setoidInProof_19 : Indep Z X := Indep.mono hIndepIdentity_98 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective_2 A X)
  have hIndepIffIdentity_36 : IsUniformLocal (pairVariables Z X) := indepIff.2 ⟨hIndep_5, hX, setoidInProof_19⟩
  have hByIdentity_189 : IsDeterminedBy Z (pairVariables W₀ A) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [Z, mvPolynomialPolynomial_2, lieLeNorm, h1, h2]
  obtain ⟨hIndepZMod, -⟩ := Indep.mvPolynomialDvdAeval hW hIndepIdentity_109 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set Z' : MixedSampleSpace → ZMod Q₂ := mvPolynomialPolynomial_2 W₀ (lieLeNorm A') with submoduleZMod_166
  have hIndep_7 : IsUniformLocal Z' := hIndepZMod
  have hByIdentity_771 : IsDeterminedBy Z' (pairVariables W₀ A') := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [Z', mvPolynomialPolynomial_2, lieLeNorm, h1, h2]
  have continuousLinearMapInProof : (indepInProof_51.Y Z ⊞₂ ζ.Y X) ⊞₂ submoduleInProof_72 = (indepInProof_51.Y Z ⊞₂ submoduleInProof_72) ⊞₂ ζ.Y X :=
    matrixConditionMatrixConditionEq_3 hIndepIdentity_143 (indepInProof_51.mean Z hIndep_5) hSubmoduleEqArtinLSeries (LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 hByIdentity_189 (indepInProof_51.fix Z hIndep_5)) hSubmoduleMatrixEqSubmodule (ζ.fix X hX)
  have subgroupInProof_2 : (indepInProof_51.Y Z' ⊞₂ ζ.Y X) ⊞₂ submoduleInProof_72 = (indepInProof_51.Y Z' ⊞₂ submoduleInProof_72) ⊞₂ ζ.Y X :=
    matrixConditionMatrixConditionEq_3 hIndepIdentity_111 (indepInProof_51.mean Z' hIndep_7) hSubmoduleEqArtinLSeries (LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 hByIdentity_771 (indepInProof_51.fix Z' hIndep_7)) hSubmoduleMatrixEqSubmodule_2
      (ζ.fix X hX)
  have polynomialPadicAlgCl_2 := distLeAdd_53 hab indepInProof_52 indepInProof_51 (ζ := ζ) hQ hLogBound_77 hQ₂ hT hIndepIffIdentity_36
  obtain ⟨hIndepZMod_3, -⟩ := Indep.mvPolynomialDvdAeval hIndep_5 setoidInProof_19 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q₂)
  have hIndep_9 : IsUniformLocal (mvPolynomialPolynomial_2 Z (lieLeNorm X)) := hIndepZMod_3
  have hByIdentity_565 : ∀ ω, |((lieLeNorm X ω : ℤ) : ℝ)| ≤ (q : ℝ) := by
    intro ω
    simp only [lieLeNorm, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt (X ω)).le
  have hIndepIdentity_128 : Indep A (lieLeNorm X) := Indep.mono hIndepIff_5 (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (by
    intro ω ω' h; simp only [lieLeNorm, h])
  have hInrGt_2 := submoduleZModLePow hA hIndepIdentity_128 hByIdentity_565
  have hZZ : ∀ ω, lieLeNorm A' ω = lieLeNorm A ω + lieLeNorm X ω → Z' ω = mvPolynomialPolynomial_2 Z (lieLeNorm X) ω := by
    intro ω hω
    have hScIdentity_4 : (((A' ω).val : ℤ) : ZMod Q₂) = (((A ω).val : ℤ) : ZMod Q₂) + (((X ω).val : ℤ) : ZMod Q₂) := by
      have := congrArg (fun z : ℤ => (z : ZMod Q₂)) hω
      simpa [lieLeNorm] using this
    simp only [Z', Z, mvPolynomialPolynomial_2, lieLeNorm]
    rw [hScIdentity_4]
    ring
  have hByIdentity_715 : eventProbability (fun ω => lieLeNorm (mvPolynomialPolynomial_2 Z (lieLeNorm X)) ω ≠ lieLeNorm Z' ω) ≤ (q : ℝ) / Q := by
    refine le_trans (ArithmeticProofFramework.Ultralimits.NatCastModDivLtOfLtMulTheory.measureRealMonoSubmoduleLe fun ω h => ?_) hInrGt_2
    intro hω
    apply h
    simp only [lieLeNorm] at hω ⊢
    rw [hZZ ω hω]
  obtain ⟨hq1Impl, hq2Impl, hq3⟩ := expLePow hQ
  have hmodImpl := ZeroFreeHalfPlane.PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_3 w indepInProof_51 indepInProof_51 hIndep_9 hIndep_7 hq1Impl hByIdentity_715
  have hfq := leTransPowLePowRightLe_2 hT hq2Impl hq3
  have e1 : dist ((J.Y A ⊞₂ submoduleInProof_72) ⊞₂ ζ.Y X) ((indepInProof_51.Y Z ⊞₂ submoduleInProof_72) ⊞₂ ζ.Y X) ≤ 1 / sc.T := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]; exact hc1
  have e2 : dist ((indepInProof_51.Y Z ⊞₂ submoduleInProof_72) ⊞₂ ζ.Y X) ((indepInProof_51.Y (mvPolynomialPolynomial_2 Z (lieLeNorm X)) ⊞₂ ζ.Y X) ⊞₂ submoduleInProof_72) ≤
      2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) + (20 * sc.e + 20 * (4 / sc.T)) := by
    rw [← continuousLinearMapInProof]
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact polynomialPadicAlgCl_2
  have e3Impl : dist ((indepInProof_51.Y (mvPolynomialPolynomial_2 Z (lieLeNorm X)) ⊞₂ ζ.Y X) ⊞₂ submoduleInProof_72) ((indepInProof_51.Y Z' ⊞₂ submoduleInProof_72) ⊞₂ ζ.Y X) ≤
      20 * sc.e + 20 * (4 / sc.T) := by
    rw [← subgroupInProof_2]
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine hmodImpl.trans ?_
    linarith
  have e4 : dist ((indepInProof_51.Y Z' ⊞₂ submoduleInProof_72) ⊞₂ ζ.Y X) ((J.Y A' ⊞₂ submoduleInProof_72) ⊞₂ ζ.Y X) ≤ 1 / sc.T := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact hc2Impl
  have hallImpl := le_trans (dist_triangle _ _ _) (add_le_add e1 (le_trans (dist_triangle _ _ _)
    (add_le_add e2 (le_trans (dist_triangle _ _ _) (add_le_add e3Impl e4)))))
  refine hallImpl.trans ?_
  have hsum : 1 / sc.T + ((2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) +
      (20 * sc.e + 20 * (4 / sc.T))) + ((20 * sc.e + 20 * (4 / sc.T)) + 1 / sc.T)) =
      260 / sc.T + 114 * sc.e := by ring
  rw [hsum]
  have hMulEqBy_270 : 114 * sc.e ≤ 114 / sc.T := by
    have := sc.addLeLog
    calc 114 * sc.e ≤ 114 * (1 / sc.T) := by gcongr
      _ = 114 / sc.T := by ring
  have hAddEqBy_187 : 260 / sc.T + 114 / sc.T ≤ 1000 / sc.T := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hT0Impl.le
  have hfin := leTransPowLePowRightLe_5 hT
  linarith

end ArtinLSeries.ResidueFamilyEstimates.FxSubRightTheory
