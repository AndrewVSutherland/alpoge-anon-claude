module
public import P.ResidueBoxFamilies.FamilyClosenessBounds.IndepCondition
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.UnfoldArtinLSeries
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleMatrix2
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

private theorem measurableCondition_70 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (hb : ZeroFreeHalfPlane.MeasurableCondition n b) :
    ZeroFreeHalfPlane.MeasurableCondition n (a + b) := by
  obtain ⟨charZeroSubEqZero, ⟨A, hA⟩, hTsum_2, hza⟩ := ha
  obtain ⟨hmb, ⟨B, hB⟩, hTsum, hzb⟩ := hb
  refine ⟨fun j => (charZeroSubEqZero j).add (hmb j), ⟨A + B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.add_apply]; exact add_le_add (hA j μ) (hB j μ)
  · simp only [Pi.add_apply]; exact add_le_add (hTsum_2 j μ) (hTsum j μ)
  · funext μ; simp [hza j hj, hzb j hj]

private theorem measurableCondition_47 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (t : ℝ≥0) :
    ZeroFreeHalfPlane.MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

private theorem addApplyAddZero_3 {a b : ℕ → ℝ → ℝ≥0} (ha : grImpl.LamCondition a) (hb : grImpl.LamCondition b) :
    grImpl.LamCondition (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

private theorem smulApplySmulEqMul_12 {a : ℕ → ℝ → ℝ≥0} (ha : grImpl.LamCondition a) (t : ℝ≥0) :
    grImpl.LamCondition (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

private theorem addLeT_2 {x y t : ℝ≥0} (hx : x ≤ t) (hy : y ≤ t) : (1 / 2 : ℝ≥0) * (x + y) ≤ t := by
  rw [← NNReal.coe_le_coe]
  have hx' : (x : ℝ) ≤ t := NNReal.coe_le_coe.2 hx
  have hy' : (y : ℝ) ≤ t := NNReal.coe_le_coe.2 hy
  push_cast
  linarith

private theorem logPos_38 {q : ℕ} [NeZero q] {T : ℝ} (hT : 2 ≤ T)
    (hq : Real.log q ≤ T ^ (1 / 2000 : ℝ))
    (logBound : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  set s := T ^ (1 / 2000 : ℝ) with hs
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hPowEqPolynomial : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  have hLogBound_42 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  set M := max ((q : ℝ) * T ^ 10) (Real.exp s) with hM
  have hM1 : 1 ≤ M := le_trans (by nlinarith) (le_max_left _ _)
  have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  refine ⟨⌈M⌉₊, ?_, le_trans (le_max_left _ _) hceil, ?_, ?_⟩
  · exact_mod_cast (show (0 : ℝ) < ⌈M⌉₊ by linarith)
  · have h1 : Real.exp s ≤ (⌈M⌉₊ : ℝ) := le_trans (le_max_right _ _) hceil
    have h2 := Real.log_le_log (Real.exp_pos s) h1
    rwa [Real.log_exp] at h2
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ M)
      linarith
    have hcpos : (0 : ℝ) < ⌈M⌉₊ := by linarith
    have hMeasureLeAdd : Real.log M ≤ s + 10 * Real.log T := by
      rcases le_total ((q : ℝ) * T ^ 10) (Real.exp s) with h | h
      · rw [hM, max_eq_right h, Real.log_exp]
        linarith
      · rw [hM, max_eq_left h, Real.log_mul (by linarith : (0 : ℝ) < q).ne' (by positivity), Real.log_pow]
        push_cast
        linarith
    have h2 : Real.log 2 ≤ 11 * Real.log T := by
      have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
      linarith
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hcpos hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ T ^ (1 / 1000 : ℝ) := by linarith

private theorem spanEqU (u : w.A.M.F) : boxSum Finset.univ (fun _ : Unit => u) = u := by
  unfold boxSum
  simp [boxEqTop]

private theorem matrixIdentity_1340 {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (hX' : IsUniformLocal X') (hI : Indep X' Z)
    {b c a d : w.A.M.F} (hb : b ∈ submoduleMatrix_14 w.A X') (hc : c ∈ submoduleMatrix_14 w.A X') (ha : IsFixedByStabilizer Z a)
    (hd : IsFixedByStabilizer Z d) : conePairing (b ⊞₂ a) (c ⊞₂ d) = conePairing b c + conePairing a d := by
  have hF : MutuallyIndependent (fun _ : Unit => X') := ⟨fun _ => hX'.1, fun c => by
    simp only [Fintype.prod_unique]
    congr 1
    funext ω
    exact propext ⟨fun h => h (), fun h α => by cases α; exact h⟩⟩
  have hI' : Indep (fun ω (_ : Unit) => X' ω) Z :=
    Indep.mono hI (fun ω ω' h => by funext _; exact h) (fun _ _ h => h)
  obtain ⟨-, -, h, -⟩ := matrixConditionEqDist (W := w.A.toGaussianGeometry) (Z := fun _ : Unit => X') (Z' := Z) hF hI'
    (fun _ => submoduleMatrix_19 w.A X') (fun _ y hy => ⟨matrixCondition_2 hy.2, hy.1⟩)
    (x := fun _ => b) (x' := fun _ => c) (fun _ => hb) (fun _ => hc) ha hd
  simpa [spanEqU] using h


private theorem submoduleMatrixBoxEq {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (hX' : IsUniformLocal X') (hI : Indep X' Z)
    {A B C D : w.A.M.F} (cBImpl : B ∈ submoduleMatrix_14 w.A X') (mvPolynomialBound : C ∈ submoduleMatrix_14 w.A X') (specInProof : IsFixedByStabilizer Z A)
    (mvPolynomialLam : IsFixedByStabilizer Z D) : A ⊞₂ B ⊞₂ (C ⊞₂ D) = (B ⊞₂ C) ⊞₂ (A ⊞₂ D) := by
  have cN : B ⊞₂ C ∈ submoduleMatrix_14 w.A X' := (submoduleMatrix_19 w.A X').box _ cBImpl _ mvPolynomialBound
  have dualInProof_2 : IsFixedByStabilizer Z (A ⊞₂ D) := ShareDistSmulTheory.submoduleMatrixGt specInProof mvPolynomialLam
  rw [boxMidIdentityEq A B]
  have hMatrixIdentity_182 : conePairing (B ⊞₂ A) (C ⊞₂ D) = conePairing B C + conePairing A D := matrixIdentity_1340 hX' hI cBImpl mvPolynomialBound specInProof mvPolynomialLam
  have hMatrixIdentity_163 : conePairing (B ⊞₂ A) (B ⊞₂ A) = conePairing B B + conePairing A A := matrixIdentity_1340 hX' hI cBImpl cBImpl specInProof specInProof
  have hMatrixIdentity_193 : conePairing (C ⊞₂ D) (C ⊞₂ D) = conePairing C C + conePairing D D := matrixIdentity_1340 hX' hI mvPolynomialBound mvPolynomialBound mvPolynomialLam mvPolynomialLam
  have hMatrixIdentity_141 : conePairing ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) =
      conePairing (B ⊞₂ C) (B ⊞₂ C) + conePairing (A ⊞₂ D) (A ⊞₂ D) := matrixIdentity_1340 hX' hI cN cN dualInProof_2 dualInProof_2
  have hMatrixIdentity_135 : conePairing ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (B ⊞₂ A) = conePairing (B ⊞₂ C) B + conePairing (A ⊞₂ D) A :=
    matrixIdentity_1340 hX' hI cN cBImpl dualInProof_2 specInProof
  have hMatrixIdentity_194 : conePairing ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (C ⊞₂ D) = conePairing (B ⊞₂ C) C + conePairing (A ⊞₂ D) D :=
    matrixIdentity_1340 hX' hI cN mvPolynomialBound dualInProof_2 mvPolynomialLam
  have hRT := RadialMetricAction.matrixBound ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) (B ⊞₂ A) (C ⊞₂ D)
  have nN := RadialMetricAction.powEqMatrix B C
  have boxSubmoduleZMod := RadialMetricAction.powEqMatrix A D
  have tNotMem := RadialMetricAction.powEqMatrix (B ⊞₂ A) (C ⊞₂ D)
  have i1Impl := RadialMetricAction.matrixBound B B C
  have i2Impl := RadialMetricAction.matrixBound C B C
  have i3Impl := RadialMetricAction.matrixBound A A D
  have i4Impl := RadialMetricAction.matrixBound D A D
  have k1Impl := RadialMetricAction.matrixIdentity (B ⊞₂ C) B
  have k2Impl := RadialMetricAction.matrixIdentity (B ⊞₂ C) C
  have k3 := RadialMetricAction.matrixIdentity (A ⊞₂ D) A
  have k4 := RadialMetricAction.matrixIdentity (A ⊞₂ D) D
  have k5 := RadialMetricAction.matrixIdentity C B
  have k6 := RadialMetricAction.matrixIdentity D A
  have frameInProof_6 := RadialMetricAction.matrixIdentity ((B ⊞₂ A) ⊞₂ (C ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D))
  have s1 := RadialMetricAction.matrixEqPow (B ⊞₂ A)
  have s2 := RadialMetricAction.matrixEqPow (C ⊞₂ D)
  have s3Impl := RadialMetricAction.matrixEqPow ((B ⊞₂ C) ⊞₂ (A ⊞₂ D))
  have s4Impl := RadialMetricAction.matrixEqPow (B ⊞₂ C)
  have cardGt := RadialMetricAction.matrixEqPow (A ⊞₂ D)
  have synthInstanceCheckSynthOrder := RadialMetricAction.matrixEqPow A
  have valuationSubringMembership := RadialMetricAction.matrixEqPow B
  have hLamIdentity_5 := RadialMetricAction.matrixEqPow C
  have hMulLeMulOfNonnegRightIdentity := RadialMetricAction.matrixEqPow D
  have hsq : dist ((B ⊞₂ A) ⊞₂ (C ⊞₂ D)) ((B ⊞₂ C) ⊞₂ (A ⊞₂ D)) ^ 2 ≤ 0 := by
    rw [RadialMetricAction.integrableOnEqIoi]
    linarith
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := (B ⊞₂ A) ⊞₂ (C ⊞₂ D)) (y := (B ⊞₂ C) ⊞₂ (A ⊞₂ D))])


private theorem distBound_275 (H : IndepCondition w sc grImpl q q' p g g' top lam)
    {finiteIndexInProof_22 : NeZeroFamZModCellData w sc q p} {lamInProof_98 : NeZeroFamZModCellData w sc q ((1 - lam) • g)} {ζ : NeZeroFamZModCellData w sc q (p + (1 - lam) • g)}
    (rpowLeRpowOfExponentLe : ResidueFamilyEstimates.NeZeroSubmoduleZModData finiteIndexInProof_22) (tmInProof_3 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_98) (hζ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) {Z : MixedSampleSpace → ZMod q} (hZImpl : IsUniformLocal Z) :
    dist (finiteIndexInProof_22.Y Z ⊞₂ lamInProof_98.Y Z) (ζ.Y Z) ≤ ResidueFamilyEstimates.oneInProof sc 2 := by
  obtain ⟨sp, sg, -, -⟩ := H.of_applyInProof
  obtain ⟨evalEqSuccAbove, tg, -, -⟩ := H.tiles
  have key : ∀ j μ, p j μ + (1 - lam) * g j μ ≤ top j μ := fun j μ =>
    le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (H.subalgebraBound_2 j μ) (zero_le : (0 : ℝ≥0) ≤ 1 - lam))) (H.le_top j μ)
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_trans le_self_add (key j μ)
  have hcg : ∀ j μ, (1 - lam) * g j μ ≤ top j μ := fun j μ => le_trans le_add_self (key j μ)
  have singleInProof_4 := measurableCondition_47 sg (1 - lam)
  have hLamIdentity_62 := smulApplySmulEqMul_12 tg (1 - lam)
  have sumEqElim := measurableCondition_70 sp singleInProof_4
  have tsum := addApplyAddZero_3 evalEqSuccAbove hLamIdentity_62
  have S0 := H.logInProof_10 p sp evalEqSuccAbove hp
  have S1 := H.logInProof_10 ((1 - lam) • g) singleInProof_4 hLamIdentity_62 (fun j μ => by simpa using hcg j μ)
  have S2Impl := H.logInProof_10 (p + (1 - lam) • g) sumEqElim tsum (fun j μ => by simpa using key j μ)
  have NumberFieldIndepConditionCondition := H.logInProof_10 ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g)) (measurableCondition_47 sumEqElim _)
    (smulApplySmulEqMul_12 tsum _) (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact addLeT_2 (hp j μ) (hcg j μ))
  have mvPolynomialInProof_18 := H.logInProof_10 ((1 / 2 : ℝ≥0) • ((p + (1 - lam) • g) + p))
    (measurableCondition_47 (measurableCondition_70 sumEqElim sp) _) (smulApplySmulEqMul_12 (addApplyAddZero_3 tsum evalEqSuccAbove) _)
    (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact addLeT_2 (key j μ) (hp j μ))
  have NumberFieldFinrankCondition_7 := H.logInProof_10 ((1 / 2 : ℝ≥0) • ((p + (1 - lam) • g) + (1 - lam) • g))
    (measurableCondition_47 (measurableCondition_70 sumEqElim singleInProof_4) _) (smulApplySmulEqMul_12 (addApplyAddZero_3 tsum hLamIdentity_62) _)
    (fun j μ => by
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      exact addLeT_2 (key j μ) (hcg j μ))
  have h10Impl : (2 : ℝ) ≤ 10 ^ 5000 := le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))
  have hT2Impl : (2 : ℝ) ≤ sc.T := le_trans h10Impl H.subfieldIdentity_2.1
  obtain ⟨Q, hAevalGtElim, hQq, hPosOfNeZeroIdentity, hLogIdentity_16⟩ := logPos_38 (q := q) hT2Impl H.inrInProof H.logBound
  haveI : NeZero Q := ⟨hAevalGtElim.ne'⟩
  obtain ⟨hZeroGe_16, leOne_3⟩ := NumberFieldIndepConditionCondition.2.1
  obtain ⟨hZeroGe_12, leOne⟩ := mvPolynomialInProof_18.2.1
  obtain ⟨hZeroGe_14, leOne_2⟩ := NumberFieldFinrankCondition_7.2.1
  have valuationAlgebraMap_5 := ArtinLSeries.ResidueFamilyEstimates.unfoldArtinLSeries hQq hLogIdentity_16 H.subfieldIdentity_2 (S0.1 Q hPosOfNeZeroIdentity hLogIdentity_16).some (S1.1 Q hPosOfNeZeroIdentity hLogIdentity_16).some
    (S2Impl.1 Q hPosOfNeZeroIdentity hLogIdentity_16).some (NumberFieldIndepConditionCondition.1 Q hPosOfNeZeroIdentity hLogIdentity_16).some leOne_3 (mvPolynomialInProof_18.1 Q hPosOfNeZeroIdentity hLogIdentity_16).some leOne
    (NumberFieldFinrankCondition_7.1 Q hPosOfNeZeroIdentity hLogIdentity_16).some leOne_2 rpowLeRpowOfExponentLe tmInProof_3 hζ
  exact valuationAlgebraMap_5 Z hZImpl

theorem matrixIdentity_816 (H : IndepCondition w sc grImpl q q' p g g' top lam)
    {finiteIndexInProof_22 : NeZeroFamZModCellData w sc q p} {lamInProof_99 : NeZeroFamZModCellData w sc q' ((1 - lam) • g')} {lamInProof_98 : NeZeroFamZModCellData w sc q ((1 - lam) • g)}
    {ζ : NeZeroFamZModCellData w sc q (p + (1 - lam) • g)}
    (rpowLeRpowOfExponentLe : ResidueFamilyEstimates.NeZeroSubmoduleZModData finiteIndexInProof_22) (tmInProof_4 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_99) (tmInProof_3 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_98) (hζ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    ∀ v : w.A.M.F, IsFixedByStabilizer Z v → v.firstMoment = 0 →
      conePairing (finiteIndexInProof_22.Y Z ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry X' ⊞₂ (lamInProof_99.Y X' ⊞₂ lamInProof_98.Y Z)) v ≤ conePairing (ζ.Y Z) v + ResidueFamilyEstimates.oneInProof sc 2 * radius v := by
  classical
  intro v hvImpl tsumInProof
  have hZImpl : IsUniformLocal Z := ExportDependsOnTheory.submoduleSubmoduleHA setoidInProof_19
  have hX' : IsUniformLocal X' := ExportDependsOnTheory.submoduleHASubmodule setoidInProof_19
  have hI : Indep X' Z := (((indepIff).1 setoidInProof_19).2.2).symm
  set A := finiteIndexInProof_22.Y Z with hAEqAdd
  set B := lam • entropyFiltration w.A.toGaussianGeometry X' with hBdefImpl
  set C := lamInProof_99.Y X' with hCdef
  set D := lamInProof_98.Y Z with denInProof_12
  have K := submoduleMatrix_19 w.A X'
  have cBImpl : B ∈ submoduleMatrix_14 w.A X' := ⟨ShareDistSmulTheory.submoduleMatrix_7 (submoduleMatrix_3 hX'.1) lam, ArtinLSeries.FamImpl.valueEqZero_61 lam X' hX'⟩
  have mvPolynomialBound : C ∈ submoduleMatrix_14 w.A X' := ⟨lamInProof_99.fix X' hX', lamInProof_99.mean X' hX'⟩
  have cN : B ⊞₂ C ∈ submoduleMatrix_14 w.A X' := K.box _ cBImpl _ mvPolynomialBound
  have specInProof : IsFixedByStabilizer Z A := finiteIndexInProof_22.fix Z hZImpl
  have mvPolynomialLam : IsFixedByStabilizer Z D := lamInProof_98.fix Z hZImpl
  have dualInProof_2 : IsFixedByStabilizer Z (A ⊞₂ D) := ShareDistSmulTheory.submoduleMatrixGt specInProof mvPolynomialLam
  have hT : A ⊞₂ B ⊞₂ (C ⊞₂ D) = (B ⊞₂ C) ⊞₂ (A ⊞₂ D) := submoduleMatrixBoxEq hX' hI cBImpl mvPolynomialBound specInProof mvPolynomialLam
  have hprodImpl : conePairing (A ⊞₂ B ⊞₂ (C ⊞₂ D)) v = conePairing (A ⊞₂ D) v := by
    rw [hT]
    have h := matrixIdentity_1340 hX' hI cN K.zero dualInProof_2 hvImpl
    have h0 : conePairing (B ⊞₂ C) (0 : w.A.M.F) = 0 := by simp [RadialMetricAction.conePairing, RadialMetricAction.radius]
    rw [boxMidIdentityEq (0 : w.A.M.F) v, boxEqTop, h0, zero_add] at h
    exact h
  have hd : dist (A ⊞₂ D) (ζ.Y Z) ≤ ResidueFamilyEstimates.oneInProof sc 2 := distBound_275 H rpowLeRpowOfExponentLe tmInProof_3 hζ hZImpl
  have hlip := RadialMetricAction.matrixLeDist v (A ⊞₂ D) (ζ.Y Z)
  have hn := RadialMetricAction.valueNonneg v
  have hm := mul_le_mul_of_nonneg_left hd hn
  rw [hprodImpl, RadialMetricAction.matrixIdentity (A ⊞₂ D) v, RadialMetricAction.matrixIdentity (ζ.Y Z) v]
  linarith [mul_comm (radius v) (ResidueFamilyEstimates.oneInProof sc 2)]

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory
