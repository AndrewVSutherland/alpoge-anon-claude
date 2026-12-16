module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.InfinitePlaceLeCard
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLePow3
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.Sector
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.GaloisReductionEstimates.LiftingModels.HuMove
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
public import P.Framework.SubmoduleSystems.L2Filtrations.JointRankMeasure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MulInvLeIffHceilTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def lift {D : Type} {Ω M : ℕ} (X : MixedSampleSpace → expIdentity D Ω) (V : MixedSampleSpace → expIdentity D M) : MixedSampleSpace → expIdentity D (Ω * M) :=
  fun o j => (((X o j).val + Ω * (V o j).val : ℕ) : ZMod (Ω * M))

theorem liftInProof_22 {D : Type} [Fintype D] [DecidableEq D] {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : MixedSampleSpace → expIdentity D Ω)
    (V : MixedSampleSpace → expIdentity D M) (h : IsUniformLocal (pairVariables X V)) : IsUniformLocal (lift X V) :=
  (QuantitativeNeZeroSubmoduleDepthData.zModIdentity_15 X V h).1

theorem submoduleIdentity_236 (E : LocalResolutionData L) {Ω M : ℕ} [NeZero Ω] [NeZero M] (X : MixedSampleSpace → expIdentity E.w.D Ω)
    (V : MixedSampleSpace → expIdentity E.w.D M) (o : MixedSampleSpace) :
    E.w.submoduleInProof_5 1 (lift X V) o = 1 * E.w.submoduleInProof_5 1 X o + (Ω : 𝓞 L) * lieLeNorm (E.w.linearIndependentMemSubmodule 1) (V o) := by
  simp only [QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, ZeroFreeHalfPlane.Field.lieLeNorm, lift, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hx : (X o j).val < Ω := ZMod.val_lt _
  have hvImpl : (V o j).val < M := ZMod.val_lt _
  have hlt : (X o j).val + Ω * (V o j).val < Ω * M := by
    calc (X o j).val + Ω * (V o j).val < Ω + Ω * (V o j).val := by omega
      _ = Ω * ((V o j).val + 1) := by ring
      _ ≤ Ω * M := Nat.mul_le_mul_left _ hvImpl
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem cardIdentity_151 {D : Type} [Fintype D] [DecidableEq D] {M : ℕ} [NeZero M] (V : MixedSampleSpace → expIdentity D M) (hV : IsUniformLocal V) :
    H V = Fintype.card D * Real.log M := by
  rw [IsUniformLocal.H hV, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]

theorem cardLePow_96 (E : LocalResolutionData L) : (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.Z ^ 7 := by
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have ncardInProof_6 : 5 ≤ E.P := E.mBound
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.P)
  have hNatDegreeLeN : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hNatDegreeLeN
  have hCardEqBy_3 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
    rw [LocalResolutionData.top, Nat.cast_pow, Real.log_pow]
  have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ hZ1 (by norm_num)
  have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.hZBound]
  rw [htop]
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
      = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans hCardEqBy_3) (by positivity) (by positivity)
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 7 := by linarith

theorem equivEqZero : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m : ℕ) (a : MeasurableBddAboveCarrier L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → MeasurableBddAboveCarrier.subringInProof_3 E.g m a →
      ∀ (Ω M N : ℕ) [NeZero Ω] [NeZero M] [NeZero N], IntegralIdentityLogCondition E.w E.sc m Ω → IntegralIdentityLogCondition E.w E.sc m (Ω * M) →
        IntegralIdentityLogCondition E.w E.sc m N → Ω * M ≤ E.top → ∀ (X : MixedSampleSpace → expIdentity E.w.D Ω) (V : MixedSampleSpace → expIdentity E.w.D M)
        {Θ : Type} [Fintype Θ] (W : MixedSampleSpace → Θ) (Y : MixedSampleSpace → expIdentity E.w.D N), IsUniformLocal (pairVariables V (pairVariables X W)) →
        IsDeterminedBy Y (pairVariables X W) → IsUniformLocal Y →
        dist (E.rangeInclusion a (Ω * M) (lift X V)) (E.rangeInclusion a N Y) ≤ (E.Z ^ k')⁻¹ →
          dist (E.rangeInclusion a Ω X) (E.rangeInclusion a N Y) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨2 * k + 10, 2 * k + 12, ?_⟩
  intro E hE m a hm realInProof_34 hmn ha Ω M N _ _ _ mvPowerSeriesPderiv hTopEqHMdef hN hle X V Θ _ W Y liftInProof_73 hY hYLePow hd
  haveI : E.w.toSubmoduleMaskElimMaskData.W.IsDense := E.w.toSubmoduleMaskElimMaskData.isDense
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hV : IsUniformLocal V := liftInProof_73.computableGt
  have indepInProof_38 : IsUniformLocal (pairVariables X W) := liftInProof_73.snd
  have hX : IsUniformLocal X := indepInProof_38.computableGt
  have hIndepIdentity_137 : ResidueGeometry.Indep V X := Indep.mono liftInProof_73.pEqZero (ENNRealIsDenseTheory.submoduleInjectiveSubmodule V) (ENNRealIsDenseTheory.submoduleInjective X W)
  have indepInProof_41 : IsUniformLocal (pairVariables X V) := ENNRealIsDenseTheory.finTwoArrowEquivLinearIndependent hX hV hIndepIdentity_137.symm
  have hL : IsUniformLocal (lift X V) := liftInProof_22 X V indepInProof_41
  have addBoundCls : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨hm, hmn, E.g, E.logBound, E.hMulLeB, ha⟩
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have hHV : H V = Fintype.card E.w.D * Real.log M := cardIdentity_151 V hV
  have hd0Impl : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hMeasureLeAdd : Real.log (M : ℝ) ≤ Real.log ((Ω * M : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_mul_of_pos_left M (NeZero.pos Ω))
  have hLogIdentity_291 : Real.log ((Ω * M : ℕ) : ℝ) ≤ Real.log (E.top : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos (NeZero.pos Ω) (NeZero.pos M)) (by exact_mod_cast hle)
  have hHT : H V ≤ E.sc.T ^ 2 := by
    rw [hHV]
    calc (Fintype.card E.w.D : ℝ) * Real.log (M : ℝ)
        ≤ (Fintype.card E.w.D : ℝ) * Real.log ((Ω * M : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hMeasureLeAdd hd0Impl
      _ ≤ E.sc.T := hTopEqHMdef.2
      _ ≤ E.sc.T ^ 2 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hHZ : H V ≤ E.Z ^ 7 := by
    rw [hHV]
    exact (mul_le_mul_of_nonneg_left (hMeasureLeAdd.trans hLogIdentity_291) hd0Impl).trans (cardLePow_96 E)
  have hshift := E.ℛ.distLeMul_9 hc1 addBoundCls mvPowerSeriesPderiv hTopEqHMdef indepInProof_41 hL hHT 1 (Or.inl rfl)
    (fun v => (Ω : 𝓞 L) * ZeroFreeHalfPlane.Field.lieLeNorm (E.w.linearIndependentMemSubmodule 1) v) (by
      rw [ENNRealIsDenseTheory.valueEqZero_28 (fun o h => h (submoduleIdentity_236 E X V o))]
      exact div_nonneg E.sc.valuePos_2.le (by norm_num))
  set ε : ℝ := (E.Z ^ (2 * k + 10))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ ε := by
    have he1 : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
    have hcR : 2 * k + 12 ≤ E.matrixInProof_11 := hE.1
    have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hZ1 (by omega)).trans hE.2.1
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (2 * k + 10 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))) (by positivity)
      _ = (E.sc.T ^ (2 * k + 10))⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ ε := inv_anti₀ (pow_pos hZ0 _) (pow_le_pow_left₀ hZ0.le hZT _)
  have hd₁ : dist (E.ℛ.fractionRingAlgebraMap a (Ω * M) (lift X V) ⊞₂ entropyFiltration E.w.W V) (E.ℛ.fractionRingAlgebraMap a Ω X ⊞₂ entropyFiltration E.w.W V) ≤ ε :=
    hshift.trans hEBound
  obtain ⟨evalFinrankIdentity, hIs, onePointInfty_2⟩ := IsUniformLocal.rangeIdentity hV liftInProof_73.pEqZero
  have htop : evalFinrankIdentity.top E.w.W = entropyFiltration E.w.W V := FamElimInrDepNilData.Is.top (W := E.w.W) hIs
  have ihInProof_2 : L2Filtration.IsOpposite (entropyFiltration E.w.W V) (evalFinrankIdentity.existsCharZeroIsAlgClosed E.w.W) := htop ▸ FamElimInrDepNilData.topInProof (W := E.w.W) evalFinrankIdentity
  have hLift_2 : evalFinrankIdentity.subalgebraMvPolynomial E.w.W (E.ℛ.fractionRingAlgebraMap a Ω X) :=
    IsFixedByStabilizer.existsMvPolynomialAeval (IsFixedByStabilizer.mono (E.ℛ.fix X addBoundCls mvPowerSeriesPderiv hX) (ENNRealIsDenseTheory.submoduleInjective X W)) onePointInfty_2
  have hFinSuccEquivEqBy : evalFinrankIdentity.subalgebraMvPolynomial E.w.W (E.ℛ.fractionRingAlgebraMap a N Y) := IsFixedByStabilizer.existsMvPolynomialAeval (IsFixedByStabilizer.mono (E.ℛ.fix Y addBoundCls hN hYLePow) hY) onePointInfty_2
  have hkx : L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W V) (evalFinrankIdentity.existsCharZeroIsAlgClosed E.w.W) (E.ℛ.fractionRingAlgebraMap a Ω X) := htop ▸ FamElimInrDepNilData.lamInProof_4 hLift_2
  have uInProof_2 : L2Filtration.PairingsCancelOnSteps (entropyFiltration E.w.W V) (evalFinrankIdentity.existsCharZeroIsAlgClosed E.w.W) (E.ℛ.fractionRingAlgebraMap a N Y) := htop ▸ FamElimInrDepNilData.lamInProof_4 hFinSuccEquivEqBy
  have hxf : conePairing (entropyFiltration E.w.W V) (E.ℛ.fractionRingAlgebraMap a Ω X) = 0 := by
    rw [← htop]; exact matrixEqZero_8 (FamElimInrDepNilData.topInProof_2 evalFinrankIdentity).1 (FamElimInrDepNilData.subringTop evalFinrankIdentity).1 hLift_2
  have hyf : conePairing (entropyFiltration E.w.W V) (E.ℛ.fractionRingAlgebraMap a N Y) = 0 := by
    rw [← htop]; exact matrixEqZero_8 (FamElimInrDepNilData.topInProof_2 evalFinrankIdentity).1 (FamElimInrDepNilData.subringTop evalFinrankIdentity).1 hFinSuccEquivEqBy
  have hQuantitativeIdentity_3 : QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (entropyFiltration E.w.W V) := ZeroFreeHalfPlane.Field.QuantitativeImpl.setoidKer_2 (h := E.w.toSubmoduleMaskElimMaskData) hV.1
  have hQuantitativeIdentity_5 : QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData (evalFinrankIdentity.existsCharZeroIsAlgClosed E.w.W) := ZeroFreeHalfPlane.Field.QuantitativeImpl.renamingConditionSubmodule (h := E.w.toSubmoduleMaskElimMaskData) evalFinrankIdentity
  obtain ⟨hTopInProof_48, -, hLift_11⟩ := E.S.resEqMatrix hQuantitativeIdentity_3 hQuantitativeIdentity_5 ihInProof_2 hkx
  obtain ⟨hLift_12, hLift_7, -⟩ := E.S.resEqMatrix hQuantitativeIdentity_3 hQuantitativeIdentity_5 ihInProof_2 uInProof_2
  have uInProof_3 := E.S.polynomialIdentity_12 hQuantitativeIdentity_3 hQuantitativeIdentity_5 ihInProof_2
  have hfm : (entropyFiltration E.w.W V).firstMoment = 0 := ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition.valueEqZero_6 hQuantitativeIdentity_3
  have hgm := E.S.res.resIdentity_2 (entropyFiltration E.w.W V)
  have hnfImpl : radius (entropyFiltration E.w.W V) ≤ E.Z ^ 4 := by
    have h2 : radius (entropyFiltration E.w.W V) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
      rw [radius_sq_entropyFiltration_eq_entropy hV.1]
      calc H V ≤ E.Z ^ 7 := hHZ
        _ ≤ E.Z ^ 8 := pow_le_pow_right₀ hZ1 (by norm_num)
        _ = (E.Z ^ 4) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (valueNonneg _) (by positivity) two_ne_zero).mp h2
  set δ := dist (E.rangeInclusion a (Ω * M) (lift X V)) (E.rangeInclusion a N Y) with hδ
  have hValueNonneg : 0 ≤ δ := dist_nonneg
  have hMatrixEqBy : conePairing (E.rangeInclusion a (Ω * M) (lift X V)) (E.S.polynomialIdentity (entropyFiltration E.w.W V)) ≤ radius (entropyFiltration E.w.W V) * δ := by
    have h := matrixLeDist_2 (E.S.polynomialIdentity (entropyFiltration E.w.W V)) (E.rangeInclusion a (Ω * M) (lift X V)) (E.rangeInclusion a N Y)
    rw [hgm.2] at h
    have hy0 : conePairing (E.S.polynomialIdentity (entropyFiltration E.w.W V)) (E.rangeInclusion a N Y) = 0 := by rw [matrixIdentity, hLift_7, matrixIdentity, hyf]
    rw [matrixIdentity, ← sub_zero (conePairing _ _), ← hy0]
    exact (le_abs_self _).trans h
  have hMatrixEqBy_9 : -(radius (entropyFiltration E.w.W V) * ε) ≤ conePairing (E.ℛ.fractionRingAlgebraMap a (Ω * M) (lift X V)) (entropyFiltration E.w.W V) := by
    have hb := ihInProof_2.matrixIdentity_15 hkx ihInProof_2.constSmul
    rw [hxf, zero_add, matrixEqPow] at hb
    have h1 := matrixLeDist_2 (entropyFiltration E.w.W V) (E.ℛ.fractionRingAlgebraMap a (Ω * M) (lift X V) ⊞₂ entropyFiltration E.w.W V)
      (E.ℛ.fractionRingAlgebraMap a Ω X ⊞₂ entropyFiltration E.w.W V)
    have h2 := matrixLeDist_2 (entropyFiltration E.w.W V) (E.ℛ.fractionRingAlgebraMap a (Ω * M) (lift X V))
      (E.ℛ.fractionRingAlgebraMap a (Ω * M) (lift X V) ⊞₂ entropyFiltration E.w.W V)
    rw [distIdentity_4] at h2
    have hn0Impl : 0 ≤ radius (entropyFiltration E.w.W V) := valueNonneg _
    have h1Impl := (abs_le.mp (h1.trans (mul_le_mul_of_nonneg_left hd₁ hn0Impl))).1
    have h2' := (abs_le.mp h2).1
    rw [matrixIdentity]
    nlinarith
  have hResIdentity_17 := LamDenseIsDenseLamData.distLeMatrix_8 E.S.res (E.ℛ.fractionRingAlgebraMap a (Ω * M) (lift X V)) (entropyFiltration E.w.W V)
  simp only [L2Filtration.shiftByNegFirstMoment, hgm.1, hfm, neg_zero, L2Filtration.natAbsEqX, L2Filtration.matrixIdentity_33, mul_zero, add_zero] at hResIdentity_17
  set ρ : ℝ := (E.Z ^ (k + 3))⁻¹ with hρ
  have kInProof : 0 ≤ ρ := by positivity
  have hInvAntiIdentity_2 : ε ≤ ρ := inv_anti₀ (pow_pos hZ0 _) (pow_le_pow_right₀ hZ1 (by omega))
  have hpowImpl : E.Z ^ 4 * ε = ρ ^ 2 := by
    rw [hε, hρ]; field_simp; ring
  have hs : dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a (Ω * M) (lift X V) ⊞₂ entropyFiltration E.w.W V))
      (E.rangeInclusion a (Ω * M) (lift X V) ⊞₂ E.S.polynomialIdentity (entropyFiltration E.w.W V)) ≤ 2 * ρ := by
    have hs2Impl : dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a (Ω * M) (lift X V) ⊞₂ entropyFiltration E.w.W V))
        (E.rangeInclusion a (Ω * M) (lift X V) ⊞₂ E.S.polynomialIdentity (entropyFiltration E.w.W V)) ^ 2 ≤ (2 * ρ) ^ 2 := by
      have hMvPolynomialEqMul : δ ≤ ε := hd.trans (le_of_eq rfl)
      have hn0Impl : 0 ≤ radius (entropyFiltration E.w.W V) := valueNonneg _
      calc _ ≤ 2 * (radius (entropyFiltration E.w.W V) * δ + radius (entropyFiltration E.w.W V) * ε) := by
            have := hResIdentity_17; unfold LocalResolutionData.rangeInclusion at hMatrixEqBy; linarith
        _ ≤ 2 * (E.Z ^ 4 * ε + E.Z ^ 4 * ε) := by gcongr
        _ = (2 * ρ) ^ 2 := by rw [hpowImpl]; ring
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).mp hs2Impl
  have hA : dist (E.rangeInclusion a Ω X ⊞₂ E.S.polynomialIdentity (entropyFiltration E.w.W V)) (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a (Ω * M) (lift X V) ⊞₂ entropyFiltration E.w.W V)) ≤ ε := by
    rw [← hLift_11, dist_comm]
    exact (E.S.res.distBound_9 _ _).trans hd₁
  have hC : dist (E.rangeInclusion a (Ω * M) (lift X V) ⊞₂ E.S.polynomialIdentity (entropyFiltration E.w.W V)) (E.rangeInclusion a N Y ⊞₂ E.S.polynomialIdentity (entropyFiltration E.w.W V)) ≤ δ := by
    have := distBound (E.rangeInclusion a (Ω * M) (lift X V)) (E.S.polynomialIdentity (entropyFiltration E.w.W V)) (E.rangeInclusion a N Y) (E.S.polynomialIdentity (entropyFiltration E.w.W V))
    rw [dist_self, add_zero] at this
    exact this
  have hcan : dist (E.rangeInclusion a Ω X) (E.rangeInclusion a N Y) =
      dist (E.rangeInclusion a Ω X ⊞₂ E.S.polynomialIdentity (entropyFiltration E.w.W V)) (E.rangeInclusion a N Y ⊞₂ E.S.polynomialIdentity (entropyFiltration E.w.W V)) :=
    (uInProof_3.distBound hTopInProof_48 hLift_12).symm
  have hPowLeT_2 : 4 * ρ ≤ (E.Z ^ k)⁻¹ := by
    have hPowEqLeTrans_7 : (4 : ℝ) ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans E.hZBound (le_self_pow₀ hZ1 (by norm_num)))
    rw [hρ, pow_add, mul_inv]
    calc 4 * ((E.Z ^ k)⁻¹ * (E.Z ^ 3)⁻¹) = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 3)⁻¹) := by ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := by
          gcongr
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have hMvPolynomialEqMul : δ ≤ ε := hd
  rw [hcan]
  calc _ ≤ dist (E.rangeInclusion a Ω X ⊞₂ E.S.polynomialIdentity (entropyFiltration E.w.W V)) (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a (Ω * M) (lift X V) ⊞₂ entropyFiltration E.w.W V)) +
        dist (E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a (Ω * M) (lift X V) ⊞₂ entropyFiltration E.w.W V))
          (E.rangeInclusion a (Ω * M) (lift X V) ⊞₂ E.S.polynomialIdentity (entropyFiltration E.w.W V)) +
        dist (E.rangeInclusion a (Ω * M) (lift X V) ⊞₂ E.S.polynomialIdentity (entropyFiltration E.w.W V)) (E.rangeInclusion a N Y ⊞₂ E.S.polynomialIdentity (entropyFiltration E.w.W V)) :=
        dist_triangle4 _ _ _ _
    _ ≤ ρ + 2 * ρ + ρ := by linarith
    _ ≤ (E.Z ^ k)⁻¹ := by linarith

end ArtinLSeries.LocalResolutionData.MulInvLeIffHceilTheory

end
