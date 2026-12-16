module

public import P.ResidueBoxFamilies.FamilyClosenessBounds.IndepCondition
public import P.ResidueBoxFamilies.FamilyClosenessBounds.TgLam
public import P.ResidueBoxFamilies.FamilyClosenessBounds.DistLeMul
public import P.ResidueBoxFamilies.FamilyClosenessBounds.RangeIoiLeMatrix
public import P.ResidueBoxFamilies.BoxPlaceSplittings.DistBound2
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.MatrixLePow
public import P.ResidueBoxFamilies.FamilyClosenessBounds.MulBound
public import P.ResidueBoxFamilies.FamilyClosenessBounds.XIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.DistLeMatrix
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory.RpowNegOneStopTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0

theorem matrixEqZero_164 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') (hZ' : Loc Z')
    {y : w.A.M.F} (hy : y.firstMoment = 0) (hfix : IsFixedByStabilizer Z y) : conePairing y (entropyFiltration w.A.toGaussianGeometry Z') = 0 := by
  have inlInr : IsPolarToInvariants (0 : w.A.M.F) := fun p _ => by simp
  have h' := (distIdentity_2 h (matrixCondition_2 hy) inlInr (by rw [boxEqTop]; exact matrixCondition_2 hy) hfix (submoduleMatrixIsClosed Z).1.zero
    (submoduleMatrixIsClosed Z').1.zero (submoduleMatrix_3 (W := w.A.toGaussianGeometry) hZ')).2.1
  rw [boxEqTop, xIdentity, matrixEqZero, matrixEqZero_2, add_zero] at h'
  exact h'

theorem measurableCondition_35 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) : MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem measurableCondition_9 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) : MeasurableCondition n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, aaImpl, az⟩ := ha
  obtain ⟨boundedDegreeRename_2, ⟨B, hB⟩, boundedDegreePolynomial, elimInProof_5⟩ := hb
  refine ⟨fun m => (am m).add (boundedDegreeRename_2 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (aaImpl m μ) (boundedDegreePolynomial m μ), fun m hm => ?_⟩
  simp [az m hm, elimInProof_5 m hm]

theorem smulApplySmulEqMul_8 {grImpl : TendstoFinsetSumCondition} {a : ℕ → ℝ → ℝ≥0} (h : grImpl.LamCondition a) (t : ℝ≥0) : grImpl.LamCondition (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.2 m μ hμ, mul_zero]

theorem addApplyAddZero {grImpl : TendstoFinsetSumCondition} {a b : ℕ → ℝ → ℝ≥0} (ha : grImpl.LamCondition a) (hb : grImpl.LamCondition b) :
    grImpl.LamCondition (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem addBound_538 {a b : ℕ → ℝ → ℝ≥0} (h : ∀ j μ, a j μ ≤ b j μ) (j : ℕ) (μ : ℝ) :
    ((1 / 2 : ℝ≥0) • (a + b)) j μ ≤ b j μ := by
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have h1 := h j μ
  have e : (1 / 2 : ℝ≥0) * (b j μ + b j μ) = b j μ := by rw [← two_mul, ← mul_assoc]; norm_num
  calc (1 / 2 : ℝ≥0) * (a j μ + b j μ) ≤ (1 / 2 : ℝ≥0) * (b j μ + b j μ) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) bot_le
    _ = b j μ := e

theorem powLeLog_41 {T x : ℝ} (hT : 1 ≤ T)
    (logBound : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have hT0Impl : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := logBound

theorem logPos_39 {T : ℝ} (hT : 4 ≤ T)
    (logBound : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (hLogLePow_13 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hE1 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have hExpBound_10 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hIndepGt_2 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le hE1 hExpBound_10
  have hCoeffEqPolynomial : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have hq0Impl : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log hq0Impl).symm
      _ ≤ _ := Real.exp_le_exp.mpr hLogLePow_13
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, hLogIdentity_16, hPosOfNeZeroIdentity⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, hExpEqCastPow, hLogIdentity_26⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul hIndepGt_2 hExpBound_10 zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right hLogIdentity_16 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have hGt_9 : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) hExpBound_10).trans hPosOfNeZeroIdentity
  have hAddBound_19 : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) hExpBound_10
  have hAevalGtElim : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hGt_9
  have h11Impl : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have hExpEqCeilLtAddOne_2 : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left h11Impl hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast hAevalGtElim, by exact_mod_cast (lt_of_lt_of_le hAevalGtElim (hAddBound_19.trans hExpEqCastPow)), ?_, hExpEqCastPow,
    powLeLog_41 coefficientNormInProof logBound hGt_9 hExpEqCeilLtAddOne_2, powLeLog_41 coefficientNormInProof logBound (hGt_9.trans (hAddBound_19.trans hExpEqCastPow)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right hCoeffEqPolynomial (by positivity)).trans hPosOfNeZeroIdentity

theorem powBoundInProof_1674 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {N : ℝ} (inlInr : 0 ≤ N) (hN : N ≤ 2 * sc.T ^ (1 / 1000 : ℝ)) :
    1 / sc.T + ResidueFamilyEstimates.oneInProof sc 2 ^ 2 / 50 + ResidueFamilyEstimates.oneInProof sc 2 + N * (4 * ResidueFamilyEstimates.oneInProof sc 2 + sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) ≤
      ResidueFamilyEstimates.oneInProof sc 3 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have he2Impl : ResidueFamilyEstimates.oneInProof sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold ResidueFamilyEstimates.oneInProof; norm_num
  have hExpIdentity_2 : ResidueFamilyEstimates.oneInProof sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by unfold ResidueFamilyEstimates.oneInProof; norm_num
  set b := sc.T ^ (-(1 / 20 : ℝ)) with hb
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  have hb0Impl : 0 ≤ b := Real.rpow_nonneg hT0Impl.le _
  have hs1 : 1 ≤ s := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hRpowLeRpowOfExponentLeIdentity_3 : ResidueFamilyEstimates.oneInProof sc 2 ≤ b := by rw [he2Impl]; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hE2Nonneg : 0 ≤ ResidueFamilyEstimates.oneInProof sc 2 := by rw [he2Impl]; exact Real.rpow_nonneg hT0Impl.le _
  have hRpowLeOneOfOneLeOfNonposIdentity_4 : ResidueFamilyEstimates.oneInProof sc 2 ≤ 1 := by rw [he2Impl]; exact Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have hEqInProof_35 : 1 / sc.T ≤ b := by
    rw [hb, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hsq : ResidueFamilyEstimates.oneInProof sc 2 ^ 2 / 50 ≤ b := by nlinarith
  have hsbImpl : s * b = sc.T ^ (-(49 / 1000 : ℝ)) := by rw [hs, hb, ← Real.rpow_add hT0Impl]; norm_num
  have h12 : (20 : ℝ) ≤ sc.T ^ (323 / 27000 : ℝ) := by
    have e1 : (10 : ℝ) ^ (50 : ℝ) = ((10 : ℝ) ^ (5000 : ℝ)) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    have e2 : (10 : ℝ) ^ (5000 : ℝ) = (10 : ℝ) ^ (5000 : ℕ) := by exact_mod_cast Real.rpow_natCast (10 : ℝ) 5000
    have e3Impl : (10 : ℝ) ^ (50 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by exact_mod_cast Real.rpow_natCast (10 : ℝ) 50
    have h1 : (10 : ℝ) ^ (50 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [e1, e2]; exact Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    have h2 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (323 / 27000 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have h3 : (20 : ℝ) ≤ (10 : ℝ) ^ (50 : ℝ) := by rw [e3Impl]; norm_num
    linarith
  have hsplit : sc.T ^ (-(1 / 27 : ℝ)) = sc.T ^ (-(49 / 1000 : ℝ)) * sc.T ^ (323 / 27000 : ℝ) := by
    rw [← Real.rpow_add hT0Impl]; norm_num
  have hk0Impl : 0 ≤ sc.T ^ (-(49 / 1000 : ℝ)) := Real.rpow_nonneg hT0Impl.le _
  have hfin : 20 * (s * b) ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
    rw [hsbImpl, hExpIdentity_2, hsplit]; nlinarith
  have hinImpl : 4 * ResidueFamilyEstimates.oneInProof sc 2 + b + 1 / sc.T ≤ 6 * b := by linarith
  have hMulIdentityEqSqrt : N * (4 * ResidueFamilyEstimates.oneInProof sc 2 + b + 1 / sc.T) ≤ 2 * s * (6 * b) :=
    mul_le_mul hN hinImpl (by positivity) (by positivity)
  have hMulEqLeMulOfOneLeLeft_20 : b ≤ s * b := le_mul_of_one_le_left hb0Impl hs1
  nlinarith

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory.RpowNegOneStopTheory

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem powLeMatrix_24 (H : IndepCondition w sc grImpl q q' p g g' top lam)
    {ζ₁ : NeZeroFamZModCellData w sc q (p + (1 - lam) • g')} {ζ₂ : NeZeroFamZModCellData w sc q' g} {ζ : NeZeroFamZModCellData w sc q (p + (1 - lam) • g)}
    (hζ₁ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ₁) (hζ₂ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ₂) (hζ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    radius (ζ.Y Z) ^ 2 - ResidueFamilyEstimates.oneInProof sc 3 ≤ conePairing ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry X') (ζ.Y Z) := by
  classical
  have hT := H.subfieldIdentity_2
  have hLeTransIdentity_83 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hcoordEach_2 : (4 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hCastPosIdentity : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, hAevalGtElim, hCastPosIdentity_3, hqQ, hLeTransIdentity_31, ⟨hPosOfNeZeroIdentity, hLogIdentity_16⟩, ⟨hExpEqCastPow, hLogIdentity_26⟩⟩ :=
    RpowNegOneStopTheory.logPos_39 hcoordEach_2 H.logBound hCastPosIdentity H.inrInProof
  haveI : NeZero Q := ⟨hAevalGtElim.ne'⟩
  haveI : NeZero Q₂ := ⟨hCastPosIdentity_3.ne'⟩
  obtain ⟨⟨finiteIndexInProof_22, rpowLeRpowOfExponentLe⟩, ⟨lamInProof_95, tmInProof_2⟩, ⟨lamInProof_89, tmInProof⟩, -, -⟩ := lamInProof_39 H
  have hZImpl : IsUniformLocal Z := IsUniformLocal.computableGt (E' := X') setoidInProof_19
  have hX' : IsUniformLocal X' := IsUniformLocal.snd (E := Z) setoidInProof_19
  have hI : Indep Z X' := IsUniformLocal.pEqZero setoidInProof_19
  have sp := H.of_applyInProof.1
  have sg := H.of_applyInProof.2.1
  have stop := H.of_applyInProof.2.2.2
  have evalEqSuccAbove := H.tiles.1
  have tg := H.tiles.2.1
  have hTilesIdentity := H.tiles.2.2.2
  have monoValuationBound := RpowNegOneStopTheory.measurableCondition_35 sg (1 - lam)
  have transcendentalInProof_15 := RpowNegOneStopTheory.smulApplySmulEqMul_8 tg (1 - lam)
  have mulBoundInProof := RpowNegOneStopTheory.measurableCondition_9 sp monoValuationBound
  have ta := RpowNegOneStopTheory.addApplyAddZero evalEqSuccAbove transcendentalInProof_15
  have hcg : ∀ j μ, ((1 - lam) • g) j μ ≤ (1 - lam) * g' j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (H.subalgebraBound_2 j μ) bot_le
  have hat : ∀ j μ, (p + (1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    rw [Pi.add_apply]
    exact le_trans (add_le_add le_rfl (hcg j μ)) (H.le_top j μ)
  have hpa : ∀ j μ, p j μ ≤ (p + (1 - lam) • g) j μ := fun j μ => by rw [Pi.add_apply]; exact le_self_add
  have hca : ∀ j μ, ((1 - lam) • g) j μ ≤ (p + (1 - lam) • g) j μ := fun j μ => by
    rw [Pi.add_apply]; exact le_add_self
  have hptImpl : ∀ j μ, p j μ ≤ top j μ := fun j μ => (hpa j μ).trans (hat j μ)
  have hct : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => (hca j μ).trans (hat j μ)
  have uniformBounds_48 := RpowNegOneStopTheory.measurableCondition_35 (RpowNegOneStopTheory.measurableCondition_9 sp mulBoundInProof) (1 / 2)
  have xMemMatrix := RpowNegOneStopTheory.smulApplySmulEqMul_8 (RpowNegOneStopTheory.addApplyAddZero evalEqSuccAbove ta) (1 / 2)
  have hm1 : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (p + (1 - lam) • g))) j μ ≤ top j μ := fun j μ =>
    (RpowNegOneStopTheory.addBound_538 hpa j μ).trans (hat j μ)
  obtain ⟨MatrixCenDecData⟩ := (H.logInProof_10 p sp evalEqSuccAbove hptImpl).1 Q hPosOfNeZeroIdentity hLogIdentity_16
  obtain ⟨hLogInProof_18⟩ := (H.logInProof_10 p sp evalEqSuccAbove hptImpl).1 Q₂ hExpEqCastPow hLogIdentity_26
  obtain ⟨lab_2⟩ := (H.logInProof_10 _ mulBoundInProof ta hat).1 Q hPosOfNeZeroIdentity hLogIdentity_16
  obtain ⟨mvPolynomialWittVector_2⟩ := (H.logInProof_10 top stop hTilesIdentity fun _ _ => le_rfl).1 Q hPosOfNeZeroIdentity hLogIdentity_16
  obtain ⟨hLogUniformBounds⟩ := (H.logInProof_10 _ uniformBounds_48 xMemMatrix hm1).1 Q hPosOfNeZeroIdentity hLogIdentity_16
  obtain ⟨hZeroGe_12, leOne⟩ := (H.logInProof_10 _ uniformBounds_48 xMemMatrix hm1).2.1
  have hsupp : ∀ b : ℕ → ℝ → ℝ≥0, (∀ j μ, b j μ ≤ top j μ) → ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < sc.lo :=
    fun b hb m μ h => mvPolynomialWittVector_2.supp m μ fun h0 => h (le_antisymm ((hb m μ).trans h0.le) zero_le)
  have honeImpl : ∀ b : ℕ → ℝ → ℝ≥0, (∀ j μ, b j μ ≤ top j μ) → ∀ m μ, b m μ ≤ 1 :=
    fun b hb m μ => (hb m μ).trans (mvPolynomialWittVector_2.le_one m μ)
  have haddImpl : rangeIoi sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) =
      rangeIoi sc.n p (p + (1 - lam) • g) + rangeIoi sc.n ((1 - lam) • g) (p + (1 - lam) • g) :=
    ResidueFamilyEstimates.MeasureIooLtTopOfForallSdiffEqZeroTheory.addIdentity_348 sc.n p ((1 - lam) • g) (p + (1 - lam) • g)
      (ResidueFamilyEstimates.MeasureIooLtTopOfForallSdiffEqZeroTheory.integrableOnGtIoi_8 sp.1 mulBoundInProof.1 (honeImpl p hptImpl) (honeImpl _ hat) (hsupp p hptImpl))
      (ResidueFamilyEstimates.MeasureIooLtTopOfForallSdiffEqZeroTheory.integrableOnGtIoi_8 monoValuationBound.1 mulBoundInProof.1 (honeImpl _ hct) (honeImpl _ hat) (hsupp _ hct))
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.expLeAdd
    rw [h] at h1
    simp at h1
  have hw := sc.existsComputableEffectiveCase P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.naturalInProof P hP
  have hHahnSeriesIdentity : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
  have transvectionInProof_6 : rangeIoi sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (rangeIoiLeLog mulBoundInProof.1 (honeImpl _ hat) hHahnSeriesIdentity fun m μ h => by
      obtain ⟨h1, h2⟩ := hsupp _ hat m μ h
      exact ⟨h1, h2.trans_le (hw.1.trans hw.2)⟩).trans hT.2.1
  have hn := abs_le.mp (hζ.powEqFinrank Z hZImpl)
  have inlInr := valueNonneg (ζ.Y Z)
  have hs1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have powLePowIffRightOfLtOne : 1 / sc.T ≤ 1 := (div_le_one hT0Impl).2 coefficientNormInProof
  have hNle : radius (ζ.Y Z) ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by nlinarith [hn.2, transvectionInProof_6, powLePowIffRightOfLtOne, hs1, inlInr]
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (by positivity)).trans H.qq
  have hqqImpl : (q' : ℝ) ≤ q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ coefficientNormInProof)).trans hq
  have hLeMulOfOneLeRightIdentity_2 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ coefficientNormInProof)).trans hqQ
  have hPosOfNeZeroIdentity_2 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hshift := ResidueFamilyEstimates.distBound_91 (a := p) (θ := lam) H.submoduleBound_27 H.lamLeExp hqQ hLogIdentity_16 hT MatrixCenDecData hLeTransIdentity_31 hLogIdentity_26 hLogInProof_18 rpowLeRpowOfExponentLe
    (β := X') hX'.1 hX'
    (by
      rw [hX'.H, ZMod.card]
      exact (Real.log_le_log hPosOfNeZeroIdentity_2 (hqqImpl.trans hLeMulOfOneLeRightIdentity_2)).trans hLogIdentity_16)
    hZImpl hI (fun d : ZMod q' => -((d.val : ℕ) : ℤ)) (fun d => by
      have hvImpl : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
      have habs : |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by
        push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
      rw [habs]
      calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
            mul_le_mul_of_nonneg_right hvImpl (by positivity)
        _ ≤ (q : ℝ) := hq)
  have hsh : mvPolynomialPolynomial_2 Z ((fun d : ZMod q' => -((d.val : ℕ) : ℤ)) ∘ X') = fun o => Z o - ((X' o).val : ZMod q) := by
    funext o; simp [mvPolynomialPolynomial_2, sub_eq_add_neg]
  rw [hsh] at hshift
  have h1 := ResidueFamilyEstimates.matrixLePow_5 hqQ hLogIdentity_16 hT MatrixCenDecData lab_2 hLogUniformBounds leOne rpowLeRpowOfExponentLe hζ hZImpl
  have hsum := distLeMul_50 H hζ₁ hζ₂ rpowLeRpowOfExponentLe tmInProof_2 tmInProof setoidInProof_19
  have hF0 : conePairing (ζ.Y Z) (entropyFiltration w.A.toGaussianGeometry X') = 0 :=
    RpowNegOneStopTheory.matrixEqZero_164 hI hX'.1 (ζ.mean Z hZImpl) (ζ.fix Z hZImpl)
  have hkeyImpl : rangeIoi sc.n ((1 - lam) • g) (p + (1 - lam) • g) - ResidueFamilyEstimates.oneInProof sc 2 ≤
      conePairing (lamInProof_95.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lamInProof_89.Y X') (ζ.Y Z) :=
    rangeIoiLeMatrix_3 H tmInProof_2 tmInProof mulBoundInProof ta hat hζ setoidInProof_19
  set l := ζ.Y Z with hl
  set F := entropyFiltration w.A.toGaussianGeometry X' with hF
  set Yv : MixedSampleSpace → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with topInProof_64
  set e := finiteIndexInProof_22.Y Yv ⊞₂ lam • F with he
  set e' := finiteIndexInProof_22.Y Z ⊞₂ lam • F with heImpl
  set f := lamInProof_95.Y Yv ⊞₂ lamInProof_89.Y X' with hf
  set ToRToRIdentityCondition := (ζ₁.Y Yv ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • F with hQp
  have L1 := (abs_le.mp ((ArithmeticProofFramework.RadialMetricAction.matrixLeDist_2 l ToRToRIdentityCondition (e ⊞₂ f)).trans
    (mul_le_mul_of_nonneg_left hsum inlInr))).1
  have L2 := ArithmeticProofFramework.RadialMetricAction.matrixBound l e f
  have SubmoduleFinrankCondition := (abs_le.mp ((ArithmeticProofFramework.RadialMetricAction.matrixLeDist_2 l e e').trans (mul_le_mul_of_nonneg_left hshift inlInr))).1
  have ModelSequenceOfBlowupsCondition := ArithmeticProofFramework.RadialMetricAction.matrixBound l (finiteIndexInProof_22.Y Z) (lam • F)
  have LieSubmoduleCondition : conePairing l (lam • F) = 0 := by rw [ArithmeticProofFramework.RadialMetricAction.matrixIdentity_2, hF0, mul_zero]
  have GrpOverDetCondition : conePairing l f = conePairing f l := ArithmeticProofFramework.RadialMetricAction.matrixIdentity l f
  have IsSymmMatrixCondition : conePairing l (finiteIndexInProof_22.Y Z) = conePairing (finiteIndexInProof_22.Y Z) l := ArithmeticProofFramework.RadialMetricAction.matrixIdentity _ _
  have LieSubmoduleSubmoduleCondition := (abs_le.mp h1).1
  have hnum := RpowNegOneStopTheory.powBoundInProof_1674 hT inlInr hNle
  have hpos : 0 ≤ radius l * (sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) := by positivity
  have hexpImpl : radius l * (4 * ResidueFamilyEstimates.oneInProof sc 2 + sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) =
      radius l * (3 * ResidueFamilyEstimates.oneInProof sc 2) + radius l * ResidueFamilyEstimates.oneInProof sc 2 + radius l * (sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) := by ring
  rw [ArithmeticProofFramework.RadialMetricAction.matrixIdentity]
  have hFamGt : -(radius l * (3 * ResidueFamilyEstimates.oneInProof sc 2)) ≤ conePairing l ToRToRIdentityCondition - conePairing l (e ⊞₂ f) := L1
  have hZModIdentity_31 : conePairing l e + conePairing l f ≤ conePairing l (e ⊞₂ f) := L2
  have A1 : conePairing l e + conePairing l f - radius l * (3 * ResidueFamilyEstimates.oneInProof sc 2) ≤ conePairing l ToRToRIdentityCondition := by linarith [hFamGt, hZModIdentity_31]
  have A2 : conePairing l (finiteIndexInProof_22.Y Z) - radius l * ResidueFamilyEstimates.oneInProof sc 2 ≤ conePairing l e := by linarith [SubmoduleFinrankCondition, ModelSequenceOfBlowupsCondition, LieSubmoduleCondition]
  have BallEncardCondition : rangeIoi sc.n p (p + (1 - lam) • g) - ResidueFamilyEstimates.oneInProof sc 2 ^ 2 / 100 ≤ conePairing l (finiteIndexInProof_22.Y Z) := by linarith [IsSymmMatrixCondition, LieSubmoduleSubmoduleCondition]
  have BallSigCondition : rangeIoi sc.n ((1 - lam) • g) (p + (1 - lam) • g) - ResidueFamilyEstimates.oneInProof sc 2 ≤ conePairing l f := by linarith [GrpOverDetCondition, hkeyImpl]
  have BallDifferentiableOnCondition : radius l ^ 2 ≤ rangeIoi sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) + 1 / sc.T := by linarith [hn.1]
  have he0 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 2 ^ 2 := sq_nonneg _
  linarith [A1, A2, BallEncardCondition, BallSigCondition, BallDifferentiableOnCondition, haddImpl, hnum, hpos, hexpImpl]

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory
