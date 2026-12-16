module

public import P.BinaryFormInterpolation.NodeTaylorMatrices.NodeSub
public import P.BinaryFormInterpolation.NodePolynomials.NodePolynomial
public import P.BinaryFormInterpolation.NodeTaylorMatrices.RangeLePow
public import P.BinaryFormInterpolation.NodeTaylorMatrices.NodeStep
public import P.BinaryFormInterpolation.NodeTaylorMatrices.RevPerm
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.OtherEqOfForallGeIff
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace TaylorMatrix

theorem rangeLeLog_11 {k ν : ℕ} (hk : 1 ≤ k) :
    ∑ s ∈ Finset.range ν, lamBinEntropy (12 * k * 2 ^ s) ≤ 60 * k * (2 : ℝ) ^ ν * Real.log (2 * k * (2 : ℝ) ^ ν) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
  have hL : Real.log 2 ≤ Real.log (2 * k * (2 : ℝ) ^ ν) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  have hLogEqBy_52 : Real.log 12 ≤ 4 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have htermImpl : ∀ s ∈ Finset.range ν, lamBinEntropy (12 * k * 2 ^ s) ≤
      12 * k * (2 : ℝ) ^ s * (5 * Real.log (2 * k * (2 : ℝ) ^ ν)) := by
    intro s hs
    have hs' : s < ν := Finset.mem_range.1 hs
    have h2s : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ ν := pow_le_pow_right₀ (by norm_num) hs'.le
    unfold lamBinEntropy
    push_cast
    have hle : Real.log (2 * (12 * k * 2 ^ s)) ≤ 5 * Real.log (2 * k * (2 : ℝ) ^ ν) := by
      have e : (2 : ℝ) * (12 * k * 2 ^ s) = 12 * (2 * k * 2 ^ s) := by ring
      rw [e, Real.log_mul (by norm_num) (by positivity)]
      have : Real.log (2 * k * 2 ^ s) ≤ Real.log (2 * k * (2 : ℝ) ^ ν) :=
        Real.log_le_log (by positivity) (by nlinarith)
      linarith
    have h0 : (0 : ℝ) ≤ 12 * k * 2 ^ s := by positivity
    exact mul_le_mul_of_nonneg_left hle h0
  calc ∑ s ∈ Finset.range ν, lamBinEntropy (12 * k * 2 ^ s)
      ≤ ∑ s ∈ Finset.range ν, 12 * k * (2 : ℝ) ^ s * (5 * Real.log (2 * k * (2 : ℝ) ^ ν)) :=
        Finset.sum_le_sum htermImpl
    _ = 60 * k * (∑ s ∈ Finset.range ν, (2 : ℝ) ^ s) * Real.log (2 * k * (2 : ℝ) ^ ν) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ 60 * k * (2 : ℝ) ^ ν * Real.log (2 * k * (2 : ℝ) ^ ν) := by
        have hgeom : ∑ s ∈ Finset.range ν, (2 : ℝ) ^ s ≤ (2 : ℝ) ^ ν := by
          have := geom_sum_eq (x := (2 : ℝ)) (by norm_num) ν
          rw [this]; norm_num
        have hLogNonneg : 0 ≤ Real.log (2 * k * (2 : ℝ) ^ ν) := le_trans (Real.log_nonneg (by norm_num)) hL
        have : (0 : ℝ) ≤ 60 * k := by positivity
        gcongr

theorem mulLeLog_15 {k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R) : lamBinEntropy (6 * k) ≤ 24 * k * R * Real.log (2 * k * R) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hL : Real.log 2 ≤ Real.log (2 * k * R) := Real.log_le_log (by norm_num) (by nlinarith)
  have hLogLePow_17 : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  unfold lamBinEntropy
  push_cast
  have e : (2 : ℝ) * (6 * k) = 6 * (2 * k) := by ring
  rw [e, Real.log_mul (by norm_num) (by positivity)]
  have h1 : Real.log (2 * k) ≤ Real.log (2 * k * R) := Real.log_le_log (by positivity) (by nlinarith)
  have h2 : 0 ≤ Real.log (2 * k * R) := le_trans (Real.log_nonneg (by norm_num)) hL
  have h3 : Real.log 6 + Real.log (2 * k) ≤ 4 * Real.log (2 * k * R) := by linarith
  have h4 : 6 * (k : ℝ) * (Real.log 6 + Real.log (2 * k)) ≤ 6 * k * (4 * Real.log (2 * k * R)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 24 * (k : ℝ) * Real.log (2 * k * R) ≤ 24 * k * R * Real.log (2 * k * R) := by
    have : (0 : ℝ) ≤ 24 * k * Real.log (2 * k * R) := by positivity
    nlinarith
  linarith

theorem rEqLog : ∃ C : ℝ, ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (k : ℕ) (E : SupportMonomialDataMatrixDegData A k) (node : Fin k → ℤ) (H R ν : ℕ),
    1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, E.existsIsUnitFactorial v = zMod_9 (node v)) →
    (∀ v, E.R v = R) → R = 2 ^ ν →
      d.D (E.ringHomBound (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, radius (E.z v) ^ 2 +
        C * k * R * Real.log (2 * k * R) := by
  obtain ⟨C2Impl, submoduleMatrix_8, hD⟩ := nodeBound_2
  obtain ⟨logHeightDistinct, submoduleMatrix_21, hB⟩ := nodeLeLog
  obtain ⟨fEqFinrank, hF⟩ := oneLeDeg
  refine ⟨61 * C2Impl + 25 * logHeightDistinct + |fEqFinrank|, fun A d k E node H R ν hk hinj hH hn hgzImpl hValueEqZero_16 hAddIdentity_34 => ?_⟩
  subst hAddIdentity_34
  have hz : ∀ v, IsIntegerStepWithin (E.z v) (2 ^ ν) := fun v => by
    have h := E.int v
    rwa [hValueEqZero_16 v] at h
  have hfin : ∀ v, A.IsFiniteStepGenerated (E.z v) := E.fin
  have hHImpl : (0 : ℝ) ≤ Real.log (2 * H) :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ H := (by exact_mod_cast hH); linarith)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hstepImpl : ∀ t, matrixPowerSeries node d (2 ^ t) (subInProof_64 E.z (2 ^ t)) ≤ matrixPowerSeries node d 1 (subInProof_64 E.z 1) +
      ∑ s ∈ Finset.range t, (C2Impl * k * ((2 ^ s : ℕ) : ℝ) * Real.log (2 * H) *
        ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (FiniteMassSubmoduleSystem.rank ((E.z v).step (i : ℝ)) + 1 - FiniteMassSubmoduleSystem.rank ((E.z v).step (1 - (i : ℝ)))) +
        C2Impl * lamBinEntropy (12 * k * 2 ^ s)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have h := hD A d k node H (2 ^ t) E.z hinj hH hn Nat.one_le_two_pow hfin
      have e : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
      rw [e]
      linarith [h, ih]
  have hdy : ∑ s ∈ Finset.range ν, ((2 ^ s : ℕ) : ℝ) * ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
      (FiniteMassSubmoduleSystem.rank ((E.z v).step (i : ℝ)) + 1 - FiniteMassSubmoduleSystem.rank ((E.z v).step (1 - (i : ℝ)))) ≤
      ∑ v, radius (E.z v) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    have h := rangeLePow_8 (hz v) ν
    have e : ∀ t : ℕ, (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := fun t => pow_succ' 2 t
    simp only [e] at h
    simp_rw [← Finset.mul_sum]
    push_cast
    exact h
  have hsplit : ∑ s ∈ Finset.range ν, (C2Impl * k * ((2 ^ s : ℕ) : ℝ) * Real.log (2 * H) *
        ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (FiniteMassSubmoduleSystem.rank ((E.z v).step (i : ℝ)) + 1 - FiniteMassSubmoduleSystem.rank ((E.z v).step (1 - (i : ℝ)))) +
        C2Impl * lamBinEntropy (12 * k * 2 ^ s)) =
      C2Impl * k * Real.log (2 * H) * ∑ s ∈ Finset.range ν, ((2 ^ s : ℕ) : ℝ) * ∑ v, ∑ i ∈ Finset.Ioc (2 ^ s : ℕ) (2 * 2 ^ s),
          (FiniteMassSubmoduleSystem.rank ((E.z v).step (i : ℝ)) + 1 - FiniteMassSubmoduleSystem.rank ((E.z v).step (1 - (i : ℝ)))) +
        C2Impl * ∑ s ∈ Finset.range ν, lamBinEntropy (12 * k * 2 ^ s) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => by ring
  have hcoefImpl : (0 : ℝ) ≤ C2Impl * k * Real.log (2 * H) := by positivity
  have hA := mul_le_mul_of_nonneg_left hdy hcoefImpl
  have hM := mul_le_mul_of_nonneg_left (rangeLeLog_11 (ν := ν) hk) submoduleMatrix_8
  have hbase := hB A d k node H (2 ^ ν) E.z hinj hH hn hfin hz
  have hMulLeMulOfNonnegLeftIdentity_50 := mul_le_mul_of_nonneg_left (mulLeLog_15 hk (Nat.one_le_two_pow (n := ν))) submoduleMatrix_21
  have hToBlocksEqSym := hF A d k E node (2 ^ ν) hk hinj hgzImpl hValueEqZero_16 Nat.one_le_two_pow
  have hdegImpl := degEqSum d E hValueEqZero_16
  have mulPos_20 : matrixPowerSeries node d (2 ^ ν) (subInProof_64 E.z (2 ^ ν)) =
      d.deg (subInProof_64 E.z (2 ^ ν)) - d.deg (pull node (2 ^ ν) (subInProof_64 E.z (2 ^ ν))) := rfl
  have hst := hstepImpl ν
  rw [hsplit] at hst
  have hS : (0 : ℝ) ≤ ∑ v, radius (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hE : (0 : ℝ) ≤ k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) := by
    have : (1 : ℝ) ≤ ((2 ^ ν : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have : (0 : ℝ) ≤ Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) := Real.log_nonneg (by nlinarith)
    positivity
  have hC3 : fEqFinrank * k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) ≤
      |fEqFinrank| * (k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ))) := by
    rw [show fEqFinrank * k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ)) =
      fEqFinrank * (k * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ ν : ℕ) : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self fEqFinrank) hE
  have hT : (0 : ℝ) ≤ k * Real.log (2 * H) * ∑ v, radius (E.z v) ^ 2 := by positivity
  push_cast at hToBlocksEqSym hA hM hbase hMulLeMulOfNonnegLeftIdentity_50 hst hC3 hE ⊢
  nlinarith [hToBlocksEqSym, hA, hM, hbase, hMulLeMulOfNonnegLeftIdentity_50, hst, hC3, hE, hT, hdegImpl, mulPos_20, abs_nonneg fEqFinrank]

theorem oneLeLog_18 : ∃ C : ℝ, ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (k : ℕ) (E : SupportMonomialDataMatrixDegData A k) (node : Fin k → ℤ) (H R : ℕ),
    1 ≤ k → Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, E.existsIsUnitFactorial v = zMod_9 (node v)) →
    (∀ v, E.R v = R) → 1 ≤ R →
      d.D (E.ringHomBound (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, radius (E.z v) ^ 2 +
        C * k * R * Real.log (2 * k * R) := by
  obtain ⟨C, hC⟩ := rEqLog
  refine ⟨4 * |C|, fun A d k E node H R hk hinj hH hn hgzImpl hValueEqZero_16 hR => ?_⟩
  have hR1 : R ≤ 2 ^ (Nat.log 2 R + 1) := (Nat.lt_pow_succ_log_self (by norm_num) R).le
  have hR2Impl : 2 ^ (Nat.log 2 R + 1) ≤ 2 * R := by
    have := Nat.pow_log_le_self 2 (by omega : R ≠ 0)
    rw [pow_succ']
    omega
  have hint : ∀ v, IsIntegerStepWithin (E.z v) (2 ^ (Nat.log 2 R + 1)) := fun v => by
    have h := E.int v
    rw [hValueEqZero_16 v] at h
    exact h.mono hR1
  let E' : SupportMonomialDataMatrixDegData A k := ⟨BinaryForms.SubSatTheory.dataInProof_4 E.toData (fun _ => 2 ^ (Nat.log 2 R + 1)) hint, E.existsIsUnitFactorial, E.cast,
    E.one, E.fin, E.H, E.bound⟩
  have h := hC A d k E' node H (2 ^ (Nat.log 2 R + 1)) (Nat.log 2 R + 1) hk hinj hH hn hgzImpl (fun _ => rfl) rfl
  have hoff : E.subalgebraMvPolynomial (1, 0) := by
    refine ⟨by simp, fun v => ?_⟩
    simp [BinaryForms.Data.natDegreeNeEval, E.cast v, hgzImpl v, zMod_9, intMatrixCast]
  have hSLeUniv : E.ringHomBound (1, 0) = E'.ringHomBound (1, 0) := by
    rw [← E.toData.stepIdentityUnusedVariablesEq hoff, ← BinaryForms.SubSatTheory.dataIdentity_2 E.toData (fun _ => 2 ^ (Nat.log 2 R + 1)) hint (1, 0)]
    exact E'.toData.stepIdentityUnusedVariablesEq hoff
  have h' : d.D (E.ringHomBound (1, 0)) ≤ ∑ v, d.D (E.z v) + C * k * Real.log (2 * H) * ∑ v, radius (E.z v) ^ 2 +
      C * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) := by
    rw [hSLeUniv]
    exact h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have sqrtCard_3 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hp1 : (R : ℝ) ≤ ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) := by exact_mod_cast hR1
  have hp2 : ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) ≤ 2 * R := by exact_mod_cast hR2Impl
  have hHImpl : (0 : ℝ) ≤ Real.log (2 * H) :=
    Real.log_nonneg (by have h1 : (1 : ℝ) ≤ H := (by exact_mod_cast hH); linarith)
  have hS : (0 : ℝ) ≤ ∑ v, radius (E.z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hL0Impl : Real.log 2 ≤ Real.log (2 * k * R) := Real.log_le_log (by norm_num) (by nlinarith)
  have differentiableOnEqExp : Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤ 2 * Real.log (2 * k * R) := by
    have e1 : Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤ Real.log (2 * (2 * k * R)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (x := 2) (y := 2 * (k : ℝ) * R) (by norm_num) (by positivity)] at e1
    linarith
  have hLogEqLogNonneg_2 : 0 ≤ Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have a1 : C * k * Real.log (2 * H) * ∑ v, radius (E.z v) ^ 2 ≤
      4 * |C| * k * Real.log (2 * H) * ∑ v, radius (E.z v) ^ 2 := by
    have hX : (0 : ℝ) ≤ k * Real.log (2 * H) * ∑ v, radius (E.z v) ^ 2 := by positivity
    have hc : C ≤ 4 * |C| := by linarith [le_abs_self C, abs_nonneg C]
    have := mul_le_mul_of_nonneg_right hc hX
    linarith
  have a2 : C * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤
      4 * |C| * k * R * Real.log (2 * k * R) := by
    have hY0Impl : (0 : ℝ) ≤ k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) *
        Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) := by positivity
    have hY : k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ) * Real.log (2 * k * ((2 ^ (Nat.log 2 R + 1) : ℕ) : ℝ)) ≤
        k * (2 * R) * (2 * Real.log (2 * k * R)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hp2 (by positivity)) differentiableOnEqExp hLogEqLogNonneg_2 (by positivity)
    have b1Impl := mul_le_mul_of_nonneg_right (le_abs_self C) hY0Impl
    have b2Impl := mul_le_mul_of_nonneg_left hY (abs_nonneg C)
    nlinarith [b1Impl, b2Impl]
  linarith [h', a1, a2]

end TaylorMatrix

end ArtinLSeries.NodeInterpolation
