module

public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.UniformVariables.FoundationsLemmas
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.UniformVariables.ActAct
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard2
public import P.ResidueBoxFamilies.UniformVariables.ProdEqMulProdSdiffSingletonOfMemRpowNonneg
public import P.GaloisPrimeEstimates.ScaleParameters.CardLeMatrix
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.ResidueGeometry.ResidueApproximation.ZModInr
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd2
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.ScaleParameters.NegLeNegTransLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ValAddOfLtValCastOfLtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)]

private theorem hcoordEachDivEqMulInvLe {x T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ x) (hx : x ≤ 4 * (T ^ 4)⁻¹) :
    binEntropyBound x T ≤ 3 / T := by
  have hT0Impl : 0 < T := by linarith
  have hcoordEach_2 : 4 * (T ^ 4)⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 4]
  have hb := binEntropyLeMul_2 h0 (hx.trans hcoordEach_2)
  have hsx : √x ≤ 2 / T ^ 2 := by
    calc √x ≤ √(4 * (T ^ 4)⁻¹) := Real.sqrt_le_sqrt hx
      _ = 2 / T ^ 2 := by
        rw [show 4 * (T ^ 4)⁻¹ = (2 / T ^ 2) ^ 2 by field_simp; ring]
        exact Real.sqrt_sq (by positivity)
  have hxTImpl : x * T ≤ 3 / T ^ 2 := by
    calc x * T ≤ 4 * (T ^ 4)⁻¹ * T := mul_le_mul_of_nonneg_right hx hT0Impl.le
      _ = 4 / T ^ 3 := by field_simp
      _ ≤ 3 / T ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hT0Impl 2]
  unfold binEntropyBound
  calc √(Real.binEntropy x + x * T) ≤ √((3 / T) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : (3 / T) ^ 2 = 6 / T ^ 2 + 3 / T ^ 2 := by field_simp; ring
        rw [this]
        have : 3 * √x ≤ 6 / T ^ 2 := by
          calc 3 * √x ≤ 3 * (2 / T ^ 2) := by gcongr
            _ = 6 / T ^ 2 := by ring
        linarith
    _ = 3 / T := Real.sqrt_sq (by positivity)

private theorem rpowNatCastRpowMulLe {τ S T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ 2 * (T ^ 3)⁻¹)
    (hS0 : 0 ≤ S) (hS : S ≤ T) : toFunToLex τ S ≤ 3 / T := by
  have hT0Impl : 0 < T := by linarith
  have ltTransPolynomialIdentityLt : τ ^ ((3 : ℝ) / 4) ≤ 2 / T ^ 2 := by
    have hp : (τ ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = τ ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
      norm_num
    have hInrEqLog_2 : τ ^ (3 : ℕ) ≤ (2 / T ^ 2) ^ (4 : ℕ) := by
      calc τ ^ (3 : ℕ) ≤ (2 * (T ^ 3)⁻¹) ^ (3 : ℕ) := pow_le_pow_left₀ h0 hτ 3
        _ = 8 / T ^ 9 := by field_simp; ring
        _ ≤ 16 / T ^ 8 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (0:ℝ) < T ^ 8 := by positivity
          nlinarith
        _ = (2 / T ^ 2) ^ (4 : ℕ) := by field_simp; ring
    rw [← hp] at hInrEqLog_2
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hInrEqLog_2
  have hSMembership_3 : τ * S ≤ 2 / T ^ 2 := by
    calc τ * S ≤ 2 * (T ^ 3)⁻¹ * T := mul_le_mul hτ hS hS0 (by positivity)
      _ = 2 / T ^ 2 := by field_simp
  unfold toFunToLex
  calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((3 / T) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : (3 / T) ^ 2 = 9 / T ^ 2 := by ring
        rw [this]
        have : (0:ℝ) ≤ 1 / T ^ 2 := by positivity
        have e8 : 3 * (2 / T ^ 2) + 2 / T ^ 2 = 8 / T ^ 2 := by ring
        have intermediateFieldIndepConditionMap : 8 / T ^ 2 ≤ 9 / T ^ 2 := by gcongr; norm_num
        linarith
    _ = 3 / T := Real.sqrt_sq (by positivity)

theorem sqrtLeAdd (hT : TendstoNhdsCondition sc) {M : ℝ} (hM0Impl : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) {τ S : ℝ}
    (inlInProof_57 : 0 ≤ τ) (hτ : τ ≤ 2 * M * (sc.T ^ 4)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ sc.T) :
    M * (70 * sc.e + 40 * binEntropyBound (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) +
      2 * (M * (50 * sc.e + 4 * binEntropyBound (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T)) + M * sc.T ^ (-10 : ℝ) +
      100 * M * √sc.T * toFunToLex τ S ≤ oneInProof sc 1 * √M := by
  set T := sc.T with hTdef
  have hTBound_2 : 100 ≤ T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have he0 := sc.valuePos
  have he1 : sc.e ≤ 1 / T := sc.addLeLog
  have hValuePosIdentity_9 := sc.valuePos_2
  have tendstoAtTop_25 : sc.τ ≤ (T ^ 4)⁻¹ / 2 := by
    have h1 : sc.e ≤ 1 / 100 := he1.trans (by rw [div_le_div_iff₀ hT0Impl (by norm_num)]; linarith)
    have h4 : sc.e ^ 4 ≤ 1 / 2 := by
      have : sc.e ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ he0.le h1 4
      linarith [show ((1:ℝ) / 100) ^ 4 ≤ 1 / 2 by norm_num]
    calc sc.τ ≤ (sc.e / T) ^ 4 := sc.hPowBound_2
      _ = sc.e ^ 4 * (T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]
      _ ≤ 1 / 2 * (T ^ 4)⁻¹ := by gcongr
      _ = (T ^ 4)⁻¹ / 2 := by ring
  have hExpBound_10 : (T ^ 10)⁻¹ ≤ (T ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
  have hF1Impl : binEntropyBound (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 3 / T :=
    hcoordEachDivEqMulInvLe hTBound_2 (by positivity) (by linarith)
  have hMap_2 : binEntropyBound (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 3 / T :=
    hcoordEachDivEqMulInvLe hTBound_2 (by positivity) (by linarith)
  have hPowIdentity_209 : T ^ (-10 : ℝ) ≤ 1 / T := by
    calc T ^ (-10 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have hLogLePow_14 : M ≤ T := hM.trans (by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = T := Real.rpow_one T)
  have hInrEqLog_2 : τ ≤ 2 * (T ^ 3)⁻¹ := by
    calc τ ≤ 2 * M * (T ^ 4)⁻¹ := hτ
      _ ≤ 2 * T * (T ^ 4)⁻¹ := by gcongr
      _ = 2 * (T ^ 3)⁻¹ := by field_simp
  have hK : toFunToLex τ S ≤ 3 / T := rpowNatCastRpowMulLe hTBound_2 inlInProof_57 hInrEqLog_2 hS0 hS
  set r := √T with maxInProof_116
  have hr0 : 0 < r := Real.sqrt_pos.2 hT0Impl
  have hrrImpl : r * r = T := Real.mul_self_sqrt hT0Impl.le
  have hr1 : 1 ≤ r := by
    rw [maxInProof_116, show (1:ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt coefficientNormInProof
  have hsum : M * (70 * sc.e + 40 * binEntropyBound (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T) +
      2 * (M * (50 * sc.e + 4 * binEntropyBound (2 * (T ^ 4)⁻¹ + sc.τ) T)) + M * T ^ (-10 : ℝ) +
      100 * M * r * toFunToLex τ S ≤ 615 * M / r := by
    have a1 : M * (70 * sc.e + 40 * binEntropyBound (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T) ≤ M * (190 / T) := by
      apply mul_le_mul_of_nonneg_left _ hM0Impl
      have : 70 * sc.e ≤ 70 / T := by
        calc 70 * sc.e ≤ 70 * (1 / T) := by gcongr
          _ = 70 / T := by ring
      have : 40 * binEntropyBound (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 120 / T := by
        calc 40 * binEntropyBound (2 * (T ^ 10)⁻¹ + 2 * sc.τ) T ≤ 40 * (3 / T) := by gcongr
          _ = 120 / T := by ring
      have : (190 : ℝ) / T = 70 / T + 120 / T := by ring
      linarith
    have a2 : 2 * (M * (50 * sc.e + 4 * binEntropyBound (2 * (T ^ 4)⁻¹ + sc.τ) T)) ≤ M * (124 / T) := by
      have : 50 * sc.e + 4 * binEntropyBound (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 62 / T := by
        have b1Impl : 50 * sc.e ≤ 50 * (1 / T) := by gcongr
        have b2Impl : 4 * binEntropyBound (2 * (T ^ 4)⁻¹ + sc.τ) T ≤ 4 * (3 / T) := by gcongr
        have : (62 : ℝ) / T = 50 * (1 / T) + 4 * (3 / T) := by ring
        linarith
      have := mul_le_mul_of_nonneg_left this hM0Impl
      have e : M * (124 / T) = 2 * (M * (62 / T)) := by ring
      linarith
    have a3 : M * T ^ (-10 : ℝ) ≤ M * (1 / T) := mul_le_mul_of_nonneg_left hPowIdentity_209 hM0Impl
    have a4Impl : 100 * M * r * toFunToLex τ S ≤ 100 * M * r * (3 / T) := by
      apply mul_le_mul_of_nonneg_left hK; positivity
    have hT' : T = r * r := hrrImpl.symm
    have c1 : M * (190 / T) + M * (124 / T) + M * (1 / T) = 315 * M / r * (1 / r) := by
      rw [hT']; field_simp; ring
    have c2 : 100 * M * r * (3 / T) = 300 * M / r := by rw [hT']; field_simp; ring
    have c3Impl : 315 * M / r * (1 / r) ≤ 315 * M / r := by
      have : 0 ≤ 315 * M / r := by positivity
      have : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr1
      nlinarith
    have ofNatCond : (615 : ℝ) * M / r = 315 * M / r + 300 * M / r := by ring
    linarith
  refine hsum.trans ?_
  have hm0 : 0 ≤ √M := Real.sqrt_nonneg M
  have hm : √M ≤ T ^ (1 / 2000 : ℝ) := by
    calc √M ≤ √(T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hPowEqBy_770 : (615 : ℝ) ≤ T ^ (997 / 6000 : ℝ) := by
    have hbig : (615 : ℝ) ^ 7 ≤ T := by
      have memComplSingletonIff : (615 : ℝ) ^ 7 ≤ 10 ^ 20 := by norm_num
      have hPowEqPowLePowRight_189 : (10 : ℝ) ^ 20 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact memComplSingletonIff.trans (hPowEqPowLePowRight_189.trans hT.1)
    calc (615 : ℝ) = ((615 : ℝ) ^ 7) ^ ((7 : ℕ)⁻¹ : ℝ) := by
          rw [Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
      _ ≤ T ^ ((7 : ℕ)⁻¹ : ℝ) := Real.rpow_le_rpow (by positivity) hbig (by positivity)
      _ ≤ T ^ (997 / 6000 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hkeyImpl : 615 * √M ≤ T ^ (-(1 / 3) : ℝ) * r := by
    have hr' : r = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
    have expInProof_148 : T ^ (-(1 / 3) : ℝ) * r = T ^ (1 / 2000 : ℝ) * T ^ (997 / 6000 : ℝ) := by
      rw [hr', ← Real.rpow_add hT0Impl, ← Real.rpow_add hT0Impl]; norm_num
    rw [expInProof_148]
    calc 615 * √M ≤ 615 * T ^ (1 / 2000 : ℝ) := by gcongr
      _ = T ^ (1 / 2000 : ℝ) * 615 := by ring
      _ ≤ T ^ (1 / 2000 : ℝ) * T ^ (997 / 6000 : ℝ) := by gcongr
  have hErrBound : oneInProof sc 1 = T ^ (-(1 / 3) : ℝ) := by
    unfold oneInProof; rw [pow_one]
  rw [hErrBound]
  have monicInProof_38 : M = √M * √M := (Real.mul_self_sqrt hM0Impl).symm
  calc 615 * M / r = (615 * √M) * √M / r := by rw [mul_assoc 615 (√M) (√M), ← monicInProof_38]
    _ ≤ (T ^ (-(1 / 3) : ℝ) * r) * √M / r := by gcongr
    _ = T ^ (-(1 / 3) : ℝ) * √M := by field_simp




private theorem distBound_265 {A : ArithmeticGaussianGeometry} {ι : Type} (l : List ι) (u v : ι → A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

private theorem distBound_284 {A : ArithmeticGaussianGeometry} {ι : Type} (s : Finset ι) (u v : ι → A.M.F) :
    dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  exact distBound_265 _ _ _

private theorem unfoldLe_18 {m : ℕ} (X X' : MixedSampleSpace → ZMod m) :
    eventProbability (fun ω => lieLeNorm X ω ≠ lieLeNorm X' ω) ≤ eventProbability (fun ω => X ω ≠ X' ω) :=
  ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω h heq => h (by unfold lieLeNorm; rw [heq])

private theorem addLePow_257 (hT : TendstoNhdsCondition sc) {τ S : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 4) (hS : 0 ≤ S) :
    20 * sc.e + 20 * binEntropyBound (2 * τ + 2 * sc.τ) sc.T ≤ sc.T ^ (-10 : ℝ) + 100 * √sc.T * toFunToLex τ S := by
  have hPowEqPowLePowRight_4 : (1000 : ℝ) ≤ sc.T := le_trans (by
    rw [show (1000 : ℝ) = 10 ^ 3 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hExpBound_10 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  set u : ℝ := (sc.T ^ 10)⁻¹ with starProjectionInProof
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 1000 := by
    rw [starProjectionInProof, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hu : sc.T ^ (-10 : ℝ) = u := by
    rw [Real.rpow_neg hT0Impl.le]; norm_cast
  have he : sc.e ≤ u ^ 2 := by
    have h := hT.2.2
    rw [Real.rpow_neg hT0Impl.le] at h
    have : sc.T ^ (20 : ℝ) = (sc.T ^ 10) ^ 2 := by
      rw [← pow_mul]; norm_cast
    rw [this, ← inv_pow] at h
    exact h
  have he0 : 0 < sc.e := sc.valuePos
  have hs0 : 0 < sc.τ := sc.valuePos_2
  have constantZeroNumberField : sc.τ ≤ sc.e ^ 4 := by
    refine sc.hPowBound_2.trans (pow_le_pow_left₀ (by positivity) ?_ 4)
    exact div_le_self he0.le (by linarith)
  have hsTImpl : sc.τ * sc.T ≤ sc.e ^ 4 := by
    have h1 := sc.hPowBound_2
    have h2 : (sc.e / sc.T) ^ 4 * sc.T ≤ sc.e ^ 4 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : sc.T ≤ sc.T ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      nlinarith [pow_pos he0 4]
    nlinarith
  have hValueNonneg_22 : 0 ≤ 3 * τ ^ ((3 : ℝ) / 4) + τ * S := by positivity
  rw [hu]
  by_cases tendstoAtTop_25 : τ ≤ sc.τ
  · have hx0 : 0 ≤ 2 * τ + 2 * sc.τ := by positivity
    have hx : 2 * τ + 2 * sc.τ ≤ 4 * u ^ 8 := by
      have : sc.e ^ 4 ≤ (u ^ 2) ^ 4 := pow_le_pow_left₀ he0.le he 4
      nlinarith
    have hCardEqBy_14 : u ^ 8 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hx12 : 2 * τ + 2 * sc.τ ≤ 1 / 2 := by nlinarith [pow_pos hu0 2]
    have hb := ZeroFreeHalfPlane.binEntropyLeMul_2             hx0 hx12
    have hsq : √(2 * τ + 2 * sc.τ) ≤ 2 * u ^ 4 := by
      rw [show 2 * u ^ 4 = √((2 * u ^ 4) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hxTImpl : (2 * τ + 2 * sc.τ) * sc.T ≤ 4 * u ^ 8 := by
      have : sc.e ^ 4 ≤ (u ^ 2) ^ 4 := pow_le_pow_left₀ he0.le he 4
      nlinarith [mul_le_mul_of_nonneg_right tendstoAtTop_25 hT0Impl.le]
    have hf : binEntropyBound (2 * τ + 2 * sc.τ) sc.T ≤ u / 40 := by
      unfold binEntropyBound
      rw [show u / 40 = √((u / 40) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      refine Real.sqrt_le_sqrt ?_
      have h4 : u ^ 8 ≤ u ^ 4 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      have h42 : u ^ 4 ≤ u ^ 2 / 16000 := by
        have : u ^ 2 ≤ 1 / 16000 := by nlinarith
        nlinarith [pow_pos hu0 2]
      nlinarith
    have hk : 0 ≤ 100 * √sc.T * toFunToLex τ S := by unfold toFunToLex; positivity
    nlinarith [mul_le_mul_of_nonneg_right hu1 hu0.le]
  · replace tendstoAtTop_25 := not_le.1 tendstoAtTop_25
    have hCoreEqBy : 0 < τ := lt_trans hs0 tendstoAtTop_25
    have hx0 : 0 ≤ 2 * τ + 2 * sc.τ := by positivity
    have hPowLeX_3 : 2 * τ + 2 * sc.τ ≤ 4 * τ := by linarith
    have hx1 : 2 * τ + 2 * sc.τ ≤ 1 := by linarith
    have hb := ZeroFreeHalfPlane.binEntropyLePow hx0 hx1
    have hr1 : (2 * τ + 2 * sc.τ) ^ ((3 : ℝ) / 4) ≤ 4 * τ ^ ((3 : ℝ) / 4) := by
      refine (Real.rpow_le_rpow hx0 hPowLeX_3 (by norm_num)).trans ?_
      rw [Real.mul_rpow (by norm_num) h0]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num) (show (3 : ℝ) / 4 ≤ 1 by norm_num)
      simpa using this
    have hr : τ ≤ τ ^ ((3 : ℝ) / 4) := by
      have := Real.rpow_le_rpow_of_exponent_ge hCoreEqBy (by linarith : τ ≤ 1) (show ((3 : ℝ) / 4) ≤ 1 by norm_num)
      simpa using this
    have hf : binEntropyBound (2 * τ + 2 * sc.τ) sc.T ≤ 5 * √sc.T * toFunToLex τ S := by
      unfold binEntropyBound toFunToLex
      have heq : √(25 * sc.T * (3 * τ ^ ((3 : ℝ) / 4) + τ * S)) =
          5 * √sc.T * √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← heq]
      refine Real.sqrt_le_sqrt ?_
      have hrp : 0 ≤ τ ^ ((3 : ℝ) / 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hr hT0Impl.le, mul_nonneg h0 hS, mul_nonneg hT0Impl.le (mul_nonneg h0 hS)]
    have hMulIdentity_59 : 20 * sc.e ≤ u := by nlinarith
    linarith

theorem famGtCard_3 (hT : TendstoNhdsCondition sc) {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hLogLePow_11 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.AtTopMeasureCondition sc (Q₀ α) (a α)) {S : ℝ}
    (hS : ∑ α, Real.log (Q₀ α) ≤ S) :
    distLeAdd (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) S (100 * Fintype.card σ * √sc.T)
      (Fintype.card σ * sc.T ^ (-10 : ℝ)) := by
  intro X X' hX hX' τ inlInProof_57 hτ1 hpr
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _) hS
  have hM0Impl : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hsTImpl : 1 ≤ √sc.T := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt coefficientNormInProof
  have hk0Impl : 0 ≤ toFunToLex τ S := Real.sqrt_nonneg _
  have hPowEqPolynomial : 0 ≤ sc.T ^ (-10 : ℝ) := Real.rpow_nonneg (by linarith) _
  have prodMulDistribHprod : dist ((FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X)
      ((FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X') ≤
      ∑ α, dist ((J₀ α).Y fun o => X o α) ((J₀ α).Y fun o => X' o α) :=
    distBound_284 _ _ _
  by_cases hτ : τ ≤ 1 / 4
  · obtain ⟨hXLeExp, -⟩ := (iffCardSubmoduleIndep (E := fun α ω => X ω α)).1 hX
    obtain ⟨hIndepIffIdentity, -⟩ := (iffCardSubmoduleIndep (E := fun α ω => X' ω α)).1 hX'
    have mapsToIdentity : ∀ α, dist ((J₀ α).Y fun o => X o α) ((J₀ α).Y fun o => X' o α) ≤
        20 * sc.e + 20 * binEntropyBound (2 * τ + 2 * sc.τ) sc.T := fun α =>
      PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_3 w (J₀ α) (J₀ α) (hXLeExp α) (hIndepIffIdentity α) hτ
        ((unfoldLe_18 _ _).trans ((ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω h heq => h (congrFun heq α)).trans hpr))
    calc _ ≤ _ := prodMulDistribHprod
      _ ≤ ∑ _α : σ, (20 * sc.e + 20 * binEntropyBound (2 * τ + 2 * sc.τ) sc.T) := Finset.sum_le_sum fun α _ => mapsToIdentity α
      _ = Fintype.card σ * (20 * sc.e + 20 * binEntropyBound (2 * τ + 2 * sc.τ) sc.T) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card σ * (sc.T ^ (-10 : ℝ) + 100 * √sc.T * toFunToLex τ S) :=
        mul_le_mul_of_nonneg_left (addLePow_257 hT inlInProof_57 hτ hS0) hM0Impl
      _ = _ := by ring
  · replace hτ := not_le.1 hτ
    by_cases hM : Fintype.card σ = 0
    · have : IsEmpty σ := Fintype.card_eq_zero_iff.1 hM
      refine prodMulDistribHprod.trans ?_
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      positivity
    · have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM
      have hmodImpl := famGtCard hT hσ hLogLePow_11 J₀ hS X X' hX hX' τ inlInProof_57 hτ1 hpr
      have hr : τ ≤ τ ^ ((3 : ℝ) / 4) := by
        have := Real.rpow_le_rpow_of_exponent_ge (by linarith : (0 : ℝ) < τ) hτ1
          (show ((3 : ℝ) / 4) ≤ 1 by norm_num)
        simpa using this
      have hk : 1 / 2 ≤ toFunToLex τ S := by
        unfold toFunToLex
        rw [show (1 / 2 : ℝ) = √(1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg inlInProof_57 hS0])
      have he1 : oneInProof sc 1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
      have he0 : 0 ≤ oneInProof sc 1 := Real.rpow_nonneg (by linarith) _
      have hOneLeSM : √(Fintype.card σ : ℝ) ≤ Fintype.card σ := by
        rw [Real.sqrt_le_left hM0Impl]; nlinarith
      have hSqrtEqSqrtNonneg_2 : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
      refine hmodImpl.trans ?_
      have h1 : oneInProof sc 1 * √(Fintype.card σ : ℝ) ≤ Fintype.card σ :=
        (mul_le_of_le_one_left hSqrtEqSqrtNonneg_2 he1).trans hOneLeSM
      nlinarith [mul_le_mul_of_nonneg_left hsTImpl (mul_nonneg hM0Impl hk0Impl), mul_nonneg hM0Impl hPowEqPolynomial]


end ArtinLSeries.ValAddOfLtValCastOfLtTheory
