module
public import P.GaloisPrimeEstimates.BumpProfiles.NonemptyOfIsPushforward2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
namespace MvPolynomialReflMoveIntegerCases
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem IsAlgebraicInlIdentityCondition.mono {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S l : ℝ} {e : ℝ → ℝ≥0} {q : ℕ} [NeZero q] {X X' E E' : ℝ}
    (h : IsAlgebraicInlIdentityCondition w ω S l e q X E) (hX : X ≤ X') (hE : E ≤ E') : IsAlgebraicInlIdentityCondition w ω S l e q X' E' := by
  obtain ⟨B, err, hH, hB, hErrBound⟩ := h
  exact ⟨B, err, hH, by linarith, by linarith⟩

theorem sqrtEqPow (b : ℕ) : Nat.sqrt (b ^ 6) * b = b ^ 4 := by
  have : b ^ 6 = b ^ 3 * b ^ 3 := by ring
  rw [this, Nat.sqrt_eq]; ring

namespace UltrafilterTendstoTendstoCharZero
variable {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S G L l : ℝ} {b continuousGtFderiv K : ℕ} (hs : UltrafilterTendstoTendstoCharZero w ω S G L l b continuousGtFderiv K)
include hs

theorem logNonneg_25 : 0 ≤ Real.log b := le_trans zero_le_one hs.oneLeLog_5

theorem powBoundInProof_355 : ((b ^ 4 : ℕ) : ℝ) * S ^ 20 ≤ ((b ^ 6 : ℕ) : ℝ) := by
  have h := hs.powLeB
  have h1 := hs.oneLeS
  have hS : S ^ 20 ≤ S ^ 42 := pow_le_pow_right₀ h1 (by norm_num)
  have hS0 : 0 ≤ S ^ 21 := by positivity
  have h2 : S ^ 42 ≤ (b : ℝ) ^ 2 := by
    have : S ^ 42 = (S ^ 21) ^ 2 := by ring
    rw [this]; exact pow_le_pow_left₀ hS0 h 2
  have realInProof_35 : (0 : ℝ) ≤ (b : ℝ) ^ 4 := by positivity
  push_cast
  have : (b : ℝ) ^ 6 = (b : ℝ) ^ 4 * (b : ℝ) ^ 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (hS.trans h2) realInProof_35

theorem sumSmallGt [NeZero b] {e₀ : ℝ → ℝ≥0} (he₀ : MeasurableIccCondition l e₀) {X₀ E₀ neZeroInProof_13 neZeroInProof_14 : ℝ} {R : ℕ}
    (hLogLePow_17 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ)) (mvPolynomialInProof_11 : S ^ (1 / 4 : ℝ) ≤ S)
    (eqnsInProof_3 : 2 * l * S ^ (1 / 4 : ℝ) + neZeroInProof_13 ≤ l * S) (hEb : neZeroInProof_14 ≤ S ^ (-(1 / 2) : ℝ))
    (hE1 : S ^ (-(1 / 2) : ℝ) ≤ 1) (hX : X₀ + 2 * R * hs.U ≤ neZeroInProof_13) (hE : E₀ + R * (12 / S) ≤ neZeroInProof_14)
    (h0 : IsAlgebraicInlIdentityCondition w ω S l e₀ (b ^ 6) X₀ E₀) :
    ∀ r ≤ R, IsAlgebraicInlIdentityCondition w ω S l ((measurableNNReal K)^[r] e₀) (b ^ 6) (X₀ + 2 * r * hs.U) (E₀ + r * (12 / S)) := by
  have hU0Impl : 0 ≤ hs.U := by
    unfold U; have := hs.lPos; have := hs.hLe_26; positivity
  have hb1 := hs.oneLeB
  have hLogIdentity_94 : Real.log ((b ^ 6 : ℕ) : ℝ) = 6 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have hLogIdentity_45 : Real.log ((b ^ 4 : ℕ) : ℝ) = 4 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have hlb := hs.logNonneg_25
  have hPowIdentity_22 : MatrixPosCardBitsData ω S 1 (fun _ : Unit => b ^ 6) :=
    hs.powLePowRightGt (Nat.le_self_pow (by norm_num) b) (by rw [hLogIdentity_94]; linarith)
  have hPowIdentity_78 : MatrixPosCardBitsData ω S 1 (fun _ : Unit => b ^ 4) :=
    hs.powLePowRightGt (Nat.le_self_pow (by norm_num) b) (by rw [hLogIdentity_45]; linarith)
  intro r
  induction r with
  | zero => intro _; simpa using h0
  | succ r ih =>
    intro hr
    have hIH := ih (by omega)
    have hsh := he₀.iterate K r
    have hm := mulBoundInProof_28 hs.lPos hsh
    have hm0 := valueNonneg_46 hs.lPos.le ((measurableNNReal K)^[r] e₀)
    have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    have hAlgebraMapIdentity_10 : X₀ + 2 * r * hs.U + 2 * hs.U ≤ neZeroInProof_13 := by nlinarith
    have h12 : (0 : ℝ) ≤ 12 / S := by have := hs.oneLeS; positivity
    have hMulEqJ : E₀ + r * (12 / S) + 12 / S ≤ neZeroInProof_14 := by nlinarith
    have hEpos : (0 : ℝ) ≤ 2 / S := by have := hs.oneLeS; positivity
    have hToBlocksIdentity : 2 / S + 10 / S = 12 / S := by ring
    have h10Impl : (0 : ℝ) ≤ 10 / S := by have := hs.oneLeS; positivity
    have hLogBound_54 : errInProof_2 l ((measurableNNReal K)^[r] e₀) * (6 * Real.log b) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hm hLogLePow_17 (by positivity) (by linarith [hs.lPos])]
    have h1 := hs.logInProof_35 hsh hPowIdentity_22 hPowIdentity_78 hs.powBoundInProof_355
      (by rw [hLogIdentity_94]; nlinarith [hs.mulLeG]) (by linarith) hIH
    have hB2 : errInProof_2 l ((measurableNNReal K)^[r] e₀) * (4 * Real.log b) + (X₀ + 2 * r * hs.U +
        errInProof_2 l ((measurableNNReal K)^[r] e₀) * (6 * Real.log b - 4 * Real.log b) + 2 * S ^ 45) ≤ l * S := by
      have c := hs.powBoundInProof_112 hsh (x := 2 * Real.log b) (by linarith) (by linarith)
      have hmb : 0 ≤ errInProof_2 l ((measurableNNReal K)^[r] e₀) * (2 * Real.log b) := mul_nonneg hm0 (by linarith)
      have : errInProof_2 l ((measurableNNReal K)^[r] e₀) * (4 * Real.log b) + (X₀ + 2 * r * hs.U +
          errInProof_2 l ((measurableNNReal K)^[r] e₀) * (6 * Real.log b - 4 * Real.log b) + 2 * S ^ 45) =
          errInProof_2 l ((measurableNNReal K)^[r] e₀) * (6 * Real.log b) + (X₀ + 2 * r * hs.U) + 2 * S ^ 45 := by ring
      rw [this]; linarith
    have h2 := hs.measurableNNRealLog (q := b ^ 6) (q₀ := b ^ 4) hsh (Nat.pow_le_pow_right (by omega) (by norm_num))
      (by rw [hLogIdentity_94]; exact hLogLePow_17)
      (by rw [hLogIdentity_94, hLogIdentity_45]; exact hB2)
      (by linarith) (sqrtEqPow b).symm h1
    rw [← Function.iterate_succ_apply' (measurableNNReal K) r e₀] at h2
    refine h2.mono ?_ ?_
    · rw [hLogIdentity_94, hLogIdentity_45]
      have c1 := hs.powBoundInProof_112 hsh (x := 6 * Real.log b - 4 * Real.log b) (by linarith) (by linarith)
      have c2 := hs.logBound_68 hsh
      push_cast
      linarith
    · push_cast; nlinarith

end UltrafilterTendstoTendstoCharZero

instance instNeZero_8 {b q : ℕ} [NeZero b] [NeZero q] (j : ℕ) : NeZero (sqrtInProof_9 b q j) :=
  ⟨(Nat.one_le_iff_ne_zero.mp (oneLeSqrt (Nat.one_le_iff_ne_zero.mpr (NeZero.ne b))
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) j))⟩

theorem qBound_5 {b q i : ℕ} (hb : 1 ≤ b) (finsuppSingle_53 : ∀ j < i, b ^ 4 ≤ sqrtInProof_9 b q j) :
    ∀ j ≤ i, sqrtInProof_9 b q j ≤ q := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
    intro hj
    have hj' := finsuppSingle_53 j (by omega)
    have hprev := ih (by omega)
    rw [sqrtIdentity_4]
    have hbbImpl : b * b ≤ sqrtInProof_9 b q j := le_trans (by nlinarith [Nat.one_le_pow 2 b hb]) hj'
    have h1 : b ≤ Nat.sqrt (sqrtInProof_9 b q j) := Nat.le_sqrt.mpr hbbImpl
    calc Nat.sqrt (sqrtInProof_9 b q j) * b ≤ Nat.sqrt (sqrtInProof_9 b q j) * Nat.sqrt (sqrtInProof_9 b q j) :=
          Nat.mul_le_mul_left _ h1
      _ ≤ sqrtInProof_9 b q j := Nat.sqrt_le _
      _ ≤ q := hprev

namespace UltrafilterTendstoTendstoCharZero
variable {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S G L l : ℝ} {b continuousGtFderiv K : ℕ} (hs : UltrafilterTendstoTendstoCharZero w ω S G L l b continuousGtFderiv K)
include hs

theorem lLeSubring [NeZero b] {q : ℕ} [NeZero q] {i : ℕ} (finsuppSingle_53 : ∀ j < i, b ^ 4 ≤ sqrtInProof_9 b q j)
    (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) {e' : ℝ → ℝ≥0} (heImpl : MeasurableIccCondition l e') {X₁ E₁ neZeroInProof_13 neZeroInProof_14 : ℝ}
    (eqnsInProof_3 : 2 * l * S ^ (1 / 4 : ℝ) + neZeroInProof_13 ≤ l * S) (hEb : neZeroInProof_14 ≤ S ^ (-(1 / 2) : ℝ))
    (hX : X₁ + i * hs.U ≤ neZeroInProof_13) (hE : E₁ + i * (10 / S) ≤ neZeroInProof_14)
    (h0 : IsAlgebraicInlIdentityCondition w ω S l e' (sqrtInProof_9 b q i) X₁ E₁) :
    ∀ t ≤ i, IsAlgebraicInlIdentityCondition w ω S l ((measurableNNReal K)^[t] e') (sqrtInProof_9 b q (i - t)) (X₁ + t * hs.U) (E₁ + t * (10 / S)) := by
  have hU0Impl : 0 ≤ hs.U := by
    unfold U; have := hs.lPos; have := hs.hLe_26; positivity
  have h10Impl : (0 : ℝ) ≤ 10 / S := by have := hs.oneLeS; positivity
  have hb1 := hs.oneLeB
  have hq1Impl : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hle := qBound_5 hb1 finsuppSingle_53
  have hLogEqBy_5 : ∀ j ≤ i, Real.log (sqrtInProof_9 b q j) ≤ S ^ (1 / 4 : ℝ) := fun j hj => by
    have h1 : (1 : ℝ) ≤ sqrtInProof_9 b q j := by exact_mod_cast oneLeSqrt hb1 hq1Impl j
    exact le_trans (Real.log_le_log (by linarith) (by exact_mod_cast hle j hj)) hq
  intro t
  induction t with
  | zero => intro _; simpa using h0
  | succ t ih =>
    intro ht
    have hIH := ih (by omega)
    obtain ⟨j, hj⟩ : ∃ j, i - t = j + 1 := ⟨i - (t + 1), by omega⟩
    have hji : i - (t + 1) = j := by omega
    rw [hj] at hIH
    rw [hji]
    have hsh := heImpl.iterate K t
    have hm := mulBoundInProof_28 hs.lPos hsh
    have hm0 := valueNonneg_46 hs.lPos.le ((measurableNNReal K)^[t] e')
    have normAddLe : (t : ℝ) + 1 ≤ i := by exact_mod_cast ht
    have algebraicClosureInProof_18 : X₁ + t * hs.U + hs.U ≤ neZeroInProof_13 := by nlinarith
    have hEt : E₁ + t * (10 / S) + 10 / S ≤ neZeroInProof_14 := by nlinarith
    have hAddIdentity_55 := hLogEqBy_5 (j + 1) (by omega)
    have hLogEqLogNonneg_56 : 0 ≤ Real.log (sqrtInProof_9 b q (j + 1)) := Real.log_nonneg (by
      exact_mod_cast oneLeSqrt hb1 hq1Impl (j + 1))
    have hLogBound_54 : errInProof_2 l ((measurableNNReal K)^[t] e') * Real.log (sqrtInProof_9 b q (j + 1)) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hm hAddIdentity_55 hLogEqLogNonneg_56 (by linarith [hs.lPos])]
    have h2 := hs.measurableNNRealLog (q := sqrtInProof_9 b q j) (q₀ := sqrtInProof_9 b q (j + 1)) hsh (finsuppSingle_53 j (by omega))
      (hLogEqBy_5 j (by omega)) (by linarith) (by linarith) (sqrtIdentity_4 b q j) hIH
    rw [← Function.iterate_succ_apply' (measurableNNReal K) t e'] at h2
    refine h2.mono ?_ ?_
    · have c2 := hs.logBound_68 hsh
      push_cast
      linarith
    · push_cast; linarith

end UltrafilterTendstoTendstoCharZero

namespace UltrafilterTendstoTendstoCharZero
variable {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S G L l : ℝ} {b continuousGtFderiv K : ℕ} (hs : UltrafilterTendstoTendstoCharZero w ω S G L l b continuousGtFderiv K)
include hs

theorem pairIdentity_3 [NeZero b] {e₀ : ℝ → ℝ≥0} (he₀ : MeasurableIccCondition l e₀) {X₀ E₀ : ℝ} {N : ℕ}
    (h0 : IsAlgebraicInlIdentityCondition w ω S l e₀ (b ^ 6) X₀ E₀) (q : ℕ) [NeZero q] (hbq : b ≤ q)
    (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hN : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b)
    (hLogLePow_17 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ)) (mvPolynomialInProof_11 : S ^ (1 / 4 : ℝ) ≤ S)
    (eqnsInProof_3 : 2 * l * S ^ (1 / 4 : ℝ) + (X₀ + (2 * N + 1) * hs.U) ≤ l * S)
    (hEb : E₀ + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ)) (hE1 : S ^ (-(1 / 2) : ℝ) ≤ 1) :
    IsAlgebraicInlIdentityCondition w ω S l ((measurableNNReal K)^[N] e₀) q (X₀ + (2 * N + 1) * hs.U) (E₀ + (12 * N + 2) / S) := by
  have hU0Impl : 0 ≤ hs.U := by
    unfold U; have := hs.lPos; have := hs.hLe_26; positivity
  have hS1 := hs.oneLeS
  have hS0 : 0 < S := by linarith
  have hb1 := hs.oneLeB
  have hq1Impl : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlb := hs.logNonneg_25
  obtain ⟨i, hiN, hsmImpl, hbig⟩ := sqrtStrictBound hb1 hq1Impl hN
  set R := N - i with hR
  have commuteInProof_56 : (R : ℝ) + i = N := by
    have : R + i = N := by omega
    exact_mod_cast this
  have hR0Impl : (0 : ℝ) ≤ R := by positivity
  have hi0Impl : (0 : ℝ) ≤ i := by positivity
  have hInrIdentity_5 := hs.sumSmallGt he₀ (R := R) hLogLePow_17 mvPolynomialInProof_11 eqnsInProof_3 hEb hE1 (by nlinarith) (by
      have : (R : ℝ) * (12 / S) ≤ (12 * N + 2) / S := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hS0]; nlinarith
      linarith) h0 R le_rfl
  have hle := qBound_5 hb1 hbig
  have hSqrtIdentity_6 : (1 : ℝ) ≤ sqrtInProof_9 b q i := by exact_mod_cast oneLeSqrt hb1 hq1Impl i
  have hLogIdentity_65 : Real.log (sqrtInProof_9 b q i) ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast hle i le_rfl)) hq
  have hSqrtEqBy_3 : b ≤ sqrtInProof_9 b q i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simpa [sqrtEqQ] using hbq
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have := powLeSqrt (hbig j (by omega))
      exact le_trans (Nat.le_self_pow (by norm_num) b) this
  have hLogIdentity_94 : Real.log ((b ^ 6 : ℕ) : ℝ) = 6 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have hPowIdentity_22 : MatrixPosCardBitsData ω S 1 (fun _ : Unit => b ^ 6) :=
    hs.powLePowRightGt (Nat.le_self_pow (by norm_num) b) (by rw [hLogIdentity_94]; linarith)
  have hSqrtIdentity_12 : MatrixPosCardBitsData ω S 1 (fun _ : Unit => sqrtInProof_9 b q i) := hs.powLePowRightGt hSqrtEqBy_3 (by linarith)
  have hqqImpl : (sqrtInProof_9 b q i : ℝ) * S ^ 20 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    have h4 : (sqrtInProof_9 b q i : ℝ) ≤ ((b ^ 4 : ℕ) : ℝ) := by exact_mod_cast hsmImpl.le
    have := hs.powBoundInProof_355
    have : (0 : ℝ) ≤ S ^ 20 := by positivity
    nlinarith
  have hIterateIdentity := he₀.iterate K R
  have hm := mulBoundInProof_28 hs.lPos hIterateIdentity
  have hm0 := valueNonneg_46 hs.lPos.le ((measurableNNReal K)^[R] e₀)
  have hLogBound_54 : errInProof_2 l ((measurableNNReal K)^[R] e₀) * (6 * Real.log b) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
    nlinarith [mul_le_mul hm hLogLePow_17 (by positivity) (by linarith [hs.lPos])]
  have hXR : X₀ + 2 * R * hs.U + hs.U + i * hs.U ≤ X₀ + (2 * N + 1) * hs.U := by nlinarith
  have h12 : (R : ℝ) * (12 / S) + 2 / S + i * (10 / S) ≤ (12 * N + 2) / S := by
    have e1 : (R : ℝ) * (12 / S) + 2 / S + i * (10 / S) = (12 * R + 2 + 10 * i) / S := by ring
    rw [e1, div_le_div_iff_of_pos_right hS0]; nlinarith
  have hMulIdentity_71 : (0 : ℝ) ≤ (R : ℝ) * (12 / S) := by positivity
  have hMulIdentity_72 : (0 : ℝ) ≤ (i : ℝ) * (10 / S) := by positivity
  have hExpIdentity_7 : (0 : ℝ) ≤ 2 / S := by positivity
  have hsh := hs.logInProof_35 hIterateIdentity hPowIdentity_22 hSqrtIdentity_12 hqqImpl (by rw [hLogIdentity_94]; nlinarith [hs.mulLeG])
    (by linarith) hInrIdentity_5
  have hLogEqLogNonneg_55 : 0 ≤ Real.log (sqrtInProof_9 b q i) := Real.log_nonneg hSqrtIdentity_6
  have hLogEqBy_62 : Real.log (sqrtInProof_9 b q i) ≤ Real.log ((b ^ 6 : ℕ) : ℝ) := by
    have hLe_16 : ((b ^ 4 : ℕ) : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by norm_num)
    exact Real.log_le_log (by linarith) (le_trans (by exact_mod_cast hsmImpl.le) hLe_16)
  have hLogNonneg_2 := hs.powBoundInProof_112 hIterateIdentity (x := Real.log ((b ^ 6 : ℕ) : ℝ) - Real.log (sqrtInProof_9 b q i))
    (by linarith) (by rw [hLogIdentity_94] at hLogEqBy_62 ⊢; linarith)
  have hEDistinct := hsh.mono (X' := X₀ + 2 * R * hs.U + hs.U) (E' := E₀ + R * (12 / S) + 2 / S) (by linarith) le_rfl
  have hclImpl := hs.lLeSubring hbig hq hIterateIdentity (neZeroInProof_13 := X₀ + (2 * N + 1) * hs.U) (neZeroInProof_14 := E₀ + (12 * N + 2) / S) eqnsInProof_3 hEb
    (by linarith) (by linarith) hEDistinct i le_rfl
  rw [Nat.sub_self] at hclImpl
  have hcl2 : IsAlgebraicInlIdentityCondition w ω S l ((measurableNNReal K)^[i] ((measurableNNReal K)^[R] e₀)) q (X₀ + 2 * R * hs.U + hs.U + i * hs.U)
      (E₀ + R * (12 / S) + 2 / S + i * (10 / S)) := hclImpl
  rw [← Function.iterate_add_apply] at hcl2
  have hSMembership_4 : i + R = N := by omega
  rw [hSMembership_4] at hcl2
  exact hcl2.mono (by linarith) (by linarith)

end UltrafilterTendstoTendstoCharZero

end MvPolynomialReflMoveIntegerCases
end ZeroFreeHalfPlane
