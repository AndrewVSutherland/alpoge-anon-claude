module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane

theorem matrixLePow_6 {c c' hPowEqBy_3 : ℕ} {u T E matrixInProof_58 ℓ : ℝ} (hu0 : 0 ≤ u) (logNumberField_3 : u ≤ T) (hT : 4 ≤ T)
    (hE0 : 0 ≤ E) (hIndepGt_2 : E ≤ T) (hMatrixNonneg_5 : 0 ≤ matrixInProof_58) (hMatrixLeT : matrixInProof_58 ≤ T) (hValueNonneg_25 : 0 ≤ ℓ) (hPowLeT_5 : ℓ ^ c ≤ T) :
    2 * u ^ c' * (u ^ 2 * (T ^ hPowEqBy_3 * E * u ^ c)) * matrixInProof_58 + u ^ c' * (u ^ 2 * (T ^ hPowEqBy_3 * E * u ^ c)) * ℓ ^ c +
      u ^ c' * u * (u * (T ^ hPowEqBy_3 * E * u ^ c)) * ℓ ^ c ≤ T ^ (c' + hPowEqBy_3 + c + 5) := by
  have hT0Impl : 0 < T := by linarith
  have hmc' : u ^ c' ≤ T ^ c' := pow_le_pow_left₀ hu0 logNumberField_3 c'
  have hmcImpl : u ^ c ≤ T ^ c := pow_le_pow_left₀ hu0 logNumberField_3 c
  have hm2Impl : u ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hu0 logNumberField_3 2
  have hPowEqPowNonneg : 0 ≤ ℓ ^ c := pow_nonneg hValueNonneg_25 c
  calc _ ≤ 2 * T ^ c' * (T ^ 2 * (T ^ hPowEqBy_3 * T * T ^ c)) * T +
        T ^ c' * (T ^ 2 * (T ^ hPowEqBy_3 * T * T ^ c)) * T + T ^ c' * T * (T * (T ^ hPowEqBy_3 * T * T ^ c)) * T := by
        gcongr
    _ = 4 * T ^ (c' + hPowEqBy_3 + c + 4) := by ring
    _ ≤ T * T ^ (c' + hPowEqBy_3 + c + 4) := mul_le_mul_of_nonneg_right hT (pow_pos hT0Impl _).le
    _ = T ^ (c' + hPowEqBy_3 + c + 5) := by ring

theorem powLeMul_6 {c a : ℕ} {u T β E : ℝ} (hu : 2 * (c : ℝ) ≤ u) (hu0 : 0 < u) (hβ : 0 ≤ β)
    (hE0 : 0 ≤ E) (hE : E ≤ 2 * u ^ a) (hT : u ^ (a + c + 2) ≤ T) :
    (c : ℝ) * (u * (β * E * u ^ c)) ≤ β * T := by
  have h1 : 2 * (c : ℝ) * u ^ (a + c + 1) ≤ u ^ (a + c + 2) := by
    have := mul_le_mul_of_nonneg_left hu (pow_pos hu0 (a + c + 1)).le
    rw [pow_succ u (a + c + 1)]; linarith
  calc (c : ℝ) * (u * (β * E * u ^ c)) ≤ (c : ℝ) * (u * (β * (2 * u ^ a) * u ^ c)) := by gcongr
    _ = β * (2 * (c : ℝ) * u ^ (a + c + 1)) := by ring
    _ ≤ β * T := mul_le_mul_of_nonneg_left (h1.trans hT) hβ

theorem powBoundInProof_275 {a : ℕ} {u E : ℝ} (hu : 2 ≤ u) (hE0 : 0 ≤ E) (hE : E ≤ 2 * u ^ a) :
    (E * u ^ 2) ^ 2 ≤ u ^ (2 * a + 6) := by
  have hu0 : 0 < u := by linarith
  have h4 : (4 : ℝ) ≤ u ^ 2 := by nlinarith
  calc (E * u ^ 2) ^ 2 ≤ (2 * u ^ a * u ^ 2) ^ 2 := by gcongr
    _ = 4 * u ^ (2 * a + 4) := by ring
    _ ≤ u ^ 2 * u ^ (2 * a + 4) := mul_le_mul_of_nonneg_right h4 (pow_pos hu0 _).le
    _ = u ^ (2 * a + 6) := by ring

theorem mulLePow_33 {B W M : ℕ} {T u q Y X : ℝ} (coefficientNormInProof : 1 ≤ T) (hu0 : 0 ≤ u) (hq : u ≤ q)
    (hY : Y ≤ T ^ B) (symplecticGroupInProof_18 : T ^ (B + W) = u ^ M) (hClosedBallMembership : 0 ≤ X) (hX : X ≤ T ^ W) : Y * X ≤ q ^ M := by
  calc Y * X ≤ T ^ B * T ^ W := mul_le_mul hY hX hClosedBallMembership (pow_nonneg (by linarith) _)
    _ = u ^ M := by rw [← pow_add, symplecticGroupInProof_18]
    _ ≤ q ^ M := pow_le_pow_left₀ hu0 hq M

theorem powBoundInProof_251 {B W M k n : ℕ} {T u q Y X : ℝ} (coefficientNormInProof : 1 ≤ T) (hu0 : 0 ≤ u) (hq : u ≤ q)
    (hq1Impl : 1 ≤ q) (hY0Impl : 0 ≤ Y) (hY : Y ≤ T ^ B) (symplecticGroupInProof_18 : T ^ (B + W) = u ^ M) (hClosedBallMembership : 0 ≤ X)
    (hX : X ≤ (T ^ W) ^ (n + 1)) (hk : M * (n + 1) ≤ k) : Y ^ n * X ≤ q ^ k := by
  have hHahnSeriesIdentity : Y ^ n ≤ (T ^ B) ^ (n + 1) :=
    (pow_le_pow_left₀ hY0Impl hY n).trans (pow_le_pow_right₀ (one_le_pow₀ coefficientNormInProof) (Nat.le_succ n))
  calc Y ^ n * X ≤ (T ^ B) ^ (n + 1) * (T ^ W) ^ (n + 1) :=
        mul_le_mul hHahnSeriesIdentity hX hClosedBallMembership (pow_nonneg (pow_nonneg (by linarith) _) _)
    _ = (u ^ M) ^ (n + 1) := by rw [← mul_pow, ← pow_add, symplecticGroupInProof_18]
    _ ≤ (q ^ M) ^ (n + 1) := pow_le_pow_left₀ (pow_nonneg hu0 _) (pow_le_pow_left₀ hu0 hq M) _
    _ = q ^ (M * (n + 1)) := (pow_mul _ _ _).symm
    _ ≤ q ^ k := pow_le_pow_right₀ hq1Impl hk

theorem existsPowNonneg (ω : TotalDegreeRegularCondition) {n : ℕ} {T e τ G lo Y : ℝ} (hw : ω.LowStepFtopData lo Y) (hn : 1 ≤ n)
    (logInProof_151 : n * Real.log Y ≤ T) (hT : 100 ≤ T) (hIndepGt : T ≤ G) (he : 0 < e) (hEBound : e ≤ 1 / T) (hτ : 0 < τ)
    (hLe_54 : τ ≤ (e / T) ^ 4) (hΛ : (G / e) ^ 20 ≤ ω.Λ) :
    ∃ sc : UltrafilterTendstoAtTopRepData, sc.ω = ω ∧ sc.n = n ∧ sc.T = T ∧ sc.e = e ∧ sc.τ = τ ∧ sc.G = G ∧ sc.lo = lo ∧ sc.Y = Y :=
  ⟨⟨ω, n, T, e, τ, G, lo, Y, hw, hn, logInProof_151, hT, hIndepGt, he, hEBound, hτ, hLe_54, hΛ⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ZeroFreeHalfPlane
