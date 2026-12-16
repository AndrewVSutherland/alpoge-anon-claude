module
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.DepthProfiles.AddLeMul
public import P.GaloisPrimeEstimates.DepthProfiles.ExpPos
public import P.GaloisPrimeEstimates.DepthProfiles.LogLeM
public import P.GaloisPrimeEstimates.DepthProfiles.ExistsPowNonneg

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework

structure PrimesNEqDepthLeData (c c' subalgebraMatrixOfReal cH m : ℕ) where
  sc : UltrafilterTendstoAtTopRepData
  sc₁ : UltrafilterTendstoAtTopRepData
  g : TendstoFinsetSumCondition
  L : ℕ
  q₀ : Nat.Primes
  ℓ : ℝ
  b : ℕ
  naturalInProof_16 : ℕ
  k : ℕ
  T' : ℝ
  n_eq : sc.n = 2 * m
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  hMBound_3 : c' ≤ m
  hLe_19 : 2 ≤ ℓ
  powBoundInProof_17 : sc.Y ≤ 4 * sc.lo
  depthLe : ParWidthFactorialBoundTestData c' sc g
  hLogLeSqrt : Real.log sc.Y ≤ ℓ
  hMBound_2 : ℓ ≤ m
  hPowLeM_2 : ℓ ^ c ≤ m
  hLe_3 : g.η ≤ ((m : ℝ) ^ c')⁻¹
  hPowLeExp : (m : ℝ) ^ c' ≤ Real.exp (L * g.η)
  hExpBound_4 : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  hPowBound_22 : (m : ℝ) ^ c' ≤ sc.T
  hPowBound_25 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ k
  hLogLePow_4 : k * Real.log q₀ ≤ m * ℓ ^ 2
  hPowLeAdjoinMembership : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ (q₀ : ℝ) ^ (n + naturalInProof_16 + b) ∧
    Real.exp (ℓ ^ c) ≤ (q₀ : ℝ) ^ (n + naturalInProof_16 + b)
  depthLe_3 : ParWidthFactorialBoundTestData subalgebraMatrixOfReal sc g
  hSubalgebraBound : (q₀ : ℝ) ≤ sc.T
  monotoneLe_2 : g.K ≤ 2 * L
  hExpLeMul : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)
  hBBound : (g.β * sc.T) ^ subalgebraMatrixOfReal ≤ (q₀ : ℝ) ^ b
  hPowLeNatural_2 : sc.Y * (g.β * sc.T) ^ subalgebraMatrixOfReal ≤ (q₀ : ℝ) ^ naturalInProof_16
  powLeCur : 2 * m + naturalInProof_16 + b ≤ k
  hLogBound_20 : k * Real.log q₀ ≤ sc.T
  hPowBound_33 : sc.Y ^ (2 * m) * (g.β * sc.T) ^ (subalgebraMatrixOfReal * (2 * m + 1)) ≤ (q₀ : ℝ) ^ k
  addBoundLeMul : (m : ℝ) ^ (c' * subalgebraMatrixOfReal) ≤ g.β
  coeffHeightLePow : 2 * (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * (k * Real.log q₀) +
      (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * ℓ ^ c +
      (m : ℝ) ^ c' * m * (m * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) * ℓ ^ c ≤ sc.G
  depth_le : c * (m * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  hLe_28 : sc.T ≤ T'
  hLe_30 : T'⁻¹ ≤ sc.e
  depthLe_2 : SubringOrderExponentTestData cH sc g T'
  hPowBound_29 : (g.β * T') ^ cH ≤ sc.G
  hPowBound_23 : sc.τ ≤ (T' ^ cH)⁻¹
  hLe_29 : g.β⁻¹ ≤ sc.τ
  hPowBound_27 : sc.Y ^ (2 * m) * (g.β * T') ^ cH ≤ (q₀ : ℝ) ^ k
  hPowLeNatural : sc.Y * (g.β * T') ^ cH ≤ (q₀ : ℝ) ^ naturalInProof_16
  sBound_2 : (Real.exp (L * g.η) * (m : ℝ) ^ 2) ^ 2 ≤ sc.T
  hLogLeAdd : Real.log q₀ ≤ L * g.η + 3 / m
  realInProof_17 : g.η ≤ (m : ℝ)⁻¹
  hLogLePow_6 : ((naturalInProof_16 + b : ℕ) : ℝ) * Real.log q₀ ≤ ℓ ^ (c + 2)
  logBound_34 : Real.log sc.T ≤ ℓ
  hExpBound_2 : 2 ≤ Real.exp (L * g.η)
  hMulBound_20 : 8 * c * m ≤ sc.T

end ZeroFreeHalfPlane
