module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

def matrixInProof_118 (A : ℝ≥0) (f : σ → ℤ → ℕ) : σ → MatrixInProof := matrixInProof_119 A fun α => MatrixInProof.matrixInProof_42 (f α)

structure OrderReductionHypotheses (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (e : InjectiveElimCondition Pl rInProof_4 σ) (f : σ → ℤ → ℕ)
    (A : ℝ≥0) (q : σ → ℕ) (a : ℕ) {k : ℕ} (ν : Fin k → ℤ) (Hn J ϖ lam : ℝ) (t : ℝ≥0) : Prop where
  subfieldIdentity_2 : ResidueFamilyEstimates.TendstoNhdsCondition sc
  hValuePos_2 : 0 < η
  rBound_4 : 1 / 2 ≤ A
  powBoundInProof_5 : A ≤ 1
  valuationLeOne_2 : ∀ α j, f α j ≤ m
  natAbsLeSubgroup : m ≤ sc.n
  finsuppEqAdd : ∀ π j, f (e.lo π) j ≤ f (e.up π) j ∧ f (e.up π) j ≤ f (e.lo π) j + 1
  ok : ∀ α, (matrixInProof_118 A f α).SubringLamCondition m k₀ k₁
  hValueNonneg_14 : 0 ≤ k₀
  ratio : Real.exp (k₁ * η) ≤ 1.9
  completionIdentityGt : e.SignIdentityWittVectorCondition a q
  primrecGtPow_2 : ∀ α, ∃ j : ℕ, q α = 2 ^ j
  leSupMemUnivLe : a ≤ 2
  powLeCur : 3 ≤ k
  submoduleMatrixBound : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  inj : Function.Injective ν
  nodes : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn
  hLogLePow_7 : Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ)
  valuePos_5 : 0 < t
  univIdentity : lam = k * (t : ℝ)
  powBoundInProof_15 : 16 * h ≤ lam
  wLeV : (t : ℝ) ≤ h
  completionIdentity : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)
  powBoundInProof_9 : 4 ≤ J
  mulBoundInProof_18 : J ≤ sc.T
  hValueNonneg_7 : 0 ≤ ϖ
  hPowEqLog_2 : ϖ ^ 2 = 10 * Real.log J / J

def AlgNumberFieldDegPadicValNatData (a : ℕ) {k : ℕ} (ν : Fin k → ℤ) (Hn : ℝ) (wi : ℤ) : Prop :=
  0 ≤ wi ∧ (wi : ℝ) ≤ Hn ∧ ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0

def matrixInProof_148 (e : InjectiveElimCondition Pl rInProof_4 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) : σ → MatrixInProof :=
  e.matrixInProof_254 (matrixInProof_118 A f) f (InjectiveElimCondition.existsMatrixTrace h η lam)

def matrixLog_4 {σ Pl rInProof_4 : Type} [Fintype σ] [Fintype Pl] (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ)
    (e : InjectiveElimCondition Pl rInProof_4 σ) (f : σ → ℤ → ℕ) (A : ℝ≥0) (a k c : ℕ) (Θ lam ε ϖ : ℝ) (t : ℝ≥0) : ℝ :=
  A * h * (∑ π, ((MatrixInProof.matrixInProof_42 (f (e.up π))).wt η m k₀ k₁ - (MatrixInProof.matrixInProof_42 (f (e.lo π))).wt η m k₀ k₁)) *
      Real.log a +
    Fintype.card σ * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
      (lam + h) * sc.T ^ (-(1 / 300 : ℝ)))

end ArtinLSeries.BoxShearEstimates
