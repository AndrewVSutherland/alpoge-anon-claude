module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem ParWidthFactorialBoundTestData.mono {c c' : ℕ} (hcc : c ≤ c') {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (h : ParWidthFactorialBoundTestData c' sc g) : ParWidthFactorialBoundTestData c sc g := by
  obtain ⟨⟨he, hτ⟩, hK, expInProof_150, hPowBound_72, hLoBound_3, hLatticeEqBy_2, hlo, consValFinOne, hY⟩ := h
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hpowImpl : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ coefficientNormInProof hcc
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
    nlinarith
  have hPrimeFactorsIdentity : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hBaseIdentity_4 hcc
  have hpos : 0 < sc.T ^ c := pow_pos (by linarith) c
  refine ⟨⟨le_trans he (inv_anti₀ hpos hpowImpl), hτ⟩, hK, expInProof_150, le_trans hpowImpl hPowBound_72, le_trans hPrimeFactorsIdentity hLoBound_3,
    le_trans hPrimeFactorsIdentity hLatticeEqBy_2, hlo, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := consValFinOne P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  have : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ hpos hpowImpl
  nlinarith

theorem ParWidthFactorialBoundTestData.unfoldInProof {c : ℕ} {sc sc₁ : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (h : ParWidthFactorialBoundTestData c sc g) (hω : sc₁.ω = sc.ω)
    (hT : sc₁.T = sc.T) (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y) :
    ParWidthFactorialBoundTestData c sc₁ g := by
  unfold ParWidthFactorialBoundTestData SubringOrderExponentTestData at *
  rw [hω, hT, he, hτ, hlo, hY]
  exact h

theorem GenusTailGtCondition.valueNonneg_3 (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)} {R D ε : ℝ}
    (h : w.GenusTailGtCondition J R D ε) : 0 ≤ D := by
  obtain ⟨E, -, -, hE, -⟩ := finsuppIdentity (∀ α, ZMod (q α)) ∅
  obtain ⟨y, hy, -⟩ := h (fun α ω => E ω α) hE
  exact le_trans (ArakelovDegree.valueNonneg_4 w.d hy.fin) hy.ht

theorem PairMemDomUpperData.AtTopMeasureCondition.existsSc (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a)
    (h : a = b) : ∃ J' : w.AtTopMeasureCondition sc q b, J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

theorem GenusTailGtCondition.spanUniv_17 (w : PairMemDomUpperData) {sc sc' : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a a' : σ → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)}
    {J' : ∀ α, w.AtTopMeasureCondition sc' (q α) (a' α)} (h : ∀ α, (J' α).Y = (J α).Y) {R D ε : ℝ} (hP : w.GenusTailGtCondition J R D ε) :
    w.GenusTailGtCondition J' R D ε := by
  intro X hX
  have e : w.spanUniv_2 J' X = w.spanUniv_2 J X := by
    simp only [PairMemDomUpperData.spanUniv_2, h]
  rw [e]
  exact hP X hX

end ZeroFreeHalfPlane
