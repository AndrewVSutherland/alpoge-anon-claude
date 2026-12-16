module
public import P.GaloisPrimeEstimates.ScaleParameters.SubmoduleZMod2
public import P.GaloisPrimeEstimates.ScaleParameters.SuppIntegralIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

def submoduleZMod_74 (Ps : Finset Nat.Primes) (X : ∀ α, MixedSampleSpace → ZMod (q α)) (s : Nat.Primes → σ → ℝ≥0) :
    ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A :=
  suppIntegralIdentity Ps fun P => normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α => submoduleZMod_69 P (Ω α) (v α) (X α)) (s P)

theorem suppLog_3 (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, MixedSampleSpace → ZMod (q α)}
    (hX : IsUniformLocal fun ω α => X α ω) (Ps : Finset Nat.Primes) (s : Nat.Primes → σ → ℝ≥0) (valuationSubringInProof_6 : Nat.Primes → ℝ)
    (hs : ∀ P α, (s P α : ℝ) ≤ valuationSubringInProof_6 P) {z : ℝ} (hz : ∀ α, Real.log (q α) ≤ z) :
    suppLog_2 (submoduleZMod_74 w (Ω := Ω) (v := v) Ps X s) ≤
      ∑ P ∈ Ps, Real.log P * (valuationSubringInProof_6 P * Real.sqrt (Fintype.card σ * z)) := by
  unfold submoduleZMod_74
  refine logBound_64 _ _ fun P hP => ?_
  have h1 := distLeValuationSubring w hq hX P (s P) (hs P) hz
  rw [(w.A.pl P).distIdentity_5] at h1
  have h2 : radius (normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α => submoduleZMod_69 P (Ω α) (v α) (X α)) (s P)).shiftByNegFirstMoment ≤
      |valuationSubringInProof_6 P| * Real.sqrt (Fintype.card σ * z) := by
    have h3 := Real.abs_le_sqrt (h := h1)
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at h3
    exact le_trans (le_abs_self _) h3
  rcases isEmpty_or_nonempty σ with he | hNeInProof
  · have h0 : (Fintype.card σ : ℝ) = 0 := by simp
    rw [h0, zero_mul, Real.sqrt_zero, mul_zero] at h2 ⊢
    exact h2
  · obtain ⟨α₀⟩ := hNeInProof
    have hM : 0 ≤ valuationSubringInProof_6 P := le_trans (NNReal.coe_nonneg _) (hs P α₀)
    rwa [abs_of_nonneg hM] at h2

theorem spanUniv_29 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (MixedSampleSpace → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, IsUniformLocal X → (S α X).firstMoment = 0) {X : ∀ α, MixedSampleSpace → ZMod (q α)}
    (hX : IsUniformLocal fun ω α => X α ω) (Ps : Finset Nat.Primes) (s : Nat.Primes → σ → ℝ≥0)
    (valuationSubringInProof_6 : Nat.Primes → ℝ≥0) (hs : ∀ P α, s P α ≤ valuationSubringInProof_6 P) (r : ℕ) (hr : 1 ≤ r) {T τ σ₀ κ₁ κ₂ : ℝ}
    (hT : ∀ P ∈ Ps, ∀ α, Real.log ((P : ℕ) * q α) ≤ T) (hτ : ∀ P ∈ Ps, ∀ α, (P : ℝ) / Ω α ≤ τ)
    (hLe_55 : τ ≤ 1 / 4) (hnorm : ∀ α, radius (S α (X α)) ≤ 2 * √T)
    (hshift : ∀ P ∈ Ps, ∀ α (Δ : Type) [Fintype Δ] (Z : MixedSampleSpace → Δ) (κ : Δ → ℤ), Indep (X α) Z → Loc Z →
      H Z ≤ (2 * r : ℕ) * Real.log P → (∀ c, 0 ≤ κ c ∧ κ c < P) →
      dist (S α (mvPolynomialPolynomial_2 (X α) (κ ∘ Z)) ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) (S α (X α) ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) ≤ σ₀)
    (hpos : ∀ α (Δ : Type) (Z : MixedSampleSpace → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ conePairing (S α (X α)) (entropyFiltration w.A.toGaussianGeometry Z))
    (submoduleZMod_126 : ∀ α, conePairing (S α (X α)) (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (v α) (X α))) ≤ κ₂) :
    boundedDegreeMembership (submoduleZMod_74 w (Ω := Ω) (v := v) Ps X s) (boxSum Finset.univ (fun α => S α (X α)) ⊞₂
             ((2 * r : ℕ) : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω)) -
        2 * boundedDegreeMembership (submoduleZMod_74 w (Ω := Ω) (v := v) Ps X s)
          ((r : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω)) ≤
      ∑ P ∈ Ps, Real.log P * (∑ α, (s P α : ℝ) * Real.log P +
        valuationSubringInProof_6 P * (Fintype.card σ * (κ₂ + 2 * κ₁ + 4 * T / (2 * r : ℕ) +
          10 * (2 * r : ℕ) * T * (σ₀ + 2 * binEntropyBound (2 * τ) T))) +
        2 * radius (boxSum Finset.univ (fun α => S α (X α)) ⊞₂
          ((2 * r : ℕ) : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω α => submoduleZMod_21 (Ω α) (v α) (X α) ω)).shiftByNegFirstMoment) := by
  classical
  unfold boundedDegreeMembership submoduleZMod_74
  rw [suppEqPs, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun P hP => ?_
  rw [quantitativeEq _ hP]
  set t : σ → ℝ≥0 := fun α => s P α / valuationSubringInProof_6 P with htdef
  have hst : s P = valuationSubringInProof_6 P • t := by
    funext α
    simp only [htdef, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne (valuationSubringInProof_6 P) 0 with h0 | h0
    · have h := hs P α
      rw [h0] at h ⊢
      simpa using le_antisymm h zero_le
    · rw [mul_div_cancel₀ _ h0]
  have ht1Impl : ∀ α, t α ≤ 1 := fun α => div_le_one_of_le₀ (hs P α) zero_le
  have hupImpl := spanLeLog w hq S hS hS0 hX P (s P) t (valuationSubringInProof_6 P) hst ht1Impl r hr (hT P hP) (hτ P hP) hLe_55 hnorm
    (hshift P hP) hpos submoduleZMod_126
  have hlowImpl := logLeSubmoduleZMod w hq hX P (s P) (r : ℝ≥0)
  have differentiableOnEqExp : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have e : ∑ α, (s P α : ℝ) * (Real.log P + (2 * r : ℕ) * Real.log (v α)) =
      ∑ α, (s P α : ℝ) * Real.log P + 2 * ((r : ℝ≥0) : ℝ) * ∑ α, (s P α : ℝ) * Real.log (v α) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    push_cast
    ring
  rw [e] at hupImpl
  have h1 := mul_le_mul_of_nonneg_left hupImpl differentiableOnEqExp
  have h2 := mul_le_mul_of_nonneg_left hlowImpl differentiableOnEqExp
  nlinarith [h1, h2]

end ZeroFreeHalfPlane
