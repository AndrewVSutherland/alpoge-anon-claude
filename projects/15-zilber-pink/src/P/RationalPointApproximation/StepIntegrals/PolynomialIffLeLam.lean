module

public import P.RationalPointApproximation.StepIntegrals.BoxExport
public import P.RationalPointApproximation.StepIntegrals.DistLeLam
import P.RationalPointApproximation.StepIntegrals.LamLeSubmoduleZMod

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Sc
export _root_.ArithmeticProofFramework.ResidueGeometry.Sc (erImpl)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.Sc
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (powBoundInProof_19 antitoneStrictBound oneLeLam_2 lamBound_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction ShareDistSmulTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type} [W.IsDense]
theorem distLeBinEntropy [Fintype Γ] [AddCommGroup Γ] {δ τ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x)
    {ϱ : ℝ≥0} (h : DistSubmoduleCondition δ x fun E => ϱ • entropyFiltration W E) {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E')
    (hτ : eventProbability (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
  distLeBinEntropy_2 hx h hE hEImpl hτ h2

private theorem lamBound_31 (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ x : ℝ,
    x ≤ c * s.t * s.erImpl (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.erImpl b * s.lam := by
  filter_upwards [powBoundInProof_19 c 1 (2 * b), lamBound_2] with s h ⟨ht, hl, _⟩ x hx
  rw [pow_one] at h
  have sq : s.erImpl b ^ 2 = s.erImpl (2 * b) := by rw [Sc.erImpl, Sc.erImpl, ← pow_mul, mul_comm]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by unfold Sc.erImpl; positivity) (by linarith), ?_⟩
  rw [mul_pow, sq]; exact hx.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))

theorem distLePolynomialIff (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in subIff_2,
    ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense] (T : TowerConstantsImpl W n s.lam s.subringMembership) (j : ℕ), j < n →
    ∀ B : Box (s.logHeightLeFinrank_2 n C₀ (ex n j + 1)) (s.logHeightLeFinrank_2 n C₀ (ex n j)), ∃ z : W.M.F, IsFixedByStabilizer (pairVariables B.X B.Y) z ∧
      (∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist z (s.lamIdentity • entropyFiltration W B.X ⊞₂ s.lamIdentity • T.G j E) ≤ 1) ∧
      (radius (polynomialIff (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)) ≤ s.erImpl a * s.lam →
        submoduleInProof_7 T j (s.erImpl a' * s.lam) (locInProof_3 B.submoduleZMod_5 (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)))) := by
  refine ⟨2 * a' + 1 + 1, ?_⟩
  filter_upwards [arithmeticSubIff_10 n C₀, mulLeLam_2 n h₀, arithmeticSubIff_9 h₀, lamBound_2, lamBound_31 6656 a', oneLeLam_2 a',
    oneLeLam_2 (2 * a' + 1 + 1)] with s ok sz hp ⟨ht, hl, _⟩ hs h1 h2 p W _ T j hj B
  have analyticAtInProof : 0 < s.lam := by linarith
  have t0 : 0 ≤ s.t := by linarith
  have k1Impl : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, subringInProof_8, isOpenMemTarget, sh⟩ :=
    distLeLam (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (by omega))
  simp only [k1Impl] at isOpenMemTarget sh
  refine ⟨z, subringInProof_8, fun E hE => (isOpenMemTarget E hE).trans (by norm_num), fun hπ => (sh _ hπ).mono ?_⟩
  have r := hs (256 * (20 * s.lam * s.t * (s.erImpl (2 * a' + 1 + 1) * s.lam + 6 * (1 / 20))))
    (by nlinarith [mul_nonneg (mul_nonneg analyticAtInProof.le t0) (sub_nonneg.2 h2)])
  rw [Real.sqrt_mul (by norm_num), show (256 : ℝ) = 16 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at r
  linarith

theorem polynomialIffLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in subIff_2,
    ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense] (T : TowerConstantsImpl W n s.lam s.subringMembership) (j : ℕ), j < n →
    ∀ (B : Box (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)) (s.logHeightLeFinrank_2 n C₀ 1)) (δ : ℝ) (yh), SubmoduleSubmoduleConditionCondition T j δ yh →
    ∃ z : W.M.F, IsFixedByStabilizer (pairVariables B.X B.Y) z ∧
      (∀ E₁ E₂, FilterPrimesPrimesCondition s E₁ (lieLeNorm B.X) → FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y) →
        dist z (yh E₁ ⊞₂ s.lamIdentity • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.erImpl a * s.lam → radius (polynomialIff (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)) ≤ s.erImpl a * s.lam →
        radius (polynomialIff (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z))) ≤ s.erImpl a * s.lam →
        ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.submoduleZMod_5) →
          dist (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)) (T.q j E) ≤ s.erImpl a' * s.lam) := by
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * (a' + 1) + 1 + 1 := ⟨_, rfl⟩
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [arithmeticSubIff_10 n C₀, mulLeLam_2 n h₀, arithmeticSubIff_9 h₀, lamBound_2, antitoneStrictBound, powBoundInProof_19 32 0 a',
    oneLeLam_2 (a' + 1), oneLeLam_2 (2 * b + 1 + 1), lamBound_31 320 b,
    lamBound_31 (22 * (8 * √(n + 1) + 22)) (a' + 1)]
    with s ok sz hp ⟨ht, hl, _⟩ ⟨pos, anti, _⟩ h32 h1 hA hr hq p W _ T j hj B δ yh mid
  have analyticAtInProof : 0 < s.lam := by linarith
  have t0 : 0 ≤ s.t := by linarith
  have k : s.lam * (20 * s.lam)⁻¹ = 1 / 20 ∧ 2 * s.lam * (20 * s.lam)⁻¹ = 1 / 10 :=
    ⟨by field_simp, by field_simp; norm_num⟩
  obtain ⟨z, subringInProof_8, isOpenMemTarget, last⟩ :=
    lamLeSubmoduleZMod (ok p) (hp p) hj B (sz p 1 _ le_rfl (by unfold ex; omega)) mid
  simp only [k, pow_zero, mul_one, add_zero] at isOpenMemTarget last h32
  refine ⟨z, subringInProof_8, fun E₁ E₂ h₁ h₂ => (isOpenMemTarget E₁ E₂ h₁ h₂).trans (by linarith),
    fun hδ hπ hπ' E hE => ?_⟩
  have eA := mul_le_mul_of_nonneg_right (anti (by omega : b ≤ 2 * b + 1 + 1)) analyticAtInProof.le
  have eB := mul_le_mul_of_nonneg_right (anti (by omega : a' + 1 ≤ b)) analyticAtInProof.le
  have hMulLeMulOfNonnegRightIdentity_26 := mul_le_mul_of_nonneg_right h32 analyticAtInProof.le
  have EvalEvalCondition := mul_nonneg (pos b).le analyticAtInProof.le
  have subgroupInProof_15 : s.erImpl b * s.lam ≤ s.t * s.lam :=
    mul_le_mul_of_nonneg_right ((anti b.zero_le).trans (by simp [Sc.erImpl]; linarith)) analyticAtInProof.le
  rw [← hb] at hq
  set lamInProof_119 := s.erImpl (2 * b + 1 + 1)
  set e := 4 * (lamInProof_119 * s.lam) + 4 * (1 / 20 : ℝ) with he
  have w := mul_le_mul_of_nonneg_left (show lamInProof_119 * s.lam + 3 * e ≤ 16 * (lamInProof_119 * s.lam) by linarith)
    (mul_nonneg analyticAtInProof.le t0)
  have r := hr (20 * s.lam * s.t * (lamInProof_119 * s.lam + 3 * e)) (by nlinarith)
  have key := last _ e (22 * (s.erImpl b * s.lam)) (2 * s.lam * √(n + 1)) (by linarith) hπ hπ'
    (by linarith) le_rfl E hE
  have S0 : 0 ≤ s.lam * √(n + 1) := mul_nonneg analyticAtInProof.le (Real.sqrt_nonneg _)
  have q := hq (22 * (s.erImpl b * s.lam) * (4 * (2 * s.lam * √(n + 1)) + 22 * (s.erImpl b * s.lam)))
    (by nlinarith [mul_nonneg (mul_nonneg EvalEvalCondition S0) (show 0 ≤ s.t - 1 by linarith),
      mul_nonneg EvalEvalCondition (sub_nonneg.2 subgroupInProof_15)])
  linarith

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
