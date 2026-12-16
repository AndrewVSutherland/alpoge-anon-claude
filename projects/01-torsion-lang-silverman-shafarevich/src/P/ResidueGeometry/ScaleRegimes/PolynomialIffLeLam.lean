module
public import P.ResidueGeometry.UnipotentAveraging.LamBox
public import P.ResidueGeometry.ScaleRegimes.DistLeLam
import P.ResidueGeometry.ScaleRegimes.LamLeSubmoduleZMod
public import P.ResidueGeometry.ScaleRegimes.SitesLam
public import P.ResidueGeometry.ScaleRegimes.KLtPow
public import P.ResidueGeometry.ResidueFamilies.PolynomialIffLeLam

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable [Arithmetic.AbsoluteValueCastCondition.subringInProof]
open RadialMetricAction ShareDistSmulTheory
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type} [W.IsDense]
private theorem _root_.Arithmetic.AbsoluteValueCastCondition.lamBound_31 (c : ℝ) (b : ℕ)
    (hT : c ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.T) : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ x : ℝ,
    x ≤ c * s.t * s.erImpl (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.erImpl b * s.lam := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.powBoundInProof_19 c 1 (2 * b) hT,
    Arithmetic.AbsoluteValueCastCondition.antitoneStrictBound,
    Arithmetic.AbsoluteValueCastCondition.cLeLam 0 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show s.erImpl b ^ 2 = s.erImpl (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)
theorem _root_.Arithmetic.AbsoluteValueCastCondition.distLePolynomialIff (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C₀ : ℝ)] (hAddLeArithmetic_2 : 2 * a' + 5 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.al) : ∃ a : ℕ, a = 2 * a' + 4 ∧ (∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J)
    (W : ResidueGaussianGeometry p.1) [W.IsDense] (T : TowerConstantsImpl W n s.lam s.subringMembership) (j : ℕ), j < n →
    ∀ B : Box (s.logHeightLeFinrank_2 n C₀ (ex n j + 1)) (s.logHeightLeFinrank_2 n C₀ (ex n j)), ∃ z : W.M.F, IsFixedByStabilizer (pairVariables B.X B.Y) z ∧
      (∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist z (s.lamIdentity • entropyFiltration W B.X ⊞₂ s.lamIdentity • T.G j E) ≤ 1) ∧
      (radius (polynomialIff (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)) ≤ s.erImpl a * s.lam →
        submoduleInProof_7 T j (s.erImpl a' * s.lam) (locInProof_3 B.submoduleZMod_5 (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z))))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_9 h₀,
    Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_10 n C₀,
    Arithmetic.AbsoluteValueCastCondition.kLtPow n h₀,
    Arithmetic.AbsoluteValueCastCondition.lamBound_2,
    Arithmetic.AbsoluteValueCastCondition.lamBound_31 40 (a' + 1) (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.powBoundInProof_19 3 0 a' (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.oneLeLam_2 (a' + 1) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.oneLeLam_2 (2 * (a' + 1) + 1 + 1) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega))] with s hp ok sz ⟨ht, htlImpl, _⟩ root last one one' p W _ T j hj B
  clear hAddLeArithmetic_2
  have hl : 0 < s.lam := by linarith
  have dimInProof : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, subringInProof_8, isOpenMemTarget, main⟩ := distLeLam (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [dimInProof] at isOpenMemTarget main
  refine ⟨z, subringInProof_8, fun E hE => (isOpenMemTarget E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * s.t * (s.erImpl (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < s.t)])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem _root_.Arithmetic.AbsoluteValueCastCondition.polynomialIffLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C₀ : ℝ)] (hAddLeArithmetic_2 : 4 * a' + 11 ≤ Arithmetic.AbsoluteValueCastCondition.subringInProof.al) : ∃ a : ℕ, a = 4 * a' + 10 ∧ (∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J)
    (W : ResidueGaussianGeometry p.1) [W.IsDense] (T : TowerConstantsImpl W n s.lam s.subringMembership) (j : ℕ), j < n →
    ∀ (B : Box (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)) (s.logHeightLeFinrank_2 n C₀ 1)) (δ : ℝ) (yh), SubmoduleSubmoduleConditionCondition T j δ yh →
    ∃ z : W.M.F, IsFixedByStabilizer (pairVariables B.X B.Y) z ∧
      (∀ E₁ E₂, FilterPrimesPrimesCondition s E₁ (lieLeNorm B.X) → FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y) → dist z (yh E₁ ⊞₂ s.lamIdentity • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.erImpl a * s.lam → radius (polynomialIff (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)) ≤ s.erImpl a * s.lam →
        radius (polynomialIff (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z))) ≤ s.erImpl a * s.lam →
        ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.submoduleZMod_5) → dist (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)) (T.q j E) ≤ s.erImpl a' * s.lam)) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_9 h₀,
    Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_10 n C₀,
    Arithmetic.AbsoluteValueCastCondition.kLtPow n h₀,
    Arithmetic.AbsoluteValueCastCondition.lamBound_2,
    Arithmetic.AbsoluteValueCastCondition.lamBound_31 320 b (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.lamBound_31 572 c (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.powBoundInProof_19 17 0 a' (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.oneLeLam_2 (2 * b + 1 + 1) (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.antitoneStrictBound,
    Arithmetic.AbsoluteValueCastCondition.evalEqDep (2 * √(n + 1)) (Arithmetic.AbsoluteValueCastCondition.addLeSubring_12 n)] with
    s hp ok sz ⟨ht, htlImpl, _⟩ root algebraMapEqZero_3 last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  clear hAddLeArithmetic_2
  have hl : 0 < s.lam := by linarith
  have dimInProof : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, subringInProof_8, isOpenMemTarget, main⟩ := lamLeSubmoduleZMod (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, dimInProof] at isOpenMemTarget main
  refine ⟨z, subringInProof_8, fun E₁ E₂ h₁ h₂ => (isOpenMemTarget E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := s.erImpl (2 * b + 1 + 1) * s.lam with hx
  have idealQuotient : x ≤ s.erImpl b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have pointSubmodule_2 : s.erImpl b * s.lam ≤ s.erImpl c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have isSymmOneUnivIdentity : s.erImpl b * s.lam ≤ s.lam * s.t := by
    have : s.erImpl b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * s.t * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := algebraMapEqZero_3 (22 * (s.erImpl b * s.lam) * (4 * (s.lam * s.t) + 22 * (s.erImpl b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * (s.erImpl b * s.lam)) (s.lam * s.t) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have hMulLeMulOfNonnegRightIdentity_24 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at hMulLeMulOfNonnegRightIdentity_24
  linarith
end ArithmeticProofFramework.ResidueGeometry
