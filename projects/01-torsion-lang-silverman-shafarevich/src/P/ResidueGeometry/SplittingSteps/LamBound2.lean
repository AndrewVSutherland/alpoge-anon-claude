module
public import P.ResidueGeometry.SplittingSteps.FinrankBound
public import P.ResidueGeometry.SplittingSteps.LamBound
public import P.ResidueGeometry.ResidueFamilies.IncLift
import P.ResidueGeometry.SplittingSteps.Push
public import P.ResidueGeometry.ScaleRegimes.SitesLam
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.DistBound
public import P.ResidueGeometry.SplittingSteps.LamBound3
public import P.ResidueGeometry.ScaleRegimes.AddNeLog
public import P.ResidueGeometry.SplittingSteps.DifferentialEqAevalAeval

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
variable [Arithmetic.AbsoluteValueCastCondition.subringInProof]
open RadialMetricAction
section ResidueFamilyEstimates
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]
end ResidueFamilyEstimates
theorem _root_.Arithmetic.AbsoluteValueCastCondition.zModLeFinrankBound_2 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.logHeightLeFinrank_2 n C₀ (k + 1)) (s.logHeightLeFinrank_2 n C₀ k), ∃ E : MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimesCondition s E (lieLeNorm B.Y) ∧
      Indep B.X (pairVariables B.Y E) ∧ (∀ v, moveVar (B.g v) E = E) ∧ ∀ v ≤ s.boxSubmoduleZMod C₀ + 1,
      eventProbability (fun ω => finrankBound p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ finrankBound p.1 n (mvPolynomialPolynomial_2 B.X (fun ω => v * lieLeNorm B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff n (C₀ := C₀) (by omega),
    Arithmetic.AbsoluteValueCastCondition.arithmeticSubIff_6,
    Arithmetic.AbsoluteValueCastCondition.addLePow_8 n h₀,
    Arithmetic.AbsoluteValueCastCondition.cBound 2 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with s mulEqCard hat wrap hJImpl p k hk B
  obtain ⟨hX, hY, hi⟩ := indepIff.1 (B.valuationIdentity_2 (s.leAddLeftLamIdentityLe _ _ _) (s.leAddLeftLamIdentityLe _ _ _))
  obtain ⟨E₀, distInProof_12⟩ := hat (mulEqCard _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, hBoundedDegreeIdentity_2, inlInProof_2⟩ := zModEqE B distInProof_12
  refine ⟨E, hE, hBoundedDegreeIdentity_2, inlInProof_2, fun v hvImpl => (zModLeSubmodule_5 hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.boxSubmoduleZMod C₀ + 1 : ℕ) * (s.logHeightLeFinrank_2 n C₀ k : ℝ)) / s.logHeightLeFinrank_2 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)
theorem _root_.Arithmetic.AbsoluteValueCastCondition.distBound_63 (n C₀ : ℕ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] [Arithmetic.AbsoluteValueCastCondition.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense]
    (T : TowerConstantsImpl W n s.lam s.subringMembership), ∀ j < n, ∀ L L', IsUniformLocal L → IsUniformLocal L' → eventProbability (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.nLeLam 2 (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.logBound_50 n C₀,
    Arithmetic.AbsoluteValueCastCondition.lamBound_16,
    Arithmetic.AbsoluteValueCastCondition.cLeLam 8 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.cBound 2 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num))] with s binEntropyBound log ⟨_, hi⟩ hl hJImpl p W _
    T j hj L L' hL hL' h
  have mulMemOfReal : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have isOpenMemTarget := distLeBinEntropy (T.hLtInProof_2 j hj).eqv (valuationIffComap.1 (T.diagonalLePow j hj)) hL hL' h mulMemOfReal
  have dimInProof := binEntropyBound _ _ (by positivity) le_rfl (log p)
  have small : s.tiImpl 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at isOpenMemTarget
  refine isOpenMemTarget.trans (le_trans ?_ (dimInProof.trans small))
  gcongr
  nlinarith
theorem _root_.Arithmetic.AbsoluteValueCastCondition.distBound_64 (n C₀ : ℕ)
    [Arithmetic.AbsoluteValueCastCondition.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (W : ResidueGaussianGeometry p.1) [W.IsDense]
    (T : TowerConstantsImpl W n s.lam s.subringMembership), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, IsUniformLocal (pairVariables E₁ E₂) →
    dist (polynomialInProof_2 T j E₁ E₂ c) ((polynomialInProof_2 T j E₁ E₂ c).truncate a) ≤ s.tiImpl 17 := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.distBound_23 17 (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.lamBound_16,
    Arithmetic.AbsoluteValueCastCondition.lamBound_2,
    Arithmetic.AbsoluteValueCastCondition.evalEqDep (1600 * (n + 1)) (Arithmetic.AbsoluteValueCastCondition.addLeSubring_10 n)] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := shiftZMod hE c
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hL
  have hG : radius (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.hPowEqMul j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : radius (polynomialInProof_2 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (valueNonneg _) (by linarith)
    linarith [spanLeCard (T.q j (isHomogeneousMemAlgebraMap E₁ E₂ c)) (hiN s.subringMembership s.lam • T.G j E₂), valuationIdentity_3 (hiN s.subringMembership s.lam) (T.G j E₂),
      T.hLamBound j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.lamInProof_12 j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]
theorem _root_.Arithmetic.AbsoluteValueCastCondition.lamBound_24 : ∀ᶠ s : Sc in Arithmetic.AbsoluteValueCastCondition.subIff_2, ∀ {L : Type} [CompleteRankLattice L] (x : L2Filtration L) (a : ℝ≥0), IntegrableDoubleFactorialCondition x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * radius x ^ 2 ≤ a ^ 2 → hiN s.subringMembership s.lam * dist x (x.truncate a) ≤ s.tiImpl 17 := by
  filter_upwards [Arithmetic.AbsoluteValueCastCondition.distBound_23 19 (Arithmetic.AbsoluteValueCastCondition.mvPolynomialInProof_3 (by intro _ _; omega)),
    Arithmetic.AbsoluteValueCastCondition.lamBound_4 2 1 17 (Arithmetic.AbsoluteValueCastCondition.xLeSubring (by norm_num)),
    Arithmetic.AbsoluteValueCastCondition.lamBound_16,
    Arithmetic.AbsoluteValueCastCondition.lamBound_2] with s clip tiImpl ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have isOpenMemTarget := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi isOpenMemTarget dist_nonneg (by linarith)).trans (by simpa using tiImpl)
end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
