module

public import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry
open scoped NNReal

variable {𝔏 : Type*} [CompleteRankLattice 𝔏] {X : Type*} [MetricSpace X]

def CardFilterCondition (z : L2Filtration 𝔏) : Prop := z.firstMoment = 0

def StepConditionCondition (z : L2Filtration 𝔏) : Prop := ∃ a, StepCondition z a

structure MetricSpaceStepConditionConcaveOn (𝔏 : Type*) [CompleteRankLattice 𝔏] (X : Type*) [MetricSpace X] where
  Z : Set X
  BsImpl : Set X
  R : X → L2Filtration 𝔏 → X
  b : L2Filtration 𝔏 → X → ℝ
  hZInclusion : BsImpl ⊆ Z
  hZMembership : ∀ n ∈ BsImpl, ∀ z, CardFilterCondition z → R n z ∈ Z
  stepCondition_10 : ∀ n ∈ BsImpl, ∀ z, CardFilterCondition z → ∀ a, StepCondition z a → R n z ∈ BsImpl
  matrixEqZero_22 : ∀ n ∈ BsImpl, R n 0 = n
  hDistBound_6 : ∀ n ∈ BsImpl, ∀ z z', CardFilterCondition z → CardFilterCondition z' → dist (R n z) (R n z') ≤ dist z z'
  hDistBound_7 : ∀ n ∈ BsImpl, ∀ n' ∈ BsImpl, ∀ z, CardFilterCondition z → dist (R n z) (R n' z) ≤ dist n n'
  hDistIdentity_4 : ∀ n ∈ BsImpl, ∀ z, CardFilterCondition z → dist (R n z) n = radius z
  hMatrixBound_7 : ∀ n ∈ BsImpl, ∀ y z, CardFilterCondition y → CardFilterCondition z → b y n + conePairing y z ≤ b y (R n z)
  cmp : ∀ n ∈ BsImpl, ∀ m ∈ Z, ∀ y, CardFilterCondition y →
    dist m (R n y) ^ 2 ≤ dist m n ^ 2 + radius y ^ 2 - 2 * (b y m - b y n)
  subLeDist_3 : ∀ m ∈ Z, ∀ m' ∈ Z, ∀ y y', CardFilterCondition y → CardFilterCondition y' →
    |(b y m - b y' m) - (b y m' - b y' m')| ≤ dist y y' * dist m m'
  boundedDegreeMvPolynomial_7 : ∀ m ∈ Z, b 0 m = 0
  natAbsEqMul : ∀ m ∈ Z, ∀ (ξ : ℝ≥0) y, CardFilterCondition y → b (ξ • y) m = ξ * b y m
  parInProof_4 : ∀ n ∈ BsImpl, ∀ y z, CardFilterCondition y → CardFilterCondition z →
    ConcaveOn ℝ (Set.Ici 0) fun s : ℝ => b y (R n (s.toNNReal • z))

namespace MetricSpaceStepConditionConcaveOn

variable (S : MetricSpaceStepConditionConcaveOn 𝔏 X)

def mvPolynomialInProof_4 (n : X) (y : L2Filtration 𝔏) (m : X) : ℝ := S.b y m - S.b y n

def polynomialMvPolynomial_2 (n : X) (y z : L2Filtration 𝔏) : ℝ := S.mvPolynomialInProof_4 n y (S.R n z) - conePairing y z

theorem unfoldMulIdentity {z : L2Filtration 𝔏} (hz : CardFilterCondition z) (t : ℝ≥0) : CardFilterCondition (t • z) := by
  unfold CardFilterCondition at *
  rw [L2Filtration.mulIdentity_2, hz, mul_zero]

theorem valueNonneg_28 {n : X} (hn : n ∈ S.BsImpl) {y z : L2Filtration 𝔏} (hy : CardFilterCondition y) (hz : CardFilterCondition z) :
    0 ≤ S.polynomialMvPolynomial_2 n y z := by
  have := S.hMatrixBound_7 n hn y z hy hz
  unfold polynomialMvPolynomial_2 mvPolynomialInProof_4
  linarith

theorem infEqRightRootLe {n : X} (hn : n ∈ S.BsImpl) {y z : L2Filtration 𝔏} (hy : CardFilterCondition y) (hz : CardFilterCondition z)
    {s t : ℝ≥0} (hst : s ≤ t) : S.polynomialMvPolynomial_2 n y (s • z) ≤ S.polynomialMvPolynomial_2 n y (t • z) := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun u : ℝ => S.b y (S.R n (u.toNNReal • z)) := ⟨_, rfl⟩
  have hDenIdentity_3 : ConcaveOn ℝ (Set.Ici 0) f := hf ▸ S.parInProof_4 n hn y z hy hz
  have hD : ∀ u : ℝ≥0, S.polynomialMvPolynomial_2 n y (u • z) = f u - S.b y n - u * conePairing y z := by
    intro u
    rw [hf]
    simp only [polynomialMvPolynomial_2, mvPolynomialInProof_4, matrixIdentity_2, Real.toNNReal_coe]
  have hpos : ∀ u : ℝ≥0, 0 ≤ f u - S.b y n - u * conePairing y z := fun u =>
    hD u ▸ S.valueNonneg_28 hn hy (unfoldMulIdentity hz u)
  rw [hD s, hD t]
  rcases eq_or_lt_of_le hst with h | h
  · rw [h]
  have hst' : (s : ℝ) < t := h
  by_contra hlt
  push_neg at hlt
  have he0 : 0 < (f s - S.b y n - s * conePairing y z) - (f t - S.b y n - t * conePairing y z) := by linarith
  have hDs := hpos s
  obtain ⟨T, hT0Impl, tendstoFilter_6, hTe⟩ : ∃ T : ℝ, 0 ≤ T ∧ (t : ℝ) < T ∧
      ((t : ℝ) - s) * (f s - S.b y n - s * conePairing y z) <
        (T - s) * ((f s - S.b y n - s * conePairing y z) - (f t - S.b y n - t * conePairing y z)) := by
    set DsImpl := f s - S.b y n - s * conePairing y z
    set e := (f s - S.b y n - s * conePairing y z) - (f t - S.b y n - t * conePairing y z)
    have hX : 0 ≤ ((t : ℝ) - s) * DsImpl / e := div_nonneg (mul_nonneg (by linarith) hDs) he0.le
    have hXe : ((t : ℝ) - s) * DsImpl / e * e = ((t : ℝ) - s) * DsImpl := div_mul_cancel₀ _ he0.ne'
    have hpe : 0 < ((t : ℝ) - s) * e := mul_pos (by linarith) he0
    refine ⟨t + ((t : ℝ) - s) * DsImpl / e + 1, by positivity, by linarith, ?_⟩
    nlinarith
  have hTs : 0 < T - s := by linarith
  have hNeInProof : T - s ≠ 0 := hTs.ne'
  have key := hDenIdentity_3.2 (Set.mem_Ici.mpr (NNReal.coe_nonneg s)) (Set.mem_Ici.mpr hT0Impl)
    (div_nonneg (by linarith : (0 : ℝ) ≤ T - t) hTs.le)
    (div_nonneg (by linarith : (0 : ℝ) ≤ t - s) hTs.le)
    (by rw [← add_div, div_eq_one_iff_eq hNeInProof]; ring :
      (T - t) / (T - s) + (t - s) / (T - s) = 1)
  have hmid : (T - t) / (T - s) * (s : ℝ) + (t - s) / (T - s) * T = t := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hNeInProof]
    ring
  simp only [smul_eq_mul] at key
  replace key := key.trans_eq (congrArg f hmid)
  have key2Impl : (T - t) * f s + (t - s) * f T ≤ (T - s) * f t := by
    have h1 := mul_le_mul_of_nonneg_left key hTs.le
    have h2 : (T - s) * ((T - t) / (T - s) * f s + (t - s) / (T - s) * f T) =
        (T - t) * f s + (t - s) * f T := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, mul_div_assoc']
      rw [mul_div_cancel_left₀ _ hNeInProof]
    linarith
  have hAlgebraMapEqAeval_2 : S.b y n + T * conePairing y z ≤ f T := by
    have := hpos T.toNNReal
    rw [Real.coe_toNNReal _ hT0Impl] at this
    linarith
  have supportInProof_11 := mul_le_mul_of_nonneg_left hAlgebraMapEqAeval_2 (by linarith : (0 : ℝ) ≤ t - s)
  nlinarith

def relationGt (IntegralIdentityLogCondition : Set (L2Filtration 𝔏)) (n : X) : ℕ → Set X
  | 0 => {n}
  | k + 1 => relationGt IntegralIdentityLogCondition n k ∪ {m | ∃ n' ∈ relationGt IntegralIdentityLogCondition n k, ∃ z ∈ IntegralIdentityLogCondition, m = S.R n' z}

theorem relationGtInclusion {IntegralIdentityLogCondition : Set (L2Filtration 𝔏)} (hAdm : ∀ z ∈ IntegralIdentityLogCondition, CardFilterCondition z ∧ StepConditionCondition z)
    {n : X} (hn : n ∈ S.BsImpl) (k : ℕ) : S.relationGt IntegralIdentityLogCondition n k ⊆ S.BsImpl := by
  induction k with
  | zero => simpa [relationGt] using hn
  | succ k ih =>
    rintro m (hm | ⟨n', hn', z, hz, rfl⟩)
    · exact ih hm
    · obtain ⟨hc, a, ha⟩ := hAdm z hz
      exact S.stepCondition_10 n' (ih hn') z hc a ha

end MetricSpaceStepConditionConcaveOn

end ArtinLSeries.PlaceApproximation
