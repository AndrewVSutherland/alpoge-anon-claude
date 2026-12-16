module
public import P.GaloisPrimeEstimates.TowerConstants.MinIccLog
public import P.GaloisPrimeEstimates.TowerConstants.CLtIccLog
public import P.GaloisPrimeEstimates.TowerConstants.MeasurableGtIccLog
public import P.GaloisPrimeEstimates.DepthMeasures.ExistsLogCard

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.TopEqMGeTheory

open ZeroFreeHalfPlane.DepTauCardDepData ZeroFreeHalfPlane.HpqLeMinTheory
open scoped NNReal

section
variable {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ}


theorem logPos_18 (hm : 12 ≤ m) : 0 < logInProof_9 (mGe m) := by
  unfold logInProof_9
  have h1 : (12 : ℝ) ≤ memIcc (mGe m) := by
    have : 12 ≤ memIcc (mGe m) := by unfold memIcc mGe; omega
    exact_mod_cast this
  have := Real.log_pos (by linarith : (1 : ℝ) < memIcc (mGe m))
  linarith

theorem unfoldLe_2 (hm : 12 ≤ m) : 2 ≤ mGe m := by
  unfold mGe; omega

theorem mBound_22 (hm : 12 ≤ m) : memIcc (mGe m) ≤ m := by
  unfold memIcc mGe; omega

theorem logNonneg_21 (hm : 12 ≤ m) (A a : ℕ) : 0 ≤ logInProof_32 (mGe m) A a := by
  unfold logInProof_32
  have : 0 ≤ logInProof_9 (mGe m) := (logPos_18 hm).le
  positivity

theorem logBound_185 (hm : 12 ≤ m) (A a : ℕ) :
    logInProof_32 (mGe m) A a ≤ logInProof_32 (mGe m) A (a + 1) := by
  unfold logInProof_32
  have : 0 ≤ logInProof_9 (mGe m) := (logPos_18 hm).le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ this
  exact_mod_cast Nat.le_succ a

theorem existsExpFind {μ : ℝ} {n : ℕ} (h0 : g.β < μ) (hn : μ ≤ g.β * Real.exp (n * g.η)) :
    ∃ i < n, μ ∈ g.tendstoGtElimDistinct i := by
  classical
  have hex : ∃ j : ℕ, μ ≤ g.β * Real.exp (j * g.η) := ⟨n, hn⟩
  have hj : μ ≤ g.β * Real.exp ((Nat.find hex : ℕ) * g.η) := Nat.find_spec hex
  have hjn : Nat.find hex ≤ n := Nat.find_min' hex hn
  have hminImpl : ∀ i, i < Nat.find hex → ¬ μ ≤ g.β * Real.exp (i * g.η) := fun i hi => Nat.find_min hex hi
  generalize Nat.find hex = j at hj hjn hminImpl
  cases j with
  | zero =>
    simp at hj
    linarith
  | succ i =>
    refine ⟨i, by omega, lt_of_not_ge (hminImpl i (Nat.lt_succ_self i)), ?_⟩
    have e : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [e] at hj
    exact hj

theorem valueEqZero_246 (A b : ℕ) : matrixEqCard A b 0 = 0 := by
  unfold matrixEqCard
  rw [mul_zero, zero_sub, max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg _)), min_eq_right zero_le_one]

theorem unfoldEqInProof_6 (γ : ℝ → ℝ≥0) (d : ℕ) (μ : ℝ) :
    digitsInProof γ d μ = if d = 0 then γ μ else 0 := by
  unfold digitsInProof
  split_ifs <;> rfl

theorem logEqZero_5 {B A a : ℕ} (hA : 0 < A) (mvPowerSeriesPderiv : 0 < logInProof_9 B) {x : ℝ}
    (hx : x ≤ logInProof_32 B A a) : matrixEqCard A a (x / logInProof_9 B) = 0 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  unfold logInProof_32 at hx
  have h1 := (le_div_iff₀ hA').mp hx
  have h2 : (A : ℝ) * (x / logInProof_9 B) ≤ a := by
    rw [mul_div_assoc', div_le_iff₀ mvPowerSeriesPderiv]
    linarith
  unfold matrixEqCard
  rw [max_eq_right (by linarith), min_eq_right zero_le_one]

theorem logEqOne {B A a : ℕ} (hA : 0 < A) (mvPowerSeriesPderiv : 0 < logInProof_9 B) {x : ℝ}
    (hx : logInProof_32 B A (a + 1) ≤ x) : matrixEqCard A a (x / logInProof_9 B) = 1 := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  unfold logInProof_32 at hx
  push_cast at hx
  have h1 := (div_le_iff₀ hA').mp hx
  have h2 : (a : ℝ) + 1 ≤ (A : ℝ) * (x / logInProof_9 B) := by
    rw [mul_div_assoc', le_div_iff₀ mvPowerSeriesPderiv]
    linarith
  unfold matrixEqCard
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]

theorem rangeFilterIffIccLog {B : ℕ} (hB : 2 ≤ B) {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) {d : ℕ}
    (hd : 1 ≤ d) : d < rangeFilter_7 B c y ↔ c < iccLog_2 B y d := by
  constructor
  · intro h'
    exact cLtIccLog hd (lt_of_lt_of_le h' (le_max_right _ _))
  · intro h'
    have := dStrictBound hB hc hy h'
    unfold existsLogCard at this
    omega

theorem rangeFilterIff {B : ℕ} {c y : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    d < existsLogCard B c y ↔ d < rangeFilter_7 B c y := by
  unfold existsLogCard
  omega

theorem expLeMulOfOneLeRightNotMem {i : ℕ} {μ : ℝ} (hμ : μ ≤ g.β) : μ ∉ g.tendstoGtElimDistinct i := by
  intro hm
  have h1 : g.β ≤ g.β * Real.exp (i * g.η) :=
    le_mul_of_one_le_right g.hValuePos.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i) g.hValuePos_2.le))
  linarith [hm.1]

theorem succLeOfLtExpNotMem {n i : ℕ} {μ : ℝ} (hi : i < n) (hμ : g.β * Real.exp (n * g.η) < μ) :
    μ ∉ g.tendstoGtElimDistinct i := by
  intro hm
  have hinImpl : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
  have h1 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (n * g.η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hinImpl g.hValuePos_2.le))
      g.hValuePos.le
  linarith [hm.2]

theorem cardBoundIdentity_5 (t : TowerConstantsImpl g L) {n i₀ d : ℕ} {μ : ℝ} (hmem : μ ∈ g.tendstoGtElimDistinct i₀)
    (hi : i₀ < n) : t.rangeCardBound n d μ = if d < t.cardBound_2 i₀ then 1 else 0 := by
  unfold TowerConstantsImpl.rangeCardBound
  rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_range.mpr hi)]
  · split_ifs
    · exact Set.indicator_of_mem hmem _
    · rfl
  · intro j _ hj
    split_ifs
    · exact Set.indicator_of_notMem (fun h' => hj (iEqJ_2 h' hmem)) _
    · rfl

theorem valueEqZero_234 (t : TowerConstantsImpl g L) {n d : ℕ} {μ : ℝ} (h' : ∀ i < n, μ ∉ g.tendstoGtElimDistinct i) :
    t.rangeCardBound n d μ = 0 := by
  unfold TowerConstantsImpl.rangeCardBound
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs
  · exact Set.indicator_of_notMem (h' i (Finset.mem_range.mp hi)) _
  · rfl

theorem addBound_147 (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd)
    (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) {α : ℕ} (hα : α < 2 ^ h) {i : ℕ} (hi : L ≤ i) :
    tA α ≤ i + L := by
  by_contra hc
  push Not at hc
  have hr := hT.submoduleIffSub α hα
  have hWLeD := hT.valuePos_10
  have hβ := g.hValuePos
  have h1 : Real.exp (L * g.η) ≤ Real.exp (i * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) g.hValuePos_2.le)
  have h2 : Real.exp ((i + L : ℕ) * g.η) ≤ Real.exp (tA α * g.η) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hc.le) g.hValuePos_2.le)
  rw [show ((i + L : ℕ) : ℝ) * g.η = i * g.η + L * g.η by push_cast; ring, Real.exp_add] at h2
  have hvImpl := hR.hPowLeExp_2
  unfold TendstoFinsetSumCondition.expInProof_11 TendstoFinsetSumCondition.expInProof_8 TendstoFinsetSumCondition.expInProof_11 at hvImpl
  have htop := hT.top_eq α hα
  have hA1 : g.β * (Real.exp (L * g.η) * Real.exp (L * g.η)) ≤
      g.β * (Real.exp (i * g.η) * Real.exp (L * g.η)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) hβ.le
  have hA2 := mul_le_mul_of_nonneg_left h2 hβ.le
  have hpos : 0 < (m : ℝ) ^ 2 * wd := by
    have : (0 : ℝ) < m := by have := hT.m_ge; exact_mod_cast (by omega : 0 < m)
    positivity
  have hA3 : r α * ((m : ℝ) ^ 2 * wd) ≤ 2 * ((m : ℝ) ^ 2 * wd) := mul_le_mul_of_nonneg_right hr.2 hpos.le
  nlinarith

theorem iccLogEqZero_4 (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) {α : ℕ}
    (hα : α < 2 ^ h) {μ : ℝ} (hμ : g.β * Real.exp (iA α * g.η) < μ) (d : ℕ) :
    iccLog m k wd (r α) μ d = 0 := by
  have hr := hT.submoduleIffSub α hα
  have hWLeD := hT.valuePos_10
  have hr0 : 0 < r α := by linarith [hr.1]
  have hW : (memIcc (mGe m) : ℝ) ≤ m := by exact_mod_cast mBound_22 hT.m_ge
  have hscImpl : (memIcc (mGe m) : ℝ) / 3 ≤ μ / (r α * wd) := by
    rw [le_div_iff₀ (mul_pos hr0 hWLeD)]
    have e1 : r α * wd ≤ 2 * wd := mul_le_mul_of_nonneg_right hr.2 hWLeD.le
    have e2 := hT.lowBound α hα
    calc (memIcc (mGe m) : ℝ) / 3 * (r α * wd) ≤ (m : ℝ) / 3 * (2 * wd) :=
          mul_le_mul (by linarith) e1 (by positivity) (by positivity)
      _ = 2 * (m * wd) / 3 := by ring
      _ ≤ μ := by linarith
  apply le_antisymm _ (iccLogNonneg _ _ _ _ _ _)
  exact (iccLogLeMul m k hWLeD hr0 μ d).trans (iccLogEqZero_3 hscImpl d).le

theorem towerConstantsEqPow (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (hi : i < L) (htop : tA α ≤ i + L) :
    (towerConstants_2 hT α a hα).cardBound_2 i = mGeLog m (2 ^ h) k a := by
  show depthInProof_3 g L m (2 ^ h) k wd (r α) (tA α) a i - depthInProof_3 g L m (2 ^ h) k wd (r α) (tA α) a (i + L) = _
  unfold depthInProof_3
  rw [if_pos hi, if_neg (show ¬ (i + L < L) by omega), if_neg (show ¬ (i + L < tA α) by omega), Nat.sub_zero]

theorem towerConstantsEqLog (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) {α a : ℕ} (hα : α < 2 ^ h)
    {i : ℕ} (isIntegralInProof_182 : L ≤ i) (hi : i < tA α) (htop : tA α ≤ i + L) :
    (towerConstants_2 hT α a hα).cardBound_2 i =
      existsLogCard (mGe m) (logInProof_32 (mGe m) (2 ^ h) (a + 1)) (g.β * Real.exp (i * g.η) / (r α * wd)) := by
  show depthInProof_3 g L m (2 ^ h) k wd (r α) (tA α) a i - depthInProof_3 g L m (2 ^ h) k wd (r α) (tA α) a (i + L) = _
  unfold depthInProof_3
  rw [if_neg (show ¬ (i < L) by omega), if_pos hi, if_neg (show ¬ (i + L < L) by omega),
    if_neg (show ¬ (i + L < tA α) by omega), Nat.sub_zero]

end

end ZeroFreeHalfPlane.TopEqMGeTheory
