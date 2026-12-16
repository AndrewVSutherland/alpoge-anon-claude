module
public import P.GaloisPrimeEstimates.TowerConstants.ExpMeasureTheory
public import P.GaloisPrimeEstimates.DepthMeasures.DepthMin

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ZeroFreeHalfPlane.DepTauCardDepData

def mGe (m : ℕ) : ℕ := m / 4 - 1

def mGeLog (m A k a : ℕ) : ℕ := existsLogCard (mGe m) (logInProof_32 (mGe m) A a) (1 / (2 * k))

def depthInProof_3 (g : TendstoFinsetSumCondition) (L m A k : ℕ) (wd r : ℝ) (tA a i : ℕ) : ℕ :=
  if i < L then mGeLog m A k a
  else if i < tA then
    existsLogCard (mGe m) (logInProof_32 (mGe m) A (a + 1)) (g.β * Real.exp (i * g.η) / (r * wd))
  else 0

def depthInProof_8 (m A : ℕ) (wd r : ℝ) (a : ℕ) (μ : ℝ) : ℝ :=
  depth (memIcc (mGe m)) (logInProof_32 (mGe m) A (a + 1)) (μ / (r * wd)) / (μ / (r * wd))

structure MGeValuePosKPosMGeData (g : TendstoFinsetSumCondition) (L m A k : ℕ) (wd : ℝ) (r : ℕ → ℝ) (iA tA : ℕ → ℕ) : Prop where
  m_ge : 12 ≤ m
  cartanMatrixPosDef : 1 ≤ A
  hMLeA : m ≤ A
  valuePos_8 : 1 ≤ L
  hMulLeOne : (m : ℝ) * g.η ≤ 1
  k_pos : 1 ≤ k
  valuePos_10 : 0 < wd
  submoduleIffSub : ∀ α < A, r α ∈ Set.Icc (3 / 4 : ℝ) 2
  tiles : ∀ α < A, L ≤ iA α ∧ iA α ≤ tA α ∧ tA α ≤ g.K
  hMulLeExp_3 : ∀ α < A, 1 / (2 * (k : ℝ)) ≤ g.expInProof_8 L / (r α * wd)
  top_eq : ∀ α < A, r α * ((m : ℝ) ^ 2 * wd) = g.β * Real.exp (tA α * g.η)
  lowBound : ∀ α < A, 2 * (m * wd) / 3 ≤ g.β * Real.exp (iA α * g.η)

private lemma unfoldLe_9 {m : ℕ} (hm : 12 ≤ m) : 2 ≤ mGe m := by
  unfold mGe; omega

private lemma mBound_5 {m : ℕ} (hm : 12 ≤ m) : (memIcc (mGe m) : ℝ) ≤ m := by
  have : memIcc (mGe m) ≤ m := by unfold memIcc mGe; omega
  exact_mod_cast this

private lemma unfoldLe_7 (B₁ : ℕ) : (1 : ℝ) ≤ memIcc B₁ := by
  have : 1 ≤ memIcc B₁ := by unfold memIcc; omega
  exact_mod_cast this

private lemma valueNonneg_238 (B₁ : ℕ) : 0 ≤ logInProof_9 B₁ := by
  unfold logInProof_9
  exact mul_nonneg (by norm_num) (Real.log_nonneg (unfoldLe_7 B₁))

private lemma valueNonneg_260 (B₁ A a : ℕ) : 0 ≤ logInProof_32 B₁ A a := by
  unfold logInProof_32
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (valueNonneg_238 B₁)) (Nat.cast_nonneg _)

private lemma unfoldDivLeDivOfNonnegRightLe_2 (B₁ A : ℕ) {a b : ℕ} (hab : a ≤ b) :
    logInProof_32 B₁ A a ≤ logInProof_32 B₁ A b := by
  unfold logInProof_32
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (valueNonneg_238 B₁)

private lemma unfoldMaxLeMaxLe (B₁ : ℕ) {c c' : ℝ} (hc : c ≤ c') (μ : ℝ) :
    existsLogCard B₁ c' μ ≤ existsLogCard B₁ c μ := by
  unfold existsLogCard rangeFilter_7
  apply max_le_max (le_refl 1)
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_le_of_lt hc hi.2⟩

private lemma expBound_155 (g : TendstoFinsetSumCondition) {s t : ℝ} (hst : s ≤ t) :
    g.β * Real.exp (s * g.η) ≤ g.β * Real.exp (t * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst g.hValuePos_2.le)) g.hValuePos.le

private lemma expIdentity_90 (g : TendstoFinsetSumCondition) (L : ℕ) : g.expInProof_8 L = g.β * Real.exp (L * g.η) := rfl

private lemma addBound_402 (m A k a : ℕ) {y : ℝ} (hy : 1 / (2 * (k : ℝ)) ≤ y) :
    existsLogCard (mGe m) (logInProof_32 (mGe m) A (a + 1)) y ≤ mGeLog m A k a := by
  unfold mGeLog
  exact (unfoldMaxLeMaxLe _ (unfoldDivLeDivOfNonnegRightLe_2 _ _ (Nat.le_succ a)) y).trans
    (antitoneGt_2 _ _ hy)

theorem antitoneInProof_22.antitoneInProof_17 {g : TendstoFinsetSumCondition} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ}
    (h : MGeValuePosKPosMGeData g L m A k wd r iA tA) {α : ℕ} (hα : α < A) (a : ℕ) :
    Antitone (depthInProof_3 g L m A k wd (r α) (tA α) a) := by
  have hr : 0 < r α * wd := mul_pos (by linarith [(h.submoduleIffSub α hα).1]) h.valuePos_10
  intro i j hij
  simp only [depthInProof_3]
  by_cases hj : j < L
  · simp only [hj, lt_of_le_of_lt hij hj, ↓reduceIte, le_refl]
  · by_cases hjtImpl : j < tA α
    · simp only [hj, hjtImpl, ↓reduceIte]
      by_cases hi : i < L
      · simp only [hi, ↓reduceIte]
        apply addBound_402
        refine (h.hMulLeExp_3 α hα).trans (div_le_div_of_nonneg_right ?_ hr.le)
        rw [expIdentity_90]
        exact expBound_155 g (by exact_mod_cast (not_lt.mp hj))
      · simp only [hi, lt_of_le_of_lt hij hjtImpl, ↓reduceIte]
        exact antitoneGt_2 _ _
          (div_le_div_of_nonneg_right (expBound_155 g (by exact_mod_cast hij)) hr.le)
    · simp only [hj, hjtImpl, ↓reduceIte]
      exact Nat.zero_le _

private lemma depthBound_8 {m : ℕ} (hm : 12 ≤ m) (A a : ℕ) {y : ℝ} (hy : 0 < y) :
    depth (memIcc (mGe m) : ℝ) (logInProof_32 (mGe m) A (a + 1)) y / y ≤
        existsLogCard (mGe m) (logInProof_32 (mGe m) A (a + 1)) y ∧
      (existsLogCard (mGe m) (logInProof_32 (mGe m) A (a + 1)) y : ℝ) ≤
        depth (memIcc (mGe m) : ℝ) (logInProof_32 (mGe m) A (a + 1)) y / y + 6 := by
  have hB := unfoldLe_9 hm
  have h1 := depthLeMul hB (valueNonneg_260 (mGe m) A (a + 1)) hy
  have h2 := mulLeDepth hB (valueNonneg_260 (mGe m) A (a + 1)) hy
  constructor
  · rw [div_le_iff₀ hy]
    linarith
  · rw [show depth (memIcc (mGe m) : ℝ) (logInProof_32 (mGe m) A (a + 1)) y / y + 6 =
        (depth (memIcc (mGe m) : ℝ) (logInProof_32 (mGe m) A (a + 1)) y + 6 * y) / y by
        rw [add_div, mul_div_assoc, div_self hy.ne', mul_one], le_div_iff₀ hy]
    linarith

def towerConstants_2 {g : TendstoFinsetSumCondition} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ}
    (h : MGeValuePosKPosMGeData g L m A k wd r iA tA) (α a : ℕ) (hα : α < A) : TowerConstantsImpl g L where
  finiteTypeEqSpec := depthInProof_3 g L m A k wd (r α) (tA α) a
  anti := antitoneInProof_22.antitoneInProof_17 h hα a
  flat := by
    intro i hi
    have := h.valuePos_8
    unfold depthInProof_3
    split_ifs <;> first | rfl | omega
  zero := by
    intro i hi
    have := h.tiles α hα
    unfold depthInProof_3
    split_ifs <;> first | rfl | omega

variable {g : TendstoFinsetSumCondition} {L m A k : ℕ} {wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ} (h : MGeValuePosKPosMGeData g L m A k wd r iA tA)
include h

private lemma lamPos {α : ℕ} (hα : α < A) {μ : ℝ} (hμ : g.expInProof_8 L ≤ μ) :
    0 < r α * wd ∧ 0 < μ ∧ 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
  have hr0 : 0 < r α := by linarith [(h.submoduleIffSub α hα).1]
  have hrw := mul_pos hr0 h.valuePos_10
  have hj : 0 < g.expInProof_8 L := by
    rw [expIdentity_90]
    exact mul_pos g.hValuePos (Real.exp_pos _)
  exact ⟨hrw, hj.trans_le hμ, (h.hMulLeExp_3 α hα).trans (div_le_div_of_nonneg_right hμ hrw.le)⟩

theorem towerConstantsIdentity {α : ℕ} (hα : α < A) (a : ℕ) : (towerConstants_2 h α a hα).n = mGeLog m A k a := by
  have := h.valuePos_8
  show depthInProof_3 g L m A k wd (r α) (tA α) a 0 = _
  unfold depthInProof_3
  split_ifs <;> first | rfl | omega

theorem oneIdentity_52 {α : ℕ} (hα : α < A) (a : ℕ) {i : ℕ} (hi : iA α ≤ i) (hi' : i < tA α) :
    depthInProof_3 g L m A k wd (r α) (tA α) a i = 1 := by
  obtain ⟨isIntegralInProof_182, -, -⟩ := h.tiles α hα
  have hr2Impl := (h.submoduleIffSub α hα).2
  have hr0 : 0 < r α := by linarith [(h.submoduleIffSub α hα).1]
  have hWLeD := h.valuePos_10
  have hmw := mBound_5 h.m_ge
  have hlowImpl := (h.lowBound α hα).trans (expBound_155 g (by exact_mod_cast hi : (iA α : ℝ) ≤ i))
  have hiL : ¬ i < L := by omega
  unfold depthInProof_3
  simp only [hiL, hi', ↓reduceIte]
  apply oneIdentity_106 (valueNonneg_260 _ _ _)
  rw [le_div_iff₀ (mul_pos hr0 hWLeD)]
  nlinarith [mul_nonneg (sub_nonneg.2 hmw) (mul_nonneg hr0.le hWLeD.le),
    mul_nonneg (sub_nonneg.2 hr2Impl) (mul_nonneg hWLeD.le (Nat.cast_nonneg (α := ℝ) m))]

theorem mulBoundInProof_17 (a : ℕ) (ha : a < A) : mGeLog m A k a ≤ 2 * m := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (by have := h.k_pos; omega)
  have hμ : (0 : ℝ) < 1 / (2 * (k : ℝ)) := div_pos one_pos (by linarith)
  have hle := factorialBound_2 (B₁ := mGe m) (valueNonneg_260 (mGe m) A a) hμ
  have hmw := mBound_5 h.m_ge
  have hm : (12 : ℝ) ≤ m := by exact_mod_cast h.m_ge
  have : (mGeLog m A k a : ℝ) ≤ 2 * m := by
    unfold mGeLog
    linarith
  exact_mod_cast this

theorem measurableDepth (α a : ℕ) : Measurable (depthInProof_8 m A wd (r α) a) := by
  have hmono : Monotone (depth (memIcc (mGe m) : ℝ) (logInProof_32 (mGe m) A (a + 1))) :=
    monotoneDepth (by linarith [unfoldLe_7 (mGe m)]) (valueNonneg_260 _ _ _)
  have hlinImpl : Measurable fun μ : ℝ => μ / (r α * wd) := measurable_id.div_const _
  exact (hmono.measurable.comp hlinImpl).div hlinImpl

theorem depthNonneg_2 {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.expInProof_8 L ≤ μ) :
    0 ≤ depthInProof_8 m A wd (r α) a μ ∧ depthInProof_8 m A wd (r α) a μ ≤ min (m : ℝ) (m * wd / μ) := by
  obtain ⟨hrw, hμ0, -⟩ := lamPos h hα hμ
  have hr2Impl := (h.submoduleIffSub α hα).2
  have hWLeD := h.valuePos_10
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hmw := mBound_5 h.m_ge
  have hUnfoldLeIdentity := unfoldLe_7 (mGe m)
  have hd0Impl : 0 ≤ depth (memIcc (mGe m) : ℝ) (logInProof_32 (mGe m) A (a + 1))
      (μ / (r α * wd)) := ENNReal.toReal_nonneg
  have hdle := depthLeMin (m := (memIcc (mGe m) : ℝ)) (c := logInProof_32 (mGe m) A (a + 1))
    (by linarith) hy
  have hminImpl := mul_le_mul_of_nonneg_left (min_le_left (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ memIcc (mGe m))
  have hminImpl_2 := mul_le_mul_of_nonneg_left (min_le_right (μ / (r α * wd)) 1)
    (by linarith : (0 : ℝ) ≤ memIcc (mGe m))
  unfold depthInProof_8
  generalize depth (memIcc (mGe m) : ℝ) (logInProof_32 (mGe m) A (a + 1))
    (μ / (r α * wd)) = D at hd0Impl hdle ⊢
  have hPowEqOneLePow_8 : D ≤ m / 8 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨div_nonneg hd0Impl hy.le, le_min ?_ ?_⟩
  · rw [div_le_iff₀ hy]
    nlinarith [mul_le_mul_of_nonneg_right hmw hy.le, mul_nonneg hm0 hy.le]
  · rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hμ0.le
    nlinarith [mul_le_mul hPowEqOneLePow_8 (mul_le_mul_of_nonneg_right hr2Impl hWLeD.le) hrw.le
      (by positivity : (0 : ℝ) ≤ m / 8), mul_nonneg hm0 hWLeD.le]

theorem depthBound_2 {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.expInProof_8 L ≤ μ)
    (hμμ' : μ ≤ μ') : depthInProof_8 m A wd (r α) a μ' ≤ depthInProof_8 m A wd (r α) a μ + 10 := by
  obtain ⟨hrw, hμ0, -⟩ := lamPos h hα hμ
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hy' : 0 < μ' / (r α * wd) := div_pos (hμ0.trans_le hμμ') hrw
  have h1 := (depthBound_8 h.m_ge A a hy').1
  have h2 := (depthBound_8 h.m_ge A a hy).2
  have h3 : (existsLogCard (mGe m) (logInProof_32 (mGe m) A (a + 1)) (μ' / (r α * wd)) : ℝ) ≤
      existsLogCard (mGe m) (logInProof_32 (mGe m) A (a + 1)) (μ / (r α * wd)) := by
    exact_mod_cast antitoneGt_2 _ _ (div_le_div_of_nonneg_right hμμ' hrw.le)
  unfold depthInProof_8
  linarith

theorem depthBound {α a : ℕ} (hα : α < A) (ha : a < A) {μ μ' : ℝ} (hμ : g.expInProof_8 L ≤ μ)
    (hμμ' : μ ≤ μ') : μ * depthInProof_8 m A wd (r α) a μ ≤ μ' * depthInProof_8 m A wd (r α) a μ' := by
  obtain ⟨hrw, hμ0, -⟩ := lamPos h hα hμ
  have key : ∀ ν : ℝ, 0 < ν → ν * depthInProof_8 m A wd (r α) a ν =
      r α * wd * depth (memIcc (mGe m) : ℝ) (logInProof_32 (mGe m) A (a + 1)) (ν / (r α * wd)) := by
    intro ν hν
    have := hν.ne'
    have := hrw.ne'
    unfold depthInProof_8
    field_simp
  rw [key μ hμ0, key μ' (hμ0.trans_le hμμ')]
  exact mul_le_mul_of_nonneg_left (monotoneDepth (by linarith [unfoldLe_7 (mGe m)])
    (valueNonneg_260 _ _ _) (div_le_div_of_nonneg_right hμμ' hrw.le)) hrw.le

theorem depthLeTowerConstants {α a : ℕ} (hα : α < A) (ha : a < A) {μ : ℝ} (hμ : g.expInProof_8 L ≤ μ)
    (hμ' : μ ≤ r α * ((m : ℝ) ^ 2 * wd)) :
    depthInProof_8 m A wd (r α) a μ ≤ (towerConstants_2 h α a hα).rangeIndicator μ := by
  classical
  obtain ⟨hrw, hμ0, hstar⟩ := lamPos h hα hμ
  obtain ⟨-, hiTImpl, hTK⟩ := h.tiles α hα
  have hL := h.valuePos_8
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have hF := (depthBound_8 h.m_ge A a hy).1
  have htop : μ ≤ g.β * Real.exp (tA α * g.η) := hμ'.trans_eq (h.top_eq α hα)
  have hByIdentity_67 : g.β < μ := by
    have expInProof_155 : 0 < (L : ℝ) * g.η := mul_pos (by exact_mod_cast hL) g.hValuePos_2
    rw [expIdentity_90] at hμ
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((L : ℝ) * g.η)) g.hValuePos.le,
      mul_pos g.hValuePos expInProof_155]
  have hex : ∃ n : ℕ, μ ≤ g.β * Real.exp (n * g.η) := ⟨tA α, htop⟩
  have hspec := Nat.find_spec hex
  have hLogBound_39 := Nat.find_min' hex htop
  have hminImpl : ∀ j < Nat.find hex, ¬ μ ≤ g.β * Real.exp (j * g.η) := fun j hj => Nat.find_min hex hj
  generalize Nat.find hex = n₀ at hspec hLogBound_39 hminImpl
  have hn1 : n₀ ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] at hspec
    linarith
  obtain ⟨i₀, rfl⟩ : ∃ i₀, n₀ = i₀ + 1 := ⟨n₀ - 1, by omega⟩
  have hlowImpl : g.β * Real.exp (i₀ * g.η) < μ := not_le.mp (hminImpl i₀ (by omega))
  have hupImpl : μ ≤ g.β * Real.exp ((i₀ + 1 : ℝ) * g.η) := by exact_mod_cast hspec
  have hILeK : i₀ < g.K := by omega
  have hft : (towerConstants_2 h α a hα).rangeIndicator μ = (depthInProof_3 g L m A k wd (r α) (tA α) a i₀ : ℝ) := by
    simp only [TowerConstantsImpl.rangeIndicator, towerConstants_2, not_le.mpr hByIdentity_67, ↓reduceIte]
    rw [Finset.sum_eq_single i₀]
    · have hmem : μ ∈ g.tendstoGtElimDistinct i₀ := by
        simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc]
        exact ⟨hlowImpl, hupImpl⟩
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    · intro j _ hj
      have hnot : μ ∉ g.tendstoGtElimDistinct j := by
        intro hm
        simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc] at hm
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have := expBound_155 g (by exact_mod_cast (show j + 1 ≤ i₀ by omega) : (j : ℝ) + 1 ≤ i₀)
          linarith [hm.2]
        · have := expBound_155 g (by exact_mod_cast (show i₀ + 1 ≤ j by omega) : (i₀ : ℝ) + 1 ≤ j)
          linarith [hm.1]
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr hILeK) hn
  rw [hft]
  unfold depthInProof_8
  refine hF.trans ?_
  have hle : existsLogCard (mGe m) (logInProof_32 (mGe m) A (a + 1)) (μ / (r α * wd)) ≤
      depthInProof_3 g L m A k wd (r α) (tA α) a i₀ := by
    have hitImpl : i₀ < tA α := by omega
    unfold depthInProof_3
    by_cases hi : i₀ < L
    · simp only [hi, ↓reduceIte]
      exact addBound_402 m A k a hstar
    · simp only [hi, hitImpl, ↓reduceIte]
      exact antitoneGt_2 _ _ (div_le_div_of_nonneg_right hlowImpl.le hrw.le)
  exact_mod_cast hle

end ZeroFreeHalfPlane
