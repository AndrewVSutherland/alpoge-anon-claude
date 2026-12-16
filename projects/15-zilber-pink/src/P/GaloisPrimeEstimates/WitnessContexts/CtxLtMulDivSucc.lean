module
public import P.GaloisPrimeEstimates.WitnessContexts.NeZeroLeRflOfApplyCtxData
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.SubmoduleExpIdentity
public import P.GaloisPrimeEstimates.WitnessContexts.LogBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace DivLeDivLeftCtxTheory
theorem powBoundInProof_369 {B u : ℝ} (hB : 2 ≤ B) (hu : 1 ≤ u) {a b e : ℕ} (ha : a < e) (hb : b < e) :
    u * B ^ a + B ^ b ≤ u * B ^ e := by
  have hB1 : 1 ≤ B := by linarith
  have h1 : B ^ a ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have h2 : B ^ b ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have he : B ^ e = B ^ (e - 1) * B := by rw [← pow_succ]; congr 1; omega
  have h0 : 0 ≤ B ^ (e - 1) := by positivity
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ u), mul_nonneg (sub_nonneg.2 hu) h0,
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ u) h0) (by linarith : (0 : ℝ) ≤ B - 2)]

theorem subalgebraBound {Y β T Γ q : ℝ} {n e cF k m : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T) (hValueNonneg_44 : 0 ≤ Γ)
    (hΓ : Γ ≤ (β * T) ^ 4) (hk : 4 * k + 30 * cF < e) (hm : 4 * m < e) (hq : Y ^ n * (β * T) ^ e ≤ q) :
    Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k + Γ ^ m ≤ q := by
  have hB : 2 ≤ β * T := by nlinarith
  have hB0 : 0 ≤ β * T := by linarith
  have hu : 1 ≤ Y ^ n := one_le_pow₀ hY
  have filterInProof_54 : 0 ≤ β * T ^ 30 := mul_nonneg (by linarith) (by positivity)
  have logInProof_149 : β * T ^ 30 ≤ (β * T) ^ 30 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)
  have hF : (β * T ^ 30) ^ cF ≤ (β * T) ^ (30 * cF) := by
    rw [pow_mul]; exact pow_le_pow_left₀ filterInProof_54 logInProof_149 cF
  have hPowIdentity_195 : ∀ i : ℕ, Γ ^ i ≤ (β * T) ^ (4 * i) := fun i => by
    rw [pow_mul]; exact pow_le_pow_left₀ hValueNonneg_44 hΓ i
  have h1 : Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k ≤ Y ^ n * (β * T) ^ (30 * cF + 4 * k) := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hF (by linarith)) (hPowIdentity_195 k) (pow_nonneg hValueNonneg_44 _)
      (mul_nonneg (by linarith) (pow_nonneg hB0 _))
  have h3 := powBoundInProof_369 hB hu (a := 30 * cF + 4 * k) (b := 4 * m) (e := e) (by omega) hm
  linarith [hPowIdentity_195 m]
theorem findBound_5 {w : PairMemDomUpperData L} {c₂ cF : ℕ} {sc₂ : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {T : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc₂ (logLeFloor g T) T σ p κ) (hβ : 1 ≤ g.β)
    (hFindIdentity : K.Γ = findInProof (quantitativeInProof p) (quantitativeInProof_5 g T)) :
    2 ≤ quantitativeInProof p ∧ 1 < quantitativeInProof_5 g T ∧ 100 ≤ T ∧ (findInProof (quantitativeInProof p) (quantitativeInProof_5 g T) : ℝ) ≤ (g.β * T) ^ 4 ∧
      1 ≤ findInProof (quantitativeInProof p) (quantitativeInProof_5 g T) := by
  have hT : 100 ≤ T := K.hRealBound
  have hB : 100 ≤ g.β * T := by nlinarith
  have hle : (K.Γ : ℝ) ≤ (g.β * T) ^ 4 := K.hRealBound_4
  have hgeImpl : (g.β * T) ^ 3 ≤ (K.Γ : ℝ) := K.hRealBound_2
  rw [hFindIdentity] at hle hgeImpl
  have frameInProof_3 : g.β * T ≤ (g.β * T) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hx : 1 < quantitativeInProof_5 g T := by unfold quantitativeInProof_5; linarith
  have hG2Impl : (2 : ℝ) ≤ (findInProof (quantitativeInProof p) (quantitativeInProof_5 g T) : ℝ) := by linarith
  have hFinrankEqBy_3 : 2 ≤ findInProof (quantitativeInProof p) (quantitativeInProof_5 g T) := by exact_mod_cast hG2Impl
  obtain ⟨k, hk⟩ := K.hPowIdentity_2
  rw [hFindIdentity] at hk
  have hP2 : 2 ≤ quantitativeInProof p := by
    by_contra h
    have h1 := Nat.pow_le_pow_left (show quantitativeInProof p ≤ 1 by omega) k
    rw [one_pow, ← hk] at h1
    omega
  exact ⟨hP2, hx, hT, hle, by omega⟩
theorem findIfNeg {κ : Type} {Ps : Finset (valuationSubringInProof L)} (g : TendstoFinsetSumCondition) (T : ℝ) (n : ℕ) (q : κ → ℕ) (p : Ps)
    (α : κ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * n + 1) :
    elimFind (Ps := Ps) g T n q (inlInr_18 p j α) = findInProof_3 (quantitativeInProof p.1) (quantitativeInProof_5 g T) n (q α) j := by
  have h0 : j ≠ 0 := by omega
  simp only [inlInr_18, if_neg h0, elimFind, Sum.elim_inr]
  rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

theorem reduceIteElimInl {κ : Type} {Ps : Finset (valuationSubringInProof L)} (g : TendstoFinsetSumCondition) (T : ℝ) (n : ℕ) (q : κ → ℕ) (p : Ps)
    (α : κ) : elimFind (Ps := Ps) g T n q (inlInr_18 p 0 α) = q α := by
  simp only [inlInr_18, ↓reduceIte, elimFind, Sum.elim_inl]

theorem univLog_2 {κ : Type} {Ps : Finset (valuationSubringInProof L)} (g : TendstoFinsetSumCondition) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n : ℕ)
    (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (p : Ps) (α : κ) {j : ℕ} (h2 : j ≤ 2 * n + 1) (τ' : L ≃ₐ[ℚ] L) :
    inlLeRfl (Ps := Ps) g σ n iA tA S (inlInr_18 p j α, τ') =
      (univInProof g σ n (iA α) (tA α) (logInProof_30 g (iA α) (quantitativeInProof p.1)) (S α) j τ').of_applyInProof := by
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · simp only [inlInr_18, ↓reduceIte, inlLeRfl]
    rw [univEqLeRfl]
  · simp only [inlInr_18, if_neg (show j ≠ 0 by omega), inlLeRfl, if_neg hσ]
    rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

def ctxInProof (g : TendstoFinsetSumCondition) (T : ℝ) (A : DepTauCardDepData g) : DepTauCardDepData (logLeFloor g T) where
  φ := A.φ
  f := fun i => if i < g.K then A.f i else 0
  hOneBound_4 := A.hOneBound_4
  φ_one := fun i h => A.φ_one i (by split_ifs at h <;> omega)

theorem ofApplyIdentity_8 (g : TendstoFinsetSumCondition) (T : ℝ) (A : DepTauCardDepData g) : (ctxInProof g T A).of_applyInProof = A.of_applyInProof := by
  funext m μ
  have hK : (logLeFloor g T).K = g.K + ⌈Real.log T / g.η⌉₊ := rfl
  show ∑ i ∈ Finset.range (logLeFloor g T).K,
      (if m < (if i < g.K then A.f i else 0) then A.φ i * (g.tendstoGtElimDistinct i).indicator 1 μ else 0) =
    ∑ i ∈ Finset.range g.K, (if m < A.f i then A.φ i * (g.tendstoGtElimDistinct i).indicator 1 μ else 0)
  rw [hK, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range ⌈Real.log T / g.η⌉₊,
      (if m < (if g.K + x < g.K then A.f (g.K + x) else 0) then A.φ (g.K + x) * (g.tendstoGtElimDistinct (g.K + x)).indicator 1 μ
        else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]

theorem expCondition_5 (g : TendstoFinsetSumCondition) (T : ℝ) {A B : DepTauCardDepData g} {lo hi : ℝ} (h : ExpCondition_13 A B lo hi) :
    ExpCondition_13 (ctxInProof g T A) (ctxInProof g T B) lo hi := by
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := h i
  by_cases hi : i < g.K
  · simp only [ctxInProof, if_pos hi]
    exact ⟨h1, h2, h3, h4⟩
  · simp only [ctxInProof, if_neg hi]
    exact ⟨h1, le_rfl, by omega, fun h => absurd rfl h⟩

theorem univLog {κ : Type} {Ps : Finset (valuationSubringInProof L)} (g : TendstoFinsetSumCondition) (T : ℝ) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1)
    (n : ℕ) (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (p : Ps) (α : κ) {j₁ j₂ : ℕ} (h₁ : j₁ ≤ 2 * n + 1)
    (h₂ : j₂ ≤ 2 * n + 1) (τ : L ≃ₐ[ℚ] L) (lo hi : ℝ)
    (hoff : ∀ τ', τ' ≠ τ → univInProof g σ n (iA α) (tA α) (logInProof_30 g (iA α) (quantitativeInProof p.1)) (S α) j₂ τ' =
      univInProof g σ n (iA α) (tA α) (logInProof_30 g (iA α) (quantitativeInProof p.1)) (S α) j₁ τ')
    (homogeneousComponentMemMove : ExpCondition_13 (univInProof g σ n (iA α) (tA α) (logInProof_30 g (iA α) (quantitativeInProof p.1)) (S α) j₁ τ)
      (univInProof g σ n (iA α) (tA α) (logInProof_30 g (iA α) (quantitativeInProof p.1)) (S α) j₂ τ) lo hi) :
    InvNonnegCondition (g := logLeFloor g T) (inlLeRfl (Ps := Ps) g σ n iA tA S) (inlInr_18 p j₁ α) (inlInr_18 p j₂ α) τ
      lo hi := by
  refine ⟨fun τ' => ctxInProof g T (univInProof g σ n (iA α) (tA α) (logInProof_30 g (iA α) (quantitativeInProof p.1)) (S α) j₁ τ'),
    fun τ' => ctxInProof g T (univInProof g σ n (iA α) (tA α) (logInProof_30 g (iA α) (quantitativeInProof p.1)) (S α) j₂ τ'),
    fun τ' => ?_, fun τ' => ?_, fun τ' h => ?_, fun i => rfl, expCondition_5 g T homogeneousComponentMemMove⟩
  · rw [univLog_2 g hσ n iA tA S p α h₁, ofApplyIdentity_8]
  · rw [univLog_2 g hσ n iA tA S p α h₂, ofApplyIdentity_8]
  · simp only [hoff τ' h]

theorem findBound_4 {P : ℕ} {x Y β T : ℝ} {n c cF qα j : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (findInProof P x : ℝ) ≤ (β * T) ^ 4) (hG1Impl : 1 ≤ findInProof P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hj : j ≤ 2 * n + 1) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF * (findInProof P x : ℝ) ^ 4 ≤ (findInProof_3 P x n qα j : ℝ) := by
  have hG0Impl : (0 : ℝ) ≤ findInProof P x := Nat.cast_nonneg _
  have hMatrixIdentity_2 : (0 : ℝ) < findInProof P x := by exact_mod_cast hG1Impl
  have hcnImpl : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hnum := subalgebraBound (cF := cF) (e := c * (n + 1)) (k := 4 + j) (m := n + 3 + j) hY hβ hT hG0Impl hG (by omega) (by omega) hq
  have hb := (findBound P x n qα j).2
  have hs : (findInProof_2 P x n : ℝ) = (findInProof P x : ℝ) ^ (n + 3) := by rw [findInProof_2, Nat.cast_pow]
  rw [hs] at hb
  have e1 : Y ^ n * (β * T ^ 30) ^ cF * (findInProof P x : ℝ) ^ 4 * (findInProof P x : ℝ) ^ j =
      Y ^ n * (β * T ^ 30) ^ cF * (findInProof P x : ℝ) ^ (4 + j) := by ring
  have e2 : (findInProof P x : ℝ) ^ (n + 3) * (findInProof P x : ℝ) ^ j = (findInProof P x : ℝ) ^ (n + 3 + j) := by ring
  rw [e2] at hb
  refine le_of_mul_le_mul_right ?_ (pow_pos hMatrixIdentity_2 j)
  rw [e1]
  linarith

theorem powLtFind {P : ℕ} {x Y β T : ℝ} {n c cF qα : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (findInProof P x : ℝ) ≤ (β * T) ^ 4) (hG1Impl : 1 ≤ findInProof P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF < ((qα / (findInProof_2 P x n * findInProof P x ^ n) : ℕ) : ℝ) ∧
      findInProof_2 P x n * findInProof P x ^ (2 * n + 1) ≤ qα := by
  have hG0Impl : (0 : ℝ) ≤ findInProof P x := Nat.cast_nonneg _
  have hMatrixIdentity_2 : (0 : ℝ) < findInProof P x := by exact_mod_cast hG1Impl
  have hcnImpl : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hD : ((findInProof_2 P x n * findInProof P x ^ n : ℕ) : ℝ) = (findInProof P x : ℝ) ^ (2 * n + 3) := by
    rw [findInProof_2]; push_cast; ring
  have hNNRealIdentity : 0 < findInProof_2 P x n * findInProof P x ^ n := by
    unfold findInProof_2; positivity
  have hlt := Nat.lt_mul_div_succ qα hNNRealIdentity
  have hlt' : (qα : ℝ) < ((findInProof_2 P x n * findInProof P x ^ n : ℕ) : ℝ) *
      (((qα / (findInProof_2 P x n * findInProof P x ^ n) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
  rw [hD] at hlt'
  have hnum := subalgebraBound (cF := cF) (e := c * (n + 1)) (k := 2 * n + 3) (m := 2 * n + 3) hY hβ hT hG0Impl hG (by omega) (by omega) hq
  have hM0Impl : 0 ≤ Y ^ n * (β * T ^ 30) ^ cF :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  have inlInProof_58 : 0 < (findInProof P x : ℝ) ^ (2 * n + 3) := pow_pos hMatrixIdentity_2 _
  refine ⟨lt_of_mul_lt_mul_right (a := (findInProof P x : ℝ) ^ (2 * n + 3)) ?_ inlInProof_58.le, ?_⟩
  · nlinarith
  · have hCardEqBy_25 := subalgebraBound (cF := cF) (e := c * (n + 1)) (k := 0) (m := 3 * n + 4) hY hβ hT hG0Impl hG (by omega) (by omega) hq
    have hr : ((findInProof_2 P x n * findInProof P x ^ (2 * n + 1) : ℕ) : ℝ) ≤ (qα : ℝ) := by
      rw [findInProof_2]; push_cast
      have e3Impl : (findInProof P x : ℝ) ^ (n + 3) * (findInProof P x : ℝ) ^ (2 * n + 1) =
          (findInProof P x : ℝ) ^ (3 * n + 4) := by ring
      rw [e3Impl]; simp only [pow_zero, mul_one] at hCardEqBy_25; linarith
    exact_mod_cast hr

end DivLeDivLeftCtxTheory

theorem neZeroLeRfl_3 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
    ∀ U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : Fin (2 * sc.n + 1)), (U.ctx p hp).NumberFieldCloseLogHeightSetupData (elimFind (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j))) := by
  intro c₂ cF
  refine ⟨30 * cF + 60, ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hC U p hp α j
  have hj := j.isLt
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ (by linarith [sc.tEqLeSelfPowLe] : (1 : ℝ) ≤ sc.T)).trans hC.logBound.1.2.2.2.1
  obtain ⟨hP2, hx, hT, hDetEqBy, hG1Impl⟩ := DivLeDivLeftCtxTheory.findBound_5 (U.ctx p hp) hAddBound_15 (U.hCtxEqFind p hp)
  have hY : (1 : ℝ) ≤ sc.Y := by linarith [sc.logLe]
  have hN : elimFind (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j)) =
      findInProof_3 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) (j.1 + 1) := rfl
  obtain ⟨hNeInProof, -, differentiableOnEqExp⟩ := (U.hCtxIdentity p hp).2 (Sum.inr (⟨p, hp⟩, α, j))
  obtain ⟨-, hn0Impl, hY0Impl, hT0Impl, -⟩ := (U.ctx p hp).hTEqIdentity
  obtain ⟨⟨-, hn2, -, hOneIdentity_12, hT2Impl⟩, -⟩ := U.inner
  refine ⟨hNeInProof, ?_, ?_, differentiableOnEqExp⟩
  · rw [U.hCtxEqFind p hp, hN]
    unfold findInProof_3 findInProof_2
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  · rw [hn0Impl, hY0Impl, hT0Impl, hn2, hOneIdentity_12, hT2Impl, U.hCtxEqFind p hp, hN, Real.rpow_natCast]
    exact DivLeDivLeftCtxTheory.findBound_4 hY hAddBound_15 hT hDetEqBy hG1Impl sc.nBound hc (by omega) (hC.side α)

theorem neZeroLeRfl_5 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
    ∀ U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : ℕ), j ≤ 2 * sc.n →
        elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 ⟨p, hp⟩ (j + 1) α) * (U.ctx p hp).Γ ≤ elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 ⟨p, hp⟩ j α) := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hC U p hp α j hj
  have hA : elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 ⟨p, hp⟩ (j + 1) α) =
      findInProof_3 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) (j + 1) :=
    DivLeDivLeftCtxTheory.findIfNeg g sc.T sc.n q ⟨p, hp⟩ α (by omega) (by omega)
  rw [U.hCtxEqFind p hp, hA]
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · rw [DivLeDivLeftCtxTheory.reduceIteElimInl]
    have h := (findBound (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) (0 + 1)).1
    simpa using h
  · have hB : elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 ⟨p, hp⟩ j α) =
        findInProof_3 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) j :=
      DivLeDivLeftCtxTheory.findIfNeg g sc.T sc.n q ⟨p, hp⟩ α h1 (by omega)
    rw [hB]
    exact findBound_2 _ _ _ _ _

theorem neZeroLeRfl_8 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
    ∀ U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ α : κ,
        let s₀ := findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n
        let ω := findInProof_4 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n
        let AevalMatrixCondition_2 := elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 ⟨p, hp⟩ sc.n α)
        let Nf := elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 ⟨p, hp⟩ (2 * sc.n + 1) α)
        quantitativeInProof p ∣ s₀ ∧ s₀ ∣ ω ∧ s₀ ∣ AevalMatrixCondition_2 ∧ s₀ ∣ Nf ∧ (U.ctx p hp).CardLogCondition AevalMatrixCondition_2 ∧ (U.ctx p hp).CardLogCondition Nf ∧
          (U.ctx p hp).CardLogCondition (AevalMatrixCondition_2 / s₀) ∧ AevalMatrixCondition_2 / s₀ * (U.ctx p hp).Γ ≤ 2 * Nf ∧ Nf * (U.ctx p hp).Γ ≤ AevalMatrixCondition_2 := by
  intro c₂ cF
  refine ⟨30 * cF + 60, ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hC U p hp α
  dsimp only
  have hn1 := sc.nBound
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ (by linarith [sc.tEqLeSelfPowLe] : (1 : ℝ) ≤ sc.T)).trans hC.logBound.1.2.2.2.1
  obtain ⟨hP2, hx, hT, hDetEqBy, hG1Impl⟩ := DivLeDivLeftCtxTheory.findBound_5 (U.ctx p hp) hAddBound_15 (U.hCtxEqFind p hp)
  have hY : (1 : ℝ) ≤ sc.Y := by linarith [sc.logLe]
  have hNLeP : elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 ⟨p, hp⟩ sc.n α) =
      findInProof_3 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) sc.n :=
    DivLeDivLeftCtxTheory.findIfNeg g sc.T sc.n q ⟨p, hp⟩ α hn1 (by omega)
  have hEvalEqNorm : elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 ⟨p, hp⟩ (2 * sc.n + 1) α) =
      findInProof_3 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) (2 * sc.n + 1) :=
    DivLeDivLeftCtxTheory.findIfNeg g sc.T sc.n q ⟨p, hp⟩ α (by omega) le_rfl
  have hSp := (U.hCtxIdentity p hp).2 (inlInr_18 ⟨p, hp⟩ sc.n α)
  have hSfLeMul := (U.hCtxIdentity p hp).2 (inlInr_18 ⟨p, hp⟩ (2 * sc.n + 1) α)
  rw [hNLeP] at hSp
  rw [hEvalEqNorm] at hSfLeMul
  rw [hNLeP, hEvalEqNorm, U.hCtxEqFind p hp]
  obtain ⟨hdA, -, hMvPolynomialIdentity_5⟩ := findDivisibility (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) sc.n
  have hHcoordEachIdentity := (findDivisibility (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) (2 * sc.n + 1)).1
  have hMatrixIdentity_2 : 0 < findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) := by omega
  have hFindEqUnfold : 0 < findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n := by unfold findInProof_2; exact pow_pos hMatrixIdentity_2 _
  have hdivImpl : findInProof_3 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) sc.n / findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n =
      q α / (findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n * findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ sc.n) := by
    unfold findInProof_3; exact Nat.mul_div_cancel_left _ hFindEqUnfold
  obtain ⟨hbig, hD2Impl⟩ := DivLeDivLeftCtxTheory.powLtFind hY hAddBound_15 hT hDetEqBy hG1Impl hn1 hc (hC.side α)
  have hM0Impl : 0 ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ cF :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  obtain ⟨-, hn0Impl, hY0Impl, hT0Impl, -⟩ := (U.ctx p hp).hTEqIdentity
  obtain ⟨⟨-, hn2, -, hOneIdentity_12, hT2Impl⟩, -⟩ := U.inner
  refine ⟨(xLeFind hP2 hx).2.2.trans hMvPolynomialIdentity_5, (findDivisibility (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n 0 0).2.1, hdA, hHcoordEachIdentity,
    hSp, hSfLeMul, ?_, ?_, ?_⟩
  · rw [hdivImpl]
    have ha0 := lt_of_le_of_lt hM0Impl hbig
    refine ⟨Nat.cast_ne_zero.mp ha0.ne', ?_, ?_⟩
    · rw [hn0Impl, hY0Impl, hT0Impl, hn2, hOneIdentity_12, hT2Impl, Real.rpow_natCast]
      exact hbig.le
    · have hle : ((q α / (findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n * findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ sc.n) : ℕ) : ℝ) ≤
          (findInProof_3 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) sc.n : ℝ) := by
        exact_mod_cast (by unfold findInProof_3; exact Nat.le_mul_of_pos_left _ hFindEqUnfold)
      exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log ha0 hle) (Nat.cast_nonneg _)) hSp.2.2
  · rw [hdivImpl]
    have hb1 : 0 < q α / (findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n * findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ (2 * sc.n + 1)) :=
      Nat.div_pos hD2Impl (Nat.mul_pos hFindEqUnfold (pow_pos hMatrixIdentity_2 _))
    have hab : q α / (findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n * findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ sc.n) /
        findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ (sc.n + 1) =
        q α / (findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n * findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ (2 * sc.n + 1)) := by
      rw [Nat.div_div_eq_div_mul]; congr 1; ring
    have hlt := Nat.lt_mul_div_succ
      (q α / (findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n * findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ sc.n))
      (pow_pos hMatrixIdentity_2 (sc.n + 1))
    rw [hab] at hlt
    calc q α / (findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n * findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ sc.n) *
          findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T)
        ≤ findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ (sc.n + 1) *
          (q α / (findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n * findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ (2 * sc.n + 1)) + 1) *
          findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) := Nat.mul_le_mul_right _ hlt.le
      _ = findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ (sc.n + 2) *
          (q α / (findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n * findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ (2 * sc.n + 1)) + 1) := by
        ring
      _ ≤ findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ (sc.n + 3) *
          (2 * (q α / (findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n * findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) ^ (2 * sc.n + 1)))) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hMatrixIdentity_2 (by omega)) (by omega)
      _ = 2 * findInProof_3 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) (2 * sc.n + 1) := by
        simp only [findInProof_3, findInProof_2]; ring
  · calc findInProof_3 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) (2 * sc.n + 1) * findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T)
        ≤ findInProof_3 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) (2 * sc.n) := findBound_2 _ _ _ _ _
      _ ≤ findInProof_3 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) sc.n := by
        unfold findInProof_3
        exact Nat.mul_le_mul_left _ (Nat.div_le_div_left
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hMatrixIdentity_2 (by omega)))
          (Nat.mul_pos hFindEqUnfold (pow_pos hMatrixIdentity_2 _)))

theorem neZeroLeRfl_4 : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
    ∀ U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps, ∀ p (hp : p ∈ Ps),
      σ ≠ 1 → ∀ α : κ,
        (∀ j < sc.n, InvNonnegCondition (g := logLeFloor g sc.T) (inlLeRfl g σ sc.n iA tA S)
          (inlInr_18 ⟨p, hp⟩ j α) (inlInr_18 ⟨p, hp⟩ (j + 1) α) σ g.β (expInProof_20 g (logInProof_30 g (iA α) (quantitativeInProof p)))) ∧
        InvNonnegCondition (g := logLeFloor g sc.T) (inlLeRfl g σ sc.n iA tA S)
          (inlInr_18 ⟨p, hp⟩ sc.n α) (inlInr_18 ⟨p, hp⟩ (sc.n + 1) α) 1 (expInProof_20 g (iA α)) (expInProof_20 g (tA α)) ∧
        ∀ r < sc.n, InvNonnegCondition (g := logLeFloor g sc.T) (inlLeRfl g σ sc.n iA tA S)
          (inlInr_18 ⟨p, hp⟩ (sc.n + 1 + r) α) (inlInr_18 ⟨p, hp⟩ (sc.n + 2 + r) α) σ
          (expInProof_20 g (logInProof_30 g (iA α) (quantitativeInProof p))) (expInProof_20 g (iA α)) := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hC U p hp hσ α
  have hS := hC.depth α
  have hS0 := hC.below α
  refine ⟨fun j hj => ?_, ?_, fun r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := univIdentity_14 g hσ sc.n (iA α) (tA α) (logInProof_30 g (iA α) (quantitativeInProof p)) (S α) hj
    exact DivLeDivLeftCtxTheory.univLog g sc.T hσ sc.n iA tA S ⟨p, hp⟩ α (by omega) (by omega) σ _ _ h1 h2
  · obtain ⟨h1, h2⟩ := univIdentity_15 g hσ sc.n (iA α) (tA α) (logInProof_30 g (iA α) (quantitativeInProof p)) (S α) hS
    exact DivLeDivLeftCtxTheory.univLog g sc.T hσ sc.n iA tA S ⟨p, hp⟩ α (by omega) (by omega) 1 _ _ h1 h2
  · obtain ⟨h1, h2⟩ := univIdentity_19 g hσ sc.n (iA α) (tA α) (logInProof_30 g (iA α) (quantitativeInProof p)) (S α) hS0 hr
    exact DivLeDivLeftCtxTheory.univLog g sc.T hσ sc.n iA tA S ⟨p, hp⟩ α (by omega) (by omega) σ _ _ h1 h2

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

