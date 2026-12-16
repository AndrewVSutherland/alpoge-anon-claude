module
public import P.LogMeasureWeights.InterlacedWeightRecursion.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.TentProfiles.PairIdentityMax
public import P.GaloisPrimeEstimates.TowerConstants.PrimesIsRatConditionMono

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane

namespace MaxLeMaxAntitoneTheory

theorem addLePrev {γ : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : om (i + 1) ≤ prevImpl_2 γ om i := by
  unfold prevImpl_2
  split_ifs with h
  · subst h
    have h1 := hom (Nat.zero_le 1)
    have h2 := le_max_right γ 0
    linarith
  · exact hom (by omega)

theorem toNNRealBound_8 {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : toNNRealInProof_3 e om i ≤ toNNRealInProof_2 γ e om i := by
  have h := addLePrev (γ := γ) hom i
  unfold toNNRealInProof_3 toNNRealInProof_2
  exact max_le_max (by linarith) le_rfl

theorem toNNRealBound_11 {γ e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : toNNRealInProof_2 γ e om (i + 1) ≤ toNNRealInProof_2 γ e om i := by
  have h1 : prevImpl_2 γ om (i + 1) = om i := by simp [prevImpl_2]
  have h := addLePrev (γ := γ) hom i
  unfold toNNRealInProof_2
  rw [h1]
  exact max_le_max (by linarith) le_rfl

theorem toNNRealBound_10 {e : ℝ} {om : ℕ → ℝ} (hom : Antitone om) (i : ℕ) : toNNRealInProof_3 e om (i + 1) ≤ toNNRealInProof_3 e om i := by
  have h := hom (show i ≤ i + 2 by omega)
  unfold toNNRealInProof_3
  exact max_le_max (by linarith) le_rfl

theorem toNNRealEqZero_3 {γ e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : toNNRealInProof_2 γ e om i = 0 := by
  have h1 : prevImpl_2 γ om i = 0 := by
    have hi0Impl : i ≠ 0 := by omega
    simp only [prevImpl_2, hi0Impl, ↓reduceIte]
    exact hz _ (by omega)
  unfold toNNRealInProof_2
  rw [h1, hz i (by omega)]
  exact max_eq_right (by linarith)

theorem toNNRealEqZero_4 {e : ℝ} (he : 0 ≤ e) {om : ℕ → ℝ} {i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → om j = 0) {i : ℕ}
    (hi : i₀ ≤ i) : toNNRealInProof_3 e om i = 0 := by
  unfold toNNRealInProof_3
  rw [hz i hi, hz (i + 1) (by omega)]
  exact max_eq_right (by linarith)

theorem toNNRealLeAdd {γ e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (hγ : γ ≤ 1) (he : 0 ≤ e) (hC0Impl : 0 ≤ C) (i : ℕ) :
    toNNRealInProof_2 γ e om i ≤ C + 1 := by
  have hp : prevImpl_2 γ om i ≤ C + 1 := by
    unfold prevImpl_2
    split_ifs
    · have h1 := hC 0
      have h2 : max γ 0 ≤ 1 := max_le hγ zero_le_one
      linarith
    · have h1 := hC (i - 1)
      linarith
  have h3 := hC i
  unfold toNNRealInProof_2
  exact max_le (by linarith) (by linarith)

theorem toNNRealLeAdd_2 {e C : ℝ} {om : ℕ → ℝ} (hC : ∀ j, om j ≤ C) (he : 0 ≤ e) (hC0Impl : 0 ≤ C) (i : ℕ) :
    toNNRealInProof_3 e om i ≤ C + 1 := by
  have h1 := hC i
  have h2 := hC (i + 1)
  unfold toNNRealInProof_3
  exact max_le (by linarith) (by linarith)

theorem pairIdentityEqAevalIdentity (γ e : ℝ) (N : ℕ) : pairIdentity_3 γ e (N + 1) = aevalIdentity_4 γ e (pairIdentity_3 γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem pairIdentityEqZero_7 {γ e : ℝ} (he : 0 ≤ e) {r i₀ : ℕ} (hz : ∀ j, i₀ ≤ j → pairIdentity_3 γ e r j = 0) {i : ℕ}
    (hi : i₀ + 1 ≤ i) : pairIdentity_3 γ e (r + 1) i = 0 := by
  rw [pairIdentityEqAevalIdentity]
  unfold aevalIdentity_4
  rw [toNNRealEqZero_3 he hz hi, toNNRealEqZero_4 he hz (by omega)]
  norm_num

end MaxLeMaxAntitoneTheory

theorem pairIdentityIdentity (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) : ((pairIdentity_3 γ e N i μ : ℝ≥0) : ℝ) = MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e N i :=
  Real.coe_toNNReal _ (MaxLeMaxAntitoneTheory.pairIdentityNonneg _ _ _ _)

theorem pairIdentityIdentity_10 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) (μ : ℝ) :
    (fun j => ((pairIdentity_3 γ e N j μ : ℝ≥0) : ℝ)) = MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e N := by
  funext j
  exact pairIdentityIdentity γ e N j μ

theorem toNNRealIdentity_24 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    toNNRealInProof_2 γ e (pairIdentity_3 γ e N) = fun i μ => (MaxLeMaxAntitoneTheory.toNNRealInProof_2 (γ μ) e (MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e N) i).toNNReal := by
  funext i μ
  show (MaxLeMaxAntitoneTheory.toNNRealInProof_2 (γ μ) e (fun j => ((pairIdentity_3 γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  rw [pairIdentityIdentity_10]

theorem toNNRealIdentity_19 (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    toNNRealInProof_3 e (pairIdentity_3 γ e N) = fun i μ => (MaxLeMaxAntitoneTheory.toNNRealInProof_3 e (MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e N) i).toNNReal := by
  funext i μ
  show (MaxLeMaxAntitoneTheory.toNNRealInProof_3 e (fun j => ((pairIdentity_3 γ e N j μ : ℝ≥0) : ℝ)) i).toNNReal = _
  rw [pairIdentityIdentity_10]

theorem toNNRealIdentity_11 (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((toNNRealInProof_2 γ e (pairIdentity_3 γ e N) i μ : ℝ≥0) : ℝ) = MaxLeMaxAntitoneTheory.toNNRealInProof_2 (γ μ) e (MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e N) i := by
  rw [toNNRealIdentity_24]
  exact Real.coe_toNNReal _ (by unfold MaxLeMaxAntitoneTheory.toNNRealInProof_2; exact le_max_right _ _)

theorem toNNRealIdentity_20 (γ : ℝ → ℝ) (e : ℝ) (N i : ℕ) (μ : ℝ) :
    ((toNNRealInProof_3 e (pairIdentity_3 γ e N) i μ : ℝ≥0) : ℝ) = MaxLeMaxAntitoneTheory.toNNRealInProof_3 e (MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e N) i := by
  rw [toNNRealIdentity_19]
  exact Real.coe_toNNReal _ (by unfold MaxLeMaxAntitoneTheory.toNNRealInProof_3; exact le_max_right _ _)

theorem toNNRealEqPairIdentity (γ : ℝ → ℝ) (e : ℝ) (N : ℕ) :
    (fun i μ => (toNNRealInProof_2 γ e (pairIdentity_3 γ e N) i μ + toNNRealInProof_3 e (pairIdentity_3 γ e N) i μ) / 2) = pairIdentity_3 γ e (N + 1) := by
  funext i μ
  apply NNReal.coe_injective
  rw [NNReal.coe_div, NNReal.coe_add, toNNRealIdentity_11, toNNRealIdentity_20, pairIdentityIdentity, MaxLeMaxAntitoneTheory.pairIdentityEqAevalIdentity]
  simp [MaxLeMaxAntitoneTheory.aevalIdentity_4]

theorem pairIdentityEqZero_2 (γ : ℝ → ℝ) (e : ℝ) : pairIdentity_3 γ e 0 = 0 := by
  funext i μ
  show (0 : ℝ).toNNReal = 0
  simp

theorem toNNRealBound {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) (N : ℕ) :
    toNNRealInProof_3 e (pairIdentity_3 γ e N) ≤ toNNRealInProof_2 γ e (pairIdentity_3 γ e N) := by
  intro i μ
  rw [← NNReal.coe_le_coe, toNNRealIdentity_11, toNNRealIdentity_20]
  exact MaxLeMaxAntitoneTheory.toNNRealBound_8 (MaxLeMaxAntitoneTheory.antitonePairIdentity he N) i

theorem measurableConditionGtToNNReal_4 {g : ℝ → ℕ → ℝ} {n : ℕ} {C : ℝ} (hm : ∀ i, Measurable fun μ => g μ i)
    (hC : ∀ i μ, g μ i ≤ C) (ha : ∀ μ i, g μ (i + 1) ≤ g μ i) (hz : ∀ μ i, n ≤ i → g μ i = 0) :
    MeasurableCondition n (fun i μ => (g μ i).toNNReal) := by
  refine ⟨fun i => (hm i).real_toNNReal, ⟨C.toNNReal, fun i μ => Real.toNNReal_le_toNNReal (hC i μ)⟩,
    fun i μ => Real.toNNReal_le_toNNReal (ha μ i), fun i hi => ?_⟩
  funext μ
  simp [hz μ i hi]

theorem measurableGtToNNReal_2 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => MaxLeMaxAntitoneTheory.toNNRealInProof_2 (γ μ) e (MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e N) i := by
  have hr := fun j => MaxLeMaxAntitoneTheory.measurableGtPairIdentity hγ e N j
  by_cases h : i = 0
  · subst h
    simp only [MaxLeMaxAntitoneTheory.toNNRealInProof_2, MaxLeMaxAntitoneTheory.prevImpl_2, ↓reduceIte]
    exact ((((hr 0).add (hγ.max measurable_const)).add (hr 0)).div_const 2 |>.sub_const e).max measurable_const
  · simp only [MaxLeMaxAntitoneTheory.toNNRealInProof_2, MaxLeMaxAntitoneTheory.prevImpl_2, h, ↓reduceIte]
    exact ((((hr (i - 1)).add (hr i)).div_const 2).sub_const e).max measurable_const

theorem measurableGtToNNReal_3 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => MaxLeMaxAntitoneTheory.toNNRealInProof_3 e (MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e N) i := by
  have hr := fun j => MaxLeMaxAntitoneTheory.measurableGtPairIdentity hγ e N j
  simp only [MaxLeMaxAntitoneTheory.toNNRealInProof_3]
  exact ((((hr i).add (hr (i + 1))).div_const 2).sub_const e).max measurable_const

theorem pairIdentityEqZero_8 {γ : ℝ → ℝ} {e : ℝ} {r i₀ : ℕ} (hz : ∀ i, i₀ ≤ i → ∀ μ, pairIdentity_3 γ e r i μ = 0) (μ : ℝ) :
    ∀ j, i₀ ≤ j → MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e r j = 0 := by
  intro j hj
  rw [← pairIdentityIdentity, hz j hj μ, NNReal.coe_zero]

theorem measurableConditionToNNReal_4 {γ : ℝ → ℝ} (measurableInProof_42 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, pairIdentity_3 γ e r i μ = 0) : MeasurableCondition n (toNNRealInProof_2 γ e (pairIdentity_3 γ e r)) := by
  rw [toNNRealIdentity_24]
  exact measurableConditionGtToNNReal_4 (C := r / 4 + 1) (fun i => measurableGtToNNReal_2 measurableInProof_42 e r i)
    (fun i μ => MaxLeMaxAntitoneTheory.toNNRealLeAdd (fun j => MaxLeMaxAntitoneTheory.pairIdentityBound (hγ μ) he r j) (hγ μ) he (by positivity) i)
    (fun μ i => MaxLeMaxAntitoneTheory.toNNRealBound_11 (MaxLeMaxAntitoneTheory.antitonePairIdentity he r) i)
    (fun μ i hi => MaxLeMaxAntitoneTheory.toNNRealEqZero_3 he (pairIdentityEqZero_8 hz μ) (by omega))

theorem measurableConditionToNNReal_3 {γ : ℝ → ℝ} (measurableInProof_42 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {r i₀ n : ℕ}
    (hi₀ : i₀ + 1 ≤ n) (hz : ∀ i, i₀ ≤ i → ∀ μ, pairIdentity_3 γ e r i μ = 0) : MeasurableCondition n (toNNRealInProof_3 e (pairIdentity_3 γ e r)) := by
  rw [toNNRealIdentity_19]
  exact measurableConditionGtToNNReal_4 (C := r / 4 + 1) (fun i => measurableGtToNNReal_3 measurableInProof_42 e r i)
    (fun i μ => MaxLeMaxAntitoneTheory.toNNRealLeAdd_2 (fun j => MaxLeMaxAntitoneTheory.pairIdentityBound (hγ μ) he r j) he (by positivity) i)
    (fun μ i => MaxLeMaxAntitoneTheory.toNNRealBound_10 (MaxLeMaxAntitoneTheory.antitonePairIdentity he r) i)
    (fun μ i hi => MaxLeMaxAntitoneTheory.toNNRealEqZero_4 he (pairIdentityEqZero_8 hz μ) (by omega))

theorem measurableConditionPairIdentity {γ : ℝ → ℝ} (measurableInProof_42 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) {e : ℝ} (he : 0 ≤ e) {N m n : ℕ}
    (hm : m ≤ n) (hz : ∀ μ j, m ≤ j → MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e N j = 0) : MeasurableCondition n (pairIdentity_3 γ e N) :=
  measurableConditionGtToNNReal_4 (C := N / 4) (fun i => MaxLeMaxAntitoneTheory.measurableGtPairIdentity measurableInProof_42 e N i)
    (fun i μ => MaxLeMaxAntitoneTheory.pairIdentityBound (hγ μ) he N i)
    (fun μ i => MaxLeMaxAntitoneTheory.antitonePairIdentity he N (Nat.le_succ i)) (fun μ i hi => hz μ i (by omega))

theorem pairIdentityEqZero_5 {γ : ℝ → ℝ} {e : ℝ} (he : 0 ≤ e) {N i₀ : ℕ}
    (hz : ∀ r < N, ∀ i, i₀ ≤ i → ∀ μ, pairIdentity_3 γ e r i μ = 0) : ∀ μ j, i₀ + 1 ≤ j → MaxLeMaxAntitoneTheory.pairIdentity_3 (γ μ) e N j = 0 := by
  intro μ j hj
  cases N with
  | zero => rfl
  | succ r => exact MaxLeMaxAntitoneTheory.pairIdentityEqZero_7 he (pairIdentityEqZero_8 (hz r (by omega)) μ) hj

end ZeroFreeHalfPlane
