import Mathlib
import P.EllipticTranscendence.NonstandardPointCounting.Slice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.B.MemEballZeroIffNnnormTsumLeTheory

open scoped NNReal ENNReal Topology
open Filter UnlikelyIntersections.B

noncomputable section

theorem topDistinct_2 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) : wt ρ α ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem valueNeZero_197 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (hρ : MvPowerSeriesCondition_5 ρ) (α : σ →₀ ℕ) :
    wt ρ α ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hρ i).ne')

theorem valueEqZero_103 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) : wt ρ 0 = 1 := by
  simp [wt]

theorem depInProof_22 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) :
    wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp [wt, pow_add, Finset.prod_mul_distrib]

theorem prodLeProdPowLePowLeftLe {σ : Type} [Fintype σ] (ρ ρ' : σ → ℝ≥0) (h : ∀ i, ρ i ≤ ρ' i) (α : σ →₀ ℕ) :
    wt ρ α ≤ wt ρ' α :=
  Finset.prod_le_prod' fun i _ => pow_le_pow_left' (ENNReal.coe_le_coe.mpr (h i)) _

theorem sumBound_227 {ι : Type} (g : ι → ℂ) :
    (‖∑' i, g i‖₊ : ℝ≥0∞) ≤ ∑' i, (‖g i‖₊ : ℝ≥0∞) := by
  by_cases h : Summable (fun i => ‖g i‖₊)
  · rw [← ENNReal.coe_tsum h]
    exact ENNReal.coe_le_coe.mpr (nnnorm_tsum_le h)
  · have h2 : ∑' i, (‖g i‖₊ : ℝ≥0∞) = ⊤ := by
      by_contra h'
      exact h (ENNReal.tsum_coe_ne_top_iff_summable.mp h')
    rw [h2]
    exact le_top

theorem sumEqHasAntidiagonal {A : Type} [AddCommMonoid A] [Finset.HasAntidiagonal A] (F G : A → ℝ≥0∞) :
    (∑' a, F a) * (∑' b, G b) = ∑' n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, F p.1 * G p.2 := by
  calc (∑' a, F a) * (∑' b, G b) = ∑' a, ∑' b, F a * G b := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun a => ENNReal.tsum_mul_left.symm
    _ = ∑' p : A × A, F p.1 * G p.2 := (ENNReal.tsum_prod (f := fun a b => F a * G b)).symm
    _ = ∑' x : (Σ n : A, Finset.HasAntidiagonal.antidiagonal n), F (x.2 : A × A).1 * G (x.2 : A × A).2 :=
        (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
          (fun p : A × A => F p.1 * G p.2)).symm
    _ = ∑' n, ∑' p : Finset.HasAntidiagonal.antidiagonal n, F (p : A × A).1 * G (p : A × A).2 :=
        ENNReal.tsum_sigma'
          (fun x : (Σ n : A, Finset.HasAntidiagonal.antidiagonal n) => F (x.2 : A × A).1 * G (x.2 : A × A).2)
    _ = _ := tsum_congr fun n =>
        Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal n) (fun p : A × A => F p.1 * G p.2)

theorem unfoldENNReal_3 : UnlikelyIntersections.B.MvPowerSeriesCondition_2 := by
  intro σ _ ρ f g c
  refine ⟨?_, ?_, ?_⟩
  · unfold mvPowerSeriesCoeff_2
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun α => ?_
    rw [← add_mul, map_add]
    gcongr
    rw [← ENNReal.coe_add]
    exact ENNReal.coe_le_coe.mpr (nnnorm_add_le _ _)
  · unfold mvPowerSeriesCoeff_2
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun α => ?_
    rw [MvPowerSeries.coeff_smul, nnnorm_mul, ENNReal.coe_mul, mul_assoc]
  · classical
    unfold mvPowerSeriesCoeff_2
    rw [tsum_eq_single 0]
    · simp [MvPowerSeries.coeff_one, valueEqZero_103]
    · intro α hα
      simp [MvPowerSeries.coeff_one, hα]

theorem unfoldENNReal_2 : UnlikelyIntersections.B.MvPowerSeriesCondition_3 := by
  intro σ _ ρ f g
  classical
  unfold mvPowerSeriesCoeff_2
  rw [sumEqHasAntidiagonal]
  refine ENNReal.tsum_le_tsum fun α => ?_
  rw [MvPowerSeries.coeff_mul]
  calc (‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal α, MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g‖₊ :
          ℝ≥0∞) * wt ρ α
      ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
          (‖MvPowerSeries.coeff p.1 f‖₊ : ℝ≥0∞) * ‖MvPowerSeries.coeff p.2 g‖₊) * wt ρ α := by
        gcongr
        refine le_trans (ENNReal.coe_le_coe.mpr (nnnorm_sum_le _ _)) ?_
        rw [ENNReal.ofNNReal_finsetSum]
        refine Finset.sum_le_sum fun p _ => ?_
        rw [nnnorm_mul, ENNReal.coe_mul]
    _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [← hp, depInProof_22]
        ring

theorem eNNRealTsumLeTsum : UnlikelyIntersections.B.MvPowerSeriesCondition_4 := by
  intro σ _ ρ ρ' h f
  refine ENNReal.tsum_le_tsum fun α => ?_
  gcongr
  exact prodLeProdPowLePowLeftLe ρ ρ' h α

theorem summableMvPowerSeries : UnlikelyIntersections.B.MvPowerSeriesHasSumCondition := by
  intro σ _ ρ hρ F hF
  have hα : ∀ α, Summable (fun k => ‖MvPowerSeries.coeff α (F k)‖₊) := by
    intro α
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    intro htop
    have h1 : ∑' k, (‖MvPowerSeries.coeff α (F k)‖₊ : ℝ≥0∞) * wt ρ α ≤ ∑' k, mvPowerSeriesCoeff_2 ρ (F k) :=
      ENNReal.tsum_le_tsum fun k =>
        ENNReal.le_tsum (f := fun β => (‖MvPowerSeries.coeff β (F k)‖₊ : ℝ≥0∞) * wt ρ β) α
    rw [ENNReal.tsum_mul_right, htop, ENNReal.top_mul (valueNeZero_197 ρ hρ α)] at h1
    exact absurd (lt_of_le_of_lt h1 hF) (lt_irrefl _)
  refine ⟨fun α => ∑' k, MvPowerSeries.coeff α (F k), fun α => ?_, ?_⟩
  · exact (Summable.of_nnnorm (hα α)).hasSum
  · unfold mvPowerSeriesCoeff_2
    calc _ ≤ ∑' α, ∑' k, (‖MvPowerSeries.coeff α (F k)‖₊ : ℝ≥0∞) * wt ρ α := by
          refine ENNReal.tsum_le_tsum fun α => ?_
          rw [ENNReal.tsum_mul_right]
          gcongr
          exact sumBound_227 (fun k => MvPowerSeries.coeff α (F k))
      _ = _ := ENNReal.tsum_comm

theorem normBoundInProof_254 {A : Type} [NormedRing A] (h1 : ‖(1 : A)‖ ≤ 1) (a : A) (n : ℕ) :
    ‖a ^ n‖ ≤ ‖a‖ ^ n := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem prodBound_47 {A : Type} [NormedCommRing A] (h1 : ‖(1 : A)‖ ≤ 1) {ι : Type}
    (s : Finset ι) (a : ι → A) : ‖∏ i ∈ s, a i‖ ≤ ∏ i ∈ s, ‖a i‖ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using h1
  · intro i s hi ih
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

theorem addEqMul_24 {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A) (a b : σ →₀ ℕ) :
    mvPowerSeries_8 x (a + b) = mvPowerSeries_8 x a * mvPowerSeries_8 x b := by
  simp [mvPowerSeries_8, pow_add, Finset.prod_mul_distrib]

theorem normLeToReal {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] (h1 : ‖(1 : A)‖ ≤ 1)
    (ρ : σ → ℝ≥0) (y : σ → A) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (α : σ →₀ ℕ) :
    ‖mvPowerSeries_8 y α‖ ≤ (wt ρ α).toReal := by
  unfold mvPowerSeries_8 wt
  rw [ENNReal.toReal_prod]
  refine le_trans (prodBound_47 h1 _ _)
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_)
  rw [ENNReal.toReal_pow, ENNReal.coe_toReal]
  exact le_trans (normBoundInProof_254 h1 _ _) (pow_le_pow_left₀ (norm_nonneg _) (hy i) _)

theorem idealEqCard {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A]
    (h1 : ‖(1 : A)‖ ≤ 1) (ρ : σ → ℝ≥0) (y : σ → A) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ))
    (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    ‖MvPowerSeries.coeff α f • mvPowerSeries_8 y α‖ ≤
      ((‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α).toReal := by
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm]
  exact le_trans (norm_smul_le _ _)
    (mul_le_mul_of_nonneg_left (normLeToReal h1 ρ y hy α) (norm_nonneg _))

theorem summableGtMvPowerSeries_4 {σ : Type} [Fintype σ] {A : Type} [NormedCommRing A]
    [NormedAlgebra ℂ A] (h1 : ‖(1 : A)‖ ≤ 1) (ρ : σ → ℝ≥0) (y : σ → A)
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (f : MvPowerSeries σ ℂ) (hf : f ∈ mvPowerSeries_11 ρ) :
    Summable (fun α => ‖MvPowerSeries.coeff α f • mvPowerSeries_8 y α‖) := by
  have hf' : mvPowerSeriesCoeff_2 ρ f < ⊤ := hf
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (idealEqCard h1 ρ y hy f)
    (ENNReal.summable_toReal (ne_of_lt hf'))

theorem hfOfNorm : UnlikelyIntersections.B.NormedCommRingNormedAlgebraCondition := by
  intro σ _ A _ _ _ h1 ρ y hy f hf g hg
  classical
  have hf' : mvPowerSeriesCoeff_2 ρ f < ⊤ := hf
  have hnfImpl := summableGtMvPowerSeries_4 h1 ρ y hy f hf
  have hng := summableGtMvPowerSeries_4 h1 ρ y hy g hg
  have hsfImpl := hnfImpl.of_norm
  have hsg := hng.of_norm
  refine ⟨hsfImpl.hasSum, ?_, ?_, ?_, ?_, ?_⟩
  · refine tsum_of_norm_bounded ?_ (idealEqCard h1 ρ y hy f)
    unfold mvPowerSeriesCoeff_2
    rw [ENNReal.tsum_toReal_eq (fun α => ENNReal.mul_ne_top ENNReal.coe_ne_top (topDistinct_2 ρ α))]
    exact (ENNReal.summable_toReal (ne_of_lt hf')).hasSum
  · unfold mvPowerSeriesCoeff
    rw [← hsfImpl.tsum_add hsg]
    exact tsum_congr fun α => by rw [map_add, add_smul]
  · have hfg := summable_mul_of_summable_norm hnfImpl hng
    unfold mvPowerSeriesCoeff
    rw [hsfImpl.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsg hfg]
    refine tsum_congr fun α => ?_
    rw [MvPowerSeries.coeff_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [smul_mul_smul_comm, ← addEqMul_24, hp]
  · unfold mvPowerSeriesCoeff
    rw [tsum_eq_single 0]
    · simp [MvPowerSeries.coeff_one, mvPowerSeries_8]
    · intro α hα
      simp [MvPowerSeries.coeff_one, hα]
  · intro c
    unfold mvPowerSeriesCoeff
    rw [← hsfImpl.tsum_const_smul c]
    exact tsum_congr fun α => by rw [MvPowerSeries.coeff_smul, mul_smul]


def logLeFinrank {σ : Type} (z : Σ n : ℕ, (Fin n → σ)) : σ →₀ ℕ := ∑ k, Finsupp.single (z.2 k) 1

theorem prodIdentity_65 {σ : Type} [Fintype σ] {A : Type} [CommMonoid A] (x : σ → A)
    (z : Σ n : ℕ, (Fin n → σ)) : mvPowerSeries_8 x (logLeFinrank z) = ∏ k, x (z.2 k) := by
  classical
  unfold mvPowerSeries_8 logLeFinrank
  have h : ∀ i, x i ^ (∑ k, Finsupp.single (z.2 k) 1) i =
      ∏ k, x i ^ (Finsupp.single (z.2 k) 1 i) := by
    intro i
    rw [Finsupp.finsetSum_apply, Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_comm]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [Finsupp.single_apply, pow_ite]

theorem powIdentity_785 {σ : Type} [Fintype σ] (s : ℝ≥0) (z : Σ n : ℕ, (Fin n → σ)) :
    wt (fun _ => s) (logLeFinrank z) = (s : ℝ≥0∞) ^ z.1 := by
  have h : wt (fun _ => s) (logLeFinrank z) = mvPowerSeries_8 (fun _ : σ => (s : ℝ≥0∞)) (logLeFinrank z) := rfl
  rw [h, prodIdentity_65, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem appendEqAdd {σ : Type} {n m : ℕ} (u : Fin n → σ) (v : Fin m → σ) :
    logLeFinrank ⟨n + m, Fin.append u v⟩ = logLeFinrank ⟨n, u⟩ + logLeFinrank ⟨m, v⟩ := by
  simp [logLeFinrank, Fin.sum_univ_add]

theorem powIdentity_17 {σ : Type} (α : σ →₀ ℕ) : ∃ z : (Σ n : ℕ, (Fin n → σ)), logLeFinrank z = α := by
  refine Finsupp.induction α ⟨⟨0, Fin.elim0⟩, by simp [logLeFinrank]⟩ ?_
  intro a b f _ _ ih
  obtain ⟨⟨m, v⟩, hvImpl⟩ := ih
  refine ⟨⟨b + m, Fin.append (fun _ : Fin b => a) v⟩, ?_⟩
  rw [appendEqAdd, hvImpl]
  congr 1
  simp [logLeFinrank]

def powIdentity_287 {σ : Type} (α : σ →₀ ℕ) : Σ n : ℕ, (Fin n → σ) := Classical.choose (powIdentity_17 α)

theorem powIdentityIdentity_4 {σ : Type} (α : σ →₀ ℕ) : logLeFinrank (powIdentity_287 α) = α :=
  Classical.choose_spec (powIdentity_17 α)

open Classical in
def powIdentityMvPowerSeries {σ : Type} (f : MvPowerSeries σ ℂ) (z : Σ n : ℕ, (Fin n → σ)) : ℂ :=
  if z = powIdentity_287 (logLeFinrank z) then MvPowerSeries.coeff (logLeFinrank z) f else 0

theorem valueEqZero_1348 {σ : Type} (f : MvPowerSeries σ ℂ) (z : Σ n : ℕ, (Fin n → σ))
    (hz : z ≠ powIdentity_287 (logLeFinrank z)) : powIdentityMvPowerSeries f z = 0 := by
  unfold powIdentityMvPowerSeries
  exact if_neg hz

theorem powIdentityEqMvPowerSeries {σ : Type} (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    powIdentityMvPowerSeries f (powIdentity_287 α) = MvPowerSeries.coeff α f := by
  unfold powIdentityMvPowerSeries
  rw [powIdentityIdentity_4, if_pos rfl]

theorem sumIdentity_660 {σ : Type} {M : Type} [AddCommMonoid M] [TopologicalSpace M]
    (G : (Σ n : ℕ, (Fin n → σ)) → M) (r : (σ →₀ ℕ) → (Σ n : ℕ, (Fin n → σ)))
    (hr : ∀ α, logLeFinrank (r α) = α) (hG : ∀ z, z ≠ r (logLeFinrank z) → G z = 0) (α : σ →₀ ℕ) :
    ∑' b : ↥(logLeFinrank ⁻¹' ({α} : Set (σ →₀ ℕ))), G b = G (r α) := by
  rw [tsum_eq_single (⟨r α, hr α⟩ : ↥(logLeFinrank ⁻¹' ({α} : Set (σ →₀ ℕ))))]
  intro b hb
  apply hG
  intro h
  apply hb
  have hb' : logLeFinrank (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
  apply Subtype.ext
  rw [h, hb']

theorem sumIdentity_562 {σ : Type} (G : (Σ n : ℕ, (Fin n → σ)) → ℝ≥0∞) :
    ∑' z, G z = ∑' α : σ →₀ ℕ, ∑' b : ↥(logLeFinrank ⁻¹' ({α} : Set (σ →₀ ℕ))), G b := by
  calc ∑' z, G z = ∑' y : (Σ α : σ →₀ ℕ, ↥(logLeFinrank ⁻¹' ({α} : Set (σ →₀ ℕ)))),
        G (Equiv.sigmaPreimageEquiv logLeFinrank y) := ((Equiv.sigmaPreimageEquiv logLeFinrank).tsum_eq G).symm
    _ = _ := ENNReal.tsum_sigma' _

theorem sumIffSummable {ι : Type} (g : ι → ℂ) (s : ℝ≥0) (d : ι → ℕ) :
    ∑' i, (‖g i‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ d i ≠ ⊤ ↔ Summable (fun i => ‖g i‖ * (s : ℝ) ^ d i) := by
  have h1 : (fun i => (‖g i‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ d i) =
      fun i => ((‖g i‖₊ * s ^ d i : ℝ≥0) : ℝ≥0∞) := by
    funext i
    simp
  have h2 : (fun i => ‖g i‖ * (s : ℝ) ^ d i) = fun i => ((‖g i‖₊ * s ^ d i : ℝ≥0) : ℝ) := by
    funext i
    simp
  rw [h1, h2, ENNReal.tsum_coe_ne_top_iff_summable, NNReal.summable_coe]

theorem differentialEqAevalAeval {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (s : ℝ≥0)
    (hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1))
    (x : σ → ℂ) (hx : ∀ i, ‖x i‖ ≤ (s : ℝ)) :
    ∑' α : σ →₀ ℕ, (∑' b : ↥(logLeFinrank ⁻¹' ({α} : Set (σ →₀ ℕ))), c b) • mvPowerSeries_8 x α
      = ∑' n : ℕ, ∑ w : Fin n → σ, c ⟨n, w⟩ * ∏ k, x (w k) := by
  have hF : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => c z * ∏ k, x (z.2 k)) := by
    refine Summable.of_norm_bounded hc fun z => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∏ k, ‖x (z.2 k)‖ ≤ ∏ _k : Fin z.1, (s : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => hx _
      _ = (s : ℝ) ^ z.1 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1 : ∑' α : σ →₀ ℕ, (∑' b : ↥(logLeFinrank ⁻¹' ({α} : Set (σ →₀ ℕ))), c b) • mvPowerSeries_8 x α
      = ∑' α : σ →₀ ℕ, ∑' b : ↥(logLeFinrank ⁻¹' ({α} : Set (σ →₀ ℕ))),
          c b * ∏ k, x ((b : Σ n : ℕ, (Fin n → σ)).2 k) := by
    refine tsum_congr fun α => ?_
    rw [smul_eq_mul, ← tsum_mul_right]
    refine tsum_congr fun b => ?_
    have hb : logLeFinrank (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
    rw [← prodIdentity_65 x (b : Σ n : ℕ, (Fin n → σ)), hb]
  rw [h1]
  calc _ = ∑' z : (Σ n : ℕ, (Fin n → σ)), c z * ∏ k, x (z.2 k) :=
        (hF.hasSum.tsum_fiberwise logLeFinrank).tsum_eq
    _ = _ := by
        rw [hF.tsum_sigma]
        exact tsum_congr fun n => tsum_fintype _

theorem powerSeriesExpand {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ) (x : σ → ℂ) :
    q (fun _ => x) = ∑ w : Fin n → σ, q (fun k => Pi.single (w k) 1) * ∏ k, x (w k) := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : σ → ℂ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_comm]

def continuousMultilinearMap {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => σ → ℂ) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
    (fun k => ContinuousLinearMap.proj (w k))

theorem matrixEqAdd_20 {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) (m : Fin n → σ → ℂ) :
    continuousMultilinearMap w m = ∏ k, m k (w k) := by
  simp [continuousMultilinearMap, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply]

theorem normLeOneInProof_45 {σ : Type} [Fintype σ] {n : ℕ} (w : Fin n → σ) : ‖continuousMultilinearMap w‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun m => ?_
  rw [matrixEqAdd_20, norm_prod, one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => norm_le_pi_norm (m k) (w k)

def formalMultilinearSeries {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) :
    FormalMultilinearSeries ℂ (σ → ℂ) ℂ :=
  fun n => ∑ w : Fin n → σ, c ⟨n, w⟩ • continuousMultilinearMap w

theorem continuousMultilinearMapGt {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (n : ℕ)
    (x : σ → ℂ) : formalMultilinearSeries c n (fun _ => x) = ∑ w : Fin n → σ, c ⟨n, w⟩ * ∏ k, x (w k) := by
  simp [formalMultilinearSeries, matrixEqAdd_20]

theorem unfoldLeTransLe_5 {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (n : ℕ) :
    ‖formalMultilinearSeries c n‖ ≤ ∑ w : Fin n → σ, ‖c ⟨n, w⟩‖ := by
  unfold formalMultilinearSeries
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun w _ => ?_)
  refine le_trans (norm_smul_le _ _) ?_
  simpa using mul_le_mul_of_nonneg_left (normLeOneInProof_45 w) (norm_nonneg (c ⟨n, w⟩))

theorem radiusBound {σ : Type} [Fintype σ] (c : (Σ n : ℕ, (Fin n → σ)) → ℂ) (s : ℝ≥0)
    (hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1)) :
    (s : ℝ≥0∞) ≤ (formalMultilinearSeries c).radius := by
  refine (formalMultilinearSeries c).le_radius_of_summable ?_
  have h2 : Summable (fun n : ℕ => ∑ w : Fin n → σ, ‖c ⟨n, w⟩‖ * (s : ℝ) ^ n) :=
    hc.sigma.congr fun n => tsum_fintype _
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _)) (fun n => ?_) h2
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (unfoldLeTransLe_5 c n) (pow_nonneg (NNReal.coe_nonneg s) _)

theorem singleLeNorm {σ : Type} [Fintype σ] [DecidableEq σ]
    (p : FormalMultilinearSeries ℂ (σ → ℂ) ℂ) (z : Σ n : ℕ, (Fin n → σ)) :
    ‖p z.1 (fun k => Pi.single (z.2 k) 1)‖ ≤ ‖p z.1‖ := by
  refine le_trans ((p z.1).le_opNorm _) ?_
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => ?_) (norm_nonneg _)) (mul_one _)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  by_cases h : j = z.2 k <;> simp [h]

theorem algebraicClosureLePow {r : ℝ≥0∞} (hr : 0 < r) (N : ℕ) :
    ∃ s : ℝ≥0, 0 < s ∧ (s : ℝ≥0∞) < r ∧ (((N : ℝ≥0) * s : ℝ≥0) : ℝ≥0∞) < r := by
  have hpos : 0 < r / ((N : ℝ≥0∞) + 1) := ENNReal.div_pos_iff.mpr ⟨hr.ne', by simp⟩
  obtain ⟨s, hs0, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  have hs' : (s : ℝ≥0∞) * ((N : ℝ≥0∞) + 1) < r := by
    rwa [ENNReal.lt_div_iff_mul_lt (by simp) (by simp)] at hs
  refine ⟨s, by exact_mod_cast hs0, lt_of_le_of_lt ?_ hs', lt_of_le_of_lt ?_ hs'⟩
  · exact le_mul_of_one_le_right zero_le le_add_self
  · push_cast
    rw [mul_comm]
    gcongr
    exact le_self_add

theorem rPosCard : UnlikelyIntersections.B.AnalyticAtCondition_6 := by
  intro σ _ Φ
  classical
  constructor
  · rintro ⟨p, r, hp⟩
    obtain ⟨s, hs0, hsr, hNsImpl⟩ := algebraicClosureLePow hp.r_pos (Fintype.card σ)
    let c : (Σ n : ℕ, (Fin n → σ)) → ℂ := fun z => p z.1 (fun k => Pi.single (z.2 k) 1)
    have hSummableNormMulPowIdentity := p.summable_norm_mul_pow (lt_of_lt_of_le hNsImpl hp.r_le)
    have hP : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖p z.1‖ * (s : ℝ) ^ z.1) := by
      refine (summable_sigma_of_nonneg
        (fun z => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _))).2
        ⟨fun n => Summable.of_finite, ?_⟩
      refine hSummableNormMulPowIdentity.congr fun n => ?_
      rw [tsum_fintype]
      show ‖p n‖ * (((Fintype.card σ : ℝ≥0) * s : ℝ≥0) : ℝ) ^ n =
        ∑ _w : Fin n → σ, ‖p n‖ * (s : ℝ) ^ n
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖c z‖ * (s : ℝ) ^ z.1) :=
      Summable.of_nonneg_of_le
        (fun z => mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg s) _))
        (fun z => mul_le_mul_of_nonneg_right (singleLeNorm p z)
          (pow_nonneg (NNReal.coe_nonneg s) _)) hP
    refine ⟨fun α => ∑' b : ↥(logLeFinrank ⁻¹' ({α} : Set (σ →₀ ℕ))), c b,
      ⟨fun _ => s, fun _ => hs0, ?_⟩, ?_⟩
    · refine lt_of_le_of_lt ?_
        (lt_top_iff_ne_top.2 ((sumIffSummable c s (fun z => z.1)).2 hc))
      rw [sumIdentity_562]
      unfold mvPowerSeriesCoeff_2
      refine ENNReal.tsum_le_tsum fun α => ?_
      calc (‖MvPowerSeries.coeff α
              (fun α => ∑' b : ↥(logLeFinrank ⁻¹' ({α} : Set (σ →₀ ℕ))), c b : MvPowerSeries σ ℂ)‖₊ :
              ℝ≥0∞) * wt (fun _ => s) α
          ≤ (∑' b : ↥(logLeFinrank ⁻¹' ({α} : Set (σ →₀ ℕ))), (‖c b‖₊ : ℝ≥0∞)) * wt (fun _ => s) α := by
            gcongr
            exact sumBound_227 (fun b : ↥(logLeFinrank ⁻¹' ({α} : Set (σ →₀ ℕ))) => c b)
        _ = _ := by
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun b => ?_
            have hb : logLeFinrank (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
            have h2 := powIdentity_785 (σ := σ) s (b : Σ n : ℕ, (Fin n → σ))
            rw [hb] at h2
            rw [h2]
    · filter_upwards [Metric.ball_mem_nhds (0 : σ → ℂ) (NNReal.coe_pos.2 hs0)] with x hx
      have hx' : ‖x‖ < (s : ℝ) := mem_ball_zero_iff.mp hx
      have hxi : ∀ i, ‖x i‖ ≤ (s : ℝ) := fun i => le_trans (norm_le_pi_norm x i) hx'.le
      have hxn : (‖x‖₊ : ℝ≥0∞) < r := by
        refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hsr
        rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact hx'.le
      have hxr := (mem_eball_zero_iff (a := x) (r := r)).2 hxn
      have h := (hp.hasSum hxr).tsum_eq
      rw [zero_add] at h
      rw [← h]
      symm
      refine (differentialEqAevalAeval c s hc x hxi).trans ?_
      exact tsum_congr fun n => (powerSeriesExpand (p n) x).symm
  · rintro ⟨f, ⟨ρ, hρ, hfin⟩, hΦ⟩
    obtain ⟨s, hs0, hSStrictBound_2⟩ : ∃ s : ℝ≥0, 0 < s ∧ ∀ i, s ≤ ρ i := by
      rcases isEmpty_or_nonempty σ with hσ | hσ
      · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
      · exact ⟨Finset.univ.inf' Finset.univ_nonempty ρ,
          (Finset.lt_inf'_iff _).2 fun i _ => hρ i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    have hE : ∑' z, (‖powIdentityMvPowerSeries f z‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ z.1 ≤ mvPowerSeriesCoeff_2 ρ f := by
      rw [sumIdentity_562]
      unfold mvPowerSeriesCoeff_2
      refine ENNReal.tsum_le_tsum fun α => ?_
      calc ∑' b : ↥(logLeFinrank ⁻¹' ({α} : Set (σ →₀ ℕ))),
            (‖powIdentityMvPowerSeries f b‖₊ : ℝ≥0∞) * (s : ℝ≥0∞) ^ (b : Σ n : ℕ, (Fin n → σ)).1
          = ∑' b : ↥(logLeFinrank ⁻¹' ({α} : Set (σ →₀ ℕ))),
              (‖powIdentityMvPowerSeries f b‖₊ : ℝ≥0∞) * wt (fun _ => s) α := by
            refine tsum_congr fun b => ?_
            have hb : logLeFinrank (b : Σ n : ℕ, (Fin n → σ)) = α := b.2
            have h2 := powIdentity_785 (σ := σ) s (b : Σ n : ℕ, (Fin n → σ))
            rw [hb] at h2
            rw [h2]
        _ = (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt (fun _ => s) α := by
            rw [ENNReal.tsum_mul_right,
              sumIdentity_660 (fun z => (‖powIdentityMvPowerSeries f z‖₊ : ℝ≥0∞)) powIdentity_287 powIdentityIdentity_4
                (fun z hz => by simp [valueEqZero_1348 f z hz]) α]
            simp only [powIdentityEqMvPowerSeries]
        _ ≤ _ := by
            gcongr
            exact prodLeProdPowLePowLeftLe _ _ hSStrictBound_2 α
    have hc : Summable (fun z : (Σ n : ℕ, (Fin n → σ)) => ‖powIdentityMvPowerSeries f z‖ * (s : ℝ) ^ z.1) :=
      (sumIffSummable (powIdentityMvPowerSeries f) s (fun z => z.1)).1 (ne_top_of_le_ne_top hfin.ne hE)
    have hpos : 0 < (formalMultilinearSeries (powIdentityMvPowerSeries f)).radius :=
      lt_of_lt_of_le (ENNReal.coe_pos.2 hs0) (radiusBound (powIdentityMvPowerSeries f) s hc)
    have han := ((formalMultilinearSeries (powIdentityMvPowerSeries f)).hasFPowerSeriesOnBall hpos).analyticAt
    refine han.congr ?_
    refine EventuallyEq.trans ?_ hΦ.symm
    filter_upwards [Metric.ball_mem_nhds (0 : σ → ℂ) (NNReal.coe_pos.2 hs0)] with x hx
    have hxi : ∀ i, ‖x i‖ ≤ (s : ℝ) := fun i =>
      le_trans (norm_le_pi_norm x i) (mem_ball_zero_iff.mp hx).le
    symm
    have hcoefImpl : ∀ α, MvPowerSeries.coeff α f =
        ∑' b : ↥(logLeFinrank ⁻¹' ({α} : Set (σ →₀ ℕ))), powIdentityMvPowerSeries f b := fun α => by
      rw [sumIdentity_660 (powIdentityMvPowerSeries f) powIdentity_287 powIdentityIdentity_4 (valueEqZero_1348 f) α, powIdentityEqMvPowerSeries]
    calc ev f x = ∑' α : σ →₀ ℕ,
          (∑' b : ↥(logLeFinrank ⁻¹' ({α} : Set (σ →₀ ℕ))), powIdentityMvPowerSeries f b) • mvPowerSeries_8 x α := by
          unfold ev mvPowerSeriesCoeff
          exact tsum_congr fun α => by rw [hcoefImpl α]
      _ = _ := differentialEqAevalAeval (powIdentityMvPowerSeries f) s hc x hxi
      _ = (formalMultilinearSeries (powIdentityMvPowerSeries f)).sum x := tsum_congr fun n => (continuousMultilinearMapGt (powIdentityMvPowerSeries f) n x).symm

def toFunFinsupp : ℕ ≃ (Unit →₀ ℕ) where
  toFun n := Finsupp.single () n
  invFun α := α ()
  left_inv n := by simp
  right_inv α := Finsupp.ext fun u => by
    cases u
    simp

theorem mvPowerSeriesIdentity_36 (f : MvPowerSeries Unit ℂ) (t : ℂ) :
    ev f (fun _ => t) = ∑' n : ℕ, MvPowerSeries.coeff (Finsupp.single () n) f * t ^ n := by
  unfold ev mvPowerSeriesCoeff
  rw [← toFunFinsupp.tsum_eq]
  refine tsum_congr fun n => ?_
  show MvPowerSeries.coeff (Finsupp.single () n) f • mvPowerSeries_8 (fun _ => t) (Finsupp.single () n) = _
  simp [mvPowerSeries_8]

theorem hasFPowerSeriesAtGtFormal (f : MvPowerSeries Unit ℂ) (hf : f ∈ mvPowerSeries_15 Unit) :
    HasFPowerSeriesAt (fun t : ℂ => ev f (fun _ => t))
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)) 0 := by
  obtain ⟨ρ, hρ, hfin⟩ := hf
  have hsum : Summable (fun n : ℕ =>
      ‖MvPowerSeries.coeff (Finsupp.single () n) f‖ * ((ρ ()) : ℝ) ^ n) := by
    refine (sumIffSummable (fun n : ℕ => MvPowerSeries.coeff (Finsupp.single () n) f) (ρ ())
      (fun n => n)).mp ?_
    refine ne_of_eq_of_ne ?_ hfin.ne
    unfold mvPowerSeriesCoeff_2
    rw [← toFunFinsupp.tsum_eq]
    refine tsum_congr fun n => ?_
    show _ = (‖MvPowerSeries.coeff (Finsupp.single () n) f‖₊ : ℝ≥0∞) * wt ρ (Finsupp.single () n)
    simp [wt]
  have hradImpl : ((ρ ()) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ
      (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).radius := by
    refine FormalMultilinearSeries.le_radius_of_summable _ ?_
    simpa [FormalMultilinearSeries.ofScalars_norm] using hsum
  have hpos : 0 < (FormalMultilinearSeries.ofScalars ℂ
      (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.2 (hρ ())) hradImpl
  have h := ((FormalMultilinearSeries.ofScalars ℂ
    (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).hasFPowerSeriesOnBall
      hpos).hasFPowerSeriesAt
  refine h.congr (Eventually.of_forall fun t => ?_)
  show (FormalMultilinearSeries.ofScalars ℂ
    (fun n => MvPowerSeries.coeff (Finsupp.single () n) f)).sum t = ev f (fun _ => t)
  rw [mvPowerSeriesIdentity_36]
  unfold FormalMultilinearSeries.sum
  refine tsum_congr fun n => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

theorem tendstoHcont : UnlikelyIntersections.B.MvPowerSeriesCondition_6 := by
  intro f hf g hg hfg
  have hL : Tendsto (fun t : ℂ => (fun _ : Unit => t)) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℂ => (fun _ : Unit => t)) :=
      continuous_pi fun _ => continuous_id
    exact hcont.tendsto 0
  have h1 := hasFPowerSeriesAtGtFormal f hf
  have h2 := hasFPowerSeriesAtGtFormal g hg
  have h1Impl := h1.congr (hfg.comp_tendsto hL)
  have heq := h1Impl.eq_formalMultilinearSeries h2
  refine MvPowerSeries.ext fun α => ?_
  have hα : α = Finsupp.single () (α ()) := Finsupp.ext fun u => by
    cases u
    simp
  have h3 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p (α ()) (fun _ => 1)) heq
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at h3
  rw [hα]
  exact h3

end

end UnlikelyIntersections.B.MemEballZeroIffNnnormTsumLeTheory
