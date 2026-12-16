import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound
import P.MilnorWoodMethod.VolumePositivity.Arithmetic2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space detIdentity)
open CardFinsuppAntidiagNatEqTheory

private theorem evalConditionGtMul {n : ℕ} {X : Type} (U : SpaceMvPolynomialIsCoveringMapOnData X n) {f g : X → ℂ} {ξ : Space n} {N : ℕ}
    (hf : U.EvalCondition f ξ N) (B : Space n → ℝ) (hB : ContinuousAt B ξ) (hg : ∀ y ∈ U.Ω, ‖g y‖ ≤ B (U.p y)) :
    U.EvalCondition (fun y => f y * g y) ξ N := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C * (|B ξ| + 1), ?_⟩
  have hB' : ∀ᶠ ζ in 𝓝 ξ, B ζ < |B ξ| + 1 :=
    hB.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self _) (lt_add_one _)))
  filter_upwards [hC, hB'] with ζ hζ hPowIdentity_169 y hy
  have h1 := hζ y hy
  have h2 : ‖g y‖ ≤ |B ξ| + 1 := by
    have := hg y hy.1
    rw [show U.p y = ζ from hy.2] at this
    linarith
  rw [norm_mul]
  calc ‖f y‖ * ‖g y‖ ≤ ‖f y‖ * (|B ξ| + 1) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ C * ‖ζ - ξ‖ ^ N * (|B ξ| + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = C * (|B ξ| + 1) * ‖ζ - ξ‖ ^ N := by ring

private theorem evalConditionGtSum {n : ℕ} {X : Type} (U : SpaceMvPolynomialIsCoveringMapOnData X n) {κ : Type} (t : Finset κ) (f : κ → X → ℂ)
    {ξ : Space n} {N : ℕ} (hf : ∀ i ∈ t, U.EvalCondition (f i) ξ N) :
    U.EvalCondition (fun y => ∑ i ∈ t, f i y) ξ N := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, Filter.Eventually.of_forall fun ζ y _ => by simp⟩
  | insert a t ha ih =>
    obtain ⟨C, hC⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨D, hD⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with ζ hζ hζ' y hy
    rw [Finset.sum_insert ha]
    calc ‖f a y + ∑ i ∈ t, f i y‖ ≤ ‖f a y‖ + ‖∑ i ∈ t, f i y‖ := norm_add_le _ _
      _ ≤ C * ‖ζ - ξ‖ ^ N + D * ‖ζ - ξ‖ ^ N := add_le_add (hζ y hy) (hζ' y hy)
      _ = (C + D) * ‖ζ - ξ‖ ^ N := by ring

private theorem valueEqZero_1308 {n : ℕ} {X : Type} [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) {ι : Type} [Fintype ι]
    [DecidableEq ι] (O : Set (Space n)) (σ : ι → Space n → X) (hσ : ∀ b, U.IsOpenDifferentiableOnCondition O (σ b)) (ξ : Space n)
    (hξ : ξ ∈ O) (N : ℕ) (s : X → ℂ) (hs : U.OpensDifferentiableAtToMulData s) (hs0 : ∀ b, s (σ b ξ) ≠ 0) (e : ι → X → ℂ)
    (he : ∀ a, U.OpensDifferentiableAtToMulData (e a)) (he0 : ∀ a b, e a (σ b ξ) = if a = b then 1 else 0) (g : ι → univImage_6 n N → ℂ)
    (hvImpl : U.EvalCondition (fun y => s y * ∑ a, e a y * ∑ α, g a α * arithmeticInProof_138 α.1 (U.p y - ξ)) ξ N) :
    ∀ a α, g a α = 0 := by
  intro a α
  classical
  let c : ι → (Fin n →₀ ℕ) → ℂ := fun a β => if h : β ∈ univImage_6 n N then g a ⟨β, h⟩ else 0
  have hsum : ∀ a z, ∑ β ∈ univImage_6 n N, c a β * arithmeticInProof_138 β z = ∑ β, g a β * arithmeticInProof_138 β.1 z := by
    intro a z
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp [c, β.2]
  suffices h : ∀ a, ∀ β ∈ univImage_6 n N, c a β = 0 by
    have := h a α.1 α.2
    simpa [c, α.2] using this
  intro a
  refine valueEqZero_803 (c a) fun v => ?_
  rw [hsum]
  obtain ⟨C, hC⟩ := hvImpl
  let ℓ : ℂ → Space n := fun t => ξ + t • v
  have hContinuousEqContinuousConst : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have hValueNonneg_25 : ℓ 0 = ξ := by simp [ℓ]
  have hTendstoIdentity_10 : Tendsto ℓ (𝓝 0) (𝓝 ξ) := hValueNonneg_25 ▸ hContinuousEqContinuousConst.tendsto 0
  have hO : ∀ᶠ t in 𝓝 (0 : ℂ), ℓ t ∈ O := hTendstoIdentity_10 (((hσ a).1).mem_nhds hξ)
  let q : ι → Polynomial ℂ := fun a =>
    ∑ β, Polynomial.C (g a β * arithmeticInProof_138 β.1 v) * Polynomial.X ^ (∑ i, β.1 i)
  have hqe : ∀ a t, (q a).eval t = ∑ β, g a β * arithmeticInProof_138 β.1 (t • v) := by
    intro a t
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, sumIdentity_437]
    exact Finset.sum_congr rfl fun β _ => by ring
  have hcont : ∀ (f : X → ℂ), U.OpensDifferentiableAtToMulData f → ∀ b, ContinuousAt (fun t => f (σ b (ℓ t))) 0 := by
    intro f hf b
    have h1 : ContinuousAt (f ∘ σ b) ξ :=
      ((hf O (σ b) (hσ b)).continuousOn).continuousAt (((hσ b).1).mem_nhds hξ)
    exact h1.comp_of_eq hContinuousEqContinuousConst.continuousAt hValueNonneg_25
  have key := valueEqZero_525 N q ?_ (fun b t => s (σ b (ℓ t))) (fun a b t => e a (σ b (ℓ t)))
    (fun b => hcont s hs b) (fun b => by simpa [hValueNonneg_25] using hs0 b) (fun a b => hcont (e a) (he a) b)
    (fun a b => by simpa [hValueNonneg_25] using he0 a b) ?_ a
  · have := congrArg (Polynomial.eval 1) key
    rw [hqe] at this
    simpa using this
  · intro a d hd
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun β _ => ?_
    have := (univImageIffSum β.1).1 β.2
    simp [show d ≠ ∑ i, (β : Fin n →₀ ℕ) i by omega]
  · intro b
    refine ⟨C * ‖v‖ ^ N, ?_⟩
    filter_upwards [hTendstoIdentity_10.eventually hC, hO] with t ht hOMembership_3
    have hmem : σ b (ℓ t) ∈ U.detLogIff (ℓ t) := ⟨((hσ b).2.2 _ hOMembership_3).1, ((hσ b).2.2 _ hOMembership_3).2⟩
    have hp : U.p (σ b (ℓ t)) - ξ = t • v := by
      rw [((hσ b).2.2 _ hOMembership_3).2]; simp [ℓ]
    have := ht _ hmem
    simp only [hp] at this
    have hlt : ℓ t - ξ = t • v := by simp [ℓ]
    rw [hlt, norm_smul, mul_pow] at this
    simp only [hqe]
    linarith

private theorem linearIndependentGtMul {n : ℕ} {X : Type} [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) {r : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] (N : ℕ) (ξ : Fin r → Space n) (O : Fin r → Set (Space n))
    (σ : Fin r → ι → Space n → X) (hσ : ∀ j b, U.IsOpenDifferentiableOnCondition (O j) (σ j b)) (hξ : ∀ j, ξ j ∈ O j)
    (s : Fin r → X → ℂ) (hs : ∀ j, U.OpensDifferentiableAtToMulData (s j)) (hs0 : ∀ j b, s j (σ j b (ξ j)) ≠ 0)
    (hsvImpl : ∀ i j, i < j → U.EvalCondition (s j) (ξ i) N) (e : Fin r → ι → X → ℂ) (he : ∀ j a, U.OpensDifferentiableAtToMulData (e j a))
    (he0 : ∀ j a b, e j a (σ j b (ξ j)) = if a = b then 1 else 0) (B : Fin r → ι → Space n → ℝ)
    (hB : ∀ j a, Continuous (B j a)) (heB : ∀ j a, ∀ y ∈ U.Ω, ‖e j a y‖ ≤ B j a (U.p y)) :
    LinearIndependent ℂ (fun x : Fin r × ι × univImage_6 n N =>
      fun y => s x.1 y * e x.1 x.2.1 y * arithmeticInProof_138 x.2.2.1 (U.p y - ξ x.1)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set F : Fin r × ι × univImage_6 n N → X → ℂ :=
    fun x y => s x.1 y * e x.1 x.2.1 y * arithmeticInProof_138 x.2.2.1 (U.p y - ξ x.1) with hF
  have hg' : ∀ y, ∑ x, g x * F x y = 0 := by
    intro y
    have := congrFun hg y
    simpa [Finset.sum_apply] using this
  suffices h : ∀ j : Fin r, ∀ a α, g (j, a, α) = 0 by
    intro x; exact h x.1 x.2.1 x.2.2
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  have hsplit : ∀ y, (∑ x, if x.1 = j then g x * F x y else 0) =
      -∑ x, if j < x.1 then g x * F x y else 0 := by
    intro y
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (hg' y)
    rcases lt_trichotomy x.1 j with h | h | h
    · have : g x = 0 := ih x.1 h x.2.1 x.2.2
      simp [this]
    · simp [h]
    · simp [h, h.ne']
  have hH : U.EvalCondition (fun y => ∑ x, if j < x.1 then g x * F x y else 0) (ξ j) N := by
    refine evalConditionGtSum U _ _ fun x _ => ?_
    by_cases h : j < x.1
    · simp only [h, ↓reduceIte]
      have h1 := evalConditionGtMul U (hsvImpl j x.1 h)
        (fun ζ => ‖g x‖ * B x.1 x.2.1 ζ * ‖arithmeticInProof_138 x.2.2.1 (ζ - ξ x.1)‖) (by
          refine Continuous.continuousAt ?_
          refine (continuous_const.mul (hB _ _)).mul (continuous_norm.comp ?_)
          unfold arithmeticInProof_138
          fun_prop)
        (g := fun y => g x * e x.1 x.2.1 y * arithmeticInProof_138 x.2.2.1 (U.p y - ξ x.1)) (by
          intro y hy
          rw [norm_mul, norm_mul]
          gcongr
          exact heB _ _ y hy)
      refine (congrArg (fun f => U.EvalCondition f (ξ j) N) ?_).mp h1
      funext y; simp only [hF]; ring
    · simp only [h, ↓reduceIte]
      exact ⟨0, Filter.Eventually.of_forall fun ζ y _ => by simp⟩
  have hG : U.EvalCondition (fun y => s j y * ∑ a, e j a y * ∑ α, g (j, a, α) * arithmeticInProof_138 α.1 (U.p y - ξ j))
      (ξ j) N := by
    obtain ⟨C, hC⟩ := hH
    refine ⟨C, ?_⟩
    filter_upwards [hC] with ζ hζ y hy
    have h1 := hζ y hy
    rw [← norm_neg, ← hsplit y] at h1
    convert h1 using 2
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp only [↓reduceIte, Fintype.sum_prod_type, hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => by ring
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  exact valueEqZero_1308 U (O j) (σ j) (hσ j) (ξ j) (hξ j) N (s j) (hs j) (hs0 j) (e j) (he j) (he0 j)
    (fun a α => g (j, a, α)) hG

private theorem valueNonneg_56 {n : ℕ} {X : Type} (U : SpaceMvPolynomialIsCoveringMapOnData X n) (x : X) : 0 ≤ U.α x := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.α
  apply Real.log_nonneg
  have : 0 ≤ detIdentity (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private theorem ltOfLeOfLtUnfoldSubset_2 {n : ℕ} {X : Type} [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) {ψ₁ ψ₂ : X → ℝ}
    (h : ∀ x ∈ U.Ω, ψ₁ x ≤ ψ₂ x) : U.countableLeIntermediateField ψ₁ ⊆ U.countableLeIntermediateField ψ₂ := by
  intro f hf
  obtain ⟨hf, hz, hm⟩ := hf
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  simp only []
  gcongr
  exact h x.1 x.2.1

private theorem cLeIntegralIdentity {n : ℕ} {X : Type} [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (hl : ModelCondition)
    (hU : U.MvPolynomialEvalCondition) (φ : X → ℝ) (hφ : U.ContinuousOnClosedBallCondition φ) (c : ℝ) (k b : ℕ) (hk : 0 < k)
    (hdim : ∀ m : ℕ, 0 < m → c * ((m * k : ℕ) : ℝ) ^ (n + 1) ≤
      (n + 1).factorial * dim (U.isBoundedAtImInftyGtModularForm (((m * k : ℕ) : ℝ) • φ + (b : ℝ) • U.α))) :
    c ≤ U.integralIdentity φ := by
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.detIdentityZeroLeOne (n + 1) X U hU
  have hfd := (hl.sliceInProof (n + 1) X U hU).2
  have hSubmoduleIdentity_36 : U.ContinuousOnClosedBallCondition U.α := Submodule.subset_span hα
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  unfold SpaceMvPolynomialIsCoveringMapOnData.integralIdentity
  refine le_ciInf fun ε => ?_
  have hε : (0 : ℝ) < ε := ε.2
  have hψ : U.ContinuousOnClosedBallCondition (φ + (ε : ℝ) • U.α) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hSubmoduleIdentity_36)
  obtain ⟨-, -, -, -, C, hC⟩ := hfd _ hψ
  apply Filter.le_limsup_of_frequently_le
  · rw [Filter.frequently_atTop]
    intro a
    set m : ℕ := ⌈max a ((b + n + 2) / (ε : ℝ))⌉₊ + 1 with hMEqAdd
    have hm0 : 0 < m := by omega
    have hmax : max a ((b + n + 2) / (ε : ℝ)) ≤ m := by
      rw [hMEqAdd]; push_cast
      linarith [Nat.le_ceil (max a ((b + n + 2) / (ε : ℝ)))]
    set s : ℝ := ((m * k : ℕ) : ℝ) with hsdef
    have hms : (m : ℝ) ≤ s := by
      rw [hsdef]; push_cast
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hs0 : 0 < s := lt_of_lt_of_le (by exact_mod_cast hm0) hms
    have hPolynomialIdentity_3 : (b + n + 2 : ℝ) ≤ s * ε := by
      have h1 : (b + n + 2) / (ε : ℝ) ≤ s := le_trans (le_trans (le_max_right _ _) hmax) hms
      rwa [div_le_iff₀ hε] at h1
    refine ⟨s, le_trans (le_trans (le_max_left _ _) hmax) hms, ?_⟩
    have finsuppSingle_54 : U.ContinuousOnClosedBallCondition (s • φ + (b : ℝ) • U.α) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hSubmoduleIdentity_36)
    have hsub := (hfd _ finsuppSingle_54).2.2.2.1
    have hincl : U.isBoundedAtImInftyGtModularForm (s • φ + (b : ℝ) • U.α) ⊆ U.countableLeIntermediateField (s • (φ + (ε : ℝ) • U.α)) := by
      refine hsub.trans (ltOfLeOfLtUnfoldSubset_2 U fun x _ => ?_)
      have := valueNonneg_56 U x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      nlinarith
    have hfin := (hfd _ (Submodule.smul_mem _ s hψ)).1
    have hdle : dim (U.isBoundedAtImInftyGtModularForm (s • φ + (b : ℝ) • U.α)) ≤ dim (U.countableLeIntermediateField (s • (φ + (ε : ℝ) • U.α))) :=
      Submodule.finrank_mono (Submodule.span_mono hincl)
    have h1 := hdim m hm0
    rw [le_div_iff₀ (pow_pos hs0 _)]
    calc c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.isBoundedAtImInftyGtModularForm (s • φ + (b : ℝ) • U.α)) := h1
      _ ≤ _ := by
        gcongr
  · refine Filter.isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s ^ (n + 1) := pow_pos (by linarith) _
    rw [div_le_iff₀ hs0]
    have := hC s hs
    have hf : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc ((n + 1).factorial : ℝ) * dim (U.countableLeIntermediateField (s • (φ + (ε : ℝ) • U.α)))
        ≤ (n + 1).factorial * (C * s ^ (n + 1)) := mul_le_mul_of_nonneg_left this hf
      _ = _ := by ring

private theorem cardLeDim {n : ℕ} {X : Type} [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (hl : ModelCondition) (hU : U.MvPolynomialEvalCondition)
    {ψ : X → ℝ} (hψ : U.ContinuousOnClosedBallCondition ψ) {κ : Type} [Fintype κ] (F : κ → X → ℂ) (hF : LinearIndependent ℂ F)
    (hmem : ∀ x, F x ∈ U.isBoundedAtImInftyGtModularForm ψ) : Fintype.card κ ≤ dim (U.isBoundedAtImInftyGtModularForm ψ) := by
  have := ((hl.sliceInProof n X U hU).2 ψ hψ).2.1
  let G : κ → Submodule.span ℂ (U.isBoundedAtImInftyGtModularForm ψ) := fun x => ⟨F x, Submodule.subset_span (hmem x)⟩
  have hG : LinearIndependent ℂ G := LinearIndependent.of_comp (Submodule.span ℂ (U.isBoundedAtImInftyGtModularForm ψ)).subtype hF
  exact hG.fintype_card_le_finrank

private theorem detIdentityNonneg_3 {d : ℕ} (z : Space d) : 0 ≤ detIdentity z := by
  unfold detIdentity; positivity

private theorem normLeDetIdentity_13 {d N : ℕ} (α : Fin d →₀ ℕ) (hα : ∑ i, α i ≤ N) (z ξ : Space d) :
    ‖arithmeticInProof_138 α (z - ξ)‖ ^ 2 ≤ (2 * (1 + detIdentity ξ)) ^ N * (1 + detIdentity z) ^ N := by
  have hw : ∀ w : Space d, ‖arithmeticInProof_138 α w‖ ^ 2 ≤ (1 + detIdentity w) ^ (∑ i, α i) := by
    intro w
    rw [arithmeticInProof_138, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : ‖w i‖ ^ 2 ≤ detIdentity w := by
      unfold detIdentity
      exact Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    linarith
  have h2 : 1 + detIdentity (z - ξ) ≤ 2 * (1 + detIdentity ξ) * (1 + detIdentity z) := by
    have h3 : detIdentity (z - ξ) ≤ 2 * detIdentity z + 2 * detIdentity ξ := by
      unfold detIdentity
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := norm_sub_le (z i) (ξ i)
      have h0 : 0 ≤ ‖(z - ξ) i‖ := norm_nonneg _
      simp only [Pi.sub_apply] at h0 ⊢
      nlinarith [norm_nonneg (z i), norm_nonneg (ξ i), sq_nonneg (‖z i‖ - ‖ξ i‖)]
    nlinarith [detIdentityNonneg_3 z, detIdentityNonneg_3 ξ, mul_nonneg (detIdentityNonneg_3 z) (detIdentityNonneg_3 ξ)]
  calc ‖arithmeticInProof_138 α (z - ξ)‖ ^ 2 ≤ (1 + detIdentity (z - ξ)) ^ (∑ i, α i) := hw _
    _ ≤ (1 + detIdentity (z - ξ)) ^ N := pow_le_pow_right₀ (by linarith [detIdentityNonneg_3 (z - ξ)]) hα
    _ ≤ (2 * (1 + detIdentity ξ) * (1 + detIdentity z)) ^ N := pow_le_pow_left₀ (by linarith [detIdentityNonneg_3 (z - ξ)]) h2 _
    _ = (2 * (1 + detIdentity ξ)) ^ N * (1 + detIdentity z) ^ N := mul_pow _ _ _

private theorem mulMemAdd_8 {n : ℕ} {X : Type} [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) {f g : X → ℂ} {φ ψ : X → ℝ}
    (hf : f ∈ U.isBoundedAtImInftyGtModularForm φ) (hg : U.OpensDifferentiableAtToMulData g) (hgb : ∃ C : ℝ, ∀ y ∈ U.Ω, ‖g y‖ ^ 2 ≤ C * Real.exp (ψ y)) :
    (fun y => f y * g y) ∈ U.isBoundedAtImInftyGtModularForm (φ + ψ) := by
  obtain ⟨hfh, rEqZero, C₁, hC₁⟩ := hf
  obtain ⟨C₂, hC₂⟩ := hgb
  refine ⟨fun O τ hτ => (hfh O τ hτ).mul (hg O τ hτ), fun y hy => by simp [rEqZero y hy], C₁ * C₂, fun y hy => ?_⟩
  have h1 := hC₁ y hy
  have h2 := hC₂ y hy
  rw [norm_mul, mul_pow, Pi.add_apply, Real.exp_add]
  calc ‖f y‖ ^ 2 * ‖g y‖ ^ 2 ≤ (C₁ * Real.exp (φ y)) * (C₂ * Real.exp (ψ y)) :=
        mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
    _ = C₁ * C₂ * (Real.exp (φ y) * Real.exp (ψ y)) := by ring

private theorem powMembership_19 {n : ℕ} {X : Type} [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) {f : X → ℂ} {φ : X → ℝ}
    (hf : f ∈ U.isBoundedAtImInftyGtModularForm φ) (p : ℕ) (hp : 0 < p) : (fun y => f y ^ p) ∈ U.isBoundedAtImInftyGtModularForm ((p : ℝ) • φ) := by
  obtain ⟨hfh, rEqZero, C, hC⟩ := hf
  refine ⟨fun O τ hτ => (hfh O τ hτ).pow p, fun y hy => by simp [rEqZero y hy, hp.ne'], C ^ p, fun y hy => ?_⟩
  rw [norm_pow, ← pow_mul, pow_mul', Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hC y hy) _

private theorem continuousBound {n : ℕ} {X : Type} [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) {f : X → ℂ} (c : ℕ)
    (hf : f ∈ U.isBoundedAtImInftyGtModularForm ((c : ℝ) • U.α)) :
    ∃ B : Space n → ℝ, Continuous B ∧ ∀ y ∈ U.Ω, ‖f y‖ ≤ B (U.p y) := by
  obtain ⟨-, -, C, hC⟩ := hf
  refine ⟨fun ζ => 1 + C * (1 + detIdentity ζ) ^ c, by unfold detIdentity; fun_prop, fun y hy => ?_⟩
  have h1 := hC y hy
  have h2 : Real.exp (((c : ℝ) • U.α) y) = (1 + detIdentity (U.p y)) ^ c := by
    rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, SpaceMvPolynomialIsCoveringMapOnData.α, Real.exp_log (by linarith [detIdentityNonneg_3 (U.p y)])]
  rw [h2] at h1
  nlinarith [sq_nonneg (‖f y‖ - 1)]

private theorem normLeExp_41 {n : ℕ} {X : Type} [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (hl : ModelCondition) (hU : U.MvPolynomialEvalCondition)
    {N : ℕ} (α : Fin n →₀ ℕ) (hα : ∑ i, α i ≤ N) (ξ : Space n) :
    U.OpensDifferentiableAtToMulData (fun y => arithmeticInProof_138 α (U.p y - ξ)) ∧
      ∃ C : ℝ, ∀ y ∈ U.Ω, ‖arithmeticInProof_138 α (U.p y - ξ)‖ ^ 2 ≤ C * Real.exp (((N : ℝ) • U.α) y) := by
  refine ⟨?_, (2 * (1 + detIdentity ξ)) ^ N, fun y _ => ?_⟩
  · have h := ((hl.detIdentityZeroLeOne n X U hU).1 (∏ i, (MvPolynomial.X i - MvPolynomial.C (ξ i)) ^ (α i))).1
    have heq : (fun y => MvPolynomial.eval (U.p y) (∏ i, (MvPolynomial.X i - MvPolynomial.C (ξ i)) ^ (α i))) =
        fun y => arithmeticInProof_138 α (U.p y - ξ) := by
      funext y; simp [arithmeticInProof_138]
    rwa [heq] at h
  · rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, SpaceMvPolynomialIsCoveringMapOnData.α, Real.exp_log (by linarith [detIdentityNonneg_3 (U.p y)])]
    exact normLeDetIdentity_13 α hα _ _

theorem submoduleSubsetSpan_2 : GeneratorsConditionCondition_2 := by
  intro hl hc _ n μ r X _ U Λ ξ hU hΛ hξ
  classical
  have hS : U.MvPolynomialEvalCondition := hU.1
  have hαt : U.ContinuousOnClosedBallCondition U.α := Submodule.subset_span (hl.detIdentityZeroLeOne (n + 1) X U hS).2.2.2.2.2.2.1
  choose hΔ k hk σ' hinclInProof_3 hinclInProof_2 hinclInProof_4 using hξ
  set K₀ := ∏ i, k i with hK₀
  have hProdPosIdentity_3 : 0 < K₀ := Finset.prod_pos fun i _ => hk i
  have hex : ∀ i, k i * (K₀ / k i) = K₀ := fun i => Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hHincl : ∀ i, 0 < K₀ / k i := fun i => by
    rcases Nat.eq_zero_or_pos (K₀ / k i) with h | h
    · have := hex i; rw [h, mul_zero] at this; omega
    · exact h
  have hball : ∀ i, ∃ ρ > 0, ∀ ζ ∈ ball (ξ i) ρ, MvPolynomial.eval ζ U.Δ ≠ 0 := fun i =>
    Metric.isOpen_iff.1 (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) (ξ i) (hΔ i)
  choose ρ hρ hballInProof using hball
  have hsh := (hl.fderivIdentity_2 (n + 1) X U hS).2.2.1
  choose σ hσ hbij using fun i => hsh (ball (ξ i) (ρ i)) isOpen_ball (convex_ball _ _) (hballInProof i)
  have hptImpl : ∀ i b, σ i b (ξ i) ∈ U.detLogIff (ξ i) := fun i b =>
    ⟨((hσ i b).2.2 (ξ i) (mem_ball_self (hρ i))).1, ((hσ i b).2.2 (ξ i) (mem_ball_self (hρ i))).2⟩
  obtain ⟨c, hsep⟩ := hc.separation (n + 1) X U hS
  choose e hSubmoduleEqBy_4 he1 he0 using fun i b => hsep (σ i b (ξ i)) (hptImpl i b).1
  have hMatrixDetDistinct : ∀ i a b, e i a (σ i b (ξ i)) = if a = b then 1 else 0 := by
    intro i a b
    by_cases hab : a = b
    · subst hab; simp [he1]
    · simp only [hab, ↓reduceIte]
      refine he0 i a _ ⟨(hptImpl i b).1, ?_⟩ fun h => hab ?_
      · rw [(hptImpl i a).2]; exact (hptImpl i b).2
      · exact ((hbij i (ξ i) (mem_ball_self (hρ i))).injOn (Set.mem_univ b) (Set.mem_univ a) h).symm
  choose B hBc hBle using fun i a => continuousBound U c (hSubmoduleEqBy_4 i a)
  have hφ : U.ContinuousOnClosedBallCondition (Λ + (μ : ℝ) • U.α) := Submodule.add_mem _ hΛ (Submodule.smul_mem _ _ hαt)
  refine cLeIntegralIdentity U hl hS _ hφ _ K₀ c hProdPosIdentity_3 fun m hm => ?_
  set N := m * K₀ * μ with hN
  let s : Fin r → X → ℂ := fun i y => σ' i y ^ (m * (K₀ / k i))
  have hsmemImpl : ∀ i, s i ∈ U.isBoundedAtImInftyGtModularForm (((m * K₀ : ℕ) : ℝ) • Λ) := by
    intro i
    have h := powMembership_19 U (hinclInProof_3 i) (m * (K₀ / k i)) (Nat.mul_pos hm (hHincl i))
    have hw : ((m * (K₀ / k i) : ℕ) : ℝ) • ((k i : ℝ) • Λ) = ((m * K₀ : ℕ) : ℝ) • Λ := by
      have hmkImpl : m * (K₀ / k i) * k i = m * K₀ := by rw [mul_assoc, mul_comm (K₀ / k i), hex i]
      rw [smul_smul, ← Nat.cast_mul, hmkImpl]
    rwa [hw] at h
  have hs0 : ∀ i b, s i (σ i b (ξ i)) ≠ 0 := fun i b => pow_ne_zero _ (hinclInProof_2 i _ (hptImpl i b))
  have hsvImpl : ∀ i j, i < j → U.EvalCondition (s j) (ξ i) N := by
    intro i j hij
    obtain ⟨C, hC⟩ := hinclInProof_4 j i hij
    refine ⟨C ^ (m * (K₀ / k j)), ?_⟩
    filter_upwards [hC] with ζ hζ y hy
    have h1 := hζ y hy
    simp only [s, norm_pow]
    calc ‖σ' j y‖ ^ (m * (K₀ / k j)) ≤ (C * ‖ζ - ξ i‖ ^ (k j * μ)) ^ (m * (K₀ / k j)) :=
          pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = C ^ (m * (K₀ / k j)) * ‖ζ - ξ i‖ ^ N := by
          rw [mul_pow, ← pow_mul, hN]
          congr 2
          conv_rhs => rw [← hex j]
          ring
  have hli := linearIndependentGtMul U N ξ (fun i => ball (ξ i) (ρ i)) σ hσ (fun i => mem_ball_self (hρ i))
    s (fun i => (hsmemImpl i).1) hs0 hsvImpl e (fun i a => (hSubmoduleEqBy_4 i a).1) hMatrixDetDistinct B hBc hBle
  set ψ : X → ℝ := ((m * K₀ : ℕ) : ℝ) • (Λ + (μ : ℝ) • U.α) + (c : ℝ) • U.α with hψ
  have hAddEqSubmodule : U.ContinuousOnClosedBallCondition ψ :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hαt)
  have hmem : ∀ x : Fin r × Fin U.asIdealEqP × univImage_6 (n + 1) N,
      (fun y => s x.1 y * e x.1 x.2.1 y * arithmeticInProof_138 x.2.2.1 (U.p y - ξ x.1)) ∈ U.isBoundedAtImInftyGtModularForm ψ := by
    intro x
    have hdegImpl : ∑ i, x.2.2.1 i ≤ N := ((univImageIffSum _).1 x.2.2.2).le
    obtain ⟨houseInProof_8, hmb⟩ := normLeExp_41 U hl hS x.2.2.1 hdegImpl (ξ x.1)
    obtain ⟨-, -, subalgebraMatrix, hCe⟩ := hSubmoduleEqBy_4 x.1 x.2.1
    have h := mulMemAdd_8 U (mulMemAdd_8 U (hsmemImpl x.1) (hSubmoduleEqBy_4 x.1 x.2.1).1 ⟨subalgebraMatrix, hCe⟩) houseInProof_8 hmb
    have hw : ((m * K₀ : ℕ) : ℝ) • Λ + (c : ℝ) • U.α + (N : ℝ) • U.α = ψ := by
      funext y; simp only [hψ, hN, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rwa [hw] at h
  have hcard := cardLeDim U hl hS hAddEqSubmodule _ hli hmem
  have hcountImpl := powLeFactorial_6 (n + 1) N (Nat.succ_pos n)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hcard
  have hnatImpl : r * U.asIdealEqP * μ ^ (n + 1) * (m * K₀) ^ (n + 1) ≤ (n + 1).factorial * dim (U.isBoundedAtImInftyGtModularForm ψ) := by
    calc r * U.asIdealEqP * μ ^ (n + 1) * (m * K₀) ^ (n + 1) = r * U.asIdealEqP * N ^ (n + 1) := by rw [hN]; ring
      _ ≤ r * U.asIdealEqP * ((n + 1).factorial * (univImage_6 (n + 1) N).card) := Nat.mul_le_mul_left _ hcountImpl
      _ = (n + 1).factorial * (r * (U.asIdealEqP * (univImage_6 (n + 1) N).card)) := by ring
      _ ≤ (n + 1).factorial * dim (U.isBoundedAtImInftyGtModularForm ψ) := Nat.mul_le_mul_left _ hcard
  exact_mod_cast hnatImpl

end Arithmetic.MilnorWood.VolumePositivity
