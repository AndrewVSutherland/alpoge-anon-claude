import Mathlib
import P.EllipticTranscendence.NonstandardPointCounting.Slice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.B.PartiallyWellOrderedOnArgminOnTheory

open scoped NNReal ENNReal Topology
open Filter UnlikelyIntersections.B

noncomputable section

section Norms

variable {σ : Type} [Fintype σ]

theorem mvPowerSeriesIdentity_47 (F : (σ →₀ ℕ) → ℂ) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n (F : MvPowerSeries σ ℂ) = F n := rfl

theorem oneIdentity_413 (ρ : σ → ℝ≥0) : wt ρ 0 = 1 := by simp [wt]

theorem addEqMul_88 (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp [wt, pow_add, Finset.prod_mul_distrib]

theorem valueNeZero_654 {ρ : σ → ℝ≥0} (hρ : MvPowerSeriesCondition_5 ρ) (a : σ →₀ ℕ) : wt ρ a ≠ 0 := by
  unfold wt
  refine Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_
  exact_mod_cast (hρ i).ne'

theorem topDistinct_9 (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : wt ρ a ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top

theorem prodIdentity_144 (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) :
    wt ρ a = ((∏ i, ρ i ^ a i : ℝ≥0) : ℝ≥0∞) := by
  simp [wt]

theorem mvPowerSeriesBound_2 (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α ≤ mvPowerSeriesCoeff_2 ρ f :=
  ENNReal.le_tsum (f := fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α) α

theorem xLtTop {x w y : ℝ≥0∞} (hw : w ≠ 0) (h : x * w ≤ y) (hy : y < ⊤) : x < ⊤ := by
  by_contra hx
  rw [not_lt, top_le_iff] at hx
  rw [hx, ENNReal.top_mul hw] at h
  exact hy.ne (top_le_iff.1 h)

theorem negOneSmulEq (ha : MvPowerSeriesCondition_2) (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) :
    mvPowerSeriesCoeff_2 ρ (-f) = mvPowerSeriesCoeff_2 ρ f := by
  have := (ha σ ρ f 0 (-1)).2.1
  rw [neg_one_smul] at this
  simpa using this

theorem subLeAdd_32 (ha : MvPowerSeriesCondition_2) (ρ : σ → ℝ≥0) (f g : MvPowerSeries σ ℂ) :
    mvPowerSeriesCoeff_2 ρ (f - g) ≤ mvPowerSeriesCoeff_2 ρ f + mvPowerSeriesCoeff_2 ρ g := by
  rw [sub_eq_add_neg, ← negOneSmulEq ha ρ g]
  exact (ha σ ρ f (-g) 0).1

theorem sumBound_234 (ha : MvPowerSeriesCondition_2) {ι : Type} (ρ : σ → ℝ≥0) (s : Finset ι)
    (F : ι → MvPowerSeries σ ℂ) : mvPowerSeriesCoeff_2 ρ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, mvPowerSeriesCoeff_2 ρ (F i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [UnlikelyIntersections.B.valueEqZero_229]
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    calc mvPowerSeriesCoeff_2 ρ (F i + ∑ j ∈ s, F j) ≤ mvPowerSeriesCoeff_2 ρ (F i) + mvPowerSeriesCoeff_2 ρ (∑ j ∈ s, F j) :=
          (ha σ ρ _ _ 0).1
      _ ≤ _ := by gcongr

theorem mvPowerSeriesEqNorm (ρ : σ → ℝ≥0) (α : σ →₀ ℕ) (c : ℂ) :
    mvPowerSeriesCoeff_2 ρ (MvPowerSeries.monomial α c) = (‖c‖₊ : ℝ≥0∞) * wt ρ α := by
  classical
  unfold mvPowerSeriesCoeff_2
  rw [tsum_eq_single α]
  · simp [MvPowerSeries.coeff_monomial]
  · intro β hβ
    simp [MvPowerSeries.coeff_monomial, hβ]

theorem fMembership_52 {ρ : σ → ℝ≥0} (hρ : MvPowerSeriesCondition_5 ρ) {f : MvPowerSeries σ ℂ} (hf : mvPowerSeriesCoeff_2 ρ f < ⊤) :
    f ∈ mvPowerSeries_15 σ := ⟨ρ, hρ, hf⟩

theorem onePosGe : MvPowerSeriesCondition_5 (fun _ : σ => (1 : ℝ≥0)) := fun _ => one_pos

theorem mvPowerSeriesMembership_4 (α : σ →₀ ℕ) (c : ℂ) : MvPowerSeries.monomial α c ∈ mvPowerSeries_15 σ :=
  fMembership_52 onePosGe (by
    rw [mvPowerSeriesEqNorm]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 (topDistinct_9 _ _)))

theorem mvPowerSeriesMembership_3 : (0 : MvPowerSeries σ ℂ) ∈ mvPowerSeries_15 σ :=
  fMembership_52 onePosGe (by simp [UnlikelyIntersections.B.valueEqZero_229])

theorem mvPowerSeriesMembership_2 : (1 : MvPowerSeries σ ℂ) ∈ mvPowerSeries_15 σ := by
  rw [← MvPowerSeries.monomial_zero_one]
  exact mvPowerSeriesMembership_4 0 1

theorem minGt_7 {ρ ρ' : σ → ℝ≥0} (h : MvPowerSeriesCondition_5 ρ) (h' : MvPowerSeriesCondition_5 ρ') :
    MvPowerSeriesCondition_5 (fun i => min (ρ i) (ρ' i)) := fun i => lt_min (h i) (h' i)

theorem addMembership_36 (ha : MvPowerSeriesCondition_2) (hc : MvPowerSeriesCondition_4) {f g : MvPowerSeries σ ℂ} (hf : f ∈ mvPowerSeries_15 σ)
    (hg : g ∈ mvPowerSeries_15 σ) : f + g ∈ mvPowerSeries_15 σ := by
  obtain ⟨ρ, hρ, hPadicInt⟩ := hf
  obtain ⟨ρ', hLamBound_4, hNatAbsEqBy⟩ := hg
  refine fMembership_52 (minGt_7 hρ hLamBound_4)
    (lt_of_le_of_lt (ha σ _ f g 0).1 (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) hPadicInt
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) hNatAbsEqBy

theorem mulMembership_71 (hb : MvPowerSeriesCondition_3) (hc : MvPowerSeriesCondition_4) {f g : MvPowerSeries σ ℂ} (hf : f ∈ mvPowerSeries_15 σ)
    (hg : g ∈ mvPowerSeries_15 σ) : f * g ∈ mvPowerSeries_15 σ := by
  obtain ⟨ρ, hρ, hPadicInt⟩ := hf
  obtain ⟨ρ', hLamBound_4, hNatAbsEqBy⟩ := hg
  refine fMembership_52 (minGt_7 hρ hLamBound_4)
    (lt_of_le_of_lt (hb σ _ f g) (ENNReal.mul_lt_top ?_ ?_))
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ (fun i => min_le_left _ _) f) hPadicInt
  · exact lt_of_le_of_lt (hc σ (fun i => min (ρ i) (ρ' i)) ρ' (fun i => min_le_right _ _) g) hNatAbsEqBy

theorem fMembershipMem_2 (ha : MvPowerSeriesCondition_2) {f : MvPowerSeries σ ℂ} (hf : f ∈ mvPowerSeries_15 σ) : -f ∈ mvPowerSeries_15 σ := by
  obtain ⟨ρ, hρ, hPadicInt⟩ := hf
  exact fMembership_52 hρ (by rwa [negOneSmulEq ha])

theorem subMembership_48 (ha : MvPowerSeriesCondition_2) (hc : MvPowerSeriesCondition_4) {f g : MvPowerSeries σ ℂ} (hf : f ∈ mvPowerSeries_15 σ)
    (hg : g ∈ mvPowerSeries_15 σ) : f - g ∈ mvPowerSeries_15 σ := by
  rw [sub_eq_add_neg]
  exact addMembership_36 ha hc hf (fMembershipMem_2 ha hg)

def subringMvPowerSeries_6 (ha : MvPowerSeriesCondition_2) (hb : MvPowerSeriesCondition_3) (hc : MvPowerSeriesCondition_4) (σ : Type) [Fintype σ] :
    Subring (MvPowerSeries σ ℂ) where
  carrier := mvPowerSeries_15 σ
  mul_mem' := mulMembership_71 hb hc
  one_mem' := mvPowerSeriesMembership_2
  add_mem' := addMembership_36 ha hc
  zero_mem' := mvPowerSeriesMembership_3
  neg_mem' := fMembershipMem_2 ha

theorem iffIff_5 (ha : MvPowerSeriesCondition_2) (hb : MvPowerSeriesCondition_3) (hc : MvPowerSeriesCondition_4) {x : MvPowerSeries σ ℂ} :
    x ∈ subringMvPowerSeries_6 ha hb hc σ ↔ x ∈ mvPowerSeries_15 σ := Iff.rfl

end Norms

section Order

variable {σ : Type} [Fintype σ]

def PrImpl (σ : Type) [Fintype σ] (i : σ) : ℕ := Nat.nth Nat.Prime (Fintype.equivFin σ i)

theorem primeInProof_26 (i : σ) : (PrImpl σ i).Prime := Nat.prime_nth_prime _

theorem injectiveInProof_166 : Function.Injective (PrImpl σ) := by
  intro i j h
  have := Nat.nth_injective (by exact Nat.infinite_setOfPred_prime) h
  exact (Fintype.equivFin σ).injective (Fin.ext this)

def submoduleInProof_35 (α : σ →₀ ℕ) : ℕ := ∏ i, PrImpl σ i ^ α i

theorem submodulePos_3 (α : σ →₀ ℕ) : 0 < submoduleInProof_35 α :=
  Finset.prod_pos fun i _ => pow_pos (primeInProof_26 i).pos _

theorem submoduleIdentity_245 (α : σ →₀ ℕ) (i : σ) : (submoduleInProof_35 α).factorization (PrImpl σ i) = α i := by
  classical
  unfold submoduleInProof_35
  rw [Nat.factorization_prod fun j _ => pow_ne_zero _ (primeInProof_26 j).ne_zero,
    Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [Nat.factorization_pow, (primeInProof_26 i).factorization]
    simp
  · intro j _ hj
    rw [Nat.factorization_pow, (primeInProof_26 j).factorization]
    simp [Finsupp.single_apply, injectiveInProof_166.ne hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem injectiveSubmodule_4 : Function.Injective (submoduleInProof_35 (σ := σ)) := fun a b h =>
  Finsupp.ext fun i => by rw [← submoduleIdentity_245 a i, ← submoduleIdentity_245 b i, h]

open Classical in
def mvPowerSeriesCoeff_4 (f : MvPowerSeries σ ℂ) : σ →₀ ℕ :=
  if h : ∃ α, MvPowerSeries.coeff α f ≠ 0 then
    Function.argminOn submoduleInProof_35 {α | MvPowerSeries.coeff α f ≠ 0} h else 0

theorem mvPowerSeriesNeZero_4 {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) :
    ∃ α, MvPowerSeries.coeff α f ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (MvPowerSeries.ext fun n => by simp [h n])

theorem mvPowerSeriesNeZero_6 {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) : MvPowerSeries.coeff (mvPowerSeriesCoeff_4 f) f ≠ 0 := by
  have h := mvPowerSeriesNeZero_4 hf
  unfold mvPowerSeriesCoeff_4
  rw [dif_pos h]
  exact Function.argminOn_mem submoduleInProof_35 {α | MvPowerSeries.coeff α f ≠ 0} h

theorem submoduleStrictBound_3 {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) {α : σ →₀ ℕ}
    (hα : MvPowerSeries.coeff α f ≠ 0) (hNeInProof : α ≠ mvPowerSeriesCoeff_4 f) : submoduleInProof_35 (mvPowerSeriesCoeff_4 f) < submoduleInProof_35 α := by
  have h := mvPowerSeriesNeZero_4 hf
  have hle : submoduleInProof_35 (mvPowerSeriesCoeff_4 f) ≤ submoduleInProof_35 α := by
    unfold mvPowerSeriesCoeff_4
    rw [dif_pos h]
    exact not_lt.1 (Function.not_lt_argminOn submoduleInProof_35 {α | MvPowerSeries.coeff α f ≠ 0} hα)
  exact lt_of_le_of_ne hle fun e => hNeInProof (injectiveSubmodule_4 e).symm

end Order

section Weights

variable {σ : Type} [Fintype σ]

def submoduleInProof_2 (σ : Type) [Fintype σ] (s : ℕ) : σ → ℝ≥0 := fun i => ((PrImpl σ i : ℝ≥0) ^ s)⁻¹

theorem submoduleInProof_635 (s : ℕ) : MvPowerSeriesCondition_5 (submoduleInProof_2 σ s) := fun i => by
  unfold submoduleInProof_2
  have : (0 : ℝ≥0) < (PrImpl σ i : ℝ≥0) := by exact_mod_cast (primeInProof_26 i).pos
  positivity

theorem submoduleIdentity_237 (s : ℕ) (α : σ →₀ ℕ) :
    wt (submoduleInProof_2 σ s) α = ((((submoduleInProof_35 α : ℕ) : ℝ≥0) ^ s)⁻¹ : ℝ≥0) := by
  rw [prodIdentity_144]
  congr 1
  unfold submoduleInProof_2 submoduleInProof_35
  rw [Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]

theorem submoduleLePow_20 (s : ℕ) (i : σ) : submoduleInProof_2 σ s i ≤ (2⁻¹ : ℝ≥0) ^ s := by
  unfold submoduleInProof_2
  rw [inv_pow]
  have h2 : (2 : ℝ≥0) ≤ (PrImpl σ i : ℝ≥0) := by exact_mod_cast (primeInProof_26 i).two_le
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h2 s)

theorem submoduleStrictBound_2 (ε : ℝ≥0) (hε : 0 < ε) : ∀ᶠ s in atTop, ∀ i, submoduleInProof_2 σ s i < ε := by
  have ht : Tendsto (fun s : ℕ => (2⁻¹ : ℝ≥0) ^ s) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with s hs i
  exact lt_of_le_of_lt (submoduleLePow_20 s i) hs

theorem submoduleLtTop (hc : MvPowerSeriesCondition_4) (t : MvPowerSeries σ ℂ) (ht : t ∈ mvPowerSeries_15 σ) :
    ∀ᶠ s in atTop, mvPowerSeriesCoeff_2 (submoduleInProof_2 σ s) t < ⊤ := by
  obtain ⟨ρ, hρ, hfin⟩ := ht
  have : ∀ᶠ s in atTop, ∀ i, submoduleInProof_2 σ s i ≤ ρ i :=
    Filter.eventually_all.2 fun i => (submoduleStrictBound_2 (ρ i) (hρ i)).mono fun s hs => (hs i).le
  filter_upwards [this] with s hs
  exact lt_of_le_of_lt (hc σ _ _ hs t) hfin

end Weights

section TotalDegreeCondition_2

variable {σ : Type} [Fintype σ]

theorem submoduleBound_93 (ha : MvPowerSeriesCondition_2) (hc : MvPowerSeriesCondition_4) (g : MvPowerSeries σ ℂ) (hg : g ∈ mvPowerSeries_15 σ)
    (a : σ →₀ ℕ) (h1 : MvPowerSeries.coeff a g = 1)
    (hlt : ∀ α, α ≠ a → MvPowerSeries.coeff α g ≠ 0 → submoduleInProof_35 a < submoduleInProof_35 α) :
    ∀ᶠ s in atTop, mvPowerSeriesCoeff_2 (submoduleInProof_2 σ s) (g - MvPowerSeries.monomial a 1) ≤ wt (submoduleInProof_2 σ s) a / 2 := by
  classical
  set u := g - MvPowerSeries.monomial a (1 : ℂ) with starProjectionInProof
  have hu : ∀ α, MvPowerSeries.coeff α u ≠ 0 → submoduleInProof_35 a + 1 ≤ submoduleInProof_35 α := by
    intro α hα
    by_cases hαa : α = a
    · subst hαa
      simp [u, h1, MvPowerSeries.coeff_monomial] at hα
    · have : MvPowerSeries.coeff α g ≠ 0 := by
        simpa [u, MvPowerSeries.coeff_monomial, hαa] using hα
      exact hlt α hαa this
  obtain ⟨s₀, hs₀⟩ := (submoduleLtTop hc u (subMembership_48 ha hc hg (mvPowerSeriesMembership_4 a 1))).exists
  set M : ℝ≥0 := (mvPowerSeriesCoeff_2 (submoduleInProof_2 σ s₀) u).toNNReal with hM
  have hENNRealIdentity : mvPowerSeriesCoeff_2 (submoduleInProof_2 σ s₀) u = (M : ℝ≥0∞) := (ENNReal.coe_toNNReal hs₀.ne).symm
  set c : ℝ≥0 := ((submoduleInProof_35 a : ℕ) : ℝ≥0) with submoduleInProof_696
  have hc0 : 0 < c := by
    simp only [c]
    exact_mod_cast submodulePos_3 a
  set d : ℝ≥0 := c + 1 with hSubEqD
  have hbound : ∀ t : ℕ, mvPowerSeriesCoeff_2 (submoduleInProof_2 σ (s₀ + t)) u ≤
      (M : ℝ≥0∞) * (((d ^ t)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    intro t
    rw [← hENNRealIdentity]
    unfold mvPowerSeriesCoeff_2
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun α => ?_
    by_cases hα : MvPowerSeries.coeff α u = 0
    · simp [hα]
    · rw [mul_assoc]
      gcongr
      rw [submoduleIdentity_237, submoduleIdentity_237, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      have hN : d ≤ ((submoduleInProof_35 α : ℕ) : ℝ≥0) := by
        have := hu α hα
        simp only [d, c]
        exact_mod_cast this
      rw [pow_add, mul_inv]
      gcongr
  have hr : 1 < d / c := by
    rw [one_lt_div hc0]
    exact lt_add_one c
  have hT : ∀ᶠ t in atTop, 2 * M * c ^ s₀ ≤ (d / c) ^ t :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).eventually_ge_atTop _
  have hT' : ∀ᶠ s in atTop, 2 * M * c ^ s₀ ≤ (d / c) ^ (s - s₀) :=
    (tendsto_sub_atTop_nat s₀).eventually hT
  filter_upwards [hT', eventually_ge_atTop s₀] with s hs1 hs2Impl
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs2Impl
  rw [Nat.add_sub_cancel_left] at hs1
  refine (hbound t).trans ?_
  rw [submoduleIdentity_237, ← ENNReal.coe_mul, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
    ← ENNReal.coe_div two_ne_zero, ENNReal.coe_le_coe]
  rw [div_pow, le_div_iff₀ (pow_pos hc0 t)] at hs1
  have hdt : 0 < d ^ t := by positivity
  have hc' : c ≠ 0 := hc0.ne'
  rw [← div_eq_mul_inv, div_le_iff₀ hdt]
  calc M = 2 * M * c ^ (s₀ + t) * ((c ^ (s₀ + t))⁻¹ / 2) := by field_simp
    _ ≤ d ^ t * ((c ^ (s₀ + t))⁻¹ / 2) := by
        gcongr
        rw [pow_add, ← mul_assoc]
        exact hs1
    _ = (c ^ (s₀ + t))⁻¹ / 2 * d ^ t := mul_comm _ _

end TotalDegreeCondition_2

section Basis

variable {σ : Type} [Fintype σ]

theorem mvPowerSeriesIdentity_20 (c : ℂ) (f : MvPowerSeries σ ℂ) (α : σ →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.monomial 0 c * f) = c * MvPowerSeries.coeff α f := by
  rw [MvPowerSeries.coeff_monomial_mul]
  simp

theorem aLeMvPowerSeries (ha : MvPowerSeriesCondition_2) (hb : MvPowerSeriesCondition_3) (hc : MvPowerSeriesCondition_4) (I : Ideal (subringMvPowerSeries_6 ha hb hc σ)) :
    ∃ (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ),
      (∀ a ∈ A, ∃ hg : g a ∈ mvPowerSeries_15 σ, (⟨g a, hg⟩ : subringMvPowerSeries_6 ha hb hc σ) ∈ I) ∧
      (∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
        ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → submoduleInProof_35 a < submoduleInProof_35 α) ∧
      ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ mvPowerSeriesCoeff_4 (f : MvPowerSeries σ ℂ) := by
  classical
  let E : Set (σ →₀ ℕ) :=
    {e | ∃ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 ∧ mvPowerSeriesCoeff_4 (f : MvPowerSeries σ ℂ) = e}
  let Mi : Set (σ →₀ ℕ) := {e | Minimal (· ∈ E) e}
  have hIsPWOEqIsPWOOfWellQuasiOrderedLE : E.IsPWO := Set.isPWO_of_wellQuasiOrderedLE E
  have hByIdentity_104 : Mi.Finite := by
    have hanti : IsAntichain (· ≤ ·) Mi := by
      intro x hx y hy hNeInProof hle
      exact hNeInProof (le_antisymm hle (hy.2 hx.1 hle))
    exact WellQuasiOrderedLE.finite_of_isAntichain hanti
  let pick : (σ →₀ ℕ) → subringMvPowerSeries_6 ha hb hc σ := fun e => if he : e ∈ E then Classical.choose he else 0
  have hMonomialIdentity : ∀ e ∈ E, pick e ∈ I ∧ (pick e : MvPowerSeries σ ℂ) ≠ 0 ∧
      mvPowerSeriesCoeff_4 (pick e : MvPowerSeries σ ℂ) = e := by
    intro e he
    simp only [pick, dif_pos he]
    exact Classical.choose_spec he
  let g : (σ →₀ ℕ) → MvPowerSeries σ ℂ := fun e =>
    MvPowerSeries.monomial 0 ((MvPowerSeries.coeff e (pick e : MvPowerSeries σ ℂ))⁻¹) *
      (pick e : MvPowerSeries σ ℂ)
  refine ⟨hByIdentity_104.toFinset, g, ?_, ?_, ?_⟩
  · intro a haAImpl
    have haE : a ∈ E := ((Set.Finite.mem_toFinset hByIdentity_104).1 haAImpl).1
    refine ⟨mulMembership_71 hb hc (mvPowerSeriesMembership_4 _ _) (pick a).2, ?_⟩
    have : (⟨g a, mulMembership_71 hb hc (mvPowerSeriesMembership_4 _ _) (pick a).2⟩ : subringMvPowerSeries_6 ha hb hc σ) =
        ⟨MvPowerSeries.monomial 0 ((MvPowerSeries.coeff a (pick a : MvPowerSeries σ ℂ))⁻¹),
          mvPowerSeriesMembership_4 _ _⟩ * pick a := rfl
    rw [this]
    exact I.mul_mem_left _ (hMonomialIdentity a haE).1
  · intro a haAImpl
    have haE : a ∈ E := ((Set.Finite.mem_toFinset hByIdentity_104).1 haAImpl).1
    obtain ⟨-, hNeInProof, hMvPowerSeries_14⟩ := hMonomialIdentity a haE
    have hmem := mvPowerSeriesNeZero_6 hNeInProof
    rw [hMvPowerSeries_14] at hmem
    refine ⟨?_, ?_⟩
    · simp only [g]
      rw [mvPowerSeriesIdentity_20, inv_mul_cancel₀ hmem]
    · intro α hαa hα
      simp only [g] at hα
      rw [mvPowerSeriesIdentity_20] at hα
      have hα' : MvPowerSeries.coeff α (pick a : MvPowerSeries σ ℂ) ≠ 0 := right_ne_zero_of_mul hα
      have := submoduleStrictBound_3 hNeInProof hα' (by rw [hMvPowerSeries_14]; exact hαa)
      rwa [hMvPowerSeries_14] at this
  · intro f hf rEqZero
    have hE : mvPowerSeriesCoeff_4 (f : MvPowerSeries σ ℂ) ∈ E := ⟨f, hf, rEqZero, rfl⟩
    obtain ⟨m, hm, hminImpl⟩ := hIsPWOEqIsPWOOfWellQuasiOrderedLE.exists_le_minimal hE
    exact ⟨m, (Set.Finite.mem_toFinset hByIdentity_104).2 hminImpl, hm⟩

theorem mulLtTop {x : ℝ≥0∞} (hx : x < ⊤) : 2 * x < ⊤ :=
  ENNReal.mul_lt_top (by simp) hx

theorem mvPowerSeriesEqSubmodule (ha : MvPowerSeriesCondition_2) (hb : MvPowerSeriesCondition_3) (hc : MvPowerSeriesCondition_4) (h4 : MvPowerSeriesMonomialCondition) (I : Ideal (subringMvPowerSeries_6 ha hb hc σ))
    (A : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → MvPowerSeries σ ℂ)
    (hgIImpl : ∀ a ∈ A, ∃ hg : g a ∈ mvPowerSeries_15 σ, (⟨g a, hg⟩ : subringMvPowerSeries_6 ha hb hc σ) ∈ I)
    (hlead : ∀ a ∈ A, MvPowerSeries.coeff a (g a) = 1 ∧
      ∀ α, α ≠ a → MvPowerSeries.coeff α (g a) ≠ 0 → submoduleInProof_35 a < submoduleInProof_35 α)
    (hminImpl : ∀ f ∈ I, (f : MvPowerSeries σ ℂ) ≠ 0 → ∃ a ∈ A, a ≤ mvPowerSeriesCoeff_4 (f : MvPowerSeries σ ℂ)) :
    ∀ᶠ s in atTop, ∀ f ∈ I, mvPowerSeriesCoeff_2 (submoduleInProof_2 σ s) (f : MvPowerSeries σ ℂ) < ⊤ →
      ∃ q : A → MvPowerSeries σ ℂ, (∀ a, q a ∈ mvPowerSeries_15 σ) ∧
        (f : MvPowerSeries σ ℂ) = ∑ a, q a * g a ∧
        ∑ a, mvPowerSeriesCoeff_2 (submoduleInProof_2 σ s) (q a) * wt (submoduleInProof_2 σ s) (a : σ →₀ ℕ) ≤
          2 * mvPowerSeriesCoeff_2 (submoduleInProof_2 σ s) (f : MvPowerSeries σ ℂ) := by
  classical
  have logHeightLeFinrank : ∀ᶠ s in atTop, ∀ a : A,
      mvPowerSeriesCoeff_2 (submoduleInProof_2 σ s) (g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) ≤
        wt (submoduleInProof_2 σ s) (a : σ →₀ ℕ) / 2 :=
    Filter.eventually_all.2 fun a =>
      submoduleBound_93 ha hc (g a) (hgIImpl a a.2).1 a (hlead a a.2).1 (hlead a a.2).2
  filter_upwards [logHeightLeFinrank] with s hs
  intro f hfI hfin
  obtain ⟨h, r, hfr, hbound, hrem⟩ := h4 σ A (submoduleInProof_2 σ s) (submoduleInProof_635 s) (fun a => (a : σ →₀ ℕ))
    (fun a => g a - MvPowerSeries.monomial (a : σ →₀ ℕ) 1) hs (f : MvPowerSeries σ ℂ) hfin
  have hFrMembership : (f : MvPowerSeries σ ℂ) = ∑ a, h a * g a + r := by
    simpa only [add_sub_cancel] using hfr
  have hByIdentity_88 : ∀ a, h a ∈ mvPowerSeries_15 σ := by
    intro a
    refine fMembership_52 (submoduleInProof_635 s) (xLtTop (valueNeZero_654 (submoduleInProof_635 s) (a : σ →₀ ℕ)) ?_
      (mulLtTop hfin))
    exact le_trans (Finset.single_le_sum (f := fun a => mvPowerSeriesCoeff_2 (submoduleInProof_2 σ s) (h a) *
      wt (submoduleInProof_2 σ s) (a : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ a)) hbound
  let rr : subringMvPowerSeries_6 ha hb hc σ := f - ∑ a, (⟨h a, (iffIff_5 ha hb hc).2 (hByIdentity_88 a)⟩ : subringMvPowerSeries_6 ha hb hc σ) *
    ⟨g a, (iffIff_5 ha hb hc).2 (hgIImpl a a.2).1⟩
  have hMvPowerSeries_9 : rr ∈ I :=
    I.sub_mem hfI (I.sum_mem fun a _ => I.mul_mem_left _ (hgIImpl a a.2).2)
  have hrrImpl : (rr : MvPowerSeries σ ℂ) = r := by
    simp only [rr]
    push_cast
    rw [hFrMembership]
    ring
  have hr0 : r = 0 := by
    by_contra hr
    obtain ⟨a, haAImpl, hle⟩ := hminImpl rr hMvPowerSeries_9 (by rw [hrrImpl]; exact hr)
    rw [hrrImpl] at hle
    exact hrem (mvPowerSeriesCoeff_4 r) (mvPowerSeriesNeZero_6 hr) ⟨a, haAImpl⟩ hle
  exact ⟨h, hByIdentity_88, by rw [hFrMembership, hr0, add_zero], hbound⟩

end Basis

section SubmoduleSpanCondition_5

theorem iffIffIdeal (ha : MvPowerSeriesCondition_2) (hb : MvPowerSeriesCondition_3) (hc : MvPowerSeriesCondition_4) (h4 : MvPowerSeriesMonomialCondition) : MvPowerSeriesCondition_8 := by
  intro σ K _ _ J _ a haO ε hε
  classical
  let a' : ∀ k, J k → subringMvPowerSeries_6 ha hb hc σ := fun k j => ⟨a k j, (iffIff_5 ha hb hc).2 (haO k j)⟩
  let I : K → Ideal (subringMvPowerSeries_6 ha hb hc σ) := fun k => Ideal.span (Set.range (a' k))
  choose A g hgIImpl hlead hminImpl using fun k => aLeMvPowerSeries ha hb hc (I k)
  have hcx : ∀ k (e : A k), ∃ c : J k → subringMvPowerSeries_6 ha hb hc σ,
      ∑ j, c j * a' k j = ⟨g k e, (iffIff_5 ha hb hc).2 (hgIImpl k e e.2).1⟩ :=
    fun k e => (Ideal.mem_span_range_iff_exists_fun).1 (hgIImpl k e e.2).2
  choose c logInProof_168 using hcx
  have E2 := Filter.eventually_all.2 fun k =>
    mvPowerSeriesEqSubmodule ha hb hc h4 (I k) (A k) (g k) (hgIImpl k) (hlead k) (hminImpl k)
  have E3 : ∀ᶠ s in atTop, ∀ k (e : A k) (j : J k),
      mvPowerSeriesCoeff_2 (submoduleInProof_2 σ s) (c k e j : MvPowerSeries σ ℂ) < ⊤ :=
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun e =>
      Filter.eventually_all.2 fun j => submoduleLtTop hc _ (c k e j).2
  obtain ⟨s, hs1, hs2Impl, hEquivIdentity⟩ := ((submoduleStrictBound_2 (σ := σ) ε hε).and (E2.and E3)).exists
  set ρ := submoduleInProof_2 σ s with hρ
  let d : ∀ k, A k → J k → ℝ≥0 := fun k e j =>
    (2 * mvPowerSeriesCoeff_2 ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ)).toNNReal
  have hd : ∀ k e j, ((d k e j : ℝ≥0) : ℝ≥0∞) =
      2 * mvPowerSeriesCoeff_2 ρ (c k e j : MvPowerSeries σ ℂ) / wt ρ (e : σ →₀ ℕ) := by
    intro k e j
    exact ENNReal.coe_toNNReal
      (ENNReal.div_lt_top (mulLtTop (hEquivIdentity k e j)).ne (valueNeZero_654 (submoduleInProof_635 s) _)).ne
  refine ⟨ρ, submoduleInProof_635 s, hs1, ∑ k, ∑ e : A k, ∑ j, d k e j, ?_⟩
  intro k f hf hDifferentiableAtIdentity_8
  have hFMemO : f ∈ mvPowerSeries_15 σ := fMembership_52 (submoduleInProof_635 s) hf
  have hfI : (⟨f, (iffIff_5 ha hb hc).2 hFMemO⟩ : subringMvPowerSeries_6 ha hb hc σ) ∈ I k := by
    obtain ⟨h, hByIdentity_88, hfh⟩ := hDifferentiableAtIdentity_8
    rw [Ideal.mem_span_range_iff_exists_fun]
    refine ⟨fun j => ⟨h j, (iffIff_5 ha hb hc).2 (hByIdentity_88 j)⟩, Subtype.ext ?_⟩
    simp only [a']
    push_cast
    exact hfh.symm
  obtain ⟨q, hPolynomialIdentity_4, hfq, hqb⟩ := hs2Impl k _ hfI hf
  have hg : ∀ e : A k, g k e = ∑ j, (c k e j : MvPowerSeries σ ℂ) * a k j := by
    intro e
    have := congrArg Subtype.val (logInProof_168 k e)
    simp only [a'] at this
    push_cast at this
    exact this.symm
  refine ⟨fun j => ∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ), ?_, ?_⟩
  · change f = _ at hfq
    rw [hfq]
    simp_rw [hg, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · intro j
    have hq : ∀ e : A k, mvPowerSeriesCoeff_2 ρ (q e) ≤ 2 * mvPowerSeriesCoeff_2 ρ f / wt ρ (e : σ →₀ ℕ) := by
      intro e
      rw [ENNReal.le_div_iff_mul_le (Or.inl (valueNeZero_654 (submoduleInProof_635 s) _))
        (Or.inl (topDistinct_9 _ _))]
      exact le_trans (Finset.single_le_sum (f := fun e : A k => mvPowerSeriesCoeff_2 ρ (q e) *
        wt ρ (e : σ →₀ ℕ)) (fun _ _ => zero_le) (Finset.mem_univ e)) hqb
    have hsum : ∑ e : A k, d k e j ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
      calc ∑ e : A k, d k e j ≤ ∑ e : A k, ∑ j', d k e j' :=
            Finset.sum_le_sum fun e _ =>
              Finset.single_le_sum (f := fun j' => d k e j') (fun _ _ => zero_le)
                (Finset.mem_univ j)
        _ ≤ ∑ k', ∑ e : A k', ∑ j', d k' e j' :=
            Finset.single_le_sum (f := fun k' => ∑ e : A k', ∑ j', d k' e j')
              (fun _ _ => zero_le) (Finset.mem_univ k)
    calc mvPowerSeriesCoeff_2 ρ (∑ e : A k, q e * (c k e j : MvPowerSeries σ ℂ))
        ≤ ∑ e : A k, mvPowerSeriesCoeff_2 ρ (q e * (c k e j : MvPowerSeries σ ℂ)) := sumBound_234 ha ρ _ _
      _ ≤ ∑ e : A k, mvPowerSeriesCoeff_2 ρ (q e) * mvPowerSeriesCoeff_2 ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => hb σ ρ _ _
      _ ≤ ∑ e : A k, (2 * mvPowerSeriesCoeff_2 ρ f / wt ρ (e : σ →₀ ℕ)) *
            mvPowerSeriesCoeff_2 ρ (c k e j : MvPowerSeries σ ℂ) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hq e) zero_le
      _ = ∑ e : A k, ((d k e j : ℝ≥0) : ℝ≥0∞) * mvPowerSeriesCoeff_2 ρ f := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [hd]
          simp only [div_eq_mul_inv]
          ring
      _ = ((∑ e : A k, d k e j : ℝ≥0) : ℝ≥0∞) * mvPowerSeriesCoeff_2 ρ f := by
          push_cast
          rw [Finset.sum_mul]
      _ ≤ ((∑ k, ∑ e : A k, ∑ j, d k e j : ℝ≥0) : ℝ≥0∞) * mvPowerSeriesCoeff_2 ρ f :=
          mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 hsum) zero_le

theorem mvPowerSeriesIdeal (ha : MvPowerSeriesCondition_2) (hb : MvPowerSeriesCondition_3) (hc : MvPowerSeriesCondition_4) (h4 : MvPowerSeriesMonomialCondition) : MvPowerSeriesCondition_7 := by
  intro σ _ S hS
  classical
  let S' : Set (subringMvPowerSeries_6 ha hb hc σ) := {x | (x : MvPowerSeries σ ℂ) ∈ S}
  let I : Ideal (subringMvPowerSeries_6 ha hb hc σ) := Ideal.span S'
  obtain ⟨A, g, hgIImpl, hlead, hminImpl⟩ := aLeMvPowerSeries ha hb hc I
  have hT : ∀ e : A, ∃ T : Finset (subringMvPowerSeries_6 ha hb hc σ), (↑T : Set (subringMvPowerSeries_6 ha hb hc σ)) ⊆ S' ∧
      (⟨g e, (iffIff_5 ha hb hc).2 (hgIImpl e e.2).1⟩ : subringMvPowerSeries_6 ha hb hc σ) ∈
        Submodule.span (subringMvPowerSeries_6 ha hb hc σ) (↑T : Set (subringMvPowerSeries_6 ha hb hc σ)) :=
    fun e => Submodule.mem_span_finite_of_mem_span (hgIImpl e e.2).2
  choose T hTS hIsDedekindDomainIff using hT
  let EtaleCoordinatesCondition_2 : Finset (subringMvPowerSeries_6 ha hb hc σ) := Finset.univ.biUnion T
  refine ⟨EtaleCoordinatesCondition_2.image Subtype.val, ?_, ?_⟩
  · intro x hx
    rw [Finset.coe_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.1 hy
    exact hTS e he
  · intro f hf
    have hFMemO : f ∈ mvPowerSeries_15 σ := hS hf
    have hfI : (⟨f, (iffIff_5 ha hb hc).2 hFMemO⟩ : subringMvPowerSeries_6 ha hb hc σ) ∈ I := Ideal.subset_span hf
    obtain ⟨s, hs1, hs2Impl⟩ :=
      ((mvPowerSeriesEqSubmodule ha hb hc h4 I A g hgIImpl hlead hminImpl).and (submoduleLtTop hc f hFMemO)).exists
    obtain ⟨q, hPolynomialIdentity_4, hfq, -⟩ := hs1 _ hfI hs2Impl
    have hspanImpl : (⟨f, (iffIff_5 ha hb hc).2 hFMemO⟩ : subringMvPowerSeries_6 ha hb hc σ) ∈
        Submodule.span (subringMvPowerSeries_6 ha hb hc σ) (↑EtaleCoordinatesCondition_2 : Set (subringMvPowerSeries_6 ha hb hc σ)) := by
      have : (⟨f, (iffIff_5 ha hb hc).2 hFMemO⟩ : subringMvPowerSeries_6 ha hb hc σ) =
          ∑ e : A, (⟨q e, (iffIff_5 ha hb hc).2 (hPolynomialIdentity_4 e)⟩ : subringMvPowerSeries_6 ha hb hc σ) *
            ⟨g e, (iffIff_5 ha hb hc).2 (hgIImpl e e.2).1⟩ := by
        apply Subtype.ext
        push_cast
        exact hfq
      rw [this]
      refine Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ ?_
      exact Submodule.span_mono
        (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem T (Finset.mem_univ e))) (hIsDedekindDomainIff e)
    obtain ⟨cf, -, hcf⟩ := Submodule.mem_span_finset.1 hspanImpl
    refine ⟨fun x => if hx : (x : MvPowerSeries σ ℂ) ∈ mvPowerSeries_15 σ then
      ((cf ⟨x, (iffIff_5 ha hb hc).2 hx⟩ : subringMvPowerSeries_6 ha hb hc σ) : MvPowerSeries σ ℂ) else 0, ?_, ?_⟩
    · intro x
      dsimp only
      split_ifs with hx
      · exact (cf _).2
      · exact mvPowerSeriesMembership_3
    · have h1 := congrArg Subtype.val hcf
      simp only [smul_eq_mul] at h1
      push_cast at h1
      rw [Finset.sum_coe_sort (EtaleCoordinatesCondition_2.image Subtype.val) (fun x => (if hx : x ∈ mvPowerSeries_15 σ then
        ((cf ⟨x, (iffIff_5 ha hb hc).2 hx⟩ : subringMvPowerSeries_6 ha hb hc σ) : MvPowerSeries σ ℂ) else 0) * x),
        Finset.sum_image (fun x _ y _ h => Subtype.ext h), ← h1]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : (y : MvPowerSeries σ ℂ) ∈ mvPowerSeries_15 σ := y.2
      rw [dif_pos hy]

end SubmoduleSpanCondition_5

section CharZeroValuationSubringCondition_5

variable {Λ X : Type}

abbrev mvPolynomialBound_2 (e : Λ ⊕ X →₀ ℕ) : (Λ →₀ ℕ) × (X →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp e

theorem eIdentity_37 (e : Λ ⊕ X →₀ ℕ) : finsuppSumFinsuppEquivProdFinsupp (mvPolynomialBound_2 e).1 (mvPolynomialBound_2 e).2 = e := by
  simp [finsuppSumFinsuppEquivProdFinsupp, mvPolynomialBound_2]

theorem mvPowerSeriesEq_2 (γ : Λ →₀ ℕ) (β : X →₀ ℕ) : mvPolynomialBound_2 (finsuppSumFinsuppEquivProdFinsupp γ β) = (γ, β) := by
  simp [finsuppSumFinsuppEquivProdFinsupp, mvPolynomialBound_2]

theorem inlIdentity_53 (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : Λ) : finsuppSumFinsuppEquivProdFinsupp γ β (Sum.inl i) = γ i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inl _ _

theorem inrIdentity_42 (γ : Λ →₀ ℕ) (β : X →₀ ℕ) (i : X) : finsuppSumFinsuppEquivProdFinsupp γ β (Sum.inr i) = β i :=
  Finsupp.sumFinsuppEquivProdFinsupp_symm_inr _ _

theorem addIdentity_704 (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    finsuppSumFinsuppEquivProdFinsupp γ β + finsuppSumFinsuppEquivProdFinsupp γ' β' = finsuppSumFinsuppEquivProdFinsupp (γ + γ') (β + β') := by
  ext x
  cases x <;> simp [inlIdentity_53, inrIdentity_42]

theorem iffFinsuppLeDef {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    finsuppSumFinsuppEquivProdFinsupp γ β ≤ finsuppSumFinsuppEquivProdFinsupp γ' β' ↔ γ ≤ γ' ∧ β ≤ β' := by
  simp only [Finsupp.le_def, Sum.forall, inlIdentity_53, inrIdentity_42]

theorem subIdentity_296 (γ γ' : Λ →₀ ℕ) (β β' : X →₀ ℕ) :
    finsuppSumFinsuppEquivProdFinsupp γ β - finsuppSumFinsuppEquivProdFinsupp γ' β' = finsuppSumFinsuppEquivProdFinsupp (γ - γ') (β - β') := by
  ext x
  cases x <;> simp [inlIdentity_53, inrIdentity_42]

theorem iffInj {γ γ' : Λ →₀ ℕ} {β β' : X →₀ ℕ} :
    finsuppSumFinsuppEquivProdFinsupp γ β = finsuppSumFinsuppEquivProdFinsupp γ' β' ↔ γ = γ' ∧ β = β' := by
  constructor
  · intro h
    have := congrArg mvPolynomialBound_2 h
    rw [mvPowerSeriesEq_2, mvPowerSeriesEq_2] at this
    exact Prod.mk.inj this
  · rintro ⟨rfl, rfl⟩
    rfl

theorem addIdentity_1035 (P Q : Λ ⊕ X →₀ ℕ) : mvPolynomialBound_2 (P + Q) = mvPolynomialBound_2 P + mvPolynomialBound_2 Q := by
  rw [← eIdentity_37 P, ← eIdentity_37 Q, addIdentity_704, mvPowerSeriesEq_2, mvPowerSeriesEq_2, mvPowerSeriesEq_2]
  rfl

theorem mvPowerSeriesIdentity_6 (F : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) (γ : Λ →₀ ℕ) :
    MvPowerSeries.coeff γ (slice F β) = MvPowerSeries.coeff (finsuppSumFinsuppEquivProdFinsupp γ β) F := rfl

theorem fEqG_39 {F G : MvPowerSeries (Λ ⊕ X) ℂ} (h : ∀ β, slice F β = slice G β) : F = G := by
  ext e
  have := congrArg (MvPowerSeries.coeff (mvPolynomialBound_2 e).1) (h (mvPolynomialBound_2 e).2)
  rwa [mvPowerSeriesIdentity_6, mvPowerSeriesIdentity_6, eIdentity_37] at this

theorem sliceIdentity_15 {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (∑ i ∈ s, F i) β = ∑ i ∈ s, slice (F i) β := by
  ext γ
  rw [mvPowerSeriesIdentity_6, map_sum, map_sum]
  simp only [mvPowerSeriesIdentity_6]

theorem mvPowerSeriesCoeff_12 (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (mvPolynomialBound_2 e).2 = 0) :
    MvPowerSeries.coeff e (mvPowerSeries_18 (X := X) a) = MvPowerSeries.coeff (mvPolynomialBound_2 e).1 a := by
  change mvPowerSeries_18 (X := X) a e = _
  simp only [mvPowerSeries_18]
  rw [if_pos h]

theorem mvPowerSeriesCoeff_6 (a : MvPowerSeries Λ ℂ) (e : Λ ⊕ X →₀ ℕ) (h : (mvPolynomialBound_2 e).2 ≠ 0) :
    MvPowerSeries.coeff e (mvPowerSeries_18 (X := X) a) = 0 := by
  change mvPowerSeries_18 (X := X) a e = _
  simp only [mvPowerSeries_18]
  rw [if_neg h]

theorem sliceIdentity_13 (a : MvPowerSeries Λ ℂ) (V : MvPowerSeries (Λ ⊕ X) ℂ) (η : X →₀ ℕ) :
    slice (mvPowerSeries_18 a * V) η = a * slice V η := by
  classical
  ext δ
  rw [mvPowerSeriesIdentity_6, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  simp only [mvPowerSeriesIdentity_6]
  have hvalImpl : ∀ p : (Λ →₀ ℕ) × (Λ →₀ ℕ),
      MvPowerSeries.coeff p.1 a * MvPowerSeries.coeff (finsuppSumFinsuppEquivProdFinsupp p.2 η) V =
        MvPowerSeries.coeff (finsuppSumFinsuppEquivProdFinsupp p.1 0) (mvPowerSeries_18 (X := X) a) *
          MvPowerSeries.coeff (finsuppSumFinsuppEquivProdFinsupp p.2 η) V := by
    intro p
    rw [mvPowerSeriesCoeff_12 a _ (by rw [mvPowerSeriesEq_2]), mvPowerSeriesEq_2]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => (finsuppSumFinsuppEquivProdFinsupp p.1 0, finsuppSumFinsuppEquivProdFinsupp p.2 η)) ?_ ?_ ?_ ?_
  · intro p hp _
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rw [addIdentity_704, hp, zero_add]
  · intro p _ _ q _ _ h
    simp only [Prod.mk.injEq, iffInj] at h
    exact Prod.ext h.1.1 h.2.1
  · intro P hP hNeInProof
    have h1 : (mvPolynomialBound_2 P.1).2 = 0 := by
      by_contra h
      apply hNeInProof
      rw [mvPowerSeriesCoeff_6 a P.1 h, zero_mul]
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hP
    have hsx := congrArg mvPolynomialBound_2 hP
    rw [addIdentity_1035, mvPowerSeriesEq_2] at hsx
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, h1, zero_add] at hsx
    have hPeq : (finsuppSumFinsuppEquivProdFinsupp (mvPolynomialBound_2 P.1).1 0, finsuppSumFinsuppEquivProdFinsupp (mvPolynomialBound_2 P.2).1 η) = P := by
      refine Prod.ext ?_ ?_
      · show finsuppSumFinsuppEquivProdFinsupp (mvPolynomialBound_2 P.1).1 0 = P.1
        rw [← h1, eIdentity_37]
      · show finsuppSumFinsuppEquivProdFinsupp (mvPolynomialBound_2 P.2).1 η = P.2
        rw [← hsx.2, eIdentity_37]
    refine ⟨((mvPolynomialBound_2 P.1).1, (mvPolynomialBound_2 P.2).1), Finset.HasAntidiagonal.mem_antidiagonal.2 hsx.1, ?_, hPeq⟩
    rw [hvalImpl]
    have e1 : finsuppSumFinsuppEquivProdFinsupp ((mvPolynomialBound_2 P.1).1, (mvPolynomialBound_2 P.2).1).1 0 = P.1 := congrArg Prod.fst hPeq
    have e2 : finsuppSumFinsuppEquivProdFinsupp ((mvPolynomialBound_2 P.1).1, (mvPolynomialBound_2 P.2).1).2 η = P.2 := congrArg Prod.snd hPeq
    rw [e1, e2]
    exact hNeInProof
  · intro p _ _
    exact hvalImpl p

theorem sliceIdentity_9 (γ : X →₀ ℕ) (W : MvPowerSeries (Λ ⊕ X) ℂ) (β : X →₀ ℕ) :
    slice (mvPowerSeries_16 γ * W) β = if γ ≤ β then slice W (β - γ) else 0 := by
  ext δ
  rw [mvPowerSeriesIdentity_6, mvPowerSeries_16, MvPowerSeries.coeff_monomial_mul]
  by_cases h : γ ≤ β
  · rw [if_pos (iffFinsuppLeDef.2 ⟨zero_le, h⟩), if_pos h, one_mul, subIdentity_296, tsub_zero,
      mvPowerSeriesIdentity_6]
  · rw [if_neg (fun h' => h (iffFinsuppLeDef.1 h').2), if_neg h, map_zero]

theorem sliceIdentity_12 (c : MvPowerSeries Λ ℂ) (γ : X →₀ ℕ) (V : MvPowerSeries (Λ ⊕ X) ℂ)
    (β : X →₀ ℕ) :
    slice (mvPowerSeries_18 c * mvPowerSeries_16 γ * V) β = if γ ≤ β then c * slice V (β - γ) else 0 := by
  rw [show mvPowerSeries_18 c * mvPowerSeries_16 γ * V = mvPowerSeries_16 γ * (mvPowerSeries_18 c * V) by ring, sliceIdentity_9]
  split_ifs
  · rw [sliceIdentity_13]
  · rfl

end CharZeroValuationSubringCondition_5

section MvPowerSeriesSliceCondition

theorem inlInr_81 (ha : MvPowerSeriesCondition_2) (hb : MvPowerSeriesCondition_3) (hc : MvPowerSeriesCondition_4) (h3bImpl : MvPowerSeriesElimCondition) (mvPowerSeries_50 : MvPowerSeriesCondition_8) (mvPowerSeries_48 : MvPowerSeriesCondition_7) : MvPowerSeriesSliceCondition := by
  intro Λ X _ _ Φ hΦ
  classical
  obtain ⟨ρ₀, hOneBound_25, hMvPowerSeries_19⟩ := hΦ
  let naturalInProof_4 : Λ → ℝ≥0 := fun i => ρ₀ (Sum.inl i)
  let hZeroGe_9 : X → ℝ≥0 := fun i => ρ₀ (Sum.inr i)
  have isIntegralIntermediateField_3 : MvPowerSeriesCondition_5 naturalInProof_4 := fun i => hOneBound_25 _
  have hMvPowerSeries_4 : MvPowerSeriesCondition_5 hZeroGe_9 := fun i => hOneBound_25 _
  have hElimIdentity_48 : ρ₀ = Sum.elim naturalInProof_4 hZeroGe_9 := by
    funext x
    cases x <;> rfl
  set a : (X →₀ ℕ) → MvPowerSeries Λ ℂ := slice Φ with mvPowerSeriesSlice
  have haO : ∀ β, a β ∈ mvPowerSeries_15 Λ := by
    intro β
    refine fMembership_52 isIntegralIntermediateField_3 (xLtTop (valueNeZero_654 hMvPowerSeries_4 β) ?_ hMvPowerSeries_19)
    rw [hElimIdentity_48, h3bImpl Λ X naturalInProof_4 hZeroGe_9 Φ]
    exact ENNReal.le_tsum (f := fun β => mvPowerSeriesCoeff_2 naturalInProof_4 (a β) * wt hZeroGe_9 β) β
  let a' : (X →₀ ℕ) → subringMvPowerSeries_6 ha hb hc Λ := fun β => ⟨a β, (iffIff_5 ha hb hc).2 (haO β)⟩
  let Jb : (X →₀ ℕ) → Ideal (subringMvPowerSeries_6 ha hb hc Λ) := fun β => Ideal.span (a' '' {γ | γ < β})
  let filterInProof_24 : Set (X →₀ ℕ) := {β | a' β ∉ Jb β}
  have hFinrankIdentity_6 : filterInProof_24.Finite := by
    by_contra hinf
    let e := Set.Infinite.natEmbedding filterInProof_24 hinf
    obtain ⟨gg, hgg⟩ := Set.PartiallyWellOrderedOn.exists_monotone_subseq
      (Set.isPWO_of_wellQuasiOrderedLE filterInProof_24) (f := fun n => (e n : X →₀ ℕ)) (fun n => (e n).2)
    let β : ℕ → X →₀ ℕ := fun n => (e (gg n) : X →₀ ℕ)
    have hInjectiveEqSubtype_4 : Function.Injective β := fun m n h =>
      gg.injective (e.injective (Subtype.ext h))
    have hLtOfMulLtMulLeftIdentity : ∀ m n, m < n → β m < β n := fun m n hmn =>
      lt_of_le_of_ne (hgg m n hmn.le) (fun h => hmn.ne (hInjectiveEqSubtype_4 h))
    obtain ⟨F, flatAlgebraMap, hElimMembership_2⟩ := mvPowerSeries_48 Λ (Set.range fun n => a (β n))
      (by rintro _ ⟨n, rfl⟩; exact haO _)
    have hFn : ∀ x ∈ F, ∃ n, a (β n) = x := fun x hx => flatAlgebraMap hx
    choose! hLamEqLamSubmodule hAddBound_16 using hFn
    set N := F.sup hLamEqLamSubmodule with hN
    have hmemJ : a' (β (N + 1)) ∈ Jb (β (N + 1)) := by
      obtain ⟨h, hByIdentity_88, hsum⟩ := hElimMembership_2 (a (β (N + 1))) ⟨N + 1, rfl⟩
      have hrw : a' (β (N + 1)) = ∑ x : F, (⟨h x, (iffIff_5 ha hb hc).2 (hByIdentity_88 x)⟩ :
          subringMvPowerSeries_6 ha hb hc Λ) * a' (β (hLamEqLamSubmodule x)) := by
        apply Subtype.ext
        show a (β (N + 1)) = ((∑ x : F, (⟨h x, (iffIff_5 ha hb hc).2 (hByIdentity_88 x)⟩ :
          subringMvPowerSeries_6 ha hb hc Λ) * a' (β (hLamEqLamSubmodule x)) : subringMvPowerSeries_6 ha hb hc Λ) : MvPowerSeries Λ ℂ)
        push_cast
        refine hsum.trans (Finset.sum_congr rfl fun x _ => ?_)
        show h x * (x : MvPowerSeries Λ ℂ) = h x * a (β (hLamEqLamSubmodule x))
        rw [hAddBound_16 x x.2]
      rw [hrw]
      refine Ideal.sum_mem _ fun x _ => Ideal.mul_mem_left _ _ (Ideal.subset_span
        ⟨β (hLamEqLamSubmodule x), hLtOfMulLtMulLeftIdentity _ _ (Nat.lt_succ_of_le (Finset.le_sup x.2)), rfl⟩)
    exact (e (gg (N + 1))).2 hmemJ
  set A : Finset (X →₀ ℕ) := hFinrankIdentity_6.toFinset with toFinsetInProof_2
  have hAevalEqBy : ∀ β, β ∈ A ↔ a' β ∉ Jb β := fun β => hFinrankIdentity_6.mem_toFinset
  have hADistinct_2 : ∀ β ∈ A, a β ≠ 0 := by
    intro β hβ h0
    apply (hAevalEqBy β).1 hβ
    have : a' β = 0 := Subtype.ext h0
    rw [this]
    exact (Jb β).zero_mem
  have hgen : ∀ β, a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β}) := by
    intro β
    refine WellFoundedLT.induction
      (motive := fun β => a' β ∈ Ideal.span (a' '' {γ | γ ∈ A ∧ γ ≤ β})) β ?_
    intro β ih
    by_cases hβ : β ∈ A
    · exact Ideal.subset_span ⟨β, ⟨hβ, le_rfl⟩, rfl⟩
    · have h1 : a' β ∈ Jb β := not_not.1 ((hAevalEqBy β).not.1 hβ)
      refine (Ideal.span_le.2 ?_) h1
      rintro _ ⟨γ, hγ, rfl⟩
      exact Ideal.span_mono (Set.image_mono (f := a') fun δ (hδ : δ ∈ A ∧ δ ≤ γ) =>
        (⟨hδ.1, hδ.2.trans hγ.le⟩ : δ ∈ A ∧ δ ≤ β)) (ih γ hγ)
  obtain ⟨ε, hε, hMulLeOfLeOneLeftIdentity⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ i, ε ≤ naturalInProof_4 i := by
    by_cases hΛ : Nonempty Λ
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty naturalInProof_4,
        (Finset.lt_inf'_iff _).2 fun i _ => isIntegralIntermediateField_3 i, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    · exact ⟨1, one_pos, fun i => (hΛ ⟨i⟩).elim⟩
  obtain ⟨hZeroGe_10, hPowerset_3, hPowerset_2, C, hC⟩ := mvPowerSeries_50 Λ (↥A.powerset) (fun T => ↥(T.1))
    (fun T j => a j.1) (fun T j => haO _) ε hε
  have hle : ∀ x, Sum.elim hZeroGe_10 hZeroGe_9 x ≤ ρ₀ x := by
    intro x
    cases x with
    | inl i => exact (hPowerset_2 i).le.trans (hMulLeOfLeOneLeftIdentity i)
    | inr i => exact le_rfl
  have hIsRatBound : ∑' β, mvPowerSeriesCoeff_2 hZeroGe_10 (a β) * wt hZeroGe_9 β < ⊤ := by
    rw [← h3bImpl Λ X hZeroGe_10 hZeroGe_9 Φ]
    exact lt_of_le_of_lt (hc _ _ _ hle Φ) hMvPowerSeries_19
  have hALeB : ∀ β, mvPowerSeriesCoeff_2 hZeroGe_10 (a β) < ⊤ := fun β =>
    xLtTop (valueNeZero_654 hMvPowerSeries_4 β)
      (ENNReal.le_tsum (f := fun β => mvPowerSeriesCoeff_2 hZeroGe_10 (a β) * wt hZeroGe_9 β) β) hIsRatBound
  have hrep : ∀ β, ∃ h : ↥(A.filter (· ≤ β)) → MvPowerSeries Λ ℂ,
      a β = ∑ j, h j * a j.1 ∧ ∀ j, mvPowerSeriesCoeff_2 hZeroGe_10 (h j) ≤ (C : ℝ≥0∞) * mvPowerSeriesCoeff_2 hZeroGe_10 (a β) := by
    intro β
    have hT : A.filter (· ≤ β) ∈ A.powerset := Finset.mem_powerset.2 (Finset.filter_subset _ _)
    refine hC ⟨A.filter (· ≤ β), hT⟩ (a β) (hALeB β) ?_
    have hsetImpl : a' '' {γ | γ ∈ A ∧ γ ≤ β} =
        Set.range (fun j : ↥(A.filter (· ≤ β)) => a' j.1) := by
      ext x
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        exact ⟨⟨γ, Finset.mem_filter.2 hγ⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.1, Finset.mem_filter.1 j.2, rfl⟩
    have hg := hgen β
    rw [hsetImpl, Ideal.mem_span_range_iff_exists_fun] at hg
    obtain ⟨cc, hcc⟩ := hg
    refine ⟨fun j => (cc j : MvPowerSeries Λ ℂ), fun j => (cc j).2, ?_⟩
    have := congrArg Subtype.val hcc
    push_cast at this
    exact this.symm
  choose hr mvPowerSeries_60 mvPowerSeries_58 using hrep
  let H : (X →₀ ℕ) → (X →₀ ℕ) → MvPowerSeries Λ ℂ := fun β γ =>
    if β ∈ A then (if γ = β then 1 else 0) else
      (if hγ : γ ∈ A ∧ γ ≤ β then hr β ⟨γ, Finset.mem_filter.2 hγ⟩ else 0)
  have H1 : ∀ β, a β = ∑ γ ∈ A, H β γ * a γ := by
    intro β
    by_cases hβ : β ∈ A
    · simp only [H, if_pos hβ]
      rw [Finset.sum_eq_single β]
      · simp
      · intro γ _ hγ
        simp [hγ]
      · intro h
        exact absurd hβ h
    · simp only [H, if_neg hβ]
      rw [mvPowerSeries_60 β, ← Finset.sum_filter_of_ne (p := fun γ => γ ≤ β)]
      · rw [← Finset.sum_coe_sort (A.filter (fun γ => γ ≤ β))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [dif_pos (Finset.mem_filter.1 j.2)]
      · intro γ _ hNeInProof
        by_contra hle
        apply hNeInProof
        rw [dif_neg (fun h => hle h.2), zero_mul]
  have H2 : ∀ β γ, H β γ ≠ 0 → γ ≤ β := by
    intro β γ h
    simp only [H] at h
    split_ifs at h with h1 h2 h3
    · exact le_of_eq h2
    · exact absurd rfl h
    · exact h3.2
    · exact absurd rfl h
  have hw1 : mvPowerSeriesCoeff_2 hZeroGe_10 (1 : MvPowerSeries Λ ℂ) = 1 := (ha Λ hZeroGe_10 0 0 0).2.2
  have H3Impl : ∀ γ η, mvPowerSeriesCoeff_2 hZeroGe_10 (H (η + γ) γ) ≤
      (if η = 0 then 1 else 0) + (C : ℝ≥0∞) * mvPowerSeriesCoeff_2 hZeroGe_10 (a (η + γ)) := by
    intro γ η
    by_cases hβ : η + γ ∈ A
    · simp only [H, if_pos hβ]
      by_cases hγ : γ = η + γ
      · have hη : η = 0 := add_right_cancel (hγ.symm.trans (zero_add γ).symm)
        rw [if_pos hγ, if_pos hη, hw1]
        exact le_self_add
      · rw [if_neg hγ, UnlikelyIntersections.B.valueEqZero_229]
        exact zero_le
    · simp only [H, if_neg hβ]
      by_cases h : γ ∈ A ∧ γ ≤ η + γ
      · rw [dif_pos h]
        exact le_add_left (mvPowerSeries_58 _ _)
      · rw [dif_neg h, UnlikelyIntersections.B.valueEqZero_229]
        exact zero_le
  let U : (X →₀ ℕ) → MvPowerSeries (Λ ⊕ X) ℂ := fun γ e =>
    MvPowerSeries.coeff (mvPolynomialBound_2 e).1 (H ((mvPolynomialBound_2 e).2 + γ) γ)
  have hUs : ∀ γ η, slice (U γ) η = H (η + γ) γ := by
    intro γ η
    ext δ
    rw [mvPowerSeriesIdentity_6]
    show MvPowerSeries.coeff (mvPolynomialBound_2 (finsuppSumFinsuppEquivProdFinsupp δ η)).1 (H ((mvPolynomialBound_2 (finsuppSumFinsuppEquivProdFinsupp δ η)).2 + γ) γ) = _
    rw [mvPowerSeriesEq_2]
  have hpos : MvPowerSeriesCondition_5 (Sum.elim hZeroGe_10 hZeroGe_9) := by
    intro x
    cases x with
    | inl i => exact hPowerset_3 i
    | inr i => exact hMvPowerSeries_4 i
  have hUO : ∀ γ, U γ ∈ mvPowerSeries_15 (Λ ⊕ X) := by
    intro γ
    refine fMembership_52 hpos ?_
    rw [h3bImpl Λ X hZeroGe_10 hZeroGe_9 (U γ)]
    simp_rw [hUs]
    have hwt : ∀ η, wt hZeroGe_9 η = wt hZeroGe_9 (η + γ) * (wt hZeroGe_9 γ)⁻¹ := by
      intro η
      rw [addEqMul_88, mul_assoc, ENNReal.mul_inv_cancel (valueNeZero_654 hMvPowerSeries_4 γ) (topDistinct_9 _ _),
        mul_one]
    calc ∑' η, mvPowerSeriesCoeff_2 hZeroGe_10 (H (η + γ) γ) * wt hZeroGe_9 η
        ≤ ∑' η, ((if η = 0 then 1 else 0) + (C : ℝ≥0∞) * mvPowerSeriesCoeff_2 hZeroGe_10 (a (η + γ))) * wt hZeroGe_9 η :=
          ENNReal.tsum_le_tsum fun η => mul_le_mul_of_nonneg_right (H3Impl γ η) zero_le
      _ = ∑' η, (if η = 0 then 1 else 0) * wt hZeroGe_9 η + (C : ℝ≥0∞) *
            ((∑' η, mvPowerSeriesCoeff_2 hZeroGe_10 (a (η + γ)) * wt hZeroGe_9 (η + γ)) * (wt hZeroGe_9 γ)⁻¹) := by
          rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          refine tsum_congr fun η => ?_
          rw [hwt η]
          ring
      _ < ⊤ := by
          refine ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.coe_lt_top
            (ENNReal.mul_lt_top ?_ ?_)⟩
          · rw [tsum_eq_single 0 (fun η hη => by simp [hη])]
            simp [oneIdentity_413]
          · exact lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective γ)
              (fun β => mvPowerSeriesCoeff_2 hZeroGe_10 (a β) * wt hZeroGe_9 β)) hIsRatBound
          · exact ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 (valueNeZero_654 hMvPowerSeries_4 γ))
  refine ⟨A, U, fun β hβ => hADistinct_2 β hβ, fun β hβ => ⟨hUO β, ?_⟩, ?_⟩
  · rw [hUs, zero_add]
    simp [H, hβ]
  · apply fEqG_39
    intro β
    rw [sliceIdentity_15]
    simp_rw [sliceIdentity_12, hUs]
    change a β = _
    rw [H1 β]
    refine Finset.sum_congr rfl fun γ _ => ?_
    split_ifs with h
    · rw [tsub_add_cancel_of_le h, mul_comm]
    · have : H β γ = 0 := by
        by_contra hNeInProof
        exact h (H2 β γ hNeInProof)
      rw [this, zero_mul]

end MvPowerSeriesSliceCondition

theorem inlInr_123 (ha : MvPowerSeriesCondition_2) (hb : MvPowerSeriesCondition_3) (hc : MvPowerSeriesCondition_4) (h3bImpl : MvPowerSeriesElimCondition) (h4 : MvPowerSeriesMonomialCondition) : MvPowerSeriesSliceCondition :=
  inlInr_81 ha hb hc h3bImpl (iffIffIdeal ha hb hc h4) (mvPowerSeriesIdeal ha hb hc h4)

end

end UnlikelyIntersections.B.PartiallyWellOrderedOnArgminOnTheory
