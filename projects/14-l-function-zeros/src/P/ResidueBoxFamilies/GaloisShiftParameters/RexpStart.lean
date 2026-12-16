module

public import P.ResidueBoxFamilies.GaloisShiftParameters.PowerSeriesCondition
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace ArtinLSeries.SubTranscendentalCondition

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

noncomputable def iicRexp_2 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f g : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊rexp T⌋₊ with p.Prime ∧ K0 < p,
    ∑ j ∈ Finset.Icc 1 ⌊T / Real.log p⌋₊,
      Real.log p * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, f τ (u - j * Real.log p) * g (c ^ j * τ) u * rexp (-u)

theorem artinLSeriesEqIicRexp (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) :
    ArtinLSeries.iicRexp sh K0 T f = iicRexp_2 sh K0 T f f := rfl

def lamInProof (f : G → ℝ → ℝ) : Prop :=
  ∀ τ, Measurable (f τ) ∧ ∃ C : ℝ, ∀ u, |f τ u| ≤ C

theorem filterMemLam_2 : lamInProof (0 : G → ℝ → ℝ) :=
  fun _ => ⟨measurable_const, 0, fun _ => by simp⟩

theorem lamInProof.add {f g : G → ℝ → ℝ} (hf : lamInProof f) (hg : lamInProof g) : lamInProof (f + g) := by
  intro τ
  obtain ⟨hf1, C, hC⟩ := hf τ
  obtain ⟨hg1, D, hD⟩ := hg τ
  refine ⟨hf1.add hg1, C + D, fun u => ?_⟩
  simp only [Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (hC u) (hD u))

theorem lamInProof.smul {f : G → ℝ → ℝ} (c : ℝ) (hf : lamInProof f) : lamInProof (c • f) := by
  intro τ
  obtain ⟨hf1, C, hC⟩ := hf τ
  refine ⟨hf1.const_mul c, |c| * C, fun u => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg c)

theorem lamGtSum {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ) (hf : ∀ i ∈ s, lamInProof (f i)) :
    lamInProof (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (filterMemLam_2 : lamInProof (0 : G → ℝ → ℝ))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem intervalIntegrableVolume {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ}
    (hC : ∀ u, |h u| ≤ C) (a b : ℝ) : IntervalIntegrable h volume a b := by
  have hi : IntegrableOn h (Set.uIoc a b) volume := by
    refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne
      hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hC u
  exact (intervalIntegrable_iff).2 hi

theorem intervalIntegrableGtRexp {f g : G → ℝ → ℝ} (hf : lamInProof f) (hg : lamInProof g) (τ τ' : G)
    (a T : ℝ) : IntervalIntegrable (fun u => f τ (u - a) * g τ' u * rexp (-u)) volume 0 T := by
  obtain ⟨hf1, C, hC⟩ := hf τ
  obtain ⟨hg1, D, hD⟩ := hg τ'
  have hm : Measurable (fun u => f τ (u - a) * g τ' u) := by fun_prop
  have h1 : IntervalIntegrable (fun u => f τ (u - a) * g τ' u) volume 0 T :=
    intervalIntegrableVolume hm (C := C * D) (fun u => by
      rw [abs_mul]
      exact mul_le_mul (hC _) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))) 0 T
  exact h1.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn

theorem intervalIntegrableGtRexp_2 {f : G → ℝ → ℝ} (hf : lamInProof f) (τ : G) (T : ℝ) :
    IntervalIntegrable (fun u => f τ u * rexp (-u)) volume 0 T := by
  obtain ⟨hf1, C, hC⟩ := hf τ
  exact (intervalIntegrableVolume hf1 hC 0 T).mul_continuousOn
    (Real.continuous_exp.comp continuous_neg).continuousOn

theorem iicRexpEqZero_3 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (g : G → ℝ → ℝ) :
    iicRexp_2 sh K0 T 0 g = 0 := by
  simp [iicRexp_2]

theorem iicRexpEqZero_2 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (f : G → ℝ → ℝ) :
    iicRexp_2 sh K0 T f 0 = 0 := by
  simp [iicRexp_2]

theorem iicRexpIdentity_7 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {f f' g : G → ℝ → ℝ}
    (hf : lamInProof f) (hf' : lamInProof f') (hg : lamInProof g) :
    iicRexp_2 sh K0 T (f + f') g = iicRexp_2 sh K0 T f g + iicRexp_2 sh K0 T f' g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, (f + f') τ (u - a) * g τ' u * rexp (-u)) =
        (∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u)) +
          ∫ u in (0 : ℝ)..T, f' τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_add (intervalIntegrableGtRexp hf hg τ τ' a T)
      (intervalIntegrableGtRexp hf' hg τ τ' a T)]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  simp only [iicRexp_2, key, mul_add, Finset.sum_add_distrib]

theorem iicRexpIdentity_6 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {f g g' : G → ℝ → ℝ}
    (hf : lamInProof f) (hg : lamInProof g) (hg' : lamInProof g') :
    iicRexp_2 sh K0 T f (g + g') = iicRexp_2 sh K0 T f g + iicRexp_2 sh K0 T f g' := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, f τ (u - a) * (g + g') τ' u * rexp (-u)) =
        (∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u)) +
          ∫ u in (0 : ℝ)..T, f τ (u - a) * g' τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_add (intervalIntegrableGtRexp hf hg τ τ' a T)
      (intervalIntegrableGtRexp hf hg' τ τ' a T)]
    congr 1
    funext u
    simp only [Pi.add_apply]
    ring
  simp only [iicRexp_2, key, mul_add, Finset.sum_add_distrib]

theorem iicRexpIdentity_4 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → G → ℝ → ℝ) (hf : ∀ i ∈ s, lamInProof (f i)) {g : G → ℝ → ℝ} (hg : lamInProof g) :
    iicRexp_2 sh K0 T (∑ i ∈ s, f i) g = ∑ i ∈ s, iicRexp_2 sh K0 T (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iicRexpEqZero_3]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, lamInProof (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      iicRexpIdentity_7 sh K0 T (hf a (Finset.mem_insert_self a s)) (lamGtSum s f hs) hg, ih hs]

theorem iicRexpIdentity_2 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {ι : Type*} (s : Finset ι)
    {f : G → ℝ → ℝ} (hf : lamInProof f) (g : ι → G → ℝ → ℝ) (hg : ∀ i ∈ s, lamInProof (g i)) :
    iicRexp_2 sh K0 T f (∑ i ∈ s, g i) = ∑ i ∈ s, iicRexp_2 sh K0 T f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iicRexpEqZero_2]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, lamInProof (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      iicRexpIdentity_6 sh K0 T hf (hg a (Finset.mem_insert_self a s)) (lamGtSum s g hs), ih hs]

theorem iicRexpIdentity_5 (sh : G → ℕ → ℝ) (K0 : ℕ) (T c : ℝ) (f g : G → ℝ → ℝ) :
    iicRexp_2 sh K0 T (c • f) g = c * iicRexp_2 sh K0 T f g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, (c • f) τ (u - a) * g τ' u * rexp (-u)) =
        c * ∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [iicRexp_2, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun τ _ => by ring

theorem iicRexpIdentity_3 (sh : G → ℕ → ℝ) (K0 : ℕ) (T c : ℝ) (f g : G → ℝ → ℝ) :
    iicRexp_2 sh K0 T f (c • g) = c * iicRexp_2 sh K0 T f g := by
  have key : ∀ (a : ℝ) (τ τ' : G),
      (∫ u in (0 : ℝ)..T, f τ (u - a) * (c • g) τ' u * rexp (-u)) =
        c * ∫ u in (0 : ℝ)..T, f τ (u - a) * g τ' u * rexp (-u) := by
    intro a τ τ'
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [iicRexp_2, key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun τ _ => by ring

theorem sumIdentity_99 (T : ℝ) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ)
    (hf : ∀ i ∈ s, lamInProof (f i)) : rexpInProof T (∑ i ∈ s, f i) = ∑ i ∈ s, rexpInProof T (f i) := by
  unfold rexpInProof
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_finset_sum fun i hi => intervalIntegrableGtRexp_2 (hf i hi) τ T]
  congr 1
  funext u
  simp only [Finset.sum_apply, Finset.sum_mul]

theorem eNNRealIdentity_2 (T : ℝ) {ι : Type*} (s : Finset ι) (f : ι → G → ℝ → ℝ)
    (hf : ∀ i ∈ s, lamInProof (f i)) : eNNRealLeMetric T (∑ i ∈ s, f i) = ∑ i ∈ s, eNNRealLeMetric T (f i) := by
  unfold eNNRealLeMetric
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_finset_sum fun i hi =>
    (let h := hf i hi τ; intervalIntegrableVolume h.1 h.2.choose_spec 0 T)]
  congr 1
  funext u
  simp only [Finset.sum_apply]

theorem mulIdentity_422 (T c : ℝ) (f : G → ℝ → ℝ) : rexpInProof T (c • f) = c * rexpInProof T f := by
  simp only [rexpInProof, Pi.smul_apply, smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul,
    Finset.mul_sum]

theorem coneIdentity_29 (T c : ℝ) (f : G → ℝ → ℝ) : eNNRealLeMetric T (c • f) = c * eNNRealLeMetric T f := by
  simp only [eNNRealLeMetric, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul,
    Finset.mul_sum]

open scoped Classical in
noncomputable def supportCoeff_4 {ι : Type*} (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (lab : ι → G)
    (num start : ι → ℕ) (i : ι) : G → ℝ → ℝ :=
  fun τ u => if lab i = τ then polyInProof η (φ τ ⌊(start i : ℝ) * η⌋₊ (num i)) (start i) u else 0

theorem belowHsuppEqSupportCoeff {ι : Type*} [Fintype ι] (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ)
    (lab : ι → G) (num start : ι → ℕ) :
    belowHsupp η φ lab num start = ∑ i, supportCoeff_4 η φ lab num start i := by
  classical
  funext τ u
  simp only [belowHsupp, supportCoeff_4, Finset.sum_apply, Finset.sum_filter]

theorem measurablePoly (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (polyInProof η ψ s) := by
  unfold polyInProof
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (measurable_from_nat (f := ψ)).comp
    (Nat.measurable_floor.comp ((measurable_id.sub_const _).div_const _))

theorem polyRange {η : ℝ} {ψ : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hψ : ∀ k, |ψ k| ≤ C) (s : ℕ)
    (u : ℝ) : |polyInProof η ψ s u| ≤ C := by
  unfold polyInProof
  split_ifs
  · exact hψ _
  · simpa using hC

theorem lamSupportCoeff {ι : Type*} (η : ℝ) {φ : G → ℕ → ℕ → ℕ → ℝ}
    (hφ : ∀ τ b n k, |φ τ b n k| ≤ n) (lab : ι → G) (num start : ι → ℕ) (i : ι) :
    lamInProof (supportCoeff_4 η φ lab num start i) := by
  classical
  intro τ
  refine ⟨?_, num i, fun u => ?_⟩
  · unfold supportCoeff_4
    split_ifs
    · exact measurablePoly _ _ _
    · exact measurable_const
  · unfold supportCoeff_4
    split_ifs
    · exact polyRange (Nat.cast_nonneg _) (hφ _ _ _) _ _
    · simp

end ArtinLSeries.SubTranscendentalCondition
