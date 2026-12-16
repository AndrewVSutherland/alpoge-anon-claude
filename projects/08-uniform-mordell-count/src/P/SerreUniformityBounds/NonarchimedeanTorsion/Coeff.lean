module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition5

@[expose] public section

namespace Corollaries.ExistsSSupImageEqAndGeHasProdTheory

open UpperHalfPlane Filter Topology Metric

noncomputable def coeffImpl (f : ℂ → ℂ) (m : ℕ) : ℂ :=
  iteratedDeriv m f 0 / (m.factorial : ℂ)

def DifferentiableOnBallCondition_11 (R : Subring ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ ∀ m, coeffImpl f m ∈ R

lemma contDiffAtInProof_17 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (n : ℕ) :
    ContDiffAt ℂ n f 0 :=
  (hf.contDiffOn isOpen_ball).contDiffAt (ball_mem_nhds 0 one_pos)

lemma DifferentiableOnBallCondition_11.hasSumQExpansion {R : Subring ℂ} {f : ℂ → ℂ} (h : DifferentiableOnBallCondition_11 R f) {x : ℂ}
    (hx : ‖x‖ < 1) : HasSum (fun m => coeffImpl f m * x ^ m) (f x) := by
  have := Complex.hasSum_taylorSeries_on_ball h.1 (z := x) (by simpa using hx)
  convert this using 1
  funext m
  simp only [coeffImpl, sub_zero, smul_eq_mul]
  ring

lemma coeffIdentity_255 {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (m : ℕ) :
    coeffImpl f m = coeffImpl g m := by
  simp only [coeffImpl, h.iteratedDeriv_eq]

lemma coeffEqRange_13 {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (m : ℕ) :
    coeffImpl (fun x => f x * g x) m =
      ∑ i ∈ Finset.range (m + 1), coeffImpl f i * coeffImpl g (m - i) := by
  unfold coeffImpl
  rw [iteratedDeriv_fun_mul (contDiffAtInProof_17 hf m) (contDiffAtInProof_17 hg m), Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : (m.choose i : ℂ) * i.factorial * (m - i).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  rw [← hc]
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((m - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (m - i).factorial_ne_zero
  have h3 : (m.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  field_simp

lemma DifferentiableOnBallCondition_11.mul {R : Subring ℂ} {f g : ℂ → ℂ} (hf : DifferentiableOnBallCondition_11 R f)
    (hg : DifferentiableOnBallCondition_11 R g) : DifferentiableOnBallCondition_11 R (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1, fun m => by
    rw [coeffEqRange_13 hf.1 hg.1]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hf.2 i) (hg.2 _)⟩

lemma coeffIdentity_366 (c : ℂ) (m : ℕ) :
    coeffImpl (fun _ => c) m = if m = 0 then c else 0 := by
  unfold coeffImpl
  rw [iteratedDeriv_const]
  split_ifs with h <;> simp [h]

lemma differentiableOnConstCoeffIdentityGt {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) :
    DifferentiableOnBallCondition_11 R (fun _ => c) :=
  ⟨differentiableOn_const c, fun m => by
    rw [coeffIdentity_366]; split_ifs
    · exact hc
    · exact Subring.zero_mem _⟩

lemma coeffEqMul_3 (c : ℂ) (k m : ℕ) :
    coeffImpl (fun x => 1 - c * x ^ k) m =
      (if m = 0 then 1 else 0) - c * (if m = k then 1 else 0) := by
  unfold coeffImpl
  have h1 : ContDiffAt ℂ m (fun _ : ℂ => (1 : ℂ)) 0 := contDiffAt_const
  have h2 : ContDiffAt ℂ m (fun x : ℂ => x ^ k) 0 := by fun_prop
  have h3 : ContDiffAt ℂ m (fun x : ℂ => c * x ^ k) 0 := by fun_prop
  rw [iteratedDeriv_fun_sub h1 h3, iteratedDeriv_const, iteratedDeriv_const_mul c h2,
    iteratedDeriv_pow]
  have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rcases lt_trichotomy m k with hmkImpl | rfl | hmkImpl
  · have : k - m ≠ 0 := by omega
    rw [ite_eq_right hmkImpl.ne, zero_pow this]
    split_ifs with h0
    · subst h0; simp
    · simp
  · rw [ite_eq_left rfl, Nat.descFactorial_self, Nat.sub_self, pow_zero]
    split_ifs with h0
    · subst h0; simp
    · field_simp; ring
  · rw [ite_eq_right hmkImpl.ne', (Nat.descFactorial_eq_zero_iff_lt).mpr hmkImpl]
    split_ifs with h0
    · subst h0; simp
    · simp

lemma powGt_88 {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) (k : ℕ) :
    DifferentiableOnBallCondition_11 R (fun x => 1 - c * x ^ k) :=
  ⟨by fun_prop, fun m => by
    rw [coeffEqMul_3]
    refine Subring.sub_mem _ ?_ (Subring.mul_mem _ hc ?_) <;> split_ifs <;>
      first | exact Subring.one_mem _ | exact Subring.zero_mem _⟩

lemma DifferentiableOnBallCondition_11.pow {R : Subring ℂ} {f : ℂ → ℂ} (hf : DifferentiableOnBallCondition_11 R f) (n : ℕ) :
    DifferentiableOnBallCondition_11 R (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using differentiableOnConstCoeffIdentityGt (Subring.one_mem R)
  | succ n ih => simpa [pow_succ] using ih.mul hf

lemma DifferentiableOnBallCondition_11.fderivIdentity {R : Subring ℂ} {f : ℂ → ℂ} (h : DifferentiableOnBallCondition_11 R f)
    (hNeInProof : ∀ x, ‖x‖ < 1 → f x ≠ 0) (h0 : f 0 = 1) : DifferentiableOnBallCondition_11 R (fun x => (f x)⁻¹) := by
  have hd : DifferentiableOn ℂ (fun x => (f x)⁻¹) (ball 0 1) :=
    h.1.inv fun x hx => hNeInProof x (by simpa using hx)
  refine ⟨hd, ?_⟩
  have hprodImpl : ∀ m, ∑ i ∈ Finset.range (m + 1),
      coeffImpl f i * coeffImpl (fun x => (f x)⁻¹) (m - i) = if m = 0 then 1 else 0 := by
    intro m
    rw [← coeffEqRange_13 h.1 hd, ← coeffIdentity_366]
    apply coeffIdentity_255
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with x hx
    exact mul_inv_cancel₀ (hNeInProof x (by simpa using hx))
  have rEqZero : coeffImpl f 0 = 1 := by simp [coeffImpl, h0]
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := hprodImpl m
    rw [Finset.sum_range_succ', rEqZero, one_mul, Nat.sub_zero] at hm
    have he : coeffImpl (fun x => (f x)⁻¹) m = (if m = 0 then 1 else 0) -
        ∑ i ∈ Finset.range m, coeffImpl f (i + 1) *
          coeffImpl (fun x => (f x)⁻¹) (m - (i + 1)) := by
      rw [← hm]; ring
    rw [he]
    refine Subring.sub_mem _ (by split_ifs <;> first | exact Subring.one_mem _ |
      exact Subring.zero_mem _) (Subring.sum_mem _ fun i hi => Subring.mul_mem _ (h.2 _) ?_)
    have := Finset.mem_range.mp hi
    exact ih _ (by omega)

lemma rangeGt_13 {R : Subring ℂ} (u : ℕ → ℂ) (k : ℕ → ℕ) (hu : ∀ n, u n ∈ R)
    (N : ℕ) : DifferentiableOnBallCondition_11 R (fun x => ∏ n ∈ Finset.range N, (1 - u n * x ^ k n)) := by
  induction N with
  | zero => simpa using differentiableOnConstCoeffIdentityGt (Subring.one_mem R)
  | succ N ih => simpa [Finset.prod_range_succ] using ih.mul (powGt_88 (hu N) (k N))

lemma coeffIdentity_261 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (c : ℂ) {k m : ℕ} (hmkImpl : m < k) :
    coeffImpl (fun x => f x * (1 - c * x ^ k)) m = coeffImpl f m := by
  rw [coeffEqRange_13 hf (by fun_prop), Finset.sum_eq_single m]
  · rw [Nat.sub_self, coeffEqMul_3, ite_eq_left rfl, ite_eq_right (by omega)]; ring
  · intro i hi himImpl
    have := Finset.mem_range.mp hi
    rw [coeffEqMul_3, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h

lemma prodDistinct_6 {R : Subring ℂ} (u : ℕ → ℂ) (k : ℕ → ℕ) (hu : ∀ n, u n ∈ R)
    (hu1 : ∀ n, ‖u n‖ ≤ 1) (hk : ∀ n, n + 1 ≤ k n) :
    DifferentiableOnBallCondition_11 R (fun x => ∏' n, (1 - u n * x ^ k n)) ∧
      (∀ x : ℂ, ‖x‖ < 1 → ∏' n, (1 - u n * x ^ k n) ≠ 0) ∧ ∏' n, (1 - u n * (0 : ℂ) ^ k n) = 1 := by
  have hbound : ∀ x : ℂ, ∀ r : ℝ, ‖x‖ ≤ r → r < 1 → ∀ n, ‖-(u n * x ^ k n)‖ ≤ r ^ (n + 1) := by
    intro x r hxr hr n
    have hx1 : ‖x‖ ≤ 1 := hxr.trans hr.le
    rw [norm_neg, norm_mul, norm_pow]
    calc ‖u n‖ * ‖x‖ ^ k n ≤ 1 * ‖x‖ ^ (n + 1) :=
          mul_le_mul (hu1 n) (pow_le_pow_of_le_one (norm_nonneg _) hx1 (hk n))
            (by positivity) zero_le_one
      _ ≤ r ^ (n + 1) := by rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) hxr _
  have hloc : HasProdLocallyUniformlyOn (fun n x => 1 - u n * x ^ k n)
      (fun x => ∏' n, (1 - u n * x ^ k n)) (ball (0 : ℂ) 1) := by
    simp_rw [sub_eq_add_neg]
    apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_ball
    intro K hK hcKImpl
    rcases K.eq_empty_or_nonempty with hN | hN
    · simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn, hN] using tendstoUniformlyOn_empty
    · obtain ⟨q₀, hq₀, _, AffineHeightSubfieldCondition⟩ := hcKImpl.exists_sSup_image_eq_and_ge hN
        (show ContinuousOn (fun q : ℂ ↦ ‖q‖) K by fun_prop)
      have hr : ‖q₀‖ < 1 := by simpa [mem_ball, dist_zero_right] using hK hq₀
      exact ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _)
        hr)).hasProdUniformlyOn_nat_one_add hcKImpl
        (.of_forall fun n x hx ↦ hbound x _ (AffineHeightSubfieldCondition x hx) hr n) (fun _ ↦ by fun_prop)
  have hDifferentiableIdentity_8 : ∀ N, Differentiable ℂ (fun x => ∏ n ∈ Finset.range N, (1 - u n * x ^ k n)) :=
    fun N => by fun_prop
  have htend := hloc.tendstoLocallyUniformlyOn_finsetRange
  have hdiff : DifferentiableOn ℂ (fun x => ∏' n, (1 - u n * x ^ k n)) (ball 0 1) :=
    htend.differentiableOn (.of_forall fun N ↦ (hDifferentiableIdentity_8 N).differentiableOn) isOpen_ball
  have hiterImpl : ∀ m, TendstoLocallyUniformlyOn
      (fun N => iteratedDeriv m (fun x => ∏ n ∈ Finset.range N, (1 - u n * x ^ k n)))
      (iteratedDeriv m (fun x => ∏' n, (1 - u n * x ^ k n))) atTop (ball 0 1) := by
    intro m
    induction m with
    | zero => simpa [iteratedDeriv_zero, Finset.prod_fn] using htend
    | succ m ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (.of_forall fun N => (ContDiff.differentiable_iteratedDeriv' m
        (hDifferentiableIdentity_8 N).contDiff).differentiableOn) isOpen_ball
  have hstab : ∀ m N, m ≤ N → coeffImpl (fun x => ∏ n ∈ Finset.range N, (1 - u n * x ^ k n)) m =
      coeffImpl (fun x => ∏ n ∈ Finset.range m, (1 - u n * x ^ k n)) m := by
    intro m N hmN
    induction N, hmN using Nat.le_induction with
    | base => rfl
    | succ N hmN ih =>
      rw [← ih]
      simp only [Finset.prod_range_succ]
      exact coeffIdentity_261 (hDifferentiableIdentity_8 N).differentiableOn _ (by have := hk N; omega)
  refine ⟨⟨hdiff, fun m => ?_⟩, fun x hx => ?_, ?_⟩
  · have h1 := (hiterImpl m).tendsto_at (mem_ball_self one_pos)
    have h2 : Tendsto (fun N => iteratedDeriv m
        (fun x => ∏ n ∈ Finset.range N, (1 - u n * x ^ k n)) 0) atTop
        (𝓝 (iteratedDeriv m (fun x => ∏ n ∈ Finset.range m, (1 - u n * x ^ k n)) 0)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with N hN
      have := hstab m N hN
      have hf : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      simp only [coeffImpl, div_left_inj' hf] at this
      exact this.symm
    have he := tendsto_nhds_unique h1 h2
    have hmem := (rangeGt_13 u k hu m).2 m
    simp only [coeffImpl] at hmem ⊢
    rw [he]; exact hmem
  · refine tprod_one_add_ne_zero_of_summable (f := fun n => -(u n * x ^ k n)) ?_ ?_
    · intro n h
      have := hbound x ‖x‖ le_rfl hx n
      have h' : -(u n * x ^ k n) = -1 := by linear_combination h
      rw [h', norm_neg, norm_one] at this
      exact absurd this (not_le.mpr (pow_lt_one₀ (norm_nonneg _) hx (by omega)))
    · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hbound x ‖x‖ le_rfl hx)
        ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hx))
  · have : ∀ n, (1 : ℂ) - u n * 0 ^ k n = 1 := fun n => by
      rw [zero_pow (by have := hk n; omega)]; ring
    simp [this]

noncomputable def corollariesInProof_217 (w : ℂ) : ℂ := ∏' n : ℕ, (1 - w ^ (n + 1))

lemma modularFormEqPeriodic (z : ℍ) :
    ModularForm.discriminant z =
      Function.Periodic.qParam 1 z * corollariesInProof_217 (Function.Periodic.qParam 1 z) ^ 24 := by
  rw [ModularForm.discriminant_eq_q_prod, corollariesInProof_217,
    ← (ModularForm.multipliable_one_sub_pow (Function.Periodic.norm_qParam_lt_one one_pos
      (by simpa using z.im_pos))).tprod_pow]

lemma powDistinct_12 (R : Subring ℂ) {e : ℕ} (he : 1 ≤ e) :
    DifferentiableOnBallCondition_11 R (fun x => corollariesInProof_217 (x ^ e)) ∧
      (∀ x : ℂ, ‖x‖ < 1 → corollariesInProof_217 (x ^ e) ≠ 0) ∧ corollariesInProof_217 ((0 : ℂ) ^ e) = 1 := by
  have h := prodDistinct_6 (R := R) (fun _ => 1) (fun n => e * (n + 1))
    (fun _ => Subring.one_mem R) (fun _ => by simp) (fun n => by nlinarith)
  have hfunImpl : ∀ x : ℂ, corollariesInProof_217 (x ^ e) = ∏' n, (1 - 1 * x ^ (e * (n + 1))) := fun x => by
    simp only [corollariesInProof_217, one_mul, pow_mul]
  simp only [hfunImpl]
  exact h

lemma mulDistinct_9 {R : Subring ℂ} {ζ : ℂ} (hζ : ζ ∈ R) (hζ1 : ‖ζ‖ = 1) :
    DifferentiableOnBallCondition_11 R (fun x => corollariesInProof_217 (ζ * x)) ∧
      (∀ x : ℂ, ‖x‖ < 1 → corollariesInProof_217 (ζ * x) ≠ 0) ∧ corollariesInProof_217 (ζ * 0) = 1 := by
  have h := prodDistinct_6 (R := R) (fun n => ζ ^ (n + 1)) (fun n => n + 1)
    (fun n => Subring.pow_mem _ hζ _) (fun n => by simp [hζ1]) (fun n => le_rfl)
  have hfunImpl : ∀ x : ℂ, corollariesInProof_217 (ζ * x) = ∏' n, (1 - ζ ^ (n + 1) * x ^ (n + 1)) := fun x => by
    simp only [corollariesInProof_217, mul_pow]
  simp only [hfunImpl]
  exact h

lemma powGt_39 (R : Subring ℂ) (k : ℕ) : DifferentiableOnBallCondition_11 R (fun x => x ^ k) := by
  have h := powGt_88 (R := R) (c := -1) (Subring.neg_mem _ (Subring.one_mem _)) k
  have h1 := (differentiableOnConstCoeffIdentityGt (R := R) (Subring.one_mem R)).2
  refine ⟨by fun_prop, fun m => ?_⟩
  have e1 : (fun x : ℂ => x ^ k) = fun x => (1 - -1 * x ^ k) - 1 := by funext x; ring
  unfold coeffImpl
  rw [e1, iteratedDeriv_fun_sub (by fun_prop) contDiffAt_const, sub_div]
  exact Subring.sub_mem _ (h.2 m) (h1 m)

lemma zModEqExp (p : ℕ) [Fact p.Prime] :
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / p) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ZMod.val_one]
  simp

end Corollaries.ExistsSSupImageEqAndGeHasProdTheory
