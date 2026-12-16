module
public import P.ThetaIntegralModels.SiegelModularForms.ToFunCard

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

open MeasureTheory Set

private lemma iccIdentity_18 {P : ℝ} (hP : 0 < P) (k : ℤ) {c : ℂ}
    (hc : c * P = 2 * Real.pi * I * k) :
    ∫ x in Icc (0 : ℝ) P, exp (c * x) = if k = 0 then (P : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hP.le]
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  split_ifs with hk
  · subst hk
    have hc0 : c = 0 := by simpa [hP'] using hc
    simp [hc0]
  · have hc0 : c ≠ 0 := by
      rintro rfl
      have : (2 * Real.pi * I * k : ℂ) ≠ 0 := by
        have := Real.pi_pos.ne'
        simp [hk, I_ne_zero, this]
      exact this (by simpa using hc.symm)
    rw [integral_exp_mul_complex hc0, hc]
    have h1 : exp (2 * Real.pi * I * k) = 1 := by
      rw [show (2 : ℂ) * Real.pi * I * k = k * (2 * Real.pi * I) by ring]
      exact exp_int_mul_two_pi_mul_I k
    simp [h1]

private def expInProof_133 (M : ℕ) (k : ℤ) (n : arithmeticAbelianHeights g → ℤ) (v : ℝ × (arithmeticAbelianHeights g → ℝ)) : ℂ :=
  exp (k * I * v.1) * ∏ p, exp (2 * Real.pi * I * n p / (M : ℂ) ^ 2 * v.2 p)

private def expInProof_48 (M : ℕ) (n : arithmeticAbelianHeights g → ℤ) : ℂ :=
  exp (2 * Real.pi * I * ∑ p, (n p : ℂ) * (arithmeticAbelianHeights_79 g p * I) / (M : ℂ) ^ 2)

private lemma continuousExp_4 (M : ℕ) (k : ℤ) (n : arithmeticAbelianHeights g → ℤ) :
    Continuous (expInProof_133 M k n) := by
  unfold expInProof_133
  fun_prop

private lemma expEqOne_28 (M : ℕ) (k : ℤ) (n : arithmeticAbelianHeights g → ℤ) (v : ℝ × (arithmeticAbelianHeights g → ℝ)) :
    ‖expInProof_133 M k n v‖ = 1 := by
  simp only [expInProof_133, norm_mul, norm_prod]
  have h1 : ‖exp (k * I * v.1)‖ = 1 := by
    rw [show (k : ℂ) * I * v.1 = ((k * v.1 : ℝ) : ℂ) * I by push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  rw [h1, one_mul]
  refine Finset.prod_eq_one fun p _ => ?_
  rw [show 2 * Real.pi * I * n p / (M : ℂ) ^ 2 * v.2 p = ((2 * Real.pi * n p / M ^ 2 * v.2 p : ℝ) : ℂ) * I by
    push_cast; ring]
  exact norm_exp_ofReal_mul_I _

private lemma expEqOne_34 (M : ℕ) (k : ℤ) (n : arithmeticAbelianHeights g → ℤ) : expInProof_133 M k n 0 = 1 := by
  simp [expInProof_133]

private lemma continuousElimExp : Continuous (elimExp (g := g)) := by
  refine continuous_pi fun t => ?_
  cases t with
  | none => simp only [elimExp, Option.elim]; fun_prop
  | some p => simp only [elimExp, Option.elim]; fun_prop

private lemma elimExpEqExp (M d d₀ : ℕ) (m m₀ : arithmeticAbelianHeights g → ℤ)
    (v : ℝ × (arithmeticAbelianHeights g → ℝ)) :
    expInProof_22 M d m (elimExp v) * exp (-(d₀ * v.1 * I)) *
        exp (-(2 * Real.pi * I * ∑ p, (m₀ p : ℂ) * (v.2 p + arithmeticAbelianHeights_79 g p * I) / (M : ℂ) ^ 2)) =
      expInProof_48 M (m - m₀) * expInProof_133 M ((d : ℤ) - d₀) (m - m₀) v := by
  simp only [expInProof_22, elimExp, expInProof_48, expInProof_133, Option.elim, ← exp_nat_mul, ← exp_sum,
    ← exp_add]
  congr 1
  have hs : ∑ p, (m p : ℂ) * (v.2 p + arithmeticAbelianHeights_79 g p * I) / (M : ℂ) ^ 2 -
      ∑ p, (m₀ p : ℂ) * (v.2 p + arithmeticAbelianHeights_79 g p * I) / (M : ℂ) ^ 2 =
      ∑ p, ((m - m₀) p : ℂ) * (arithmeticAbelianHeights_79 g p * I) / (M : ℂ) ^ 2 +
        ∑ p, ((m - m₀) p : ℂ) * v.2 p / (M : ℂ) ^ 2 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.sub_apply, Int.cast_sub]
    ring
  have ht : ∑ p, 2 * Real.pi * I * ((m - m₀) p : ℂ) / (M : ℂ) ^ 2 * v.2 p =
      2 * Real.pi * I * ∑ p, ((m - m₀) p : ℂ) * v.2 p / (M : ℂ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [ht]
  push_cast
  linear_combination (2 * Real.pi * I) * hs

private lemma expEqCard_2 {M : ℕ} (hM : 0 < M) (d d₀ : ℕ) (m m₀ : arithmeticAbelianHeights g → ℤ) :
    ∫ v in Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : arithmeticAbelianHeights g → ℝ) (fun _ => (M : ℝ) ^ 2),
        expInProof_133 M ((d : ℤ) - d₀) (m - m₀) v =
      if d = d₀ ∧ m = m₀ then ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (arithmeticAbelianHeights g)) : ℝ) : ℂ)
      else 0 := by
  simp only [expInProof_133]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun θ : ℝ => exp ((((d : ℤ) - d₀ : ℤ) : ℂ) * I * θ))
    (fun X : arithmeticAbelianHeights g → ℝ => ∏ p, exp (2 * Real.pi * I * ((m - m₀) p : ℤ) / (M : ℂ) ^ 2 * X p)),
    ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun p (x : ℝ) => exp (2 * Real.pi * I * ((m - m₀) p : ℤ) / (M : ℂ) ^ 2 * x))]
  have hP : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h1 := iccIdentity_18 (P := 2 * Real.pi) (by positivity) ((d : ℤ) - d₀)
    (c := (((d : ℤ) - d₀ : ℤ) : ℂ) * I) (by push_cast; ring)
  have h2 : ∀ p, ∫ x in Icc (0 : ℝ) ((M : ℝ) ^ 2), exp (2 * Real.pi * I * ((m - m₀) p : ℤ) / (M : ℂ) ^ 2 * x) =
      if (m - m₀) p = 0 then (((M : ℝ) ^ 2 : ℝ) : ℂ) else 0 := fun p =>
    iccIdentity_18 hP _ (by push_cast; field_simp)
  simp only [Pi.zero_apply]
  rw [h1]
  simp_rw [h2]
  rw [Fintype.prod_ite_zero]
  by_cases hd : d = d₀
  · by_cases hm : m = m₀
    · subst hd hm
      simp [Finset.prod_const, pow_mul]
    · have : ¬ ∀ i, (m - m₀) i = 0 := fun h => hm (funext fun i => sub_eq_zero.mp (h i))
      simp only [this, hm, and_false, ↓reduceIte, mul_zero]
  · have : ¬ ((d : ℤ) - d₀ = 0) := by omega
    simp [this, hd]

private lemma expInProof_101 (M : ℕ) : expInProof_48 (g := g) M 0 = 1 := by
  simp [expInProof_48]

theorem sumIdentity_70 {M : ℕ} (hM : 0 < M) {F : subalgebraOpens g} {I : Type} {d : I → ℕ}
    {m : I → arithmeticAbelianHeights g → ℤ} {a : I → ℂ} (hm : ∀ i, LeRflCondition (m i))
    (hfin : ∀ D B : ℕ, {i | d i ≤ D ∧ leRfl_4 (m i) ≤ B}.Finite)
    (hF : ∀ x : opensInProof g, HasSum (fun i => a i * expInProof_22 M (d i) (m i) x.1) (F.1 x) ∧
      Summable fun i => ‖a i * expInProof_22 M (d i) (m i) x.1‖) (d₀ : ℕ) (m₀ : arithmeticAbelianHeights g → ℤ) :
    toFunCard M d₀ m₀ F = ∑' i, if d i = d₀ ∧ m i = m₀ then a i else 0 := by
  classical
  set B : Set (ℝ × (arithmeticAbelianHeights g → ℝ)) :=
    Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : arithmeticAbelianHeights g → ℝ) (fun _ => (M : ℝ) ^ 2) with hB
  have hBc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  set w : I → ℂ := fun i => a i * expInProof_48 M (m i - m₀) with hw
  set φ : I → ℝ × (arithmeticAbelianHeights g → ℝ) → ℂ := fun i => expInProof_133 M ((d i : ℤ) - d₀) (m i - m₀) with hφ
  have hint : ∀ v, subalgebraElimExp M d₀ m₀ F v = ∑' i, w i * φ i v := by
    intro v
    have hvImpl := (hF ⟨elimExp v, elimExpMembership v⟩).1.tsum_eq
    simp only [subalgebraElimExp]
    rw [show subalgebraInProof_12.castSuccEqLast F (elimExp v) = F.1 ⟨elimExp v, elimExpMembership v⟩ from
      subalgebraInProof_12.subalgebraIdentity F ⟨_, elimExpMembership v⟩, ← hvImpl, ← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun i => ?_
    simp only [hw, hφ]
    rw [mul_assoc (a i) (expInProof_48 M (m i - m₀)), ← elimExpEqExp]
    ring
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℂ, ∀ i, w i = a i * expInProof_22 M (d i) (m i) (elimExp 0) * K0 := by
    refine ⟨exp (-(d₀ * ((0 : ℝ × (arithmeticAbelianHeights g → ℝ)).1 : ℂ) * Complex.I)) *
      exp (-(2 * Real.pi * Complex.I * ∑ p, (m₀ p : ℂ) *
        (((0 : ℝ × (arithmeticAbelianHeights g → ℝ)).2 p : ℂ) + arithmeticAbelianHeights_79 g p * Complex.I) / (M : ℂ) ^ 2)), fun i => ?_⟩
    have := elimExpEqExp M (d i) d₀ (m i) m₀ 0
    rw [expEqOne_34, mul_one] at this
    simp only [hw]
    rw [← this]
    ring
  have hws : Summable fun i => ‖w i‖ := by
    refine ((hF ⟨elimExp 0, elimExpMembership 0⟩).2.mul_right ‖K0‖).congr fun i => ?_
    rw [hK0 i, norm_mul (a i * _)]
  set s := Function.support w with hs
  have hscImpl : s.Countable := hws.of_norm.countable_support
  have : Countable s := hscImpl.to_subtype
  have hsub : ∀ v, ∑' j : s, w j * φ j v = ∑' i, w i * φ i v := fun v =>
    tsum_subtype_eq_of_support_subset (f := fun i => w i * φ i v) (Function.support_mul_subset_left _ _)
  have hInt : ∀ j : s, Integrable (fun v => w j * φ j v) (volume.restrict B) := fun j =>
    (continuous_const.mul (continuousExp_4 _ _ _)).continuousOn.integrableOn_compact hBc
  have hclosedInProof : Summable fun j : s => ∫ v in B, ‖w j * φ j v‖ := by
    refine ((hws.subtype s).mul_left (volume.real B)).congr fun j => ?_
    simp [hφ, expEqOne_28, integral_const]
  have hN : ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (arithmeticAbelianHeights g)) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (arithmeticAbelianHeights g)) := by positivity
    exact_mod_cast this.ne'
  have hS : (fun i => if d i = d₀ ∧ m i = m₀ then a i else 0).support ⊆ s := by
    intro i hi
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
    simp [hs, hw, hi.1.2, expInProof_101, hi.2]
  rw [show toFunCard M d₀ m₀ F = ((2 * Real.pi * (M : ℝ) ^ (2 * Fintype.card (arithmeticAbelianHeights g)) : ℝ) : ℂ)⁻¹ *
      ∫ v in B, subalgebraElimExp M d₀ m₀ F v from rfl]
  simp_rw [hint, ← hsub]
  rw [← integral_tsum_of_summable_integral_norm hInt hclosedInProof, ← tsum_mul_left,
    ← tsum_subtype_eq_of_support_subset hS]
  refine tsum_congr fun j => ?_
  have hj := expEqCard_2 hM (d j) d₀ (m j) m₀
  rw [← hB] at hj
  rw [integral_const_mul, hφ]
  simp only
  rw [hj]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    simp only [hw, h2, sub_self, expInProof_101]
    field_simp
  · simp

theorem LeRflOpensCondition.lMembership_4 {L : Subfield ℂ} {M : ℕ} (hM : 0 < M) {F : subalgebraOpens g}
    (hF : LeRflOpensCondition L M F) (d : ℕ) (m : arithmeticAbelianHeights g → ℤ) : toFunCard M d m F ∈ L := by
  classical
  obtain ⟨J, d', m', a, hALeL, hm, hfin, hF'⟩ := hF
  rw [sumIdentity_70 hM hm hfin hF' d m]
  have hfsImpl := hfin d (leRfl_4 m).toNat
  rw [tsum_eq_sum (s := hfsImpl.toFinset) fun i hi => ?_]
  · exact Subfield.sum_mem _ fun i _ => by
      split_ifs
      exacts [hALeL i, L.zero_mem]
  · simp only [Set.Finite.mem_toFinset] at hi
    simp only [ite_eq_right_iff, and_imp]
    rintro h1 rfl
    exact absurd ⟨h1.le, Int.self_le_toNat _⟩ hi

theorem LeRflOpensCondition.valueEqZero_202 {L : Subfield ℂ} {M : ℕ} (hM : 0 < M)
    {F : subalgebraOpens g} (hF : LeRflOpensCondition L M F) (d : ℕ) {m : arithmeticAbelianHeights g → ℤ} (hm : ¬ LeRflCondition m) :
    toFunCard M d m F = 0 := by
  obtain ⟨J, d', m', a, -, hm', hfin, hF'⟩ := hF
  rw [sumIdentity_70 hM hm' hfin hF' d m]
  refine (tsum_congr fun i => ?_).trans tsum_zero
  simp only [ite_eq_right_iff, and_imp]
  rintro - rfl
  exact absurd (hm' i) hm

theorem LeRflOpensCondition.normGt_2 {L : Subfield ℂ} {M : ℕ} (hM : 0 < M) {F : subalgebraOpens g}
    (hF : LeRflOpensCondition L M F) (x : opensInProof g) :
    HasSum (fun q : ℕ × (arithmeticAbelianHeights g → ℤ) => toFunCard M q.1 q.2 F * expInProof_22 M q.1 q.2 x.1) (F.1 x) ∧
      Summable fun q : ℕ × (arithmeticAbelianHeights g → ℤ) => ‖toFunCard M q.1 q.2 F * expInProof_22 M q.1 q.2 x.1‖ := by
  classical
  obtain ⟨J, d, m, a, -, hm, hfin, hF'⟩ := hF
  set φ : J → ℕ × (arithmeticAbelianHeights g → ℤ) := fun i => (d i, m i) with hφ
  set f : J → ℂ := fun i => a i * expInProof_22 M (d i) (m i) x.1 with hf
  have hsum : Summable fun i => ‖f i‖ := (hF' x).2
  have hSLeUniv : ∀ q : ℕ × (arithmeticAbelianHeights g → ℤ),
      ∑' b : φ ⁻¹' {q}, f b = toFunCard M q.1 q.2 F * expInProof_22 M q.1 q.2 x.1 := by
    intro q
    have hq : ∀ b : φ ⁻¹' {q}, d b = q.1 ∧ m b = q.2 := fun b => Prod.ext_iff.mp b.2
    calc ∑' b : φ ⁻¹' {q}, f b = ∑' b : φ ⁻¹' {q}, a b * expInProof_22 M q.1 q.2 x.1 :=
          tsum_congr fun b => by
            show a b * expInProof_22 M (d b) (m b) x.1 = _
            rw [(hq b).1, (hq b).2]
      _ = ∑' i, (φ ⁻¹' {q}).indicator (fun i => a i * expInProof_22 M q.1 q.2 x.1) i :=
          tsum_subtype (φ ⁻¹' {q}) (fun i => a i * expInProof_22 M q.1 q.2 x.1)
      _ = ∑' i, (if d i = q.1 ∧ m i = q.2 then a i else 0) * expInProof_22 M q.1 q.2 x.1 := by
          refine tsum_congr fun i => ?_
          simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, hφ, Prod.ext_iff]
          split_ifs <;> simp
      _ = _ := by rw [sumIdentity_70 hM hm hfin hF' q.1 q.2, tsum_mul_right]
  have h1 : HasSum (fun q => ∑' b : φ ⁻¹' {q}, f b) (F.1 x) := (hF' x).1.tsum_fiberwise φ
  have h2 : HasSum (fun q => ∑' b : φ ⁻¹' {q}, ‖f b‖) (∑' i, ‖f i‖) := hsum.hasSum.tsum_fiberwise φ
  refine ⟨by simpa only [hSLeUniv] using h1, ?_⟩
  refine Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => ?_) h2.summable
  rw [← hSLeUniv q]
  exact norm_tsum_le_tsum_norm (hsum.subtype _)

theorem LeRflOpensCondition.fEqZero_19 {M : ℕ} (hM : 0 < M) {F : subalgebraOpens g} (hF : LeRflOpensCondition ⊤ M F)
    (h : ∀ d m, toFunCard M d m F = 0) : F = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  have hx := (hF.normGt_2 hM x).1
  simp only [h, zero_mul] at hx
  rw [hx.unique hasSum_zero]
  rfl

end Arithmetic.AbelianHeights
