module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory

variable {p : ℕ} [Fact p.Prime]

def hom (f : ℝ≥0 → ℝ≥0) (γ : ℝ → ℝ≥0) (μ : ℝ) : ℝ≥0 := μ.toNNReal * f (γ μ / μ.toNNReal)

structure EvalBoundThreeData (k : ℝ≥0) (f : ℝ≥0 → ℝ≥0) : Prop where
  zero : f 0 = 0
  evalBoundInProof : ∀ ω ω', |(f ω : ℝ) - f ω'| ≤ k * |(ω : ℝ) - ω'|

variable {k : ℝ≥0} {f : ℝ≥0 → ℝ≥0} {γ γ' : ℝ → ℝ≥0} {μ : ℝ}

theorem toNNRealIdentity_3 (hμ : 0 ≤ μ) : (hom f γ μ : ℝ) = μ * f (γ μ / μ.toNNReal) := by
  simp [hom, Real.coe_toNNReal _ hμ]

theorem toNNRealIdentity_6 (hμ : 0 ≤ μ) (t : ℝ≥0) : ((t / μ.toNNReal : ℝ≥0) : ℝ) = t / μ := by
  rw [NNReal.coe_div, Real.coe_toNNReal _ hμ]

theorem indicatorIdentity_10 (f : ℝ≥0 → ℝ≥0) (h0 : f 0 = 0) (ω : ℝ≥0) (I : Set ℝ) :
    hom f (ω • I.indicator Real.toNNReal) = f ω • I.indicator Real.toNNReal := by
  funext μ
  by_cases hI : μ ∈ I <;> rcases eq_or_ne μ.toNNReal 0 with h | h <;>
    simp [hom, hI, h, h0, mul_div_cancel_right₀, mul_comm]

namespace EvalBoundThreeData

variable (h : EvalBoundThreeData k f)

include h

theorem continuousInProof : Continuous f := (LipschitzWith.of_dist_le_mul fun ω ω' => by
    simpa only [NNReal.dist_eq] using h.evalBoundInProof ω ω').continuous

theorem valueEqZero_83 (h0 : γ μ = 0) : hom f γ μ = 0 := by
  simp [hom, h0, h.zero]

theorem subLeMul_4 (hμ : 0 < μ) : |(hom f γ μ : ℝ) - hom f γ' μ| ≤ k * |(γ μ : ℝ) - γ' μ| := by
  rw [toNNRealIdentity_3 hμ.le, toNNRealIdentity_3 hμ.le, ← mul_sub, abs_mul, abs_of_pos hμ]
  have := h.evalBoundInProof (γ μ / μ.toNNReal) (γ' μ / μ.toNNReal)
  rw [toNNRealIdentity_6 hμ.le, toNNRealIdentity_6 hμ.le, ← sub_div, abs_div, abs_of_pos hμ] at this
  exact (mul_le_mul_of_nonneg_left this hμ.le).trans_eq (by field_simp)

private theorem homogeneousSubmoduleLeSubmodule (γ : ℝ → ℝ≥0) (μ : ℝ) : hom f γ μ ≤ k * γ μ := by
  rcases le_or_gt μ 0 with hμ | hμ
  · simp [hom, Real.toNNReal_of_nonpos hμ]
  simpa [h.valueEqZero_83 (γ := 0) rfl, ← NNReal.coe_le_coe] using h.subLeMul_4 (γ' := 0) hμ

omit [Fact p.Prime] in
theorem measurableRealToNNRealContinuous (hγ : IsBoundedWeight p γ) : IsBoundedWeight p (hom f γ) := by
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨measurable_real_toNNReal.mul
    (h.continuousInProof.measurable.comp (hγ.1.div measurable_real_toNNReal)), k * C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (homogeneousSubmoduleLeSubmodule h γ μ).trans (by gcongr; exact hC ⟨μ, hμ, rfl⟩)

theorem addIdentity_176 (h0 : ∀ μ, γ μ * γ' μ = 0) : hom f (γ + γ') = hom f γ + hom f γ' := by
  funext μ
  rcases mul_eq_zero.mp (h0 μ) with h0 | h0 <;> simp [hom, h0, h.zero]

theorem indicatorIdentity_6 (S : Set ℝ) : hom f (S.indicator γ) = S.indicator (hom f γ) := by
  funext μ
  by_cases hS : μ ∈ S <;> simp [hom, hS, h.zero]

end EvalBoundThreeData

variable (N : Finset (OnePoint (ZMod p))) (s t : OnePoint (ZMod p))

def algebraMapIdentity (ω : ℝ≥0) : ℝ≥0 := (N.card * ω - onePointZMod_10 N ω) / 2

open Classical in
def completionIdentity (ω : ℝ≥0) : ℝ≥0 := if existsMatrixTrace N ω s = t then onePointZMod_10 N ω else 0

theorem cardBound_84 (ω : ℝ≥0) : onePointZMod_10 N ω ≤ N.card * ω := by
  simpa using sumBound_6 N (fun _ => ω)

theorem valueEqZero_167 : onePointZMod_10 N 0 = 0 := nonpos_iff_eq_zero.mp (by simpa using cardBound_84 N 0)

theorem subLeCard_7 (ω ω' : ℝ≥0) : |(onePointZMod_10 N ω : ℝ) - onePointZMod_10 N ω'| ≤ N.card * |(ω : ℝ) - ω'| := by
  simpa using subLeSum N (fun _ => ω) (fun _ => ω')

theorem cardIdentity_12 (ω : ℝ≥0) : (algebraMapIdentity N ω : ℝ) = (N.card * ω - onePointZMod_10 N ω) / 2 := by
  rw [algebraMapIdentity, NNReal.coe_div, NNReal.coe_sub (cardBound_84 N ω)]; push_cast; ring

theorem cardInProof_22 : EvalBoundThreeData N.card (algebraMapIdentity N) := by
  refine ⟨by rw [← NNReal.coe_eq_zero, cardIdentity_12, valueEqZero_167]; simp, fun ω ω' => ?_⟩
  rw [cardIdentity_12, cardIdentity_12, NNReal.coe_natCast, abs_le]
  have hl := abs_le.mp (subLeCard_7 N ω ω')
  have hc : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  constructor <;> nlinarith [hl.1, hl.2, mul_le_mul_of_nonneg_left (le_abs_self ((ω : ℝ) - ω')) hc,
    mul_le_mul_of_nonneg_left (neg_abs_le ((ω : ℝ) - ω')) hc]

theorem cardBound_184 {ω ω' : ℝ≥0} (h : existsMatrixTrace N ω s ≠ existsMatrixTrace N ω' s) :
    (onePointZMod_10 N ω : ℝ) ≤ N.card * |(ω : ℝ) - ω'| := by
  have hl := abs_le.mp (subLeCard_7 N ω ω')
  rcases minEqSum N _ _ (fun e => h (congrFun e s)) with h0 | h0
  · rcases min_eq_iff.mp h0 with ⟨h0, -⟩ | ⟨h0, -⟩
    · rw [show onePointZMod_10 N ω = 0 from h0, NNReal.coe_zero]; positivity
    · rw [show onePointZMod_10 N ω' = 0 from h0, NNReal.coe_zero] at hl; linarith [hl.2]
  · simp only [Finset.sum_const, nsmul_eq_mul] at h0
    change (onePointZMod_10 N ω : ℝ) + onePointZMod_10 N ω' ≤ _ at h0
    linarith [(onePointZMod_10 N ω').coe_nonneg]

theorem cardCompletionIdentity : EvalBoundThreeData N.card (completionIdentity N s t) := by
  refine ⟨by simp [completionIdentity, valueEqZero_167], fun ω ω' => ?_⟩
  rw [NNReal.coe_natCast]
  unfold completionIdentity
  split_ifs with h h' h'
  · exact subLeCard_7 N ω ω'
  · simpa using cardBound_184 N s (h ▸ Ne.symm h')
  · simpa [abs_sub_comm] using cardBound_184 N s (ω := ω') (ω' := ω) (h' ▸ Ne.symm h)
  · simp; positivity

theorem toNNRealDistinct (h : hom (completionIdentity N s t) γ μ ≠ 0) :
    γ μ ≠ 0 ∧ existsMatrixTrace N (γ μ / μ.toNNReal) s = t := by
  unfold hom completionIdentity at h
  exact ⟨fun h0 => h (by simp [h0, valueEqZero_167]), by_contra fun ht => h (by simp [ht])⟩

theorem completionIdentityEqZero_2 {ω : ℝ≥0} (h : 0 < onePointZMod_10 N ω → existsMatrixTrace N ω s = t) :
    completionIdentity N s t ω = onePointZMod_10 N ω ∧ ∀ u, u ≠ t → completionIdentity N s u ω = 0 := by
  rcases eq_zero_or_pos (onePointZMod_10 N ω) with h0 | hpos
  · simp [completionIdentity, h0]
  · exact ⟨by simp [completionIdentity, h hpos], fun u hu => by simp [completionIdentity, h hpos, hu.symm]⟩

theorem completionIdentityIdentity_3 (hμ : 1 ≤ μ)
    (h : γ μ = 0 ∨ 2 * μ ≤ N.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) :
    hom (algebraMapIdentity N) γ μ = {μ | γ μ ≠ 0}.indicator Real.toNNReal μ ∧
      (∀ u, u ≠ s → hom (completionIdentity N s u) γ μ = 0) ∧
      hom (algebraMapIdentity N) γ μ + hom (completionIdentity N s s) γ μ = N.card * γ μ - μ.toNNReal := by
  have hμ0 : (0 : ℝ) ≤ μ := by linarith
  rcases h with h0 | ⟨h1, h2⟩
  · simp [h0, hom, algebraMapIdentity, completionIdentity, valueEqZero_167]
  set ω := γ μ / μ.toNNReal with hω
  have hInrNonneg : (ω : ℝ) = γ μ / μ := toNNRealIdentity_6 hμ0 _
  have hμp : (0 : ℝ) < μ := by linarith
  obtain ⟨hd, hφ⟩ := cardInProof_21 N ω
    (by rw [hInrNonneg, mul_div_assoc', le_div_iff₀ hμp]; linarith)
    (by rw [← NNReal.coe_le_coe, hInrNonneg, NNReal.coe_one, div_le_one hμp]; exact h2)
  obtain ⟨hgs, hgu⟩ := completionIdentityEqZero_2 N s s (ω := ω) fun hp => congrFun (hφ hp) s
  have hγ : γ μ ≠ 0 := fun h0 => by rw [h0, NNReal.coe_zero, mul_zero] at h1; linarith
  have hB : (hom (algebraMapIdentity N) γ μ : ℝ) = μ := by rw [toNNRealIdentity_3 hμ0, ← hω, cardIdentity_12, hd]; ring
  refine ⟨NNReal.coe_injective (by simp [hγ, hB, Real.coe_toNNReal _ hμ0]),
    fun u hu => by simp [hom, ← hω, hgu u hu], ?_⟩
  have hle : μ.toNNReal ≤ N.card * γ μ := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hμ0]; push_cast; linarith
  apply NNReal.coe_injective
  rw [NNReal.coe_add, hB, toNNRealIdentity_3 hμ0, ← hω, hgs, hd, NNReal.coe_sub hle,
    Real.coe_toNNReal _ hμ0, hInrNonneg]
  push_cast
  field_simp
  ring

section Three

variable (hp : 7 ≤ p)

include hp

theorem zModNeB {a b : ℕ} (h : a ≠ b) (ha : a < 7) (hb : b < 7) : (a : ZMod p) ≠ b := by
  rwa [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem cardIdentity_4 : (onePointZMod_5 p).card = 3 := by
  have h (a b : ℕ) (hab : a ≠ b := by decide) (ha : a < 7 := by decide) (hb : b < 7 := by decide) :
      (a : ZMod p) ≠ b := zModNeB hp hab ha hb
  rw [onePointZMod_5, Finset.card_map]
  exact Finset.card_eq_three.mpr
    ⟨0, 2, 3, by simpa using h 0 2, by simpa using h 0 3, by simpa using h 2 3, rfl⟩

theorem zModDistinct : ((6 : ZMod p) : OnePoint (ZMod p)) ≠ (2 : ZMod p) := fun h =>
  zModNeB hp (a := 6) (b := 2) (by decide) (by decide) (by decide)
    (by exact_mod_cast OnePoint.coe_injective h)

theorem completionIdentityEqZero (ω : ℝ≥0) :
    completionIdentity (onePointZMod_5 p) (6 : ZMod p) (6 : ZMod p) ω + completionIdentity (onePointZMod_5 p) (6 : ZMod p) (2 : ZMod p) ω =
            onePointZMod_10 (onePointZMod_5 p) ω ∧
      ∀ u : OnePoint (ZMod p), u ≠ (6 : ZMod p) → u ≠ (2 : ZMod p) →
        completionIdentity (onePointZMod_5 p) (6 : ZMod p) u ω = 0 := by
  rcases eq_zero_or_pos (onePointZMod_10 (onePointZMod_5 p) ω) with h0 | hpos
  · simp [completionIdentity, h0]
  rcases zModIdentity_66 ω hp hpos with h6Impl | h2
  · obtain ⟨ht, hu⟩ := completionIdentityEqZero_2 _ _ _ fun _ => h6Impl
    exact ⟨by rw [ht, hu _ (Ne.symm (zModDistinct hp)), add_zero], fun u hUBound_2 _ => hu u hUBound_2⟩
  · obtain ⟨ht, hu⟩ := completionIdentityEqZero_2 _ _ _ fun _ => h2
    exact ⟨by rw [ht, hu _ (zModDistinct hp), zero_add], fun u _ hu2 => hu u hu2⟩

theorem logPos {ω : ℝ≥0} (h₁ : 2 < 3 * (ω : ℝ)) (h₂ : 3 * (ω : ℝ) < 4) (s : OnePoint (ZMod p)) :
    (onePointZMod_10 (onePointZMod_5 p) ω : ℝ) = min (3 * ω - 2 : ℝ) (4 - 3 * ω) ∧ existsMatrixTrace (onePointZMod_5 p) ω s = s := by
  have hc := cardIdentity_4 hp
  rcases le_total ω 1 with hω | hω
  · obtain ⟨hd, hφ⟩ := cardInProof_21 (onePointZMod_5 p) ω (by rw [hc]; push_cast; linarith) hω
    norm_num [hc] at hd
    have hScIdentity_4 : (ω : ℝ) ≤ 1 := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_left (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩
  · obtain ⟨hd, hφ⟩ := minEqRightCardLt (onePointZMod_5 p) ω hc hω
      (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
    have hScIdentity_4 : (1 : ℝ) ≤ ω := by exact_mod_cast hω
    exact ⟨by rw [hd, min_eq_right (by linarith)],
      congrFun (hφ (by rw [← NNReal.coe_pos, hd]; linarith)) s⟩

theorem mulBoundInProof_43 {ω : ℝ≥0} (lo : 2 < p * (ω : ℝ)) (hi : 2 * (ω : ℝ) ≤ p)
    (h : ¬ (2 < 3 * (ω : ℝ) ∧ 3 * (ω : ℝ) < 4)) : 5 * (onePointZMod_10 (onePointZMod_5 p) ω : ℝ) ≤ 3 * ω := by
  have hq1Impl : (1 : ℝ) ≤ p := by norm_cast; omega
  have key := mulBoundInProof_48 (onePointZMod_5 p) ω (cardIdentity_4 hp) fun i ⟨hi1, hi2Impl⟩ => by
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have hle : (p : ℝ) ^ i ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ hq1Impl (by omega)
      rw [zpow_neg_one] at hle
      have : (p : ℝ)⁻¹ * (p * ω) = ω := by field_simp
      nlinarith [inv_pos.mpr (zero_lt_one.trans_le hq1Impl)]
    · exact h (by simpa using And.intro hi1 hi2Impl)
    · have hle : (p : ℝ) ^ (1 : ℤ) ≤ (p : ℝ) ^ i := zpow_le_zpow_right₀ hq1Impl (by omega)
      rw [zpow_one] at hle
      linarith
  exact_mod_cast key

end Three

end ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory
