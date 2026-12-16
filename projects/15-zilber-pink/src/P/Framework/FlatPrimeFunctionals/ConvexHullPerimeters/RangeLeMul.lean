module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.SubBound

@[expose] public section

open Bornology Real
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SinCosTheory
variable {V V' : Type} [Fintype V] [Fintype V'] {θ : ℝ}

theorem rangeEqCosSin (p q r : EuclideanPlane) (θ : ℝ) :
    valueEqZero_7 (Set.range ![p, q, r]) θ + valueEqZero_7 (Set.range ![p, q, r]) (θ + π) =
      (|cosSin θ (p - q)| + |cosSin θ (q - r)| + |cosSin θ (r - p)|) / 2 := by
  rw [rangeEqMax_5, rangeEqMax_5, cosSinIdentity_2, cosSinIdentity_2, cosSinIdentity_2, cosSinIdentity,
    cosSinIdentity, cosSinIdentity]
  rcases abs_cases (cosSin θ p - cosSin θ q) with ⟨h1, h1Impl⟩ | ⟨h1, h1Impl⟩ <;>
  rcases abs_cases (cosSin θ q - cosSin θ r) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (cosSin θ r - cosSin θ p) with ⟨h3, h3Impl⟩ | ⟨h3, h3Impl⟩ <;>
  rw [h1, h2, h3] <;> simp only [max_def] <;> split_ifs <;> linarith

theorem rangeEqMax_6 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : 0 ≤ cos θ) :
    valueEqZero_7 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (cosSin θ !₂[a', 0]) (cosSin θ !₂[c', L]) := by
  refine le_antisymm (rangeLeC fun i => ?_) (max_le
    (cosSinLeRange ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (cosSinLeRange ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  fin_cases i <;> simp [cosSinEqCos, le_max_iff] <;>
    first
    | exact Or.inl (by nlinarith [mul_le_mul_of_nonneg_right ha h])
    | exact Or.inr (by nlinarith [mul_le_mul_of_nonneg_right hc h])

theorem rangeEqMax_2 {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (h : cos θ ≤ 0) :
    valueEqZero_7 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (cosSin θ !₂[a, 0]) (cosSin θ !₂[c, L]) := by
  refine le_antisymm (rangeLeC fun i => ?_) (max_le
    (cosSinLeRange ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (cosSinLeRange ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  fin_cases i <;> simp [cosSinEqCos, le_max_iff] <;>
    first
    | exact Or.inl (by nlinarith [mul_le_mul_of_nonpos_right ha h])
    | exact Or.inr (by nlinarith [mul_le_mul_of_nonpos_right hc h])

theorem rangeIdentity_68 (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, -d ≤ k i 1) (ha : ∃ i, k i 0 = a)
    (ha' : ∃ i, k i 0 = a') (hθ : 0 ≤ sin θ) :
    valueEqZero_7 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = valueEqZero_7 (Set.range k) θ := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨i', hi'⟩ := ha'
  have : Nonempty V := ⟨i⟩
  refine le_antisymm (rangeLeC ?_) (rangeLeC fun v =>
    cosSinLeRange (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl v) θ)
  rintro (v | j)
  · exact cosSinLeRange k v θ
  · fin_cases j
    · refine le_trans ?_ (cosSinLeRange k i θ)
      simp [cosSinEqCos, cosSin, hi]
      nlinarith [mul_le_mul_of_nonneg_right (h i) hθ]
    · refine le_trans ?_ (cosSinLeRange k i' θ)
      simp [cosSinEqCos, cosSin, hi']
      nlinarith [mul_le_mul_of_nonneg_right (h i') hθ]

theorem rangeEqMax_3 (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ : sin θ ≤ 0) :
    valueEqZero_7 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (cosSin θ !₂[a, -d]) (cosSin θ !₂[a', -d]) := by
  refine le_antisymm (rangeLeC ?_)
    (max_le (cosSinLeRange (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
      (cosSinLeRange (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (v | j)
  · obtain ⟨h1, h2, h3⟩ := h v
    rw [Sum.elim_inl, cosSinEqCos, cosSinEqCos, cosSin, le_max_iff]
    have := mul_le_mul_of_nonpos_right h3 hθ
    rcases le_total 0 (cos θ) with hc | hc
    · right; nlinarith [mul_le_mul_of_nonneg_right h2 hc]
    · left; nlinarith [mul_le_mul_of_nonpos_right h1 hc]
  · fin_cases j <;> simp

theorem cosSinLeMax {p : EuclideanPlane} {H : ℝ} (h0 : p 0 * cos θ ≤ 0) (h1 : 0 ≤ p 1) (h2 : p 1 ≤ H) :
    cosSin θ p ≤ max (cosSin θ 0) (cosSin θ !₂[0, H]) := by
  rw [cosSinEqZero, cosSinEqCos, cosSin, le_max_iff]
  rcases le_total 0 (sin θ) with hs | hs
  · right; nlinarith [mul_le_mul_of_nonneg_right h2 hs]
  · left; nlinarith [mul_le_mul_of_nonpos_right h1 hs]

theorem rangeIdentity_51 (y : V → EuclideanPlane) {u v : V} {H : ℝ} (hu : y u = 0) (hvImpl : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlane)
    (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ : ℝ) :
    valueEqZero_7 (Set.range fun o : Option V => o.elim b y) θ - valueEqZero_7 (Set.range y) θ =
      valueEqZero_7 (Set.range ![0, !₂[0, H], b]) θ - valueEqZero_7 (Set.range ![0, !₂[0, H]]) θ := by
  have : Nonempty V := ⟨u⟩
  have hM : max (cosSin θ 0) (cosSin θ !₂[0, H]) ≤ valueEqZero_7 (Set.range y) θ :=
    max_le (by rw [← hu]; exact cosSinLeRange y u θ) (by rw [← hvImpl]; exact cosSinLeRange y v θ)
  rw [rangeEqMax_4, rangeEqMax_5, rangeEqMax]
  rcases le_total 0 (cos θ) with hc | hc
  · have hb' := cosSinLeMax (θ := θ) (p := b) (H := H) (by nlinarith [hb.1]) hb.2.1 hb.2.2
    rw [max_eq_right (hb'.trans hM), ← max_assoc, max_eq_left hb', sub_self, sub_self]
  · have hS : valueEqZero_7 (Set.range y) θ = max (cosSin θ 0) (cosSin θ !₂[0, H]) :=
      le_antisymm (rangeLeC fun w => cosSinLeMax (θ := θ) (p := y w) (H := H)
        (by nlinarith [(hy w).1]) (hy w).2.1 (hy w).2.2) hM
    rw [hS, max_comm (cosSin θ b), max_assoc]

theorem cosLeSin {s : ℝ} (hs : 0 ≤ s) (h1 : min s (π / 2) ≤ θ) (h2 : θ ≤ π / 2) :
    s * cos θ ≤ sin θ := by
  have h0 : 0 ≤ θ := (le_min hs (by positivity)).trans h1
  rcases eq_or_lt_of_le h2 with rfl | h2
  · simp
  have hMinLeIffIdentity : s ≤ θ := by
    rcases le_total s (π / 2) with h | h
    · rwa [min_eq_left h] at h1
    · rw [min_eq_right h] at h1; linarith
  have := hMinLeIffIdentity.trans (le_tan h0 h2)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h2⟩)] at this

theorem cosSinBound_4 {p : EuclideanPlane} {ϖ Y H : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ) (hY : 0 ≤ Y)
    (hp : p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1 : min (Y / H) (π / 2) ≤ θ)
    (h2 : θ ≤ π - min (ϖ / H) (π / 2)) :
    cosSin θ p ≤ cosSin θ !₂[0, H] := by
  have hY' := le_min (div_nonneg hY hH.le) (by positivity : (0 : ℝ) ≤ π / 2)
  have valuationAlgebraMap_7 := le_min (div_nonneg hϖ hH.le) (by positivity : (0 : ℝ) ≤ π / 2)
  rw [cosSin, cosSinEqCos, hp.1]
  rcases le_total θ (π / 2) with h | h
  · have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h⟩
    have := cosLeSin (div_nonneg hY hH.le) h1 h
    rw [div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonneg_right hp.2.2 hc]
  · have hc : cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos])
    have := cosLeSin (θ := π - θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀ hH] at this
    nlinarith [mul_le_mul_of_nonpos_right hp.2.1 hc]

theorem rangeBound_19 (base : V → EuclideanPlane) (k : V' → EuclideanPlane) (t : EuclideanPlane) (h0 : ∃ i, k i = 0) (θ : ℝ) :
    valueEqZero_7 (Set.range fun o : Option V => o.elim t base) θ ≤
      valueEqZero_7 (Set.range (Sum.elim base fun i => t + k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine rangeLeC ?_
  rintro (_ | v)
  · show cosSin θ t ≤ _
    simpa only [Sum.elim_inr, hi, add_zero] using
      cosSinLeRange (Sum.elim base fun i => t + k i) (.inr i) θ
  · exact cosSinLeRange (Sum.elim base fun i => t + k i) (.inl v) θ

theorem rangeBound_20 [Nonempty V'] (base : V → EuclideanPlane) (k : V' → EuclideanPlane) (t : EuclideanPlane)
    (h : ∀ v, cosSin θ (base v) ≤ cosSin θ t) :
    valueEqZero_7 (Set.range fun o : Option V => o.elim t base) θ + valueEqZero_7 (Set.range k) θ ≤
      valueEqZero_7 (Set.range (Sum.elim base fun i => t + k i)) θ := by
  have h1 : valueEqZero_7 (Set.range fun o : Option V => o.elim t base) θ ≤ cosSin θ t :=
    rangeLeC fun o => by cases o; exacts [le_rfl, h _]
  have h2 : valueEqZero_7 (Set.range k) θ ≤
      valueEqZero_7 (Set.range (Sum.elim base fun i => t + k i)) θ - cosSin θ t :=
    rangeLeC fun i => by
      rw [le_sub_iff_add_le, add_comm, ← cosSinIdentity_3]
      exact cosSinLeRange (Sum.elim base fun i => t + k i) (.inr i) θ
  linarith

omit [Fintype V'] in
theorem rangeBound_9 [Nonempty V'] {k : V' → EuclideanPlane} {δ : ℝ} (hk : ∀ i, ‖k i‖ ≤ δ) (θ : ℝ) :
    valueEqZero_7 (Set.range k) θ ≤ δ :=
  rangeLeC fun i => (le_abs_self _).trans ((cosSinLeNorm θ (k i)).trans (hk i))

omit [Fintype V'] in
theorem rangeLeMul_5 [Nonempty V'] {k : V' → EuclideanPlane} {δ s : ℝ} (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ)
    (h0 : 0 ≤ θ)
    (h1 : θ ≤ s) (h2 : θ ≤ π / 2) : valueEqZero_7 (Set.range k) θ ≤ δ * s := by
  refine rangeLeC fun i => ?_
  obtain ⟨hValueNeZero_38, hi⟩ := hk i
  have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h2⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have h1Impl : |k i 1| ≤ δ := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (k i) 1).trans hi
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1Impl
  rw [cosSin]
  nlinarith [mul_le_mul_of_nonneg_right hValueNeZero_38 hc, mul_le_mul_of_nonneg_right (le_abs_self (k i 1)) hs,
    mul_le_mul_of_nonneg_right h1Impl hs, mul_le_mul_of_nonneg_left ((sin_le h0).trans h1) hδ]

end ArithmeticProofFramework.FlatRealization.SinCosTheory
