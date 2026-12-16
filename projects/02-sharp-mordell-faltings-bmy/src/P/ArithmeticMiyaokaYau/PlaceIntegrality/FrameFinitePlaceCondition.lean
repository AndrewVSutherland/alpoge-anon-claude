import P.ArithmeticMiyaokaYau.NodalCharts.NumberFieldSmoothCurveCondition3
import P.ArithmeticMiyaokaYau.SlopeInequalities.DimNonunits
import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame
import P.ArithmeticMiyaokaYau.SlopeInequalities.WBound

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves NumberField DynamicalSetting PluricanonicalDegree
open scoped Classical

def FrameFinitePlaceCondition : Prop := NumberFieldSmoothCurveCondition_12 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : ComputableIrreducibleCondition F K n) (X : Frame AlgebraicClosureCarrier K)
  (l : FinitePlace F) (s : ℝ), 2 ≤ genusImpl AlgebraicClosureCarrier K → (∀ y, P.RationalPointInProof F y ↔ y ∈ Set.range j) → P.RationalPointInProof F X.x →
    SchemeIsIntegralCondition C (l.maximalIdeal.valuation F).valuationSubring s → ∃ (ν : ℕ) (m : ℕ → ℕ),
      ν ≤ dim (genusImpl AlgebraicClosureCarrier K) 2 ∧ (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧
        OddAbsoluteValueCondition P X (genusImpl AlgebraicClosureCarrier K) l ν m

section

variable {F : Type} [Field F] {C : SmoothCurve F} {O : ValuationSubring F} {g : ℕ} {s : ℝ}

theorem onePosInl {ν : ℕ} (h : SchemeIsIntegralCondition_2 C O ν) : SchemeIsIntegralCondition C O ν := by
  obtain ⟨𝒳, _, t, i, h⟩ := h
  refine ⟨ν, 𝒳, _, t, i, 1, h, fun _ => one_pos, fun y => ?_, fun k _ o T hT => ?_⟩
  · obtain ⟨U, θ, h1, h2⟩ := h.2.2.2.1 y
    exact ⟨U, θ, h1, h2, fun _ _ => .inl rfl⟩
  · have := (Set.encard_le_encard (s := T) fun p hp => hT p hp).trans (h.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    simpa using this

theorem sNonneg (h : SchemeIsIntegralCondition C O s) : 0 ≤ s := by
  obtain ⟨_, _, _, _, _, _, -, -, -, h⟩ := h
  simpa using h F (AlgebraicGeometry.Spec.map (CommRingCat.ofHom O.subtype)) ∅ (by simp)

theorem addBoundEqPow (hg : 2 ≤ g) (s : ℝ) : ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ addBound_20 g s = (2 * g - 2) * (1 - α) + 3 * (α ^ 2 * s) := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold addBound_20
  split_ifs with h
  · exact ⟨1, zero_le_one, le_rfl, by ring⟩
  · have hs : 0 < s := by linarith
    exact ⟨(2 * g - 2) / (6 * s), div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith),
      by field_simp; ring⟩

theorem addBoundNonneg_2 (hg : 2 ≤ g) (hs : 0 ≤ s) : 0 ≤ addBound_20 g s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨α, -, h, e⟩ := addBoundEqPow hg s
  exact e ▸ add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

theorem addBoundLeMul (hg : 2 ≤ g) (s : ℝ) : addBound_20 g s ≤ 3 * s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold addBound_20
  split_ifs with h
  · rfl
  · rw [sub_le_comm, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (2 * g - 2 - 6 * s)]

theorem inlBound (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) : ∃ J, ∀ (ν : ℕ) (m : ℕ → ℕ) (s : ℝ), ν ≤ dim g 2 → (∀ i, 0 < m i) →
    ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s → ∃ κ : IntMetricSpaceMulActionDepClass g J, κ.ν = ν ∧ (∀ j < ν, κ.m j ≤ m j) ∧
      κ.addBound_20 ≤ addBound_20 g s + ε := by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨J, hJImpl⟩ := exists_nat_ge ((2 * g - 2 + 3 * dim g 2) / ε)
  refine ⟨J, fun ν m s hν hm hs => ?_⟩
  obtain ⟨α, a0, a1, e⟩ := addBoundEqPow hg s
  have J0Impl : (0 : ℝ) < J + 1 := by positivity
  have f1 := Nat.floor_le (mul_nonneg a0 J0Impl.le)
  have f2 := Nat.lt_floor_add_one (α * (J + 1))
  obtain ⟨κ, k1Impl, k2Impl, k3⟩ : ∃ κ : IntMetricSpaceMulActionDepClass g J, κ.ν = ν ∧ (∀ j < ν, κ.m j = min (m j) (J + 1)) ∧
      κ.α * (J + 1) = ⌊α * (J + 1)⌋₊ := by
    refine ⟨(⟨ν, by omega⟩, fun j => ⟨min (m j - 1) J, by omega⟩, ⟨⌊α * (J + 1)⌋₊, ?_⟩), rfl, fun j hj => ?_,
      div_mul_cancel₀ _ J0Impl.ne'⟩
    · have : (⌊α * (J + 1)⌋₊ : ℝ) < J + 2 := by nlinarith
      exact_mod_cast this
    · have := hm j
      simp only [IntMetricSpaceMulActionDepClass.m, dif_pos (hj.trans_le hν)]
      omega
  refine ⟨κ, k1Impl, fun j hj => k2Impl j hj ▸ min_le_left _ _, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (J + 1) := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ one_div_pos.2 J0Impl
  have b1Impl : κ.α ≤ α := le_of_mul_le_mul_right (k3 ▸ f1) J0Impl
  have b2Impl : α - κ.α ≤ δ := by rw [hδ, le_div_iff₀ J0Impl]; linarith
  have b3Impl : ∑ i ∈ Finset.range ν, (1 / κ.m i : ℝ) ≤ s + dim g 2 * δ := by
    refine (Finset.sum_le_sum (g := fun i => 1 / (m i : ℝ) + δ) fun i hi => ?_).trans ?_
    · rw [k2Impl i (Finset.mem_range.1 hi)]
      rcases min_choice (m i) (J + 1) with h | h <;> rw [h]
      · linarith
      · rw [hδ, Nat.cast_succ]
        exact le_add_of_nonneg_left (by positivity)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add hs (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hν) d0.le)
  have b4Impl : κ.z ≤ α ^ 2 * (s + dim g 2 * δ) :=
    mul_le_mul (pow_le_pow_left₀ κ.valueNonneg_90 b1Impl 2) (k1Impl ▸ b3Impl) (by positivity) (by positivity)
  have pointSubmoduleLePow : α ^ 2 * (dim g 2 * δ) ≤ dim g 2 * δ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ a0 a1)
  have phiInProof : (2 * g - 2 + 3 * dim g 2) * δ ≤ ε := by
    rw [hδ, mul_one_div, div_le_iff₀' J0Impl]
    rw [div_le_iff₀ hε] at hJImpl
    linarith
  have phiInProof_2 := mul_le_mul_of_nonneg_left b2Impl (by linarith : (0 : ℝ) ≤ 2 * g - 2)
  rw [e, IntMetricSpaceMulActionDepClass.addBound_20]
  linarith

end

section

variable {F K : Type} [Field F] [NumberField F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] {n g ν : ℕ} {P : ComputableIrreducibleCondition F K n}
  {X : Frame AlgebraicClosureCarrier K} {l : FinitePlace F} {m m' : ℕ → ℕ}

theorem impHq (h : OddAbsoluteValueCondition P X g l ν m) (hm : ∀ j < ν, m' j ≤ m j) : OddAbsoluteValueCondition P X g l ν m' :=
  h.imp fun _ h => ⟨h.1, fun n₀ n₁ h₀ h₁ h₂ q v hvImpl hq hq' => ⟨fun i i' k =>
    ((h.2 n₀ n₁ h₀ h₁ h₂ q v hvImpl hq hq').wr i i' k).imp fun c hc => ⟨hc.1, fun j hj => (hc.2 j hj).trans (by
      by_cases e : j < ν <;> simp only [e, if_true, if_false, le_refl]
      exact pow_le_pow_of_le_one (v.nonneg _) ((hvImpl.valuationLtOne_8 q).2 hq).le (hm j e))⟩,
    (h.2 n₀ n₁ h₀ h₁ h₂ q v hvImpl hq hq').sq⟩⟩

theorem integralCondition_3 (J : ℕ) (h : OddAbsoluteValueCondition P X g l ν m) (hm : ∀ i, 0 < m i)
    (hs : ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ 0) : IntegralCondition P X g l J 0 := by
  obtain rfl : ν = 0 := by_contra fun h0 => hs.not_gt (Finset.sum_pos
    (fun i _ => one_div_pos.2 (Nat.cast_pos.2 (hm i))) (Finset.nonempty_range_iff.2 h0))
  have : (J : ℝ) + 1 ≠ 0 := by positivity
  exact .inr ⟨(0, 0, .last _), impHq (ν := 0) h (by simp), by simp [IntMetricSpaceMulActionDepClass.addBound_20, IntMetricSpaceMulActionDepClass.z, IntMetricSpaceMulActionDepClass.α, IntMetricSpaceMulActionDepClass.ν, this]⟩

end

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
