import P.EffectiveLogDerivatives.TangentVectorBounds.NatDegreeIdentity
import P.EffectiveLogDerivatives.TangentVectorBounds.AevalLeInl
import P.EffectiveLogDerivatives.TangentVectorBounds.InfinitePlaceLeLogHeight

noncomputable section

namespace Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory

open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix NumberField

namespace DataImpl

variable {ι κ μ ν F : Type} [Field F] [NumberField F] (D : DataImpl ι κ μ ν F)
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def mvPolynomialInProof_105 (V : D.T → F) (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ)
    (w : AbsoluteValue F ℝ) : ℝ :=
  Real.log (logMax_3 w D.y (D.v V) (b w) (fun j => D.p j (k w j)) D.e)

theorem logBound_52 (absoluteValueInProof_13 : NumberFieldFinitePlaceCondition_4)
    (hom : ∀ c, (D.ackBound c).IsHomogeneous (D.asIdealEqP c) ∧ (D.den c).IsHomogeneous (D.asIdealEqP c))
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j)) {g : ℕ} (V : D.T → F) (hV : DerivationPderivCondition g D.x V)
    (hrel : ∀ l, Bounded g (D.rel l)) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) (hNeInProof : ∃ a, D.valuationInProof_2 V a ≠ 0)
    (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ)
    (hb : ∀ (w : AbsoluteValue F ℝ) a, w (D.y a) ≤ w (D.y (b w)))
    (hk : ∀ (w : AbsoluteValue F ℝ) j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k w j)))) :
    (Function.support fun w : FinitePlace F => D.mvPolynomialInProof_105 V b k w.1).Finite ∧
      ∃ (a' : InfinitePlace F → D.T) (b' : FinitePlace F → D.T),
        ∑ v : InfinitePlace F, v.mult * D.mvPolynomialInProof_105 V b k v.1 + ∑ᶠ w : FinitePlace F, D.mvPolynomialInProof_105 V b k w.1 ≤
          infinitePlaceMult (fun l => V l / D.x l) (fun l (_ : Unit) => D.x l) a' b' +
            ∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j),
              PairForm.normFinrank w := by
  classical
  obtain ⟨q, nn, hq, -⟩ := absoluteValueInProof_13 F
  have hpk := fun w : AbsoluteValue F ℝ => D.comapEqValuation hom V hV hrel hNeInProof hD w (b w) (k w) (hb w) (hk w)
  choose lw hpos hcaseImpl using hpk
  have hr0 : ∀ w : AbsoluteValue F ℝ, V (lw w) / D.x (lw w) ≠ 0 := fun w h => by
    have h1 := hpos w
    rw [h, map_zero] at h1
    exact lt_irrefl _ h1
  have honeImpl : ∀ w : FinitePlace F, w (V (lw w.1) / D.x (lw w.1)) = 1 → w (D.x (lw w.1)) = 1 →
      D.mvPolynomialInProof_105 V b k w.1 = 0 := fun w h1 h2 => by
    unfold mvPolynomialInProof_105
    rcases hcaseImpl w.1 with ⟨h3, -⟩ | ⟨j, -, h3⟩
    · rw [h3]
      change Real.log (w (V (lw w.1) / D.x (lw w.1)) * w (D.x (lw w.1))) = 0
      rw [h1, h2, mul_one, Real.log_one]
    · rw [h3]
      change Real.log (w (V (lw w.1) / D.x (lw w.1))) = 0
      rw [h1, Real.log_one]
  have hS : (Function.support fun w : FinitePlace F => D.mvPolynomialInProof_105 V b k w.1).Finite := by
    refine (finitePlaceDistinct_2 (Sum.elim (fun l => V l / D.x l) D.x)).subset fun w hw => ?_
    by_contra hcon
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_not] at hcon
    exact hw (honeImpl w (hcon (.inl (lw w.1)) (hr0 w.1)) (hcon (.inr (lw w.1)) (D.valueNeZero_67 _)))
  refine ⟨hS, fun v => lw v.1, fun w => lw w.1, infinitePlaceLeLogHeight (D.mvPolynomialInProof_105 V b k)
    (fun w => ∑ᶠ (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j), PairForm.normFinrank w)
    _ _ _ _ ?_ ?_ hS ?_ ?_⟩
  · intro v
    have hx0 : 0 < v.1 (D.x (lw v.1)) := v.1.pos (D.valueNeZero_67 _)
    change Real.log (logMax_3 v.1 D.y (D.v V) (b v.1) (fun j => D.p j (k v.1 j)) D.e) ≤
      Real.log (v.1 (V (lw v.1) / D.x (lw v.1)))
    rcases hcaseImpl v.1 with ⟨h1, h2⟩ | ⟨j, -, h1⟩
    · rw [h1, Real.log_mul (hpos v.1).ne' hx0.ne']
      have h3 : Real.log (v.1 (D.x (lw v.1))) ≤ 0 := Real.log_nonpos hx0.le h2
      linarith
    · rw [h1]
  · intro w
    have hx0 : 0 < w.1 (D.x (lw w.1)) := w.1.pos (D.valueNeZero_67 _)
    have hLogBound_49 : 0 ≤ ∑ᶠ (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j), PairForm.normFinrank w :=
      finsum_nonneg fun _ => Real.log_natCast_nonneg _
    change Real.log (logMax_3 w.1 D.y (D.v V) (b w.1) (fun j => D.p j (k w.1 j)) D.e) ≤ _
    rcases hcaseImpl w.1 with ⟨h1, h2⟩ | ⟨j, hj, h1⟩
    · rw [h1, Real.log_mul (hpos w.1).ne' hx0.ne']
      split_ifs with h
      · obtain ⟨_, hne1⟩ := h
        have hlt : w.1 (D.x (lw w.1)) < 1 := lt_of_le_of_ne h2 hne1
        have hle := Real.log_le_log hx0 ((hq w).2.2.2 _ hlt)
        rw [Real.log_inv] at hle
        change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) + Real.log (w.1 (D.x (lw w.1))) ≤
          Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) + _
        linarith
      · have h1Impl : w.1 (D.x (lw w.1)) = 1 := by
          push_neg at h
          exact h ()
        rw [h1Impl, Real.log_one]
        change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) + 0 ≤ Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - 0 + _
        linarith
    · rw [h1]
      split_ifs with h
      · obtain ⟨_, hne1⟩ := h
        have hyb : 0 < w.1 (D.y (b w.1)) := (w.1.pos D.hb₀).trans_le (hb w.1 D.b₀)
        have hxl : D.x (lw w.1) = aeval D.y (D.p j (k w.1 j)) / D.y (b w.1) ^ D.e j := by
          unfold DataImpl.x
          rw [hj]
          simp [DataImpl.ackBound, DataImpl.den]
        have hP := aevalLeInl w (hp j (k w.1 j)) D.y (b w.1) (hb w.1)
        have injectivePos_2 : 0 < w.1 (D.y (b w.1)) ^ D.e j := pow_pos hyb _
        have hle1 : w.1 (D.x (lw w.1)) ≤ 1 := by
          rw [hxl, map_div₀, map_pow, div_le_one injectivePos_2]
          exact hP
        have hlt : w.1 (aeval D.y (D.p j (k w.1 j))) < w.1 (D.y (b w.1)) ^ D.e j := by
          have h3 := lt_of_le_of_ne hle1 hne1
          rwa [hxl, map_div₀, map_pow, div_lt_one injectivePos_2] at h3
        have rangeInProof_117 : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j :=
          ⟨j, fun k' => ⟨b w.1, lt_of_le_of_lt (hk w.1 j k') hlt⟩⟩
        rw [finsum_eq_if, if_pos rangeInProof_117]
        unfold PairForm.normFinrank
        change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) ≤
          Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
        linarith
      · change Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) ≤ Real.log (w.1 (V (lw w.1) / D.x (lw w.1))) - 0 + _
        linarith
  · refine (finitePlaceDistinct_2 (Sum.elim (fun l => V l / D.x l) D.x)).subset fun w hw => ?_
    by_contra hcon
    simp only [Set.mem_setOf_eq, not_exists, not_and, not_not] at hcon
    apply hw
    have h1 : w (V (lw w.1) / D.x (lw w.1)) = 1 := hcon (.inl (lw w.1)) (hr0 w.1)
    have h2 : w (D.x (lw w.1)) = 1 := hcon (.inr (lw w.1)) (D.valueNeZero_67 _)
    simp [h1, h2]
  · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : κ → μ, ∀ j, aeval D.y (D.p j (k₀ j)) ≠ 0 := ⟨fun j => (hD j).choose,
      fun j => (hD j).choose_spec⟩
    refine (finitePlaceDistinct_2 (Sum.elim (fun c : κ × ι => aeval D.y (D.p c.1 (k₀ c.1)) / D.y c.2 ^ D.e c.1)
      fun j => aeval D.y (D.p j (k₀ j)))).subset fun w hw => ?_
    have hm : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j := by
      by_contra hc
      apply hw
      change (∑ᶠ (_ : ∃ j, ∀ k', ∃ a, w (aeval D.y (D.p j k')) < w (D.y a) ^ D.e j), PairForm.normFinrank w) = 0
      rw [finsum_eq_if, if_neg hc]
    obtain ⟨j, hj⟩ := hm
    obtain ⟨a, ha⟩ := hj (k₀ j)
    by_cases hya : D.y a = 0
    · refine ⟨.inr j, hk₀ j, ne_of_lt (lt_of_lt_of_le ha ?_)⟩
      rw [hya, map_zero]
      exact pow_le_one₀ le_rfl zero_le_one
    · refine ⟨.inl (j, a), div_ne_zero (hk₀ j) (pow_ne_zero _ hya), ne_of_lt ?_⟩
      change w (aeval D.y (D.p j (k₀ j)) / D.y a ^ D.e j) < 1
      have hAevalEqPow : 0 < w (D.y a) ^ D.e j := pow_pos (w.1.pos hya) _
      rw [map_div₀, map_pow, div_lt_one hAevalEqPow]
      exact ha

end DataImpl

end Arithmetic.TangentVectorBounds.IsHomogeneousAbsoluteValueTheory
