module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.LiftCondition
public import P.EffectiveFunctionFields.IntegralPointCorollaries.CorollariesIntegral2

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves

theorem encardBound_9 (rootInProof : NumberFieldCondition_22) (sum : ErrNumberFieldCondition_3) {G : ℕ → ℕ} (hG : ValuationCondition G)
    (facts : NumberFieldIntermediateField G) (fibre : CorollariesCondition_5 G) (d H : ℕ) {K : Type} [Field K] [NumberField K]
    (a b c : K) (S : Set K) (T : Set (K × K)) (W : ℝ) (hd : finrank ℚ K ≤ d) (hc : c ≠ 0) (hCLeH : ht c ≤ H)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hS : IntermediateField.adjoin ℚ S = ⊤) (hW : 0 ≤ W)
    (hSW : ∀ z ∈ S, ht z ≤ 10100 * (1 + W) + H) (hab : ht a + ht b ≤ 10100 * (1 + W))
    (hT : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ W ≤ logHeightFinrank_2 a b p.1 ∧ ∀ w : FinitePlace K, w 6 = 1 →
      w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1) :
    T.encard ≤ corollariesIntegral_6 G d H := by
  obtain ⟨hmono, hBaseMembership⟩ := hG
  obtain ⟨hdisc, hHdiscFacts⟩ := facts K
  set k : ℕ := 40400 * (G d + 1) with hk
  set g : ℕ := 10 ^ 4 * (k + 1) with hg
  set B : ℕ := 25 + 6 * H + 4 * G g with hB
  set TrdegOverCondition : ℕ := G d * (1 + 10100 * (1 + B) + H) with hMaxBound_2
  set box : ℕ := 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * TrdegOverCondition + 2 * G g + 10)) with prodMulDistribHprod
  have hbound : corollariesIntegral_6 G d H = 2 * G g + 20 + G (d + box) ^ 2 := rfl
  rw [hbound]
  set d' := finrank ℚ K
  set D : ℝ := Real.log |(discr K : ℝ)|
  have subIff_4 : ∀ x : K, 0 ≤ ht x := fun x => div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have hD0 : 0 ≤ D := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hDLeCard : d < G d := by
    have h1 : d + 2 ≤ (d + 2) ^ (d + 2) := Nat.le_self_pow (by omega) _
    have h2 := hBaseMembership d
    omega
  have hKLeG : k ≤ g := by
    have h4 : (10 : ℕ) ^ 4 = 10000 := by norm_num
    rw [hg, h4]
    omega
  have hQ : d' ≤ g := by omega
  have hDifferentiableAtIdentity_3 : (0 : ℝ) ≤ G d := Nat.cast_nonneg _
  have hCastNonnegIdentity_17 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hValueEqZero_15 : (k : ℝ) + 1 = 40400 * ((G d : ℝ) + 1) + 1 := by rw [hk]; push_cast; ring
  have hMulBound_24 : (g : ℝ) + 1 = 10 ^ 4 * ((k : ℝ) + 1) + 1 := by rw [hg]; push_cast; ring
  have hCastLeIdentity_7 : ((G d' : ℕ) : ℝ) ≤ G d := Nat.cast_le.mpr (hmono hd)
  have hClosedBallMembership : (0 : ℝ) ≤ 10100 * (1 + W) + H := by positivity
  have hDX : D ≤ G d * (1 + (10100 * (1 + W) + H)) :=
    (hdisc S _ hS hClosedBallMembership hSW).trans (mul_le_mul_of_nonneg_right hCastLeIdentity_7 (by linarith))
  have hTe : ∀ p ∈ T, p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b ∧ ∀ w : FinitePlace K, w 6 = 1 → w c = 1 → w a ≤ 1 →
      w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 → w p.1 ≤ 1 := fun p hp => ⟨(hT p hp).1, (hT p hp).2.2⟩
  have valuationCondition_94 : ∀ T' ⊆ T, ((2 * G g + 20 : ℕ) : ℕ∞) < T'.encard → ∃ p ∈ T', logHeightFinrank_2 a b p.1 ≤
      (ht a + ht b + ht c) / ((k : ℝ) + 1) + 2 * max 0 (D / ((g : ℝ) + 1) + G g) + 10 :=
    fun T' hsub hlt => sum G (fun e f => f ≤ e) (fun e _ L => L / (e + 1) + G e) fibre k K a b c T' hQ hc hΔ
      (fun p hp => hTe p (hsub hp)) hlt
  clear_value box TrdegOverCondition B g k D
  rcases le_or_gt T.encard ((2 * G g + 20 : ℕ) : ℕ∞) with h1 | h1
  · exact h1.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  obtain ⟨p, hp, hwp⟩ := valuationCondition_94 T subset_rfl h1
  have hW1Impl : W ≤ logHeightFinrank_2 a b p.1 := (hT p hp).2.1
  have hAlgebraMapEqUnfold : (40400 : ℝ) ≤ (k : ℝ) + 1 := by rw [hValueEqZero_15]; nlinarith
  have hk1Impl : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hA1 : (ht a + ht b + ht c) / ((k : ℝ) + 1) ≤ (1 + W) / 4 + H := by
    rw [div_le_iff₀ (by linarith)]
    have e1 : (1 + W) / 4 * 40400 ≤ (1 + W) / 4 * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left hAlgebraMapEqUnfold (by linarith)
    have e2 : (H : ℝ) * 1 ≤ H * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_left hk1Impl hH0
    nlinarith
  have hAddIdentity_66 : 404000000 * ((G d : ℝ) + 1) ≤ (g : ℝ) + 1 := by rw [hMulBound_24, hValueEqZero_15]; nlinarith
  have hA2 : D / ((g : ℝ) + 1) ≤ (1 + W) / 8 + 1 + H := by
    rw [div_le_iff₀ (by linarith)]
    have e1 : ((1 + W) / 8 + 1 + H) * (404000000 * ((G d : ℝ) + 1)) ≤ ((1 + W) / 8 + 1 + H) * ((g : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hAddIdentity_66 (by linarith)
    nlinarith [mul_nonneg hDifferentiableAtIdentity_3 hW, mul_nonneg hDifferentiableAtIdentity_3 hH0]
  have hmax : max 0 (D / ((g : ℝ) + 1) + G g) ≤ (1 + W) / 8 + 1 + H + G g :=
    max_le (by linarith) (by linarith)
  have integerInProof_17 : ((B : ℕ) : ℝ) = 25 + 6 * H + 4 * G g := by rw [hB]; push_cast; ring
  have supportCoeff_38 : W ≤ B := by rw [integerInProof_17]; linarith
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hAddIdentity_425 : ((TrdegOverCondition : ℕ) : ℝ) = G d * (1 + 10100 * (1 + (B : ℝ)) + H) := by rw [hMaxBound_2]; push_cast; ring
  have hByIdentity_454 : D ≤ TrdegOverCondition := by
    rw [hAddIdentity_425]
    refine hDX.trans (mul_le_mul_of_nonneg_left ?_ hDifferentiableAtIdentity_3)
    linarith
  have hAddEqHab : ht a + ht b ≤ 10100 * (1 + (B : ℝ)) := hab.trans (by linarith)
  set B₂ : ℝ := 10100 * (1 + (B : ℝ)) + H + 2 * TrdegOverCondition + 2 * G g + 10 with hB₂
  set T₂ : Set (K × K) := {q ∈ T | B₂ < logHeightFinrank_2 a b q.1}
  have hEncardEqBy : T₂.encard ≤ ((2 * G g + 20 : ℕ) : ℕ∞) := by
    by_contra hlt
    obtain ⟨q, hq, hwq⟩ := valuationCondition_94 T₂ (fun q hq => hq.1) (not_le.mp hlt)
    have e1 : (ht a + ht b + ht c) / ((k : ℝ) + 1) ≤ ht a + ht b + ht c :=
      div_le_self (by linarith [subIff_4 a, subIff_4 b, subIff_4 c]) hk1Impl
    have e2 : D / ((g : ℝ) + 1) ≤ D := div_le_self hD0 (by linarith)
    have e3Impl : max 0 (D / ((g : ℝ) + 1) + G g) ≤ TrdegOverCondition + G g := max_le (by positivity) (by linarith)
    have e4 := hq.2
    linarith
  have hBoxEqAdd : ((box : ℕ) : ℝ) = 100 * (1 + 10100 * (1 + (B : ℝ)) + B₂) := by
    rw [prodMulDistribHprod, hB₂]; push_cast; ring
  set CoeffConstantZeroCondition : Set K := {x | ht x ≤ ((box : ℕ) : ℝ)}
  have hsub : T ⊆ T₂ ∪ CoeffConstantZeroCondition ×ˢ CoeffConstantZeroCondition := by
    intro q hq
    by_cases hbig : B₂ < logHeightFinrank_2 a b q.1
    · exact Or.inl ⟨hq, hbig⟩
    · have hle := not_lt.mp hbig
      have h2 := (rootInProof K a b q.1 q.2 (hT q hq).1 hΔ).1
      have h3 : ht q.1 + ht q.2 ≤ ((box : ℕ) : ℝ) := by rw [hBoxEqAdd]; linarith
      have h01Impl := subIff_4 q.1
      have hAddSubgroupBound := subIff_4 q.2
      exact Or.inr ⟨show ht q.1 ≤ ((box : ℕ) : ℝ) by linarith, show ht q.2 ≤ ((box : ℕ) : ℝ) by linarith⟩
  have hEncardIdentity_3 : CoeffConstantZeroCondition.encard ≤ G (d + box) :=
    (hHdiscFacts box).trans (Nat.cast_le.mpr (hmono (by omega)))
  calc T.encard ≤ T₂.encard + (CoeffConstantZeroCondition ×ˢ CoeffConstantZeroCondition).encard := (Set.encard_mono hsub).trans (Set.encard_union_le _ _)
    _ ≤ ((2 * G g + 20 : ℕ) : ℕ∞) + (G (d + box) : ℕ∞) * G (d + box) := by
      rw [Set.encard_prod]
      gcongr
    _ = _ := by push_cast; ring

end Corollaries.Integral
