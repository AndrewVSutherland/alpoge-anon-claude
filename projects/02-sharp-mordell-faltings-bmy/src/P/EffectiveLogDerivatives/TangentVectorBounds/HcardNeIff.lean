import P.EffectiveLogDerivatives.TangentVectorBounds.MvPolynomial2
import P.EffectiveLogDerivatives.TangentVectorBounds.CardLeR
import P.EffectiveLogDerivatives.TangentVectorBounds.NormLeEval

noncomputable section

namespace Arithmetic.TangentVectorBounds

open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix NumberField Height Module AbcStatement
open Fintype (card)

namespace IsHomogeneousAbsoluteValueTheory

theorem rangeEqIdeal (absoluteValueInProof_13 : NumberFieldFinitePlaceCondition_4) {G G' : ℕ → ℕ} (hL : Lift G G') (hQ : NumberFieldQuotOfSizeCondition G)
    (hT : NumberFieldCardCondition_17 G) {g : ℕ} {ι κ μ ν F : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    [Field F] [NumberField F] (D : DataImpl ι κ μ ν F) (hcard : card ι + card κ + card μ + card ν ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded g (D.p j k))
    (hf : ∀ i, (D.f i).1.IsHomogeneous (D.n i) ∧ (D.f i).2.IsHomogeneous (D.n i) ∧ Bounded g (D.f i).1 ∧
      Bounded g (D.f i).2)
    (hdegImpl : finrank ℚ F ≤ g) (hD : ∀ j, ∃ k, aeval D.y (D.p j k) ≠ 0) :
    ∃ v : ι → F, (∀ (r : MvPolynomial ι ℤ) m, r.IsHomogeneous m → Bounded g r → aeval D.y r = 0 →
        differentiableOnGtFderiv D.y v r = 0) ∧
      ((∃ a b, v a * D.y b ≠ D.y a * v b) ∨ logHeight D.y ≤ G' g) ∧
      (∀ i, aeval D.y (D.f i).2 ≠ 0 → differentiableOnGtFderiv D.y v (D.f i).1 * aeval D.y (D.f i).2 ≠
          aeval D.y (D.f i).1 * differentiableOnGtFderiv D.y v (D.f i).2 ∨
        ht (aeval D.y (D.f i).1 / aeval D.y (D.f i).2) ≤ G' g) ∧
      ∀ (b : AbsoluteValue F ℝ → ι) (k : AbsoluteValue F ℝ → κ → μ),
        (∀ (w : AbsoluteValue F ℝ) a, w (D.y a) ≤ w (D.y (b w))) →
        (∀ (w : AbsoluteValue F ℝ) j k', w (aeval D.y (D.p j k')) ≤ w (aeval D.y (D.p j (k w j)))) →
        let size := fun w : AbsoluteValue F ℝ => Real.log (logMax_3 w D.y v (b w) (fun j => D.p j (k w j)) D.e)
        (Function.support fun w : FinitePlace F => size w.1).Finite ∧
          ∑ w : InfinitePlace F, w.mult * size w.1 + ∑ᶠ w : FinitePlace F, size w.1 ≤
            (∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval D.y (D.p j k)) < w (D.y a) ^ D.e j),
              PairForm.normFinrank w) + Real.log |(discr F : ℝ)| + logHeight D.y / (g + 1) + G' g := by
  obtain ⟨hG1Impl, hCardEqBy_11, hLeOfDvdIdentity, hAddEqBy_37, hAddEqBy_36⟩ := normLeEval hL g
  set g' := (g + 1) ^ 5 * G g with hg'
  have hι : card ι ≤ g := by omega
  have hg1 : 1 ≤ g := le_trans (Fintype.card_pos_iff.mpr ⟨D.b₀⟩) hι
  have hgg' : g ≤ g' := (Nat.le_succ g).trans hCardEqBy_11
  have hom := D.ackBoundIsHomogeneous (fun j k => (hp j k).1) fun i => ⟨(hf i).1, (hf i).2.1⟩
  have hpb : ∀ i, Bounded g (D.f i).1 ∧ Bounded g (D.f i).2 := fun i => ⟨(hf i).2.2.1, (hf i).2.2.2⟩
  have hrel : ∀ l, Bounded g' (D.rel l) := fun l => boundedDegree hCardEqBy_11 (D.boundedDegreeRel hg1 hp hpb l)
  have hcTImpl : card D.T ≤ g' := (D.cardLeR_2 hcard).trans hLeOfDvdIdentity
  obtain ⟨V, hV1, hV2, hV3⟩ := hT g' D.T F D.x hcTImpl (hdegImpl.trans hgg') D.valueNeZero_67
  have hPowEqPowBound : (G g' : ℝ) ≤ G' g := by exact_mod_cast (Nat.le_succ _).trans hAddEqBy_37
  refine ⟨D.v V, fun r m hr hb h0 => D.valueEqZero_505 V hV1 hr (boundedDegree hgg' hb) h0, ?_, ?_, ?_⟩
  · by_cases hNeInProof : ∃ a, D.valuationInProof_2 V a ≠ 0
    · obtain ⟨a, ha⟩ := hNeInProof
      left
      refine ⟨a, D.b₀, ?_⟩
      have hv0Impl : D.v V D.b₀ = 0 := by
        show D.y D.b₀ * D.valuationInProof_2 V D.b₀ = 0
        rw [D.valuationEqZero_2 hom V hV1 hrel, mul_zero]
      rw [hv0Impl, mul_zero]
      exact mul_ne_zero (mul_ne_zero D.hb₀ ha) D.hb₀
    · right
      push_neg at hNeInProof
      have hd' : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hdegImpl
      have addBoundCls : ∀ a, logHeight₁ (D.t a) ≤ g * G g' := fun a => by
        by_cases hya : D.y a = 0
        · rw [D.divEqInvMulEq, hya, zero_div, logHeight₁_zero]
          positivity
        · have h := hV2 (D.matrixIdentity_3 a hya)
          rw [← D.valuationEqMatrixIdentity_2 V a hya, hNeInProof a] at h
          rcases h with h | h
          · exact absurd rfl h
          · rw [D.matrixIdentityIdentity_23] at h
            have hFinrankIdentity : 0 ≤ ht (D.t a) := by
              unfold ht
              exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
            rw [logHeightEqFinrank_2]
            calc (finrank ℚ F : ℝ) * ht (D.t a) ≤ g * ht (D.t a) := mul_le_mul_of_nonneg_right hd' hFinrankIdentity
              _ ≤ g * G g' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      have hsum : ∑ a, logHeight₁ (D.t a) ≤ card ι * (g * G g') := by
        have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => addBoundCls a
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
        exact h
      have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
      have hfin : ((g * g * G g' : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hAddEqBy_36
      push_cast at hfin
      rw [← D.smulInvSmulEq_2, logHeight_smul_eq_logHeight _ D.hb₀]
      refine (logHeightBound_7 _).trans (hsum.trans ?_)
      calc (card ι : ℝ) * (g * G g') ≤ g * (g * G g') := mul_le_mul_of_nonneg_right hι' (by positivity)
        _ = g * g * G g' := by ring
        _ ≤ G' g := hfin
  · intro i hi2Impl
    by_cases hi1 : aeval D.y (D.f i).1 = 0
    · right
      rw [hi1, zero_div]
      unfold ht
      rw [logHeight₁_zero, zero_div]
      positivity
    · rcases hV2 ⟨.inr (.inr i), hi1, hi2Impl⟩ with h | h
      · left
        have htan := D.tangentImpl hom V hV1 hrel ⟨.inr (.inr i), hi1, hi2Impl⟩
        intro heq
        apply h
        rw [htan]
        change (differentiableOnGtFderiv D.y (D.v V) (D.f i).1 * aeval D.y (D.f i).2 -
          aeval D.y (D.f i).1 * differentiableOnGtFderiv D.y (D.v V) (D.f i).2) / aeval D.y (D.f i).2 ^ 2 = 0
        rw [heq, sub_self, zero_div]
      · right
        change ht (aeval D.y (D.f i).1 / aeval D.y (D.f i).2) ≤ G g' at h
        exact h.trans hPowEqPowBound
  · intro b k hb hk size
    by_cases hNeInProof : ∃ a, D.valuationInProof_2 V a ≠ 0
    · obtain ⟨hS, a', b', hle⟩ := D.logBound_52 absoluteValueInProof_13 hom (fun j k => (hp j k).1) V hV1 hrel hD hNeInProof b k hb hk
      refine ⟨hS, ?_⟩
      change ∑ w : InfinitePlace F, (w.mult : ℝ) * D.mvPolynomialInProof_105 V b k w.1 +
        ∑ᶠ w : FinitePlace F, D.mvPolynomialInProof_105 V b k w.1 ≤ _
      have coefficientNormMvPolynomial := hV3 a' b'
      have hAddIdentity_200 : (G g' : ℝ) + 1 ≤ G' g := by exact_mod_cast hAddEqBy_37
      have hH := D.logHeightBound_6 hom hQ hg1 hp hpb hι hdegImpl
      have hN : (card D.T : ℝ) ≤ ((g : ℝ) + 1) ^ 3 := by exact_mod_cast D.cardLeR_2 hcard
      have hH0 : 0 ≤ logHeight D.y := logHeight_nonneg _
      have hFInProof : (1 : ℝ) ≤ G g := by exact_mod_cast hG1Impl
      have hA : (1 : ℝ) ≤ (g : ℝ) + 1 := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
      have hA0Impl : ((g : ℝ) + 1) ≠ 0 := by positivity
      have hgA : (g : ℝ) ≤ (g : ℝ) + 1 := by linarith
      have hPowIdentity_368 : ((g' : ℕ) : ℝ) = ((g : ℝ) + 1) ^ 5 * G g := by
        rw [hg', Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have hSb : ∑ l, logHeight₁ (D.x l) ≤ ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) := by
        refine hH.trans ?_
        have h1 : (card D.T : ℝ) * (g * G g * (1 + logHeight D.y)) ≤
            ((g : ℝ) + 1) ^ 3 * (g * G g * (1 + logHeight D.y)) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
        have h2 : ((g : ℝ) + 1) ^ 3 * (g * G g * (1 + logHeight D.y)) ≤
            ((g : ℝ) + 1) ^ 3 * (((g : ℝ) + 1) * G g * (1 + logHeight D.y)) := by gcongr
        linarith [h1, h2, show ((g : ℝ) + 1) ^ 3 * (((g : ℝ) + 1) * G g * (1 + logHeight D.y)) =
          ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) by ring]
      have he : (logHeight D.y / ((g : ℝ) + 1) + 1 / ((g : ℝ) + 1)) * (((g : ℝ) + 1) ^ 5 * G g) =
          ((g : ℝ) + 1) ^ 4 * G g * (1 + logHeight D.y) := by
        rw [← add_div, div_mul_eq_mul_div, div_eq_iff hA0Impl]
        ring
      have hle1 : 1 / ((g : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; exact hA
      have hkeyImpl : (∑ l, logHeight₁ (D.x l)) / ((g' : ℝ) + 1) ≤ logHeight D.y / ((g : ℝ) + 1) + 1 := by
        rw [div_le_iff₀ (by positivity), hPowIdentity_368]
        have h3 : (logHeight D.y / ((g : ℝ) + 1) + 1 / ((g : ℝ) + 1)) * (((g : ℝ) + 1) ^ 5 * G g) ≤
            (logHeight D.y / ((g : ℝ) + 1) + 1) * (((g : ℝ) + 1) ^ 5 * G g + 1) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        linarith
      linarith
    · push_neg at hNeInProof
      have hvImpl : D.v V = 0 := funext fun a => by
        show D.y D.b₀ * D.valuationInProof_2 V a = 0
        rw [hNeInProof a, mul_zero]
      have heightLeFinrank : ∀ w : AbsoluteValue F ℝ, size w = 0 := fun w => by
        show Real.log (logMax_3 w D.y (D.v V) (b w) (fun j => D.p j (k w j)) D.e) = 0
        rw [hvImpl]
        simp [logMax_3, differentiableOnGtFderiv]
      refine ⟨Set.finite_empty.subset fun w hw => (hw (heightLeFinrank w.1)).elim, ?_⟩
      simp only [heightLeFinrank, mul_zero, Finset.sum_const_zero, finsum_zero, zero_add]
      have h1 : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : ∃ j, ∀ k, ∃ a, w (aeval D.y (D.p j k)) < w (D.y a) ^ D.e j),
          PairForm.normFinrank w := finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
      have h2 : 0 ≤ Real.log |(discr F : ℝ)| :=
        Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
      have h3 : 0 ≤ logHeight D.y / ((g : ℝ) + 1) := div_nonneg (logHeight_nonneg _) (by positivity)
      have h4 : (0 : ℝ) ≤ G' g := Nat.cast_nonneg _
      linarith

end IsHomogeneousAbsoluteValueTheory

open IsHomogeneousAbsoluteValueTheory in
theorem hcardNeIff : PointConditionCondition_7 := by
  intro absoluteValueInProof_13 G G' hL hQ hT g ι κ μ ν _ _ _ _ p e f n hcard hp hf F _ _ y hdegImpl hy hD
  obtain ⟨b₀, hb₀⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy
  exact rangeEqIdeal absoluteValueInProof_13 hL hQ hT ⟨p, e, f, n, y, b₀, hb₀⟩ hcard hp hf hdegImpl hD

end Arithmetic.TangentVectorBounds
