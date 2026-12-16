import P.AbcPolynomialMethod.NumberFieldPlaces.ExplicitBoundsExpConditionCondition
import P.AbcPolynomialMethod.NumberFieldPlaces.Restrict
import P.AbcPolynomialMethod.PowerBasisCoordinates.MNeArithmetic

section

noncomputable section

namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory
open _root_.NumberField Module Polynomial Finset

theorem logDiscr_17 : NumberFieldFinrankCondition_134 := by
  intro n K _ _ σ m hK hradImpl
  classical
  obtain ⟨θ, f, Δ, co, hT⟩ := AbcToolkit.AlgOfSizeQuotOfSizeCondition.existsPolynomial K (n + 1) hK
  obtain ⟨e, he⟩ := CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.existsCardNumberField σ hK
  subst he
  set D : ℝ := 1 + Real.log |(discr K : ℝ)| with hD
  set B : ℝ := Real.exp (((2 * (n + 1) + DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 (n + 1) : ℕ) : ℝ)
      * D) with hB
  have hα : ∀ π : Fin (n + 1) → Fin (n + 1), ∃ a : K, (a = 0 ∧ ∀ y, y ∉
      CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.ElimExpCondition e π B) ∨
      (a ∈ CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.ElimExpCondition e π B ∧ ∀ y ∈ CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.ElimExpCondition e π B,
          ‖fun b => e b a‖ ≤ ‖fun b => e b y‖) := by
    intro π
    by_cases h : (CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.ElimExpCondition e π B).Nonempty
    · obtain ⟨a, ha, hminImpl⟩ := Set.exists_min_image (CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.ElimExpCondition e π B)
        (fun y => ‖fun b => e b y‖)
        (CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.numberFieldEmbeddings e π B) h
      exact ⟨a, Or.inr ⟨ha, hminImpl⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, fun y hy => h ⟨y, hy⟩⟩⟩
  choose α hα using hα
  refine ⟨α, ?_, fun π => ?_⟩
  · by_contra hK₀
    set K₀ := IntermediateField.adjoin ℚ (Set.range α) with ramificationIdxInProof
    set π := CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.arithmeticAbelianHeights_88 e K₀
    have hHouse_11 : (θ : K) ∉ K₀ :=
        fun h => hK₀ (CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.topIdentity_46 hK θ hT.linearIndependent K₀ h)
    set β : K := finrank K₀ K • (θ : K) - algebraMap K₀ K (Algebra.trace K₀ K θ) with hβ
    have hTraceIdentity_16 : Algebra.trace K₀ K β = 0 := by
      rw [hβ, map_sub, map_nsmul, Algebra.trace_algebraMap, sub_self]
    have hNeDistinct : β ≠ 0 := by
      intro h0
      apply hHouse_11
      have h1 : (finrank K₀ K : K) * (θ : K) ∈ K₀ := by
        have h0Impl : finrank K₀ K • (θ : K) = algebraMap K₀ K (Algebra.trace K₀ K θ) := by
          rw [hβ] at h0
          exact sub_eq_zero.1 h0
        rw [← nsmul_eq_mul, h0Impl]
        exact (Algebra.trace K₀ K θ).2
      have h2 : (finrank K₀ K : K) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos).ne'
      have h3 := K₀.mul_mem (K₀.inv_mem (K₀.natCast_mem (finrank K₀ K))) h1
      rwa [← mul_assoc, inv_mul_cancel₀ h2, one_mul] at h3
    have hintInProof : IsIntegral ℤ (θ : K) := RingOfIntegers.isIntegral_coe θ
    have hIsIntegralEqOfFinite : IsIntegral ℤ β :=
      (hintInProof.nsmul _).sub ((Algebra.isIntegral_trace hintInProof).algebraMap)
    have hdegImpl : finrank K₀ K ≤ n + 1 := by
      have := Module.finrank_mul_finrank ℚ K₀ K
      rw [hK] at this
      have hpos : 0 < finrank ℚ K₀ := Module.finrank_pos
      calc finrank K₀ K ≤ finrank ℚ K₀ * finrank K₀ K := Nat.le_mul_of_pos_left _ hpos
        _ = n + 1 := this
    have hH : ∀ b, ‖e b β‖ ≤ 2 * (n + 1) * house (θ : K) := by
      intro b
      have hs := CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.univEqTrace e K₀
          (CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.restrictImpl e K₀ b) (θ : K)
      have hb : e b (algebraMap K₀ K (Algebra.trace K₀ K θ)) = CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.restrictImpl e
          K₀ b
          (Algebra.trace K₀ K θ) := rfl
      rw [hβ, map_sub, map_nsmul, hb, ← hs]
      have hsum : ‖∑ b' ∈ univ.filter
          (fun b' => CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.restrictImpl e K₀ b' =
              CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.restrictImpl e K₀ b),
          e b' (θ : K)‖ ≤
          (n + 1) * house (θ : K) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _
            (house (θ : K)) fun b' _ => norm_embedding_le_house _ _).trans ?_
        rw [nsmul_eq_mul]
        have hc : ((univ.filter
            (fun b' => CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.restrictImpl e K₀ b' =
                CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.restrictImpl e K₀ b)).card :
            ℝ) ≤ n + 1 := by
          have := Finset.card_filter_le (univ : Finset (Fin (n + 1)))
            (fun b' => CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.restrictImpl e K₀ b' =
                CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.restrictImpl e K₀ b)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hc (house_nonneg _)
      have hOneBound_24 : ‖finrank K₀ K • e b (θ : K)‖ ≤ (n + 1) * house (θ : K) := by
        refine norm_nsmul_le.trans ?_
        have : ((finrank K₀ K : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast hdegImpl
        exact mul_le_mul this (norm_embedding_le_house _ _) (norm_nonneg _) (by positivity)
      calc _ ≤ _ := norm_sub_le _ _
        _ ≤ (n + 1) * house (θ : K) + (n + 1) * house (θ : K) := add_le_add hOneBound_24 hsum
        _ = 2 * (n + 1) * house (θ : K) := by ring
    have hD1 : 1 ≤ D := by
      have h1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
        have := Int.one_le_abs (NumberField.discr_ne_zero K)
        rw [← Int.cast_abs]
        exact_mod_cast this
      have := Real.log_nonneg h1
      linarith
    have logMax_18 : house (θ : K) ≤ Real.exp ((DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 (n + 1) : ℝ) *
        D) := by
      have h1 := hT.lBound_3
      unfold modularFormCard.logDiscr at h1
      calc house (θ : K) ≤ max 1 (house (θ : K)) := le_max_right _ _
        _ = Real.exp (Real.log (max 1 (house (θ : K)))) :=
          (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
        _ ≤ _ := Real.exp_le_exp.2 (by rw [hD]; exact h1)
    have expInProof_153 : ‖fun b => e b β‖ ≤ B := by
      refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun b => (hH b).trans ?_
      have hx : (2 * (n + 1) : ℝ) ≤ Real.exp (2 * (n + 1)) := by
        have := Real.add_one_le_exp (2 * (n + 1) : ℝ)
        linarith
      have hx' : Real.exp (2 * (n + 1)) ≤ Real.exp (2 * (n + 1) * D) :=
        Real.exp_le_exp.2 (le_mul_of_one_le_right (by positivity) hD1)
      calc 2 * (n + 1) * house (θ : K) ≤ Real.exp (2 * (n + 1) * D) * Real.exp
            ((DiscrNeZeroZsmulEqMulTheory.explicitBounds_13 (n + 1) : ℝ) * D) :=
            mul_le_mul (hx.trans hx') logMax_18 (house_nonneg _) (Real.exp_pos _).le
        _ = B := by
          rw [hB, ← Real.exp_add]
          congr 1
          push_cast
          ring
    have hWittVectorIdentity : β ∈ CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.ElimExpCondition e π B := ⟨hIsIntegralEqOfFinite, hNeDistinct,
        CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.univFilterGt e K₀ β hTraceIdentity_16, expInProof_153⟩
    rcases hα π with ⟨_, hnone⟩ | ⟨hS, _⟩
    · exact hnone β hWittVectorIdentity
    · have hmem : α π ∈ K₀ := IntermediateField.subset_adjoin ℚ _ ⟨π, rfl⟩
      exact hS.2.1 (CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.yEqZero_16 e K₀ (α π) hmem hS.2.2.1)
  · rcases hα π with ⟨h0, _⟩ | ⟨hS, hminImpl⟩
    · exact Or.inl h0
    · exact Or.inr
        ⟨fun b => e b (α π), CycleTypeRingOfIntegersTheory.MvPolynomialTermMonomialIhaCases.integralToIntAlgHomGt e π B hradImpl (α π) hS hminImpl,
            hS.2.2.2, rfl⟩


end ExplicitBounds.CountingFieldsBounds
