import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.FiniteDimensionalFinrankCondition
import P.TranscendenceValuations.BoundedComplexityLifts.PowEqNatAbs
import P.TranscendenceValuations.BoundedComplexityLifts.NonarchAbsValTotalWeight
set_option autoImplicit false

noncomputable section
namespace GrpLeadingCoeffNeZeroTheory
open GrpAlgebraicClosureTheory EffectiveEliminationInputs.EffectiveForm Height MvPolynomial
namespace matrixInProof_38
section
variable {K κ : Type} [Field K] [Fintype κ] (w : κ → K) (v : AbsoluteValue K ℝ) {g : ℕ} {P : MvPolynomial κ ℤ}
theorem evalLePow_2 (h : Bounded g P) : v (eval₂ (Int.castRingHom K) w P) ≤ 2 ^ g * valuationBound w v ^ g :=
  (aevalEqOptionEquivLeft w v P).trans (mul_le_mul (by exact_mod_cast h.2) (pow_le_pow_right₀ (oneLeValuationBound w v) h.1)
    (pow_nonneg (zero_le_one.trans (oneLeValuationBound w v)) _) (by positivity))
theorem fderivLeNonnegative (n : IsNonarchimedean v) (h : Bounded g P) : v (eval₂ (Int.castRingHom K) w P) ≤ valuationBound w v ^ g :=
  (optionEquivLeftEqAeval_2 w v n P).trans (pow_le_pow_right₀ (oneLeValuationBound w v) h.1)
end
variable (K : ValuationHeightToolkit.modularFormCard) {κ : Type} [Fintype κ]
theorem finrankStrictBound_6 : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.2 (by have := K.fin; exact Module.finrank_pos)
theorem totalWeightEqFinrank_2 : (totalWeight K.F : ℝ) = Module.finrank ℚ K.F := congrArg Nat.cast (NumberField.totalWeight_eq_finrank K.F)
theorem natDegreeBound {a : K.F} {w : κ → K.F} {k e : ℕ} (h : logHeight₁ a ≤ k * totalWeight K.F + e * ∑ l, logHeight₁ (w l)) :
    affineHeightEqLogHeight a ≤ k + e * ∑ l, affineHeightEqLogHeight (w l) := by
  simp only [xMemCard.heightIdentity_8 K]
  rw [← Finset.sum_div, div_le_iff₀ (finrankStrictBound_6 K), add_mul, mul_assoc, div_mul_cancel₀ _ (finrankStrictBound_6 K).ne', ← totalWeightEqFinrank_2]
  exact h
theorem add (a b : K.F) : affineHeightEqLogHeight (a + b : K.F) ≤ affineHeightEqLogHeight a + affineHeightEqLogHeight b + 1 := by
  have := div_le_div_of_nonneg_right (logHeight₁_add_le a b) (finrankStrictBound_6 K).le
  rw [add_div, add_div, ← xMemCard.heightIdentity_8 K, ← xMemCard.heightIdentity_8 K, ← xMemCard.heightIdentity_8 K, totalWeightEqFinrank_2, mul_div_cancel_left₀ _ (finrankStrictBound_6 K).ne'] at this
  linarith [Real.log_two_lt_d9]
omit [Fintype κ] in
theorem algebraicIndependentEqZero (w : κ → K.F) : (aeval fun l => (w l : AlgebraicNumbersImpl) : MvPolynomial κ ℤ →ₐ[ℤ] AlgebraicNumbersImpl).toRingHom =
    (algebraMap K.F AlgebraicNumbersImpl).comp (eval₂Hom (Int.castRingHom K.F) w) :=
  ringHom_ext' (Subsingleton.elim _ _) fun l =>
    (aeval_X (R := ℤ) (fun l => (w l : AlgebraicNumbersImpl)) l).trans (congrArg (algebraMap K.F AlgebraicNumbersImpl) (eval₂_X (Int.castRingHom K.F) w l)).symm
theorem lift (a : AlgebraicNumbersImpl) (w : κ → AlgebraicNumbersImpl) : ∃ (K : ValuationHeightToolkit.modularFormCard) (a' : K.F) (w' : κ → K.F), a = a' ∧ w = fun l => (w' l : AlgebraicNumbersImpl) :=
  ⟨.gen fun o : Option κ => o.elim a w, ⟨a, ValuationHeightToolkit.modularFormCard.genMembership (fun o : Option κ => o.elim a w) none⟩,
    fun l => ⟨w l, ValuationHeightToolkit.modularFormCard.genMembership (fun o : Option κ => o.elim a w) (some l)⟩, rfl, rfl⟩
end matrixInProof_38
open matrixInProof_38
theorem heightLeFinrank_5 : AffineHeightInlIdentityCondition := by
  refine ⟨fun a b => ⟨ValuationHeightToolkit.affineHeightNonneg _, ?_, xMemCard.mulLeAdd_36 a b, xMemCard.powEqNatAbs a⟩, fun κ _ g w => ⟨fun P hP => ?_, fun P a hP h0 ha => ?_⟩⟩
  · exact matrixInProof_38.add (.gen ![a, b]) ⟨a, ValuationHeightToolkit.modularFormCard.genMembership ![a, b] 0⟩ ⟨b, ValuationHeightToolkit.modularFormCard.genMembership ![a, b] 1⟩
  · obtain ⟨K, -, w, -, rfl⟩ := matrixInProof_38.lift 0 w
    have := natDegreeBound K (centerInvariant w one_ne_zero (eval₂ (Int.castRingHom K.F) w P) g g (fun v => by
      rw [map_one, one_mul]
      exact max_le (evalLePow_2 w v hP) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ (oneLeValuationBound w v)))) fun v n => by
      rw [map_one, one_mul]
      exact max_le (fderivLeNonnegative w v n hP) (one_le_pow₀ (oneLeValuationBound w v)))
    exact (congrArg affineHeightEqLogHeight (RingHom.congr_fun (matrixInProof_38.algebraicIndependentEqZero K w) P)).trans_le (this.trans_eq (by ring))
  · obtain ⟨K, a, w, rfl, rfl⟩ := matrixInProof_38.lift a w
    rw [matrixInProof_38.algebraicIndependentEqZero K w] at h0 ha
    have p0 : P.map (eval₂Hom (Int.castRingHom K.F) w) ≠ 0 := fun e => h0 (by rw [← Polynomial.map_map, e, Polynomial.map_zero])
    have pa : (P.map (eval₂Hom (Int.castRingHom K.F) w)).eval a = 0 := (map_eq_zero (algebraMap K.F AlgebraicNumbersImpl)).1 (by
      rw [Polynomial.eval_map, Polynomial.hom_eval₂]
      exact ha)
    have dg : (P.map (eval₂Hom (Int.castRingHom K.F) w)).natDegree ≤ 2 ^ g :=
      (Polynomial.natDegree_map_le.trans hP.1).trans Nat.lt_two_pow_self.le
    have := natDegreeBound K (centerInvariant w (Polynomial.leadingCoeff_ne_zero.2 p0) a g (g + g) (fun v => by
      rw [pow_add, mul_assoc]
      refine pNeNatDegree v pa (one_le_pow₀ one_le_two) (fun i => ?_) fun f C c h => (sumLeCard_6 v _ f h).trans (mul_le_mul_of_nonneg_right ?_ c)
      · rw [Polynomial.coeff_map]
        exact evalLePow_2 w v (hP.2 i)
      · rw [Finset.card_range]
        exact_mod_cast dg) fun v n => by
      refine (pNeNatDegree v pa le_rfl (fun i => ?_) fun f C c h => (sumIdentityLog v n _ f c h).trans_eq (one_mul C).symm).trans_eq (one_mul _)
      rw [Polynomial.coeff_map]
      exact fderivLeNonnegative w v n (hP.2 i))
    have s : 0 ≤ ∑ l, affineHeightEqLogHeight (w l) := Finset.sum_nonneg fun l _ => ValuationHeightToolkit.affineHeightNonneg _
    have t := mul_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) s
    rw [Nat.cast_add] at this
    beta_reduce
    nlinarith
end GrpLeadingCoeffNeZeroTheory
