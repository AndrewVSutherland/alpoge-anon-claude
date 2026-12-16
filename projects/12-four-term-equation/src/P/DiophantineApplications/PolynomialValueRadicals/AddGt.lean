import P.DiophantineApplications.PolynomialValueRadicals.Count
import P.EffectiveVojtaInequality.RestrictionOfScalars.FinrankEqSum
import P.DiophantineApplications.SuperellipticHeights.LogBound
import P.DiophantineApplications.PlaneModelHeights.LiftCondition
import P.DiophantineApplications.PolynomialValueRadicals.CastRingHomSeparableCondition

namespace Arithmetic.LevelSeven.Field
open NumberField Module IntermediateField

theorem corollariesInProof_334 {e C} (h : V.EffectiveForm.NumberFieldExceptionalCondition e C) : NumberFieldExceptionalCondition e C := h
theorem arithmeticLevelSeven_2 {A} (h : Corollaries.CastRingHomSeparableCondition_4 A) : CastRingHomSeparableCondition_4 A := h

theorem letIToAlgebra_4 : NumberFieldFinrankCondition_254 := fun _ _ _ _ _ _ i x => letI := i.toAlgebra; Corollaries.algebraMapIdentity_10 x

theorem finrankIdentity_146 (F : Type) [Field F] [NumberField F] : ∃ θ : F, ℚ⟮θ⟯ = ⊤ ∧
    ht θ ≤ 2 * (finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨θ, h, b⟩ := intermediateFieldEqHouse_2 F
  refine ⟨θ, h, le_trans ?_ (logBound_408 _ _ _ (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)) b)⟩
  have fin (w : FinitePlace F) : Real.posLog (w (θ : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _), ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one F w.maximalIdeal θ
  have sum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq, div_le_iff₀' (by exact_mod_cast finrank_pos), ← sum, Finset.sum_mul]
  simp only [fin, finsum_zero, add_zero]
  refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Real.posLog_eq_log_max_one (apply_nonneg w _)]
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  rw [← w.norm_embedding_eq]
  exact norm_le_pi_norm (canonicalEmbedding F θ) w.embedding

theorem addGt_108 {G : ℕ → ℕ} (hG : Monotone G) (h : Corollaries.Curves.NumberFieldIntermediateField G) :
    PlaceValuationSubringCondition fun m => G m * (2 * m + 3) := by
  intro m F E _ _ _ _ hm
  have emb : ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ m → ∃ (i : F →ₐ[ℚ] AlgebraicClosure ℚ) (θ : F),
      i.fieldRange = ℚ⟮i θ⟯ ∧ finrank ℚ ℚ⟮i θ⟯ = finrank ℚ F ∧ 0 ≤ Real.log |(discr F : ℝ)| ∧
      ht θ ≤ 2 * (m + 1) * (1 + Real.log |(discr F : ℝ)|) := fun F _ _ le => by
    obtain ⟨θ, t, b⟩ := finrankIdentity_146 F
    have l : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have e : (IsAlgClosed.lift : F →ₐ[ℚ] AlgebraicClosure ℚ).fieldRange = ℚ⟮IsAlgClosed.lift (R := ℚ) θ⟯ := by
      rw [AlgHom.fieldRange_eq_map, ← t, adjoin_map, Set.image_singleton]
    exact ⟨_, θ, e, e ▸ (AlgEquiv.ofInjectiveField _).toLinearEquiv.finrank_eq.symm, l, b.trans (by gcongr)⟩
  obtain ⟨i, a, condInr, detMatrix, li, bi⟩ := emb F ((Nat.le_mul_of_pos_right _ finrank_pos).trans hm)
  obtain ⟨j, b, argInProof, disjointCen, valuationEqMatrix, bjImpl⟩ := emb E ((Nat.le_mul_of_pos_left _ finrank_pos).trans hm)
  let M := ℚ⟮i a, j b⟯
  have : FiniteDimensional ℚ M := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField M := {}
  have sup : M = ℚ⟮i a⟯ ⊔ ℚ⟮j b⟯ := by rw [← adjoin_union]; rfl
  let i' : F →+* M := i.toRingHom.codRestrict M fun x => (sup ▸ le_sup_left : ℚ⟮i a⟯ ≤ M) (condInr ▸ ⟨x, rfl⟩)
  let j' : E →+* M := j.toRingHom.codRestrict M fun x => (sup ▸ le_sup_right : ℚ⟮j b⟯ ≤ M) (argInProof ▸ ⟨x, rfl⟩)
  have deg : finrank ℚ M ≤ m := by rw [sup]; exact (finrank_sup_le _ _).trans (by rwa [detMatrix, disjointCen])
  have gen : adjoin ℚ ({i' a, j' b} : Set M) = ⊤ :=
    lift_injective M (by rw [lift_adjoin, lift_top, Set.image_pair]; rfl)
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨M, _, ‹_›, i', j', deg, ((h M).1 _ (2 * (m + 1) * (1 + Real.log |(discr F : ℝ)| + Real.log |(discr E : ℝ)|))
    gen (by positivity) ?_).trans ?_⟩
  · rintro x (rfl | rfl)
    · exact (letIToAlgebra_4 _ _ i' a).trans_le (bi.trans (by nlinarith))
    · exact (letIToAlgebra_4 _ _ j' b).trans_le (bjImpl.trans (by nlinarith))
  · push_cast
    rw [mul_assoc (G m : ℝ)]
    exact mul_le_mul (by exact_mod_cast hG deg) (by nlinarith) (by positivity) (Nat.cast_nonneg _)

end Arithmetic.LevelSeven.Field
