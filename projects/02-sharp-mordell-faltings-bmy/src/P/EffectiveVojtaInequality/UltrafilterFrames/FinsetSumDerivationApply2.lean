module
public import P.EffectiveVojtaInequality.UltrafilterFrames.StrictLimit

@[expose] public section

noncomputable section
namespace Arithmetic.V.SpaceAnalyticAtCondition

theorem finset_sum_derivation_apply {M ι : Type} [Field M] [CharZero M] (s : Finset ι) (f : ι → Derivation ℚ M M) (x : M) :
    (∑ b ∈ s, f b) x = ∑ b ∈ s, f b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem matrixDetEqMatrix_8 {M : Type} [Field M] [CharZero M] {t : ℕ} (D : Fin t → Derivation ℚ M M) (τ : Fin t → M)
    (a : Fin t) (g : M) :
    matrixDet_2 D (Function.update τ a g) =
      ((Matrix.of fun b i => D b (τ i) / τ i).updateCol a fun b => D b g / g).det := by
  unfold matrixDet_2
  congr 1
  ext b i
  by_cases h : i = a
  · subst h; simp
  · simp [h]

theorem matrixEqMatrixDet {M : Type} [Field M] [CharZero M] {t : ℕ} (D : Fin t → Derivation ℚ M M) (τ : Fin t → M)
    (a : Fin t) (g : M) :
    (∑ b, ((Matrix.of fun b i => D b (τ i) / τ i).adjugate a b / matrixDet_2 D τ) • D b) g / g =
      matrixDet_2 D (Function.update τ a g) / matrixDet_2 D τ := by
  rw [matrixDetEqMatrix_8, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, finset_sum_derivation_apply]
  simp only [Derivation.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem existsMaxImageUniv_2 : CharZeroValuationSubringCondition_7 := by
  classical
  intro M _ _ O t D Ξ τ₀ isSymmInProof_32 hJ₀
  let S := (Fintype.piFinset fun _ : Fin t => Ξ).filter fun τ => matrixDet_2 D τ ≠ 0
  have hCardIdentity_4 : τ₀ ∈ S := by simp [S, Fintype.mem_piFinset, isSymmInProof_32, hJ₀]
  obtain ⟨τ₁, hτ₁, hMaxOrderEqIdentity⟩ := S.exists_max_image (fun τ => O.valuation (matrixDet_2 D τ)) ⟨τ₀, hCardIdentity_4⟩
  let S' := S.filter fun τ => O.valuation (matrixDet_2 D τ) = O.valuation (matrixDet_2 D τ₁)
  have hS₁ : τ₁ ∈ S' := by simp [S', hτ₁]
  obtain ⟨τ, hτ, hmax⟩ := S'.exists_max_image
    (fun τ => (Finset.univ.filter fun a => O.valuation (τ a) = 1).card) ⟨τ₁, hS₁⟩
  have hSMembership_3 : τ ∈ S := (Finset.mem_filter.1 hτ).1
  have hMulIdentity_12 : O.valuation (matrixDet_2 D τ) = O.valuation (matrixDet_2 D τ₁) := (Finset.mem_filter.1 hτ).2
  have hMemPiFinsetIdentity : ∀ a, τ a ∈ Ξ := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hSMembership_3).1
  have hMulEqDivMulCancel : matrixDet_2 D τ ≠ 0 := (Finset.mem_filter.1 hSMembership_3).2
  have hpos : 0 < O.valuation (matrixDet_2 D τ) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hMulEqDivMulCancel
  refine ⟨τ, fun a => ∑ b, ((Matrix.of fun b i => D b (τ i) / τ i).adjugate a b / matrixDet_2 D τ) • D b, hMemPiFinsetIdentity, hMulEqDivMulCancel,
    fun a g => matrixEqMatrixDet D τ a g, fun a g hg => ?_⟩
  dsimp only [ValuationStrictCondition]
  rw [matrixEqMatrixDet]
  have hu : ∀ i, Function.update τ a g i ∈ Ξ := by
    intro i
    by_cases h : i = a
    · subst h; simpa using hg
    · simpa [Function.update_of_ne h] using hMemPiFinsetIdentity i
  rw [Valuation.map_div]
  by_cases h0 : matrixDet_2 D (Function.update τ a g) = 0
  · rw [h0, Valuation.map_zero, zero_div]
    exact ⟨zero_le, fun _ _ => zero_lt_one⟩
  have hPMemS : Function.update τ a g ∈ S := by simp [S, Fintype.mem_piFinset, hu, h0]
  have hle : O.valuation (matrixDet_2 D (Function.update τ a g)) ≤ O.valuation (matrixDet_2 D τ) :=
    hMulIdentity_12 ▸ hMaxOrderEqIdentity _ hPMemS
  refine ⟨(div_le_one₀ hpos).2 hle, fun hna hgu => (div_lt_one₀ hpos).2 ?_⟩
  refine lt_of_le_of_ne hle fun heq => ?_
  have hSubIdentity_17 : Function.update τ a g ∈ S' := by simp [S', hPMemS, heq, hMulIdentity_12]
  have hcard := hmax _ hSubIdentity_17
  refine absurd hcard (not_le.2 (Finset.card_lt_card ?_))
  refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨a, by simp [hgu], by simp [hna]⟩
  intro i hi
  have hi' : O.valuation (τ i) = 1 := (Finset.mem_filter.1 hi).2
  have hia : i ≠ a := fun h => hna (h ▸ hi')
  simp [Function.update_of_ne hia, hi']

end Arithmetic.V.SpaceAnalyticAtCondition
