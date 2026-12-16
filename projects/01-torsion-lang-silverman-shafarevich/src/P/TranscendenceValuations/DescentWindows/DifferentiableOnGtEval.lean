import P.TranscendenceValuations.DescentDegreeBounds.BoundedDegreeSumAlgEquiv
set_option autoImplicit false

namespace EffectiveElimination.C.SumAlgEquivSumAssocTheory
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.PolynomialElimination
open Fintype (card)
variable {γ γ' τ α : Type} {g g' : ℕ} {p : subringInProof_4 γ τ} {P Q : SubringMvPolynomialCarrier γ}

theorem valueEqZero_326 (h : valuationSubringInProof g p) : EqvAddSubmonoidCondition g fun Ω _ c => p Ω c = 0 := by
  obtain ⟨R, b, e⟩ := h
  refine ⟨Empty, (sumAlgEquiv ℤ τ γ R).support, inferInstance, inferInstance,
    fun a => rename .inl ((sumAlgEquiv ℤ τ γ R).coeff a), by simp, fun a => boundedDegreeRename_4 (boundedDegreeSumAlgEquiv_3 b _) _, fun Ω _ c => ?_⟩
  simp only [AevalElimCondition, aevalIdentity_389, e, aevalIffSumAlgEquiv, exists_const]
theorem cardNeZero_17 [Fintype τ] (h : valuationSubringInProof g p) : EqvAddSubmonoidCondition (g + card τ + 2) fun Ω _ c => ∃ x, eval x (p Ω c) ≠ 0 := by
  obtain ⟨R, b, e⟩ := h
  refine ⟨Option τ, Unit, inferInstance, inferInstance,
    fun _ => rename (Sum.elim (fun t => .inr (some t)) .inl) R * X (.inr none) - 1, by rw [Fintype.card_option]; omega,
    fun _ => boundedDegree_14 (by omega) (boundedDegree_23 (boundedDegree_19 (boundedDegreeRename_4 b _) (boundedDegreeMvPolynomial_9 _)) (boundedDegree_14 (Nat.zero_le _) boundedDegreeMvPolynomial_10)), fun Ω _ c => ?_⟩
  have k : ∀ y : Option τ → Ω, aeval (Sum.elim c y) (rename (Sum.elim (fun t => .inr (some t)) .inl) R :
      MvPolynomial (γ ⊕ Option τ) ℤ) = eval (fun t => y (some t)) (p Ω c) := fun y => by
    rw [e, evalEqAeval_23, aevalIdentity_239 (w := Sum.elim (fun t => y (some t)) c) (by rintro (a | a) <;> rfl)]
  simp only [AevalElimCondition, map_sub, map_mul, map_one, aeval_X, k, Sum.elim_inr, sub_eq_zero, forall_const]
  exact ⟨fun ⟨x, h⟩ => ⟨fun o => o.elim (eval x (p Ω c))⁻¹ x, by simpa only [Option.elim] using mul_inv_cancel₀ h⟩,
    fun ⟨y, h⟩ => ⟨_, left_ne_zero_of_mul_eq_one h⟩⟩
theorem addGt_134 (h : EqvAddSubmonoidCondition g P) (h' : EqvAddSubmonoidCondition g' Q) : EqvAddSubmonoidCondition (g + g') fun Ω _ c => P Ω c ∧ Q Ω c := by
  obtain ⟨ι, κ, _, _, Y, n, s, e⟩ := h
  obtain ⟨ι', κ', _, _, Y', n', s', e'⟩ := h'
  refine ⟨ι ⊕ ι', κ ⊕ κ', inferInstance, inferInstance,
    Sum.elim (fun i => rename (Sum.map id .inl) (Y i)) fun i => rename (Sum.map id .inr) (Y' i),
    by rw [Fintype.card_sum]; omega, ?_, fun Ω _ c => ?_⟩
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr]
    exact ⟨fun i => boundedDegree_14 (Nat.le_add_right _ _) (boundedDegreeRename_4 (s i) _), fun i => boundedDegree_14 (Nat.le_add_left _ _) (boundedDegreeRename_4 (s' i) _)⟩
  · simp only [e, e', AevalElimCondition, Sum.forall, Sum.elim_inl, Sum.elim_inr, aevalIdentity_55, Function.comp_id]
    exact ⟨fun ⟨⟨y, h⟩, y', h'⟩ => ⟨Sum.elim y y', by rw [Sum.elim_comp_inl, Sum.elim_comp_inr]; exact ⟨h, h'⟩⟩,
      fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩⟩
theorem cardGt_23 [Fintype α] {P : α → SubringMvPolynomialCarrier γ} (h : ∀ i, EqvAddSubmonoidCondition g (P i)) : EqvAddSubmonoidCondition (card α * g) fun Ω _ c => ∀ i, P i Ω c := by
  choose ι κ a b Y n s e using h
  refine ⟨Σ i, ι i, Σ i, κ i, inferInstance, inferInstance, fun k => rename (Sum.map id (Sigma.mk k.1)) (Y k.1 k.2), ?_,
    fun k => boundedDegree_14 (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.2 ⟨k.1⟩)) (boundedDegreeRename_4 (s _ _) _), fun Ω _ c => ?_⟩
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => n i
  · simp only [e, AevalElimCondition, Sigma.forall, aevalIdentity_55, Function.comp_id]
    refine ⟨fun h => ?_, fun ⟨z, h⟩ i => ⟨_, h i⟩⟩
    choose y h using h
    exact ⟨fun k => y k.1 k.2, fun i => by rw [show (fun k : Σ i, ι i => y k.1 k.2) ∘ Sigma.mk i = y i from rfl]; exact h i⟩
theorem cardGtElim [Fintype α] {P : SubringMvPolynomialCarrier (γ ⊕ α)} (h : EqvAddSubmonoidCondition g P) : EqvAddSubmonoidCondition (g + card α) fun Ω _ c => ∃ y, P Ω (Sum.elim c y) := by
  obtain ⟨ι, κ, _, b, Y, n, s, e⟩ := h
  refine ⟨α ⊕ ι, κ, inferInstance, b, fun i => rename (Equiv.sumAssoc γ α ι) (Y i), by rw [Fintype.card_sum]; omega,
    fun i => boundedDegree_14 (Nat.le_add_right _ _) (boundedDegreeRename_4 (s i) _), fun Ω _ c => ?_⟩
  simp only [e, AevalElimCondition, aevalIdentity_272]
  exact ⟨fun ⟨y, y', h⟩ => ⟨Sum.elim y y', by rw [Sum.elim_comp_inl, Sum.elim_comp_inr]; exact h⟩, fun ⟨z, h⟩ => ⟨_, _, h⟩⟩
theorem renameAevalIdentityGt (j : γ → γ') (h : EqvAddSubmonoidCondition g P) : EqvAddSubmonoidCondition g fun Ω _ c => P Ω (c ∘ j) := by
  obtain ⟨ι, κ, a, b, Y, n, s, e⟩ := h
  refine ⟨ι, κ, a, b, fun i => rename (Sum.map j id) (Y i), n, fun i => boundedDegreeRename_4 (s i) _, fun Ω _ c => ?_⟩
  simp only [e, AevalElimCondition, aevalIdentity_55, Function.comp_id]

theorem differentiableOnGtEval : MatrixDetCondition_4 where
  mono h := fun ⟨ι, κ, a, b, Y, n, s, e⟩ => ⟨ι, κ, a, b, Y, n.trans h, fun i => boundedDegree_14 h (s i), e⟩
  iff h := fun ⟨ι, κ, a, b, Y, n, s, e⟩ => ⟨ι, κ, a, b, Y, n, s, fun Ω _ c => (h Ω c).symm.trans (e Ω c)⟩
  zero := valueEqZero_326
  ne := cardNeZero_17
  and := addGt_134
  all := cardGt_23
  ex := cardGtElim
  supportEqAlgebraMap := renameAevalIdentityGt

end EffectiveElimination.C.SumAlgEquivSumAssocTheory
