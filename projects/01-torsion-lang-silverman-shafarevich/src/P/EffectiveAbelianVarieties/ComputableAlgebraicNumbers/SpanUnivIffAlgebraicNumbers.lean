import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.Sound

namespace ComputableAlgebraicNumbers

open Complex ComplexConjugate

variable [Primcodable AlgebraicNumbers] [affineHeightIdeal.PrimcodableAlgebraicNumbersClass] {A : Type} [Primcodable A] {e : AlgebraicNumbers →+* ℂ}

theorem strictMonoEqValuation : ∃ e : AlgebraicNumbers →+* ℂ, EncArrTopEncData e :=
  existsAlgebraicNumbers_4

theorem EncArrTopEncData.vanishingIdealIff (he : EncArrTopEncData e) {f : A → ℂ} (h : EncArrTopEncData f) {b : A → ℕ} (hb : Computable b)
    (k : ∀ a, ∃ z ∈ ElimExpCondition (b a), e z = f a) : ∃ x : A → AlgebraicNumbers, Computable x ∧ ∀ a, e (x a) = f a := by
  obtain ⟨R, r1, r2⟩ := AndIffRightOfImpDecideEqTrueEqTheory.algebraicNumbersIff
  obtain ⟨x, x1, x2Impl⟩ := OptionToListOptionSomeIffTheory.existsPartrecDom (r := fun y : A × AlgebraicNumbers =>
      ∀ z ∈ R (b y.1), z = y.2 ∨ e z ≠ f y.1)
    (OptionToListOptionSomeIffTheory.rEPredGt_6 (p := fun y : (A × AlgebraicNumbers) × AlgebraicNumbers => y.2 = y.1.2 ∨ e y.2 ≠ f y.1.1)
      (OptionToListOptionSomeIffTheory.rEPredGt_2 (affineHeightIdeal.computablePredIdentity (by fun_prop) (by fun_prop)).to_re
        ((he.comp Computable.snd).evalIffFilter (h.comp (by fun_prop)))) (by fun_prop)) fun a => by
      obtain ⟨z, -, hz⟩ := k a
      exact ⟨z, fun y _ => or_iff_not_imp_left.2 fun hy h0 => hy (e.injective (h0.trans hz.symm))⟩
  refine ⟨x, x1, fun a => ?_⟩
  obtain ⟨z, z1Impl, z2Impl⟩ := k a
  rw [← z2Impl, (x2Impl a z ((r2 _ _).2 z1Impl)).resolve_right (not_not.2 z2Impl)]

theorem algebraicNumbersEqConj (he : EncArrTopEncData e) : ∃ c : AlgebraicNumbers → AlgebraicNumbers, Computable c ∧ ∀ z, e (c z) = conj (e z) := by
  obtain ⟨S, s1, s2⟩ := AndIffRightOfImpDecideEqTrueEqTheory.algebraicNumbersIff_2
  refine he.vanishingIdealIff he.conj (b := fun z => (S [z]).2) (by fun_prop) fun z => ?_
  obtain ⟨σ, hσ⟩ := existsRingAutAlgebraicNumbers_3 e ((starRingEnd ℂ).comp e)
  exact ⟨σ z, affineHeightIdeal.polynomialHomEvalMem σ (((s2 [z]).2 z).1 ((s2 [z]).1 z (by simp))), (hσ z).symm⟩

variable {x y : A → AlgebraicNumbers}

theorem computablePredEqZero_2 (he : EncArrTopEncData e) (hx : Computable x) : ComputablePred fun a => (e (x a)).im = 0 := by
  obtain ⟨c, c1, c2⟩ := algebraicNumbersEqConj he
  exact (affineHeightIdeal.computablePredIdentity (c1.comp hx) hx).of_eq fun a => by
    rw [← e.injective.eq_iff, c2, conj_eq_iff_im]

theorem computablePredGt_16 (he : EncArrTopEncData e) (hx : Computable x) : ComputablePred fun a => 0 < (e (x a)).re := by
  obtain ⟨c, c1, c2⟩ := algebraicNumbersEqConj he
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨rEPredGt_9 (he.comp hx), (OptionToListOptionSomeIffTheory.rEPredGt_2
    (affineHeightIdeal.computablePredIdentity (affineHeightIdeal.computableGtAdd_2 hx (c1.comp hx)) (.const 0)).to_re (rEPredGt_9 (he.comp hx).existsCharZeroIsAlgClosed)).of_eq fun a => ?_⟩
  rw [← e.injective.eq_iff, map_add, c2, add_conj, map_zero, ofReal_eq_zero, neg_re, not_lt]
  constructor
  · rintro (h | h) <;> linarith
  · exact fun h => h.eq_or_lt.imp (fun h => by linarith) fun h => by linarith

theorem computablePredGt_17 (he : EncArrTopEncData e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => (e (x a)).re < (e (y a)).re :=
  (computablePredGt_16 he (affineHeightIdeal.computableGtSub_4 hy hx)).of_eq fun a => by rw [map_sub, sub_re, sub_pos]

theorem computablePredGt_20 (he : EncArrTopEncData e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => (e (x a)).re ≤ (e (y a)).re :=
  (computablePredGt_17 he hy hx).not.of_eq fun _ => not_lt

theorem computablePredGtNorm (he : EncArrTopEncData e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ‖e (x a)‖ < ‖e (y a)‖ := by
  obtain ⟨c, c1, c2⟩ := algebraicNumbersEqConj he
  refine (computablePredGt_17 he (affineHeightIdeal.computableGtMul_2 hx (c1.comp hx)) (affineHeightIdeal.computableGtMul_2 hy (c1.comp hy))).of_eq fun a => ?_
  rw [map_mul, map_mul, c2, c2, mul_conj, mul_conj, ofReal_re, ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem computablePredGtNorm_2 (he : EncArrTopEncData e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ‖e (x a)‖ ≤ ‖e (y a)‖ :=
  (computablePredGtNorm he hy hx).not.of_eq fun _ => not_lt

theorem spanUnivIffAlgebraicNumbers (e : AlgebraicNumbers →+* ℂ) : ∃ I : List AlgebraicNumbers → List (List AlgebraicNumbers), Computable I ∧
    ∀ xs (P : List ℂ → Prop), (∀ spanUniv_3 ∈ I xs, P (spanUniv_3.map e)) ↔ ∀ e' : AlgebraicNumbers →+* ℂ, P (xs.map e') := by
  obtain ⟨J, j1Impl, j2Impl⟩ := AndIffRightOfImpDecideEqTrueEqTheory.algebraicNumbersIffRingAut matrixIdentityAlgebraicNumbers
  refine ⟨fun xs => J ([], xs), by fun_prop, fun xs P => ⟨fun h e' => ?_, fun h spanUniv_3 hy => ?_⟩⟩
  · obtain ⟨σ, hσ⟩ := existsRingAutAlgebraicNumbers_3 e e'
    have := h _ ((j2Impl _ _ _).2 ⟨σ, by simp, rfl⟩)
    rwa [List.map_map, show (e ∘ σ : AlgebraicNumbers → ℂ) = e' from funext fun z => (hσ z).symm] at this
  · obtain ⟨σ, -, rfl⟩ := (j2Impl _ _ _).1 hy
    rw [List.map_map]
    exact h (e.comp (σ : AlgebraicNumbers →+* AlgebraicNumbers))

end ComputableAlgebraicNumbers
