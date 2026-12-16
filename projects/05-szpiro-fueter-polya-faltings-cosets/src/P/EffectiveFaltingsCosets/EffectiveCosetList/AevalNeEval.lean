module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.HcardHclos
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

namespace SomeNeNoneXInjectiveTheory

theorem mvPolynomialNeZero {σ C : Type} [Field C] [CharZero C] {x : σ → C} (hx : AlgebraicIndependent ℚ x)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) : aeval x P ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  refine hP (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
  rw [map_zero]
  exact hx (h.trans (map_zero _).symm)

theorem isAlgebraicIntermediateField_22 {E C : Type} [Field E] [CharZero E] [Field C] [CharZero C] [Algebra E C]
    [Algebra.IsAlgebraic ℚ E] {κ : Type} (y : κ → C) (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D = 0)
    (c : C) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) c := by
  set F := IntermediateField.adjoin ℚ (Set.range y)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  by_contra hc
  have hi : AlgebraicIndependent F (fun _ : Unit => c) := algebraicIndependent_unique_type_iff.mpr hc
  obtain ⟨D, hD1⟩ := FiniteOfAlgebraicIndependentOreTheory.existsDerivation_2 (E := F) (C := C) (K := C) hi fun _ => (1 : C)
  let D' : Derivation ℚ C C := D.restrictScalars ℚ
  have hE : ∀ e : E, D' (algebraMap E C e) = 0 := fun e =>
    FiniteOfAlgebraicIndependentOreTheory.valueEqZero_50 (E := ℚ) (K := C) D'
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algHom (algebraMap E C).toRatAlgHom)
  obtain ⟨v, hvImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (E := ℚ) (C := E) (K := C) D' hE
  have hv0Impl : v = 0 := hD v fun l => by
    rw [hvImpl]
    exact D.map_algebraMap (⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : F)
  have h1 : v c = 1 := (hvImpl c).trans (hD1 ())
  rw [hv0Impl, Derivation.zero_apply] at h1
  exact zero_ne_one h1

theorem algOfSize_3 {τ C : Type} [CommRing C] (u : τ → C) (i : τ) {g : ℕ} (hg : 2 ≤ g) :
    AlgOfSize g u (u i) := by
  refine ⟨X none - X (some i), sub_ne_zero.2 fun h => Option.some_ne_none i (X_injective h).symm, ?_, by simp⟩
  have hX : ∀ j : Option τ, Bounded 1 (X j : MvPolynomial (Option τ) ℤ) := fun j =>
    (boundedDegree_2 (Option τ) (Option τ) 0 0 0 0).2.2.1 j
  have hn : Bounded 1 (-X (some i) : MvPolynomial (Option τ) ℤ) :=
    (boundedDegree_2 (Option τ) (Option τ) 1 1 (X (some i)) 0).2.2.2.2.1 (hX _)
  have h2 : Bounded (1 + 1) (X none + -X (some i) : MvPolynomial (Option τ) ℤ) :=
    (boundedDegree_2 (Option τ) (Option τ) 1 1 (X none) (-X (some i))).2.2.2.2.2.1 (hX _) hn
  rw [sub_eq_add_neg]
  exact ValuationConditionPointCondition.boundedDegree (by omega) h2

end SomeNeNoneXInjectiveTheory

open SomeNeNoneXInjectiveTheory

theorem aevalEqZero_40 {G : ℕ → ℕ} (hG : SizeCalculus.ModelCondition G) (filterInProof_55 : ValuationCondition G) {E C : Type} [Field E]
    [CharZero E] [Field C] [CharZero C]
    [Algebra E C] [Algebra.IsAlgebraic ℚ E] {a : ℕ} (u : Fin a → C) (hu : AlgebraicIndependent ℚ u)
    {κ : Type} [Fintype κ] (y : κ → C) {g : ℕ}
    (hcard : a + Fintype.card κ + 1 ≤ g) (hy : ∀ l, AlgOfSize g u (y l))
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D = 0) (i : Fin a) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), NatDegreeBoundedDegreeCondition (G (G g)) R ∧ (∃ k, aeval y (R.coeff k) ≠ 0) ∧
      R.eval₂ (aeval y).toRingHom (u i) = 0 := by
  classical
  have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.2 fun h => (h ▸ i).elim0
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) C := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨isAlgebraicIntermediateField_22 y hD⟩
  obtain ⟨t, intermediateFieldAdjoin_54, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range y)
  have : Fintype t := ((Set.finite_range y).subset intermediateFieldAdjoin_54).fintype
  choose e he using fun s : t => intermediateFieldAdjoin_54 s.2
  have hInjectiveEqToRingHom_2 : Function.Injective e := fun s s' h => Subtype.ext (by rw [← he s, ← he s', h])
  let z : Option t → C := fun o => o.elim (u i) Subtype.val
  let EB : FieldCharZeroCharZeroQuotData := ⟨C, Fin a, u, hu⟩
  have hfam : EB.FamImpl g z := by
    refine ⟨by simp only [EB, Fintype.card_fin]; omega, ?_, ?_⟩
    · rw [Fintype.card_option]
      have := Fintype.card_le_of_injective e hInjectiveEqToRingHom_2
      omega
    · rintro (_ | s)
      · exact algOfSize_3 u i (by omega)
      · change AlgOfSize g u (s : C)
        rw [← he s]
        exact hy _
  have hDepPos_3 : ¬ AlgebraicIndependent ℚ z := by
    rw [ht.1.option_iff_transcendental]
    intro htrImpl
    refine htrImpl ?_
    have := ht.isAlgebraic
    rw [Subtype.range_coe] at this ⊢
    exact Algebra.IsAlgebraic.isAlgebraic (u i)
  obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := hG.2.2.1 EB g (Option t) z hfam hDepPos_3
  have hDerivativeIdentity_2 : G g ≤ G (G g) := by
    refine filterInProof_55.1 ?_
    have h1 := filterInProof_55.2 g
    have h2 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hP0 : optionEquivLeft ℤ t H ≠ 0 := fun h => hH0 ((optionEquivLeft ℤ t).injective (h.trans (map_zero _).symm))
  have hPb := ValuationConditionPointCondition.optionEquivLeftInProof boundedDegree_138
  have hyeImpl : (y ∘ e) = Subtype.val := funext he
  refine ⟨(optionEquivLeft ℤ t H).map (rename e).toRingHom, ⟨(Polynomial.natDegree_map_le).trans
    (hPb.1.trans hDerivativeIdentity_2), fun k => ?_⟩, ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    obtain ⟨-, -, -, -, -, -, -, -, -, hAevalIdentity_4, -⟩ := boundedDegree_2 t κ (G (G g)) 0 ((optionEquivLeft ℤ t H).coeff k) 0
    exact hAevalIdentity_4 (ValuationConditionPointCondition.boundedDegree hDerivativeIdentity_2 (hPb.2 k)) e
  · obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ t H).coeff k ≠ 0 := by
      by_contra hallImpl
      push_neg at hallImpl
      exact hP0 (Polynomial.ext fun k => by rw [hallImpl k, Polynomial.coeff_zero])
    refine ⟨k, ?_⟩
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, hyeImpl]
    exact mvPolynomialNeZero ht.1 hk
  · rw [Polynomial.eval₂_map]
    have hcomp : (aeval y).toRingHom.comp (rename e).toRingHom =
        ((aeval (Subtype.val : t → C) : MvPolynomial t ℤ →ₐ[ℤ] C) : MvPolynomial t ℤ →+* C) := by
      ext p
      · simp
      · simp [hyeImpl.symm]
    rw [hcomp, ValuationConditionPointCondition.optionEquivLeftEqAeval_4]
    exact cardFinset

theorem aevalNeEval_2 {C : Type} [Field C] [CharZero C] {τ : Type} {u : τ → C}
    (hu : AlgebraicIndependent ℚ u) {g : ℕ} {c : C} (hc : AlgOfSize g u c) :
    ∃ R : Polynomial (MvPolynomial τ ℤ), NatDegreeBoundedDegreeCondition g R ∧ aeval u R.leadingCoeff ≠ 0 ∧
      R.eval₂ (aeval u).toRingHom c = 0 := by
  obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := hc
  refine ⟨optionEquivLeft ℤ τ H, ValuationConditionPointCondition.optionEquivLeftInProof boundedDegree_138, ?_, ?_⟩
  · refine mvPolynomialNeZero hu (Polynomial.leadingCoeff_ne_zero.2 fun h => hH0 ?_)
    exact (optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm)
  · rw [AlgHom.toRingHom_eq_coe, ValuationConditionPointCondition.optionEquivLeftEqAeval_4]
    exact cardFinset

end Corollaries.LogCotangent.GPointConditionCondition_2
