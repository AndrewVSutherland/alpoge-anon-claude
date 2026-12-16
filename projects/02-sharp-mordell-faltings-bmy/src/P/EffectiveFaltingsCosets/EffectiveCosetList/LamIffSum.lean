module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.AevalNeEval

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

namespace CoprimeCoeffConditionCondition

theorem isAlgebraicIntermediateField_14 {E C : Type} [Field E] [CharZero E] [Field C] [CharZero C] [Algebra E C]
    [Algebra.IsAlgebraic ℚ E] {κ : Type} (y : κ → C) (c : C)
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D c = 0) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) c := by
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
  have h0 : v c = 0 := hD v fun l => by
    rw [hvImpl]
    exact D.map_algebraMap (⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : F)
  have h1 : v c = 1 := (hvImpl c).trans (hD1 ())
  rw [h0] at h1
  exact zero_ne_one h1

theorem sumEqZero_18 {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n p p' : ℕ} (lam : Fin p → Fin n → E)
    (mvPolynomialInProof_1020 : Fin p' → Fin n → E)
    (h : ∀ v : Fin n → E, (∀ i, ∑ a, lam i a * v a = 0) → ∀ i, ∑ a, mvPolynomialInProof_1020 i a * v a = 0) (w : Fin n → Ω)
    (hw : ∀ i, ∑ a, lam i a • w a = 0) (j : Fin p') : ∑ a, mvPolynomialInProof_1020 j a • w a = 0 := by
  classical
  let L : Fin p → (Fin n → E) →ₗ[E] E := fun i => ∑ a, lam i a • LinearMap.proj a
  let L' : (Fin n → E) →ₗ[E] E := ∑ a, mvPolynomialInProof_1020 j a • LinearMap.proj a
  have hL : ∀ i v, L i v = ∑ a, lam i a * v a := fun i v => by simp [L]
  have hL' : ∀ v, L' v = ∑ a, mvPolynomialInProof_1020 j a * v a := fun v => by simp [L']
  have hmem : L' ∈ Submodule.span E (Set.range L) := mem_span_of_iInf_ker_le_ker fun v hvImpl => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hvImpl
    rw [LinearMap.mem_ker, hL']
    exact h v (fun i => (hL i v) ▸ hvImpl i) j
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hmem
  have hcoefImpl : ∀ a, mvPolynomialInProof_1020 j a = ∑ i, c i * lam i a := fun a => by
    have := congrArg (fun f : (Fin n → E) →ₗ[E] E => f (Pi.single a 1)) hc
    simp [hL, hL', Pi.single_apply] at this
    exact this.symm
  calc ∑ a, mvPolynomialInProof_1020 j a • w a = ∑ a, ∑ i, (c i * lam i a) • w a := by simp_rw [hcoefImpl, Finset.sum_smul]
    _ = ∑ i, c i • ∑ a, lam i a • w a := by
      rw [Finset.sum_comm]
      simp_rw [Finset.smul_sum, mul_smul]
    _ = 0 := by simp [hw]

end CoprimeCoeffConditionCondition

open GPointConditionCondition_2.SomeNeNoneXInjectiveTheory

theorem aevalEqZero_73 {G : ℕ → ℕ} (hG : SizeCalculus.ModelCondition G) (filterInProof_55 : ValuationCondition G) {E C : Type} [Field E] [CharZero E]
    [Field C] [CharZero C] [Algebra E C] [Algebra.IsAlgebraic ℚ E] {a : ℕ} (u : Fin a → C)
    (hu : AlgebraicIndependent ℚ u) {κ : Type} [Fintype κ] (y : κ → C) {g : ℕ}
    (hcard : a + Fintype.card κ + 1 ≤ g) (hy : ∀ l, AlgOfSize g u (y l)) (c : C) (hc : AlgOfSize g u c)
    (hD : ∀ D : Derivation E C C, (∀ l, D (y l) = 0) → D c = 0) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), NatDegreeBoundedDegreeCondition (G (G g)) R ∧ (∃ k, aeval y (R.coeff k) ≠ 0) ∧
      R.eval₂ (aeval y).toRingHom c = 0 := by
  classical
  have hIsAlgebraicIdentity_8 : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) c :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (CoprimeCoeffConditionCondition.isAlgebraicIntermediateField_14 y c hD)
  obtain ⟨t, htbImpl⟩ := (AlgebraicIndependent.matroid ℚ C).exists_isBasis (Set.range y)
  obtain ⟨hind, intermediateFieldAdjoin_54, -⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 htbImpl
  have hct : IsAlgebraic (Algebra.adjoin ℚ t) c :=
    (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis htbImpl).2 hIsAlgebraicIdentity_8
  have hti : AlgebraicIndependent ℚ (Subtype.val : t → C) := hind
  have : Fintype t := ((Set.finite_range y).subset intermediateFieldAdjoin_54).fintype
  choose e he using fun s : t => intermediateFieldAdjoin_54 s.2
  have hInjectiveEqToRingHom_2 : Function.Injective e := fun s s' h => Subtype.ext (by rw [← he s, ← he s', h])
  let z : Option t → C := fun o => o.elim c Subtype.val
  let EB : FieldCharZeroCharZeroQuotData := ⟨C, Fin a, u, hu⟩
  have hfam : EB.FamImpl g z := by
    refine ⟨by simp only [EB, Fintype.card_fin]; omega, ?_, ?_⟩
    · rw [Fintype.card_option]
      have := Fintype.card_le_of_injective e hInjectiveEqToRingHom_2
      omega
    · rintro (_ | s)
      · exact hc
      · change AlgOfSize g u (s : C)
        rw [← he s]
        exact hy _
  have hDepPos_3 : ¬ AlgebraicIndependent ℚ z := by
    rw [hti.option_iff_transcendental]
    intro htrImpl
    refine htrImpl ?_
    rw [Subtype.range_coe]
    exact hct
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
      push Not at hallImpl
      exact hP0 (Polynomial.ext fun k => by rw [hallImpl k, Polynomial.coeff_zero])
    refine ⟨k, ?_⟩
    rw [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename, hyeImpl]
    exact mvPolynomialNeZero hti hk
  · rw [Polynomial.eval₂_map]
    have hcomp : (aeval y).toRingHom.comp (rename e).toRingHom =
        ((aeval (Subtype.val : t → C) : MvPolynomial t ℤ →ₐ[ℤ] C) : MvPolynomial t ℤ →+* C) := by
      ext p
      · simp
      · simp [hyeImpl.symm]
    rw [hcomp, ValuationConditionPointCondition.optionEquivLeftEqAeval_4]
    exact cardFinset

theorem lamIffSum {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {n p p' : ℕ} (lam : Fin p → Fin n → E)
    (mvPolynomialInProof_1020 : Fin p' → Fin n → E)
    (h : ∀ v : Fin n → E, (∀ i, ∑ a, lam i a * v a = 0) ↔ ∀ i, ∑ a, mvPolynomialInProof_1020 i a * v a = 0) (w : Fin n → Ω) :
    (∀ i, ∑ a, lam i a • w a = 0) ↔ ∀ i, ∑ a, mvPolynomialInProof_1020 i a • w a = 0 := by
  exact ⟨fun hw => CoprimeCoeffConditionCondition.sumEqZero_18 lam mvPolynomialInProof_1020 (fun v => (h v).1) w hw,
    fun hw => CoprimeCoeffConditionCondition.sumEqZero_18 mvPolynomialInProof_1020 lam (fun v => (h v).2) w hw⟩

end Corollaries.LogCotangent.GCondition_2
