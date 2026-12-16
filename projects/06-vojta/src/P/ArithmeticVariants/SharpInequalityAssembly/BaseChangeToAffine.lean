module
public import P.ArithmeticVariants.SharpInequalityAssembly.HeightTransfer
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialElimination
open MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

namespace HeightTransferImpl

theorem supportBound_8 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P - Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset (support_sub σ P Q)
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by rw [coeff_sub]; exact Int.natAbs_sub_le _ _
    _ = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs + ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
        Finset.sum_add_distrib
    _ = _ := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun a _ ha => by
            simp [notMem_support_iff.mp ha]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun a _ ha => by
            simp [notMem_support_iff.mp ha]).symm

theorem supportIdentity_9 {σ : Type} (P : MvPolynomial σ ℤ) (u : σ) :
    ∑ a ∈ (P * X u).support, ((P * X u).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]

theorem boundedDegree_59 {σ : Type} {e : ℕ} (he : 1 ≤ e) {P : MvPolynomial σ ℤ} (hP : Bounded (e - 1) P)
    (u : σ) : Bounded e (P * X u - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hP
  refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (by simp)), ?_⟩
  · rw [totalDegree_X]
    have := hP.1
    omega
  · refine (supportBound_8 _ _).trans ?_
    rw [supportIdentity_9]
    have h1 : ∑ a ∈ (1 : MvPolynomial σ ℤ).support, ((1 : MvPolynomial σ ℤ).coeff a).natAbs ≤ 1 := by
      simp
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h3 := hP.2
    rw [pow_succ]
    omega

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem boundedDegreeRename {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (f : σ → τ) :
    Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

theorem oneBound_215 (M g : ℕ) : 1 ≤ arithmeticInProof_13 M g :=
  Nat.one_le_pow _ _ (by omega)

theorem gBound_5 (M g : ℕ) : g ≤ arithmeticInProof_13 M g :=
  (by omega : g ≤ g + M + 3).trans (Nat.le_self_pow (by positivity) _)

def mvPolynomialInProof_887 {σ γ κ' : Type} (V : κ' → MvPolynomial (σ ⊕ γ) ℤ) (R : Finset (MvPolynomial γ ℤ))
    (μ : MvPolynomial γ ℤ) : κ' ⊕ (R ⊕ Unit) → MvPolynomial (σ ⊕ (γ ⊕ Unit)) ℤ
  | .inl i => rename (Sum.map id Sum.inl) (V i)
  | .inr (.inl r) => rename (Sum.inr ∘ Sum.inl) r.1
  | .inr (.inr _) => rename (Sum.inr ∘ Sum.inl) μ * X (Sum.inr (Sum.inr ())) - 1

theorem aevalIff_60 {σ γ κ' Ω : Type} [CommRing Ω] (V : κ' → MvPolynomial (σ ⊕ γ) ℤ)
    (R : Finset (MvPolynomial γ ℤ)) (μ : MvPolynomial γ ℤ) (t : σ → Ω) (y : γ ⊕ Unit → Ω) :
    (∀ i, aeval (Sum.elim t y) (mvPolynomialInProof_887 V R μ i) = 0) ↔
      (∀ i, aeval (Sum.elim t (y ∘ Sum.inl)) (V i) = 0) ∧ (∀ r ∈ R, aeval (y ∘ Sum.inl) r = 0) ∧
        aeval (y ∘ Sum.inl) μ * y (Sum.inr ()) = 1 := by
  have e1 : Sum.elim t y ∘ Sum.map id Sum.inl = Sum.elim t (y ∘ Sum.inl) := by
    funext x
    cases x <;> rfl
  have e2 : Sum.elim t y ∘ (Sum.inr ∘ Sum.inl) = y ∘ Sum.inl := rfl
  simp only [Sum.forall, mvPolynomialInProof_887, aeval_rename, e1, e2, map_sub, map_mul, aeval_X, map_one, sub_eq_zero,
    Sum.elim_inr, Subtype.forall]
  constructor
  · rintro ⟨hV, hR, hy⟩
    exact ⟨hV, hR, hy ()⟩
  · rintro ⟨hV, hR, hy⟩
    exact ⟨hV, hR, fun _ => hy⟩

def baseChangeToAffine (σ : Type) : σ → AlgebraicClosure (FractionRing (MvPolynomial σ ℚ)) :=
  ((algebraMap (FractionRing (MvPolynomial σ ℚ)) _).comp (algebraMap (MvPolynomial σ ℚ) _)).toRatAlgHom ∘ X

theorem algebraicIndependent_33 (σ : Type) : AlgebraicIndependent ℚ (baseChangeToAffine σ) :=
  (algebraicIndependent_X σ ℚ).map'
    ((algebraMap (FractionRing (MvPolynomial σ ℚ)) _).injective.comp (IsFractionRing.injective _ _))

theorem mvPolynomialNeZero {σ Ω : Type} [Field Ω] [CharZero Ω] {t : σ → Ω} (ht : AlgebraicIndependent ℚ t)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) : aeval t P ≠ 0 := by
  intro h
  apply hP
  have h' : aeval t (map (algebraMap ℤ ℚ) P) = aeval t (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  exact map_injective _ (algebraMap ℤ ℚ).injective_int ((ht h').trans (map_zero _).symm)

end HeightTransferImpl

open HeightTransferImpl in
theorem oneBoundBoundedDegree : HeightTransferCondition := by
  intro injectiveAlgebraMap_27 σ γ ι κ κ' _ _ _ _ M g V Y _ hι hV hY hgen Ω _ _ _ t c hVc
  obtain ⟨μ, R, hμ, hNormBound_3, hR, hIndepIdentity⟩ := injectiveAlgebraMap_27 γ ι κ Ω M g Y c hι hY
  have he := oneBound_215 M g
  have hB : ∀ i, Bounded (arithmeticInProof_13 M g) (mvPolynomialInProof_887 V R μ i) := by
    rintro (i | r | _)
    · exact boundedDegreeRename (boundedDegree (gBound_5 M g) (hV i)) _
    · exact boundedDegreeRename (hR r.1 r.2).1 _
    · exact boundedDegree_59 he (boundedDegreeRename hμ _) _
  have hcard : card (γ ⊕ Unit) ≤ M + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit]
    omega
  have aevalElim_16 : AevalElimCondition (mvPolynomialInProof_887 V R μ) t :=
    ⟨Sum.elim c fun _ => (aeval c μ)⁻¹, (aevalIff_60 V R μ t _).2
      ⟨hVc, fun r hr => (hR r hr).2, mul_inv_cancel₀ hNormBound_3⟩⟩
  obtain ⟨μs, ValuationSubringOverCondition, -, hμst, hRs, hS⟩ := injectiveAlgebraMap_27 σ (γ ⊕ Unit) _ Ω (M + 1) _ (mvPolynomialInProof_887 V R μ) t hcard hB
  by_cases hex : ∃ r ∈ ValuationSubringOverCondition, r ≠ 0
  · obtain ⟨r, hr, hr0⟩ := hex
    exact Or.inl ⟨r, hr0, (hRs r hr).1, (hRs r hr).2⟩
  push Not at hex
  right
  have hμs : μs ≠ 0 := by
    rintro rfl
    simp at hμst
  have hgen' := algebraicIndependent_33 σ
  obtain ⟨y, hy⟩ := (hS _ (baseChangeToAffine σ) (mvPolynomialNeZero hgen' hμs)
    (fun r hr => by rw [hex r hr, map_zero])).2 aevalElim_16
  obtain ⟨hOneIdentity_21, natAddInProof_5, hNormEqLtOfLeOfLt_5⟩ := (aevalIff_60 V R μ _ y).1 hy
  exact (hIndepIdentity _ (y ∘ Sum.inl) (left_ne_zero_of_mul_eq_one hNormEqLtOfLeOfLt_5) natAddInProof_5).1 (hgen _ _ _ hgen' hOneIdentity_21)

end Arithmetic.PolynomialElimination
