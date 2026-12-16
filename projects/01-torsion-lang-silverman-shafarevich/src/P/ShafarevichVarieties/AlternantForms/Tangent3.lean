import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties

theorem tangentInProof_3 : InrGtFlowData → CharZeroAevalCondition → IsDomainCharZeroCondition → TangentImpl → FiniteTypeDerivationCondition_3 → IsOpenAnalyticOnNhdCondition_2 → AddSubmonoidIsHomogeneousCondition_7 → AddSubmonoidEtaleCoordinates := by
  intro evalEqPow existsCastSubmatrix gg tg fl arrGt ga s N n d a b θ tor
  obtain ⟨⟨e, -, he⟩, tb⟩ := evalEqPow.valueEqZero_11 s N d
  have supportEqUpdate : ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] (D : Derivation k A A) (F : LieSubmoduleSubmoduleCondition_2 s N A) β α,
      (valueEqZero_11 d (supportMonomial_4 D F) β).coeff α = D (F.coeff (e β α)) := fun k A _ _ _ D F β α =>
    (he A _ β α).trans (((evalEqPow.aevalInProof s N A F).2.2.2.2.2.2.2.2.2 k D).1 _)
  refine ⟨⟨fun _ _ F => ArithmeticActionMvPolynomial n d a b F, fun _ _ F h => ⟨h.valueEqZero_17, h.nice.1, h.trans⟩,
    fun L _ _ F g h => (((existsCastSubmatrix s N n d a b L F).1 h).1 g).1, fun K L _ _ _ φ F => (existsCastSubmatrix s N n d a b K F).2 L φ,
    fun A E _ _ _ _ _ _ F h => (gg s N n d a b A E F h).imp fun u x => ⟨x.1, fun L _ φ y _ => x.2 L φ y⟩,
    fun p k E _ _ _ _ F₀ δ₀ aMemIntermediateField hyp => ?_⟩, fun _ _ _ => Iff.rfl⟩
  haveI : CharZero k := (algebraMap k ℂ).charZero
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨T₁, f₁, h₁⟩ := evalEqPow.hMap_30 N d p E _ (valueEqZero_11 d F₀) (fun i => valueEqZero_11 d (supportMonomial_4 (δ₀ i) F₀))
    (fun β => ⟨(tb E F₀ aMemIntermediateField.valueEqZero_17).1 β, fun i =>
      (tb E _ (((evalEqPow.aevalInProof s N E F₀).2.2.2.2.2.2.2.2.2 k (δ₀ i)).2.1 d aMemIntermediateField.valueEqZero_17)).1 β⟩) (fun v hvImpl => by
    have e1 : ∑ i, v i • valueEqZero_11 d (supportMonomial_4 (δ₀ i) F₀) = valueEqZero_11 d (supportMonomial_4 (∑ i, v i • δ₀ i) F₀) := funext fun β =>
      MvPolynomial.ext _ _ fun α => by
        rw [Finset.sum_apply, coeff_sum, supportEqUpdate]
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
          (map_sum ((Pi.evalAddMonoidHom (fun _ : E => E) (F₀.coeff (e β α))).comp Derivation.coeFnAddMonoidHom) _ _).symm
        rw [Pi.smul_apply, coeff_smul, supportEqUpdate]
        rfl
    obtain ⟨Y, hY⟩ := tg s N n d a b k E F₀ _ aMemIntermediateField (e1 ▸ hvImpl)
    exact hyp v Y hY)
  obtain ⟨T₂, f₂, h₂⟩ := evalEqPow.hMap_13 N n d a b E _ (valueEqZero_11 d F₀) aMemIntermediateField.nice.1
  refine ⟨T₁ ∪ T₂, f₁.union f₂, fun A F δ fg hT hF hδ φ => ?_⟩
  subst hF
  have sub : ∀ x ∈ T₁ ∪ T₂, x ∈ Set.range (A.val : A →+* E) := fun x m => ⟨⟨x, hT m⟩, rfl⟩
  have c1 : toAffinePoint (A.val : A →+* E) (valueEqZero_11 d F) = valueEqZero_11 d (map (A.val : A →+* E) F) := funext fun β =>
    MvPolynomial.ext _ _ fun α => by rw [toAffinePoint, coeff_map, he, he, coeff_map]
  have c2 : ∀ i, toAffinePoint (A.val : A →+* E) (valueEqZero_11 d (supportMonomial_4 (δ i) F)) = valueEqZero_11 d (supportMonomial_4 (δ₀ i) (map (A.val : A →+* E) F)) := fun i =>
    funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [toAffinePoint, coeff_map, supportEqUpdate, supportEqUpdate, coeff_map]
      exact hδ i _
  have evalEqZero_3 := h₂ A _ (valueEqZero_11 d F) Subtype.val_injective (fun x m => sub x (.inr m)) c1
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 fg
  refine Fintype.linearIndependent_iff.2 fun v hvImpl => congrFun (h₁ A _ (valueEqZero_11 d F) (fun i => valueEqZero_11 d (supportMonomial_4 (δ i) F))
    Subtype.val_injective (fun x m => sub x (.inl m)) c1 c2 ℂ (φ : A →+* ℂ) v ?_)
  obtain ⟨r, Φ, tendstoGtAtTop, rfl, hΦ⟩ := fl p k A δ φ v
  obtain ⟨q1Impl, q2Impl⟩ := arrGt s N n d a b 1 k A F _ Φ evalEqZero_3 Metric.isOpen_ball fun x => (hΦ x).1
  replace q2Impl := q2Impl p δ v 0 (fun _ => 1) fun x => (hΦ x).2
  obtain ⟨Y, y1Impl, y2⟩ := tor 1 _ _ q1Impl 0 (Metric.mem_ball_self tendstoGtAtTop) (fun _ => 1) (by
    rw [polynomialMvPolynomial, q2Impl, map_sum]
    simpa only [map_smul, supportMonomial_17] using hvImpl)
  rw [q2Impl] at y2
  have isHomogeneousIdentity := ((evalEqPow.gen N A _ (valueEqZero_11 d F)).2.2.2 ℂ (Φ 0 : A →+* ℂ)).2.2.2 n d a b evalEqZero_3
  exact ga N _ d _ _ _ Y isHomogeneousIdentity.1 isHomogeneousIdentity.2.1 y1Impl y2

end ProjectiveVarieties
