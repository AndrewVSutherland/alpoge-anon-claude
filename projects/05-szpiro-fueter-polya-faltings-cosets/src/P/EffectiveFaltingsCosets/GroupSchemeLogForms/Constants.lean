import P.EffectiveFaltingsCosets.GroupSchemeLogForms.ExistsLift

namespace AbelianSetting.GrpOverSpecDomainData

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent

noncomputable section

namespace GroundMvPolynomialCondition

variable {K : Ground} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : GrpOverSpecDomainData K}
  {T : MvPolynomialGroupMapIdDualNumberData ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.Pt R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X)}
  (hψ : NumberFieldIdealCondition_2 T ψ) {j : Fin (r + 1)} (hj : T.CommGroupTopologicalSpaceOpenData j)

def constantsImpl : K →+* Γ(G.X.left, opensInProof_4 hψ j) :=
  (Spec.preimage ((isAffineOpenOpens hj hψ).fromSpec ≫ G.X.hom)).hom

theorem fromSpecEqSpec :
    (isAffineOpenOpens hj hψ).fromSpec ≫ G.X.hom = specMap (constantsImpl hψ hj) :=
  (Spec.map_preimage _).symm

theorem constantsEqE {R : Type} [CommRing R] (e : K →+* R) (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = specMap e) (h : ⊤ ≤ P ⁻¹ᵁ opensInProof_4 hψ j) : (polynomialMvPolynomial_19 h).comp (constantsImpl hψ hj) = e := by
  rw [← specMapEqP (isAffineOpenOpens hj hψ) h, Category.assoc, fromSpecEqSpec] at hP
  simp only [specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hP
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hP)

theorem evalEqDerivative : ∃ x : Fin (r + 1) → Γ(G.X.left, opensInProof_4 hψ j),
    letI := (constantsImpl hψ hj).toAlgebra
    T.RelativeInequalityAt (algHomLiftEquiv (ψ := ψ) (isAffineOpenOpens hj hψ).fromSpec (fromSpecEqSpec hψ hj)) j x := by
  letI := (constantsImpl hψ hj).toAlgebra
  refine (toMulIffRelativeInequalityAt hψ _ j).1 ?_
  rw [toMulInProof, (isAffineOpenOpens hj hψ).fromSpec_preimage_self]

def matrixIdentity_3 : Fin (r + 1) → Γ(G.X.left, opensInProof_4 hψ j) := (evalEqDerivative hψ hj).choose

theorem matrixIdentityEqOne : matrixIdentity_3 hψ hj j = 1 :=
  letI := (constantsImpl hψ hj).toAlgebra
  (T.relativeInequalityAtIff (evalEqDerivative hψ hj).choose_spec).1

theorem relativeInequalityAtGtValue {R : Type} [CommRing R] [Algebra K R] (P : T.Pt R)
    (h : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ opensInProof_4 hψ j) :
    T.RelativeInequalityAt P j fun i => value (ψ R P).toMul.left _ (matrixIdentity_3 hψ hj i) := by
  letI := (constantsImpl hψ hj).toAlgebra
  have e₁ := specMapEqP (isAffineOpenOpens hj hψ) h
  have hc := constantsEqE hψ hj (algebraMap K R) _ (Over.w (ψ R P).toMul) h
  let eK : Γ(G.X.left, opensInProof_4 hψ j) →ₐ[K] R := { polynomialMvPolynomial_19 h with commutes' := fun a => congrArg (· a) hc }
  have ht : T.map eK (algHomLiftEquiv (ψ := ψ) _ (fromSpecEqSpec hψ hj)) = P :=
    pEqQ_12 (ψ := ψ) (by rw [hψ, toMulInProof]; exact e₁)
  have := T.relativeInequalityAtIff_2 eK (evalEqDerivative hψ hj).choose_spec
  rw [ht] at this
  convert this using 2 with i
  exact valueIdentity_7 h _

theorem idealEqAeval_6 {R : Type} [CommRing R] [Algebra K R] (x : Fin (r + 1) → R) (h₁ : x j = 1)
    (h : ∀ i, aeval x (ρ i) = 0) (q : MvPolynomial (Fin (r + 1)) K) :
    homogeneousLocalizationAway_2 x h₁ h (Ideal.Quotient.mk _ q) = aeval x q :=
  Ideal.Quotient.lift_mk _ _ _

theorem sEqEval (s : Γ(G.X.left, opensInProof_4 hψ j)) :
    ∃ p : MvPolynomial (Fin (r + 1)) K, s = p.eval₂ (constantsImpl hψ hj) (matrixIdentity_3 hψ hj) := by
  letI := (constantsImpl hψ hj).toAlgebra
  have hU := isAffineOpenOpens hj hψ
  have hat := (evalEqDerivative hψ hj).choose_spec
  have e₁ := toMulEqSpecMap hj hψ hat
  rw [toMulInProof] at e₁
  have e₂ := specMapEqP hU (topLeOpens hj hψ)
  rw [← e₂, ← Category.assoc] at e₁
  have e₃ := (cancel_mono hU.fromSpec).1 (e₁.symm.trans (Category.id_comp _).symm)
  simp only [specMap, ← Spec.map_comp] at e₃
  rw [← Spec.map_id] at e₃
  have e₄ := congrArg CommRingCat.Hom.hom (Spec.map_injective e₃)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (polynomialMvPolynomial_19 (topLeOpens hj hψ) s)
  refine ⟨p, ?_⟩
  refine (RingHom.congr_fun e₄ s).symm.trans ?_
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [← hp, AlgHom.coe_toRingHom, idealEqAeval_6]
  rfl

theorem valueEqEval_4 (s : Γ(G.X.left, opensInProof_4 hψ j)) :
    ∃ p : MvPolynomial (Fin (r + 1)) K, ∀ (R : Type) [CommRing R] (e : K →+* R) (P : Spec (.of R) ⟶ G.X.left),
      P ≫ G.X.hom = specMap e → ∀ h : ⊤ ≤ P ⁻¹ᵁ opensInProof_4 hψ j,
        value P _ s = p.eval₂ e fun i => value P _ (matrixIdentity_3 hψ hj i) := by
  obtain ⟨p, rfl⟩ := sEqEval hψ hj s
  refine ⟨p, fun R _ e P hP h => ?_⟩
  rw [valueIdentity_7 h, eval₂_comp_left, constantsEqE hψ hj e P hP h]
  congr 1
  funext i
  exact (valueIdentity_7 h _).symm

include hj in
theorem toMulIffIsUnit {i : Fin (r + 1)} (hi : T.CommGroupTopologicalSpaceOpenData i) {R : Type} [CommRing R] [Algebra K R]
    (P : T.Pt R) (h : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ opensInProof_4 hψ j) :
    ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ opensInProof_4 hψ i ↔ IsUnit (value (ψ R P).toMul.left _ (matrixIdentity_3 hψ hj i)) := by
  have hvImpl := relativeInequalityAtGtValue hψ hj P h
  rw [toMulIffRelativeInequalityAt]
  constructor
  · rintro ⟨y, hy⟩
    have e := congrFun (T.hXIdentity hvImpl hy) j
    rw [(T.relativeInequalityAtIff hvImpl).1, Pi.smul_apply, smul_eq_mul] at e
    exact IsUnit.of_mul_eq_one _ e.symm
  · rintro ⟨u, hu⟩
    refine ⟨_, T.smul hi hvImpl (u := ↑u⁻¹) ?_⟩
    rw [← hu, Units.inv_mul]

end GroundMvPolynomialCondition

end

end AbelianSetting.GrpOverSpecDomainData
