import P.FaltingsHeightBounds.SemiabelianReduction.Spec

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

namespace submoduleCondition_37

variable {k : Type} [Field k]

def toΓ (Z : Over (Spec (.of k))) (U : Z.left.affineOpens) : CommRingCat.of k ⟶ Γ(Z.left, U) :=
  Spec.preimage (U.2.fromSpec ≫ Z.hom)

lemma specEqFromSpec_3 (Z : Over (Spec (.of k))) (U : Z.left.affineOpens) :
    Spec.map (toΓ Z U) = U.2.fromSpec ≫ Z.hom := Spec.map_preimage _

abbrev vanishingIdealIff (Z : Over (Spec (.of k))) (U : Z.left.affineOpens) : Algebra k Γ(Z.left, U) :=
  (toΓ Z U).hom.toAlgebra

lemma finiteTypeInProof_3 (Z : Over (Spec (.of k))) (hZImpl : LocallyOfFiniteTypeQuasiCompact Z) (U : Z.left.affineOpens) :
    let := vanishingIdealIff Z U; Algebra.FiniteType k Γ(Z.left, U) := by
  have := hZImpl.1
  have : LocallyOfFiniteType (Spec.map (toΓ Z U)) := by
    have h1 : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec _
    have h2 : LocallyOfFiniteType U.2.fromSpec := locallyOfFiniteType_of_isOpenImmersion _
    rw [specEqFromSpec_3]; exact @locallyOfFiniteType_comp _ _ _ _ _ h2 hZImpl.1
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this

def mvPolynomialIdentity_12 (Z : Over (Spec (.of k))) (U : Z.left.affineOpens) :
    let := vanishingIdealIff Z U; spec k Γ(Z.left, U) ⟶ Z :=
  let := vanishingIdealIff Z U
  Over.homMk U.2.fromSpec (specEqFromSpec_3 Z U).symm

def MvPolynomialAevalCondition (Z : Over (Spec (.of k))) (U : Z.left.affineOpens) (Ω : Type) [Field Ω] [Algebra k Ω] :
    Type :=
  {φ : Γ(Z.left, U) ⟶ CommRingCat.of Ω // toΓ Z U ≫ φ = CommRingCat.ofHom (algebraMap k Ω)}

lemma pts_2 (Z : Over (Spec (.of k))) (U : Z.left.affineOpens) (Ω : Type) [Field Ω]
    [Algebra k Ω] (h : letI := vanishingIdealIff Z U; Module.Finite k Γ(Z.left, U)) : Finite (MvPolynomialAevalCondition Z U Ω) := by
  let := vanishingIdealIff Z U
  refine Finite.of_injective (β := Γ(Z.left, U) →ₐ[k] Ω)
    (fun φ => { toRingHom := φ.1.hom, commutes' := fun c => ?_ }) ?_
  · exact congrArg (fun f => f.hom c) φ.2
  · intro a b hab
    apply Subtype.ext
    ext x
    exact congrArg (fun f : Γ(Z.left, U) →ₐ[k] Ω => f x) hab

local instance instIsOpenImmersionFromSpec (Z : Over (Spec (.of k))) (U : Z.left.affineOpens) :
    IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec _

lemma pairIdentityIsAlgebraicZero (Z : Over (Spec (.of k))) (hZImpl : LocallyOfFiniteTypeQuasiCompact Z)
    (h : ∀ U : Z.left.affineOpens, letI := vanishingIdealIff Z U; Module.Finite k Γ(Z.left, U))
    (Ω : Type) [Field Ω] [Algebra k Ω] : Finite (spec k Ω ⟶ Z) := by
  have := hZImpl.2
  have : CompactSpace Z.left := QuasiCompact.compactSpace_of_compactSpace Z.hom
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : Z.left.affineOpens => (U.1 : Set Z.left)) (fun U => U.1.isOpen) (fun x _ => by
      obtain ⟨V, hV, hxV, -⟩ :=
        (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.left.isBasis_affineOpens)
        (show x ∈ (⊤ : Z.left.Opens) from trivial)
      exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hxV⟩)
  have hU : ∀ P : spec k Ω ⟶ Z, ∃ U ∈ t,
      Set.range ⇑P.left ⊆ Set.range ⇑(U : Z.left.affineOpens).2.fromSpec := by
    intro P
    let pt : Spec (.of Ω) := default
    obtain ⟨U, hUt, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (P.left pt)))
    refine ⟨U, hUt, ?_⟩
    rintro _ ⟨y, rfl⟩
    have e := IsAffineOpen.range_fromSpec U.2
    rw [e, Subsingleton.elim (α := Spec (.of Ω)) y pt]
    exact hx
  choose U hUt unitInProof_4 using hU
  have key : ∀ P : spec k Ω ⟶ Z,
      toΓ Z (U P) ≫ Spec.preimage (IsOpenImmersion.lift (U P).2.fromSpec P.left (unitInProof_4 P)) =
        CommRingCat.ofHom (algebraMap k Ω) := by
    intro P
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, specEqFromSpec_3, ← Category.assoc, IsOpenImmersion.lift_fac]
    exact Over.w P
  let F : (spec k Ω ⟶ Z) → Σ V : t, MvPolynomialAevalCondition Z V.1 Ω := fun P =>
    ⟨⟨U P, hUt P⟩, ⟨Spec.preimage (IsOpenImmersion.lift (U P).2.fromSpec P.left (unitInProof_4 P)), key P⟩⟩
  let G : (Σ V : t, MvPolynomialAevalCondition Z V.1 Ω) → ((spec k Ω).left ⟶ Z.left) := fun x =>
    Spec.map x.2.1 ≫ x.1.1.2.fromSpec
  have errInProof_15 : ∀ P, G (F P) = P.left := fun P => by
    simp only [G, F, Spec.map_preimage, IsOpenImmersion.lift_fac]
  have : ∀ V : t, Finite (MvPolynomialAevalCondition Z V.1 Ω) := fun V => pts_2 Z V.1 Ω (h V.1)
  refine Finite.of_injective F fun P Q hPQ => ?_
  have := congrArg G hPQ
  rw [errInProof_15, errInProof_15] at this
  exact Over.OverMorphism.ext this

lemma existsNontrivialNotNontrivialIff (A : Type) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (h : ¬ Module.Finite k A) : ∃ f : A →ₐ[k] ValuationSubringIdealCondition_2 k, FiniteTypeRangeCondition f := by
  have : Nontrivial A := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact h inferInstance
  obtain ⟨s, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
    IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  have : Module.Finite (MvPolynomial (Fin s) k) A := hfin
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · exfalso
      apply h
      have : Module.Finite k (MvPolynomial (Fin 0) k) :=
        Module.Finite.equiv (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).symm.toLinearEquiv
      exact Module.Finite.trans (MvPolynomial (Fin 0) k) A
    · exact hs
  let S := Algebra.adjoin k {existsArithmeticAbelianHeights k}
  let e₀ : MvPolynomial (Fin s) k →ₐ[k] S := MvPolynomial.aeval
    (fun i => if i.val = 0 then ⟨existsArithmeticAbelianHeights k, Algebra.self_mem_adjoin_singleton k _⟩ else 0)
  let e : MvPolynomial (Fin s) k →ₐ[k] ValuationSubringIdealCondition_2 k := S.val.comp e₀
  have : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
  obtain ⟨Q, -, hQ, hQP⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker e) (⊥ : Ideal A)
    ((Ideal.comap_bot_of_injective (algebraMap (MvPolynomial (Fin s) k) A) hinj).le.trans bot_le)
  have hkerImpl : Q.comap (algebraMap (MvPolynomial (Fin s) k) A) = RingHom.ker e := hQP
  let R' := MvPolynomial (Fin s) k ⧸ Q.comap (algebraMap (MvPolynomial (Fin s) k) A)
  let emb : R' →+* ValuationSubringIdealCondition_2 k := Ideal.Quotient.lift _ e.toRingHom (fun a ha => by
    rw [hkerImpl] at ha
    exact ha)
  let : Algebra R' (ValuationSubringIdealCondition_2 k) := emb.toAlgebra
  have hembImpl : Function.Injective emb := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, hkerImpl]
    exact hx
  have : Module.IsTorsionFree R' (ValuationSubringIdealCondition_2 k) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hembImpl
  have : Module.IsTorsionFree R' (A ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr Ideal.algebraMap_quotient_injective
  let h' : (A ⧸ Q) →ₐ[R'] ValuationSubringIdealCondition_2 k := IsAlgClosed.lift
  let f₀ : A →+* ValuationSubringIdealCondition_2 k := h'.toRingHom.comp (Ideal.Quotient.mk Q)
  have hfg : ∀ b, f₀ (g b) = e b := fun b => by
    have : Ideal.Quotient.mk Q (g b) =
        algebraMap R' (A ⧸ Q) (Ideal.Quotient.mk _ b) := rfl
    show h' (Ideal.Quotient.mk Q (g b)) = e b
    rw [this, h'.commutes]
    rfl
  let f : A →ₐ[k] ValuationSubringIdealCondition_2 k := AlgHom.mk f₀ (fun c => by
    have := hfg (algebraMap k _ c)
    rw [g.commutes, e.commutes] at this
    exact this)
  refine ⟨f, ‹Algebra.FiniteType k A›, (AlgHom.mem_range f).mpr ⟨g (MvPolynomial.X ⟨0, hs⟩), ?_⟩,
    fun y => ?_⟩
  · show f₀ (g _) = _
    rw [hfg]
    simp [e, e₀]
  · rw [mem_integralClosure_iff]
    obtain ⟨p, hp, hpy⟩ := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin s) k) y
    refine ⟨p.map e₀.toRingHom, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap S (ValuationSubringIdealCondition_2 k)).comp e₀.toRingHom =
        f₀.comp (algebraMap (MvPolynomial (Fin s) k) A) := RingHom.ext fun b => (hfg b).symm
    rw [this]
    show Polynomial.eval₂ _ (f₀ y) p = 0
    rw [← Polynomial.hom_eval₂, hpy, map_zero]

lemma mvPolynomialIff_13 (Z : Over (Spec (.of k))) (hZImpl : LocallyOfFiniteTypeQuasiCompact Z) (U : Z.left.affineOpens)
    (h : letI := vanishingIdealIff Z U; ¬ Module.Finite k Γ(Z.left, U)) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (j : spec k R ⟶ Z) (f : R →ₐ[k] ValuationSubringIdealCondition_2 k),
      IsOpenImmersion j.left ∧ FiniteTypeRangeCondition f := by
  let := vanishingIdealIff Z U
  have := finiteTypeInProof_3 Z hZImpl U
  obtain ⟨f, hf⟩ := existsNontrivialNotNontrivialIff (k := k) Γ(Z.left, U) h
  exact ⟨Γ(Z.left, U), inferInstance, inferInstance, mvPolynomialIdentity_12 Z U, f,
    IsAffineOpen.isOpenImmersion_fromSpec _, hf⟩

end submoduleCondition_37

theorem submoduleCondition_37 : SubmoduleCondition_12 := by
  intro k _ Z hZImpl
  by_cases h : ∀ U : Z.left.affineOpens,
      letI := submoduleCondition_37.vanishingIdealIff Z U; Module.Finite k Γ(Z.left, U)
  · exact Or.inl fun Ω _ _ => submoduleCondition_37.pairIdentityIsAlgebraicZero Z hZImpl h Ω
  · obtain ⟨U, hU⟩ := not_forall.mp h
    exact Or.inr (submoduleCondition_37.mvPolynomialIff_13 Z hZImpl U hU)

end Arithmetic.AbelianHeights.Semiabelian
