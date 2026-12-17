import P.EffectiveAbelianVarieties.ComplexUniformization.DepCondition
import P.EffectiveAbelianVarieties.ComplexUniformization.ModelConditionCongr
import P.EffectiveAbelianVarieties.ComplexUniformization.NontrivialTensorProduct
import P.EffectiveAbelianVarieties.ComplexUniformization.IdealMvPolynomial2
import P.EffectiveAbelianVarieties.ComplexUniformization.TopLeSpec
import P.EffectiveAbelianVarieties.ComplexUniformization.EvalEqProd
import P.EffectiveAbelianVarieties.ComplexUniformization.ProdGt
import P.EffectiveAbelianVarieties.ComplexTori.HomExtOfCompEq
import P.EffectiveAbelianVarieties.ComplexUniformization.GradedAlgebraGtHomogeneous
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.Invariant

namespace ChartsAndUniformization

open CategoryTheory AlgebraicGeometry Limits MvPolynomial AlgebraicNumberSetting AllData MonoidalCategory CartesianMonoidalCategory
section
variable {k Ω G ι : Type} [Field k] [Field Ω] {e : k →+* Ω} [AddCommGroup G] {x : G → ι → Ω}
  {X : Over (Spec (.of k))} {c : OverSpecOpensData X ι} {θ : (spec e ⟶ X) ≃ G} (h₁ : ∀ P, c.IsHomogeneousCoordsOf P.left (x (θ P)))
include h₁

end

section
variable {k : snocLast} {G ι : Type} [AddCommGroup G] {x : G → ι → AlgebraicNumbers} {X : Over (Spec (.of k))}
  {c : OverSpecOpensData X ι} {θ : (spec (algebraMap k AlgebraicNumbers) ⟶ X) ≃ G} (h₁ : ∀ P, c.IsHomogeneousCoordsOf P.left (x (θ P)))
include h₁

theorem toUnitEqZero_2 (h0 : x 0 ≠ 0)
    (smImpl : ∀ g : DualCondition k, ∃ u : AlgebraicNumbers, u ≠ 0 ∧ (fun i => g.1 (x 0 i)) = u • x 0) :
    ∃ z : 𝟙_ (Over (Spec (.of k))) ⟶ X, θ (toUnit _ ≫ z) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have m : ∀ i, x 0 i / x 0 j ∈ k := fun i => by
    have := C2Impl.detIdentityLeM ℚ
    rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
    intro γ hγ
    obtain ⟨u, u0, hu⟩ := smImpl ⟨γ.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ⟩
    rw [map_div₀]
    exact (congrArg₂ (· / ·) (congrFun hu i) (congrFun hu j)).trans (mul_div_mul_left _ _ u0)
  have a := h₁ (θ.symm 0)
  rw [Equiv.apply_symm_apply] at a
  obtain ⟨Q, -, hQ⟩ := OverSpecOpensData.IsHomogeneousCoordsOf.sizeBound c (RingHom.id k) (algebraMap k AlgebraicNumbers) (P := θ.symm 0)
    (x := fun i => ⟨_, m i⟩) (a.smul.2 ⟨(Units.mk0 _ hj)⁻¹, funext fun i => by
      simp [div_eq_inv_mul, Units.smul_def]⟩)
  have w : Q.left ≫ X.hom = 𝟙 _ := (Over.w Q).trans (Spec.map_id _)
  refine ⟨Over.homMk Q.left w, ?_⟩
  rw [show toUnit _ ≫ Over.homMk Q.left w = θ.symm 0 from Over.OverMorphism.ext hQ,
    Equiv.apply_symm_apply]

end

theorem MulActionAlgebraicNumbersInjAddData.addBound_34 {k : snocLast} {G ι : Type} [Finite ι] [AddCommGroup G] [DistribMulAction (DualCondition k) G]
    {x : G → ι → AlgebraicNumbers} (h : MulActionAlgebraicNumbersInjAddData k x)
    (law : ModelCondition (RingHom.id AlgebraicNumbers) (fun (a : G × G) (j : Fin 2) => x (![a.1, a.2] j))
      fun a => x (a.1 - a.2)) : ∃ (A : OverSpecGrpGaloisData k) (c : OverSpecOpensData A.X ι) (θ : MatrixMvPolynomialMatrixZeroLocus A ≃+ G),
      (∀ (g : DualCondition k) P, θ (g • P) = g • θ P) ∧ (∀ P, c.IsHomogeneousCoordsOf P.xIdentity_2 (x (θ P))) ∧
      ∀ (R : Type) [CommRing R] (e : k →+* R) (y : ι → R),
        (∃ j, IsUnit (y j)) → ((∃ P : Pt A e, c.IsHomogeneousCoordsOf P.xIdentity_2 y) ↔ ∀ (p : MvPolynomial ι k) d,
          p.IsHomogeneous d → (∀ a, eval₂ (algebraMap k AlgebraicNumbers) (x a) p = 0) → eval₂ e y p = 0) := by
  obtain ⟨X, _, _, c, θ, h₁, h₂⟩ := h.evalIdentity_253
  have key : ∀ (P : spec (algebraMap k AlgebraicNumbers) ⟶ X) a, c.IsHomogeneousCoordsOf P.left (x a) → θ P = a := fun P a ha => by
    obtain ⟨u, hu⟩ := ha.smul.1 (h₁ P)
    exact h.inj _ _ u hu
  have smImpl : ∀ (g : DualCondition k) a, ∃ u : AlgebraicNumbers, u ≠ 0 ∧ (fun i => g.1 (x a i)) = u • x (g • a) :=
    fun g a => (h.smul g a).imp fun u hu => ⟨fun z => h.ne a (funext fun i => by
      simpa [z] using congrFun hu i), hu⟩
  have : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨_, _⟩ := isIntegralLocallyOfFiniteType X X
  obtain ⟨_, _⟩ := isIntegralLocallyOfFiniteType (X ⊗ X) X
  have aevalEqZero : ∀ (T : Over (Spec (.of k))) [LocallyOfFiniteType T.hom],
      IsClosedIsOpenCondition ((·.left) '' (Set.univ : Set (spec (algebraMap k AlgebraicNumbers) ⟶ T))) := fun T _ => by
    rw [Set.image_univ]
    exact lNeCard _ T
  have ackMembershipLeCard := law.sizeBound k fun g a => ⟨(g⁻¹ • a.1, g⁻¹ • a.2), fun j => by
    fin_cases j
    · simpa using smImpl g (g⁻¹ • a.1)
    · simpa using smImpl g (g⁻¹ • a.2), by
    simpa [← smul_sub] using h.smul g (g⁻¹ • (a.1 - a.2))⟩
  obtain ⟨s, hs⟩ := toRingHomEqAlgebraMap c (aevalEqZero (X ⊗ X))
    (fun P => θ.symm (θ (P.1 ≫ fst X X) - θ (P.1 ≫ snd X X))) fun P =>
      (topLeSpec h₁ ![fst X X, snd X X] ackMembershipLeCard P.1).imp fun _ a => a.imp fun _ b => ⟨b.1, fun Q => b.2 Q.1⟩
  obtain ⟨z, hz⟩ := toUnitEqZero_2 h₁ (h.ne 0) fun g => by simpa using smImpl g 0
  obtain ⟨grp, hg⟩ := liftEqAdd_3 θ s z (fun P Q => by
      rw [hs ⟨lift P Q, trivial⟩, Equiv.apply_symm_apply, lift_fst, lift_snd]) hz
    (fun f g e => hom_ext_of_comp_eq (aevalEqZero X) fun P _ => e P) fun f g e => hom_ext_of_comp_eq (aevalEqZero _) fun P _ => e P
  refine ⟨⟨X, grp, inferInstance, inferInstance⟩, c, ⟨θ, hg⟩, fun g P => key _ _ ?_, h₁, h₂⟩
  obtain ⟨u, u0, hu⟩ := smImpl g (θ P)
  refine ((h₁ P).map c (g.1 : AlgebraicNumbers →+* AlgebraicNumbers)).smul.2 ⟨(Units.mk0 u u0)⁻¹, ?_⟩
  exact (eq_inv_smul_iff.2 hu.symm)

end ChartsAndUniformization
