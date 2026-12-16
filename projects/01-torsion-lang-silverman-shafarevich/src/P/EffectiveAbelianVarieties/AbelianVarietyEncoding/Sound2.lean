import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.AbelianVariety3
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway

namespace AbelianVarietyEncoding

open CategoryTheory AlgebraicGeometry MonObj NumberField Module GaloisIsCommMonObjOfIsProperOfTheory ExplicitAbelianVarieties ExplicitAbelianVarieties.AbelianVarietyEnumeration

def ClosedConditionArithmeticAction (Φ : ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Part (Finset (SearchProcedureImpl (Fin n → ℚ)))) : Prop :=
  ∀ (K : Ground) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, AbelianVarietyCondition β T → δ ≠ 0 → ∃ out ∈ Φ T (β.equivFun δ) b,
    ∀ x ∈ out, ∃ A : AbelianVariety K, A.AlgebraicNumbersFixedClassesPadic b δ ∧ XIdentityGetCondition (β.equivFun.symm ·) x A

def AbelianVarietyTopologicalKrullDim : Prop :=
  (∀ (F : Type) [Field F] (A : AbelianVariety F), ∃ n : ℕ, topologicalKrullDim A.X.left = n) ∧
    (∀ (K : Ground) (A : AbelianVariety K), topologicalKrullDim A.X.left = A.dimension ∧ ∀ (B : AbelianVariety K) m o
      (Z : Set (Fin m → _)), (A.toGrp ≅ B.toGrp) → B.SmulBoxSpanDisjointUnionRightData o Z → A.SmulBoxSpanDisjointUnionRightData o Z) ∧
    ∀ e C, ClosedConditionArithmeticAction fun T => partExplicitConstantsForm T e C

open AllData.hSubmoduleZModEqLeAddLeft AlgebraicNumberSetting.MulLeProductMapTheory AlgebraicNumberSetting.OpenPartialHomeomorphClosedPointTheory in
theorem topologicalKrullDimEqN {F : Type} [Field F] (A : AbelianVariety F) : ∃ n : ℕ, topologicalKrullDim A.X.left = n := by
  obtain ⟨n, ⟨C⟩⟩ := existsGrpObjOver ⟨A.X, A.grp, A.proper, A.integral⟩
  refine ⟨n, le_antisymm ?_ ((withBotLeRingKrullDim_2 C.o).trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
      (natDegreeEqQ C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))⟩
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun Z => ?_
  obtain ⟨x, hx⟩ := Z.2.nonempty
  obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := x) trivial
  obtain ⟨Z', hZImpl⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
    θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
  rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
    congrArg Subtype.val hZImpl, θ.isOpenEmbedding.coheight_map]
  exact (Order.coheight_le_krullDim Z').trans
    ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.boxIdentity_2 θ y))

theorem topologicalKrullDimIdentity {K : Ground} (A : AbelianVariety K) : topologicalKrullDim A.X.left = A.dimension := by
  obtain ⟨n, h⟩ := topologicalKrullDimEqN A
  rw [AbelianVariety.dimension, h]
  rfl

theorem sound (e C) : ClosedConditionArithmeticAction fun T => partExplicitConstantsForm T e C := fun K n β T δ b table δ₀ => by
  have := Module.Finite.of_basis β
  have : NumberField K := {}
  have e₁ : (fun v => (β.equivFun.symm v : Algebraic)) = encodableEncode β := funext fun v => by
    rw [encodableEncode, Basis.equivFun_symm_apply]
  have e₂ : encodableEncode β (β.equivFun δ) = (δ : K) := by rw [← e₁]; simp only [LinearEquiv.symm_apply_apply]
  obtain ⟨out, mem, sound, -⟩ := existsOutEncodableEncode table
    (β.equivFun.map_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.2 δ₀))
    (e₂ ▸ δ.isIntegral_coe.map K.val.toRingHom.toIntAlgHom) (factorialRange e C (b + n)) b
  rw [e₂] at sound
  rw [e₁]
  exact ⟨out, mem, fun x hx => (sound x hx).elim fun A k => ⟨abelianVariety A, abelianVarietyIff.2 k.1, .impImpRight k.2⟩⟩

open private MatrixLinearIndependentCondition.comapSubmodule MatrixLinearIndependentCondition.comapSubmoduleIff_5 from P.EffectiveAbelianVarieties.RiemannForms.OriginPoints in
theorem grpForget {K : Ground} {A B : AbelianVariety K} (i : A.toGrp ≅ B.toGrp) {m} {o : Fin m → _} {Z}
    (h : B.SmulBoxSpanDisjointUnionRightData o Z) : A.SmulBoxSpanDisjointUnionRightData o Z := by
  let f : A.X ≅ B.X := (Grp.forget _).mapIso i
  obtain ⟨c, origin, points⟩ := abelianVarietyIff_3.1 h
  refine abelianVarietyIff_3.2 ⟨MatrixLinearIndependentCondition.comapSubmodule c f, ?_, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [MatrixLinearIndependentCondition.comapSubmoduleIff_5 c]
    have : (0 : MatrixMvPolynomialMatrixZeroLocus A.grpProper_3).xIdentity_2 ≫ f.hom.left = (0 : MatrixMvPolynomialMatrixZeroLocus B.grpProper_3).xIdentity_2 :=
      congrArg CommaMorphism.left (MonObj.one_comp (f := i.hom.hom.hom) :)
    rw [this]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨Additive.ofMul (P.hom ≫ f.hom), (MatrixLinearIndependentCondition.comapSubmoduleIff_5 c f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.hom ≫ f.inv), (MatrixLinearIndependentCondition.comapSubmoduleIff_5 c f _ y).2 ?_⟩
    have : P.xIdentity_2 = ((P.hom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rwa [this] at hP

theorem grpForgetSound : AbelianVarietyTopologicalKrullDim :=
  ⟨fun _ _ => topologicalKrullDimEqN, fun _ A => ⟨topologicalKrullDimIdentity A, fun _ _ _ _ i => grpForget i⟩, sound⟩

end AbelianVarietyEncoding
