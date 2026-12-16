import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.Subalgebra

namespace ExplicitAbelianVarieties

open CategoryTheory AlgebraicGeometry GaloisIsCommMonObjOfIsProperOfTheory Limits

private theorem dimBound {F : Type} [Field F] (A : OverSpecGrpGaloisData F) {g : ℕ} (hg : topologicalKrullDim A.X.left ≤ g) : dim A ≤ g := by
  unfold dim
  generalize topologicalKrullDim A.X.left = k at hg
  induction k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have : k ≤ (g : ℕ∞) := by exact_mod_cast hg
    simpa using ENat.toNat_le_of_le_natCast this

private theorem dimIdentity_18 {F K : Type} [Field F] [Field K] (φ : F ≃+* K) (A : OverSpecGrpGaloisData F) :
    dim (subalgebraInProof_59 φ.toRingHom A) = dim A := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  have e : topologicalKrullDim (pullback A.X.hom (specMapImpl φ.toRingHom) : Scheme) = topologicalKrullDim A.X.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (asIso (pullback.fst A.X.hom (specMapImpl φ.toRingHom)))).isHomeomorph
  exact congrArg (fun k : WithBot ℕ∞ => (k.unbotD 0).toNat) e

private theorem isOfFinAddOrderBound {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (inj : Function.Injective f) :
    {P : G | IsOfFinAddOrder P}.encard ≤ {P : H | IsOfFinAddOrder P}.encard := by
  rw [← inj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact AddMonoidHom.isOfFinAddOrder _ hP

private theorem ringHomBound_6 {F K : Type} [Field F] [Field K] (j : F →+* K) [Epi (specMapImpl j)] (A : OverSpecGrpGaloisData F) :
    {P : Pt A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : Pt (subalgebraInProof_59 j A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  obtain ⟨u, -⟩ := xIdentityIdentity_4 j A (RingHom.id K)
  refine le_trans (isOfFinAddOrderBound
    (Pt.map A (i := RingHom.id F) (i' := (RingHom.id K).comp j) j (RingHom.ext fun _ => rfl))
    fun P Q e => Pt.ext ?_) (isOfFinAddOrderBound u.toAddMonoidHom u.injective)
  have k : specMapImpl j ≫ P.xIdentity_2 = specMapImpl j ≫ Q.xIdentity_2 := congrArg Pt.xIdentity_2 e
  exact (cancel_epi _).1 k

private theorem ringHomLeToRingHom {F K : Type} [Field F] [Field K] (φ : F ≃+* K) (A : OverSpecGrpGaloisData F) :
    {P : Pt A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : Pt (subalgebraInProof_59 φ.toRingHom A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  exact ringHomBound_6 φ.toRingHom A

theorem NumberFieldFinrankCondition_37.ringHomLeT {g d t : ℕ} (h : NumberFieldFinrankCondition_37 g d t) (F : Type) [Field F] [NumberField F] (A : OverSpecGrpGaloisData F)
    (hd : Module.finrank ℚ F ≤ d) (hg : topologicalKrullDim A.X.left ≤ g) :
    {P : Pt A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤ t := by
  have := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨K, ⟨φ⟩⟩ : ∃ K : snocLast, Nonempty (F ≃ₐ[ℚ] K) :=
    ⟨(IsAlgClosed.lift : F →ₐ[ℚ] AlgebraicNumbers).fieldRange, ⟨AlgEquiv.ofInjectiveField (IsAlgClosed.lift : F →ₐ[ℚ] AlgebraicNumbers)⟩⟩
  have fin : FiniteDimensional ℚ K := φ.toLinearEquiv.finiteDimensional
  have : NumberField K := {}
  have hK : Module.finrank ℚ K ≤ d := φ.toLinearEquiv.finrank_eq.symm.trans_le hd
  exact (ringHomLeToRingHom φ.toRingEquiv A).trans
    (h K _ hK ((dimIdentity_18 φ.toRingEquiv A).trans_le (dimBound A hg))).1

end ExplicitAbelianVarieties
