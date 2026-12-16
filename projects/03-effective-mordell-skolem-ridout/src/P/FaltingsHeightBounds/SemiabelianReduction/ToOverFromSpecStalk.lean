import P.FaltingsHeightBounds.SemiabelianReduction.Spec

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

namespace LangImpl

variable {k : Type} [Field k]

lemma specMapIdentity_2 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) :
    specMapImpl ψ ≫ specMapImpl φ = specMapImpl (ψ.comp φ) := by
  apply Over.OverMorphism.ext
  simp only [specMapImpl, Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma valuationBoundEqSpecMap [Fintype k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (ψ : R →ₐ[k] S) (m : ℕ) : valuationBound_3 k S m ≫ specMapImpl ψ = specMapImpl ψ ≫ valuationBound_3 k R m := by
  rw [valuationBound_3, valuationBound_3, specMapIdentity_2, specMapIdentity_2]
  congr 1
  ext a
  simp only [AlgHom.comp_apply]
  induction m generalizing a with
  | zero => simp
  | succ n ih =>
    simp only [_root_.pow_succ, AlgHom.mul_apply, FiniteField.frobeniusAlgHom_apply, ← map_pow, ih]

lemma tEqSpec_2 {A L R : Type} [CommRing A] [CommRing L] [CommRing R] (i : A →+* L)
    (hi : Injective i) (t : Spec (.of A) ⟶ Spec (.of R)) (a : R →+* A)
    (h : Spec.map (CommRingCat.ofHom i) ≫ t = Spec.map (CommRingCat.ofHom (i.comp a))) :
    t = Spec.map (CommRingCat.ofHom a) := by
  rw [← Spec.map_preimage t] at h ⊢
  rw [← Spec.map_comp, Spec.map_inj] at h
  rw [Spec.map_inj]
  ext r
  apply hi
  have := congr_arg (fun φ => φ.hom r) h
  simpa using this

lemma yMemO_4 {K : Type} [Field K] (O : ValuationSubring K) (y : K) (q : ℕ) (hq : 2 ≤ q)
    (h : y ^ q = y) : y ∈ O := by
  rcases O.mem_or_inv_mem y with hy | hy
  · exact hy
  · by_cases h0 : y = 0
    · rw [h0]; exact zero_mem O
    · have h2 : y * y ^ (q - 2) = 1 := by
        have h3 : y ^ (q - 2) * y * y = 1 * y := by
          rw [_root_.one_mul, ← _root_.pow_succ, ← _root_.pow_succ]
          convert h using 2
          omega
        rw [_root_.mul_comm]; exact mul_right_cancel₀ h0 h3
      rw [eq_inv_of_mul_eq_one_left h2, ← _root_.inv_pow]
      exact pow_mem hy _

end LangImpl

open LangImpl in
theorem toOverFromSpecStalk : LiftLangCondition_2 := by
  intro supportRenameOfInjective_2 liftInProof_39 leMaxRight k Ω _ _ _ _ _ B m P hm
  let X := B.toOver.left
  have hx : X.fromSpecStalk (genericPoint X) ≫ B.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k B.functionField)) := by
    have h1 := AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv (CommRingCat.of k)
    calc X.fromSpecStalk _ ≫ B.toOver.hom
        = X.fromSpecStalk _ ≫ B.toOver.hom ≫ (Spec (.of k)).toSpecΓ ≫
            Spec.map (Scheme.ΓSpecIso _).inv := by rw [h1, Category.comp_id]
      _ = _ := by
        rw [Scheme.toSpecΓ_naturality_assoc, Scheme.fromSpecStalk_toSpecΓ_assoc, ← Spec.map_comp,
          ← Spec.map_comp]
        rfl
  let x : spec k B.functionField ⟶ B.toOver := Over.homMk (X.fromSpecStalk (genericPoint X)) hx
  obtain ⟨j, hj⟩ := leMaxRight k B m x hm rfl

  obtain ⟨x0, pairIdentity, hP⟩ : ∃ (x0 : X) (pairIdentity : X.presheaf.stalk x0 ⟶ CommRingCat.of Ω),
      Spec.map pairIdentity ≫ X.fromSpecStalk x0 = P.left :=
    ⟨_, _, Scheme.Spec_stalkClosedPointTo_fromSpecStalk P.left⟩
  let i : X.presheaf.stalk x0 →+* B.functionField :=
    algebraMap (X.presheaf.stalk x0) X.functionField
  have hi : Injective i := IsFractionRing.injective (X.presheaf.stalk x0) X.functionField
  have hiS : Spec.map (CommRingCat.ofHom i) ≫ X.fromSpecStalk x0 =
      X.fromSpecStalk (genericPoint X) :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x0)
  obtain ⟨O, e, hO, he⟩ := supportRenameOfInjective_2 (X.presheaf.stalk x0) B.functionField Ω (j.toRingHom.comp i)
    pairIdentity.hom (j.toRingHom.injective.comp hi)
  have hk : ∀ c : k, algebraMap k B.functionField c ∈ O := fun c =>
    yMemO_4 O _ (Fintype.card k) Fintype.one_lt_card
      (by rw [← map_pow, FiniteField.pow_card])
  let _ : Algebra k O := ((algebraMap k B.functionField).codRestrict O hk).toAlgebra
  have _ : IsScalarTower k O B.functionField := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨matrixInProof_30, hxt⟩ := (liftInProof_39 k O B.functionField B.toOver B.proper).2 x
  let g : X.presheaf.stalk x0 →+* O := (j.toRingHom.comp i).codRestrict O hO
  have hgi : CommRingCat.ofHom g ≫ CommRingCat.ofHom (algebraMap O B.functionField) =
      CommRingCat.ofHom i ≫ CommRingCat.ofHom (j : B.functionField →+* B.functionField) := by
    ext a; rfl
  have hz : Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 ≫ B.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap k O)) := by
    apply tEqSpec_2 (algebraMap O B.functionField) Subtype.val_injective
    rw [← Spec.map_comp_assoc, hgi, Spec.map_comp_assoc, reassoc_of% hiS, hx, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    congr 2
    ext c
    exact j.commutes c

  let z : spec k O ⟶ B.toOver :=
    Over.homMk (Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0)
      ((Category.assoc _ _ _).trans hz)
  have hPz : Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 =
      P.left := by
    rw [← Spec.map_comp_assoc, ← hP]
    congr 2
    ext a
    exact he a
  have heImpl : ∀ c, e (algebraMap k O c) = algebraMap k Ω c := by
    have h1 : Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom (algebraMap k O)) =
        Spec.map (CommRingCat.ofHom (algebraMap k Ω)) := by
      calc _ = (Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom g) ≫
            X.fromSpecStalk x0) ≫ B.toOver.hom := by rw [← hz]; simp only [Category.assoc]
        _ = _ := by rw [hPz]; exact Over.w P
    rw [← Spec.map_comp, Spec.map_inj] at h1
    intro c
    exact congr_arg (fun φ => φ.hom c) h1
  let e' : O →ₐ[k] Ω := { e with commutes' := heImpl }
  have hHxIdentity_2 : specMapImpl (IsScalarTower.toAlgHom k O B.functionField) ≫ matrixInProof_30 = x := hxt
  have E1Impl : specMapImpl (IsScalarTower.toAlgHom k O B.functionField) ≫ z = specMapImpl j ≫ x := by
    apply Over.OverMorphism.ext
    show Spec.map (CommRingCat.ofHom (algebraMap O B.functionField)) ≫
        Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecStalk x0 =
      Spec.map (CommRingCat.ofHom (j : B.functionField →+* B.functionField)) ≫
        X.fromSpecStalk (genericPoint X)
    rw [← hiS, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hgi]
  have E2 : specMapImpl e' ≫ z = P := Over.OverMorphism.ext hPz
  have E3 : valuationBound_3 k O m ≫ matrixInProof_30 = z * matrixInProof_30 := by
    apply (liftInProof_39 k O B.functionField B.toOver B.proper).1
    show specMapImpl (IsScalarTower.toAlgHom k O B.functionField) ≫ valuationBound_3 k O m ≫ matrixInProof_30 =
      specMapImpl (IsScalarTower.toAlgHom k O B.functionField) ≫ (z * matrixInProof_30)
    rw [← Category.assoc, ← valuationBoundEqSpecMap, Category.assoc, hHxIdentity_2, hj, MonObj.comp_mul, E1Impl, hHxIdentity_2]
  refine ⟨specMapImpl e' ≫ matrixInProof_30, ?_⟩
  rw [← Category.assoc, valuationBoundEqSpecMap, Category.assoc, E3, MonObj.comp_mul, E2]

end Arithmetic.AbelianHeights.Semiabelian
