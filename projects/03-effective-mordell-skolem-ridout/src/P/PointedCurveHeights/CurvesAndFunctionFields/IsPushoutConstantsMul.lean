import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace isPushoutConstants
open scoped TensorProduct
open IntermediateField Module

section
variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K']

def mul : k' ⊗[k] K →ₐ[k'] K' :=
  Algebra.TensorProduct.lift (Algebra.ofId k' K') (IsScalarTower.toAlgHom k K K')
    (fun _ _ => Commute.all _ _)

@[simp] lemma algebraMapIdentity_181 (c : k') (x : K) :
    (mul (k := k) (K := K) (k' := k') (K' := K')) (c ⊗ₜ x) =
      algebraMap k' K' c * algebraMap K K' x := by
  simp [mul]

lemma injectiveInProof_31 {A : Type} [CommRing A] [Algebra k' A] (hA : IsField A)
    (f : A →ₐ[k'] K') : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun a ha => by_contra fun h => ?_
  obtain ⟨b, hb⟩ := hA.mul_inv_cancel h
  have := congrArg f hb
  rw [map_mul, ha, zero_mul, map_one] at this
  exact zero_ne_one this

lemma rangeMembership_46 {A : Type} [CommRing A] [Algebra k' A] (hA : IsField A) (f : A →ₐ[k'] K') :
    ∀ y ∈ f.range, y⁻¹ ∈ f.range := by
  rintro _ ⟨a, rfl⟩
  by_cases ha : a = 0
  · subst ha; exact ⟨0, by simp⟩
  · obtain ⟨b, hb⟩ := hA.mul_inv_cancel ha
    refine ⟨b, eq_inv_of_mul_eq_one_right ?_⟩
    rw [← map_mul, hb, map_one]

lemma bijectiveStalkMap (halg : Algebra.IsAlgebraic k k') [IsDomain (k' ⊗[k] K)]
    (hadj : adjoin k' (Set.range (algebraMap K K')) = ⊤) :
    Function.Bijective (mul (k := k) (K := K) (k' := k') (K' := K')) := by
  have hF : IsField (k' ⊗[k] K) :=
    Algebra.TensorProduct.isField_of_isAlgebraic k k' K (Or.inl halg)
  refine ⟨injectiveInProof_31 hF _, fun y => ?_⟩
  have hle : adjoin k' (Set.range (algebraMap K K')) ≤
      (mul (k := k) (K := K) (k' := k') (K' := K')).range.toIntermediateField
        (rangeMembership_46 hF _) := by
    rw [adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact (AlgHom.mem_range _).2 ⟨1 ⊗ₜ x, by simp⟩
  rw [hadj] at hle
  exact (AlgHom.mem_range _).1 (hle (IntermediateField.mem_top (x := y)))

lemma isPushoutInProof (halg : Algebra.IsAlgebraic k k') [IsDomain (k' ⊗[k] K)]
    (hadj : adjoin k' (Set.range (algebraMap K K')) = ⊤) : Algebra.IsPushout k K k' K' :=
  Algebra.IsPushout.symm ⟨IsBaseChange.of_equiv
    (AlgEquiv.ofBijective _ (bijectiveStalkMap halg hadj)).toLinearEquiv fun x => by simp⟩

lemma constantsImpl [PerfectField k] (isPushoutInProof_4 : NumberFieldHeightOneSpectrum) (hK : IsFunctionFieldImpl k K)
    (halg : Algebra.IsAlgebraic k k') (hadj : adjoin k' (Set.range (algebraMap K K')) = ⊤)
    (x : K') (hx : IsAlgebraic k' x) : ∃ c : k', algebraMap k' K' c = x := by
  have : IsDomain (k' ⊗[k] K) := isPushoutInProof_4 k K hK.1 hK k'
  have hP : Algebra.IsPushout k k' K K' := (isPushoutInProof halg hadj).symm
  have : IsScalarTower k (k'⟮x⟯) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional k' (k'⟮x⟯) := adjoin.finiteDimensional hx.isIntegral
  have := halg
  have : Algebra.IsAlgebraic k (k'⟮x⟯) := Algebra.IsAlgebraic.trans k k' (k'⟮x⟯)
  have : IsDomain ((k'⟮x⟯) ⊗[k] K) := isPushoutInProof_4 k K hK.1 hK (k'⟮x⟯)
  have hIntermediateFieldEqTop_5 : adjoin (k'⟮x⟯) (Set.range (algebraMap K K')) = ⊤ := by
    rw [eq_top_iff]
    have : adjoin k' (Set.range (algebraMap K K')) ≤
        (adjoin (k'⟮x⟯) (Set.range (algebraMap K K'))).restrictScalars k' := by
      rw [adjoin_le_iff]
      exact subset_adjoin (k'⟮x⟯) _
    exact fun y _ => this (hadj ▸ IntermediateField.mem_top)
  have h2 : Algebra.IsPushout k (k'⟮x⟯) K K' := (isPushoutInProof inferInstance hIntermediateFieldEqTop_5).symm
  have h3 : Algebra.IsPushout k' (k'⟮x⟯) K' K' :=
    (Algebra.IsPushout.comp_iff k k' K K' (T := k'⟮x⟯) (T' := K')).1 h2
  have h5 : finrank k' (k'⟮x⟯) = 1 := by
    rw [← Module.finrank_baseChange (R := K'), h3.symm.out.equiv.finrank_eq, Module.finrank_self]
  have h6Impl : k'⟮x⟯ = ⊥ := IntermediateField.finrank_eq_one_iff.1 h5
  have : x ∈ (⊥ : IntermediateField k' K') := h6Impl ▸ mem_adjoin_simple_self k' x
  exact IntermediateField.mem_bot.1 this

lemma algebraMapMemAdjoin (φ : K) (y : k⟮φ⟯) :
    algebraMap K K' (y : K) ∈ k'⟮algebraMap K K' φ⟯ := by
  have hle : k⟮φ⟯ ≤ IntermediateField.comap (IsScalarTower.toAlgHom k K K')
      ((k'⟮algebraMap K K' φ⟯).restrictScalars k) := by
    rw [adjoin_simple_le_iff]
    exact mem_adjoin_simple_self k' (algebraMap K K' φ)
  exact hle y.2

lemma transcendentalEqFinrank (halg : Algebra.IsAlgebraic k k') [IsDomain (k' ⊗[k] K)]
    (hadj : adjoin k' (Set.range (algebraMap K K')) = ⊤) (φ : K) (hφ : Transcendental k φ) :
    Transcendental k' (algebraMap K K' φ) ∧
      finrank k'⟮algebraMap K K' φ⟯ K' = finrank k⟮φ⟯ K := by
  have := halg
  refine ⟨fun h => hφ ?_, ?_⟩
  · exact (isAlgebraic_algebraMap_iff (algebraMap K K').injective).1 (h.restrictScalars k)
  let ι : k⟮φ⟯ →ₐ[k] K := IsScalarTower.toAlgHom k (k⟮φ⟯) K
  let m0 : k' ⊗[k] k⟮φ⟯ →ₐ[k'] K' := (mul (k := k) (K := K) (k' := k') (K' := K')).comp
    (Algebra.TensorProduct.map (AlgHom.id k' k') ι)
  have hmapImpl : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k' k') ι) := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := k') ι.toLinearMap
      Subtype.val_injective
    have heq : ⇑(Algebra.TensorProduct.map (AlgHom.id k' k') ι) = ⇑(ι.toLinearMap.lTensor k') := by
      funext a
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul c y => simp
      | add a b ha hb => simp only [map_add, ha, hb]
    rw [heq]; exact h
  have hm0 : Function.Injective m0 := (bijectiveStalkMap halg hadj).1.comp hmapImpl
  have : IsDomain (k' ⊗[k] k⟮φ⟯) := hm0.isDomain m0.toRingHom
  have hF : IsField (k' ⊗[k] k⟮φ⟯) :=
    Algebra.TensorProduct.isField_of_isAlgebraic k k' (k⟮φ⟯) (Or.inl halg)
  have hAlgebraMapIdentity_109 : ∀ (c : k') (y : k⟮φ⟯), m0 (c ⊗ₜ y) = algebraMap k' K' c * algebraMap K K' y := by
    intro c y; simp [m0, ι]
  have hmem : ∀ a, m0 a ∈ (k'⟮algebraMap K K' φ⟯).toSubalgebra := by
    intro a
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul c y =>
      rw [hAlgebraMapIdentity_109]
      exact mul_mem (_root_.algebraMap_mem _ c) (algebraMapMemAdjoin φ y)
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  have hsurj : ∀ y ∈ k'⟮algebraMap K K' φ⟯, y ∈ m0.range := by
    intro y hy
    have hle : k'⟮algebraMap K K' φ⟯ ≤ m0.range.toIntermediateField (rangeMembership_46 hF m0) := by
      rw [adjoin_simple_le_iff]
      exact (AlgHom.mem_range _).2 ⟨1 ⊗ₜ ⟨φ, mem_adjoin_simple_self k φ⟩, by simp [hAlgebraMapIdentity_109]⟩
    exact hle hy
  let e : k' ⊗[k] k⟮φ⟯ ≃ₐ[k'] k'⟮algebraMap K K' φ⟯ := AlgEquiv.ofBijective
    (m0.codRestrict (k'⟮algebraMap K K' φ⟯).toSubalgebra hmem)
    ⟨fun a b h => hm0 (congrArg Subtype.val h), fun y => by
      obtain ⟨a, ha⟩ := (AlgHom.mem_range _).1 (hsurj y y.2)
      exact ⟨a, Subtype.ext ha⟩⟩
  have he : ∀ a, (e a : K') = m0 a := fun _ => rfl
  letI : Algebra (k⟮φ⟯) (k' ⊗[k] k⟮φ⟯) := Algebra.TensorProduct.rightAlgebra
  letI : Algebra (k⟮φ⟯) (k'⟮algebraMap K K' φ⟯) :=
    (e.toRingHom.comp (algebraMap (k⟮φ⟯) (k' ⊗[k] k⟮φ⟯))).toAlgebra
  have : IsScalarTower (k⟮φ⟯) (k'⟮algebraMap K K' φ⟯) K' :=
    IsScalarTower.of_algebraMap_eq fun y => by
      change _ = ((e (1 ⊗ₜ y) : k'⟮algebraMap K K' φ⟯) : K')
      rw [he, hAlgebraMapIdentity_109, map_one, one_mul]; rfl
  have : IsScalarTower k (k⟮φ⟯) (k'⟮algebraMap K K' φ⟯) :=
    IsScalarTower.of_algebraMap_eq fun r => Subtype.ext <| by
      change algebraMap k K' r = ((e (1 ⊗ₜ algebraMap k (k⟮φ⟯) r) : _) : K')
      rw [he, hAlgebraMapIdentity_109, map_one, one_mul]
      simp [← IsScalarTower.algebraMap_apply]
  have hL : Algebra.IsPushout k (k⟮φ⟯) k' (k'⟮algebraMap K K' φ⟯) :=
    (Algebra.IsPushout.of_equiv e rfl).symm
  have : IsScalarTower k (k'⟮algebraMap K K' φ⟯) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hR : Algebra.IsPushout (k⟮φ⟯) K (k'⟮algebraMap K K' φ⟯) K' :=
    (Algebra.IsPushout.comp_iff k (k⟮φ⟯) k' (k'⟮algebraMap K K' φ⟯) (T := K) (T' := K')).1
      (isPushoutInProof halg hadj)
  rw [← hR.symm.out.equiv.finrank_eq, Module.finrank_baseChange]

end

end isPushoutConstants

theorem isPushoutConstants : ArithmeticConditionCondition_111 := by
  intro _ isPushoutInProof_4 k K k' K' _ _ _ _ _ _ _ _ _ _ _ _ hK halg hadj
  have := isPushoutInProof_4 k K hK.1 hK k'
  have hdegImpl := isPushoutConstants.transcendentalEqFinrank (K' := K') halg hadj
  refine ⟨isPushoutConstants.isPushoutInProof halg hadj,
    ⟨?_, isPushoutConstants.constantsImpl isPushoutInProof_4 hK halg hadj⟩, hdegImpl⟩
  obtain ⟨t, ht, hfin⟩ := hK.1
  obtain ⟨ht', coeffInProof_54⟩ := hdegImpl t ht
  refine ⟨_, ht', Module.finite_of_finrank_pos ?_⟩
  rw [coeffInProof_54]
  exact Module.finrank_pos

end Arithmetic.SmoothCurve
