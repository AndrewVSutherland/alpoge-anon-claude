module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.ValueEqZero
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.PIdentity
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.AlgebraicIndependentLeCard

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GConditionCondition
open MvPolynomial Arithmetic.V.EffectiveForm LogForms

variable (S : UltrafilterTendstoTendstoCharZero) {K₀ L : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem specialisesInProof_3 {P : S.G.Point K₀} (hP : S.supportMatrix P = Set.univ) (M : Type) [Field M]
    [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.Point M) : P.Specialises S.E X := by
  rw [← UltrafilterTendstoTendstoCharZero.supportMatrixIffSpecialises, hP]
  intro q e hq hvan
  exact (UltrafilterTendstoTendstoCharZero.supportMatrixIffSpecialises S X X).2 (fun q e hq h0 => h0) q e hq fun p _ => hvan p (Set.mem_univ p)

private theorem valueNeZero_145 {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[E] E, φ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := E)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by rw [hbot]; exact ha
  obtain ⟨J, ⟨-, hJImpl⟩, haJ⟩ : ∃ J ∈ {J : Ideal A | ⊥ ≤ J ∧ J.IsMaximal}, a ∉ J := by
    by_contra! h
    exact hmem (Ideal.mem_sInf.2 fun J hJImpl => h J hJImpl)
  letI := Ideal.Quotient.field J
  haveI : Algebra.FiniteType E (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E J) (Ideal.Quotient.mkₐ_surjective E J)
  haveI := finite_of_finite_type_of_isJacobsonRing E (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[E] E := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ E J), ?_⟩
  have hq : Ideal.Quotient.mk J a ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  simpa using (map_ne_zero ψ).2 hq

theorem existsPointSpecialises (δ : S.G.Point L) : ∃ e : S.G.Point S.E, δ.Specialises S.E e := by
  classical
  obtain ⟨o, b, hbc, hb⟩ := Point.existsPointSmul S.homogeneous δ
  let A : Subalgebra S.E L := Algebra.adjoin S.E (Set.range b)
  haveI : Algebra.FiniteType S.E A :=
    (Subalgebra.fg_iff_finiteType A).1 ⟨(Set.finite_range b).toFinset, by simp [A]⟩
  obtain ⟨ψ, -⟩ := valueNeZero_145 (E := S.E) (A := A) (one_ne_zero (α := A))
  let bAImpl : Fin (S.r + 1) → A := fun l => ⟨b l, Algebra.subset_adjoin ⟨l, rfl⟩⟩
  have hρ : ∀ i, aeval (fun l => ψ (bAImpl l)) (S.ρ i) = 0 := fun i => by
    have h0 : aeval bAImpl (S.ρ i) = 0 := by
      apply Subtype.val_injective
      rw [ZeroMemClass.coe_zero]
      exact (CharZeroMvPolynomialCondition.aevalIdentity_21 (A.val.restrictScalars S.k) bAImpl (S.ρ i)).symm.trans (hbc.2.2 i)
    exact (CharZeroMvPolynomialCondition.aevalIdentity_21 (ψ.restrictScalars S.k) bAImpl (S.ρ i)).trans (by rw [h0, map_zero])
  have hbo : bAImpl o = 1 := Subtype.ext hbc.2.1
  obtain ⟨e, he⟩ : ∃ e : S.G.Point S.E, e.SrcCompatAevalIffTgtData fun l => ψ (bAImpl l) :=
    Point.existsPoint S.homogeneous hρ ⟨o, hbc.1, by simp [hbo]⟩
  exact ⟨e, Point.specialisesInProof A.val Subtype.val_injective ψ bAImpl hb he⟩

theorem mvPolynomialMemIntermediateField {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (F : IntermediateField S.E K) {n : Type} (v : n → K) (hvImpl : ∀ s, v s ∈ F) (p : MvPolynomial n S.k) :
    aeval v p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, IsScalarTower.algebraMap_apply S.k S.E K]; exact F.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hvImpl i)

theorem homogeneousEqPointSubmodule {g : ℕ} (Z : S.G.Point K₀) (finiteIndexInProof_14 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (hZc : S.ω.AevalCondition finiteIndexInProof_14 ζ) (hZImpl : Z.SrcCompatAevalIffTgtData ζ)
    (hAlgebraicIndependentGt : AlgebraicIndependent S.E fun t : T₀ => ζ t) (hZs : ∀ l, AlgOfSize g (fun t : T₀ => ζ t) (ζ l))
    (hZu : S.supportMatrix Z = Set.univ) (δ : S.G.Point L) (o : Fin (S.r + 1)) (b : Fin (S.r + 1) → L)
    (T : Finset (Fin (S.r + 1))) (hbc : S.ω.AevalCondition o b) (hb : δ.SrcCompatAevalIffTgtData b)
    (hbiImpl : AlgebraicIndependent S.E fun t : T => b t) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω)
      (_ : IsScalarTower S.k S.E Ω) (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω) (pointSubmodule : Fin (S.r + 1) → Ω)
      (t : Finset (Fin (S.r + 1))),
      (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z + S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).SrcCompatAevalIffTgtData pointSubmodule ∧
      pointSubmodule finiteIndexInProof_14 = 1 ∧ MvPolynomialAevalCondition_3 S.E ζ pointSubmodule ∧ MvPolynomialAevalCondition_3 S.E pointSubmodule ζ ∧ t ⊆ T₀ ∧ T.card ≤ t.card ∧
      AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => pointSubmodule s) fun s : t => i₀ (ζ s)) ∧
      (∀ l, IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => pointSubmodule s) fun s : t => i₀ (ζ s)))) (i₀ (ζ l)) ∧
        IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => pointSubmodule s) fun s : t => i₀ (ζ s)))) (i₁ (b l))) ∧
      AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨K₂, _, _, _, _, j₀, j₁, hinj⟩ := CharZeroMvPolynomialCondition.existsInjectiveTensorProduct S.k S.E K₀ L
  haveI : IsScalarTower S.k S.E (AlgebraicClosure K₂) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k K₂ (AlgebraicClosure K₂), IsScalarTower.algebraMap_apply S.k S.E K₂,
      ← IsScalarTower.algebraMap_apply S.E K₂ (AlgebraicClosure K₂)]
  let ι₂ : K₂ →ₐ[S.E] AlgebraicClosure K₂ := IsScalarTower.toAlgHom S.E K₂ _
  let i₀ : K₀ →ₐ[S.E] AlgebraicClosure K₂ := ι₂.comp j₀
  let i₁ : L →ₐ[S.E] AlgebraicClosure K₂ := ι₂.comp j₁
  have hInjectiveEqBy_35 : Function.Injective (Algebra.TensorProduct.productMap i₀ i₁) := by
    have e : Algebra.TensorProduct.productMap i₀ i₁ = ι₂.comp (Algebra.TensorProduct.productMap j₀ j₁) :=
      Algebra.TensorProduct.ext' fun a c => by simp [i₀, i₁]
    rw [e]
    exact ι₂.toRingHom.injective.comp hinj
  set Z' := S.G.map S.homogeneous (i₀.restrictScalars S.k) Z with hZ'
  set δ' := S.G.map S.homogeneous (i₁.restrictScalars S.k) δ with hLe_2
  obtain ⟨e, he⟩ := existsPointSpecialises S δ
  have hSpecialisesIdentity_8 : ∀ p : S.G.Point S.E, (Z' + δ').Specialises S.E p := fun p => by
    have h1 : Z.Specialises S.E (p - e) := by
      have : p - e ∈ S.supportMatrix Z := by rw [hZu]; trivial
      exact this
    have h2 : (-δ).Specialises S.E (-e) := by simpa using UltrafilterTendstoTendstoCharZero.specialisesInProof_6 S he (-1)
    have h3 := LogForms.GroupLaw.restrictScalarsSpecialises S.G S.homogeneous i₀ i₁ hInjectiveEqBy_35 h1 h2
    simpa [map_neg, sub_neg_eq_add] using h3
  have hxu : S.supportMatrix (Z' + δ') = Set.univ := Set.eq_univ_of_forall hSpecialisesIdentity_8
  have hxZImpl : (Z' + δ').Specialises S.E Z := specialisesInProof_3 S hxu K₀ Z
  have hTensorProductEqAlgebraMap : Z.Specialises S.E (Z' + δ') := specialisesInProof_3 S hZu _ _
  have hx0 : (Z' + δ').1.rep finiteIndexInProof_14 ≠ 0 :=
    hxZImpl.lamNeZero (Point.repInProof _) hZImpl (by rw [hZc.2.1]; exact one_ne_zero)
  set pointSubmodule := ((Z' + δ').1.rep finiteIndexInProof_14)⁻¹ • (Z' + δ').1.rep with pointSubmoduleRep
  have hxh : (Z' + δ').SrcCompatAevalIffTgtData pointSubmodule := (Point.repInProof _).smul (inv_ne_zero hx0)
  have hxo : pointSubmodule finiteIndexInProof_14 = 1 := by simp [pointSubmodule, hx0]
  have pointSubmodule_4 : MvPolynomialAevalCondition_3 S.E ζ pointSubmodule := (Point.aevalEqZero_5 hZImpl hxh hZc.2.1 hxo).1 hTensorProductEqAlgebraMap
  have pointSubmodule_5 : MvPolynomialAevalCondition_3 S.E pointSubmodule ζ := (Point.aevalEqZero_5 hxh hZImpl hxo hZc.2.1).1 hxZImpl
  have hyi := PointGeneratesCondition.algebraicIndependentGt_2 i₀ i₁ hInjectiveEqBy_35 hAlgebraicIndependentGt hbiImpl
  let ζ' : Fin (S.r + 1) → AlgebraicClosure K₂ := fun l => i₀ (ζ l)
  let b₁ : Fin (S.r + 1) → AlgebraicClosure K₂ := fun l => i₁ (b l)
  have hxi : AlgebraicIndependent S.E fun s : T₀ => pointSubmodule s := by
    rw [algebraicIndependent_iff] at hAlgebraicIndependentGt ⊢
    intro q hq
    apply hAlgebraicIndependentGt q
    have h := pointSubmodule_5 (rename Subtype.val q) (by rw [aeval_rename]; exact hq)
    rwa [aeval_rename] at h
  have hxs : ∀ l, AlgOfSize g (fun s : T₀ => pointSubmodule s) (pointSubmodule l) := fun l => by
    obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := hZs l
    refine ⟨H, hH0, boundedDegree_138, ?_⟩
    have e : ∀ {K : Type} [CommRing K] (f : Fin (S.r + 1) → K),
        (fun o : Option T₀ => o.elim (f l) fun s : T₀ => f s) =
          f ∘ fun o : Option T₀ => o.elim l Subtype.val := fun f => by
      funext o
      cases o <;> rfl
    have h1 := pointSubmodule_4 (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun o : Option T₀ => o.elim l Subtype.val) H))
      (by rw [aeval_map_algebraMap, aeval_rename, ← e ζ]; exact cardFinset)
    rw [aeval_map_algebraMap, aeval_rename, ← e pointSubmodule] at h1
    exact h1
  have hAlgOfSizeIdentity_19 : ∀ l, AlgOfSize g (fun s : T₀ => ζ' s) (ζ' l) := fun l => by
    obtain ⟨H, hH0, boundedDegree_138, cardFinset⟩ := hZs l
    refine ⟨H, hH0, boundedDegree_138, ?_⟩
    have h := CharZeroMvPolynomialCondition.aevalIdentity_21 (i₀.restrictScalars ℤ)
      (fun o : Option T₀ => o.elim (ζ l) fun s : T₀ => ζ s) H
    rw [cardFinset, map_zero] at h
    have e : (fun o : Option T₀ => o.elim (ζ' l) fun s : T₀ => ζ' s) =
        fun o => (i₀.restrictScalars ℤ) (o.elim (ζ l) fun s : T₀ => ζ s) := by
      funext o
      cases o <;> rfl
    rw [e]
    exact h
  have hAlgebraicIndependentEqInl : AlgebraicIndependent S.E fun s : T₀ => ζ' s := hyi.comp Sum.inl Sum.inl_injective
  let B : Set (AlgebraicClosure K₂) := Set.range (fun s : T₀ => pointSubmodule s) ∪ ζ' '' ↑T₀
  have hmemB : ∀ a ∈ B, IsAlgebraic (IntermediateField.adjoin S.E B) a := fun a ha =>
    isAlgebraic_algebraMap (⟨a, IntermediateField.subset_adjoin _ _ ha⟩ : IntermediateField.adjoin S.E B)
  have hxa : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (pointSubmodule l) := fun l =>
    isAlgebraicIntermediateField_12 B _ (by rintro a ⟨s, rfl⟩; exact hmemB _ (Or.inl ⟨s, rfl⟩))
      (isAlgebraicIntermediateField hxi (hxs l))
  have hQQ : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (ζ' l) := fun l =>
    isAlgebraicIntermediateField_12 B _ (by rintro a ⟨s, rfl⟩; exact hmemB _ (Or.inr ⟨s, s.2, rfl⟩))
      (isAlgebraicIntermediateField hAlgebraicIndependentEqInl (hAlgOfSizeIdentity_19 l))
  let F : IntermediateField S.E (AlgebraicClosure K₂) :=
    IntermediateField.adjoin S.E (Set.range pointSubmodule ∪ Set.range ζ')
  have hbF : ∀ l, b₁ l ∈ F := by
    have hHomogeneousIdentity_7 : Z'.SrcCompatAevalIffTgtData ζ' := S.G.pointGtHIdentityGt S.homogeneous _ hZImpl
    have hHomogeneousIdentity_10 : δ'.SrcCompatAevalIffTgtData b₁ := S.G.pointGtHIdentityGt S.homogeneous _ hb
    obtain ⟨j, l₀, hjl⟩ := S.G.complete _ (Z' + δ') Z' _ _ hxh hHomogeneousIdentity_7
    have hw : (Z' + δ' - Z').SrcCompatAevalIffTgtData fun m => aeval (Sum.elim pointSubmodule ζ') (S.G.law j m) :=
      S.G.sound _ (Z' + δ') Z' _ _ hxh hHomogeneousIdentity_7 j l₀ hjl
    rw [add_sub_cancel_left] at hw
    have withZeroInProof : ∀ m, aeval (Sum.elim pointSubmodule ζ') (S.G.law j m) ∈ F := fun m =>
      mvPolynomialMemIntermediateField S F _ (by
        rintro (s | s)
        · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨s, rfl⟩)
        · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨s, rfl⟩)) _
    obtain ⟨u, -, hu⟩ := hw.existsAlgebraMapRange hHomogeneousIdentity_10
    have hu' : u = (aeval (Sum.elim pointSubmodule ζ') (S.G.law j o))⁻¹ := by
      have := congrFun hu o
      simp only [Pi.smul_apply, smul_eq_mul] at this
      have h1 : b₁ o = 1 := by simp [b₁, hbc.2.1]
      rw [h1] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    intro l
    rw [show b₁ l = u * aeval (Sum.elim pointSubmodule ζ') (S.G.law j l) from by
      have := congrFun hu l; simpa using this, hu']
    exact mul_mem (inv_mem (withZeroInProof o)) (withZeroInProof l)
  have hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (b₁ l) := fun l =>
    isAlgebraicIntermediateField_12 B (Set.range pointSubmodule ∪ Set.range ζ')
      (by rintro a (⟨m, rfl⟩ | ⟨m, rfl⟩); exacts [hxa m, hQQ m])
      (isAlgebraic_algebraMap (⟨b₁ l, hbF l⟩ : F))
  obtain ⟨t, hTInclusion, hviImpl, hva, hcard⟩ := algebraicIndependentLeCard (fun s : T₀ => pointSubmodule s) ζ' T₀
    (Sum.elim (fun s : T₀ => ζ' s) fun s : T => b₁ s) hxi hyi
    (by rintro (s | s); exacts [hmemB _ (Or.inr ⟨s, s.2, rfl⟩), hba s])
  refine ⟨AlgebraicClosure K₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, i₀, i₁, pointSubmodule,
    t, hxh, hxo, pointSubmodule_4, pointSubmodule_5, hTInclusion, ?_, hviImpl, fun l => ⟨hva _ (hQQ l), hva _ (hba l)⟩, hyi⟩
  simp only [Fintype.card_sum, Fintype.card_coe] at hcard
  omega

end Corollaries.LogCotangent.GConditionCondition
