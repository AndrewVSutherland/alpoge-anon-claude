module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.IntegralAt
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Trace
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ComapEqO

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_6
open Module MvPolynomial

def derivationInProof_32 {E L : Type} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (D : Derivation E L L) :
    Derivation E L L where
  toFun x := τ.symm (D (τ x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply]
    rw [D.map_smul, map_smul]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show τ.symm (D (τ (x * y))) = x * τ.symm (D (τ y)) + y * τ.symm (D (τ x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]

theorem derivationIdentity_25 {E L : Type} [Field E] [Field L] [Algebra E L] (τ : L ≃ₐ[E] L) (D : Derivation E L L)
    (x : L) : derivationInProof_32 τ D x = τ.symm (D (τ x)) := rfl

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem aevalIdentity_21 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem lamIdentity_64 (ω : LogForms ρ) {E L : Type} [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] {p : ℕ} (lam : Fin p → Fin ω.g → E) (τ : L ≃ₐ[E] L) (D : Derivation E L L)
    (o : Fin (r + 1)) (z : Fin (r + 1) → L) (i : Fin p) :
    ∑ a, lam i a • ω.value a o (fun l => τ (z l)) D = τ (∑ a, lam i a • ω.value a o z (derivationInProof_32 τ D)) := by
  simp only [map_sum, map_smul, LogForms.value, map_mul, derivationIdentity_25, AlgEquiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg (· * D (τ (z l))) (aevalIdentity_21 ((τ : L →ₐ[E] L).restrictScalars k) z (ω.c a o l))

theorem lamValue (ω : LogForms ρ) {E K L : Type} [Field E] [Field K] [Field L] [Algebra k E] [Algebra k L]
    [Algebra E L] [Algebra K L] [IsScalarTower k E L] {p : ℕ} (lam : Fin p → Fin ω.g → E) {finiteIndexInProof_14 o' : Fin (r + 1)}
    {x : Fin (r + 1) → K} {η : Fin (r + 1) → L}
    (hη : ∀ D : Derivation E L L, (∀ i, ∑ a, lam i a • ω.value a o' η D =
        ∑ a, lam i a • ω.value a finiteIndexInProof_14 (fun l => algebraMap K L (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value a finiteIndexInProof_14 (fun l => algebraMap K L (x l)) D = 0) → ∀ l, D (η l) = 0))
    (τ : L ≃ₐ[E] L) (hτ : ∀ z, τ (algebraMap K L z) = algebraMap K L z) (D : Derivation E L L) :
    (∀ i, ∑ a, lam i a • ω.value a o' (fun l => τ (η l)) D =
        ∑ a, lam i a • ω.value a finiteIndexInProof_14 (fun l => algebraMap K L (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value a finiteIndexInProof_14 (fun l => algebraMap K L (x l)) D = 0) → ∀ l, D (τ (η l)) = 0) := by
  have hx : ∀ i, ∑ a, lam i a • ω.value a finiteIndexInProof_14 (fun l => algebraMap K L (x l)) D =
      τ (∑ a, lam i a • ω.value a finiteIndexInProof_14 (fun l => algebraMap K L (x l)) (derivationInProof_32 τ D)) := fun i => by
    have := lamIdentity_64 ω lam τ D finiteIndexInProof_14 (fun l => algebraMap K L (x l)) i
    simp only [hτ] at this
    exact this
  obtain ⟨h1, h2⟩ := hη (derivationInProof_32 τ D)
  refine ⟨fun i => ?_, fun h l => ?_⟩
  · rw [lamIdentity_64 ω lam τ D o' η i, h1 i, hx i]
  · have h0 : ∀ i, ∑ a, lam i a • ω.value a finiteIndexInProof_14 (fun l => algebraMap K L (x l)) (derivationInProof_32 τ D) = 0 := fun i => by
      have := hx i
      rw [h i] at this
      exact (map_eq_zero_iff _ τ.injective).1 this.symm
    have := h2 h0 l
    rw [derivationIdentity_25, map_eq_zero_iff _ τ.symm.injective] at this
    exact this

theorem algebraMapEqLam_2 (ω : LogForms ρ) {E K L : Type} [Field E] [Field K] [Field L] [Algebra k K]
    [Algebra k L] [Algebra E K] [Algebra E L] [Algebra K L] [IsScalarTower k K L] [IsScalarTower E K L] {p : ℕ}
    (lam : Fin p → Fin ω.g → E) (o : Fin (r + 1)) (z : Fin (r + 1) → K) (D : K → K) (D' : L → L)
    (h : ∀ f, D' (algebraMap K L f) = algebraMap K L (D f)) (i : Fin p) :
    algebraMap K L (∑ a, lam i a • ω.value a o z D) = ∑ a, lam i a • ω.value a o (fun l => algebraMap K L (z l)) D' := by
  simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E K L,
    CharZeroMvPolynomialCondition_6.valueEqEval ω _ o z D D' h]

theorem integralAtGtAlgebraMap [CharZero k] (hρ : Homogeneous ρ) {ω : LogForms ρ} (G : ω.GroupLaw)
    (hspImpl : ω.ValuationIdentityElimCondition) (hIS : MvPolynomialHomogeneousCondition)
    {E C K : Type} [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    [IsScalarTower k C K]
    (hC : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin ω.g → E) {finiteIndexInProof_14 : Fin (r + 1)} {x : Fin (r + 1) → K}
    (hxv : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value a finiteIndexInProof_14 x v = 0) (c : K)
    {finiteIndexInProof_20 : Fin (r + 1)} {η : Fin (r + 1) → AlgebraicClosure K} (hη : ω.AevalCondition finiteIndexInProof_20 η)
    (valuationSubringAlgebraicClosure : ∀ O : ValuationSubring (AlgebraicClosure K), (∀ c, algebraMap E (AlgebraicClosure K) c ∈ O) →
      (∀ l, algebraMap K (AlgebraicClosure K) (x l) ∈ O) → (algebraMap K (AlgebraicClosure K) c)⁻¹ ∈ O →
        ∀ l, η l ∈ O)
    (derivationAlgebraicClosure : ∀ D : Derivation E (AlgebraicClosure K) (AlgebraicClosure K),
      (∀ i, ∑ a, lam i a • ω.value a finiteIndexInProof_20 η D =
        ∑ a, lam i a • ω.value a finiteIndexInProof_14 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value a finiteIndexInProof_14 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D = 0) →
        ∀ l, D (η l) = 0)) :
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < n ∧ ω.AevalCondition o' y ∧
      (∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.value a o' y D') = n • ∑ a, lam i a • ω.value a finiteIndexInProof_14 x D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, x l ∈ O) → c⁻¹ ∈ O →
        IntegralAtImpl ω.Λ O fun l => algebraMap C K (y l) := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let L := AlgebraicClosure K
  let K₁ := IntermediateField.adjoin K (Set.range η)
  haveI : FiniteDimensional K K₁ :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  haveI : IsScalarTower k K₁ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let η₁ : Fin (r + 1) → K₁ := fun l => ⟨η l, IntermediateField.subset_adjoin K _ ⟨l, rfl⟩⟩
  have hη₁ : ω.AevalCondition finiteIndexInProof_20 η₁ := by
    refine ⟨hη.1, Subtype.ext (by rw [IntermediateField.coe_one]; exact hη.2.1), fun i => ?_⟩
    have e := aevalIdentity_21 (IsScalarTower.toAlgHom k K₁ L) η₁ (ρ i)
    exact (map_eq_zero_iff (algebraMap K₁ L) (algebraMap K₁ L).injective).1 (e.symm.trans (hη.2.2 i))
  obtain ⟨P₁, hP₁⟩ := LogForms.Point.existsPoint (ω := ω) hρ hη₁.2.2
    ⟨finiteIndexInProof_20, hη₁.1, by rw [hη₁.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := CharZeroMvPolynomialCondition_6.toAlgHomEqAlgebraicClosure hρ G (C := K) (P₁ : G.Point K₁)
  obtain ⟨o', adjoinRootRoot, hIsIntegralIdentity, complexInProof_11⟩ := LogForms.Point.existsPointSmul hρ (Q : ω.Point K)
  haveI : Nonempty (K₁ →ₐ[K] L) := ⟨IsAlgClosed.lift⟩
  have hτ : ∀ σ : K₁ →ₐ[K] L, ∃ τ : L ≃ₐ[E] L, (∀ z : K, τ (algebraMap K L z) = algebraMap K L z) ∧
      ∀ l, σ (η₁ l) = τ (η l) := by
    intro σ
    let τ : L ≃ₐ[K] L := AlgEquiv.ofBijective (σ.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
    refine ⟨τ.restrictScalars E, fun z => τ.commutes z, fun l => ?_⟩
    have := σ.liftNormal_commutes L (η₁ l)
    rw [Algebra.algebraMap_self, RingHom.id_apply] at this
    exact this.symm
  choose τ hFixingSubgroupMembership lamInProof_123 using hτ
  have hconj := fun σ D => lamValue ω lam derivationAlgebraicClosure (τ σ) (hFixingSubgroupMembership σ) D
  have hOneNeZeroIdentity : ∀ σ : K₁ →ₐ[K] L, (G.map hρ (σ.restrictScalars k) P₁).SrcCompatAevalIffTgtData fun l => τ σ (η l) := fun σ => by
    have h := G.pointGtHIdentityGt hρ (σ.restrictScalars k) hP₁
    have e : (fun l => (σ.restrictScalars k) (η₁ l)) = fun l => τ σ (η l) := funext fun l => lamInProof_123 σ l
    rwa [e] at h
  have hchart : ∀ σ : K₁ →ₐ[K] L, ω.AevalCondition finiteIndexInProof_20 fun l => τ σ (η l) := fun σ =>
    CharZeroMvPolynomialCondition_6.mapOneMapZeroGt (((τ σ : L ≃ₐ[E] L) : L →ₐ[E] L).restrictScalars k) hη
  have hform : ∀ (idealInProof_7 : Derivation E L L) a, ω.value a o' (fun l => algebraMap K L (adjoinRootRoot l)) idealInProof_7 =
      ∑ σ : K₁ →ₐ[K] L, ω.value a finiteIndexInProof_20 (fun l => τ σ (η l)) idealInProof_7 := by
    intro idealInProof_7 a
    have h1 := G.evalIdentity_11 hρ a (idealInProof_7.restrictScalars k) (G.pointGtHIdentityGt hρ (IsScalarTower.toAlgHom k K L) complexInProof_11)
      (CharZeroMvPolynomialCondition_6.mapOneMapZeroGt _ hIsIntegralIdentity)
    rw [hQ, map_sum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun σ _ => ?_)
    exact G.evalIdentity_11 hρ a (idealInProof_7.restrictScalars k) (hOneNeZeroIdentity σ) (hchart σ)
  have hsum : ∀ (idealInProof_7 : Derivation E L L) i, ∑ a, lam i a • ω.value a o' (fun l => algebraMap K L (adjoinRootRoot l)) idealInProof_7 =
      Fintype.card (K₁ →ₐ[K] L) • ∑ a, lam i a • ω.value a finiteIndexInProof_14 (fun l => algebraMap K L (x l)) idealInProof_7 := by
    intro idealInProof_7 i
    calc _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.value a finiteIndexInProof_20 (fun l => τ σ (η l)) idealInProof_7 := by
          simp only [hform, Finset.smul_sum]; exact Finset.sum_comm
      _ = ∑ σ : K₁ →ₐ[K] L, ∑ a, lam i a • ω.value a finiteIndexInProof_14 (fun l => algebraMap K L (x l)) idealInProof_7 :=
          Finset.sum_congr rfl fun σ _ => (hconj σ idealInProof_7).1 i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ]
  have hyCImpl : ∀ l, adjoinRootRoot l ∈ (algebraMap C K).range := by
    intro l
    refine hC _ fun v => ?_
    obtain ⟨matrixInProof_152, algebraMapInProof_161⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (E := E) (C := K) (K := L) (v.restrictScalars E)
    have hvx : ∀ i, ∑ a, lam i a • ω.value a finiteIndexInProof_14 (fun l => algebraMap K L (x l)) matrixInProof_152 = 0 := fun i => by
      rw [← algebraMapEqLam_2 ω lam finiteIndexInProof_14 x v matrixInProof_152 algebraMapInProof_161 i, hxv v i, map_zero]
    have hvalImpl : ∀ a, ω.value a o' adjoinRootRoot v = 0 := fun a => by
      apply (algebraMap K L).injective
      rw [map_zero, ← CharZeroMvPolynomialCondition_6.valueEqEval ω a o' adjoinRootRoot v matrixInProof_152 algebraMapInProof_161, hform matrixInProof_152 a]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun l _ => ?_
      rw [(hconj σ matrixInProof_152).2 hvx l, mul_zero]
    exact hspImpl K o' adjoinRootRoot hIsIntegralIdentity (v.restrictScalars k) hvalImpl l
  choose y hy using hyCImpl
  have hyyImpl : (fun l => algebraMap C K (y l)) = adjoinRootRoot := funext hy
  refine ⟨Fintype.card (K₁ →ₐ[K] L), o', y, Fintype.card_pos, ⟨hIsIntegralIdentity.1, ?_, fun i => ?_⟩, ?_, ?_⟩
  · exact (algebraMap C K).injective (by rw [map_one, hy]; exact hIsIntegralIdentity.2.1)
  · have e := aevalIdentity_21 (IsScalarTower.toAlgHom k C K) y (ρ i)
    refine (map_eq_zero_iff (algebraMap C K) (algebraMap C K).injective).1 (e.symm.trans ?_)
    exact (congrArg (fun z => aeval z (ρ i)) hyyImpl).trans (hIsIntegralIdentity.2.2 i)
  · intro D D' hDD' i
    obtain ⟨idealInProof_7, hDL⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (E := E) (C := K) (K := L) D
    apply (algebraMap K L).injective
    have e1 : algebraMap C K (∑ a, lam i a • ω.value a o' y D') =
        ∑ a, lam i a • ω.value a o' (fun l => algebraMap C K (y l)) D :=
      algebraMapEqLam_2 ω lam o' y D' D hDD' i
    rw [e1, hyyImpl, algebraMapEqLam_2 ω lam o' adjoinRootRoot D idealInProof_7 hDL i, hsum idealInProof_7 i, map_nsmul,
      algebraMapEqLam_2 ω lam finiteIndexInProof_14 x D idealInProof_7 hDL i]
  · intro O hE hxO hc
    obtain ⟨O', hO'⟩ := comapEqO (L := L) O
    have hmem : ∀ z : K, z ∈ O → algebraMap K L z ∈ O' := fun z hz => by
      rw [← hO'] at hz
      exact ValuationSubring.mem_comap.1 hz
    obtain ⟨T, hT⟩ := hIS k r ι ρ hρ ω G
    obtain ⟨H, hH⟩ := hT L O' fun t _ => by
      rw [IsScalarTower.algebraMap_apply k K L, IsScalarTower.algebraMap_apply k E K]
      exact hmem _ (hE _)
    have hRestrictScalarsEqBy_3 : ∀ σ : K₁ →ₐ[K] L, G.map hρ (σ.restrictScalars k) P₁ ∈ H := by
      intro σ
      refine (hH _ _ (hOneNeZeroIdentity σ)).2 ⟨finiteIndexInProof_20, hη.1, ?_, fun l => ?_⟩
      · rw [(hchart σ).2.1]; exact one_ne_zero
      · rw [(hchart σ).2.1, div_one]
        have := valuationSubringAlgebraicClosure (O'.comap ((τ σ : L →ₐ[E] L) : L →+* L)) (fun c => ?_) (fun l => ?_) ?_ l
        · exact ValuationSubring.mem_comap.1 this
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap E L c) ∈ O'
          rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply E K L]
          exact hmem _ (hE c)
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap K L (x l)) ∈ O'
          rw [hFixingSubgroupMembership]
          exact hmem _ (hxO l)
        · rw [ValuationSubring.mem_comap]
          change τ σ (algebraMap K L c)⁻¹ ∈ O'
          rw [map_inv₀, hFixingSubgroupMembership, ← map_inv₀]
          exact hmem _ hc
    have diteEqLeftOfEqTrue : G.map hρ (IsScalarTower.toAlgHom k K L) Q ∈ H := by
      rw [hQ]
      exact H.sum_mem fun σ _ => hRestrictScalarsEqBy_3 σ
    obtain ⟨b, hb, hb0Impl, hbl⟩ := (hH _ _ (G.pointGtHIdentityGt hρ _ complexInProof_11)).1 diteEqLeftOfEqTrue
    rw [hyyImpl]
    refine ⟨b, hb, fun h => hb0Impl (by simp [h]), fun l => ?_⟩
    have := hbl l
    rw [← hO', ValuationSubring.mem_comap, map_div₀]
    exact this

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_6
