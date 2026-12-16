module
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.Const

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArithmeticCondition_23
open MvPolynomial

private theorem valueEqZero_1261 {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous ρ) {ω : LogForms ρ} (G : ω.GroupLaw)
    (hspImpl : ω.ValuationIdentityElimCondition) {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
    [IsScalarTower k E K] {p : ℕ} (lam : Fin p → Fin ω.g → E) {finiteIndexInProof_14 : Fin (r + 1)} {x : Fin (r + 1) → K}
    {finiteIndexInProof_20 : Fin (r + 1)} {η : Fin (r + 1) → AlgebraicClosure K} (hη : ω.AevalCondition finiteIndexInProof_20 η)
    (derivationAlgebraicClosure : ∀ D : Derivation E (AlgebraicClosure K) (AlgebraicClosure K),
      (∀ i, ∑ a, lam i a • ω.value a finiteIndexInProof_20 η D =
        ∑ a, lam i a • ω.value a finiteIndexInProof_14 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D) ∧
      ((∀ i, ∑ a, lam i a • ω.value a finiteIndexInProof_14 (fun l => algebraMap K (AlgebraicClosure K) (x l)) D = 0) →
        ∀ l, D (η l) = 0)) :
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → K) (Q : G.Point K), 0 < n ∧ ω.AevalCondition o' y ∧ Q.SrcCompatAevalIffTgtData y ∧
      (∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.value a o' y D = n • ∑ a, lam i a • ω.value a finiteIndexInProof_14 x D) ∧
      ∀ D : Derivation E K K, (∀ i, ∑ a, lam i a • ω.value a finiteIndexInProof_14 x D = 0) → ∀ l, D (y l) = 0 := by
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
    have e := CorollariesLogCotangentCondition_6.aevalIdentity_21 (IsScalarTower.toAlgHom k K₁ L) η₁ (ρ i)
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
  have hconj := fun σ D => CorollariesLogCotangentCondition_6.lamValue ω lam derivationAlgebraicClosure (τ σ) (hFixingSubgroupMembership σ) D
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
  refine ⟨Fintype.card (K₁ →ₐ[K] L), o', adjoinRootRoot, Q, Fintype.card_pos, hIsIntegralIdentity, complexInProof_11, fun D i => ?_, fun D hD l => ?_⟩
  · obtain ⟨idealInProof_7, hDL⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (E := E) (C := K) (K := L) D
    apply (algebraMap K L).injective
    rw [CorollariesLogCotangentCondition_6.algebraMapEqLam_2 ω lam o' adjoinRootRoot D idealInProof_7 hDL i, hsum idealInProof_7 i, map_nsmul,
      CorollariesLogCotangentCondition_6.algebraMapEqLam_2 ω lam finiteIndexInProof_14 x D idealInProof_7 hDL i]
  · obtain ⟨idealInProof_7, hDL⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (E := E) (C := K) (K := L) D
    have hvx : ∀ i, ∑ a, lam i a • ω.value a finiteIndexInProof_14 (fun l => algebraMap K L (x l)) idealInProof_7 = 0 := fun i => by
      rw [← CorollariesLogCotangentCondition_6.algebraMapEqLam_2 ω lam finiteIndexInProof_14 x D idealInProof_7 hDL i, hD i, map_zero]
    have hvalImpl : ∀ a, ω.value a o' adjoinRootRoot D = 0 := fun a => by
      apply (algebraMap K L).injective
      rw [map_zero, ← CharZeroMvPolynomialCondition_6.valueEqEval ω a o' adjoinRootRoot D idealInProof_7 hDL, hform idealInProof_7 a]
      refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun l _ => ?_
      rw [(hconj σ idealInProof_7).2 hvx l, mul_zero]
    exact hspImpl K o' adjoinRootRoot hIsIntegralIdentity (D.restrictScalars k) hvalImpl l

variable (S : UltrafilterTendstoTendstoCharZero)

private theorem aevalIdentity_111 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (D : Derivation S.E L L) {P : S.G.Point L} {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → L} (h : P.SrcCompatAevalIffTgtData x)
    (ho : S.ω.AevalCondition o x) (a : Fin S.ω.g) : S.homogeneousRestrictScalars D P a = S.ω.value a o x D :=
  S.G.evalIdentity_11 S.homogeneous a _ h ho

variable {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

theorem cardEqValue (SL : LieSubNormalizerClsData) (Y : S.G.Point K) (hY : S.GeneratesInProof Y) (ecInProof_3 : S.StepSubmoduleSystemCondition Y Y) (Z : S.G.Point K₀)
    (hZImpl : S.GeneratesInProof Z) :
    ∃ (n : ℕ) (Ψ : S.G.Point K₀), n ≠ 0 ∧ S.StepSubmoduleSystemCondition Y (Ψ - n • Z) ∧
      ∃ (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → K₀), Ψ.SrcCompatAevalIffTgtData y ∧ y b = 1 ∧
        ∀ D : Derivation S.E K₀ K₀, LamAlgebraMapCondition S Y D Z → ∀ l, D (y l) = 0 := by
  classical
  obtain ⟨m, p, e, lam, -, hspanImpl, hkerImpl⟩ := S.lamIffSubmodule Y
  have hLamIffSubmodule : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, lam i a * t a = 0) ↔ t ∈ Submodule.span S.E (Set.range e) := by
    intro t
    have h := hkerImpl S.E t
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h
    exact h
  have hcvImpl : ∀ v : Fin S.ω.g → S.E, (∃ D, S.homogeneousRestrictScalars D Y = fun a => algebraMap S.E K (v a)) →
      ∀ i, ∑ a, lam i a * v a = 0 := fun v hvImpl => (hLamIffSubmodule v).2 ((hspanImpl v).1 hvImpl)
  obtain ⟨isOpenInProof_35, β, hβ, hLamIdentity_24⟩ := LogForms.Point.existsPointSmul S.homogeneous (Y : S.ω.Point K)
  obtain ⟨o, ξ, hξ, mvPowerSeries_47, hadj⟩ := hZImpl
  obtain ⟨q, hq, hslImpl⟩ := SL S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.E K K₀ m p e lam
    (fun t ht => (hLamIffSubmodule t).1 ht) isOpenInProof_35 β hβ
    (fun D i => by
      have h := ecInProof_3 (lam i) (fun v hvImpl => hcvImpl v hvImpl i) D
      simpa only [aevalIdentity_111 S D hLamIdentity_24 hβ] using h)
    (fun j => by
      obtain ⟨D, hD⟩ := (hspanImpl (e j)).2 (Submodule.subset_span ⟨j, rfl⟩)
      exact ⟨D, fun a => (aevalIdentity_111 S D hLamIdentity_24 hβ a).symm.trans (congrFun hD a)⟩)
    o ξ hξ hadj
  have logHeightLeFinrank : ∀ q' : MvPolynomial (Fin (S.r + 1)) S.E,
      aeval (fun l => algebraMap K₀ (AlgebraicClosure K₀) (ξ l)) q' =
        algebraMap K₀ (AlgebraicClosure K₀) (aeval ξ q') := fun q' =>
    CorollariesLogCotangentCondition_6.aevalIdentity_21 (IsScalarTower.toAlgHom S.E K₀ (AlgebraicClosure K₀)) ξ q'
  obtain ⟨finiteIndexInProof_20, η, hη, -, derivationAlgebraicClosure⟩ := hslImpl (AlgebraicClosure K₀) (fun l => algebraMap K₀ _ (ξ l))
    (fun q' h => by rw [logHeightLeFinrank, h, map_zero]) (by rw [logHeightLeFinrank]; exact (map_ne_zero _).2 hq)
  obtain ⟨n, o', y, Q, hn, hy, complexInProof_11, hsum, hkill⟩ := valueEqZero_1261 S.homogeneous S.G S.spanning lam hη derivationAlgebraicClosure
  refine ⟨n, Q, hn.ne', fun mvPolynomialInProof_1020 expInProof_154 D => ?_, o', y, complexInProof_11, hy.2.1, fun D hD l => hkill D (fun i => ?_) l⟩
  · have hw : ∀ a, S.homogeneousRestrictScalars D (Q - n • Z) a = S.ω.value a o' y D - n • S.ω.value a o ξ D := fun a => by
      show S.G.natDegreeIdentity S.homogeneous a _ (Q - n • Z) = _
      rw [map_sub, map_nsmul]
      exact congrArg₂ (· - ·) (aevalIdentity_111 S D complexInProof_11 hy a) (congrArg _ (aevalIdentity_111 S D mvPowerSeries_47 hξ a))
    have hLamIdentity_53 : ∀ i, ∑ a, lam i a • S.homogeneousRestrictScalars D (Q - n • Z) a = 0 := fun i => by
      rw [Finset.sum_congr rfl fun a _ => by rw [hw a, smul_sub, smul_comm (lam i a) n], Finset.sum_sub_distrib,
        ← Finset.smul_sum, hsum D i, sub_self]
    have hLam_7 := (hkerImpl K₀ _).1 hLamIdentity_53
    generalize S.homogeneousRestrictScalars D (Q - n • Z) = w₀ at hLam_7 ⊢
    induction hLam_7 using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      have h := expInProof_154 (e j) ((hspanImpl (e j)).2 (Submodule.subset_span ⟨j, rfl⟩))
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
    | zero => simp
    | add w w' _ _ h h' => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, h, h', add_zero]
    | smul c w _ h => simp only [Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum, h, smul_zero]
  · have h := hD (lam i) (fun v hvImpl => hcvImpl v hvImpl i)
    simpa only [aevalIdentity_111 S D mvPowerSeries_47 hξ] using h

end Corollaries.LogCotangent.ArithmeticCondition_23
