module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionCondition
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem exceptionalInProof_18 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) {e : ℕ} {v : σ → A} (h : Exceptional e fun i => f (v i)) : Exceptional e v := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  rw [map_zero, ← hz]
  exact (CharZeroMvPolynomialCondition.aevalIdentity_21 f.toIntAlgHom v H).symm

theorem ncardEqAlgebraMap (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k} (hA : S.PointSupportMatrixCondition_2 g θ) :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.Point K₀) (finiteIndexInProof_14 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.AlgebraicIndependentAlgOfSize_2 g Z finiteIndexInProof_14 ζ T₀ ∧ S.supportMatrix Z = Set.univ ∧ IntermediateField.adjoin S.E (Set.range ζ) = ⊤ := by
  obtain ⟨-, -, K, _, _, _, _, Z, finiteIndexInProof_14, ζ, T₀, hZImpl, hloc⟩ := hA
  let K₀ := IntermediateField.adjoin S.E (Set.range ζ)
  let isOfFinOrderInProof_8 : Fin (S.r + 1) → K₀ := fun l => ⟨ζ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have hONonneg_3 : S.ω.AevalCondition finiteIndexInProof_14 isOfFinOrderInProof_8 := by
    refine ⟨hZImpl.1.1, Subtype.ext hZImpl.1.2.1, fun i => Subtype.val_injective ?_⟩
    have := CharZeroMvPolynomialCondition.aevalIdentity_21 (K₀.val.restrictScalars S.k) isOfFinOrderInProof_8 (S.ρ i)
    exact this.symm.trans (hZImpl.1.2.2 i)
  obtain ⟨Z₀, dependsOnInProof_13⟩ := LogForms.Point.existsPoint (ω := S.ω) S.homogeneous hONonneg_3.2.2
    ⟨finiteIndexInProof_14, hONonneg_3.1, by rw [hONonneg_3.2.1]; exact one_ne_zero⟩
  have hmapImpl : S.G.map S.homogeneous (K₀.val.restrictScalars S.k) Z₀ = Z :=
    LogForms.Point.SrcCompatAevalIffTgtData.ext (S.G.pointGtHIdentityGt S.homogeneous _ dependsOnInProof_13) hZImpl.2.1
  refine ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance, Z₀, finiteIndexInProof_14, isOfFinOrderInProof_8, T₀,
    ⟨hONonneg_3, dependsOnInProof_13, AlgebraicIndependent.of_comp K₀.val hZImpl.2.2.1, fun l => ?_⟩, ?_, ?_⟩
  · refine exceptionalInProof_18 K₀.val.toRingHom K₀.val.toRingHom.injective ?_
    have h := hZImpl.2.2.2 l
    unfold AlgOfSize at h
    convert h using 2 with o
    rcases o with _ | o <;> rfl
  · rw [← S.supportMatrixIdentity K₀.val Z₀, hmapImpl, hloc]
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl

theorem homogeneousIdentity_3 (S : UltrafilterTendstoTendstoCharZero) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.Point K₀} {finiteIndexInProof_14 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    (hζ : S.ω.AevalCondition finiteIndexInProof_14 ζ) (hZImpl : Z.SrcCompatAevalIffTgtData ζ) (hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤)
    (hZu : S.supportMatrix Z = Set.univ) (Ω : Type) [Field Ω] [Algebra K₀ Ω] [IsAlgClosure K₀ Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [IsScalarTower S.E K₀ Ω] [IsScalarTower S.k K₀ Ω]
    (c : S.G.Point S.E) :
    ∃ σ : Ω ≃ₐ[S.E] Ω, S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k)
        (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z) =
      S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) Z + S.const Ω c := by
  have hc : c ∈ S.addSubgroupPoint Z := (S.supportMatrixIff Z c).2 fun p _ => by rw [hZu]; exact Set.mem_univ _
  obtain ⟨τ, hτ⟩ := UltrafilterTendstoTendstoCharZero.GeneratesInProof.homogeneousEqConst S ⟨finiteIndexInProof_14, ζ, hζ, hZImpl, hgen⟩
  set t : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨c, hc⟩)
  have ht : S.G.map S.homogeneous ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ c := hτ _
  let e : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω (t : K₀ ≃+* K₀)
  have he : ∀ x : K₀, e (algebraMap K₀ Ω x) = algebraMap K₀ Ω (t x) := fun x =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω _ x
  let σ : Ω ≃ₐ[S.E] Ω := AlgEquiv.ofRingEquiv (f := e) fun a => by
    rw [IsScalarTower.algebraMap_apply S.E K₀ Ω, he, t.commutes]
  refine ⟨σ, ?_⟩
  have hcomp : ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k K₀ Ω) =
      (IsScalarTower.toAlgHom S.k K₀ Ω).comp ((t : K₀ →ₐ[S.E] K₀).restrictScalars S.k) :=
    AlgHom.ext fun x => he x
  have hconst : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k K₀ Ω) (S.const K₀ c) = S.const Ω c := by
    have e : (IsScalarTower.toAlgHom S.k K₀ Ω).comp (IsScalarTower.toAlgHom S.k S.E K₀) =
        IsScalarTower.toAlgHom S.k S.E Ω :=
      AlgHom.ext fun a => (IsScalarTower.algebraMap_apply S.E K₀ Ω a).symm
    unfold UltrafilterTendstoTendstoCharZero.const
    rw [S.G.hIdentity, e]
  rw [S.G.hIdentity, hcomp, ← S.G.hIdentity, ht, map_add, hconst]

end Corollaries.LogCotangent.PointConditionCondition
