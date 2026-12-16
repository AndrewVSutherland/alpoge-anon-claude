import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace RankEqOfEquivEquivRestrTheory

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

private def commInjective (φ : CommAlgebraMapNeTopData k F F') : CommAlgebraMapNeTopData k F' F where
  σ := φ.σ.symm
  τ := φ.τ.symm
  comm c := by
    apply φ.σ.injective
    rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]

private def RestrCarrier (_φ : CommAlgebraMapNeTopData k F F') : Type := Ω[F'⁄k]

noncomputable local instance (φ : CommAlgebraMapNeTopData k F F') : AddCommGroup (RestrCarrier φ) :=
  inferInstanceAs (AddCommGroup Ω[F'⁄k])

noncomputable local instance (φ : CommAlgebraMapNeTopData k F F') : Module F (RestrCarrier φ) :=
  Module.compHom Ω[F'⁄k] φ.σ.toRingHom

noncomputable local instance (φ : CommAlgebraMapNeTopData k F F') : Module k (RestrCarrier φ) :=
  Module.compHom Ω[F'⁄k] φ.τ.toRingHom

local instance (φ : CommAlgebraMapNeTopData k F F') : IsScalarTower k F (RestrCarrier φ) where
  smul_assoc c a := by
    show ∀ m : Ω[F'⁄k], φ.σ (c • a) • m = φ.τ c • (φ.σ a • m)
    intro m
    rw [Algebra.smul_def, map_mul, φ.comm, mul_smul, algebraMap_smul]

private noncomputable def derivationInProof_96 (φ : CommAlgebraMapNeTopData k F F') : Derivation k F (RestrCarrier φ) where
  toFun a := (KaehlerDifferential.D k F' (φ.σ a) : Ω[F'⁄k])
  map_add' a b := by
    show (KaehlerDifferential.D k F' (φ.σ (a + b)) : Ω[F'⁄k]) =
      KaehlerDifferential.D k F' (φ.σ a) + KaehlerDifferential.D k F' (φ.σ b)
    rw [map_add, map_add]
  map_smul' c a := by
    show (KaehlerDifferential.D k F' (φ.σ (c • a)) : Ω[F'⁄k]) =
      φ.τ c • KaehlerDifferential.D k F' (φ.σ a)
    rw [Algebra.smul_def, map_mul, φ.comm, ← Algebra.smul_def, Derivation.map_smul]
  map_one_eq_zero' := by
    show (KaehlerDifferential.D k F' (φ.σ 1) : Ω[F'⁄k]) = 0
    rw [map_one, Derivation.map_one_eq_zero]
  leibniz' a b := by
    show (KaehlerDifferential.D k F' (φ.σ (a * b)) : Ω[F'⁄k]) =
      φ.σ a • KaehlerDifferential.D k F' (φ.σ b) + φ.σ b • KaehlerDifferential.D k F' (φ.σ a)
    rw [map_mul, Derivation.leibniz]

private noncomputable def derivationLiftKaehlerDifferential (φ : CommAlgebraMapNeTopData k F F') (ω : Ω[F⁄k]) : Ω[F'⁄k] :=
  (derivationInProof_96 φ).liftKaehlerDifferential ω

private theorem kaehlerDifferentialIdentity_20 (φ : CommAlgebraMapNeTopData k F F') (s : F) :
    derivationLiftKaehlerDifferential φ (KaehlerDifferential.D k F s) = KaehlerDifferential.D k F' (φ.σ s) :=
  (derivationInProof_96 φ).liftKaehlerDifferential_comp_D s

private theorem valueEqZero_1260 (φ : CommAlgebraMapNeTopData k F F') : derivationLiftKaehlerDifferential φ 0 = 0 :=
  map_zero (derivationInProof_96 φ).liftKaehlerDifferential

private theorem addIdentity_861 (φ : CommAlgebraMapNeTopData k F F') (ω η : Ω[F⁄k]) :
    derivationLiftKaehlerDifferential φ (ω + η) = derivationLiftKaehlerDifferential φ ω + derivationLiftKaehlerDifferential φ η :=
  map_add (derivationInProof_96 φ).liftKaehlerDifferential ω η

private theorem derivationLiftKaehlerDifferentialEq (φ : CommAlgebraMapNeTopData k F F') (a : F) (ω : Ω[F⁄k]) :
    derivationLiftKaehlerDifferential φ (a • ω) = φ.σ a • derivationLiftKaehlerDifferential φ ω :=
  (derivationInProof_96 φ).liftKaehlerDifferential.map_smul a ω

private theorem algebraMapSmulCommEq (φ : CommAlgebraMapNeTopData k F F') (c : k) (ω : Ω[F⁄k]) :
    derivationLiftKaehlerDifferential φ (c • ω) = φ.τ c • derivationLiftKaehlerDifferential φ ω := by
  rw [← algebraMap_smul F c ω, derivationLiftKaehlerDifferentialEq, φ.comm, algebraMap_smul]

private theorem submoduleSpanEq_2 (φ : CommAlgebraMapNeTopData k F F') (ψ : CommAlgebraMapNeTopData k F' F)
    (h : ∀ a, ψ.σ (φ.σ a) = a) (ω : Ω[F⁄k]) : derivationLiftKaehlerDifferential ψ (derivationLiftKaehlerDifferential φ ω) = ω := by
  have hω : ω ∈ Submodule.span F (Set.range (KaehlerDifferential.D k F)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [kaehlerDifferentialIdentity_20, kaehlerDifferentialIdentity_20, h]
  | zero => rw [valueEqZero_1260, valueEqZero_1260]
  | add x y _ _ hx hy => rw [addIdentity_861, addIdentity_861, hx, hy]
  | smul a x _ hx => rw [derivationLiftKaehlerDifferentialEq, derivationLiftKaehlerDifferentialEq, h, hx]

private def subalgebraInProof_52 (k F : Type) [Field k] [Field F] [Algebra k F] : Set (Ω[F⁄k]) :=
  {ω | ∀ P : PlaceImpl k F, ω ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s}}

private theorem subalgebraMembership_28 (φ : CommAlgebraMapNeTopData k F F') {ω : Ω[F⁄k]}
    (hω : ω ∈ subalgebraInProof_52 k F) : derivationLiftKaehlerDifferential φ ω ∈ subalgebraInProof_52 k F' := by
  intro P'
  have hR : ∀ r : F, r ∈ (P'.injectiveIdentity_2 (commInjective φ)).R → φ.σ r ∈ P'.R := by
    intro r hr
    rw [PlaceImpl.injectiveIdentity_2, ValuationSubring.mem_comap] at hr
    simpa [commInjective] using hr
  refine AddSubmonoid.closure_induction (motive := fun x _ => derivationLiftKaehlerDifferential φ x ∈ AddSubmonoid.closure
      {η | ∃ r ∈ P'.R, ∃ s ∈ P'.R, η = r • KaehlerDifferential.D k F' s}) ?_ ?_ ?_
    (hω (P'.injectiveIdentity_2 (commInjective φ)))
  · rintro x ⟨r, hr, s, hs, rfl⟩
    rw [derivationLiftKaehlerDifferentialEq, kaehlerDifferentialIdentity_20]
    exact AddSubmonoid.subset_closure ⟨φ.σ r, hR r hr, φ.σ s, hR s hs, rfl⟩
  · rw [valueEqZero_1260]
    exact zero_mem _
  · intro x y _ _ hx hy
    rw [addIdentity_861]
    exact add_mem hx hy

private theorem submoduleSpanInductionMem_5 (φ : CommAlgebraMapNeTopData k F F') {ω : Ω[F⁄k]}
    (hω : ω ∈ submoduleInProof_239 k F) : derivationLiftKaehlerDifferential φ ω ∈ submoduleInProof_239 k F' := by
  induction hω using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (subalgebraMembership_28 φ hx)
  | zero => rw [valueEqZero_1260]; exact zero_mem _
  | add x y _ _ hx hy => rw [addIdentity_861]; exact add_mem hx hy
  | smul c x _ hx => rw [algebraMapSmulCommEq]; exact Submodule.smul_mem _ _ hx

private noncomputable def toFunInvFun_25 (φ : CommAlgebraMapNeTopData k F F') : submoduleInProof_239 k F ≃+ submoduleInProof_239 k F' where
  toFun ω := ⟨derivationLiftKaehlerDifferential φ ω, submoduleSpanInductionMem_5 φ ω.2⟩
  invFun η := ⟨derivationLiftKaehlerDifferential (commInjective φ) η, submoduleSpanInductionMem_5 (commInjective φ) η.2⟩
  left_inv ω := Subtype.ext (submoduleSpanEq_2 φ (commInjective φ) φ.σ.symm_apply_apply ω)
  right_inv η := Subtype.ext (submoduleSpanEq_2 (commInjective φ) φ φ.σ.apply_symm_apply η)
  map_add' ω η := Subtype.ext (addIdentity_861 φ ω η)

private theorem genusIdentity (φ : CommAlgebraMapNeTopData k F F') : genusImpl k F' = genusImpl k F := by
  unfold genusImpl
  rw [Module.finrank, Module.finrank,
    rank_eq_of_equiv_equiv φ.τ (toFunInvFun_25 φ) φ.τ.bijective fun c ω => Subtype.ext
      (algebraMapSmulCommEq φ c ω)]

private theorem algebraMapMemIntermediateField (φ : CommAlgebraMapNeTopData k F F') (x : F) {a : F}
    (ha : a ∈ IntermediateField.adjoin k {x}) :
    φ.σ a ∈ IntermediateField.adjoin k {φ.σ x} := by
  let L : IntermediateField k F :=
    ((IntermediateField.adjoin k {φ.σ x}).toSubfield.comap φ.σ.toRingHom).toIntermediateField
      fun c => by
        show φ.σ (algebraMap k F c) ∈ IntermediateField.adjoin k {φ.σ x}
        rw [φ.comm]
        exact IntermediateField.algebraMap_mem _ _
  have hle : IntermediateField.adjoin k {x} ≤ L := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin k {φ.σ x} (Set.mem_singleton _)
  exact hle ha

private theorem transcendentalInProof_17 (φ : CommAlgebraMapNeTopData k F F') {x : F} (hx : Transcendental k x) :
    Transcendental k (φ.σ x) := by
  rintro ⟨p, hp, hpx⟩
  apply hx
  refine ⟨p.map φ.τ.symm.toRingHom, (Polynomial.map_ne_zero_iff φ.τ.symm.injective).mpr hp, ?_⟩
  apply φ.σ.injective
  have hcomp : φ.σ.toRingHom.comp ((algebraMap k F).comp φ.τ.symm.toRingHom) = algebraMap k F' := by
    ext c
    simp [φ.comm]
  change φ.σ.toRingHom (Polynomial.aeval x (p.map φ.τ.symm.toRingHom)) = φ.σ 0
  rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, hcomp,
    ← Polynomial.aeval_def]
  exact hpx

private theorem transcendentalHback [hF : IrreducibleSubmoduleCondition k F] (φ : CommAlgebraMapNeTopData k F F') : IrreducibleSubmoduleCondition k F' := by
  obtain ⟨x, hx, hfin⟩ := hF.heightOneSpectrumEqAsIdeal
  refine ⟨hF.isAlgClosedInProof, hF.charZeroInProof, φ.σ x, transcendentalInProof_17 φ hx, ?_⟩
  have hback : ∀ b ∈ IntermediateField.adjoin k {φ.σ x},
      φ.σ.symm b ∈ IntermediateField.adjoin k {x} := fun b hb => by
    have := algebraMapMemIntermediateField (commInjective φ) (φ.σ x) hb
    simpa [commInjective] using this
  let restr : IntermediateField.adjoin k {x} →+* IntermediateField.adjoin k {φ.σ x} :=
    φ.σ.toRingHom.restrict _ _ fun a ha => algebraMapMemIntermediateField φ x ha
  have hbij : Function.Bijective restr := by
    refine ⟨fun a b hab => Subtype.ext (φ.σ.injective (congrArg Subtype.val hab)), fun b => ?_⟩
    exact ⟨⟨φ.σ.symm b, hback b b.2⟩, Subtype.ext (φ.σ.apply_symm_apply b)⟩
  have hrank := rank_eq_of_equiv_equiv restr φ.σ.toAddEquiv hbij fun a m => by
    show φ.σ ((a : F) * m) = φ.σ (a : F) * φ.σ m
    exact map_mul φ.σ (a : F) m
  have hlt : Module.rank (IntermediateField.adjoin k {x}) F < Cardinal.aleph0 :=
    Module.rank_lt_aleph0_iff.mpr hfin
  rw [hrank] at hlt
  exact Module.rank_lt_aleph0_iff.mp hlt

end RankEqOfEquivEquivRestrTheory

theorem transcendentalHbackGenusIdentity : GenusConditionCondition_14 := by
  intro _ _ k F F' _ _ _ _ _ _ φ
  exact ⟨RankEqOfEquivEquivRestrTheory.transcendentalHback φ, RankEqOfEquivEquivRestrTheory.genusIdentity φ⟩

end Arithmetic.FunctionFieldCurves
