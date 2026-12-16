import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

namespace schemeTower

theorem map_smul' {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F AlgebraicClosureCarrier]
    [Algebra K₀ K] [Algebra AlgebraicClosureCarrier K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F AlgebraicClosureCarrier K]
    (c : F) (x : K₀) : algebraMap K₀ K (c • x) = algebraMap F AlgebraicClosureCarrier c • algebraMap K₀ K x := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply F K₀ K,
    ← IsScalarTower.algebraMap_apply F AlgebraicClosureCarrier K]

theorem finrankIdentity_115 {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀]
    [Algebra F AlgebraicClosureCarrier] [Algebra K₀ K] [Algebra AlgebraicClosureCarrier K] [Algebra F K] [IsScalarTower F K₀ K]
    [IsScalarTower F AlgebraicClosureCarrier K]
    (hind : ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e →
      LinearIndependent AlgebraicClosureCarrier (algebraMap K₀ K ∘ e))
    (S : Submodule F K₀) :
    finrank AlgebraicClosureCarrier (Submodule.span AlgebraicClosureCarrier (algebraMap K₀ K '' (S : Set K₀))) = finrank F S := by
  by_cases hfin : FiniteDimensional F S
  · let b := Module.finBasis F S
    have hli : LinearIndependent F (S.subtype ∘ b) :=
      b.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
    have hQ := hind _ _ hli
    have heq : Submodule.span AlgebraicClosureCarrier (algebraMap K₀ K '' (S : Set K₀)) =
        Submodule.span AlgebraicClosureCarrier (Set.range (algebraMap K₀ K ∘ S.subtype ∘ b)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have hsum := b.sum_repr ⟨x, hx⟩
        have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : K₀) := by
          conv_lhs => rw [show x = ((⟨x, hx⟩ : S) : K₀) from rfl, ← hsum]
          simp only [Submodule.coe_sum, Submodule.coe_smul]
        rw [hx', map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · apply Submodule.span_mono
        rintro _ ⟨i, rfl⟩
        exact ⟨(b i : K₀), (b i).2, rfl⟩
    rw [heq, finrank_span_eq_card hQ, Fintype.card_fin]
  · rw [Module.finrank_of_not_finite hfin]
    by_contra hNeInProof
    set T := Submodule.span AlgebraicClosureCarrier (algebraMap K₀ K '' (S : Set K₀))
    have : FiniteDimensional AlgebraicClosureCarrier T := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hNeInProof)
    let B := Basis.ofVectorSpace F S
    have : Infinite (Basis.ofVectorSpaceIndex F S) := by
      by_contra hI
      rw [not_infinite_iff_finite] at hI
      exact hfin (Module.Finite.of_basis B)
    let m := finrank AlgebraicClosureCarrier T
    let emb : Fin (m + 1) → Basis.ofVectorSpaceIndex F S :=
      fun i => Infinite.natEmbedding _ i
    have hembImpl : Function.Injective emb := fun i j h =>
      Fin.ext ((Infinite.natEmbedding _).injective h)
    have hli : LinearIndependent F (S.subtype ∘ B ∘ emb) :=
      (B.linearIndependent.comp emb hembImpl).map' S.subtype (Submodule.ker_subtype S)
    have hQ := hind _ _ hli
    have hmem : ∀ i, (algebraMap K₀ K ∘ S.subtype ∘ B ∘ emb) i ∈ T := fun i =>
      Submodule.subset_span ⟨_, (B (emb i)).2, rfl⟩
    let g : Fin (m + 1) → T := fun i => ⟨_, hmem i⟩
    have hg : LinearIndependent AlgebraicClosureCarrier g := by
      apply LinearIndependent.of_comp T.subtype
      exact hQ
    have := hg.fintype_card_le_finrank
    simp [m] at this

end schemeTower

theorem schemeTower : ValuationConditionBaseBoundCondition := by
  intro evalEqPow schemeInProof_5 detIdentityLeM schemeInProof_3 schemeInProof_6 towerImpl F _ _ C n z G hG
  obtain ⟨hff, idealSpan_48, -, -⟩ := evalEqPow.uniformMordellCountSharpEqRoot F C
  obtain ⟨-, ⟨t, ht⟩, hbij⟩ := evalEqPow.mvPolynomialInProof_17 F C.field hff.1
  obtain ⟨d, hdt, -, -, hDimIdentity_3, -⟩ := schemeInProof_5 F C t ht.1
  obtain ⟨K, iK, hEmb_16, hESubtypeRange, hEmb_14, hEmb_15, hEmb_11, hEmb_13, hEmb_9, t0, t1, t2, t3Impl, hPolynomialMembership, X, hupImpl, hi, hadj, hx,
    hD0, hD1⟩ := towerImpl F F C.field C.field (RingHom.id _) t d d hff hff (fun a => rfl)
      (by rw [RingHom.coe_id, Set.range_id, IntermediateField.adjoin_univ]) hdt hdt
  clear hD1 hi hupImpl t2 t3Impl
  clear hEmb_9 hEmb_11 hESubtypeRange
  have hxr : X.x ∈ Set.range (algebraMap C.field K) := ⟨t, hx.symm⟩
  obtain ⟨P, hH, hH0, logHeightLeNum, -⟩ := schemeInProof_6 F C.field hff K X d hadj hxr hD0 n z G hG
  obtain ⟨-, -, hind⟩ := detIdentityLeM F C.field hff K X d hadj hxr hD0
  obtain ⟨hR, hgen, -⟩ := schemeInProof_3 F C.field hff K X d hadj hxr hD0 1
  refine ⟨K, iK, hEmb_16, hEmb_14, hPolynomialMembership, algebraMap C.field K, P, ⟨fun a => ?_, hadj⟩, ?_, hH, hH0, logHeightLeNum⟩
  · rw [← IsScalarTower.algebraMap_apply F C.field K, IsScalarTower.algebraMap_apply F AlgebraicClosureCarrier K]
  · let L : C.field →ₗ[F] Ω[C.field⁄F] :=
      (LinearMap.toSpanSingleton C.field _ (KaehlerDifferential.D F C.field t)).restrictScalars F
    have hL : Function.Bijective L := hbij t ht
    have hS : {φ | Scheme.CoeffEvalCondition d 1 φ} = ((C.forms.comap L : Submodule F C.field) : Set C.field) := by
      ext φ
      simp [L, hDimIdentity_3]
    rw [← hgen]
    simp only [Nat.cast_one] at hR
    rw [hR, hS, schemeTower.finrankIdentity_115 hind,
      LinearEquiv.finrank_eq (Submodule.equivMapOfInjective L hL.1 _),
      Submodule.map_comap_eq_of_surjective hL.2]
    rfl

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
