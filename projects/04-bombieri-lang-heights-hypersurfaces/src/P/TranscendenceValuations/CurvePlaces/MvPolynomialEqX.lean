import P.TranscendenceValuations.CurvePlaces.PointsUniformCondition
import P.TranscendenceValuations.CurvePlaces.MinimalPrimesVanishingIdeal
import P.TranscendenceValuations.CurvePlaces.FieldsAevalRename
set_option autoImplicit false

noncomputable section
namespace UniformPoints.FgAdjoinOfFiniteInrInjectiveTheory.Y
open MvPolynomial IntermediateField Set GT
open DynamicalSetting (AlgebraicClosureCarrier)
open ValuationHeightToolkit (colLeSpan)
open BoundedComplexity (matrixInProof_9 MatrixSymCondition IdealSpanCondition_3 U xBound_3)
open UniformPoints.Y (starIdentity_3)
open Fintype (card)
theorem mvPolynomialEqX (uniformPoints_5 : UniformPoints.Y.SubmoduleUniformBoundsCondition_2) (matrixElim_5 : UniformPoints.Y.SubmoduleAevalCondition) (lw : UniformPoints.Y.TightValInvCornerData) (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) (down : UniformBounds.SubringContainsSpecialLinear_2) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (mNePolynomial : BoundedComplexity.MvPolynomialTotalDegreeCondition_3) (coeffEqSign : BoundedComplexity.SubringEqvCondition) (factorialBound : BoundedComplexity.NumberFieldFinrankCondition_2)
    (idsInProof : BoundedComplexity.SubringIdealCondition) : UniformPoints.Y.SubmoduleUniformBoundsCondition := by
  intro natDegreeBound wp
  obtain ⟨C₁, b₁, h₁⟩ := uniformPoints_5 natDegreeBound wp
  obtain ⟨C₂, b₂, h₂⟩ := matrixElim_5 natDegreeBound
  obtain ⟨C₃, b₃, h₃⟩ := lw
  obtain ⟨G₀, G₂, computableInProof_173, hg⟩ := logHeightBound UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W.addBound_29 b₁ b₂ b₃
  refine ⟨fun s => U 71 (computableInProof_173 s), fun s => (hg s).2.2.2, fun s K ι _ _ _ _ _ N T η cd hT smImpl dom => ?_⟩
  obtain ⟨n, hn, ξ, m, gen, W, le, submoduleInProof_24, gt⟩ := h₁ s K ι N T η cd hT smImpl dom
  obtain ⟨e0, e2, e4, -⟩ := hg s
  beta_reduce
  generalize G₀ s = g₀ at e0 e2
  generalize G₂ s = g₂ at e2 e4
  generalize computableInProof_173 s = g₄ at e4
  have l1 := xBound_3 25 g₀
  have l2Impl := xBound_3 1 (C₂ (U 25 g₀) + U 25 g₀)
  have expLeNorm := xBound_3 35 g₂
  have logLeMul := xBound_3 71 g₄
  have hCardEqBy_13 : card (ι ⊕ Fin n × Fin N) ≤ s + C₁ s * s := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have := Nat.mul_le_mul hn (show N ≤ s by omega)
    omega
  have c0 : card Empty = 0 := Fintype.card_empty
  have twoInProof := Fintype.card_fin (card (ι ⊕ Fin n × Fin N) + 1)
  have c1 := Fintype.card_sum (α := ι ⊕ Fin n × Fin N) (β := Fin (card (ι ⊕ Fin n × Fin N) + 1))
  obtain ⟨I, equivRefl⟩ : ∃ I : Ideal (MvPolynomial (ι ⊕ Fin n × Fin N) AlgebraicClosureCarrier),
    I = Ideal.span (rename Sum.inl '' {A ∈ colLeSpan AlgebraicClosureCarrier η | matrixInProof_9 s A} ∪ ⋃ i, rename (Sum.map id fun l => (i, l)) '' T) := ⟨_, rfl⟩
  have hI : IdealSpanCondition_3 g₀ I := BoundedComplexity.IdealSpanCondition_3.subringLinearMap equivRefl (by
    rintro _ (⟨A, a, rfl⟩ | h)
    · exact (a.2.mono (by omega)).supportEqAlgebraMap (by omega) Sum.inl_injective
    · obtain ⟨i, A, a, rfl⟩ := mem_iUnion.1 h
      exact ((hT A a).mono (by omega)).supportEqAlgebraMap (by omega) (Sum.map_injective.2 ⟨Function.injective_id, fun _ _ e => congrArg Prod.snd e⟩))
  have ev : ∀ (M : Type) [Field M] [Algebra AlgebraicClosureCarrier M] (κ : ι → M) (x : Fin n × Fin N → M) i (A : MvPolynomial (ι ⊕ Fin N) AlgebraicClosureCarrier),
      aeval (Sum.elim κ x) (rename (Sum.map id fun l => (i, l)) A) = aeval (Sum.elim κ fun l => x (i, l)) A := fun M _ _ κ x i A => by
    rw [aeval_rename, Sum.elim_comp_map]
    rfl
  have k1Impl : ∀ (M : Type) [Field M] [Algebra AlgebraicClosureCarrier M] (κ : ι → M) (x : Fin n × Fin N → M), colLeSpan AlgebraicClosureCarrier η ≤ colLeSpan AlgebraicClosureCarrier κ → (∀ i, (fun l => x (i, l)) ∈ starIdentity_3 T κ) →
      I ≤ colLeSpan AlgebraicClosureCarrier (Sum.elim κ x) := fun M _ _ κ x u v => equivRefl.le.trans (Ideal.span_le.2 (by
    rintro _ (⟨A, a, rfl⟩ | h)
    · exact (aeval_rename _ _ A).trans (u a.1)
    · obtain ⟨i, A, a, rfl⟩ := mem_iUnion.1 h
      exact (ev M κ x i A).trans (v i A a)))
  have mp := mvPolynomialEqCoeff_3 factorialBound (k1Impl K η ξ le_rfl m) (fun A a => smImpl.2.le (J := I.comap (rename Sum.inl : _ →ₐ[AlgebraicClosureCarrier] _)) (fun A a p => equivRefl.ge (Ideal.subset_span (.inl ⟨A, ⟨a, p⟩, rfl⟩))) a)
    fun x h => gen x fun i A a => (ev K η x i A).symm.trans (h (equivRefl.ge (Ideal.subset_span (.inr (mem_iUnion.2 ⟨i, A, a, rfl⟩)))))
  obtain ⟨K₀, _, _, z, i, u, isIntegralInProof, top, u0⟩ := adjoinEqMvPolynomial _ le submoduleInProof_24
  rw [← isIntegralInProof] at mp
  obtain ⟨L, _, _, _, _, j, algebraicIndependentElim, genIdentity⟩ := up K evalEqSum (K := K₀) (by
    have := fg_adjoin_of_finite (F := AlgebraicClosureCarrier) (finite_range z)
    rwa [top] at this)
  have ids := (idsInProof K (ι ⊕ Fin n × Fin N) Empty g₀ (by omega)).2.1 I hI _ mp
  have e := Fintype.equivFin (ι ⊕ Fin n × Fin N)
  have subalgebraEqTop := UniformBounds.EssFiniteTypeIffFgTopIffTheory.valuationLeFinrank (F := K) sub (j.comp i) gt
  obtain ⟨a, ha, a0, hW⟩ := h₂ (U 25 g₀) K Empty _ (rename (Sum.inr ∘ e) '' {A ∈ colLeSpan AlgebraicClosureCarrier z | matrixInProof_9 (U 25 g₀) A}) Empty.elim (by omega)
    (by
      rintro _ ⟨A, a, rfl⟩
      exact a.2.supportEqAlgebraMap (by omega) (Sum.inr_injective.comp e.injective)) L (j ∘ (z ∘ e.symm))
    (fun P => (genIdentity _ _ P).trans (forall_congr' fun x => imp_congr_left ⟨fun h => by
      rintro _ ⟨A, a, rfl⟩
      have := comapIdentity_7 h e
      rw [Function.comp_assoc, e.symm_comp_self] at this
      exact (aeval_rename _ _ A).trans (this a.1), fun h => by
      have := comapIdentity_7 (ids.le (J := colLeSpan AlgebraicClosureCarrier (x ∘ e)) fun A a p => (aeval_rename (Sum.inr ∘ e) (Sum.elim Empty.elim x) A).symm.trans (h _ ⟨A, ⟨a, p⟩, rfl⟩)) e.symm
      rwa [Function.comp_assoc x, e.self_comp_symm] at this⟩)) (adjoin K (range (j.comp i)))
    (by
      rw [range_comp j, e.symm.surjective.range_comp, ← UniformBounds.CertFiniteEmptyTheory.adjoinIdentity_7, top]
      exact adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨i a, mem_top, rfl⟩)) subalgebraEqTop
  choose b hb evalIdentity using fun o => lift (g := g₂) ((ha o).1.trans (by omega)) fun α => by
    obtain ⟨P, p, r, a', r'⟩ := (ha o).2 α
    obtain ⟨c, v, e⟩ := pNeNatDegree mNePolynomial (g := C₂ (U 25 g₀) + U 25 g₀) (by omega) (p.mono (by omega)) r r'
    exact ⟨c, v.mono e2, e⟩
  have singleIdentity : ∀ o, aeval (j ∘ (z ∘ e.symm)) (a o) = j (aeval z (rename e.symm (b o))) := fun o => by rw [← evalIdentity, aevalIdentity_11, aeval_rename]
  have hb' : ∀ o, matrixInProof_9 g₂ (rename e.symm (b o)) := fun o => (hb o).supportEqAlgebraMap (by omega) e.symm.injective
  have b0Impl : aeval z (rename e.symm (b none)) ≠ 0 := fun h => a0 (by rw [singleIdentity, h, map_zero])
  obtain ⟨w, hw, hW'⟩ : ∃ w : Fin (card (ι ⊕ Fin n × Fin N) + 1) → K₀, (∀ l, aeval z (rename e.symm (b none)) * w l = aeval z (rename e.symm (b (some l)))) ∧
      adjoin K (range (j.comp i)) = adjoin K (range (j ∘ w)) :=
    ⟨fun l => aeval z (rename e.symm (b (some l))) / aeval z (rename e.symm (b none)), fun l => mul_div_cancel₀ _ b0Impl,
      hW.trans (congrArg (fun v => adjoin K (range v)) (funext fun l => by rw [singleIdentity, singleIdentity, Function.comp_apply, map_div₀]))⟩
  rw [hW'] at subalgebraEqTop
  obtain ⟨subInProof_6, finsuppStrictBound⟩ := pNeNatDegree_2 down j algebraicIndependentElim w subalgebraEqTop u0 (hW'.le (subset_adjoin _ _ ⟨u, rfl⟩))
  obtain ⟨Q, q0, hQ, subIffIdeal⟩ := h₃ (U 35 g₂) K₀ _ w ((idsInProof K₀ _ _ g₂ (by omega)).1 z w ⟨by omega, ids.mono (by omega)⟩ fun l => ⟨_, _, hb' _, hb' _, b0Impl, hw l⟩) subInProof_6 finsuppStrictBound
  obtain ⟨P, p0, hP, submoduleZMod_9⟩ := fin coeffEqSign idsInProof (g := g₄) (by omega) (by omega) (hI.mono (by omega)) mp (fun o => (hb' o).mono (by omega)) b0Impl hw q0 (hQ.mono (by omega))
    (GrpLeadingCoeffNeZeroTheory.intermediateFieldAlgebraicNumbers_2 (U 35 g₂)) (fun o α => (((hb' o).2 α).mono expLeNorm).zModIff) subIffIdeal
  refine ⟨n, by omega, P, hP, ⟨ξ, m, fun h => p0 (isIntegralInProof.ge h)⟩, fun κ x c v => submoduleZMod_9 _ (fun o => SubfieldClass.ratCast_mem _ _) ?_⟩
  have := k1Impl AlgebraicClosureCarrier (fun i => (κ i : AlgebraicClosureCarrier)) (fun i => (x i : AlgebraicClosureCarrier)) c v
  convert this using 2
  ext o
  cases o <;> rfl
end UniformPoints.FgAdjoinOfFiniteInrInjectiveTheory.Y
