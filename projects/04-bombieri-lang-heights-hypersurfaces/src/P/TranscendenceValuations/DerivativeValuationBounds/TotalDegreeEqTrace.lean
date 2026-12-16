import P.TranscendenceValuations.CurvePlaces.PointsUniformCondition
import P.TranscendenceValuations.DerivativeValuationBounds.ResidualByPow
import P.TranscendenceValuations.DerivativeValuationBounds.LagrangeFieldRange
import P.TranscendenceValuations.DerivativeValuationBounds.ValuationLePow
set_option autoImplicit false
noncomputable section
namespace UniformPoints.UnionSingletonRestrictScalarsTopTheory.Y
open IntermediateField Set Module UniformPoints.TopEtaTheory.W UniformPoints.UnionSingletonRestrictScalarsTopTheory.V
open Fintype (card)
theorem totalDegreeEqTrace (hT : UniformBounds.MatrixLogAddSubgroupCondition) (hC : UniformBounds.IntermediateFieldGeneralType) (hS : UniformBounds.GeneralTypeIsAlgebraicCondition) (hD : UniformBounds.SubringContainsSpecialLinear_2) (uniformPoints_15 : UniformPoints.AlgebraicIndependentAdjoinCondition) : UniformPoints.Y.LieRingLieAlgebraCondition_2 := by
  refine ⟨_, fun s => valuationLePow rfl, ?_⟩
  intro s k Ω R _ _ _ _ _ _ _ _ F L κ μ _ _ _ _ _ _ _ _ _ _ j q t y ω w e z cl al ge fr ht mapMulMulNeZeroEq ⟨n, hz, hs, realInProof_3, top, φ₀, toOverBaseChange, h0⟩ hZDistinct_2 hw hP gt nb
  classical
  have := UniformBounds.zeroLocusGt k Ω
  obtain ⟨h1, h2⟩ := valuationIffMul.1 h0
  have h2 : H k z s (φ₀ * realInProof_3) := h2 0
  have fg : UniformBounds.IntermediateFieldCharZeroCondition k R := (congrArg IntermediateField.FG top).mp (fg_adjoin_of_finite ((finite_range z).insert realInProof_3))
  have isIntegralInProof : AlgebraicIndependent k (j ∘ z) := hz.1.map' (f := j.restrictScalars k) j.injective
  have rj : ∀ r : adjoin k (range (j ∘ z)), ∃ x, j x = r := fun r => (adjoin_le_iff (T := (j.restrictScalars k).fieldRange)).2 (by rintro _ ⟨i, rfl⟩; exact ⟨z i, rfl⟩) r.2
  have D : ∀ a ∈ insert (algebraMap F L ω) (range w ∪ range (algebraMap Ω L ∘ e)), IsIntegral (adjoin k (range (j ∘ z))) a ∧
      (minpoly (adjoin k (range (j ∘ z))) a).natDegree ≤ s ∧ ∃ φ ≠ (0 : R), H k (j ∘ z) s (j φ) ∧ H k (j ∘ z) s (j φ * a) := fun a m => by
    obtain ⟨P, P0, d, v⟩ := hP a m
    obtain ⟨r, tendstoGtAtTop, p1, p2, p3Impl⟩ := lead isIntegralInProof P0 d v
    obtain ⟨x, e⟩ := rj r
    rw [← e] at p1 p2
    exact ⟨(isAlgebraic_adjoin_iff.2 (not_not.1 fun h => P0 ((isIntegralInProof.option_iff_transcendental a).2 h (v.trans (map_zero _).symm)))).isIntegral, p3Impl, x,
      fun z => tendstoGtAtTop (Subtype.ext (e.symm.trans (by rw [z, map_zero]; rfl))), p1, p2⟩
  obtain ⟨hInjectiveEqSubtype, dω, φ₁, mvPolynomialAeval_74, a1, a2⟩ := D _ (mem_insert _ _)
  obtain ⟨-, hl, he⟩ := hT.1 Ω F L R j (fg.top Ω) ge fr
  obtain ⟨c, A, _, α, evalFderiv, hc, relIntermediateField, injectiveIdentity, sumLeMul⟩ := algebraMapEqAdjoin j (fun s => he F L j s fr) ω w hw (Polynomial.map_monic_ne_zero (f := algebraMap _ L) (minpoly.monic hInjectiveEqSubtype))
    (Polynomial.natDegree_map_le.trans dω) (fun α a => by
      have := congrArg α.toRingHom (minpoly.aeval (adjoin k (range (j ∘ z))) (algebraMap F L ω))
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, show α.toRingHom.comp (algebraMap (adjoin k (range (j ∘ z))) L) = algebraMap _ L from RingHom.ext fun r => by
        obtain ⟨x, e⟩ := rj r
        exact (congrArg α e).symm.trans ((a x).trans e)] at this
      exact (Polynomial.eval_map _ _).trans this) nb
  have inlInProof_2 : GT.GeneralType Ω (adjoin Ω (range c)) := by
    have := UniformBounds.zeroLocusGt Ω F
    have h3 : GT.GeneralType F (⨆ a, adjoin F ((α a).toRingHom '' adjoin F (range w)) :) := hC F L _ _ fun a => by
      obtain ⟨σ, hσ⟩ := relIntermediateField a
      obtain ⟨β, h4, h5⟩ := UniformBounds.InjectiveOfLinearIndependentIsTheory.adjoinEqTop_13 (α a).toRingHom (adjoin F (range w))
      exact UniformBounds.InjectiveOfLinearIndependentIsTheory.residualByPow hS σ β (fun c => Subtype.ext ((h4 _).trans (hσ c))) gt h5
    rw [injectiveIdentity] at h3
    obtain ⟨j', h4⟩ := UniformBounds.InjectiveOfLinearIndependentIsTheory.adjoinEqTrdeg j hl (adjoin Ω (range c))
    exact hD Ω F _ _ j' (UniformBounds.InjectiveOfLinearIndependentIsTheory.intermediateFieldInProof_34 _ (fg_adjoin_of_finite (finite_range c))) h4 h3
  have totalDegreeIffEval : ∀ c x, H k (j ∘ z) c (j x) → H k z c x := fun c x => (hmapImpl (j.restrictScalars k)).1
  obtain ⟨φ, p0, p1, p2⟩ := mvPolynomialNeAeval (k := k) (z := z) (c := s * s + s + 1) (x := Sum.elim (Sum.elim (algebraMap Ω R ∘ e) c) fun o : Option _ => o.elim realInProof_3 z) (by
    rintro ((i | ⟨i, m⟩) | _ | i)
    · obtain ⟨-, -, φ, p, b1Impl, b2Impl⟩ := D _ (.inr (.inr ⟨i, rfl⟩))
      exact ⟨φ, p, (totalDegreeIffEval _ _ b1Impl).mono (by omega), (totalDegreeIffEval s _ (by rw [map_mul]; exact (j.commutes (e i)).symm ▸ b2Impl)).mono (by omega)⟩
    · obtain ⟨-, -, φ, p, b1Impl, b2Impl⟩ := D _ (.inr (.inl ⟨i, rfl⟩))
      have l : s * m + s ≤ s * s + s + 1 := by have := Nat.mul_le_mul_left s m.2.le; omega
      refine ⟨φ₁ ^ (m : ℕ) * φ, mul_ne_zero (pow_ne_zero _ mvPolynomialAeval_74) p, ((hpowImpl (totalDegreeIffEval _ _ a1) m).mul (totalDegreeIffEval _ _ b1Impl)).mono l, (totalDegreeIffEval _ _ ?_).mono l⟩
      change H k _ _ (j (_ * c (i, m)))
      rw [map_mul, hc, Finset.mul_sum]
      refine (submoduleInProof_11 k (j ∘ z) _).sum_mem fun a _ => ?_
      have := (hmapImpl ((α a).restrictScalars k)).2 ((hpowImpl a2 m).mul b2Impl)
      rw [show (α a).restrictScalars k ∘ j ∘ z = j ∘ z from funext fun i => evalFderiv a (z i), mul_pow, mul_mul_mul_comm, ← map_pow, ← map_mul j, map_mul] at this
      rw [← evalFderiv a]
      exact this
    · exact ⟨φ₀, toOverBaseChange, h1.mono (by omega), h2.mono (by omega)⟩
    · exact ⟨1, one_ne_zero, fun O _ => (map_one _).trans_le (one_le_pow₀ (UniformBounds.oneBound_2 z O)), (one_mul (z i)).symm ▸ (hz1Impl i).mono (by omega)⟩)
  have cl : card ((μ ⊕ μ × Fin s) ⊕ Option (Fin q ⊕ κ)) * (s * s + s + 1) ≤ (s + s * s + (s + 1)) * (s * s + s + 1) := Nat.mul_le_mul_right _ (by
    have := Nat.mul_le_mul_right s hZDistinct_2
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]; omega)
  have p2 := fun i => (p2 i).mono cl
  obtain ⟨d, u, θ, inlInrSubmodule, hu, m, matrixAddBoundGt⟩ := rangeEqTop (K := adjoin Ω (range c)) ht mapMulMulNeZeroEq (g := fun i => ⟨c i, subset_adjoin _ _ ⟨i, rfl⟩⟩) (UniformBounds.InjectiveOfLinearIndependentIsTheory.adjoinEqTop_16 _ _ (by rw [← range_comp]; rfl))
  let v := (adjoin Ω (range c)).val.restrictScalars k
  have ex : (fun o : Option (Fin q ⊕ Fin d) => o.elim (θ : R) (Sum.elim (algebraMap Ω R ∘ t) fun i => (u i : R))) =
      v ∘ fun o => o.elim θ (Sum.elim (algebraMap Ω _ ∘ t) u) := funext fun o => by rcases o with _ | _ | _ <;> rfl
  have tb := UniformBounds.isTranscendenceBasisElim ht hu
  have fderivGt : q + d ≤ s := by
    have := (tb.1.map' (f := v) v.injective).cardinalMk_le_trdeg
    rw [← hz.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_le, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at this
    exact this.trans n
  have := hz.isAlgebraic_field
  have := (adjoinEqFiniteDimensional (adjoin k (range z)) ((finite_range z).insert realInProof_3) top).2
  have t0 : adjoin (adjoin k (range z)) {realInProof_3} = ⊤ := restrictScalars_injective k (by rw [adjoin_adjoin_left, union_singleton, top, restrictScalars_top])
  obtain ⟨r, χ, tendstoGtAtTop, erImpl, h5, -⟩ := rNeAlgebraMap h1 toOverBaseChange
  have hb : H k z (s * s + s) (algebraMap _ R r * realInProof_3) := by rw [erImpl, mul_assoc]; exact (h5.mono (Nat.mul_le_mul_left s hs)).mul h2
  obtain ⟨P, P0, derivationSubmodule, ePImpl⟩ := totalDegreeEqZero_2 uniformPoints_15 hz hs (gen tendstoGtAtTop t0) hb n (x := fun o : Option _ => o.elim realInProof_3 z) (by rw [Option.range_eq]; exact top)
    (l := v ∘ fun o : Option (Fin q ⊕ Fin d) => o.elim θ (Sum.elim (algebraMap Ω _ ∘ t) u)) (by simpa using fderivGt)
    (fun h => (tb.1.option_iff_transcendental θ).1 (h.of_comp v) (tb.isAlgebraic.1 θ)) p0 (p1.mono cl) (by
      rintro (_ | i | i)
      · exact (Submodule.span_le (p := (submoduleInProof_11 k z _).comap ((LinearMap.mulLeft k φ).comp v.toLinearMap))).2 (by
          rintro _ ⟨i | i, rfl⟩
          exacts [p2 (.inl (.inl i)), p2 (.inl (.inr i))]) m
      · exact p2 (.inr (some (.inl i)))
      · obtain ⟨l, e⟩ := inlInrSubmodule i
        exact (congrArg (fun x : adjoin Ω (range c) => H k z _ (φ * x)) e).mp (p2 (.inl (.inr l)))) fun o => p2 (.inr o)
  refine ⟨adjoin Ω (range c), d, u, θ, P, Nat.pos_of_ne_zero ?_, inlInProof_2, hu, ?_, P0, ex ▸ ePImpl, Nat.add_le_add fderivGt derivationSubmodule⟩
  · rintro rfl
    exact sumLeMul fun i => ((hu.isEmpty_iff_isAlgebraic.1 inferInstance).1 ⟨c i, subset_adjoin _ _ ⟨i, rfl⟩⟩).algebraMap
  · rw [ex, range_comp, ← adjoin_map, matrixAddBoundGt]
    exact Set.ext fun x => ⟨fun ⟨y, _, e⟩ => e ▸ y.2, fun m => ⟨⟨x, m⟩, trivial, rfl⟩⟩
end UniformPoints.UnionSingletonRestrictScalarsTopTheory.Y
