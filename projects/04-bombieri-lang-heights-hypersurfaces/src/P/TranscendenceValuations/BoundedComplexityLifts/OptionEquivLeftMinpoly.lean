import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.KIdeal
import P.TranscendenceValuations.BoundedComplexityLifts.TotalWeightCastRingHom
import P.TranscendenceValuations.BoundedComplexityLifts.ZeroOfEvalZeroEvalEqProdRoots
set_option autoImplicit false
open MvPolynomial IntermediateField ValuationHeightToolkit FunctionFieldHeights GrpLeadingCoeffNeZeroTheory EffectiveEliminationInputs.EffectiveForm
open Module (finrank)
open GrpAlgebraicClosureTheory (affineHeightEqLogHeight)
open EffectiveElimination (Le cMFieldProperties cardLeMinpoly boxInProof addBound_16)
open EffectiveElimination.B.Z (boundedDegreeOptionEquivLeft_2 exceptionalInProof_2 optionEquivLeftEqAeval_5)
open Fintype (card)
open scoped Classical
noncomputable section
namespace BoundedComplexity.K

namespace ToFiniteDimensionalEncardEqCoeToTheory
theorem minpolyLeFinrank_5 (k F : Type) {L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    [FiniteDimensional k F] (c : L)
    (q : Polynomial F) (q0 : q ≠ 0) (h : Polynomial.aeval c q = 0) : (minpoly k c).natDegree ≤ finrank k F * q.natDegree := by
  have i : IsIntegral F c := IsAlgebraic.isIntegral ⟨q, q0, h⟩
  have := adjoin.finiteDimensional i
  have : FiniteDimensional k F⟮c⟯ := Module.Finite.trans F _
  have : IsScalarTower k F⟮c⟯ L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have a : (minpoly k (AdjoinSimple.gen F c)).natDegree ≤ finrank k F⟮c⟯ := minpoly.natDegree_le _
  have b : minpoly k c = minpoly k (AdjoinSimple.gen F c) :=
    minpoly.algebraMap_eq (algebraMap F⟮c⟯ L).injective (AdjoinSimple.gen F c)
  rw [← Module.finrank_mul_finrank k F F⟮c⟯, adjoin.finrank i, ← b] at a
  exact a.trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F c q0 h)))
theorem finrankPos {k L : Type} [Field k] [Field L] [Algebra k L] (F : IntermediateField k L) [FiniteDimensional k F] (c : L)
    (q : Polynomial F) (q0 : q ≠ 0) (h : Polynomial.aeval c q = 0) : (minpoly k c).natDegree ≤ finrank k F * q.natDegree :=
  minpolyLeFinrank_5 k F c q q0 h

variable {τ : Type} {g : ℕ} {w : τ → AlgebraicClosureCarrier} {H : MvPolynomial (Option τ) ℤ}
theorem equivPerm_5 (hb : Bounded g H) : NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ τ H) :=
  ⟨by rw [natDegree_optionEquivLeft]; exact (degreeOf_le_totalDegree _ _).trans hb.1, boundedDegreeOptionEquivLeft_2 hb⟩
theorem nz (hw : ¬ Exceptional g w) (h0 : H ≠ 0) (hb : Bounded g H) :
    (optionEquivLeft ℤ τ H).map (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] AlgebraicClosureCarrier).toRingHom ≠ 0 := fun h => by
  refine hw ⟨(optionEquivLeft ℤ τ H).coeff (optionEquivLeft ℤ τ H).natDegree,
    Polynomial.leadingCoeff_ne_zero.2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 h0), boundedDegreeOptionEquivLeft_2 hb _, ?_⟩
  have := Polynomial.coeff_map (p := optionEquivLeft ℤ τ H) (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] AlgebraicClosureCarrier).toRingHom
    (optionEquivLeft ℤ τ H).natDegree
  rw [h, Polynomial.coeff_zero] at this
  exact this.symm
theorem logLeFinrank [Fintype τ] (hw : ¬ Exceptional g w) (c : card τ ≤ g) :
    ∃ s : Finset AlgebraicClosureCarrier, s.card ≤ EffectiveElimination.T 12 g ∧ ∀ a, a ∈ s ↔ AlgOfSize g w a := by
  have c0 := EffectiveElimination.B.LtRootMultiplicityIffIsRootIterateTheory.isTranscendenceBasisEqTrdeg (Option τ) g
  have f := Set.finite_of_encard_le_coe c0
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, Fintype.card_option] at c0
  have t0 : g + (card τ + 1) ≤ EffectiveElimination.T 2 g := cMFieldProperties 2 0 ((Le.subInProof_2 (cardLeMinpoly 0 le_rfl)).add ((Le.subInProof_2 (cardLeMinpoly 0 c)).add Le.ackBound))
  have t : EffectiveElimination.T 8 (g + (card τ + 1)) ≤ EffectiveElimination.T 11 g := boxInProof (addBound_16 t0)
  refine ⟨(f.toFinset.biUnion fun H => ((optionEquivLeft ℤ τ H).map
    (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] AlgebraicClosureCarrier).toRingHom).roots.toFinset).filter (AlgOfSize g w),
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ g fun H m => ?_).trans
      (cMFieldProperties 1 11 ((Le.subInProof_2 (c0.trans t)).mul (Le.subInProof_2 (cardLeMinpoly 11 le_rfl))))),
    fun a => ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans (equivPerm_5 (f.mem_toFinset.1 m)).1))
  · obtain ⟨H, h0, hb, he⟩ := h
    refine Finset.mem_biUnion.2 ⟨H, f.mem_toFinset.2 hb, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (nz hw h0 hb), Polynomial.IsRoot.def, Polynomial.eval_map]
    exact (optionEquivLeftEqAeval_5 a w H).trans he
theorem asIdealEqP (F : IntermediateField ℚ AlgebraicClosureCarrier) [FiniteDimensional ℚ F] (hw : ¬ Exceptional g w) (m : ∀ t, w t ∈ F) {a : AlgebraicClosureCarrier}
    (h : AlgOfSize g w a) : (minpoly ℚ a).natDegree ≤ finrank ℚ F * g := by
  obtain ⟨H, h0, hb, he⟩ := h
  have e : (algebraMap F AlgebraicClosureCarrier).comp (aeval fun t => (⟨w t, m t⟩ : F) : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom =
      (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] AlgebraicClosureCarrier).toRingHom := ringHom_ext' (RingHom.ext_int _ _) fun i => by
    show algebraMap F AlgebraicClosureCarrier (aeval (fun t => (⟨w t, m t⟩ : F)) (X i : MvPolynomial τ ℤ)) = aeval w (X i : MvPolynomial τ ℤ)
    rw [aeval_X, aeval_X]; rfl
  refine (finrankPos F a ((optionEquivLeft ℤ τ H).map (aeval fun t => (⟨w t, m t⟩ : F) : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom)
    (fun z => nz hw h0 hb ?_) ?_).trans (Nat.mul_le_mul_left _ (Polynomial.natDegree_map_le.trans (equivPerm_5 hb).1))
  · rw [← e, ← Polynomial.map_map, z, Polynomial.map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, e]
    exact (optionEquivLeftEqAeval_5 a w H).trans he
theorem affineHeightBound_3 (F : IntermediateField ℚ AlgebraicClosureCarrier) (fd : FiniteDimensional ℚ F) (r : finrank ℚ F ≤ EffectiveElimination.T 12 g) {a : AlgebraicClosureCarrier} (u : a ∈ F)
    (h : affineHeightEqLogHeight a ≤ g) : matrixInProof_2 (EffectiveElimination.T 20 g) a := by
  haveI existsNumberFieldFinrank : NumberField F := { to_finiteDimensional := fd }
  have hq : ∀ x : F, affineHeightEqLogHeight x.1 = Height.logHeight₁ x / finrank ℚ F := GrpAlgebraicClosureTheory.xMemCard.heightIdentity_8 ⟨F, fd⟩
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have ev : ∀ (x : F) (p : Polynomial ℤ), Polynomial.aeval x.1 p = (Polynomial.aeval x p).1 :=
    Polynomial.aeval_algHom_apply (algebraMap F AlgebraicClosureCarrier).toIntAlgHom
  obtain ⟨p, a0, a1, a2, a3⟩ := UniqueAlgEquivFinprodInductionTheory.pNeNatDegree_2 (K := F) (x := ⟨a, u⟩) r ((div_le_iff₀ d0).1 ((hq ⟨a, u⟩).symm.trans_le h))
  exact exceptionalInProof_2 (UniqueAlgEquivFinprodInductionTheory.matrixInProof_455 ⟨p, a0, a1, a2, (ev ⟨a, u⟩ p).trans (congrArg Subtype.val a3)⟩)
    (cMFieldProperties 1 19 ((Le.subInProof_2 le_rfl).add Le.ackBound))
end ToFiniteDimensionalEncardEqCoeToTheory
open ToFiniteDimensionalEncardEqCoeToTheory
theorem isIntegralIsAlgebraic_2 : GroundNumberFieldCondition_14 := by
  have i : ∀ a : AlgebraicClosureCarrier, IsIntegral ℚ a := fun a => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  refine ⟨fun g a d h => (affineHeightBound_3 ℚ⟮a⟯ (adjoin.finiteDimensional (i a)) (cardLeMinpoly 12 ((adjoin.finrank (i a)).trans_le d))
    (mem_adjoin_simple_self ℚ a) h).mono (leRflLeRfl (xBound_3 0 g)), fun Ω τ _ _ _ _ G M g hG hy => ?_⟩
  obtain ⟨existsNumberFieldFinrank, r, -⟩ := (GrpLeadingCoeffNeZeroTheory.ackBound g).2.2.2.2.2.2
  have fd : FiniteDimensional ℚ (intermediateFieldAlgebraicNumbers_2 g) := existsNumberFieldFinrank.to_finiteDimensional
  by_cases c : card τ ≤ g
  swap
  · exact ⟨⟨intermediateFieldAlgebraicNumbers_2 g, fd⟩, r.trans (leRflLeRfl (xBound_3 1 g)), fun a h => absurd h.1 c⟩
  have subgroupNormSq : g ≤ G := (xBound_3 1 g).trans hG
  have hw : ¬ Exceptional g fun t => M.val (M.y t) := fun h => M.gen (exceptionalInProof_2 h subgroupNormSq)
  obtain ⟨s, sc, hs⟩ := logLeFinrank hw c
  have V := GrpLeadingCoeffNeZeroTheory.ZeroOfEvalZeroRootsMapTheory.val Ω τ G M
  have key : ∀ a, TotalDegreeCondition M.y g a → AlgOfSize g (fun t => M.val (M.y t)) (M.val a) := fun a h => by
    obtain ⟨H, h0, hb, he⟩ := h.2
    have e := ((V.2.1 (Option τ) (fun o => o.elim a M.y) fun o => by cases o; exacts [(V.1 g a subgroupNormSq h).1, M.pt _]).2 H).2
    have e' : (fun o : Option τ => o.elim (M.val a) fun t => M.val (M.y t)) = fun l : Option τ => M.val (l.elim a M.y) := by
      funext o; cases o <;> rfl
    refine ⟨H, h0, hb, ?_⟩
    rw [e']
    exact e.symm.trans ((congrArg M.val he).trans (M.spec 0 0 (by simp)))
  have q : ∀ z ∈ s, ∃ q : Polynomial ℚ, q ≠ 0 ∧ q.natDegree ≤ EffectiveElimination.T 15 g * g ∧ Polynomial.aeval z q = 0 := fun z m =>
    ⟨minpoly ℚ z, minpoly.ne_zero (i z), (asIdealEqP (intermediateFieldAlgebraicNumbers_2 g) hw hy ((hs z).1 m)).trans (Nat.mul_le_mul_right _ r), minpoly.aeval ℚ z⟩
  have t : (EffectiveElimination.T 15 g * g) ^ s.card ≤ EffectiveElimination.T 18 g :=
    cMFieldProperties 3 15 (((Le.subInProof_2 le_rfl).mul (Le.subInProof_2 (cardLeMinpoly 15 le_rfl))).pow (Le.subInProof_2 (boxInProof sc)))
  have t2 : 2 * g + 2 ≤ EffectiveElimination.T 2 g := cMFieldProperties 2 0 ((Le.mul Le.ackBound (Le.subInProof_2 (cardLeMinpoly 0 le_rfl))).add Le.ackBound)
  have t3Impl : 2 * g + 2 ≤ U 1 g := t2.trans (leRflLeRfl (xBound_3 0 g))
  refine ⟨⟨adjoin ℚ (s : Set AlgebraicClosureCarrier), finiteDimensional_adjoin fun z _ => i z⟩,
    ((UniqueAlgEquivFinprodInductionTheory.uNeFinrank s q).trans t).trans (leRflLeRfl (xBound_3 1 g)), fun a h => ⟨subset_adjoin ℚ _ ((hs _).2 (key a h)), ?_⟩⟩
  obtain ⟨H, h0, hb, he⟩ := key a h
  refine ((GrpLeadingCoeffNeZeroTheory.heightLeFinrank_5.2 τ g fun t => M.val (M.y t)).2 _ _ (equivPerm_5 hb) (nz hw h0 hb) ((optionEquivLeftEqAeval_5 _ _ H).trans he)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast t3Impl) ?_)
  exact add_nonneg (Finset.sum_nonneg fun l _ => (GrpLeadingCoeffNeZeroTheory.heightLeFinrank_5.1 _ 0).1) zero_le_one
end BoundedComplexity.K
