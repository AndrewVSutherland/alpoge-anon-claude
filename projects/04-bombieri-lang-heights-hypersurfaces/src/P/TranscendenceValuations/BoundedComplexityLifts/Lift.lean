import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.KIdeal
import P.TranscendenceValuations.BoundedComplexityLifts.Small
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial hiding funext
open ValuationHeightToolkit FunctionFieldHeights GrpLeadingCoeffNeZeroTheory
open Fintype (card)
open scoped Classical
noncomputable section
namespace BoundedComplexity.K

namespace GrpElimTheory
variable {K ι : Type} [Field K] [Algebra AlgebraicClosureCarrier K] {g : ℕ}
theorem lift {f : MvPolynomial ι K} (d : f.totalDegree ≤ g) (h : ∀ m, ∃ c, matrixInProof_2 g c ∧ algebraMap AlgebraicClosureCarrier K c = f.coeff m) :
    ∃ P, matrixInProof_9 g P ∧ map (algebraMap AlgebraicClosureCarrier K) P = f := by
  choose c c1 c2 using h
  obtain ⟨P, rfl⟩ : ∃ P, map (algebraMap AlgebraicClosureCarrier K) P = f := ⟨∑ m ∈ f.support, monomial m (c m), by
    simp only [map_sum, map_monomial, c2]
    exact f.as_sum.symm⟩
  refine ⟨P, ⟨le_of_eq_of_le ?_ d, fun m => ?_⟩, rfl⟩
  · rw [totalDegree, totalDegree, support_map_of_injective _ (algebraMap AlgebraicClosureCarrier K).injective]
  · rw [← (algebraMap AlgebraicClosureCarrier K).injective ((c2 m).trans (coeff_map _ _ _))]
    exact c1 m
theorem pNeNatDegree (commuteIdentity : IntermediateFieldUncountable) (mNePolynomial : MvPolynomialTotalDegreeCondition_3) (hK : IsAlgClosed K) {x : K} (h : PureShimuraBounds.K.IsComplToBilinCondition.GrpElimTheory.subringInProof_27 g x) : ∃ c, matrixInProof_2 (U (1 + 1) g) c ∧ algebraMap AlgebraicClosureCarrier K c = x := by
  obtain ⟨P, p, z, t, n⟩ := h
  have b := addBound_56 0 g
  obtain ⟨P, q, rfl⟩ := lift (ι := Empty ⊕ Unit) (g := U 1 g) (f := P) (p.1.trans (xBound_3 1 g)) fun m =>
    ((commuteIdentity K Empty Empty g (Nat.zero_le g) hK).2.2.2.1 _ (p.2 m)).imp fun _ u => ⟨u.1.mono (le_trans (by omega) b), u.2⟩
  have e : ∀ y : K, PureShimuraBounds.ev ((), y) (map (algebraMap AlgebraicClosureCarrier K) P) = aeval (fun _ : Unit => y) (rename (fun _ => ()) P) := fun y =>
    ((eval_map _ _ _).trans (congrArg (aeval · P) (funext (Sum.rec (fun e => e.elim) fun _ => rfl)))).trans (aeval_rename _ _ _).symm
  rw [e] at z n
  have o : rename (fun _ => ()) P ≠ 0 := fun u => n (by rw [u, map_zero])
  have a : IsAlgebraic AlgebraicClosureCarrier x := by_contra fun u => o (algebraicIndependent_iff.1
    ((algebraicIndependent_unique_type_iff (x := fun _ : Unit => x)).2 u) _ z)
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one AlgebraicClosureCarrier x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
  rw [← addIdentity_141 1 1 g]
  refine ⟨c, (mNePolynomial AlgebraicClosureCarrier Unit Empty (U 1 g) (le_trans (show 1 + 0 ≤ _ by omega) b)).2.2.2.2.2.1 (fun _ => c)
    ⟨_, o, q.supportEqAlgebraMap (le_trans (by omega) b) ?_, ?_⟩, rfl⟩
  · rintro (e | _) (e' | _) -
    exacts [e.elim, e.elim, e'.elim, rfl]
  · exact (map_eq_zero (algebraMap AlgebraicClosureCarrier K)).1 ((aeval_algebraMap_apply K (fun _ : Unit => c) _).symm.trans z)
end GrpElimTheory
open GrpElimTheory
theorem leAntisymmMatrix (commuteIdentity : IntermediateFieldUncountable) (coeffEqSign : SubringEqvCondition) (mNePolynomial : MvPolynomialTotalDegreeCondition_3) : UncountableLogDetCondition := fun K σ κ _ _ _ _ g hc hK => by
  have b := addBound_56 0 g
  refine ⟨fun S a un differentiableOnGtEval => ?_, fun V differentiableOnGtEval => le_antisymm ((PureShimuraBounds.K.IsComplToBilinCondition.matrixInProof_247 V).trans (Submodule.span_le.2 ?_)) (Submodule.span_le.2 fun _ => And.left)⟩
  swap
  · rintro c ⟨i, Z, e, u⟩
    obtain ⟨c', n, smImpl⟩ := (coeffEqSign AlgebraicClosureCarrier σ Empty (U 1 g) (le_trans (show card σ + 0 ≤ _ by omega) b) inferInstance).2.1 c
    have m : c' ∈ V := differentiableOnGtEval c c' (smImpl.normLeSingle (xBound_3 1 g)) e.1
    have z : ∀ j, c j = 0 ↔ c' j = 0 := fun j => by simpa only [aeval_X] using smImpl (X j) (matrixMvPolynomial_2 (le_trans (by omega) b) j)
    rw [← u ((c' i)⁻¹ • c') ⟨V.smul_mem _ m, inv_mul_cancel₀ fun y => one_ne_zero (e.2.1.symm.trans ((z i).2 y)),
      fun j y => mul_eq_zero_of_right _ ((z j).1 (e.2.2 j y))⟩]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, fun j => (n j).mono (matrixInProof_45 le_rfl)⟩)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier K).injective
  have hc' : card (κ ⊕ σ) + card Empty ≤ g := show card (κ ⊕ σ) + 0 ≤ g by rw [Fintype.card_sum]; omega
  have n := (mNePolynomial K (κ ⊕ σ) Empty g hc').2.2.2.1
  have singleMembership := Set.finite_of_encard_le_coe n
  rw [singleMembership.encard_eq_coe_toFinset_card, Nat.cast_le] at n
  obtain ⟨x1, -, x2Impl, -, -, powBoundInProof_2⟩ := commuteIdentity K (κ ⊕ σ) Empty g hc' hK
  obtain ⟨φ, q1Impl, q2Impl⟩ : ∃ φ : MvPolynomial (κ ⊕ σ) AlgebraicClosureCarrier → MvPolynomial σ K, (∀ P, (φ P).totalDegree ≤ P.totalDegree) ∧
      ∀ (x : σ → K) P, aeval x (φ P) = aeval (Sum.elim a x) P :=
    ⟨fun P => aeval (Sum.elim (fun i => C (a i)) X) (map (algebraMap AlgebraicClosureCarrier K) P), fun P => (PureShimuraBounds.K.IsComplToBilinCondition.aevalLeTotalDegree_3 (Sum.rec
      (fun _ => (totalDegree_C _).trans_le zero_le_one) fun _ => (totalDegree_X _).le) _).trans (Finset.sup_mono (support_map_subset _ _)),
      fun x P => (comp_aeval_apply _ (aeval x) _).trans ((aeval_map_algebraMap K _ P).trans
        (congrArg (aeval · P) (funext (Sum.rec (fun _ => aeval_C _ _) fun _ => aeval_X _ _))))⟩
  have l : g ≤ U 2 g := xBound_3 2 g
  have b2Impl : 65536 ≤ U 2 g := le_add_self.trans (addBound_56 1 g)
  obtain ⟨c1, c2⟩ := PureShimuraBounds.K.IsComplToBilinCondition.GrpElimTheory.sMemEval (R := U 2 g) (S := {x | Sum.elim a x ∈ S}) (𝓕 := singleMembership.toFinset.image φ) b2Impl ((le_self_add.trans hc).trans l)
    (fun x u x' v => differentiableOnGtEval _ _ (fun P p => by simpa only [q2Impl] using v _ (Finset.mem_image_of_mem _ (singleMembership.mem_toFinset.2 p))) u)
    (Finset.forall_mem_image.2 fun P p => (q1Impl P).trans ((singleMembership.mem_toFinset.1 p).1.trans l)) (Finset.card_image_le.trans (n.trans monotoneLe))
  have univPiFinset : PureShimuraBounds.A 4 (U 2 g) ≤ U 9 g := (addBound_171 (k := 4) (c := 2) le_rfl).trans monotoneLe
  have t8 : PureShimuraBounds.A 8 (U 2 g) ≤ U 10 g := addBound_171 (k := 8) (c := 2) le_rfl
  refine ⟨c1.trans univPiFinset, fun q u => ⟨IdealSpanCondition_6.mono (c2 q u).1 univPiFinset, fun em => le_antisymm (((c2 q u).2 x1 (x2Impl un) ?_).trans
    (Ideal.span_mono fun f m => ⟨m.1, lift (m.2.1.trans (t8.trans monotoneLe)) fun i => (m.2.2 i).elim
      (fun z => ⟨0, matrixInProof_239 (le_trans (by omega) (addBound_56 14 g)), (map_zero _).trans z.symm⟩) fun z =>
        (pNeNatDegree commuteIdentity mNePolynomial hK z).imp fun _ y => ⟨y.1.mono (matrixInProof_45 t8), y.2⟩⟩)) (Ideal.span_le.2 fun _ => And.left)⟩⟩
  refine PureShimuraBounds.K.IsComplToBilinCondition.GrpElimTheory.matrixRenameGt (S := fun z : κ ⊕ σ → K => z ∈ S) (by omega) ((powBoundInProof_2 S).1 differentiableOnGtEval) (fun t : Unit × (σ → K) => Sum.elim a t.2)
    (j := fun p : (κ ⊕ σ) × Unit => (p.1.elim em.elim' fun i => .inr (i, ()) : Empty ⊕ σ × Unit)) ?_ fun _ => funext ?_
  · rintro ⟨i | i, _⟩ ⟨j | j, _⟩ e
    exacts [em.elim i, em.elim i, em.elim j, congrArg (fun y => (Sum.inr y, ())) (Prod.mk.inj (Sum.inr.inj e)).1]
  · rintro ⟨i | i, _⟩
    exacts [em.elim i, rfl]
end BoundedComplexity.K
