import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.KIdeal
import P.TranscendenceValuations.BoundedComplexityLifts.TransitionMap2
set_option autoImplicit false

open MvPolynomial IntermediateField ValuationHeightToolkit FunctionFieldHeights GrpLeadingCoeffNeZeroTheory EffectiveEliminationInputs.EffectiveForm
open Fintype (card)
open scoped Classical
noncomputable section
namespace BoundedComplexity.K
namespace IdealSpanCondition_3
variable {σ τ : Type} {g : ℕ}
theorem polynomialIdentity_82 {P : MvPolynomial σ AlgebraicClosureCarrier} (h : matrixInProof_9 g P) (o : 1 ≤ g) (i : σ) : matrixInProof_9 (g + 1) (X i * P) :=
  ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; have := h.1; omega), fun m => by
    rw [coeff_X_mul']
    split_ifs
    exacts [(h.2 _).mono g.le_succ, matrixInProof_239 (by omega)]⟩
theorem ackBound (g : ℕ) : (g + 1) * (g + 1) ^ g + (g + g + 9) ≤ U 1 g :=
  have x : ∀ {j}, EffectiveElimination.Le j (EffectiveElimination.T 0 (U 0 g)) g := .subInProof_2 ((xBound_3 0 g).trans (EffectiveElimination.xBound_2 0 _))
  mulLeAdd_6 0 5 (.add (.mul (.add x .ackBound) (.pow (.add x .ackBound) x)) (.add (.add x x) .ackBound))

theorem powMemIdeal (mNePolynomial : MvPolynomialTotalDegreeCondition_3) (minimalPrimesInProof : UncountableLogDetCondition) (factorialBound : NumberFieldFinrankCondition_2) [Fintype σ] [Fintype τ] (a : card σ ≤ g) (b : card τ ≤ g) (H : σ → MvPolynomial τ AlgebraicClosureCarrier)
    (d : ∀ l, (H l).totalDegree ≤ g) (p : Ideal (MvPolynomial τ AlgebraicClosureCarrier)) [p.IsPrime] (hH : ∀ l, H l ∈ p)
    (auxTerm : ∀ p' : Ideal (MvPolynomial τ AlgebraicClosureCarrier), p'.IsPrime → (∀ l, H l ∈ p') → p' ≤ p → p ≤ p') : IdealSpanCondition_6 (U 11 g) p := by
  obtain ⟨K, _, _, cl, -, -, un, -⟩ := factorialBound AlgebraicClosureCarrier AlgebraicClosureCarrier
  obtain ⟨q, hq, q1Impl, q2Impl⟩ := lift K H p hH auxTerm
  have n := ackBound g
  have s : ∀ l, card (H l).support ≤ (g + 1) ^ g := fun l =>
    (Fintype.card_coe _).trans_le ((cardBound_8 (d l)).trans (Nat.pow_le_pow_right g.succ_pos b))
  have c : card (Σ l, (H l).support) ≤ g * (g + 1) ^ g := Fintype.card_sigma.trans_le
    ((Finset.sum_le_card_nsmul _ _ _ fun l _ => s l).trans (Nat.mul_le_mul_right _ a))
  rw [add_one_mul] at n
  have u : U 1 g ≤ U 1 (U 1 g) := xBound_3 _ _
  have psImpl : ∀ l, matrixInProof_9 (U 1 (U 1 g)) (gen H l) := fun l =>
    ((mNePolynomial K ((Σ l, (H l).support) ⊕ τ) (H l).support (U 1 g) (by have := s l; rw [Fintype.card_sum]; omega)).2.1 _ fun m =>
      (polynomialIdentity_82 ((submoduleMonomial (g := g + 2) (by omega) (matrixInProof_268 (by omega)) (((le_totalDegree m.2).trans (d l)).trans (by omega))).supportEqAlgebraMap (by omega)
        Sum.inr_injective) (by omega) _).mono (by omega)).1
  have k := (minimalPrimesInProof K τ (Σ l, (H l).support) (U 1 (U 1 g)) (by omega) cl).1 {w | ∀ l, aeval w (gen H l) = 0}
    (fun u => algebraMap AlgebraicClosureCarrier K ((H u.1).coeff u.2)) un fun z z' e h l => (e _ (psImpl l)).1 (h l)
  simp only [Set.mem_setOf_eq, aevalIdentity_262] at k
  have e := (k.2 q (.inr hq)).1
  refine le_antisymm (fun P m => transitionMapImpl (Ideal.span {P ∈ p | P.totalDegree ≤ U 11 g}) (fun f h μ => Ideal.subset_span ⟨q2Impl f h.1 μ, ?_⟩)
    (e.le (q1Impl P m))) (Ideal.span_le.2 fun _ h => h.1)
  exact ((totalDegreeBound_12 μ f).trans h.2).trans (matrixInProof_45 (matrixInProof_45 (c := 2) le_rfl))
end IdealSpanCondition_3
open IdealSpanCondition_3
theorem leAddLeftAckBound (mNePolynomial : MvPolynomialTotalDegreeCondition_3) (cmp : IntermediateFieldGeneralType) (minimalPrimesInProof : UncountableLogDetCondition) (idsInProof : SubringIdealCondition) (factorialBound : NumberFieldFinrankCondition_2) : AlgebraicIndependentMatrixCondition := fun K σ κ _ _ _ _ g c a y i => by
  have n := (Nat.le_add_left _ _).trans (ackBound g)
  have c' : card (κ ⊕ σ) ≤ g := by rw [Fintype.card_sum]; omega
  have : (colLeSpan AlgebraicClosureCarrier (Sum.elim y a)).IsPrime := RingHom.ker_isPrime _
  refine ⟨fun h => ?_, fun h => ?_, fun h r l m => ?_⟩
  · choose H H0 CoeffWeightedHomogeneousComponent expSym_6 using fun l => (h l).2
    obtain ⟨L, _, _, -, _, _, -, gp⟩ := factorialBound AlgebraicClosureCarrier K
    have ev : ∀ f, aeval (algebraMap K L ∘ Sum.elim y a) f = 0 ↔ aeval (Sum.elim y a) f = (0 : K) := fun f : MvPolynomial (κ ⊕ σ) AlgebraicClosureCarrier => by
      rw [show aeval (algebraMap K L ∘ Sum.elim y a) f = algebraMap K L (aeval (Sum.elim y a) f) from aeval_algebraMap_apply L _ f, map_eq_zero]
    have psImpl : ∀ l, matrixInProof_9 (U 1 g) (rename (auxData l) (map (algebraMap ℤ AlgebraicClosureCarrier) (H l))) := fun l =>
      (((mNePolynomial K (Option κ) Empty (g + 1) (by simp; omega)).2.2.1 _ (xLePow g.le_succ (CoeffWeightedHomogeneousComponent l))).mono (by omega)).supportEqAlgebraMap (by omega) (injectiveSimpAll l)
    obtain ⟨p, pp, s, le, hp⟩ := cmp L (κ ⊕ σ) Empty (U 1 g) (by rw [Fintype.card_empty]; omega)
      {w | ∀ l, aeval w (rename (auxData l) (map (algebraMap ℤ AlgebraicClosureCarrier) (H l))) = 0} (algebraMap K L ∘ Sum.elim y a)
      (fun z z' e h l => (e _ (psImpl l)).1 (h l)) fun l => (ev _).2 ((aevalIdentity_323 _ l _).trans ((aeval_map_algebraMap AlgebraicClosureCarrier _ _).trans (expSym_6 l)))
    obtain ⟨z, rfl⟩ := (gp _).1 p pp
    have e : colLeSpan AlgebraicClosureCarrier z = colLeSpan AlgebraicClosureCarrier (Sum.elim y a) := le_antisymm (fun f m => (ev f).1 (le m)) (IdealSpanCondition_3.min (z := Sum.elim y a) i
      (H := fun l => map (algebraMap ℤ AlgebraicClosureCarrier) (H l))
      (fun l e => H0 l (map_injective _ (algebraMap ℤ AlgebraicClosureCarrier).injective_int (e.trans (map_zero _).symm))) (colLeSpan AlgebraicClosureCarrier z) (hp z (subgroupInProof_4.self z))
      fun f m => (ev f).1 (le m))
    have u : U 1 g ≤ U 20 (U 1 g) := xBound_3 _ _
    exact ((idsInProof K (κ ⊕ σ) σ (U 20 (U 1 g)) (by omega)).1 (Sum.elim y a) a ⟨by omega, e ▸ s⟩
      fun l => subringInProof_160 (Sum.elim y a) (by omega) (.inr l)).mono (matrixInProof_45 (matrixInProof_45 (c := 21) le_rfl))
  · choose H H0 HdImpl expSym_6 using h
    have u : U 1 g ≤ U 11 g := monotoneLe
    exact ((idsInProof K (κ ⊕ σ) σ (U 11 g) (by omega)).2.2.2.1 (Sum.elim y a) .inr (powMemIdeal mNePolynomial minimalPrimesInProof factorialBound (by omega) c' (fun l => rename (auxData l) (H l))
      (fun l => (totalDegree_rename_le _ _).trans (HdImpl l)) _ (fun l => (aevalIdentity_323 _ l _).trans (expSym_6 l))
        fun p _ hH le => IdealSpanCondition_3.min (z := Sum.elim y a) i H0 p hH le)).mono (matrixInProof_45 le_rfl)
  · have s := (idsInProof K σ (Option κ) (U 1 g) (by rw [Fintype.card_option]; omega)).1 a (fun o => o.elim (a l) y) (h.mono (by omega)) (by
      rintro (_ | t)
      · exact subringInProof_160 a (by omega) l
      · obtain ⟨j, e⟩ := r ⟨t, rfl⟩
        have := subringInProof_160 a (g := U 1 g) (by omega) j
        rw [e] at this
        exact this)
    refine ⟨(by omega : card κ ≤ U 1 g).trans monotoneLe, monotoneInProof_8 (g := U 1 (U 35 (U 1 g))) (matrixInProof_45 (matrixInProof_45 (c := 36) le_rfl))
      ((mNePolynomial K (Option κ) Empty (U 35 (U 1 g)) (by simpa using s.1)).2.2.2.2.2.1 _ (by_contra fun z => ?_))⟩
    refine (i.option_iff_transcendental (a l)).1 (algebraicIndependent_iff.2 fun P e => ?_) (isAlgebraic_adjoin_iff.1 (proveClosedDistanceConstraintsIff.1 m))
    exact s.2.le (J := ⊥) (fun P e psImpl => by_contra fun n => z ⟨P, n, psImpl, e⟩) e

end BoundedComplexity.K
