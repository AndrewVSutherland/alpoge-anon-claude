import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletionContainsSpecial
import P.PureShimuraBounds.AlgebraicPointConditions.EvalEqZero
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraBounds.ZariskiClosureBounds.ColLeSpan
import P.PureShimuraBounds.ZariskiClosureBounds.Range

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q.LcoeffApplyLcoeffTheory
open MvPolynomial PureShimuraBounds PureShimuraBounds.AlgebraicNumbersMatrixIntermediate
variable {κ : Type} [Fintype κ] {R : ℕ} {η : ℂ}
attribute [local irreducible] PureShimuraBounds.A

theorem coeffGt (h : AlgImpl R η) : IsAlgebraicSubringCondition R η := by
  obtain ⟨P, p0, ⟨d, s⟩, e⟩ := h
  have u : ∀ m : Unit →₀ ℕ, Finsupp.single () (m ()) = m := fun m => Finsupp.ext fun _ => Finsupp.single_eq_same
  have c : ∀ i, (∑ m ∈ P.support, Polynomial.monomial (m ()) (P.coeff m)).coeff i = P.coeff (Finsupp.single () i) := fun i => by
    refine (map_sum (Polynomial.lcoeff ℤ i) _ _).trans ((Finset.sum_eq_single (Finsupp.single () i) (fun m _ n => ?_) fun n => ?_).trans ?_)
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, if_neg]
      rintro rfl
      exact n (u m).symm
    · rw [notMem_support_iff.1 n, map_zero, map_zero]
    · simp
  refine ⟨∑ m ∈ P.support, Polynomial.monomial (m ()) (P.coeff m), fun z => p0 (MvPolynomial.ext _ _ fun m => ?_),
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => (c i).trans (by_contra fun n => ?_), fun i => (c i).symm ▸ s _, ?_⟩
  · have := c (m ())
    rw [z, u] at this
    simpa using this.symm
  · have := AckLeAckLtAckRightTheory.aevalLeDegree d (mem_support_iff.2 n) ()
    rw [Finsupp.single_eq_same] at this
    omega
  · rw [aeval_def, eval₂_eq'] at e
    simpa using e
theorem detEqZero {x x' : κ → ℂ} {P : MvPolynomial κ ℂ} (l : 1 ≤ R) (e : Eqv intermediateFieldInProof_2 R () x () x') (h : matrixInProof_9 R P) : eval x P = 0 ↔ eval x' P = 0 := by
  have k : ∀ x : κ → ℂ, ev x (rename (fun i => (i, ())) P : MvPolynomial (κ × Unit) ℂ) = eval x P := fun x => eval_rename _ _ _
  have := e _ 0 (matrixRename (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h) ⟨Nat.zero_le _, fun _ => AckLeAckLtAckRightTheory.subringCard l⟩
  rwa [k, k, ev, ev, map_zero, map_zero] at this
theorem matrixEqAeval_2 (b : ContainsSpecialLinearImpl R) (c : Fintype.card κ ≤ R) (a : IsAlgebraicSubringCondition R η) {P : MvPolynomial (Option κ) ℤ} (h : TotalDegreeCondition R P) :
    ∃ Q, matrixInProof_9 (A 2 R) Q ∧ ∀ x, eval x Q = aeval (fun o => o.elim η x) P := by
  refine ⟨bind₁ (fun o => o.elim (C η) X) (map (algebraMap ℤ ℂ) P), matrixInProof_151 (AckLeAckLtAckRightTheory.matrixBind (R := A (0 + 1) R) (ValInvImpTheory.powIdentity_2 c)
    (Fintype.card_option.trans_le (ValInvImpTheory.ad b (ValInvImpTheory.powIdentity_2 c) (ValInvImpTheory.coeffEqSupport b (by decide)))) (ValInvImpTheory.coeffEqSupport b (by decide)) (fun o => ?_)
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans (ValInvImpTheory.powIdentity_2 h.1), fun m => ?_⟩) ((AckLeAckLtAckRightTheory.powBoundUnfold (ValInvImpTheory.factorialBound b)).trans ValInvImpTheory.addIdentity_4.le), fun x => ?_⟩
  · cases o
    exacts [AckLeAckLtAckRightTheory.matrixMvPolynomial_4 (impOfNatLe a (ValInvImpTheory.powIdentity_2 le_rfl)), matrixMvPolynomial_2 (ValInvImpTheory.coeffEqSupport b (by decide)) _]
  · rw [coeff_map]
    exact impOfNatLe (AckLeAckLtAckRightTheory.subringInProof_14 (h.2 m) (le_trans (by decide) b)) (ValInvImpTheory.powIdentity_2 le_rfl)
  · exact (aeval_bind₁ x _ _).trans ((aeval_map_algebraMap ℂ _ _).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp)))
theorem snd {S : (κ → ℂ) → Prop} (l : 1 ≤ R) (d : ElimCardValuationSubringCondition R S) : ElimCardValuationSubringCondition R fun w : Unit × (κ → ℂ) => S w.2 :=
  fun _ w _ w' u => d () _ () _ fun P Q a b => by
    let e : κ × Unit → Empty ⊕ κ × Unit := .inr
    have v : ∀ (w : Unit × (κ → ℂ)) P, ev (K := ℂ) w (rename e P) = ev (K := ℂ) w.2 P := fun w P => eval_rename e _ P
    rw [← v, ← v, ← v, ← v]
    exact u _ _ (matrixRename l Sum.inr_injective a) (matrixRename l Sum.inr_injective b)

theorem zeroLocusGt : DifferentiableCondition_2 := fun κ _ R b c => ⟨fun η 𝓔 a h _ x _ x' e u P p s s0 => by
  obtain ⟨Q, q1Impl, q2Impl⟩ := matrixEqAeval_2 b c (coeffGt a) (h P p)
  have l : 1 ≤ A 9 R := ValInvImpTheory.coeffEqSupport b (by decide)
  replace q1Impl : matrixInProof_9 (A 9 R) Q := matrixInProof_151 q1Impl (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))
  refine (q2Impl _).symm.trans ((aevalNeIdeal Q x').2 (fun n k => (detEqZero l e ⟨(homogeneousComponent_isHomogeneous n Q).totalDegree_le.trans
    (k.trans q1Impl.1), fun m => ?_⟩).1 ((aevalNeIdeal Q x).1 (fun s s0 => (q2Impl _).trans (u P p s s0)) n k)) s s0)
  rw [coeff_homogeneousComponent]
  split_ifs
  exacts [q1Impl.2 m, AckLeAckLtAckRightTheory.subringCard l], fun S d => by
  have id := ((K.ForAllDataInProof.colLeSpan Unit κ R _ () b (Nat.zero_le _) c (snd (le_trans (by decide) b) d)).2 _ (Or.inl rfl)).2 (·.elim)
  obtain ⟨-, -, ζ, a1, -, -, a3, -⟩ := K.ForAllDataInProof.detIdentity_2 (A 9 R) {z | IsAlgebraicSubringCondition (A 9 R) z} (ValInvImpTheory.factorialBound b) fun _ h => h
  have e : A 1 (A 9 R) ≤ A 10 R := ValInvImpTheory.addIdentity_4.le
  choose H h1 h2 using fun g : {f ∈ vanishingIdeal ℂ {x | S x} | matrixInProof_9 (A 9 R) f} => finrankIdentity_2 K.ForAllDataInProof.denIsIntegral a3 (R := A 20 R)
    (ValInvImpTheory.up (ValInvImpTheory.ad b e (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)))) (ValInvImpTheory.up (ValInvImpTheory.evalGtIdentity b (ValInvImpTheory.traceEqZero b e) (ValInvImpTheory.up e))) g.2.2
  refine ⟨ζ, algebraMapEqZero_3 (impOfNatLe a1 (ValInvImpTheory.up e)), Set.range H, Set.forall_mem_range.2 h1, fun x => ?_⟩
  simp only [Set.forall_mem_range, h2]
  exact ⟨fun h f z => (id.le.trans (Ideal.span_le.2 fun g m => h ⟨g, m⟩) : _ ≤ RingHom.ker (eval x)) z, fun h g => h g g.2.1⟩⟩
end MixedShimuraBounds.Q.LcoeffApplyLcoeffTheory
