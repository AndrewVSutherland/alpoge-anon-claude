import P.PureShimuraVarieties.ProjectiveEmbeddings.MaximalCondition
import P.PureShimuraVarieties.ProjectiveEmbeddings.IsHomogeneousEqEval
import P.PureShimuraVarieties.ProjectiveEmbeddings.IsPrimeMkFin
import P.PureShimuraVarieties.ProjectiveEmbeddings.InvNeZeroDivEqInvMul

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding.repEqZero
open MvPolynomial Set SubdomainZilberPink.DiffContDiffOnDifferentiableOnData SiegelModularVarieties.AlgebraicIndependentEquivCardinalTheory
open SiegelModularVarieties.F (mulEqSum MvPolynomialRenameCondition idealMvPolynomial_5 submoduleMatrix_9 isHomogeneousIdentity mvPolynomialIsHomogeneous_3 existsDifferentiableOnMetric)
variable {κ : Type} {w c : ℕ}
theorem finrankBound_2 [Fintype κ] (k1Impl : submoduleMatrix_9) {P : Ideal (MvPolynomial κ ℂ)} (p : P.IsPrime) {j : Fin w → κ} (i : MvPolynomialRenameCondition P j)
    (h : ∀ k, ¬ MvPolynomialRenameCondition P (Fin.cons k j : Fin (w + 1) → κ)) : mulEqSum P ≤ w := by
  obtain ⟨f, g⟩ := ((k1Impl _ P p).1 _).1 le_rfl
  have injectiveIdentity := Ideal.Quotient.mkₐ_surjective ℂ P
  simp only [aEqZero_3] at i h g
  generalize Ideal.Quotient.mkₐ ℂ P = π at injectiveIdentity i h g
  have b := i.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun x => by
    obtain ⟨x, rfl⟩ := injectiveIdentity x
    induction x using MvPolynomial.induction_on with
    | C a =>
      rw [show π (C a) = algebraMap ℂ _ a from π.commutes a]
      exact isAlgebraic_algebraMap (⟨_, Subalgebra.algebraMap_mem _ a⟩ : Algebra.adjoin ℂ (range fun i => π (X (j i))))
    | add x y u v => rw [map_add]; exact u.add v
    | mul_X x k u =>
      rw [map_mul]
      refine u.mul (by_contra fun n => h k ?_)
      exact (algebraicIndependent_equiv' (_root_.finSuccEquiv w) (funext fun l => l.cases rfl fun _ => rfl)).2
        ((i.option_iff_transcendental _).2 n)⟩
  have := g.cardinalMk_le_trdeg
  rw [← b.cardinalMk_eq_trdeg, Cardinal.mk_fin, Cardinal.mk_fin] at this
  exact_mod_cast this
theorem evalIdentity_477 (F : MvPolynomial κ ℂ) (c₀ : κ) {N : ℕ} (h : F.totalDegree ≤ N) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 + N) ∧
    ∀ x : κ → ℂ, eval x Q = 0 ↔ (x c₀ ≠ 0 → eval (fun c => x c / x c₀) F = 0) := by
  have q : (∑ i ∈ Finset.range (F.totalDegree + 1), X c₀ ^ (N - i) * homogeneousComponent i F).IsHomogeneous N :=
    IsHomogeneous.sum _ _ _ fun i u => by
      simpa [(Nat.lt_succ_iff.1 (Finset.mem_range.1 u)).trans h] using ((isHomogeneous_X ℂ c₀).pow (N - i)).mul
        (homogeneousComponent_isHomogeneous i F)
  refine ⟨_, (isHomogeneous_X ℂ c₀).mul q, fun x => ?_⟩
  rw [map_mul, eval_X, mul_eq_zero, or_iff_not_imp_left]
  refine imp_congr_right fun u => (hdivImpl q u x).symm.trans ?_
  conv_rhs => rw [← sum_homogeneousComponent F]
  simp [u]

theorem asIdealEqP : intCard_2 := fun v A κ _ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ M S h δ => by
  classical
  obtain ⟨c, h⟩ := h (δ + 1)
  refine ⟨1 + (Fintype.card κ + 1) * c, fun V cut W w => ?_⟩
  obtain ⟨-, -, -, -, N⟩ := v.n1 A X (isHomogeneousIdentity θ) (v.kroneckerMapEqTrace A κ X θ 𝒯 M).1
  have comapIffValuation : SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity θ) V := let ⟨T, a, e⟩ := cut; ⟨(fun P x => eval (θ x) P) '' T, by
    rintro _ ⟨P, m, rfl⟩; exact ⟨δ, P, a P m, fun _ => trivial, rfl⟩, by simp only [e, forall_mem_image]⟩
  obtain ⟨s, T, hT, e⟩ := ((v.k3 A κ X θ).1 V comapIffValuation).1
  obtain ⟨K, toSubringInProof, isNonarchimedeanFactorial, hToSubringFlipCondition, flipCondition⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ ζ ∈ K ∧ Subfield.closure (s : Set ℂ) ≤ K := by
    have := countableSubfield (insert ζ s)
    have l : ∀ x ∈ insert ζ s, x ∈ (algebraicClosure (Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ)) ℂ).toSubfield := fun x u =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, Subfield.subset_closure u⟩ : Subfield.closure _))
    exact ⟨_, countableAlgebraicClosure _, isAlgClosedAlgebraicClosure _, l ζ (Finset.mem_insert_self _ _),
      Subfield.closure_le.2 fun x u => l x (Finset.mem_insert_of_mem u)⟩
  replace hT : T ⊆ mvPolynomialIsHomogeneous_3 θ K := fun f u => let ⟨k, P, a, b, d⟩ := hT u; ⟨k, P, a, fun m => flipCondition (b m), d⟩
  obtain ⟨-, a3, b3Impl⟩ := v.p3Impl A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ M S
  have b2Impl := (v.p2 A κ X θ 𝒯 M).2 (S.sub X S.top).2 K isNonarchimedeanFactorial
  have matrixIdentity_5 : ∀ p ∈ X, p ∈ SiegelModularVarieties.F.detLog X θ K p := fun p u => ⟨u, fun _ _ h => h⟩
  obtain ⟨p, m, l⟩ := (v.p2 A κ X θ 𝒯 M).1 W K w.1 (countable_coe_iff.1 toSubringInProof)
  have wxImpl : W ⊆ X := fun x u => (w.1.1.choose_spec.2.le u).1
  have pxImpl := wxImpl m
  have lw : SiegelModularVarieties.F.detLog X θ K p = W := by_contra fun n => by
    have lt : W ⊂ SiegelModularVarieties.F.detLog X θ K p := lt_of_le_of_ne l (Ne.symm n)
    have h1 := w.2.2 _ (b2Impl p pxImpl).1 lt fun x u => e.superset ⟨u.1, fun f k => u.2 f (hT k) ((e.subset (w.2.1 m)).2 f k)⟩
    have h4 := (N W w.1).2 _ (b2Impl p pxImpl).1 lt
    rw [(a3 K isNonarchimedeanFactorial p pxImpl).2 W m l, (a3 K isNonarchimedeanFactorial p pxImpl).2 _ (matrixIdentity_5 p pxImpl) subset_rfl] at h1
    omega
  obtain ⟨c₀, (c0 : θ p c₀ ≠ 0)⟩ := Function.ne_iff.1 (M.ne p pxImpl)
  obtain ⟨r1, r2⟩ := (b2Impl p pxImpl).2 c₀ c0
  rw [lw] at r1 r2
  have matrixCons : ∀ q ∈ X, SiegelModularVarieties.F.detLog X θ K q = W → θ q c₀ ≠ 0 → ∀ j : Fin (SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) W) → κ, AlgebraicIndependent K (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ q ∘ j) →
      ¬ SiegelModularVarieties.F.ClosedConditionDimCondition X θ sp {τ ∈ V | ∀ i, θ τ (j i) = SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ q (j i) * θ τ c₀} q := by
    rintro q u rfl c1 j
    exact v.mulVecAddMulVecSmul A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ M S K toSubringInProof isNonarchimedeanFactorial V ⟨T, hT, e⟩ q u w c₀ j c1
  have mvPolynomialIff := fun W (u : SiegelModularVarieties.F.Subvariety X (isHomogeneousIdentity θ) W) (m : p ∈ W) => And.intro (((v.k2Impl A κ X θ 𝒯 M).2 c₀).1 W u ⟨p, m, c0⟩).1
    ((v.kroneckerMapEqTrace A κ X θ 𝒯 M).2 W c₀ u ⟨p, m, c0⟩)
  obtain ⟨p1, p2⟩ := mvPolynomialIff W w.1 m
  obtain ⟨j, hj⟩ := ((v.k1Impl _ _ p1).1 _).1 p2.le
  have analyticAtEqDet := p2.trans_le (v.k1Impl _ _ p1).2.1
  replace N := (N W w.1).2
  clear p2 a3
  generalize SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) W = d at j hj analyticAtEqDet N matrixCons r2
  have R := totalDegreeEqZero_2 (w := d) (c := c) K (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ p) fun j i => by
    obtain ⟨e0, e1, e2⟩ := countableLeIntermediateField K (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ p ∘ j)
    generalize (IntermediateField.adjoin K (range (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ p ∘ j))).toSubfield = E at e0 e1 e2
    have al : ∀ k, SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ p k ∈ algebraicClosure E ℂ := fun k => aMemAlgebraicClosure_2 _
      (fun y u => isAlgebraic_algebraMap (⟨y, e1 u⟩ : E)) e2 i _ fun u => d.not_succ_le_self ((r2 _).2 ⟨Fin.cons k j, by rwa [Fin.comp_cons]⟩)
    obtain ⟨n, σ, s1, -, ⟨L, l1, l2Impl, expLeNorm⟩, s2⟩ := (v.a2 E e0).2.2 κ (θ p) (M.ne p pxImpl) fun a b => mem_algebraicClosure_iff.1
      (by rw [← div_div_div_cancel_right₀ c0]; exact div_mem (al b) (al a))
    refine ⟨L, l1, l2Impl.trans ?_, expLeNorm c₀⟩
    choose q cjImpl _ using fun i => S.overSpec (σ i) (s1 i ζ (e1 hToSubringFlipCondition)) p pxImpl
    have natDegreeEqEval : ∀ i i', SiegelModularVarieties.IdealIndRenameBindData (θ (q i)) (θ (q i')) → i = i' := fun i i' u => s2 i i' (cardOneNeZero (cjImpl i).2.2 u (cjImpl i').2.2)
    have := h _ (CommuteDiagonalDiagonalMapTheory.ringHomBound M.ne cut c₀ j fun i => SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ p (j i)) (Finset.univ.image q) (fun x u => ?_) fun x u y u' z => ?_
    · rwa [Finset.card_image_of_injective _ fun i i' u => natDegreeEqEval i i' ⟨1, one_ne_zero, by rw [u, one_smul]⟩, Finset.card_fin] at this
    · obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 u
      obtain ⟨c1, t⟩ := invNeZeroDivEqInvMul (cjImpl i').2.2 c0
      have tiImpl : ∀ k, SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (q i') (j k) = SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ p (j k) := fun k => (t (j k)).trans (s1 i' _ (e2 k))
      have lq := (((b3Impl _ (s1 i' ζ (e1 hToSubringFlipCondition))).2 p _ (cjImpl i')).2 K fun y u => s1 i' y (e1 u)).1.trans lw
      have := matrixCons _ (cjImpl i').2.1 lq c1 j (by rwa [show SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (q i') ∘ j = SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ p ∘ j from funext tiImpl])
      simp only [tiImpl] at this
      exact ⟨⟨w.2.1 (lq.le (matrixIdentity_5 _ (cjImpl i').2.1)), fun k => ((congrArg (· * _) (tiImpl k).symm).trans (div_mul_cancel₀ _ c1)).symm⟩, this⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 u
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 u'
      rw [natDegreeEqEval i i' z]
  rw [← r1] at R
  choose F pairIdentity f1 f2 using pMembership v.k1Impl p1 hj R
  choose Q q1Impl q2Impl using fun k => evalIdentity_477 (rename (Fin.cons k j : Fin (d + 1) → κ) (F k)) c₀ ((totalDegree_rename_le _ _).trans
    ((f1 k).trans (Nat.mul_le_mul_right c (Nat.succ_le_succ analyticAtEqDet))))
  refine ⟨_, ⟨range Q, forall_mem_range.2 q1Impl, rfl⟩, ⟨w.1, fun x u => ⟨wxImpl u, forall_mem_range.2 fun k => (q2Impl k _).2 fun z =>
    f2 k _ ⟨x, ⟨u, z⟩, rfl⟩⟩⟩, fun W' u t => by_contra fun n => ?_⟩
  obtain ⟨p3Impl, primrecGtPair⟩ := mvPolynomialIff W' u.1 (t m)
  refine (N W' u.1 ⟨t, n⟩).not_ge (primrecGtPair.trans_le (finrankBound_2 v.k1Impl p3Impl (j := j) (fun R z => hj R fun _ ⟨x, y, e⟩ => z _ ⟨x, ⟨t y.1, y.2⟩, e⟩)
    fun k z => pairIdentity k (z _ ?_)))
  rintro _ ⟨x, y, rfl⟩
  exact (q2Impl k _).1 ((u.2 y.1).2 _ ⟨k, rfl⟩) y.2
end PureShimura.ProjectiveEmbedding.repEqZero
