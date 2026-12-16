import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.NumberFieldDescent.KerLiftTail
import P.TranscendenceValuations.DescentWindows.DisjSumEquivMapOfInjective
import P.TranscendenceValuations.ValuationLemmas.MvPolynomialEqMul
set_option autoImplicit false

namespace SmallPointsDescent.M.P
end SmallPointsDescent.M.P
namespace SmallPointsDescentNumberField.M.P
open SmallPointsDescent SmallPointsDescent.M.P
variable [matrixInProof_40]
open MvPolynomial IntermediateField ValuationHeightToolkit FunctionFieldHeights UniformBoundedness EffectiveElimination Arithmetic.V.EffectiveForm EffectiveElimination.B.Z SmallPointsDescentNumberField.M.K
open EffectiveElimination.C (vEqZero)
attribute [local irreducible] EffectiveElimination.iteratedTower

theorem pts : FamIsAlgClosedCondition := fun M κ δ σ Ω _ _ β differentiableOnIdentity I hI q S j m l evalEqZero_3 => by
  classical
  obtain ⟨L, _, _, _, y, tb⟩ := trdegEqCardinal Ω (Fin m × Fin κ)
  have := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  have inj : ∀ i : Fin m, Function.Injective fun p : Fin κ => (i, p) := fun i => Prod.mk_right_injective i
  have o : β (σ.h σ.μ) = 1 := (algebraMap Ω L).injective ((differentiableOnIdentity L).one.trans (map_one _).symm)
  have l' : M + δ + σ.s + σ.d + σ.t ≤ j := l
  have km : κ + 1 ≤ M + 1 := by simpa using Fintype.card_le_of_embedding σ.e
  have c := evalEqZero_3.2.1
  simp only [Fintype.card_fin] at c
  have t1 : 4 * j + 4 ≤ T 11 j := cMFieldProperties 2 0 (.add (.mul (j := 0) .ackBound (.subInProof_2 (xBound_2 0 j))) .ackBound)
  have t2 : T 5 j ≤ T 11 j := unfoldContainsSpecialLinearLe (by omega) le_rfl
  have t3Impl : T 8 (T 11 j) ≤ T 25 j := cMFieldProperties 9 11 (Le.T 8 (j := 0) (.subInProof_2 le_rfl))
  let β' := algebraMap Ω L ∘ β
  obtain ⟨w, finsuppStrictBound, hw⟩ : ∃ w : Fin m → Fin (κ + 1) → L, (∀ i (p : Fin κ), w i p.succ = y (i, p)) ∧ ∀ i, eval (w i) (inrGtEqMatrix (β' ∘ σ.h)) = 0 := by
    choose θ hθ using fun i => pNeNatDegree (tb.1.comp _ (inj i)) (β ∘ σ.h) σ.deg σ.pos o
    exact ⟨fun i => Fin.cons (θ i) _, fun _ _ => rfl, fun i => (aevalEqEval_13 _ _).symm.trans (hθ i)⟩
  let Y := fun i => Sum.elim (β' ∘ S) fun p : Fin κ => w i p.succ
  have iY : ∀ i, AlgebraicIndependent ℚ (Y i) := fun i => by
    convert (evalEqZero_3.1.sumElim_comp (tb.1.comp _ (inj i))).comp _ Sum.swap_leftInverse.injective using 1
    funext t; rcases t with t | p
    exacts [rfl, finsuppStrictBound i p]
  have submoduleInProof_37 : ∀ i, B.FamImpl (T 11 j) (Y i) (Sum.elim β' (w i)) := fun i => ⟨iY i, by simp only [Fintype.card_sum, Fintype.card_fin]; omega, by
    rintro (t | p)
    · obtain ⟨H, a, b, c⟩ := aevalIdentity_7 (algebraMap Ω L) (evalEqZero_3.2.2 t)
      exact evalInProof_2 (f := Option.map .inl) (Option.map_injective Sum.inl_injective)
        ⟨H, a, b, .trans (congrArg (aeval · H) (funext (by rintro (_ | _) <;> rfl))) c⟩ (by omega)
    · exact p.cases (logHeightLeFinrank_2 (β := β') (S := S) ⟨algebraicIndependent_6 _ evalEqZero_3.1, evalEqZero_3.2.1, fun l => aevalIdentity_7 _ (evalEqZero_3.2.2 l)⟩ σ.h σ.deg (differentiableOnIdentity L).one (hw i) (by omega) (by omega))
        fun p => exceptionalInProof_2 (algOfSize_11 (Y i) (.inr p)) (by omega)⟩
  have al : ∀ (E : IntermediateField Ω L) i a g, (∀ p, y (i, p) ∈ E) → AlgOfSize g (Y i) a → IsAlgebraic E a := fun E i a g u h =>
    isAlgebraicInProof_8 (iY i) h (by
      rintro (t | p)
      exacts [⟨algebraMap Ω E (β (S t)), rfl⟩, ⟨⟨_, u p⟩, (finsuppStrictBound i p).symm⟩])
  let E := fun i => algebraicClosure (adjoin Ω (y '' {p | p.1 ≠ i})) L
  have cl : ∀ i, IsAlgClosed (E i) := fun i => (algebraicClosure.isAlgClosure _ L).isAlgClosed
  have G : ∀ i (P : subringInProof_4 κ (E i)), aeval (w i) P = 0 → inrGtEqMatrix ((algebraMap Ω (E i) ∘ β) ∘ σ.h) ∣ P := fun i =>
    gen (E i) L κ _ (w i) (matrixIdentityMatrixEq_4 (K := E i) _ ▸ (differentiableOnIdentity (E i)).vanishingIdealEqIdeal) (funext (finsuppStrictBound i) ▸ algebraicIndependentAlgebraic_3 tb.1 {p | p.1 ≠ i} (inj i) fun _ h => h rfl)
      ((aevalEqEval_13 _ _).trans (hw i))
  let a := fun i l => eval (w i) (inrGtEqMatrix (β' ∘ σ.a l))
  have a0 : ∀ i, a i (σ.e 0) ≠ 0 := fun i z => (differentiableOnIdentity (E i)).del (by
    rw [submoduleInProof_7.SubalgebraCondition, bind₁_X_right, matrixIdentityMatrixEq_4, matrixIdentityMatrixEq_4]
    exact G i _ ((aevalEqEval_13 _ _).trans z))
  let x := fun i l => a i l / a i (σ.e 0)
  have rangeMeasure : ∀ i (p : Fin κ), x i (σ.e p.succ) = w i p.succ := fun i p => by
    obtain ⟨Q, e⟩ := (differentiableOnIdentity L).isTranscendenceBasisEqTrdeg p
    have := congrArg (eval (w i)) e
    rw [map_sub, map_mul, map_mul, eval_X, matrixIdentityMatrixEq_4, matrixIdentityMatrixEq_4, matrixIdentityMatrixEq_4, hw, zero_mul, sub_eq_zero] at this
    exact (div_eq_iff (a0 i)).2 (this.trans (mul_comm _ _))
  have mvPolynomialBound_2 : ∀ i l, AlgOfSize (T 25 j) (Y i) (x i l) := fun i l => exceptionalInProof_2 (B.vanishingIdealIff L _ _ _ _ _ _ (submoduleInProof_37 i) ⟨up (.inl ∘ σ.a l) .inr, up (.inl ∘ σ.a (σ.e 0)) .inr,
    boundedDegree_10 (boundedDegree_13 _ _ (by omega) (by omega)) t2, boundedDegree_10 (boundedDegree_13 _ _ (by omega) (by omega)) t2, (aevalEqEval_14 _ _ _).trans_ne (a0 i), by
      rw [aevalEqEval_14, aevalEqEval_14]; exact mul_div_cancel₀ _ (a0 i)⟩) t3Impl
  refine ⟨L, _, ‹_›, ‹_›, _, x, ⟨fun i => ⟨?_, _, div_self (a0 i)⟩, fun s => ?_⟩, fun i => div_self (a0 i), by simpa only [rangeMeasure, finsuppStrictBound] using tb,
    by simp only [rangeMeasure]; exact mvPolynomialBound_2, fun b z sp h => ?_⟩
  · rw [show x i = (a i (σ.e 0))⁻¹ • a i from funext fun l => div_eq_inv_mul _ _]
    refine mvPolynomialMatrix.subringInProof_3.smul hI.1 (fun P p => mvPolynomialMatrix.pMemI fun n => ?_) _
    obtain ⟨Q, e⟩ := (hI.2 _ n (homogeneousComponent_isHomogeneous n P)).1 (hI.1 P p n)
    have := congrArg (aeval (w i)) e
    simp only [aeval_bind₁, map_mul, matrixIdentityMatrixEq_4, aevalEqEval_13] at this
    exact this.trans (mul_eq_zero_of_left (hw i) _)
  · have := DerivationMvPowerSeriesCondition.rangeEqCardinal (tb.1.comp (fun p : s × Fin κ => (p.1.1, p.2)) (Subtype.val_injective.prodMap Function.injective_id))
    refine Eq.trans (le_antisymm (DerivationMvPowerSeriesCondition.submatrixLeTrace ?_) (DerivationMvPowerSeriesCondition.submatrixLeTrace ?_)) (this.trans (by simp))
    · rintro _ ⟨i, u, l, rfl⟩
      exact al _ i _ _ (fun p => subset_adjoin _ _ ⟨(⟨i, u⟩, p), rfl⟩) (mvPolynomialBound_2 i l)
    · rintro _ ⟨p, rfl⟩
      exact DerivationMvPowerSeriesCondition.isAlgebraicIffAlgebraicClosure (subset_adjoin _ _ ⟨_, p.1.2, _, ((rangeMeasure _ _).trans (finsuppStrictBound _ _)).symm⟩)
  choose w' h1 h2 h3 using h
  simp only [matrixIdentityMatrixEq_4] at h1 h2 h3
  have k : ∀ s : Finset (Fin m), Specialises (Sum.elim β' fun p : Fin m × Fin (κ + 1) => if p.1 ∈ s then w p.1 p.2 else 0)
      (Sum.elim b fun p => if p.1 ∈ s then w' p.1 p.2 else 0) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine isHomogeneousEqEval (v := β') (fun f e => sp f ((map_eq_zero (algebraMap Ω L)).1 ((polynomialIdentity_3 _ _ _).trans e))) ?_
      rintro (t | p)
      exacts [⟨X t, 1, by simp, by simp, by simp⟩, ⟨0, 1, by simp, by simp, by simp⟩]
    | insert i s n ih =>
      obtain ⟨v, e⟩ : ∃ v : Fin m × Fin (κ + 1) → E i, ∀ p, (v p : L) = if p.1 ∈ s then w p.1 p.2 else 0 := ⟨fun p => ⟨if p.1 ∈ s then w p.1 p.2 else 0, by
        split_ifs with u
        exacts [mem_algebraicClosure_iff.2 (al _ p.1 _ _ (fun r => subset_adjoin _ _ ⟨(p.1, r), fun o : p.1 = i => n (o ▸ u), rfl⟩)
          ((submoduleInProof_37 p.1).2.2 (.inr p.2))), zero_mem _]⟩, fun _ => rfl⟩
      have e' : algebraMap (E i) L ∘ Sum.elim (algebraMap Ω (E i) ∘ β) v = Sum.elim β' fun p => if p.1 ∈ s then w p.1 p.2 else 0 :=
        funext (Sum.rec (fun _ => rfl) e)
      have := specialisesElim (v := Sum.elim (algebraMap Ω (E i) ∘ β) v) (fun f z => ih f (by rw [← e', ← polynomialIdentity_3, z, map_zero])) (.inl ∘ σ.h) σ.deg
        (differentiableOnIdentity (E i)).one (G i) (h1 i)
      rw [e'] at this
      refine isHomogeneousEqEval this ?_
      rintro (t | ⟨l, p⟩)
      · exact ⟨X (.inr (.inl t)), 1, by simp, by simp, by simp⟩
      rcases eq_or_ne l i with rfl | u
      exacts [⟨X (.inl p), 1, by simp, by simp, by simp⟩, ⟨X (.inr (.inr (l, p))), 1, by simp, by simp [u], by simp [u]⟩]
  have k := k Finset.univ
  simp only [Finset.mem_univ, if_true] at k
  refine isHomogeneousEqEval k ?_
  rintro (t | ⟨i, l⟩)
  · exact ⟨X (.inl t), 1, by simp, by simp [β'], by simp⟩
  · refine ⟨up (.inl ∘ σ.a l) fun p => .inr (i, p), up (.inl ∘ σ.a (σ.e 0)) fun p => .inr (i, p), ?_⟩
    simp only [aevalEqEval_14]
    exact ⟨h2 i, mul_div_cancel₀ _ (a0 i), (h3 i l).symm⟩

end SmallPointsDescentNumberField.M.P
