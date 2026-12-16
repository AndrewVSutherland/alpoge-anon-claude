import P.TranscendenceValuations.CurveOrbitPoints.EvalElimCondition
import P.TranscendenceValuations.CurveOrbitPoints.TransitionMap2
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial hiding funext
open Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
noncomputable section

theorem ultrafilterEventuallyImpMap {p q : ℕ → Prop} (h : (∀ᶠ n in filterInProof_6, p n) → ∀ᶠ n in filterInProof_6, q n) : ∀ᶠ n in filterInProof_6, p n → q n :=
  Ultrafilter.eventually_imp.2 h
namespace SequenceOfBlowups_2
variable {δ : ℕ} (S : SequenceOfBlowups_2 δ) {τ τ' : Type}
theorem inlIdentityIff_3 {R : Finset (MvPolynomial ContainsSpecialLinearCardCondition_6 S.AlgebraicClosureMvPolynomialCarrier)} {y : Fin 3 → Q} {s : Fin 2 → Q} :
    AevalMatrixCondition R y s ↔ ∀ᶠ n in filterInProof_6, EvalElimCondition R (S.comapIffValuation_2 n) (inlIdentity n y) (inlIdentity n s) := by
  unfold EvalElimCondition
  rw [eventually_all_finset]
  refine forall₂_congr fun P _ => S.aevalIffEval.trans (eventually_congr (.of_forall fun n => ?_))
  rw [show inlIdentity n (Sum.elim y s) = Sum.elim (inlIdentity n y) (inlIdentity n s) from funext fun i => by cases i <;> rfl]
theorem inlIdentityEqEval [Finite τ'] (y : τ → Q) (A : τ' → MvPolynomial τ S.AlgebraicClosureMvPolynomialCarrier) :
    ∀ᶠ n in filterInProof_6, inlIdentity n (fun i => aeval y (A i)) = fun i => eval (inlIdentity n y) (S.comapIffValuation_2 n (A i)) :=
  (eventually_all.2 fun i => S.aevalEqEval_9 y (A i)).mono fun _ => funext
theorem coeffMemF {G : MvPolynomial τ S.AlgebraicClosureMvPolynomialCarrier} {n : ℕ} {F : IntermediateField ℚ AlgebraicClosureCarrier}
    (h : ∀ a ∈ G.coeffs, residueEqZero (a : Q) n ∈ F) (α : τ →₀ ℕ) : (S.comapIffValuation_2 n G).coeff α ∈ F := by
  rw [comapIffValuation_2, aevalIdentityEqSupport_2]
  split_ifs with q
  · rw [coeff_map]
    exact h _ (coeff_mem_coeffs α fun z => mem_support_iff.1 q (by rw [coeff_map, z, map_zero]))
  · exact zero_mem _
theorem algebraMapElim_2 {P : MvPolynomial ContainsSpecialLinearCardCondition_6 S.AlgebraicClosureMvPolynomialCarrier} {e : ℕ × ℕ} (h : IsWeightedHomogeneousElimCondition_2 P e) (n : ℕ) : IsWeightedHomogeneousElimCondition_2 (S.comapIffValuation_2 n P) e :=
  fun _ a => h.map (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) (coeffNeZero_7 a)
theorem elimMemRange (n : ℕ) (j : ℤ) (t : Fin 2 → (S.d n).K) (i : ContainsSpecialLinearCardCondition_6) :
    Sum.elim (mvPolynomialEqAeval (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t) i ∈ (S.d n).σ.range := by
  cases i
  exacts [⟨_, (evalEqAeval _ _ _).symm⟩, ⟨_, rfl⟩]
end SequenceOfBlowups_2

theorem prePos : AevalConditionCondition_8 := fun pp δ S f hf j l ψ R A e arithmeticActionIdentity_3 hA hY => by
  classical
  obtain ⟨B, k, pre⟩ := sumEqZero_24 pp arithmeticActionIdentity_3.pos.2
  choose! ePImpl hP using arithmeticActionIdentity_3.hMem_15
  obtain ⟨c, E, ext, mem⟩ := S.fin (Finset.univ.biUnion fun i : Fin 2 => (ψ.F i).coeffs ∪ (A i).coeffs)
  obtain ⟨n₀, num⟩ := addLePow_123 (R.sup fun P => (ePImpl P).1) B c k e.1 e.2
  have h0 : ∀ y : Fin 3 → Q, ∀ᶠ n in filterInProof_6, inlIdentity n ((f.pow l).eNNRealIdentity y) = ((S.d n).f.up (S.d n).σ)^[l] (inlIdentity n y) := fun y =>
    ((S.inlIdentityEqEval y (f.pow l).F).and (hf.pow l)).mono fun _ a => a.1.trans (a.2 _)
  have h1 : ∀ᶠ n in filterInProof_6, ∀ z : ContainsSpecialLinearCardCondition_6 → AlgebraicClosureCarrier, EvalElimCondition R (S.comapIffValuation_2 n) (z ∘ .inl) (z ∘ .inr) →
      EvalElimCondition R (S.comapIffValuation_2 n) (((S.d n).f.up (S.d n).σ)^[l] (z ∘ .inl)) fun i => eval (z ∘ .inr) (S.comapIffValuation_2 n (ψ.F i)) :=
    filterInProof_18 fun z : ContainsSpecialLinearCardCondition_6 → Q => ultrafilterEventuallyImpMap fun q => by
      filter_upwards [S.inlIdentityIff_3.1 (arithmeticActionIdentity_3.transferBind (z ∘ .inl) (z ∘ .inr) (S.inlIdentityIff_3.2 q)), h0 (z ∘ .inl),
        S.inlIdentityEqEval (z ∘ .inr) ψ.F] with n a b c
      exact (congrArg₂ (EvalElimCondition R (S.comapIffValuation_2 n)) b c).mp a
  have h2 : ∀ᶠ n in filterInProof_6, ∀ z : ContainsSpecialLinearCardCondition_6 → AlgebraicClosureCarrier, (∀ s, EvalElimCondition R (S.comapIffValuation_2 n) (((S.d n).f.up (S.d n).σ)^[l] (z ∘ .inl)) s) →
      EvalElimCondition R (S.comapIffValuation_2 n) (z ∘ .inl) (z ∘ .inr) := filterInProof_18 fun z : ContainsSpecialLinearCardCondition_6 → Q => ultrafilterEventuallyImpMap fun q =>
    S.inlIdentityIff_3.1 (arithmeticActionIdentity_3.base' (z ∘ .inl) (z ∘ .inr) fun s => S.inlIdentityIff_3.2 ((q.and (h0 (z ∘ .inl))).mono fun n a =>
      (congrArg (EvalElimCondition R (S.comapIffValuation_2 n) · _) a.2).mpr (a.1 _)))
  have h3 : ∀ᶠ n in filterInProof_6, ∀ s : Fin 2 → AlgebraicClosureCarrier, (∀ i, eval s (S.comapIffValuation_2 n (ψ.F i)) = 0) → s = 0 :=
    filterInProof_18 fun s : Fin 2 → Q => ultrafilterEventuallyImpMap fun q => by
      obtain rfl : s = 0 := by_contra fun s0 => ψ.valueNeZero_29 s0 (funext fun i =>
        S.aevalIffEval.2 (q.mono fun _ a => a i))
      exact cardInProof_23.mono fun _ a => funext fun _ => a
  have h4 : ∀ᶠ n in filterInProof_6, ∀ z : ContainsSpecialLinearCardCondition_6 → AlgebraicClosureCarrier, (∃ t ∈ (S.d n).C.X (S.subMembership n j),
      z = Sum.elim (mvPolynomialEqAeval (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)) →
      EvalElimCondition R (S.comapIffValuation_2 n) (z ∘ .inl) fun i => eval z (S.comapIffValuation_2 n (A i)) := filterInProof_18 fun z : ContainsSpecialLinearCardCondition_6 → Q => ultrafilterEventuallyImpMap fun q => by
    let z' : ContainsSpecialLinearCardCondition_6 → S.AlgebraicClosureMvPolynomialCarrier := fun i => ⟨z i, S.aMemAlgebraicClosure_3 (q.mono fun n ⟨t, _, a⟩ => by
      have := S.elimMemRange n j t i
      rwa [← a] at this)⟩
    have w := (algebraMapIff_15 (L := Q)).2 (hY z' q)
    rw [show (fun i => algebraMap S.AlgebraicClosureMvPolynomialCarrier Q (eval z' (A i))) = fun i => aeval z (A i) from
      funext fun i => S.evalEqPolynomial z' (A i)] at w
    exact ((S.inlIdentityIff_3.1 w).and (S.inlIdentityEqEval z A)).mono fun n a => (congrArg (EvalElimCondition R (S.comapIffValuation_2 n) _) a.2).mp a.1
  have key : ∀ᶠ n in filterInProof_6, (∀ t s, EvalElimCondition R (S.comapIffValuation_2 n) (mvPolynomialEqAeval (S.ι n j) t) s) ∨ ∃ c : Fin 2 → AlgebraicClosureCarrier, c ≠ 0 ∧
      ∀ t : Fin 2 → AlgebraicClosureCarrier, ∑ i, c i * eval (Sum.elim (mvPolynomialEqAeval (S.ι n j) t) t) (S.comapIffValuation_2 n (A i)) = 0 := by
    filter_upwards [h1, h2, h3, h4, ext, mem, S.subMembershipIdentity_8 j 0, cLeI n₀] with n h1 h2 h3 h4 ext mem subMembership ge
    obtain ⟨T, card, powerSeries, hT⟩ := pre (E n).F (algebraMap _ AlgebraicClosureCarrier) (fun i => S.comapIffValuation_2 n (ψ.F i))
      (fun i => S.isHomogeneousInProof_8 (ψ.hom i) n) h3 fun i α => ⟨⟨_, S.coeffMemF (fun a q => mem a (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_union_left _ q⟩)) α⟩, rfl⟩
    have le : S.subMembership n j ≤ 3 * (S.d n).J := by omega
    rw [show (S.d n).f.up (S.d n).σ = ((S.d n).f.xIdentity_2.map (S.d n).σ).arithmeticActionImpl from
      funext fun y => funext fun i => (eval_map _ _ _).symm] at h1 h2
    refine evalEqZero_22 ((S.d n).f.xIdentity_2.map (S.d n).σ) (S.degreeOfEqMinpoly n j).hom.1 ((evalEqMonomial (S.d n).σ).2 ((S.d n).C.gen _ le).1) arithmeticActionIdentity_3.pos.1 ?_
      (fun P r => ⟨ePImpl P, Finset.le_sup (f := fun P => (ePImpl P).1) r, S.algebraMapElim_2 (hP P r) n⟩)
      (ψ := fun s i => eval s (S.comapIffValuation_2 n (ψ.F i))) (fun y s => h1 (Sum.elim y s)) (fun y s => h2 (Sum.elim y s))
      (fun i => S.algebraMapElim_2 (hA i) n) powerSeries ?_
      (num n ge _ _ _ _ _ finrank_pos (S.d n).logBound_2 ((S.d n).C.le _ le) ext.2 card)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨t0, a, b, c, lt, q⟩ := ((S.d n).C.gen _ le).2 t ht
      refine ⟨fun z => t0 (funext fun i => (map_eq_zero (S.d n).σ).1 (congrFun ((S.degreeOfEqMinpoly n j).nz _ (congrFun z)) i)),
        a, b - a, (S.d n).σ c, by omega, ?_⟩
      have valuationLtOne_3 : mvPolynomialEqAeval (S.ι n j) ((S.d n).σ ∘ t) = (S.d n).σ ∘ fun i => eval t (((S.d n).C.C (S.subMembership n j)).ι i) :=
        funext fun i => evalEqAeval _ _ _
      have it := fun a => (congrArg _ valuationLtOne_3).trans (arithmeticActionIdentity_79 (S.d n).f.xIdentity_2 (S.d n).σ a _)
      rw [Nat.add_sub_cancel' lt.le]
      exact (it b).trans ((congrArg ((S.d n).σ ∘ ·) q).trans ((mapMulArithmeticActionEq _ c _).trans
        (congrArg ((S.d n).σ c • ·) (it a).symm)))
    · rintro _ ⟨t, ht, rfl⟩
      have a1 := h4 _ ⟨t, ht, rfl⟩
      rw [Sum.elim_comp_inl] at a1
      have a2 : ∀ i, eval (Sum.elim (mvPolynomialEqAeval (S.ι n j) ((S.d n).σ ∘ t)) ((S.d n).σ ∘ t)) (S.comapIffValuation_2 n (A i)) ∈ (E n).F :=
        fun i => eval_mem (fun α _ => S.coeffMemF (fun a q => mem a
          (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_union_right _ q⟩)) α)
            fun i => (S.elimMemRange n j t i).elim fun x e => by rw [← e]; exact ext.1 x
      exact ⟨a1, hT _ fun i => ⟨⟨_, a2 i⟩, rfl⟩⟩
  rcases Ultrafilter.eventually_or.1 key with q | q
  · refine .inl fun z hz s => (algebraMapIff_15 (L := Q)).1 (S.inlIdentityIff_3.2 ((q.and hz).mono fun n ⟨a, t, _, b⟩ => ?_))
    exact (congrArg (EvalElimCondition R (S.comapIffValuation_2 n) · _) (funext fun i => congrFun b (.inl i))).mpr (a _ _)
  obtain ⟨c, hc⟩ := q.choice
  obtain ⟨c' : Fin 2 → Q, e'⟩ := germIdentity c
  refine .inr (sumDistinct_8 (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q) (fun z i => eval z (A i)) (c := c') (fun z => ?_) fun z hz => ?_)
  · subst z
    obtain ⟨n, ⟨a, b⟩, d⟩ := ((hc.and e').and (cardInProof_23 (K := AlgebraicClosureCarrier))).exists
    exact a.1 (b.symm.trans (funext fun _ => d))
  rw [Fin.sum_univ_two, show algebraMap S.AlgebraicClosureMvPolynomialCarrier Q (eval z (A 0)) = _ from S.evalEqPolynomial z _,
    show algebraMap S.AlgebraicClosureMvPolynomialCarrier Q (eval z (A 1)) = _ from S.evalEqPolynomial z _]
  generalize hw : (fun i => (z i : Q)) = w
  refine filterIff_8.2 ?_
  filter_upwards [hc, e', hz, addIdentity_170 (c' 0 * aeval w (A 0)) (c' 1 * aeval w (A 1)), mulIdentity_94 (c' 0) (aeval w (A 0)),
    mulIdentity_94 (c' 1) (aeval w (A 1)), S.aevalEqEval_9 w (A 0), S.aevalEqEval_9 w (A 1)] with n a b ⟨t, _, d⟩ r1 r2 addBound zMod_4 hboundaryEq
  have := a.2 ((S.d n).σ ∘ t)
  rw [Fin.sum_univ_two, ← b, ← d, hw] at this
  exact r1.trans ((congrArg₂ (· + ·) (r2.trans (congrArg _ zMod_4)) (addBound.trans (congrArg _ hboundaryEq))).trans this)

end
end ProjectiveDynamics.CurveOrbitUltraproduct
