import P.PureShimuraBounds.ZariskiClosureBounds.SubringEqOne
import P.PureShimuraBounds.CongruenceSpans.GeneralPosition
import P.PureShimuraBounds.EffectiveWitnesses.AckAckSuccSucc
import P.IntegralShimuraModels.IntegralExpansions.UnderLiftComp
import P.IntegralShimuraModels.MaximalSpecialFiniteness.SubmoduleAlgebraicNumbers

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof MvPolynomial Set PureShimuraBounds.K
open scoped Classical
def RationalPointAlgebraicNumbers_5 (F : ℕ → ℕ) : Prop := CharZeroCondition_7 fun T m R => ∀ (E : Set T.G) x, m.RationalPointInProof AlgebraicNumbersImpl x → 1 ∈ E → (∀ g ∈ E, g⁻¹ ∈ E ∧ subgroupInProof_8 m R m g) →
  m.Γ ≤ .closure (E ∩ m.Γ) → ∀ j ≤ R, ∀ f ∈ T.aevalEqU m.Γ, T.matrixInProof_16 j f →
    (∀ w : List T.G, w.length ≤ F R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → ∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0
theorem RationalPointAlgebraicNumbers_5.mono : J.MonoFamIsClosedIInterData RationalPointAlgebraicNumbers_5 := fun _ _ l h T m R a E x b c d e j u f v t z =>
  h T m R a E x b c d e j u f v t fun w s => z w (s.trans (l R))
namespace CardCondition_7
theorem xMemSpan {G α : Type} [Group G] {E : Set G} (subIsSymm : ∀ g ∈ E, g⁻¹ ∈ E) (φ : G → α) (h : ∀ a b s, φ a = φ b → φ (a * s) = φ (b * s))
    (Z : Finset α) (z : ∀ g ∈ Subgroup.closure E, φ g ∈ Z) {g} (u : g ∈ Subgroup.closure E) :
    ∃ t : List G, t.length ≤ Z.card ∧ (∀ s ∈ t, s ∈ E) ∧ φ g = φ t.prod := by
  obtain ⟨i, l, e⟩ := adjoinLeSubmodule (f := fun i => {a ∈ (Z : Set α) | ¬ ∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ a = φ t.prod}) (c := Z.card)
    (fun i a u => ⟨u.1, fun ⟨t, p, q⟩ => u.2 ⟨t, p.trans i.le_succ, q⟩⟩) (Z.finite_toSet.subset (sep_subset _ _))
    ((ncard_le_ncard (sep_subset _ _) Z.finite_toSet).trans (ncard_coe_finset Z).le)
  have k : ∀ a ∈ Subgroup.closure E, ∀ s ∈ E, (∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ φ a = φ t.prod) →
      ∃ t : List G, t.length ≤ i ∧ (∀ s ∈ t, s ∈ E) ∧ φ (a * s) = φ t.prod := fun a m s n ⟨t, p, q, r⟩ => by_contra fun o =>
    (e ⟨z _ (mul_mem m (Subgroup.subset_closure n)), o⟩).2 ⟨t ++ [s], by simpa using p, List.forall_mem_append.2 ⟨q, by simpa using n⟩,
      by simpa using h _ _ s r⟩
  refine Exists.imp (fun t => And.imp_left (le_trans · l)) ?_
  induction u using Subgroup.closure_induction_right with
  | one => exact ⟨[], i.zero_le, by simp, rfl⟩
  | mul_right a m s n p => exact k a m s n p
  | mul_inv_cancel a m s n p => exact k a m _ (subIsSymm s n) p
variable {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) {E : Set T.G} {g : T.G} {R : ℕ}
theorem evalIdentity_19 (x : T.X) (P : MvPolynomial m.κ AlgebraicNumbersImpl) : aeval (inlEqPow m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply _ _ P).symm
theorem aevalMembership_33 (P : MvPolynomial m.κ AlgebraicNumbersImpl) : aeval m.z P ∈ T.aevalEqU m.Γ := (m.full _).2 ((Algebra.adjoin_range_eq_range_aeval AlgebraicNumbersImpl m.z).ge ⟨P, rfl⟩)
theorem mvPolynomialIff_20 {f} (h : f ∈ T.aevalEqU m.Γ) : ∃ P : MvPolynomial m.κ AlgebraicNumbersImpl, aeval m.z P = f :=
  (Algebra.adjoin_range_eq_range_aeval AlgebraicNumbersImpl m.z).le ((m.full f).1 h)
theorem fMembershipMulIdentityEq (h : g ∈ m.Γ) (x : T.X) : inlEqPow m (g • x) = inlEqPow m x := funext fun i =>
  (congrArg (T.ev (g • x)) (m.fMembership_2 i g h)).symm.trans (T.algebraicNumbersIdentity g _ x)
theorem mulIdentity_171 (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [smulInvSmulMulIdentityEq, inv_inv]
theorem vanishingIdealIff (x : T.X) (f : T.R) : IsAlgebraic (Algebra.adjoin AlgebraicNumbersImpl (range (inlEqPow m x))) (T.ev x f) :=
  ((m.isIntegralInProof_2 f).map_of_comp_eq (T := Algebra.adjoin AlgebraicNumbersImpl (range (inlEqPow m x))) (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict
    (Algebra.adjoin AlgebraicNumbersImpl (range (inlEqPow m x))) fun a => m.powBoundInProof_5 (S := (Algebra.adjoin AlgebraicNumbersImpl (range (inlEqPow m x))).toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x _ ∈ Algebra.adjoin AlgebraicNumbersImpl _ by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c)
      (fun i => Algebra.subset_adjoin (R := AlgebraicNumbersImpl) ⟨i, rfl⟩) a.2) (T.ev x : T.R →+* ℂ) rfl).isAlgebraic
variable (E) in
def addSubgroupInProof_2 (w y : m.κ → ℂ) : Prop := ∃ g ∈ E, ∃ a : T.X, w = inlEqPow m a ∧ y = inlEqPow m (g • a)
theorem addSubgroupInProof_77 (o : 1 ∈ E) (a : T.X) : addSubgroupInProof_2 m E (inlEqPow m a) (inlEqPow m a) := ⟨1, o, a, rfl, by rw [one_smul]⟩
theorem arithmeticActionIdentity_3 (o : 1 ∈ E) : EvalDistinctExpSymCondition AlgebraicNumbersImpl (addSubgroupInProof_2 m E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨g, -, a, rfl, rfl⟩
    exact addSubgroupInProof_77 m o _
  · rintro _ _ ⟨g, -, a, rfl, rfl⟩
    exact matroidERkClosureEqLe fun i => (T.algebraicNumbersIdentity g (m.z i) a).subst (vanishingIdealIff m (g • a) _)
  · rintro w _ ⟨g, -, a, rfl, -⟩ s z
    obtain ⟨c, u, n⟩ := ((m.pts _).1 ⟨a, rfl⟩).1
    obtain ⟨b, rfl⟩ := (m.pts w).2 ⟨⟨c, u, fun i t e => n i t ((aeval_X _ i).symm.trans (s _ ((aeval_X _ i).trans e)))⟩, fun P e => z P (by
      rintro _ ⟨-, -, b, rfl, -⟩
      rw [evalIdentity_19, e, map_zero])⟩
    exact addSubgroupInProof_77 m o b
  rintro S _ _ h c u ⟨g, e, a, rfl, rfl⟩ z
  obtain ⟨ι, _, γ, ⟨i, q⟩, fx⟩ := m.norm (.X - .C (T.ρ g⁻¹ (aeval m.z h)))
  choose Q hQ using fun n => mvPolynomialIff_20 m (fx n)
  have k : (∏ i, (Polynomial.X - Polynomial.C (T.ρ g⁻¹ (aeval m.z h))).map (T.ρ (γ i) : T.R →+* T.R)).map (T.ev a : T.R →+* ℂ) =
      Polynomial.X ^ Fintype.card ι := Polynomial.ext fun n => by
    have ce : ∀ w : m.κ → ℂ, aeval w (if n = Fintype.card ι then 1 else 0 : MvPolynomial m.κ AlgebraicNumbersImpl) = (Polynomial.X ^ Fintype.card ι).coeff n :=
      fun w => by rw [Polynomial.coeff_X_pow]; split_ifs; exacts [map_one _, map_zero _]
    have := c.2 (Q n - if n = Fintype.card ι then 1 else 0) fun w t => by
      obtain ⟨-, -, b, rfl, -⟩ := u w t
      have v : ∀ i, T.ev b (T.ρ (γ i) (T.ρ g⁻¹ (aeval m.z h))) = 0 := fun i => by
        rw [smulInvSmulMulIdentityEq, mulIdentity_171, ← evalIdentity_19]
        exact z _ t _ ⟨g, e, _, (fMembershipMulIdentityEq m (inv_mem (γ i).2) b).symm, rfl⟩
      rw [map_sub, ce, evalIdentity_19, hQ, sub_eq_zero]
      refine (Polynomial.coeff_map (T.ev b : T.R →+* ℂ) n).symm.trans (congrArg (Polynomial.coeff · n) ?_)
      rw [Polynomial.map_prod, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i _ => by simpa using v i
    rw [map_sub, ce, evalIdentity_19, hQ, sub_eq_zero] at this
    exact (Polynomial.coeff_map _ n).trans this
  replace k := congrArg (Polynomial.eval (T.ev a (T.ρ g⁻¹ (aeval m.z h)))) k
  rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by rw [q]; simp), Polynomial.eval_pow,
    Polynomial.eval_X, mulIdentity_171, ← evalIdentity_19] at k
  exact by_contra fun n => pow_ne_zero _ n k.symm
theorem polynomialIdentity_2 (b : 0 < R) (c : Fintype.card m.κ ≤ R) (subIsSymm : ∀ g ∈ E, g⁻¹ ∈ E) (l : m.Γ ≤ .closure (E ∩ m.Γ)) (s : subgroupInProof_8 m R m g) {a a' : T.X}
    (e : inlEqPow m a = inlEqPow m a') : ∃ t : List T.G, t.length ≤ R ^ R ∧ (∀ s ∈ t, s ∈ E) ∧ inlEqPow m (g • a') = inlEqPow m (g • t.prod • a) := by
  obtain ⟨γ, u, rfl⟩ := m.sep _ m.op.1 le_rfl a a' fun f h => by
    obtain ⟨P, rfl⟩ := mvPolynomialIff_20 m h
    exact (evalIdentity_19 m a' P).symm.trans (e ▸ evalIdentity_19 m a P)
  choose Q q1Impl q2Impl q3Impl q4Impl using s
  obtain ⟨t, t1, t2, t3Impl⟩ := xMemSpan (E := E ∩ m.Γ) (fun g h => ⟨subIsSymm g h.1, inv_mem h.2⟩) (fun γ j => T.ρ γ⁻¹ (T.ρ g⁻¹ (m.z j)))
    (fun a b s h => funext fun j => by rw [mul_inv_rev, mul_inv_rev, mulIdentity_26 s⁻¹, mulIdentity_26 s⁻¹]; exact congrArg _ (congrFun h j))
    (Fintype.piFinset fun j => (Q j).roots.toFinset) (fun γ h => Fintype.mem_piFinset.2 fun j => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (q1Impl j).ne_zero).2 (by
        have : (Q j).map (T.ρ γ⁻¹ : T.R →+* T.R) = Q j := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (by
          obtain ⟨P, -, p⟩ := q3Impl j i
          rw [p]
          exact aevalMembership_33 m P _ (inv_mem ((Subgroup.closure_le _).2 inter_subset_right h)))
        rw [← this]
        exact (Polynomial.eval_map ..).trans ((Polynomial.eval₂_hom _ _).trans (by rw [q4Impl, map_zero]))))) (l u)
  refine ⟨t, t1.trans ((Fintype.card_piFinset _).trans_le ((Finset.prod_le_pow_card _ _ R fun j _ => (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (q2Impl j))).trans (Nat.pow_le_pow_right b c))), fun s h => (t2 s h).1, funext fun j => ?_⟩
  have := congrArg (T.ev a) (congrFun t3Impl j)
  rwa [mulIdentity_171, mulIdentity_171, mulIdentity_171, mulIdentity_171] at this
theorem differentialEqAevalAeval (colLeSpan : ContainsSpecialLinearCardCondition) (coeffEqSign : SubringAddSubmonoidCondition) {F : ℕ → ℕ} (G : submoduleCompletion F) (grImpl : AddSubgroupMatrixCondition_2 F) : RationalPointAlgebraicNumbers_5 (casesZero (mvPolynomialPolynomial (casesZero F))) := by
  intro T m R a E x r o s l j mulOneEnd f fx dg z g u
  have : Countable AlgebraicNumbersImpl := ((Algebraic.countable ℚ ℂ).mono fun x (a : x ∈ AlgebraicNumbersImpl) => mem_algebraicClosure_iff.1 a).to_subtype
  have b := a.1
  have mvPolynomialInProof_96 := J.idLeG G R
  have G' := J.submoduleCompletion_5 (J.submoduleCompletion_2 G)
  obtain ⟨P, rfl⟩ := mvPolynomialIff_20 m fx
  rw [IntegralExpansions.aevalIdentity_281 m j P dg] at z ⊢
  have n1 : mulIdentity (monoMvPolynomial G' b) (F R) 1 := ⟨(J.sBound_6 G R).trans (J.ackBoundAIdentityLe (J.submoduleCompletion_2 G) R)⟩
  have n2Impl : mulIdentity (monoMvPolynomial G' b) ((A 70)^[F R + 1] (F R + 1)) 3 := ⟨(((J.submoduleCompletion_2 G).mono.le_iterate_of_le (fun R => powBoundInProof_5 G (by decide) R) _ _).trans
    (J.ackBound_7 (J.submoduleCompletion_2 G) (J.idLeG (J.submoduleCompletion_2 G) _) _)).trans ((G'.mono (subgroupEquivEval (monoMvPolynomial G' b) _ 2)).trans ((monoMvPolynomial G' b).succImpl 2).ge)⟩
  refine (evalIdentity_19 m _ _).symm.trans ((subringEqOne colLeSpan coeffEqSign (arithmeticActionIdentity_3 m o) (B := fun ρ => {w | ∃ t : List T.G, t.length ≤ ρ * (R ^ R + 1) ∧ (∀ s ∈ t, s ∈ E) ∧
    w = inlEqPow m (t.prod • x)}) (O := {inlEqPow m (g • x)}) ?_ ?_ ⟨_, [], Nat.zero_le _, by simp, rfl⟩ (R := F R + 1) (b.trans (by omega))
    (a.2.1.trans_lt (by omega)) (K.P.eqvAddSubmonoid (R := F R) ?_ (Nat.le_succ _)) le_rfl rfl).2 _
      ((homogeneousComponent_isHomogeneous j P).totalDegree_le.trans (by omega)) ?_)
  · rintro ρ _ ⟨t, t1, t2, rfl⟩
    refine ⟨addSubgroupInProof_77 m o _, ⟨fun i => ⟨_, mem_algebraicClosure_iff.2 ((mulIdentity_171 _ x _).subst (AlgebraicNumbersMatrixIntermediate.isAlgebraicInProof_3 r _))⟩, rfl⟩, ?_⟩
    rintro _ ⟨g, h, a', e, rfl⟩
    obtain ⟨t', p1, p2, p3Impl⟩ := polynomialIdentity_2 m (K.P.starIdentity b) a.2.1 (fun g h => (s g h).1) l (s g h).2 e
    refine ⟨g :: (t' ++ t), by rw [List.length_cons, List.length_append, add_one_mul]; omega,
      List.forall_mem_cons.2 ⟨h, List.forall_mem_append.2 ⟨p2, t2⟩⟩, by rw [p3Impl, List.prod_cons, List.prod_append, mul_smul, mul_smul]⟩
  · rintro Y st ρ _ ⟨t, -, t2, rfl⟩ y _ rfl
    have : ∀ g ∈ Subgroup.closure E, inlEqPow m (g • t.prod • x) ∈ Y := fun g u => by
      induction u using Subgroup.closure_induction_left with
      | one => rwa [one_smul]
      | mul_left g h g' _ p => exact st _ p _ ⟨g, h, _, rfl, by rw [mul_smul]⟩
      | inv_mul_cancel g h g' _ p => exact st _ p _ ⟨_, (s g h).1, _, rfl, by rw [mul_smul]⟩
    simpa [mul_smul] using this _ (mul_mem u (inv_mem (list_prod_mem fun s h => Subgroup.subset_closure (t2 s h))))
  · rintro _ ⟨_, _⟩ _ p e ⟨g, h, y, rfl, rfl⟩
    obtain ⟨y', rfl⟩ := grImpl T m R a m.κ _ a.2.1 (s g h).2 _ _ _ p e ⟨y, Prod.ext rfl (funext fun i => mulIdentity_171 g y _)⟩
    exact ⟨g, h, y', rfl, funext fun i => mulIdentity_171 g y' _⟩
  rintro _ ⟨t, t1, t2, rfl⟩
  exact (evalIdentity_19 m _ _).trans (z t (t1.trans (subgroupEquivEval (monoMvPolynomial G' b) _ 99)) t2)

end CardCondition_7
end PureShimuraBounds.M
