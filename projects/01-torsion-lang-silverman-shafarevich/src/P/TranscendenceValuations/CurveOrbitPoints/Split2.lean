import P.TranscendenceValuations.CurveOrbitPoints.ProjectivizationToD
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.CurveOrbitUltraproduct.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition MvPolynomialAevalCondition)
open scoped Classical
open Projectivization (mk)
theorem split {G : addSubmonoidInProof AlgebraicClosureCarrier 1} {d : ℕ} (h : G.IsHomogeneous (1 + d)) :
    ∃ t ≠ 0, ∃ G' : addSubmonoidInProof AlgebraicClosureCarrier 1, G'.IsHomogeneous d ∧ G = natDegreeNeEval t * G' := by
  have e := Polynomial.homogenize_eq_of_isHomogeneous h rfl
  have l := aeval_natDegree_le G h.totalDegree_le ![Polynomial.X, 1] (n := 1) fun i => by fin_cases i <;> simp
  generalize aeval (![Polynomial.X, 1] : Fin 2 → Polynomial AlgebraicClosureCarrier) G = p at e l
  by_cases k : p.natDegree ≤ d
  · refine ⟨![-1, 0], by simp, _, p.isHomogeneous_homogenize, ?_⟩
    rw [← e, ← one_mul p, Polynomial.homogenize_mul _ _ (by simp) k, one_mul]; simp [natDegreeNeEval]
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (Polynomial.natDegree_pos_iff_degree_pos.1 (by omega)).ne'
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hr
    have q0 : q ≠ 0 := by rintro rfl; simp at k
    rw [(Polynomial.monic_X_sub_C r).natDegree_mul' q0, Polynomial.natDegree_X_sub_C] at l
    refine ⟨![r, 1], by simp, _, q.isHomogeneous_homogenize, ?_⟩
    rw [← e, Polynomial.homogenize_mul _ _ (by simp) (by omega)]; simp [natDegreeNeEval]
theorem cardIdentity_2 (d : ℕ) : ∀ {G : addSubmonoidInProof AlgebraicClosureCarrier 1}, G.IsHomogeneous d → G ≠ 0 → ∃ T : Finset colIdentityMemValuationSubring, (∀ a, a ∈ T ↔ eval a.rep G = 0) ∧
    T.card ≤ d ∧ (0 < d → T.Nonempty) ∧ ((∀ a ∈ T, ¬ EvalPderivCondition_2 G a.rep) → T.card = d) := by
  induction d with
  | zero =>
    intro G h n
    obtain ⟨c, rfl⟩ : ∃ c, G = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (h.totalDegree n)⟩
    exact ⟨∅, fun a => by simpa using n, le_rfl, fun h => h.false.elim, fun _ => rfl⟩
  | succ d ih =>
    intro G h n
    obtain ⟨t, t0, G', h', rfl⟩ := split (add_comm d 1 ▸ h)
    obtain ⟨T, a, b, -, c⟩ := ih h' (right_ne_zero_of_mul n)
    have e : ∀ x : colIdentityMemValuationSubring, eval x.rep (natDegreeNeEval t) = 0 ↔ x = mk AlgebraicClosureCarrier t t0 := fun x => by rw [evalIff_10 t0 x.rep_nonzero, x.mk_rep]
    refine ⟨insert (mk AlgebraicClosureCarrier t t0) T, fun x => by rw [Finset.mem_insert, map_mul, mul_eq_zero, a, e],
      (Finset.card_insert_le _ _).trans (by omega), fun _ => Finset.insert_nonempty _ _, fun k => ?_⟩
    rw [Finset.card_insert_of_notMem fun m => k _ (Finset.mem_insert_self _ _) (mulIffEval.2 (.inr (.inr ⟨(e _).2 rfl, (a _).1 m⟩))),
      c fun x m y => k x (Finset.mem_insert_of_mem m) (mulIffEval.2 (.inr (.inl y)))]
variable {e : ℕ} (Ψ : ProjectiveDynamics.EncPrimrecCondition AlgebraicClosureCarrier 1 e)
def aevalEquivEqMinpoly (a : colIdentityMemValuationSubring) : colIdentityMemValuationSubring := mk AlgebraicClosureCarrier _ (Ψ.arithmeticActionNeZero a.rep_nonzero)
theorem cNeRep (a : colIdentityMemValuationSubring) : ∃ c : AlgebraicClosureCarrier, c ≠ 0 ∧ (aevalEquivEqMinpoly Ψ a).rep = c • Ψ.arithmeticActionImpl a.rep :=
  let ⟨c, h⟩ := Projectivization.exists_smul_eq_mk_rep AlgebraicClosureCarrier _ (Ψ.arithmeticActionNeZero a.rep_nonzero)
  ⟨c, c.ne_zero, h.symm⟩
structure addSubgroupInProof (g : colIdentityMemValuationSubring → colIdentityMemValuationSubring) (e : ℕ) (addSubgroupInProof_2 : Finset colIdentityMemValuationSubring) (repEqZero : colIdentityMemValuationSubring → Finset colIdentityMemValuationSubring) : Prop where
  cr : addSubgroupInProof_2.card ≤ 2 * e
  mem : ∀ a b, a ∈ repEqZero b ↔ g a = b
  le : ∀ b, (repEqZero b).card ≤ e
  ne : ∀ b, (repEqZero b).Nonempty
  eq : ∀ b ∉ addSubgroupInProof_2.image g, (repEqZero b).card = e
theorem aevalNeIdeal (e0 : 0 < e) : ∃ addSubgroupInProof_2 repEqZero, addSubgroupInProof (aevalEquivEqMinpoly Ψ) e addSubgroupInProof_2 repEqZero ∧ ∀ (G : addSubmonoidInProof AlgebraicClosureCarrier 1) d, G.IsHomogeneous d → ∀ a,
    (EvalPderivCondition_2 G (aevalEquivEqMinpoly Ψ a).rep → EvalPderivCondition_2 (bind₁ Ψ.F G) a.rep) ∧ (a ∉ addSubgroupInProof_2 → EvalPderivCondition_2 (bind₁ Ψ.F G) a.rep → EvalPderivCondition_2 G (aevalEquivEqMinpoly Ψ a).rep) := by
  obtain ⟨addSubgroupInProof_2, c1, c2, -⟩ := cardIdentity_2 _ (toD Ψ e0).isHomogeneousInProof_2 (toD Ψ e0).valueNeZero_18
  have k : ∀ (G : addSubmonoidInProof AlgebraicClosureCarrier 1) d, G.IsHomogeneous d → ∀ a,
      (EvalPderivCondition_2 G (aevalEquivEqMinpoly Ψ a).rep → EvalPderivCondition_2 (bind₁ Ψ.F G) a.rep) ∧ (a ∉ addSubgroupInProof_2 → EvalPderivCondition_2 (bind₁ Ψ.F G) a.rep → EvalPderivCondition_2 G (aevalEquivEqMinpoly Ψ a).rep) := by
    intro G d h a
    obtain ⟨c, c0, e⟩ := cNeRep Ψ a
    have p : ∀ j, eval a.rep (pderiv j (bind₁ Ψ.F G)) =
        ∑ i, eval (Ψ.arithmeticActionImpl a.rep) (pderiv i G) * eval a.rep (pderiv j (Ψ.F i)) := fun j => by
      refine (congrArg _ ((toD Ψ e0).pderivEqPull G j)).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).trans (congrArg (· * _) (Ψ.evalIdentity_56 _ _))
    rw [e, symDistinctEqConj h c0]
    simp only [EvalPderivCondition_2, p, Ψ.evalIdentity_56]
    refine ⟨fun x => ⟨x.1, fun j => by simp [x.2]⟩, fun n x => ⟨x.1, congrFun (eq_zero_of_vecMul_eq_zero
      (M := of fun i j => eval a.rep (pderiv j (Ψ.F i))) (fun z => n ((c1 a).2 (.trans ?_ z))) (funext x.2))⟩⟩
    exact RingHom.map_det _ _
  choose repEqZero f1 f2 f3Impl f4 using fun b : colIdentityMemValuationSubring => cardIdentity_2 _ ((isHomogeneousInProof_9 b.rep).aeval _ Ψ.hom) (Ψ.bindNeZero e0 fun z =>
    notFinCasesSimpAll (u := 0) b.rep_nonzero (by simp [z, EvalPderivCondition_2]))
  have m : ∀ a b, a ∈ repEqZero b ↔ aevalEquivEqMinpoly Ψ a = b := fun a b => (f1 b a).trans (by
    rw [show eval a.rep (aeval Ψ.F (natDegreeNeEval b.rep)) = _ from Ψ.evalIdentity_56 _ _, evalIff_10 b.rep_nonzero (Ψ.arithmeticActionNeZero a.rep_nonzero), b.mk_rep]; rfl)
  exact ⟨addSubgroupInProof_2, repEqZero, ⟨c2.trans (by simp [toD]), m, fun b => (f2 b).trans_eq (mul_one e), fun b => f3Impl b (by omega),
    fun b n => (f4 b fun a x y => notFinCasesSimpAll b.rep_nonzero ((k _ _ (isHomogeneousInProof_9 _) a).2
      (fun z => n (Finset.mem_image.2 ⟨a, z, (m a b).1 x⟩)) y)).trans (mul_one e)⟩, k⟩
theorem addSubgroupInProof.bMembership {g e addSubgroupInProof_2 repEqZero} (h : addSubgroupInProof g e addSubgroupInProof_2 repEqZero) (T : Finset colIdentityMemValuationSubring) : ∃ T' : Finset colIdentityMemValuationSubring, e * T'.card ≤ T.card + e * (2 * e) ∧
    ∀ b, (∀ a, g a = b → a ∈ T) → b ∈ T' := by
  refine ⟨(T.image g).filter (fun b => b ∉ addSubgroupInProof_2.image g ∧ repEqZero b ⊆ T) ∪ addSubgroupInProof_2.image g, (Nat.mul_le_mul_left _
    (Finset.card_union_le _ _)).trans ((mul_add _ _ _).trans_le (add_le_add ?_
      (Nat.mul_le_mul_left _ (Finset.card_image_le.trans h.cr)))), fun b k => ?_⟩
  · refine le_trans ?_ (Finset.card_le_card (s := ((T.image g).filter fun b => b ∉ addSubgroupInProof_2.image g ∧ repEqZero b ⊆ T).biUnion repEqZero)
      (Finset.biUnion_subset.2 fun b m => (Finset.mem_filter.1 m).2.2))
    rw [Finset.card_biUnion fun a _ b _ n => Finset.disjoint_left.2 fun x y z => n (((h.mem _ _).1 y).symm.trans ((h.mem _ _).1 z)),
      Finset.sum_const_nat fun b m => h.eq b (Finset.mem_filter.1 m).2.1, mul_comm]
  · obtain ⟨a, m⟩ := h.ne b
    rw [h.mem] at m
    exact Finset.mem_union.2 (or_iff_not_imp_right.2 fun n => Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨a, k a m, m⟩, n, fun x y => k x ((h.mem _ _).1 y)⟩)

end ProjectiveDynamics.CurveOrbitUltraproduct.U
