import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.KIdeal
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField ValuationHeightToolkit FunctionFieldHeights GrpLeadingCoeffNeZeroTheory EffectiveEliminationInputs.EffectiveForm
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace BoundedComplexity.K
namespace FInProof

theorem existsIsAlgClosed (k L L' : Type) [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω), Nonempty (L →ₐ[k] Ω) ∧ Nonempty (L' →ₐ[k] Ω) := by
  have : Nontrivial (TensorProduct k L L') :=
    (Algebra.TensorProduct.includeLeft_injective (R := k) (S := k) (A := L) (B := L') (algebraMap k L').injective).nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct k L L')
  let _ : Field (TensorProduct k L L' ⧸ m) := Ideal.Quotient.field m
  let π := (IsScalarTower.toAlgHom k _ (AlgebraicClosure (TensorProduct k L L' ⧸ m))).comp (Ideal.Quotient.mkₐ k m)
  exact ⟨AlgebraicClosure (TensorProduct k L L' ⧸ m), inferInstance, inferInstance, inferInstance,
    ⟨π.comp Algebra.TensorProduct.includeLeft⟩, ⟨π.comp Algebra.TensorProduct.includeRight⟩⟩

theorem factorialBound (L L' : Type) [Field L] [Field L'] [Algebra AlgebraicClosureCarrier L] [Algebra AlgebraicClosureCarrier L'] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicClosureCarrier Ω)
    (_ : IsAlgClosed Ω), Uncountable Ω ∧ Nonempty (L →ₐ[AlgebraicClosureCarrier] Ω) ∧ Nonempty (L' →ₐ[AlgebraicClosureCarrier] Ω) := by
  let _ : Algebra AlgebraicClosureCarrier ℂ := (IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[ℚ] ℂ).toRingHom.toAlgebra
  obtain ⟨F, _, _, _, ⟨f⟩, ⟨f'⟩⟩ := existsIsAlgClosed AlgebraicClosureCarrier L L'
  obtain ⟨Ω, _, _, _, ⟨j⟩, ⟨j'⟩⟩ := existsIsAlgClosed AlgebraicClosureCarrier F ℂ
  exact ⟨Ω, inferInstance, inferInstance, inferInstance,
    (j'.toRingHom.injective.comp Complex.ofReal_injective).uncountable, ⟨j.comp f⟩, ⟨j.comp f'⟩⟩

theorem filterAtTop (a : AlgebraicClosureCarrier) : ∀ᶠ R in Filter.atTop, matrixInProof_2 R a := by
  obtain ⟨p, o, e⟩ : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicClosureCarrier).2 (Algebra.IsAlgebraic.isAlgebraic a)
  let H : MvPolynomial Unit ℤ := p.toMvPolynomial ()
  filter_upwards [Filter.eventually_ge_atTop H.totalDegree, Filter.eventually_ge_atTop (∑ m ∈ H.support, (H.coeff m).natAbs)] with R a b
  exact ⟨H, fun h => o (Polynomial.toMvPolynomial_injective () (h.trans (map_zero _).symm)), ⟨a, b.trans Nat.lt_two_pow_self.le⟩,
    (aeval_toMvPolynomial _ _ _).trans e⟩

variable {σ κ F Ω : Type} [Field F] [Algebra AlgebraicClosureCarrier F] [Field Ω] [Algebra AlgebraicClosureCarrier Ω] {g : ℕ}
theorem filterAtTop_3 (P : MvPolynomial σ AlgebraicClosureCarrier) : ∀ᶠ R in Filter.atTop, matrixInProof_9 R P := by
  filter_upwards [Filter.eventually_ge_atTop P.totalDegree, filterAtTop 0,
    (Filter.eventually_all_finset P.support).2 fun m _ => filterAtTop (P.coeff m)] with R a b c
  refine ⟨a, fun m => ?_⟩
  by_cases h : m ∈ P.support
  · exact c m h
  · rwa [notMem_support_iff.1 h]

def subringInProof_35 (g : ℕ) (a : σ → Ω) (b : Ω) : Prop := ∃ P : MvPolynomial (σ ⊕ Unit) AlgebraicClosureCarrier, matrixInProof_9 g P ∧
  aeval (Sum.elim a fun _ => b) P = 0 ∧ ∃ t, aeval (Sum.elim a fun _ => t) P ≠ 0

theorem subringInProof_35.computableGtRange [IsAlgClosed F] (h : F →ₐ[AlgebraicClosureCarrier] Ω) {z : σ → F} {b : Ω} (r : subringInProof_35 g (h ∘ z) b) : ∃ c, h c = b := by
  obtain ⟨P, -, e, t, n⟩ := r
  let s : MvPolynomial (σ ⊕ Unit) AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] Polynomial F := aeval (Sum.elim (Polynomial.C ∘ z) fun _ => Polynomial.X)
  have k : ∀ t, Polynomial.aevalTower h t (s P) = aeval (Sum.elim (h ∘ z) fun _ => t) P := fun t =>
    DFunLike.congr_fun (algHom_ext (f := (Polynomial.aevalTower h t).comp s) (by rintro (i | i) <;> simp [s])) P
  let _ := h.toRingHom.toAlgebra
  have i : IsAlgebraic F b := ⟨s P, fun o => n (by rw [← k, o, map_zero]), (k b).trans e⟩
  exact minpoly.mem_range_of_degree_eq_one F b (IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible i.isIntegral))

theorem subringInProof_35.small (mNePolynomial : MvPolynomialTotalDegreeCondition_3) (o : 1 ≤ g) {a : Empty → Ω} {b : Ω} (r : subringInProof_35 g a b) : ∃ c, matrixInProof_2 (U 1 g) c ∧ algebraMap AlgebraicClosureCarrier Ω c = b := by
  obtain rfl : a = Algebra.ofId AlgebraicClosureCarrier Ω ∘ Empty.elim := funext (·.elim)
  obtain ⟨c, rfl⟩ := r.computableGtRange _
  obtain ⟨P, p, e, t, n⟩ := r
  have i : Function.Injective fun _ : Empty ⊕ Unit => () := by rintro (a | a) (b | b) _ <;> first | rfl | contradiction
  refine ⟨c, (mNePolynomial AlgebraicClosureCarrier Unit Empty g (by simpa)).2.2.2.2.2.1 _ ⟨rename (fun _ => ()) P, fun z => n ?_, p.supportEqAlgebraMap o i, ?_⟩, rfl⟩
  · rw [rename_injective _ i (z.trans (map_zero _).symm), map_zero]
  · rw [aeval_rename, subringInProof_5.map (Algebra.ofId AlgebraicClosureCarrier Ω) _ P p, ← e]
    congr 2
    funext l
    rcases l with l | l
    exacts [l.elim, rfl]

theorem intermediateFieldGt (mNePolynomial : MvPolynomialTotalDegreeCondition_3) [Fintype σ] (o : card σ + 2 ≤ g) {P Q : MvPolynomial σ AlgebraicClosureCarrier} (p : matrixInProof_9 g P) (q : matrixInProof_9 g Q) : matrixInProof_9 (U 2 g) (P - Q) := by
  have l := xBound_3 1 g
  have a := ((mNePolynomial AlgebraicClosureCarrier σ (Fin 2) g (by simpa)).2.1 ![C ((-1 : ℤ) : AlgebraicClosureCarrier), Q]
    (Fin.forall_fin_two.2 ⟨matrixMvPolynomial_4 (by omega) (matrixInProof_176 (by simp; omega)), q⟩)).2
  have b := ((mNePolynomial AlgebraicClosureCarrier σ (Fin 2) (U 1 g) (by simp; omega)).2.1 ![P, _] (Fin.forall_fin_two.2 ⟨p.mono l, a⟩)).1
  rw [addIdentity_141] at b
  simpa [sub_eq_add_neg] using b

variable [IsAlgClosed Ω] (commuteIdentity : IntermediateFieldUncountable)
include commuteIdentity
theorem up {P : MvPolynomial σ AlgebraicClosureCarrier} (p : matrixInProof_9 g P) : PureShimuraBounds.matrixInProof_9 (U 1 g) (map (algebraMap AlgebraicClosureCarrier Ω) P) :=
  ⟨by simpa [totalDegree, support_map_of_injective _ (algebraMap AlgebraicClosureCarrier Ω).injective] using p.1.trans (xBound_3 1 g), fun m => by
    rw [coeff_map]; exact (commuteIdentity Ω Empty Empty g (by simp) ‹_›).2.2.2.2.1 _ (p.2 m)⟩

theorem transitionMapImpl {P : MvPolynomial σ Ω} (p : PureShimuraBounds.matrixInProof_9 g P) : ∃ Q, matrixInProof_9 (U 1 g) Q ∧ map (algebraMap AlgebraicClosureCarrier Ω) Q = P := by
  have i := (algebraMap AlgebraicClosureCarrier Ω).injective
  have l := addBound_56 0 g
  choose c n e using fun m => (commuteIdentity Ω Empty Empty g (by simp) ‹_›).2.2.2.1 _ (p.2 m)
  obtain ⟨Q, rfl⟩ : ∃ Q, map (algebraMap AlgebraicClosureCarrier Ω) Q = P :=
    ⟨∑ m ∈ P.support, monomial m (c m), by simp only [map_sum, map_monomial, e, support_sum_monomial_coeff]⟩
  refine ⟨Q, ⟨?_, fun m => ?_⟩, rfl⟩
  · simpa [totalDegree, support_map_of_injective _ i] using p.1.trans (xBound_3 1 g)
  · rw [← i ((e m).trans (coeff_map _ _ _))]
    exact (n m).mono (by simp at l; omega)

section
variable {T : PureShimuraBounds.intermediateFieldInProof Ω} {α : Type} [PureShimuraBounds.LstSubgroupCondition Ω α] {w w' : T.W} {a a' : α}
omit commuteIdentity [IsAlgClosed Ω] in
theorem aevalIdentity_11 (a : α) (P) : PureShimuraBounds.ev a (map (algebraMap AlgebraicClosureCarrier Ω) P) = aeval (PureShimuraBounds.LstSubgroupCondition.e (K := Ω) a) P := eval_map _ _ _

theorem aevalIff_76 (h : PureShimuraBounds.Eqv T (U 1 g) w a w' a') (P Q) (p : matrixInProof_9 g P) (q : matrixInProof_9 g Q) :
    T.r w (aeval (PureShimuraBounds.LstSubgroupCondition.e a) P) (aeval (PureShimuraBounds.LstSubgroupCondition.e a) Q) ↔ T.r w' (aeval (PureShimuraBounds.LstSubgroupCondition.e a') P) (aeval (PureShimuraBounds.LstSubgroupCondition.e a') Q) := by
  simpa only [aevalIdentity_11] using h _ _ (up commuteIdentity p) (up commuteIdentity q)

theorem eqvInProof_13 (h : ∀ P Q, matrixInProof_9 (U 1 g) P → matrixInProof_9 (U 1 g) Q → (T.r w (aeval (PureShimuraBounds.LstSubgroupCondition.e a) P) (aeval (PureShimuraBounds.LstSubgroupCondition.e a) Q) ↔
    T.r w' (aeval (PureShimuraBounds.LstSubgroupCondition.e a') P) (aeval (PureShimuraBounds.LstSubgroupCondition.e a') Q))) : PureShimuraBounds.Eqv T g w a w' a' := fun P Q p q => by
  obtain ⟨P', p', rfl⟩ := transitionMapImpl commuteIdentity p
  obtain ⟨Q', q', rfl⟩ := transitionMapImpl commuteIdentity q
  simpa only [aevalIdentity_11] using h P' Q' p' q'

theorem subringInProof_452 {w w'} (h : PureShimuraBounds.Eqv (intermediateFieldInProof_43 Ω) (U 2 g) w a w' a') : subringInProof_5 g (PureShimuraBounds.LstSubgroupCondition.e (K := Ω) a) (PureShimuraBounds.LstSubgroupCondition.e (K := Ω) a') := fun P p => by
  have l := addBound_56 0 g
  have := aevalIff_76 commuteIdentity (g := U 1 g) (by rwa [addIdentity_141]) P 0 (p.mono (xBound_3 1 g)) (matrixMvPolynomial_10 (by simp at l; omega))
  rw [map_zero, map_zero] at this
  exact this
end

def MatrixMvPolynomialCondition (Ω σ : Type) : Type := σ → Ω
instance [Fintype σ] : PureShimuraBounds.LstSubgroupCondition Ω (MatrixMvPolynomialCondition Ω σ) := ⟨σ, Equiv.refl _⟩

variable [Fintype σ] [Fintype κ] (c : card σ + card κ ≤ g)
include c
theorem existsSubmoduleElim {O O' : ValuationSubring Ω} {z z' : σ → Ω} (w : κ → Ω) (o : O ≠ ⊤) (o' : O' ≠ ⊤) (h : submoduleInProof_32 (U 3 g) O z O' z') :
    ∃ w', submoduleInProof_32 g O (Sum.elim z w) O' (Sum.elim z' w') := by
  have l : g + 65536 ≤ U 1 g := addBound_56 0 g
  obtain ⟨w', e⟩ := (commuteIdentity Ω σ κ g c ‹_›).2.1 (MatrixMvPolynomialCondition Ω σ) (MatrixMvPolynomialCondition Ω κ) (U 1 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) ⟨O, o⟩ z ⟨O', o'⟩ z' (eqvInProof_13 commuteIdentity (h.normLeSingle (matrixInProof_45 (addBound_171 le_rfl)))) w
  exact ⟨w', aevalIff_76 commuteIdentity e⟩

theorem existsSubringElim (mNePolynomial : MvPolynomialTotalDegreeCondition_3) {z z' : σ → Ω} (w : κ → Ω) (h : subringInProof_5 (U 6 g) z z') : ∃ w' : κ → Ω, subringInProof_5 g (Sum.elim z w) (Sum.elim z' w') := by
  have l : g + 65536 ≤ U 2 g := addBound_56 1 g
  have l' : g + 65536 ≤ U 4 g := addBound_56 3 g
  have m : U 1 (PureShimuraBounds.A 1 (U 2 g)) ≤ U 4 g := matrixInProof_45 (addBound_171 le_rfl)
  obtain ⟨w', e⟩ := (commuteIdentity Ω σ κ g c ‹_›).1 (MatrixMvPolynomialCondition Ω σ) (MatrixMvPolynomialCondition Ω κ) (U 2 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) () z () z' (eqvInProof_13 commuteIdentity fun P Q p q => by
      have := h (P - Q) ((intermediateFieldGt (σ := σ) mNePolynomial (by omega) (p.mono m) (q.mono m)).mono (matrixInProof_45 le_rfl))
      rw [map_sub, map_sub, sub_eq_zero, sub_eq_zero] at this
      exact this) w
  exact ⟨w', subringInProof_452 commuteIdentity e⟩

theorem elimBound [Uncountable Ω] {S : Set (σ ⊕ κ → Ω)} (d : logDet g S) {a : σ → Ω} {b : κ → Ω} (h : Sum.elim a b ∈ S) :
    (∃ b', Sum.elim a b' ∈ S ∧ ∀ j, subringInProof_35 (U 5 g) a (b' j)) ∧
      ({b' | Sum.elim a b' ∈ S}.Countable → (∀ j, subringInProof_35 (U 5 g) a (b j)) ∧ {b' | Sum.elim a b' ∈ S}.ncard ≤ U 4 g) := by
  have l : g + 65536 ≤ U 2 g := addBound_56 1 g
  have r : ∀ b : κ → Ω, PureShimuraBounds.SubmoduleMatrixCondition Ω (α := MatrixMvPolynomialCondition Ω σ) (β := MatrixMvPolynomialCondition Ω κ) (PureShimuraBounds.A 2 (U 2 g)) a b → ∀ j, subringInProof_35 (U 5 g) a (b j) := fun b t j => by
    obtain ⟨P, p, e, t, n⟩ := t j
    obtain ⟨Q, q, rfl⟩ := transitionMapImpl commuteIdentity p
    rw [aevalIdentity_11] at e n
    exact ⟨Q, q.mono (matrixInProof_45 (addBound_171 le_rfl)), e, t, n⟩
  obtain ⟨⟨b', m, t⟩, u⟩ := (commuteIdentity Ω σ κ g c ‹_›).2.2.1 ‹_› (MatrixMvPolynomialCondition Ω σ) (MatrixMvPolynomialCondition Ω κ) (U 2 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) (fun _ x => Sum.elim x.1 x.2 ∈ S) (fun _ x _ y e => d _ _ (subringInProof_452 commuteIdentity e)) () a b h
  exact ⟨⟨b', m, r b' t⟩, fun k => ⟨r b (u k).1, (u k).2.trans (addBound_171 le_rfl)⟩⟩

omit c [IsAlgClosed Ω] commuteIdentity [Fintype σ] in
theorem inrMembership_10 {S : Set (σ → Ω)} (d : logDet g S) : logDet (g + 1) {x : Empty ⊕ σ → Ω | x ∘ Sum.inr ∈ S} := fun x y e => d _ _ fun P p => by
  simpa only [aeval_rename] using e _ ((p.mono g.le_succ).supportEqAlgebraMap (by omega) Sum.inr_injective)

omit c [IsAlgClosed Ω] in
theorem mvPolynomialEqAeval (mNePolynomial : MvPolynomialTotalDegreeCondition_3) (c : card σ ≤ g) (z : σ → Ω) : ∃ a : σ → AlgebraicClosureCarrier, (∀ i, matrixInProof_2 (U 7 g) (a i)) ∧ subringInProof_5 g z a := by
  obtain ⟨Ω', _, _, _, _, ⟨f⟩, -⟩ := factorialBound Ω Ω
  have l : g + 65536 ≤ U 1 g := addBound_56 0 g
  obtain ⟨b, m, r⟩ := (elimBound commuteIdentity (σ := Empty) (κ := σ) (by simp; omega) (inrMembership_10 (S := {x : σ → Ω' | subringInProof_5 g z x}) fun _ _ e h => subringInProof_5.trans h e)
    (a := Empty.elim) (b := f ∘ z) (subringInProof_5.map f z)).1
  choose a n e using fun j => (r j).small mNePolynomial ((Nat.le_add_left 1 g).trans (xBound_3 _ _))
  obtain rfl : b = Algebra.ofId AlgebraicClosureCarrier Ω' ∘ a := (funext e).symm
  exact ⟨a, fun i => (n i).mono (matrixInProof_45 (matrixInProof_45 (b := 1) (c := 6) (by omega))), subringInProof_5.trans m (subringInProof_5.map _ a).symm⟩

end FInProof
open FInProof
theorem commuteIdentityImp (commuteIdentity : IntermediateFieldUncountable) (mNePolynomial : MvPolynomialTotalDegreeCondition_3) : SubringEqvCondition := fun F σ κ _ _ _ _ g c _ => by
  have l : g + 65536 ≤ U 1 g := addBound_56 0 g
  refine ⟨fun L _ _ z z' w h => ?_, fun z => (mvPolynomialEqAeval commuteIdentity mNePolynomial (by omega) z).imp fun _ p => ⟨fun i => (p.1 i).mono monotoneLe, p.2⟩,
    fun S d singleMembership => ?_, fun O O' z z' w o o' h => existsSubmoduleElim commuteIdentity c w o o' (h.normLeSingle monotoneLe)⟩
  · obtain ⟨Ω, _, _, _, _, ⟨f⟩, ⟨f'⟩⟩ := factorialBound L F
    obtain ⟨b, e⟩ := existsSubringElim commuteIdentity c mNePolynomial (f ∘ w) (((subringInProof_5.map f z).symm.trans (h.normLeSingle monotoneLe)).trans (subringInProof_5.map f' z'))
    obtain ⟨b', m, r⟩ := (elimBound commuteIdentity c (S := {x | subringInProof_5 g (Sum.elim (f ∘ z) (f ∘ w)) x}) (fun _ _ e h => subringInProof_5.trans h e) e).1
    choose w' k using fun j => (r j).computableGtRange f'
    obtain rfl : b' = f' ∘ w' := (funext k).symm
    refine ⟨w', ((subringInProof_5.map f _).trans ?_).trans (subringInProof_5.map f' _).symm⟩
    rw [Sum.comp_elim, Sum.comp_elim]
    exact m
  · obtain ⟨Ω, _, _, _, _, -⟩ := factorialBound AlgebraicClosureCarrier AlgebraicClosureCarrier
    let j := Algebra.ofId AlgebraicClosureCarrier Ω
    have i : Function.Injective fun a : σ → AlgebraicClosureCarrier => j ∘ a := j.toRingHom.injective.comp_left
    have e : {b : σ → Ω | ∃ a ∈ S, subringInProof_5 g a b} = (fun a => j ∘ a) '' S := by
      refine Set.Subset.antisymm (fun b ⟨a, m, s⟩ => ?_) (by rintro _ ⟨a, m, rfl⟩; exact ⟨a, m, subringInProof_5.map j a⟩)
      obtain ⟨R, r, t⟩ := ((Filter.eventually_ge_atTop g).and ((Filter.eventually_all_finite singleMembership).2 fun a _ =>
        Filter.eventually_all.2 fun i => filterAtTop_3 (X i - C (a i)))).exists
      obtain ⟨a', -, s'⟩ := mvPolynomialEqAeval commuteIdentity mNePolynomial (g := R) (by omega) b
      have m' := d _ _ (s.trans (s'.normLeSingle r)) m
      refine ⟨a', m', funext fun i => ?_⟩
      have := (s' _ (t a' m' i)).2 (by simp)
      rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at this
      exact this.symm
    have k := fun a (m : a ∈ S) => (elimBound commuteIdentity (σ := Empty) (κ := σ) (by simp; omega) (inrMembership_10 (S := {b : σ → Ω | ∃ a ∈ S, subringInProof_5 g a b})
      fun _ _ e ⟨a, m, h⟩ => ⟨a, m, h.trans e⟩) (a := Empty.elim) (b := j ∘ a) ⟨a, m, subringInProof_5.map j a⟩).2
        (show {b : σ → Ω | ∃ a ∈ S, subringInProof_5 g a b}.Countable from e ▸ (singleMembership.image _).countable)
    refine ⟨?_, fun a m x => ?_⟩
    · rcases S.eq_empty_or_nonempty with rfl | ⟨a, m⟩
      · simp
      · rw [← Set.ncard_image_of_injective S i, ← e]
        exact (k a m).2.trans (matrixInProof_45 (b := 1) (by omega))
    · obtain ⟨b, n, h⟩ := ((k a m).1 x).small mNePolynomial ((Nat.le_add_left 1 g).trans (xBound_3 _ _))
      rw [← j.toRingHom.injective h]
      exact n.mono (matrixInProof_45 (matrixInProof_45 (b := 1) (c := 6) (by omega)))

end BoundedComplexity.K
