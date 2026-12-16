import P.TranscendenceValuations.AlgebraicIndependenceCount.AlgebraicIndependentEncard
import P.TranscendenceValuations.CurvePlaces.LeAddRightOfLeAck
import P.TranscendenceValuations.AlgebraicIndependenceCount.Box
import P.TranscendenceValuations.AlgebraicIndependenceCount.Gen
import P.TranscendenceValuations.BoundedComplexityLifts.KIdeal

set_option autoImplicit false
noncomputable section
namespace UniformPoints.FgAdjoinOfFiniteLiftRestrictTheory.Y
open MvPolynomial Set IntermediateField
open DynamicalSetting (AlgebraicClosureCarrier)
open BoundedComplexity (matrixInProof_9 subringInProof_5 U)
open Fintype (card)
open UniformPoints.IntermediateFieldCardCoeTheory.S (gen evalEqMonomial)
open UniformPoints.S (rtImpl totalDegreeGt_2)
open UniformPoints.W (ackIterateSuccApply Bd)

section fn
variable {L ω μ : Type} [Field L] [Algebra AlgebraicClosureCarrier L] {g j j' : ℕ} {f f' : (ω → L) → L}
def filterInProof (g j : ℕ) (f : (ω → L) → L) : Prop := ∃ P, matrixInProof_9 (U j g) P ∧ ∀ z, aeval z P = f z
theorem filterInProof.mono (h : filterInProof g j f) (e : j ≤ j' := by omega) : filterInProof g j' f := h.imp fun _ p => ⟨p.1.mono (BoundedComplexity.monotoneLe e le_rfl), p.2⟩
theorem filterInProof.existsArithmeticAbelianHeights (h : 2 ≤ g) (i : ω) : filterInProof g j fun z : ω → L => z i := ⟨X i, BoundedComplexity.matrixMvPolynomial_2 (h.trans (BoundedComplexity.xBound_3 _ _)) i, fun z => aeval_X z i⟩
theorem filterInProof.smImpl (h : filterInProof g j f) {z z' : ω → L} (s : subringInProof_5 (U j g) z z') : f z = 0 ↔ f z' = 0 := let ⟨P, a, b⟩ := h; b z ▸ b z' ▸ s P a
variable [Fintype ω] (mNePolynomial : BoundedComplexity.MvPolynomialTotalDegreeCondition_3)
include mNePolynomial
theorem filterInProof.factorialBound [Fintype μ] (c : card ω + card μ ≤ g) {f : μ → (ω → L) → L} (h : ∀ l, filterInProof g j (f l)) :
    filterInProof g (j + 1) (fun z => ∑ l, f l z) ∧ filterInProof g (j + 1) fun z => ∏ l, f l z := by
  choose P a b using h
  have := (mNePolynomial L ω μ _ (c.trans (BoundedComplexity.xBound_3 j g))).2.1 P a
  exact ⟨⟨_, this.1.mono (BoundedComplexity.matrixInProof_45 le_rfl), fun z => by simp only [map_sum, b]⟩, _, this.2.mono (BoundedComplexity.matrixInProof_45 le_rfl), fun z => by simp only [map_prod, b]⟩
theorem filterInProof.mul (c : card ω + 2 ≤ g) (h : filterInProof g j f) (h' : filterInProof g j f') : filterInProof g (j + 1) fun z => f z * f' z := by
  simpa using (filterInProof.factorialBound (μ := Fin 2) mNePolynomial (by simpa) (f := ![f, f']) (Fin.forall_fin_two.2 ⟨h, h'⟩)).2
theorem filterInProof.pow {n : ℕ} (c : card ω + n ≤ g) (h : filterInProof g j f) : filterInProof g (j + 1) fun z => f z ^ n := by
  simpa using (filterInProof.factorialBound (μ := Fin n) mNePolynomial (by simpa) (f := fun _ => f) fun _ => h).2
end fn

section evalIdentity_4
variable {K L ν : Type} [Field K] [Field L] [Algebra K L] (V : Finset (ν →₀ ℕ))
abbrev prodEvalIdentity (ξ : ν → L) (l : V) : L := l.1.prod fun i e => ξ i ^ e
def evalIdentity_4 (c : V → K) : MvPolynomial ν K := ∑ l : V, monomial l.1 (c l)
theorem aevalEqSum_13 (c : V → K) (ξ : ν → L) : aeval ξ (evalIdentity_4 V c) = ∑ l, c l • prodEvalIdentity V ξ l := by
  simp only [evalIdentity_4, map_sum, aeval_monomial, Algebra.smul_def]
theorem evalIdentityIdentity_37 (c : V → K) (l : V) : (evalIdentity_4 V c).coeff l = c l := by
  classical
  simp [evalIdentity_4, coeff_monomial]
theorem evalIdentityEqZero_7 (c : V → K) {α : ν →₀ ℕ} (h : α ∉ V) : (evalIdentity_4 V c).coeff α = 0 := by
  classical
  rw [evalIdentity_4, coeff_sum]
  exact Finset.sum_eq_zero fun l _ => (coeff_monomial _ _ _).trans (ite_eq_right fun e : l.1 = α => h (e ▸ l.2))
theorem evalIdentityLeN [Fintype ν] (c : V → K) {n : ℕ} (h : ∀ l ∈ V, ∑ i, l i ≤ n) : (evalIdentity_4 V c).totalDegree ≤ n :=
  totalDegree_finsetSum_le fun l _ => (totalDegree_monomial_le _ _).trans ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le (h _ l.2))
theorem evalIdentityLeN_2 (c : V → K) {i : ν} {n : ℕ} (h : ∀ l ∈ V, l i ≤ n) : (evalIdentity_4 V c).degreeOf i ≤ n :=
  degreeOf_le_iff.2 fun m a => h m (by_contra fun r => mem_support_iff.1 a (evalIdentityEqZero_7 V c r))
theorem submoduleEqTop [Fintype ν] {a : MvPolynomial ν K} {n : ℕ} (h : a.totalDegree ≤ n) : ∀ γ ∈ a.support, ∑ i, γ i ≤ n := fun γ m =>
  (Finsupp.sum_fintype γ (fun _ e => e) fun _ => rfl).ge.trans ((le_totalDegree m).trans h)

theorem fin [Fintype ν] {N d n : ℕ} (h : d ≤ N) (hV : ∀ l ∈ V, ∑ i, l i ≤ n) (ξ : ν → L) (c : Option (Option (Fin d)) → V → K) (b : ∑ l, c none l • prodEvalIdentity V ξ l ≠ 0) {Φ : K → Prop}
    (z : Φ 0) (y : ∀ o l, Φ (c o l)) : ∃ a : Option (Fin (N + 1)) → MvPolynomial ν K, (∀ o, (a o).totalDegree ≤ n ∧ ∀ α, Φ ((a o).coeff α)) ∧ aeval ξ (a none) ≠ 0 ∧
      adjoin K (range (rtImpl (prodEvalIdentity V ξ) c)) = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Option (Fin d)) (β := Fin (N + 1)) (by simpa)
  refine ⟨fun o => evalIdentity_4 V (c (o.map (Function.invFun e))), fun o => ⟨evalIdentityLeN V _ hV, fun α => ?_⟩, (aevalEqSum_13 V _ ξ).trans_ne b, congrArg _ ?_⟩
  · by_cases m : α ∈ V
    exacts [(congrArg Φ (evalIdentityIdentity_37 V _ ⟨α, m⟩)).mpr (y _ _), (congrArg Φ (evalIdentityEqZero_7 V _ m)).mpr z]
  · simp only [aevalEqSum_13]
    exact ((Function.invFun_surjective e.injective).range_comp _).symm

theorem pMemZeroLocus [IsAlgClosed K] [Finite ν] {S : Set (ν → K)} {p : ν → K} (m : p ∈ S) : ∃ q ∈ (vanishingIdeal K S).minimalPrimes, p ∈ zeroLocus K q ∧ DynamicalSetting.Irred univ (zeroLocus K q) := by
  obtain ⟨q, a, b⟩ := Ideal.exists_minimalPrimes_le (vanishingIdeal_anti_mono (k := K) (singleton_subset_iff.2 m))
  have n : p ∈ zeroLocus K q := fun A r => b r p rfl
  have h := a.1.1
  exact ⟨q, a, n, ⟨q, Set.ext fun x => ⟨fun r => ⟨trivial, r⟩, fun r => r.2⟩⟩, ⟨p, n⟩, fun A A' r =>
    (h.mem_or_mem ((IsPrime.vanishingIdeal_zeroLocus (K := K) q).le r)).imp (fun a x r => r A a) fun a x r => r A' a⟩

theorem polynomialIdentity [CharZero K] (sub : UniformBounds.GeneralTypeIsAlgebraicCondition) {μ : Type} {Γ : MvPolynomial ν K → Prop} {Ψ : (Option μ → MvPolynomial ν K) → Prop}
    (H : ∀ (L : Type) [Field L] [Algebra K L] (ξ : ν → L), (∀ P, aeval ξ P = 0 ↔ Γ P) → adjoin K (range ξ) = ⊤ → ∀ W : IntermediateField K L, GT.GeneralType K W →
      ∃ a, Ψ a ∧ aeval ξ (a none) ≠ 0 ∧ W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)))
    (ξ : ν → L) (genIdentity : ∀ P, aeval ξ P = 0 ↔ Γ P) (W : IntermediateField K L) (le : W ≤ adjoin K (range ξ)) (gt : GT.GeneralType K W) :
    ∃ a, Ψ a ∧ aeval ξ (a none) ≠ 0 ∧ W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)) := by
  let η : ν → adjoin K (range ξ) := fun i => ⟨ξ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have e : ∀ P : MvPolynomial ν K, (aeval η P).1 = aeval ξ P := fun P => comp_aeval_apply η (adjoin K (range ξ)).val P
  have j := restrictAlgEquiv le
  have t : adjoin K (range (j : W →ₐ[K] restrict le)) = ⊤ := (congrArg _ j.surjective.range_eq).trans (adjoin_univ _ _)
  obtain ⟨a, a1, a2, a3⟩ := H _ η (fun P => by rw [← genIdentity, ← e, ZeroMemClass.coe_eq_zero]) (lift_injective _ (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)) (restrict le)
    (sub K K _ W j gt (by
      obtain ⟨s, hs⟩ := gt.1
      rw [UniformBounds.IntermediateFieldCharZeroCondition, ← show (⊤ : IntermediateField K W).map (j : W →ₐ[K] restrict le) = ⊤ from top_le_iff.1 fun x _ => ⟨j.symm x, trivial, j.apply_symm_apply x⟩, ← hs, adjoin_map]
      exact fg_adjoin_of_finite (s.finite_toSet.image _)) ⟨fun x => isAlgebraic_algebraMap (⟨x, t.ge trivial⟩ : adjoin K _)⟩)
  refine ⟨a, a1, fun z => a2 (Subtype.ext ((e _).trans z)), ?_⟩
  rw [← lift_restrict le, a3, lift_adjoin, ← range_comp]
  exact congrArg _ (congrArg _ (funext fun i => by simp only [← e]; rfl))
theorem nz {σ : Type} {v : σ → L} {R : MvPolynomial σ K} (r : ValuationHeightToolkit.colLeSpan K v = Ideal.span {R}) (n : ¬ AlgebraicIndependent K v) : R ≠ 0 ∧ aeval v R = 0 :=
  ⟨fun o => n ((RingHom.injective_iff_ker_eq_bot _).2 (r.trans (Ideal.span_singleton_eq_bot.2 o))), r.ge (Ideal.mem_span_singleton_self _)⟩
theorem aIdentity {w : Option ν → L} {R : MvPolynomial (Option ν) K} (i : AlgebraicIndependent K (w ∘ some)) (n : R ≠ 0) (z : aeval w R = 0) : 0 < R.degreeOf none := by
  refine Nat.pos_of_ne_zero fun e => ?_
  obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range R some (Option.some_injective _) (by
    rintro (_ | o) m
    exacts [(mem_vars_iff_degreeOf_ne_zero.1 m e).elim, ⟨o, rfl⟩])
  exact n (by rw [algebraicIndependent_iff.1 i Q ((aeval_rename _ _ _).symm.trans z), map_zero])
theorem adjoinEqTop {d D e : ℕ} {w : Option (Fin d) → L} (pderivGt : ∀ m (f : Option (Fin m) → Option (Fin d)), AlgebraicIndependent K ((w ∘ f) ∘ some) → ¬ AlgebraicIndependent K (w ∘ f) →
      ∃ R, ValuationHeightToolkit.colLeSpan K (w ∘ f) = Ideal.span {R} ∧ R.degreeOf none = totalDegreeGt_2 K (w ∘ f) ∧ R.totalDegree ≤ D) (e0 : 0 < e) (n : ¬ AlgebraicIndependent K w)
    (h : ∀ Q ≠ (0 : MvPolynomial _ K), Q.totalDegree ≤ D → aeval w Q = 0 → e ≤ Q.degreeOf none) : AlgebraicIndependent K (w ∘ some) ∧ e ≤ totalDegreeGt_2 K w := by
  classical
  have i : ∀ m (f : Fin m → Fin d), f.Injective → AlgebraicIndependent K (w ∘ some ∘ f) := by
    intro m
    induction m with
    | zero => exact fun _ _ => algebraicIndependent_empty_type
    | succ m ih =>
      intro f j
      by_contra c
      have j' := j.comp (_root_.finSuccEquiv m).symm.injective
      have j'' := (Option.some_injective _).comp j'
      have c' : ¬ AlgebraicIndependent K (w ∘ some ∘ f ∘ (_root_.finSuccEquiv m).symm) := fun a => c ((algebraicIndependent_equiv (_root_.finSuccEquiv m).symm).1 a)
      obtain ⟨R, r1, -, addBound⟩ := pderivGt m (some ∘ f ∘ (_root_.finSuccEquiv m).symm) (ih ((f ∘ (_root_.finSuccEquiv m).symm) ∘ some) (j'.comp (Option.some_injective _))) c'
      refine (e0.trans_le (h _ ((map_ne_zero_iff _ (rename_injective _ j'')).2 (nz r1 c').1) ((totalDegree_rename_le _ _).trans addBound)
        ((aeval_rename _ _ _).trans (nz r1 c').2))).not_ge (degreeOf_le_iff.2 fun γ a => ?_)
      rw [support_rename_of_injective j''] at a
      obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 a
      exact (Finsupp.mapDomain_of_notMem_range _ _ (by simp)).le
  obtain ⟨R, r1, r2, addBound⟩ := pderivGt d id (i d id Function.injective_id) n
  exact ⟨i d id Function.injective_id, (h R (nz r1 n).1 addBound (nz r1 n).2).trans r2.le⟩
end evalIdentity_4

variable {K L ι : Type} [Field K] [Field L] [Algebra AlgebraicClosureCarrier K] [Algebra K L] [Algebra AlgebraicClosureCarrier L] [IsScalarTower AlgebraicClosureCarrier K L]
theorem ev {ν : Type} (z : ι → K) (x : ν → L) (A : MvPolynomial (ι ⊕ ν) AlgebraicClosureCarrier) :
    aeval x (aeval (Sum.elim (C ∘ z) X : _ → MvPolynomial ν K) A) = aeval (Sum.elim (algebraMap K L ∘ z) x) A :=
  (comp_aeval_apply _ ((aeval x : _ →ₐ[K] L).restrictScalars AlgebraicClosureCarrier) A).trans (congrArg (aeval · A) (funext fun o => by cases o <;> simp))
theorem aevalEqRange {N s : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) AlgebraicClosureCarrier)} (hT : ∀ A ∈ T, matrixInProof_9 s A) (κ : ι → K) : UniformBounds.GeneralPosition.CutOutInWeight s {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0} := by
  refine ⟨aeval (Sum.elim (C ∘ κ) X) '' T, forall_mem_image.2 fun A m => le_trans ?_ (hT A m).1, Set.ext fun x =>
    ⟨fun h => forall_mem_image.2 fun A m => (ev κ x A).trans (h A m), fun h A m => (ev κ x A).symm.trans (h _ ⟨A, m, rfl⟩)⟩⟩
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun m a => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (mul_le_of_le_one_right' (by cases i <;> simp))).trans (le_totalDegree a))

variable [IsAlgClosed K] [Fintype ι] {N g : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) AlgebraicClosureCarrier)} {κ : ι → K} {ξ : Fin N → L} (mNePolynomial : BoundedComplexity.MvPolynomialTotalDegreeCondition_3) (coeffEqSign : BoundedComplexity.SubringEqvCondition) (hT : ∀ A ∈ T, matrixInProof_9 g A)
  (genIdentity : ∀ P : MvPolynomial (Fin N) K, aeval ξ P = 0 ↔ ∀ x ∈ {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0}, eval x P = 0)
include coeffEqSign hT genIdentity
theorem subringElim_2 {π : Type} [Fintype π] (c : card (ι ⊕ π) + card (Fin N) ≤ g) (o : 1 ≤ g) {p p' : π → K} (h : subringInProof_5 (U 9 g) (Sum.elim κ p) (Sum.elim κ p')) :
    subringInProof_5 g (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) (Sum.elim (algebraMap K L ∘ Sum.elim κ p') ξ) := by
  have key : ∀ {p p' : π → K}, subringInProof_5 (U 9 g) (Sum.elim κ p) (Sum.elim κ p') → ∀ P, matrixInProof_9 g P → aeval (Sum.elim (algebraMap K L ∘ Sum.elim κ p') ξ) P = 0 →
      aeval (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) P = 0 := fun {p p'} h P a e => by
    obtain ⟨x, s⟩ := (coeffEqSign K _ _ g c ‹_›).1 L (algebraMap K L ∘ Sum.elim κ p) _ ξ ((BoundedComplexity.subringInProof_5.map (IsScalarTower.toAlgHom AlgebraicClosureCarrier K L) _).symm.trans h)
    refine (s P a).2 ((ev (Sum.elim κ p') x P).symm.trans ((genIdentity _).1 ((ev (Sum.elim κ p') ξ P).trans e) x fun A m => ?_))
    have := (s _ ((hT A m).supportEqAlgebraMap o (f := Sum.map .inl id) (Sum.inl_injective.sumMap Function.injective_id))).1
    rw [aeval_rename, aeval_rename, Sum.elim_comp_map, Sum.elim_comp_map] at this
    exact this ((ev κ ξ A).symm.trans ((genIdentity _).2 fun y r => (ev κ y A).trans (r A m)))
  exact fun P a => ⟨key h.symm P a, key h P a⟩

include mNePolynomial
theorem algebraicIndependentEqZero {σ : Type} [Fintype σ] (V : Finset (Fin N →₀ ℕ)) (τ : Finset (σ →₀ ℕ)) {D : ℕ} (hV : ∀ l ∈ V, ∑ i, l i ≤ D) (hτ : ∀ γ ∈ τ, ∑ i, γ i ≤ D)
    (c : card ((ι ⊕ (Option σ × V) ⊕ τ) ⊕ Fin N) + (card V + card τ + card σ + card (Fin N) + D + 2) ≤ g) {p p' : (Option σ × V) ⊕ τ → K}
    (h : subringInProof_5 (U 18 g) (Sum.elim κ p) (Sum.elim κ p')) (b : ∑ l, p (.inl (none, l)) • prodEvalIdentity V ξ l ≠ 0) (n : evalIdentity_4 τ (p ∘ .inr) ≠ 0)
    (r : aeval (rtImpl (prodEvalIdentity V ξ) fun o l => p (.inl (o, l))) (evalIdentity_4 τ (p ∘ .inr)) = 0) :
    ∑ l, p' (.inl (none, l)) • prodEvalIdentity V ξ l ≠ 0 ∧ evalIdentity_4 τ (p' ∘ .inr) ≠ 0 ∧ aeval (rtImpl (prodEvalIdentity V ξ) fun o l => p' (.inl (o, l))) (evalIdentity_4 τ (p' ∘ .inr)) = 0 := by
  have u := BoundedComplexity.xBound_3 9 g
  have s := subringElim_2 coeffEqSign (fun A m => (hT A m).mono u) genIdentity (by rw [← Fintype.card_sum]; omega) (by omega) (h.normLeSingle (BoundedComplexity.matrixInProof_45 le_rfl))
  have l1 : ∀ {ν : Type} [Fintype ν] {γ : ν →₀ ℕ}, ∑ i, γ i ≤ D → ∀ i, γ i ≤ D := fun h i => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
  obtain ⟨a, ha, singleIdentity⟩ : ∃ a : Option σ → ((ι ⊕ (Option σ × V) ⊕ τ) ⊕ Fin N → L) → L, (∀ o, filterInProof g 4 (a o)) ∧
      ∀ o (p : _ → K), a o (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) = ∑ l, p (.inl (o, l)) • prodEvalIdentity V ξ l :=
    ⟨fun o z => ∑ l : V, z (.inl (.inr (.inl (o, l)))) * ∏ i, z (.inr i) ^ l.1 i, fun o => (filterInProof.factorialBound mNePolynomial (by omega) fun l => .mul mNePolynomial (by omega) (.existsArithmeticAbelianHeights (by omega) _)
      (filterInProof.factorialBound mNePolynomial (by omega) fun i => .pow mNePolynomial (by have := l1 (hV _ l.2) i; omega) (.existsArithmeticAbelianHeights (by omega) _)).2).1, fun o p => by simp [prodEvalIdentity, Algebra.smul_def, Finsupp.prod_pow]⟩
  have hH : filterInProof g 9 fun z => ∑ γ : τ, z (.inl (.inr (.inr γ))) * ((∏ o, a (some o) z ^ γ.1 o) * a none z ^ (D - ∑ o, γ.1 o)) :=
    (filterInProof.factorialBound mNePolynomial (by omega) fun γ => .mul mNePolynomial (by omega) (.existsArithmeticAbelianHeights (by omega) _) (.mul mNePolynomial (by omega)
      (filterInProof.factorialBound mNePolynomial (by omega) fun o => .pow mNePolynomial (by have := l1 (hτ _ γ.2) o; omega) (ha _)).2 (.pow mNePolynomial (by omega) (ha _).mono))).1
  have logInProof_5 : ∀ p : (Option σ × V) ⊕ τ → K, ∑ l, p (.inl (none, l)) • prodEvalIdentity V ξ l ≠ 0 → (∑ γ : τ, algebraMap K L (p (.inr γ)) * ((∏ o, (∑ l, p (.inl (some o, l)) • prodEvalIdentity V ξ l) ^ γ.1 o) *
      (∑ l, p (.inl (none, l)) • prodEvalIdentity V ξ l) ^ (D - ∑ o, γ.1 o)) = 0 ↔ aeval (rtImpl (prodEvalIdentity V ξ) fun o l => p (.inl (o, l))) (evalIdentity_4 τ (p ∘ .inr)) = 0) := fun p b => by
    rw [← mul_eq_zero_iff_left (pow_ne_zero D b) (b := aeval _ _), aevalEqSum_13, Finset.mul_sum]
    refine Eq.congr_left (Finset.sum_congr rfl fun γ _ => ?_)
    rw [Algebra.smul_def, prodEvalIdentity, Finsupp.prod_pow]
    simp only [rtImpl, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Function.comp_apply, pow_sub₀ _ b (hτ _ γ.2)]
    ring
  have b' := ((ha none).mono.smImpl s).not
  have r' := hH.smImpl s
  simp only [singleIdentity] at b' r'
  refine ⟨b'.1 b, fun z => n (Finset.sum_eq_zero fun γ _ => monomial_eq_zero.2 ?_), (logInProof_5 p' (b'.1 b)).1 (r'.1 ((logInProof_5 p b).2 r))⟩
  exact ((filterInProof.existsArithmeticAbelianHeights (by omega) (Sum.inr (Sum.inr γ))).smImpl h).2 ((evalIdentityIdentity_37 τ (p' ∘ .inr) γ).symm.trans (by rw [z]; rfl))

theorem sMemEval (uniformPoints_22 : UniformPoints.S.MvPolynomialAevalCondition_13) (uniformPoints_25 : UniformPoints.S.GeneralTypeIsTranscendenceBasis) (va : UniformPoints.IsTranscendenceBasisAtTopTheory.GeneralTypeAdjoinCondition) (c0 : card ι + N ≤ g) (top : adjoin K (range ξ) = ⊤) {W : IntermediateField K L} (gt : GT.GeneralType K W) :
    ∃ d ≤ N, ∃ (V : Finset (Fin N →₀ ℕ)) (τ : Finset (Option (Fin d) →₀ ℕ)) (p₀ : (Option (Option (Fin d)) × V) ⊕ τ → K), card ι + card ((Option (Option (Fin d)) × V) ⊕ τ) ≤ ackIterateSuccApply 7 12 g ∧
      (∀ l ∈ V, ∑ i, l i ≤ ackIterateSuccApply 7 12 g) ∧ (∀ γ ∈ τ, ∑ i, γ i ≤ ackIterateSuccApply 7 12 g) ∧ adjoin K (range (rtImpl (prodEvalIdentity V ξ) fun o l => p₀ (.inl (o, l)))) = W ∧
      ∀ p, subringInProof_5 (U 27 (ackIterateSuccApply 7 12 g)) (Sum.elim κ p₀) (Sum.elim κ p) → let w := rtImpl (prodEvalIdentity V ξ) fun o l => p (.inl (o, l)); (∑ l, p (.inl (none, l)) • prodEvalIdentity V ξ l ≠ 0 ∧ map (eval p) (gen K _ τ) ≠ 0 ∧
        AlgebraicIndependent K (w ∘ some) ∧ (gen K (Option (Option (Fin d)) × V) τ).degreeOf none ≤ totalDegreeGt_2 K w) ∧ aeval w (map (eval p) (gen K _ τ)) = 0 := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier K).injective
  obtain ⟨d, sumSubDistribSubEqAddNegGt, w, tb, evalEqSuccAbove, hw⟩ := uniformPoints_25 va K L N g _ ξ (aevalEqRange hT κ) genIdentity top W gt ⟨W.val⟩
  obtain ⟨a, b, a1, b1Impl, b0Impl, e⟩ := hw W.val
  obtain ⟨f1, f2, f3Impl⟩ := UniformPoints.IntermediateFieldCardCoeTheory.S.algebraMapMapRingHom tb evalEqSuccAbove
  rw [show W.val ∘ w = _ from funext e] at f1 f2 f3Impl
  clear hw e tb evalEqSuccAbove
  have c1 : Bd 7 4 g ((g + 2) ^ 2 ^ (N + 16)) := .pow (.succImpl .subInProof_2) (.pow .ackBound (.add .subInProof_2 .ackBound))
  have pderivGt := uniformPoints_22 K L N g _ ξ (aevalEqRange hT κ) genIdentity top _ (le_self_add.trans (Nat.le_self_pow (Nat.two_pow_pos (N + 16)).ne' (g + 2)))
  generalize (g + 2) ^ 2 ^ (N + 16) = c at a1 b1Impl c1 pderivGt
  have d1 : Bd 7 7 g ((N + 1) * (c + 2) ^ N) := .mul (.succImpl .subInProof_2) (.pow (.succImpl c1) .subInProof_2)
  generalize (N + 1) * (c + 2) ^ N = D at d1 pderivGt
  obtain ⟨V, v1, v2⟩ := UniformPoints.IntermediateFieldCardCoeTheory.S.box (Fin N) c
  obtain ⟨B, u1, primrecGtUnpair⟩ := UniformPoints.IntermediateFieldCardCoeTheory.S.box (Option (Fin d)) D
  simp only [Fintype.card_option, Fintype.card_fin] at primrecGtUnpair v2
  have v3 : Bd 7 9 g V.card := (v2.trans_le (Nat.choose_le_pow _ _)).trans (Bd.pow (.add c1.mono .subInProof_2) .subInProof_2)
  have wittVector : Bd 7 9 g B.card := (primrecGtUnpair.trans_le (Nat.choose_le_pow _ _)).trans (Bd.pow (.add d1 (.succImpl .subInProof_2)) (.succImpl .subInProof_2))
  have z : Bd 7 12 g ((d + 1 + 1) * V.card + 20 * ackIterateSuccApply 7 9 g + 9) := .add (.add (.mul (.succImpl (.succImpl .subInProof_2)) v3) (.mul .ackBound le_rfl)) .ackBound
  have c2 : Bd 7 9 g c := c1.mono
  have d2 : Bd 7 9 g D := d1.mono
  have g2 : Bd 7 9 g g := .subInProof_2
  dsimp only [Bd] at v3 wittVector z c2 d2 g2
  generalize ackIterateSuccApply 7 12 g = G at z ⊢
  generalize ackIterateSuccApply 7 9 g = y at v3 wittVector z c2 d2 g2
  have k : ∀ Q : MvPolynomial (Option (Fin d)) K, Q.totalDegree ≤ D → card Q.support ≤ y := fun Q h =>
    (Fintype.card_coe _).trans_le ((Finset.card_le_card fun γ m => (u1 γ).2 (submoduleEqTop h γ m)).trans wittVector)
  have t := fun Q (h : totalDegree Q ≤ D) => @algebraicIndependentEqZero K L ι _ _ _ _ _ _ _ _ N G T κ ξ mNePolynomial coeffEqSign (fun A m => (hT A m).mono (by omega)) genIdentity _ _ V Q.support y (fun l m => ((v1 l).1 m).trans c2)
    (submoduleEqTop (h.trans d2)) (by have := k Q h; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe V]; omega)
  obtain ⟨R, r1, r2, addBound⟩ := pderivGt _ a b a1 b1Impl f1 f2
  have differentiableOnIdentity : ∀ o : Option (Option (Fin d)), (o.elim b a).totalDegree ≤ c := by
    rintro (_ | o)
    exacts [b1Impl, a1 o]
  obtain ⟨p, p1, p2⟩ : ∃ p : (Option (Option (Fin d)) × V) ⊕ R.support → K, (∀ o, ∑ l : V, p (.inl (o, l)) • prodEvalIdentity V ξ l = aeval ξ (o.elim b a)) ∧ evalIdentity_4 _ (p ∘ .inr) = R :=
    ⟨Sum.elim (fun q => (q.1.elim b a).coeff q.2) fun γ => R.coeff γ, fun o => UniformPoints.IntermediateFieldCardCoeTheory.S.coeffEqAeval V (R := o.elim b a) (fun γ m => (v1 γ).2 (submoduleEqTop (differentiableOnIdentity o) γ m)) ξ,
      UniformPoints.IntermediateFieldCardCoeTheory.S.rep _ subset_rfl⟩
  have q : rtImpl (prodEvalIdentity V ξ) (fun o l => p (.inl (o, l))) = fun o => aeval ξ (a o) / aeval ξ b := funext fun o => congrArg₂ (· / ·) (p1 (some o)) (p1 none)
  rw [← q] at f1 f2 f3Impl r1
  have k' : card (ι ⊕ (Option (Option (Fin d)) × V) ⊕ R.support) + y ≤ G := by
    have := k R addBound
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe V]
    omega
  refine ⟨d, sumSubDistribSubEqAddNegGt, V, _, p, Fintype.card_sum.ge.trans (le_self_add.trans k'), fun l m => ((v1 l).1 m).trans (by omega), submoduleEqTop (addBound.trans (by omega)), f3Impl, fun p' h => ?_⟩
  obtain ⟨n0, n1⟩ := nz r1 f2
  obtain ⟨b', n', r'⟩ := t R addBound (h.normLeSingle BoundedComplexity.monotoneLe) ((p1 none).trans_ne b0Impl) (p2.trans_ne n0) (p2.symm ▸ n1)
  have := adjoinEqTop (D := D) (fun m f => ?_) (aIdentity f1 n0 n1) (fun i => n' (algebraicIndependent_iff.1 i _ r')) fun Q n h' r => ?_
  · rw [evalEqMonomial]
    exact ⟨⟨b', n', this.1, (UniformPoints.IntermediateFieldCardCoeTheory.S.genBound_5 _ fun γ m => monomial_le_degreeOf none m).trans this.2⟩, r'⟩
  · have := pderivGt _ (fun o => evalIdentity_4 V fun l => p' (.inl (some (f o), l))) (evalIdentity_4 V fun l => p' (.inl (none, l))) (fun o => evalIdentityLeN V _ fun l => (v1 l).1) (evalIdentityLeN V _ fun l => (v1 l).1)
    simp only [aevalEqSum_13] at this
    exact this
  obtain ⟨x, s⟩ := (coeffEqSign K _ Q.support (U 18 G) ((Nat.add_le_add_left (k Q h') _).trans (k'.trans (BoundedComplexity.xBound_3 _ _))) ‹_›).1 K _ _ (fun γ => Q.coeff γ) (h.symm.normLeSingle (BoundedComplexity.matrixInProof_45 le_rfl))
  have e := UniformPoints.IntermediateFieldCardCoeTheory.S.rep (R := Q) _ subset_rfl
  obtain ⟨-, m, m'⟩ := t Q h' (p := Sum.elim (p' ∘ .inl) fun γ => Q.coeff γ) (p' := Sum.elim (p ∘ .inl) x) (fun P a => by
    have := s _ (a.supportEqAlgebraMap (le_trans (by omega) (BoundedComplexity.xBound_3 _ G)) (f := Sum.elim (.inl ∘ .inl) (Sum.elim (.inl ∘ .inr ∘ .inl) .inr)) (by rintro (_ | _ | _) (_ | _ | _) <;> simp))
    rwa [aeval_rename, aeval_rename, Sum.comp_elim, Sum.comp_elim, Sum.comp_elim, Sum.comp_elim] at this) b' (e.trans_ne n) ((congrArg _ e).trans r)
  obtain ⟨H, hH⟩ := Ideal.mem_span_singleton.1 (r1.le m')
  refine le_trans ?_ (evalIdentityLeN_2 _ (Sum.elim (p ∘ .inl) x ∘ .inr) fun γ a => monomial_le_degreeOf none a)
  rw [hH, degreeOf_mul_eq n0 (right_ne_zero_of_mul (hH ▸ m))]
  exact le_self_add
end UniformPoints.FgAdjoinOfFiniteLiftRestrictTheory.Y
