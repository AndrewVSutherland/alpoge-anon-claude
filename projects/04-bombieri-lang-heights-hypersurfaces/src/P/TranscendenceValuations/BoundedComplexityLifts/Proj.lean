import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.KIdeal
import P.TranscendenceValuations.BoundedComplexityLifts.Lam
set_option autoImplicit false
open MvPolynomial IntermediateField ValuationHeightToolkit FunctionFieldHeights GrpLeadingCoeffNeZeroTheory
open Fintype (card)
open scoped Classical
noncomputable section

namespace BoundedComplexity.K.OptAddNegEqZeroTheory
variable {K σ κ : Type} [Field K] [Algebra AlgebraicClosureCarrier K] {g : ℕ}
theorem valuationEqAeval (p q : κ → MvPolynomial σ AlgebraicClosureCarrier) (P : MvPolynomial κ AlgebraicClosureCarrier) : ∃ D Q : MvPolynomial σ AlgebraicClosureCarrier, ∀ (L : Type) [Field L] [Algebra AlgebraicClosureCarrier L]
    (z : σ → L) (w : κ → L), (∀ l, aeval z (q l) ≠ 0 ∧ aeval z (q l) * w l = aeval z (p l)) → aeval z D ≠ 0 ∧ aeval z D * aeval w P = aeval z Q := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨1, MvPolynomial.C c, fun L _ _ z w _ => by simp⟩
  | add P P' a b =>
    obtain ⟨⟨D, Q, a⟩, D', Q', b⟩ := And.intro a b
    refine ⟨D * D', D' * Q + D * Q', fun L _ _ z w h => ?_⟩
    simp only [map_mul, map_add]
    exact ⟨mul_ne_zero (a L z w h).1 (b L z w h).1, by rw [← (a L z w h).2, ← (b L z w h).2]; ring⟩
  | mul_X P l a =>
    obtain ⟨D, Q, a⟩ := a
    refine ⟨D * q l, Q * p l, fun L _ _ z w h => ?_⟩
    simp only [map_mul, aeval_X]
    exact ⟨mul_ne_zero (a L z w h).1 (h l).1, by rw [← (a L z w h).2, ← (h l).2]; ring⟩
variable [Fintype σ]
theorem starIdentity (mNePolynomial : MvPolynomialTotalDegreeCondition_3) (c : card σ + 2 ≤ g) {P Q : MvPolynomial σ AlgebraicClosureCarrier} (p : matrixInProof_9 g P) (q : matrixInProof_9 g Q) :
    matrixInProof_9 (U 1 g) (P + Q) ∧ matrixInProof_9 (U 1 g) (P * Q) := by
  have := (mNePolynomial AlgebraicClosureCarrier σ (Fin 2) g (by rwa [Fintype.card_fin])).2.1 ![P, Q] (Fin.forall_fin_two.2 ⟨p, q⟩)
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at this
  exact this
theorem natDegreeEqZeroLocus (cmp : IntermediateFieldGeneralType) (c : card σ ≤ g) (genIdentity : ∀ p : Ideal (MvPolynomial σ AlgebraicClosureCarrier), p.IsPrime → ∃ z : σ → K, colLeSpan AlgebraicClosureCarrier z = p)
    {S : Set (σ → K)} (d : logDet g S) {z : σ → K} (m : z ∈ S) (h : ∀ z' ∈ S, colLeSpan AlgebraicClosureCarrier z' ≤ colLeSpan AlgebraicClosureCarrier z → colLeSpan AlgebraicClosureCarrier z ≤ colLeSpan AlgebraicClosureCarrier z') :
    IdealSpanCondition_3 (U 20 g) (colLeSpan AlgebraicClosureCarrier z) := by
  obtain ⟨p, a, b, l, e⟩ := cmp K σ Empty g (by simpa using c) S z d m
  obtain ⟨z', rfl⟩ := genIdentity p a
  rw [← le_antisymm l (h z' (e z' (subgroupInProof_4.self z')) l)]
  exact b
theorem all (mNePolynomial : MvPolynomialTotalDegreeCondition_3) (c : card σ ≤ g) (N : Submonoid (MvPolynomial σ AlgebraicClosureCarrier)) : ∃ P ∈ N, matrixInProof_9 (U 2 g) P ∧ ∀ Q ∈ N, Q ≠ 0 → matrixInProof_9 g Q → Q ∣ P := by
  obtain ⟨F, a, b, d, e⟩ := logLeFinrank (g := g) (mNePolynomial AlgebraicClosureCarrier σ Empty g (by simpa using c)).2.2.2.1
    (fun i l => matrixMvPolynomial_4 (Nat.zero_lt_of_lt l) (Int.cast_natCast (R := AlgebraicClosureCarrier) i ▸ matrixInProof_176 (q := i) l)) N
  exact ⟨_, d, ((mNePolynomial AlgebraicClosureCarrier σ F (U 1 g) (by rw [Fintype.card_coe]; omega)).2.1 Subtype.val fun l =>
    matrixInProof_9.mono (b l.1 l.2) (xBound_3 1 g)).2.mono (matrixInProof_45 (b := 1) le_rfl), e⟩
variable [Fintype κ]
theorem proj (coeffEqSign : SubringEqvCondition) [i : IsAlgClosed K] (c : card κ + card σ ≤ g) (R : (κ → K) → (σ → K) → Prop)
    (h : ∀ w z w' z', subringInProof_5 g (Sum.elim w z) (Sum.elim w' z') → R w z → R w' z') : logDet (U 9 g) {w | ∃ z, R w z} :=
  fun w w' s ⟨z, r⟩ => ((coeffEqSign K κ σ g c i).1 K w w' z s).imp fun z' e => h w z w' z' e r
theorem evalDistinct (cmp : IntermediateFieldGeneralType) (coeffEqSign : SubringEqvCondition) (factorialBound : NumberFieldFinrankCondition_2) (mNePolynomial : MvPolynomialTotalDegreeCondition_3) (c : card σ + card κ ≤ g) (a : σ → K) (b : κ → K) (h : MatrixSymCondition g a)
    (q : ∀ l, subringInProof_41 g a (b l)) : MatrixSymCondition (U 35 g) b := by
  obtain ⟨L, _, _, _, _, _, -, genIdentity⟩ := factorialBound AlgebraicClosureCarrier K
  choose p q p1 q1Impl n e using q
  let j := IsScalarTower.toAlgHom AlgebraicClosureCarrier K L
  have ev : ∀ {τ : Type} (z : τ → K) (P : MvPolynomial τ AlgebraicClosureCarrier), aeval (j ∘ z) P = j (aeval z P) := fun z P => (comp_aeval_apply z j P).symm
  have ijImpl : ∀ {τ : Type} (z : τ → K), colLeSpan AlgebraicClosureCarrier (j ∘ z) = colLeSpan AlgebraicClosureCarrier z := fun z => Ideal.ext fun P =>
    show aeval (j ∘ z) P = 0 ↔ aeval z P = 0 by rw [ev, map_eq_zero]
  have g1 : g + 65536 ≤ U 1 g := addBound_56 0 g
  have continuousLinearMapInProof := xBound_3 3 g
  have differentiableOnGtEval := proj (K := L) (κ := κ) (σ := σ) (g := U 3 g) coeffEqSign (by omega) (fun w z => colLeSpan AlgebraicClosureCarrier a ≤ colLeSpan AlgebraicClosureCarrier z ∧
      ∀ l, aeval z (q l) ≠ 0 ∧ aeval z (q l) * w l = aeval z (p l)) fun w z w' z' s r => by
    have t : ∀ P : MvPolynomial σ AlgebraicClosureCarrier, matrixInProof_9 g P → matrixInProof_9 (U 1 g) (rename Sum.inr P : MvPolynomial (κ ⊕ σ) AlgebraicClosureCarrier) := fun P u =>
      (u.mono (xBound_3 1 g)).supportEqAlgebraMap (by omega) Sum.inr_injective
    have u : ∀ P : MvPolynomial σ AlgebraicClosureCarrier, matrixInProof_9 g P → (aeval z P = 0 ↔ aeval z' P = 0) := fun P v => by
      simpa only [aeval_rename, Sum.elim_comp_inr] using s _ ((t P v).mono (monotoneLe (by omega) le_rfl))
    refine ⟨h.2.le fun P m v => (u P v).1 (r.1 m), fun l => ⟨mt (u _ (q1Impl l)).2 (r.2 l).1, ?_⟩⟩
    have cc : card (κ ⊕ σ) + 2 ≤ U 1 g := by rw [Fintype.card_sum]; omega
    have := s _ ((starIdentity mNePolynomial (cc.trans (xBound_3 1 _)) (starIdentity mNePolynomial cc (t _ (q1Impl l)) (matrixMvPolynomial_2 (by omega) (.inl l))).2
      (starIdentity mNePolynomial cc (matrixMvPolynomial_4 (by omega) (matrixInProof_176 (q := -1) (by omega))) (t _ (p1 l))).2).1.mono (matrixInProof_45 (b := 2) (matrixInProof_45 (b := 1) le_rfl)))
    simp only [map_add, map_mul, aeval_rename, Sum.elim_comp_inr, aeval_X, Sum.elim_inl, Int.cast_neg, Int.cast_one, map_neg, map_one,
      neg_one_mul, add_neg_eq_zero] at this
    exact this.1 (r.2 l).2
  have hR : ∀ l, aeval (j ∘ a) (q l) ≠ 0 ∧ aeval (j ∘ a) (q l) * (j ∘ b) l = aeval (j ∘ a) (p l) := fun l => by
    rw [ev, ev]
    exact ⟨(map_ne_zero j).2 (n l), (map_mul j _ _).symm.trans (congrArg j (e l))⟩
  refine ⟨(le_add_self.trans c).trans (xBound_3 _ _), ?_⟩
  rw [← ijImpl b]
  refine (natDegreeEqZeroLocus cmp (((le_add_self.trans c).trans continuousLinearMapInProof).trans (xBound_3 9 _)) (genIdentity κ).1 differentiableOnGtEval (z := j ∘ b) ⟨j ∘ a, (ijImpl a).ge, hR⟩
    fun w r _ P m => ?_).mono (matrixInProof_45 (b := 12) (matrixInProof_45 (b := 3) le_rfl))
  obtain ⟨z, r1, r2⟩ := r
  obtain ⟨D, Q, y⟩ := valuationEqAeval p q P
  have m' : aeval b P = 0 := (ijImpl b).le m
  have v : Q ∈ colLeSpan AlgebraicClosureCarrier a := (y K a b fun l => ⟨n l, e l⟩).2.symm.trans (by rw [m', mul_zero])
  exact (mul_eq_zero.1 ((y L z w r2).2.trans (r1 v))).resolve_left (y L z w r2).1
theorem continuousLinearMapProj (minimalPrimesInProof : UncountableLogDetCondition) (coeffEqSign : SubringEqvCondition) (factorialBound : NumberFieldFinrankCondition_2) (mNePolynomial : MvPolynomialTotalDegreeCondition_3) (c : card σ + card κ ≤ g) (a : σ → K) (f : κ → σ) (h : IdealSpanCondition_6 g (colLeSpan AlgebraicClosureCarrier a)) :
    IdealSpanCondition_6 (U 20 g) (colLeSpan AlgebraicClosureCarrier (a ∘ f)) := by
  obtain ⟨L, _, _, cl, _, _, un, -⟩ := factorialBound AlgebraicClosureCarrier K
  obtain ⟨e, he⟩ := mvPolynomialEqAeval_3 (K := L) (T := {P ∈ colLeSpan AlgebraicClosureCarrier a | P.totalDegree ≤ g}) fun _ u => u.2
  have h' : colLeSpan AlgebraicClosureCarrier a = Ideal.span {P ∈ colLeSpan AlgebraicClosureCarrier a | P.totalDegree ≤ g} := h
  rw [← h'] at he
  have cs : card σ ≤ g := le_self_add.trans c
  obtain ⟨N, n, b⟩ : ∃ N, card (σ → Fin (g + 1)) ≤ N ∧ N * N + N + ((g + 1) * (g + 1) + (g + 1)) ≤ U 1 g := by
    have a0 : ∀ j, EffectiveElimination.Le j (EffectiveElimination.T 0 (U 0 g)) g := fun _ => EffectiveElimination.Le.subInProof_2 ((xBound_3 0 g).trans (EffectiveElimination.xBound_2 0 _))
    have a1 : EffectiveElimination.Le 1 (EffectiveElimination.T 0 (U 0 g)) (g + 1) := (a0 0).add (EffectiveElimination.Le.mvPolynomialOfNat (by omega))
    have a3 : EffectiveElimination.Le 3 (EffectiveElimination.T 0 (U 0 g)) ((g + 1) ^ g) := a1.pow (a0 1)
    exact ⟨(g + 1) ^ g, by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_le_pow_right g.succ_pos cs,
      mulLeAdd_6 0 6 (((a3.mul a3).add (a3.mono (by omega))).add (((a1.mul a1).add (a1.mono (by omega))).mono (by omega)))⟩
  have nn := Nat.mul_le_mul n n
  have sq : card σ * g + 1 ≤ (g + 1) * (g + 1) := by nlinarith [Nat.mul_le_mul_right g cs]
  have g2 : U 1 g ≤ U 2 g := monotoneLe (by omega) le_rfl
  have finrankPosTransLe := xBound_3 9 (U 2 g)
  have cc : card (((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) + card (σ → Fin (g + 1)) + 2 ≤ U 1 g := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]; omega
  have differentiableOnGtEval := proj (K := L) (κ := (σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) (σ := σ) (g := U 2 g) coeffEqSign (by rw [Fintype.card_sum] at cc; omega)
    (fun v z => (∀ i, ∑ m, v (.inl (i, m)) * ∏ s, z s ^ (m s : ℕ) = 0) ∧ ∀ l, v (.inr l) = z (f l)) fun v z v' z' s r => by
    refine ⟨fun i => ?_, fun l => (aevalDistinct (k := AlgebraicClosureCarrier) (Sum.elim v' z') (.inl (.inr l)) (.inr (f l))).1 ((s _ ((starIdentity mNePolynomial (g := U 1 g) (by omega) (matrixMvPolynomial_2 (by omega) _)
      (submoduleMonomial (by omega) (matrixInProof_176 (q := -1) (by omega)) (by rw [Finsupp.degree_single]; omega))).1.mono (matrixInProof_45 (b := 1) le_rfl))).1
        ((aevalDistinct (k := AlgebraicClosureCarrier) (Sum.elim v z) (.inl (.inr l)) (.inr (f l))).2 (r.2 l)))⟩
    have t : ∀ m : σ → Fin (g + 1), matrixInProof_9 (U 1 g) (X (.inl (.inl (i, m))) * ∏ s, X (.inr s) ^ (m s : ℕ) :
        MvPolynomial (((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) AlgebraicClosureCarrier) := fun m => by
      obtain ⟨u, y, d⟩ := term (k := AlgebraicClosureCarrier) (Sum.inl (Sum.inl (i, m)) : ((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) Sum.inr m
      rw [y]
      exact submoduleMonomial (by omega) (matrixInProof_268 (by omega)) (by omega)
    have := s _ (((mNePolynomial AlgebraicClosureCarrier _ (σ → Fin (g + 1)) (U 1 g) (le_self_add.trans cc)).2.1 _ t).1.mono (matrixInProof_45 (b := 1) le_rfl))
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr] at this
    exact this.1 (r.1 i)
  have w := (((minimalPrimesInProof L κ ((σ → Fin (g + 1)) × (σ → Fin (g + 1))) (U 9 (U 2 g)) (by rw [Fintype.card_prod]; omega) cl).1 _
    (fun im => algebraMap AlgebraicClosureCarrier L (e im.1 im.2)) un differentiableOnGtEval).2 _ (Set.mem_insert _ _)).1
  have : (colLeSpan AlgebraicClosureCarrier a).IsPrime := RingHom.ker_isPrime _
  obtain ⟨T, t1, t2⟩ := transitionMapImpl (colLeSpan AlgebraicClosureCarrier a) f (by exact fun x => exists_congr fun z => and_congr_left' (he z)) w fun _ u => u.2
  exact (IdealSpanCondition_6.subringLinearMap ((Ideal.ext fun P => show aeval (a ∘ f) P = 0 ↔ aeval a (rename f P) = 0 by rw [aeval_rename]).trans t1) t2).mono
    (matrixInProof_45 (b := 11) (matrixInProof_45 (b := 2) le_rfl))
end OptAddNegEqZeroTheory
open OptAddNegEqZeroTheory
theorem cardLeSelfAdd (cmp : IntermediateFieldGeneralType) (minimalPrimesInProof : UncountableLogDetCondition) (coeffEqSign : SubringEqvCondition) (factorialBound : NumberFieldFinrankCondition_2) (mNePolynomial : MvPolynomialTotalDegreeCondition_3) : SubringIdealCondition := fun K σ κ _ _ _ _ g c => by
  have cs : card σ ≤ g := le_self_add.trans c
  refine ⟨evalDistinct cmp coeffEqSign factorialBound mNePolynomial c, fun I h p m => ?_, fun p hp => ⟨?_, ?_⟩, continuousLinearMapProj minimalPrimesInProof coeffEqSign factorialBound mNePolynomial c, fun a t h u =>
    ⟨by rw [Fintype.card_option]; omega, IdealSpanCondition_3.subringLinearMap (s := rename some '' {P ∈ colLeSpan AlgebraicClosureCarrier a | matrixInProof_9 g P})
      ((opt u).trans ((congrArg (Ideal.map (rename some)) h.2).trans (Ideal.map_span _ _)))
      (Set.forall_mem_image.2 fun P v => (v.2.mono g.le_succ).supportEqAlgebraMap g.succ_pos (Option.some_injective σ))⟩⟩
  · obtain ⟨L, _, _, _, _, _, -, genIdentity⟩ := factorialBound AlgebraicClosureCarrier K
    obtain ⟨z, rfl⟩ := (genIdentity σ).1 p m.1.1
    exact (natDegreeEqZeroLocus cmp cs (genIdentity σ).1 h.differentiableOnGtEval m.1.2 fun z' u l => m.2 ⟨RingHom.ker_isPrime _, u⟩ l).mono (monotoneLe (by omega) le_rfl)
  · obtain ⟨P, a, b, d⟩ := all mNePolynomial cs p.primeCompl
    exact ⟨P, a, b, fun Q n => d Q n fun e => n (e ▸ p.zero_mem)⟩
  · obtain ⟨P, a, b, d⟩ := all mNePolynomial cs
      { carrier := {P | P ∉ p ∧ ∃ e, P.IsHomogeneous e}
        mul_mem' := fun ⟨a, _, b⟩ ⟨c, _, d⟩ => ⟨hp.mul_notMem a c, _, b.mul d⟩
        one_mem' := ⟨(Ideal.ne_top_iff_one p).1 hp.ne_top, 0, isHomogeneous_one _ _⟩ }
    exact ⟨P, a.1, b, a.2, fun Q n u v => d Q ⟨n, v⟩ (fun e => n (e ▸ p.zero_mem)) u⟩
end BoundedComplexity.K
