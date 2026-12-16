import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.KIdeal
set_option autoImplicit false
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights GrpLeadingCoeffNeZeroTheory
open Fintype (card)
open scoped Classical
noncomputable section
namespace BoundedComplexity.K

namespace ProjectiveVarietiesCondition_3
variable {σ τ K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] [Fintype τ] {g : ℕ} {M : τ → MvPolynomial σ AlgebraicClosureCarrier}
theorem matrixMonomial (h : ∀ i, ∃ ν, M i = monomial ν 1) (d : ∀ i, (M i).totalDegree ≤ g) (c : card τ < g) : matrixInProof_9 g (∑ i, M i) := by
  refine ⟨totalDegree_finsetSum_le fun i _ => d i, fun m => ?_⟩
  choose ν e using h
  simp only [coeff_sum, e, coeff_monomial, Finset.sum_boole]
  rw [← Int.cast_natCast]
  exact matrixInProof_176 ((Finset.card_le_univ _).trans_lt c)
theorem matrixMvPolynomial_38 (h : 3 ≤ g) (i : σ) : matrixInProof_9 g (X i + 1 : MvPolynomial σ AlgebraicClosureCarrier) := by
  have := matrixMonomial (g := g) (M := fun b : Bool => cond b (X i) 1) (Bool.forall_bool.2 ⟨⟨0, rfl⟩, _, rfl⟩)
    (Bool.forall_bool.2 ⟨(evalRingHomIdentity_2 (by omega)).1, (matrixMvPolynomial_2 (by omega) i).1⟩) h
  rwa [Fintype.sum_bool] at this
variable [Fintype σ]
theorem differentiableOnGtEval (coeffEqSign : SubringEqvCondition) {a : σ → K} (s : IdealSpanCondition_3 g (colLeSpan AlgebraicClosureCarrier a)) (h : ∀ i, ∃ ν, M i = monomial ν 1) (d : ∀ i, (M i).totalDegree < g)
    (l : card τ + card σ < g) : logDet (U 9 g) {c : τ → AlgebraicClosureCarrier | aeval a (∑ i, c i • M i) = 0} := fun c c' smImpl m => by
  refine (RingHom.ker_isPrime (aeval a : MvPolynomial σ AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] K)).isRadical
    ((vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosureCarrier) _).le fun z o => ?_)
  obtain ⟨w, u⟩ := (coeffEqSign AlgebraicClosureCarrier τ σ g l.le inferInstance).1 AlgebraicClosureCarrier c' c z smImpl.symm
  have e : ∀ (c : τ → AlgebraicClosureCarrier) (z : σ → AlgebraicClosureCarrier), aeval (Sum.elim c z) (∑ i, X (.inl i) * rename Sum.inr (M i)) = aeval z (∑ i, c i • M i) := fun c z => by
    simp only [map_sum, map_mul, map_smul, aeval_X, aeval_rename]
    rfl
  have p : matrixInProof_9 g (∑ i, X (.inl i) * rename Sum.inr (M i)) := matrixMonomial (fun i => (h i).elim fun ν e => ⟨_, by
    rw [e, rename_monomial, X, monomial_mul, mul_one]⟩) (fun i => (totalDegree_mul _ _).trans (by
      have := totalDegree_rename_le (Sum.inr : σ → τ ⊕ σ) (M i)
      have := d i
      rw [totalDegree_X]; omega)) (by omega)
  have v : colLeSpan AlgebraicClosureCarrier a ≤ colLeSpan AlgebraicClosureCarrier w := s.le fun P n q => (aeval_rename Sum.inr (Sum.elim c w) P).symm.trans
    ((u _ (q.supportEqAlgebraMap (by omega) Sum.inr_injective)).1 ((aeval_rename Sum.inr (Sum.elim c' z) P).trans (o P n)))
  exact (e c' z).symm.trans ((u _ p).2 ((e c w).trans (v m)))
theorem ackBound (g : ℕ) : (g + 1) ^ g + (g + g + 9) ≤ U 1 g :=
  have x : ∀ j, EffectiveElimination.Le j (EffectiveElimination.T 0 (U 0 g)) g := fun _ => .subInProof_2 ((xBound_3 0 g).trans (EffectiveElimination.xBound_2 0 _))
  mulLeAdd_6 0 4 ((((x 0).add .ackBound).pow (x 1)).add (((x 1).add (x 1)).add .ackBound))
theorem valueEqZero_7 {P : MvPolynomial σ AlgebraicClosureCarrier} (h : P.totalDegree ≤ g) (l : card σ ≤ g) : card P.support ≤ (g + 1) ^ g :=
  (Fintype.card_le_of_injective (fun (m : P.support) (i : σ) => (⟨m.1 i, Nat.lt_succ_of_le ((monomial_le_degreeOf i m.2).trans
    ((degreeOf_le_totalDegree P i).trans h))⟩ : Fin (g + 1))) fun _ _ e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans
    (by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_le_pow_right g.succ_pos l)
end ProjectiveVarietiesCondition_3
open ProjectiveVarietiesCondition_3
theorem fderivInProof_5 (minimalPrimesInProof : UncountableLogDetCondition) (coeffEqSign : SubringEqvCondition) : CardCondition_2 := fun K σ κ _ _ _ _ g l a => by
  have n := ProjectiveVarietiesCondition_3.ackBound g
  have n' := xBound_3 9 (U 1 g)
  refine ⟨fun s c m => ?_, fun P d s => ?_⟩
  · have e : ∀ c : σ → AlgebraicClosureCarrier, c ∈ LinearMap.ker (Fintype.linearCombination AlgebraicClosureCarrier a) ↔ aeval a (∑ i, c i • (X i : MvPolynomial σ AlgebraicClosureCarrier)) = 0 := fun c => by
      simp only [map_sum, map_smul, aeval_X]
      rfl
    have f := differentiableOnGtEval (M := X) coeffEqSign (s.2.mono (xBound_3 1 g)) (fun i => ⟨_, rfl⟩) (fun i => by rw [totalDegree_X]; omega) (by omega)
    refine Submodule.span_mono ?_ (((minimalPrimesInProof AlgebraicClosureCarrier σ κ (U 9 (U 1 g)) (by omega) inferInstance).2 (LinearMap.ker (Fintype.linearCombination AlgebraicClosureCarrier a))
      fun z z' u v => (e z').2 (f z z' u ((e z).1 v))).le m)
    exact fun c' o => ⟨o.1, fun i => (o.2 i).mono (matrixInProof_45 (matrixInProof_45 (c := 10) le_rfl))⟩
  have sp := valueEqZero_7 d (by omega)
  have e : ∀ c : Option P.support → AlgebraicClosureCarrier, aeval (fun o : Option σ => o.elim (aeval a P) a) (∑ o, c o • (o.elim (X none)
      fun m => rename some (monomial m.1 1) : MvPolynomial (Option σ) AlgebraicClosureCarrier)) = c none • aeval a P + aeval a (∑ m : P.support, monomial m.1 (c (some m))) :=
    fun c => by
      rw [Fintype.sum_option, map_add, map_sum, map_sum, map_smul]
      refine congrArg₂ (· + ·) (congrArg _ (aeval_X _ _)) (Finset.sum_congr rfl fun m _ => ?_)
      rw [show monomial m.1 (c (some m)) = c (some m) • monomial m.1 (1 : AlgebraicClosureCarrier) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul]
      exact congrArg _ (aeval_rename _ _ _)
  have f := differentiableOnGtEval (M := fun o : Option P.support => o.elim (X none) fun m => rename some (monomial m.1 1)) coeffEqSign (s.2.mono (xBound_3 1 g))
    (Option.forall.2 ⟨⟨_, rfl⟩, fun m => ⟨_, rename_monomial _ _ _⟩⟩) (Option.forall.2 ⟨(totalDegree_X _).trans_lt (by omega), fun m =>
      ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans d))).trans_lt (by omega)⟩)
    (by rw [Fintype.card_option, Fintype.card_option]; omega)
  obtain ⟨c, c1, c2⟩ := (coeffEqSign AlgebraicClosureCarrier (Option P.support) κ (U 9 (U 1 g)) (by rw [Fintype.card_option]; omega) inferInstance).2.1
    fun o => o.elim (-1) fun m => P.coeff m.1
  have c3Impl := (c2 _ (matrixMvPolynomial_38 (by omega) none)).1 (by simp)
  have ofNatCond := (e c).symm.trans (f _ c c2 ((e _).trans (by
    exact (congrArg₂ (· + ·) (neg_one_smul AlgebraicClosureCarrier (aeval a P)) (congrArg (aeval a)
      ((Finset.sum_coe_sort P.support fun m => monomial m (P.coeff m)).trans P.support_sum_monomial_coeff))).trans (neg_add_cancel _))))
  rw [map_add, aeval_X, map_one, add_eq_zero_iff_eq_neg] at c3Impl
  rw [c3Impl, neg_one_smul, neg_add_eq_zero] at ofNatCond
  have cf : ∀ n, (∑ m : P.support, monomial m.1 (c (some m))).coeff n = if h : n ∈ P.support then c (some ⟨n, h⟩) else 0 := fun n => by
    simp only [coeff_sum, coeff_monomial]
    split_ifs with h
    exacts [Eq.trans (Fintype.sum_eq_single (⟨n, h⟩ : P.support) fun m u => if_neg fun v => u (Subtype.ext v)) (if_pos rfl),
      Finset.sum_eq_zero fun m _ => if_neg fun v : m.1 = n => h (v ▸ m.2)]
  have constantCoeffEqAdd : (∑ m : P.support, monomial m.1 (c (some m))).support ⊆ P.support := fun n m =>
    by_contra fun h => mem_support_iff.1 m ((cf n).trans (dif_neg h))
  refine ⟨_, ⟨(totalDegree_le_of_support_subset constantCoeffEqAdd).trans (d.trans (xBound_3 _ _)), fun n => ?_⟩, constantCoeffEqAdd, ofNatCond.symm⟩
  rw [cf]
  split_ifs
  exacts [(c1 _).mono (matrixInProof_45 (matrixInProof_45 (c := 10) le_rfl)), matrixInProof_239 (le_trans (by omega) (addBound_56 69 g))]
end BoundedComplexity.K
