import P.PureShimuraBounds.PolydiscPointCounting.SumElimOptionEquivLeft
import P.PureShimuraBounds.PolydiscPointCounting.EvalEqZero
import P.PureShimuraBounds.ZariskiClosureBounds.DenIsIntegral

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.InvLeIffOneLeMulNormLePiNormTheory
open MvPolynomial AckLeAckLtAckRightTheory
open scoped Classical

theorem proj : SubmoduleTransposeCondition := fun s ζ F R o b r l Q q p p' h => by
  have u : 2 * R + 2 ≤ F^[0 + 1] R := o.powBoundInProof_11 (j := 1) b (le_trans (by nlinarith) (idealLeValuationBound R))
  have z := q.monoImp o (k := 0) (R' := R) (by omega) (by rw [Fintype.card_option, Fintype.card_fin]; omega)
  have w : ∀ x ≤ finrankEqSubmodule^[3] (finrankEqSubmodule^[3] (F^[0 + 1] R)), x ≤ F^[2] R := fun x a =>
    o.powBoundInProof_11 (j := 3 + 3) (k := 1) b (a.trans (Function.iterate_add_apply finrankEqSubmodule 3 3 _).ge)
  have v := u.trans (xLePow_2 3 _)
  generalize finrankEqSubmodule^[3] (F^[0 + 1] R) = L at z w v
  replace w : ∀ x ≤ finrankEqSubmodule (finrankEqSubmodule (finrankEqSubmodule L)), x ≤ F^[2] R := w
  have z1Impl := fun i => (z.prodGt i).mono le_rfl (bLePow_2 L)
  have z2Impl := fun i => ((z.evalGt_2 none).prodGt i).mono le_rfl (mulLeMax le_rfl (show R ≤ L by omega))
  have d : (ringHomBound Q p).degree = (ringHomBound Q p').degree := congrArg Finset.max (Finset.ext fun i => by
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, coeffEqEval_3, coeffEqEval_3, Ne, Ne,
      h _ ((z1Impl i).residueIdentity (o.le 2 R) (w _ ((bLePow_2 _).trans (bLePow_2 _))))])
  have n : ringHomBound Q p = 0 ↔ ringHomBound Q p' = 0 := by rw [← Polynomial.degree_eq_bot, d, Polynomial.degree_eq_bot]
  refine ⟨d, ?_⟩
  by_cases n0 : ringHomBound Q p = 0
  · rw [n0, n.1 n0]
  have key : ∀ x y : V r, (∀ P, MvPolynomialAevalCondition_8 ζ (F^[2] R) P → eval x P = 0 → eval y P = 0) → ringHomBound Q x ≠ 0 → ringHomBound Q y ≠ 0 →
      ∀ k ≤ R, (ringHomBound Q x).roots.toFinset.card ≤ k → (ringHomBound Q y).roots.toFinset.card ≤ k := fun x y h n n' k a => by
    have e := derivativeEqPderiv Q
    have c : Fintype.card (Fin (k + 1) ⊕ Fin (k + 1)) ≤ finrankEqSubmodule L := le_trans (by rw [Fintype.card_sum, Fintype.card_fin]; omega) (bLePow_2 L)
    simp only [univIdentity_5] at e n n' ⊢
    exact sMemEval (subringInProof_37 ζ R (finrankEqSubmodule L)) .aevalIff z1Impl z2Impl (e x) (e y) (fun M m => h _ ((subringInProof_37.det m).residueIdentity
      (w _ ((mulLeMax c (le_trans (by omega) (bLePow_2 L))).trans (bLePow_2 _)))
      (w _ (mulLeMax ((Nat.factorial_le c).trans (isUnitFactorial _)) (derivIdealSheafIterate_pow_le (by omega) (by omega)))))) n n'
  have g : ∀ x : V r, (ringHomBound Q x).roots.toFinset.card ≤ R := fun x =>
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ((natDegreeLeTotalDegree_5 Q x).trans q.asIdealEqP))
  exact le_antisymm (key p' p (fun P a => (h P a).2) (mt n.2 n0) n0 _ (g _) le_rfl) (key p p' (fun P a => (h P a).1) n0 (mt n.2 n0) _ (g _) le_rfl)

theorem mvPolynomialAeval_37 : ContainsSpecialLinearCondition_9 := fun s ζ => by
  have : ∀ R : ℕ, ∃ c : ℕ, ∀ P : MvPolynomial (Fin s) ℤ, TotalDegreeCondition R P → ‖aeval ζ P‖⁻¹ ≤ c := fun R => by
    obtain ⟨S, -, h⟩ := cardIff_2 (ζ := ζ) (κ := Empty) (R := R) (R' := R + s + 65536) le_add_self (by omega) (by rw [Fintype.card_empty]; omega)
    refine ⟨S.sup fun Q => ⌈‖Q.coeff 0‖⁻¹⌉₊, fun P p => Nat.ceil_le.1 ?_⟩
    simpa only [coeff_zero_C] using Finset.le_sup (f := fun Q : MvPolynomial Empty ℂ => ⌈‖Q.coeff 0‖⁻¹⌉₊) ((h (C (aeval ζ P))).2
      (MvPolynomialAevalCondition_8.supportMonomial_35 (d := 0) (totalDegree_C _).le fun w _ => ⟨P, p, by rw [Subsingleton.elim w 0, coeff_zero_C]⟩))
  choose c h using this
  refine ⟨fun t => A 9 t + (s + ⌈‖ζ‖⌉₊ + ∑ i ∈ Finset.range (t + 1), c i), ⟨fun x y l => add_le_add ((ack_mono_right 6).iterate 9 l)
    (add_le_add le_rfl (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega)))), fun _ => le_self_add⟩,
    ⟨(le_self_add.trans le_self_add).trans le_add_self, fun i => (norm_le_pi_norm ζ i).trans
      (Nat.ceil_le.1 ((le_add_self.trans le_self_add).trans le_add_self))⟩, fun t P p z => ?_⟩
  exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 z)).1 ((h t P p).trans (Nat.cast_le.2
    (((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ t)).trans le_add_self).trans le_add_self)))

theorem leTransLeAddSelf : ContainsSpecialLinearCondition_7 := fun s ζ R b l a => by
  have g : ∀ t x, x ≤ finrankEqSubmodule^[28] (t + R) → ((x : ℝ) + 1) ≤ (A 10 (t + R) : ℕ) := fun t x h => by
    have := powBoundUnfold (k := 28 + 1) (R := t + R) (le_trans b le_add_self)
    rw [Function.iterate_succ_apply'] at this
    exact_mod_cast ValInvImpTheory.up (((show x + 1 ≤ (x + 2) * (x + 2) by nlinarith).trans ((idealLeValuationBound x).trans (monotoneInProof h))).trans this) (by decide)
  refine ⟨⟨fun x y h => (ack_mono_right 6).iterate 10 (Nat.add_le_add_right h R),
    fun t => ValInvImpTheory.up (j := 9) ((ack_mono_right 6).iterate 9 le_self_add) (by decide)⟩,
    ⟨ValInvImpTheory.powIdentity_2 (l.trans le_add_self), fun i => (K.OptMemAlgebraicClosureIffTheory.denIsIntegral R _ (a i)).1.trans (g 0 R (le_add_self.trans (xLePow_2 _ _)))⟩, fun t P p z => ?_⟩
  have b' : 2 ≤ t + R := by unfold ContainsSpecialLinearImpl at b; omega
  have q := (matrixBind (σ := Empty) (R := t + R) (f := fun i => C (ζ i)) (T := map (Int.castRingHom ℂ) P) (by simp)
    (by rw [Fintype.card_fin]; omega) b' (fun i => matrixMvPolynomial_4 (subringMono (a i) le_add_self))
    ⟨(Finset.sup_mono (support_map_subset _ P)).trans (p.1.trans le_self_add), fun m => by
      rw [coeff_map]; exact subringInProof_14 ((p.2 m).trans (by push_cast; omega)) (by omega)⟩).2 0
  have e : bind₁ (fun i => C (ζ i)) (map (Int.castRingHom ℂ) P) = (C (aeval ζ P) : MvPolynomial Empty ℂ) := by
    clear p z q
    induction P using MvPolynomial.induction_on <;> simp [*]
  rw [e, coeff_zero_C] at q
  exact ((K.OptMemAlgebraicClosureIffTheory.denIsIntegral _ _ q).2.1 z).trans (mul_le_mul_of_nonneg_right (g t _ le_rfl) (norm_nonneg _))

end PureShimuraBounds.PolydiscPointCounting.InvLeIffOneLeMulNormLePiNormTheory
