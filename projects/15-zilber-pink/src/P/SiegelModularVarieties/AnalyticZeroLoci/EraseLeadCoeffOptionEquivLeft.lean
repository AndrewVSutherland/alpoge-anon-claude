import P.SiegelModularVarieties.AnalyticZeroLoci.ExistsRatNearIsAlgebraicRat
import P.SiegelModularVarieties.AnalyticZeroLoci.AtPrimeOptionEquivLeft
import P.SiegelThetaBounds.ThetaMapImages.WithReducibleLtAckRight
import P.PureShimuraBounds.ZariskiClosureBounds.OfRealHomAddConj
import P.PureShimuraBounds.ZariskiClosureBounds.LeadingCoeffLeOfAddLeLeft

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.EraseLeadNatDegreeLeAuxEraseLeadTheory
open MvPolynomial PureShimura.Z PureShimuraBounds.IdealMvPolynomialCondition_6 SiegelModularVarieties.IntegralClosureBounds.hMap_9
open SiegelOptimalBounds (E rBound addIdentity_3)
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10 mvPolynomialInProof_8 colIdentityMemValuationSubring BinaryPolynomialImpl subIff Indep)
open SiegelModularVarieties.F (AlgebraicNumbersImpl)
variable {σ ι τ : Type} {T : σ → ℂ} {a z : ℂ} {R Y : ℕ}

def frameInProof (T : σ → ℂ) (a : ℂ) (Y : ℕ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ subringInProof_5 T c Y ∧ subringInProof_5 T (c * a) Y
theorem finrankIdentity (hY : SiegelOptimalBounds.ContainsSpecialLinearImpl Y) {q : Polynomial (MvPolynomial σ ℤ)} (d : q.natDegree ≤ Y) (h : ∀ k, submoduleInProof_10 (q.coeff k) Y (2 ^ Y))
    (e : q.eval₂ (mvPolynomialInProof_8 T) a = 0) (n : q.map (mvPolynomialInProof_8 T) ≠ 0) : frameInProof T a (E 1 Y) := by
  induction c : q.support.card using Nat.strong_induction_on generalizing q with | _ m ih =>
  by_cases l : mvPolynomialInProof_8 T q.leadingCoeff = 0
  · have u : q.eraseLead.map (mvPolynomialInProof_8 T) = q.map (mvPolynomialInProof_8 T) := Polynomial.ext fun k => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.eraseLead_coeff]
      split_ifs with o
      exacts [(map_zero _).trans (o ▸ l.symm), rfl]
    refine ih _ (c ▸ Polynomial.eraseLead_support_card_lt fun o => n (by simp [o]))
      (Polynomial.eraseLead_natDegree_le_aux.trans d) (fun k => ?_) (by rw [← Polynomial.eval_map, u, Polynomial.eval_map, e]) (u ▸ n) rfl
    rw [Polynomial.eraseLead_coeff]
    split_ifs
    exacts [matrixMvPolynomial_17, h k]
  · exact ⟨_, l, (adjoinIffIdeal hY (h _)).up 1, lead hY d h e⟩
theorem frameInProof.mono {Y' : ℕ} (h : frameInProof T a Y) (l : Y ≤ Y') : frameInProof T a Y' := h.imp fun _ h => ⟨h.1, h.2.1.mono l, h.2.2.mono l⟩
theorem frameInProof_85 (hY : SiegelOptimalBounds.ContainsSpecialLinearImpl Y) (h : IsAlgebraicSubringCondition Y a) : frameInProof T a (E 1 Y) := by
  obtain ⟨P, P0, d, h, e⟩ := h
  have u : (mvPolynomialInProof_8 T).comp C = algebraMap ℤ ℂ := RingHom.ext_int _ _
  refine finrankIdentity hY (q := P.map C) (Polynomial.natDegree_map_le.trans d) (fun k => ?_) (by rw [Polynomial.eval₂_map, u]; exact e) ?_
  · rw [Polynomial.coeff_map]
    exact matrixMvPolynomial_9 (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h k)))
  · rwa [Polynomial.map_map, u, Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int]
theorem optionEquivLeftEqAeval_3 (t : ℂ) (Q : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ Q).map (mvPolynomialInProof_8 T)).eval t = aeval (fun o : Option σ => o.elim t T) Q := by
  rw [Polynomial.eval_map, (OptMemAlgebraicClosureIffTheory.opt _ _ Q).1]
  simp [mvPolynomialInProof_8]
theorem aevalIdentity_17 (p3Impl : subIff) (n : ℕ) {Q : MvPolynomial (Option σ) ℤ} {B : ℝ} (h : submoduleInProof_10 Q Y B) (b : 0 ≤ B)
    (d : ((optionEquivLeft ℤ σ Q).map (mvPolynomialInProof_8 T)).natDegree ≤ n) (u : (optionEquivLeft ℤ σ Q).map (mvPolynomialInProof_8 T) ≠ 0)
    (e : aeval (fun o : Option σ => o.elim z T) Q = 0) : ∃ Q : MvPolynomial (Option σ) ℤ, submoduleInProof_10 Q Y (2 ^ (n * Y) * B) ∧
      aeval (fun o : Option σ => o.elim z T) Q = 0 ∧ aeval (fun o : Option σ => o.elim z T) (pderiv none Q) ≠ 0 := by
  induction n generalizing Q B with
  | zero => exact absurd d (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root u ((optionEquivLeftEqAeval_3 z Q).trans e))).not_ge
  | succ n ih =>
    have l := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root u ((optionEquivLeftEqAeval_3 z Q).trans e))
    by_cases o : aeval (fun o : Option σ => o.elim z T) (pderiv none Q) = 0
    · have v : (optionEquivLeft ℤ σ (pderiv none Q)).map (mvPolynomialInProof_8 T) = ((optionEquivLeft ℤ σ Q).map (mvPolynomialInProof_8 T)).derivative := by
        rw [Polynomial.derivative_map, (OptMemAlgebraicClosureIffTheory.opt (mvPolynomialInProof_8 T) z Q).2]
      rw [add_one_mul, pow_add, mul_assoc]
      exact ih ((p3Impl _ Q Y B none).1 h) (by positivity) (v ▸ Nat.le_of_lt_succ ((Polynomial.natDegree_derivative_lt l.ne').trans_le d))
        (v ▸ mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero l.ne') o
    · exact ⟨Q, h.mono le_rfl (le_mul_of_one_le_left b (powBoundInProof_73 _)), e, o⟩
variable [Fintype σ] [Fintype ι] [Fintype τ]
theorem den (hY : SiegelOptimalBounds.ContainsSpecialLinearImpl Y) (c : Fintype.card τ ≤ Y) {u : τ → ℂ} (h : ∀ i, frameInProof T (u i) Y) :
    ∃ Δ : ℂ, Δ ≠ 0 ∧ ∀ o : Option τ, subringInProof_5 T (o.elim Δ fun i => Δ * u i) (E 2 Y) := by
  classical
  choose f pairIdentity f1 f2 using h
  have p (s : Finset τ) : subringInProof_5 T (∏ i ∈ s, f i) (E 1 Y) := by
    simpa using (adjoinIffIdeal (T := f) hY (matrixInProof_46 (submoduleMemCard s fun i _ => matrixMvPolynomial_2 i) ((mul_one _).trans_le (s.card_le_univ.trans c)))).algebraicIndependentEqZero hY c f1
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.2 fun i _ => pairIdentity i, fun o => ?_⟩
  rcases o with _ | i
  · exact (p _).up 1
  · rw [Option.elim_some, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact (p _).mul (hY.E 1) ((f2 i).up 1)
theorem pNeNatDegree (g : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (c : Fintype.card ι ≤ R) {x : ι → ℂ} (hx : ∀ i, frameInProof T (x i) (E 2 R)) {P : MvPolynomial (ι ⊕ Unit) ℂ}
    (p : PureShimuraBounds.matrixInProof_9 R P) (e : eval (Sum.elim x fun _ => z) P = 0) {t : ℂ} (n : eval (Sum.elim x fun _ => t) P ≠ 0) : frameInProof T z (E 5 R) := by
  classical
  have s : P.support.card ≤ (R + 1) ^ (R + 1) := (K.CastNeZeroValInjectiveTheory.valueEqZero_7 p.1).trans (Nat.pow_le_pow_right (by omega) (by simpa))
  have c' : Fintype.card (Option (ι ⊕ P.support)) ≤ E 1 R :=
    le_trans (b := R + (R + 1) ^ (R + 1) + 1) (by simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]; omega) (expIdentity_5 g)
  obtain ⟨Δ, hAevalGt, h⟩ := den (T := T) (g.E 2) (((Fintype.card_option.ge.trans' (Nat.le_succ _)).trans c').trans (rBound 1 _))
    (u := Sum.elim x fun m : P.support => P.coeff m) (Sum.forall.2 ⟨hx, fun m => (frameInProof_85 g (p.2 m)).mono (rBound 1 _)⟩)
  have d (m : P.support) : ∑ j, m.1 (.inl j) + m.1 (.inr ()) ≤ R := by
    have := (le_totalDegree m.2).trans p.1
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at this
  let q : Polynomial (MvPolynomial (Option (ι ⊕ P.support)) ℤ) := ∑ m : P.support, Polynomial.monomial (m.1 (.inr ()))
    (X (some (.inr m)) * X none ^ (R - ∑ j, m.1 (.inl j)) * ∏ j, X (some (.inl j)) ^ m.1 (.inl j))
  have v (t : ℂ) : q.eval₂ (mvPolynomialInProof_8 fun o => o.elim Δ fun i => Δ * Sum.elim x (fun m : P.support => P.coeff m) i) t =
      Δ ^ (R + 1) * eval (Sum.elim x fun _ => t) P := by
    rw [Polynomial.eval₂_finsetSum, eval_eq', ← Finset.sum_coe_sort P.support, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans (d m))
    rw [Polynomial.eval₂_monomial, Nat.sub_eq_of_eq_add' hr, show Δ ^ (R + 1) = _ from congrArg (fun n => Δ ^ (n + 1)) hr]
    simp only [mvPolynomialInProof_8, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_prod, aeval_X, Option.elim_some, Option.elim_none,
      Sum.elim_inl, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fintype.prod_sum_type,
      Fintype.sum_unique]
    ring
  obtain ⟨b, b0Impl, b1Impl, b2Impl⟩ := finrankIdentity (g.E 1) (q := q) (Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
    (Polynomial.natDegree_monomial_le _).trans (((Nat.le_add_left _ _).trans (d m)).trans (rBound 1 R))) (fun k => by
      rw [Polynomial.finsetSum_coeff]
      refine matrixInProof_46 (matrixMonomial (X := (R + 1) ^ (R + 1)) (Y := 1 + R + R * R) (fun m _ => ?_)
        ((Fintype.card_coe _).trans_le (s.trans Nat.lt_two_pow_self.le))) (expIdentity_5 g)
      rw [Polynomial.coeff_monomial]
      split_ifs
      · exact matrixInProof_99 (matrixInProof_99 (matrixMvPolynomial_2 _) (matrixInProof_46 (matrixInProof_265 (matrixMvPolynomial_2 _) _) (by omega))) (matrixInProof_46 (submoduleMemCard (Y := R) _ fun j _ =>
          matrixInProof_46 (matrixInProof_265 (matrixMvPolynomial_2 _) _) ((mul_one _).trans_le ((Finset.single_le_sum (f := fun j => m.1 (.inl j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ((Nat.le_add_right _ _).trans (d m))))) (Nat.mul_le_mul_right _ c))
      · exact matrixMvPolynomial_17) ((v z).trans (by rw [e, mul_zero])) fun o => mul_ne_zero (pow_ne_zero _ hAevalGt) n (by
        rw [← v, ← Polynomial.eval_map, o, Polynomial.eval_zero])
  exact ⟨b, b0Impl, (b1Impl.up 2).algebraicIndependentEqZero (g.E 4) (c'.trans (rBound 3 _)) h, (b2Impl.up 2).algebraicIndependentEqZero (g.E 4) (c'.trans (rBound 3 _)) h⟩
theorem depIdentity_6 (p1 : colIdentityMemValuationSubring) (p2 : BinaryPolynomialImpl) (g : SiegelOptimalBounds.ContainsSpecialLinearImpl R) {s : ℕ} (c : s ≤ R) {w : Fin s → ℂ} (h : rowInProof R w z) : frameInProof w z (E 2 R) := by
  obtain ⟨Q, a, b, d⟩ := h
  obtain ⟨a1, a2⟩ := p1 _ Q _ _ a
  refine finrankIdentity (g.E 1) (q := optionEquivLeft ℤ _ Q) (((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree _ _)).trans
    (a1.trans (rBound 1 R))) (fun k => (p2 _ _ R (2 ^ R) ((totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans a1) fun μ => by
      rw [optionEquivLeft_coeff_coeff]; exact a2 _).mono (rBound 1 R) ?_) (by rw [← Polynomial.eval_map, optionEquivLeftEqAeval_3, b]) fun o => d ?_
  · rw [Fintype.card_fin]
    exact_mod_cast (expIdentity_5 g (a := (R + 1) ^ s * 2 ^ R)).trans Nat.lt_two_pow_self.le
  · rw [← optionEquivLeftEqAeval_3, ← (OptMemAlgebraicClosureIffTheory.opt (mvPolynomialInProof_8 w) z Q).2, ← Polynomial.derivative_map, o, Polynomial.derivative_zero, Polynomial.eval_zero]
theorem finrankIdentity_5 (p3Impl : subIff) (g : SiegelOptimalBounds.ContainsSpecialLinearImpl Y) {s : ℕ} {w : Fin s → ℂ} (i : AlgebraicIndependent ℚ w) (h : frameInProof w z Y) : rowInProof (E 4 Y) w z := by
  obtain ⟨b, b0Impl, b1Impl, b2Impl⟩ := h
  obtain ⟨F, subfieldInProof_4, hcoordEach, NumberFieldLamCondition⟩ := mulIdentity_10 g {b} (by have := reindexFromBlocks g; simp only [Finset.card_singleton]; omega) (by simpa)
  obtain ⟨p, ⟨m, d, k⟩, e⟩ : subringInProof_5 w _ (E 3 Y) := (NumberFieldLamCondition b (Finset.mem_singleton_self b)).mul (g.E 2) (b2Impl.up 2)
  rw [← mul_assoc, div_mul_cancel₀ _ b0Impl] at e
  replace hcoordEach : submoduleInProof_10 F (E 3 Y) (2 ^ E 3 Y) := matrixInProof_46 hcoordEach (rBound 2 _)
  have g' := g.E 3
  change rowInProof (E 1 (E 3 Y)) w z
  generalize E 3 Y = Z at d k hcoordEach g' ⊢
  have pairIdentity : mvPolynomialInProof_8 w F ≠ 0 := fun o => subfieldInProof_4 (algebraicIndependent_iff.1 (i.restrictScalars (algebraMap ℤ ℚ).injective_int) F o)
  let Q : MvPolynomial (Option (Fin s)) ℤ := ∑ j ∈ Finset.range (p.natDegree + 1), rename some (p.coeff j) * (rename some F * X none) ^ j
  have v : (optionEquivLeft ℤ _ Q).map (mvPolynomialInProof_8 w) = (p.map (mvPolynomialInProof_8 w)).comp (Polynomial.C (mvPolynomialInProof_8 w F) * Polynomial.X) := Polynomial.funext fun t => by
    rw [optionEquivLeftEqAeval_3, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    simp [Q, mvPolynomialInProof_8, aeval_rename, Function.comp_def]
  obtain ⟨Q', h⟩ := aevalIdentity_17 (T := w) (z := z) p3Impl Z (Q := Q) (matrixMonomial (X := Z) (Y := Z + Z * (Z + 1)) (fun j hj => matrixInProof_99 (matrixRename _ (k j))
    (matrixInProof_46 (matrixInProof_265 (matrixInProof_99 (matrixRename _ hcoordEach) (matrixMvPolynomial_2 _)) j) (Nat.mul_le_mul_right _ ((Finset.mem_range_succ_iff.1 hj).trans d))))
    ((Finset.card_range _).trans_le (d.trans_lt Nat.lt_two_pow_self))) (by positivity)
    (by rw [v, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ pairIdentity, mul_one]; exact Polynomial.natDegree_map_le.trans d)
    (by rw [v, Ne, Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero pairIdentity)]; exact (m.map _).ne_zero)
    (by rw [← optionEquivLeftEqAeval_3, v, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, e])
  exact ⟨Q', h.1.mono (expIdentity_5 g') ((pow_add _ _ _).ge.trans (logHeightLeLog (expIdentity_5 g'))), h.2⟩
theorem evalElimGt (p1 : colIdentityMemValuationSubring) (p2 : BinaryPolynomialImpl) (p3Impl : subIff) : UniformBoundsCondition fun η I R => ∀ z : ℂ, SubmoduleMatrixCondition ℂ R η z → rowInProof (A 3 R) (η ∘ I) z := fun s κ _ η I R g n h z r => by
  obtain ⟨P, p, e, t, u⟩ := r ()
  have v (t : ℂ) : eval (Sum.elim (fun i : κ × Unit => η i.1) fun _ : Unit => t) P = ev (η, t) P :=
    congrArg (eval · P) (funext fun i => by cases i <;> rfl)
  have c : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective _ h.1.injective.of_comp).trans n)
  exact (finrankIdentity_5 p3Impl (SiegelOptimalBounds.ContainsSpecialLinearImpl.E g 5) h.1 (pNeNatDegree g (by simpa) (fun i : κ × Unit => depIdentity_6 p1 p2 g c (h.2 i.1)) p ((v z).trans e)
    ((v t).trans_ne u))).mono ((addIdentity_3 4 5 R).trans_le (singleIdentity 9 R g (expIdentity_5 g)))
theorem subringAddBound (p1 : colIdentityMemValuationSubring) (p2 : BinaryPolynomialImpl) (p3Impl : subIff) : IndepCondition_2 := fun s κ _ η I R g n h z r =>
  (evalElimGt p1 p2 p3Impl s κ η I R g n h z r).mono (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) R)

omit [Fintype ι] in
theorem lift {P : MvPolynomial ι ℂ} (h : PureShimuraBounds.matrixInProof_9 R P) : ∃ P' : MvPolynomial ι AlgebraicNumbersImpl, ∀ x, aeval x P' = eval x P := by
  obtain ⟨P, rfl⟩ : P ∈ (MvPolynomial.map (algebraMap AlgebraicNumbersImpl ℂ)).range := mem_range_map_iff_coeffs_subset.2 fun c hc => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    obtain ⟨p, p0, -, -, e⟩ := h.2 m
    exact ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨p, p0, e⟩)⟩, rfl⟩
  exact ⟨P, fun x => (aeval_map_algebraMap ℂ x P).symm⟩
theorem addSubmonoidGtMul_2 {α : Type} [LstSubgroupCondition ℂ α] (g : ContainsSpecialLinearImpl R) (n : contDiffAtEqFderiv ℂ α ≤ R) (k : ℕ) {f f' : α → ℂ} (h : addSubmonoidInProof ℂ (A k R) f) (h' : addSubmonoidInProof ℂ (A k R) f') :
    (addSubmonoidInProof ℂ (A (k + 1) R) fun a => f a + f' a) ∧ addSubmonoidInProof ℂ (A (k + 1) R) fun a => f a * f' a := by
  have l := Z.rBound_3 k R
  rw [addEqAck]
  simpa using (K.P.mNePolynomial ℂ α α _ (logLePow_3 g l) (n.trans l) (n.trans l)).2.2.2.2.2.1 Bool Finset.univ (cond · f f')
    (K.P.starIdentity (logLePow_3 g l) (k := 2)) fun i _ => by cases i; exacts [h', h]
theorem mulEqPow_2 (p1 : colIdentityMemValuationSubring) (p2 : BinaryPolynomialImpl) (p3Impl : subIff) (sp : ProofCondition) : SubalgebraEndCondition_2 := fun s κ _ η I R g n h x hx ind P Q p q => by
  obtain ⟨P', e⟩ := lift p
  obtain ⟨Q', e'⟩ := lift q
  have v (y : κ → ℂ) : aeval y (rename Prod.fst (P' - Q')) = ev y P - ev y Q := by rw [aeval_rename, map_sub, e, e']; rfl
  refine ⟨fun a => by_contra fun b => ?_, fun a => sub_eq_zero.1 ((v x).symm.trans (aevalEqZero_12.1 hx _ ((v η).trans (sub_eq_zero.2 a))))⟩
  have l : R < A 1 R := lt_ack_right 6 R
  have g' := logLePow_3 g l.le
  have n0 : contDiffAtEqFderiv ℂ (κ → ℂ) ≤ R := (show Fintype.card (κ × Unit) = _ by simp).trans_le n
  have n1 : contDiffAtEqFderiv ℂ ((κ → ℂ) × ℂ) ≤ A 1 R := (Fintype.card_sum (α := κ × Unit) (β := Unit)).trans_le (n0.trans_lt l)
  obtain ⟨-, f1, f2, -⟩ := K.P.mNePolynomial ℂ (κ → ℂ) ℂ _ g' (n0.trans l.le) (K.P.starIdentity g' (k := 1))
  have f3Impl (P) (p : PureShimuraBounds.matrixInProof_9 R P) : addSubmonoidInProof ℂ (A 1 (A 1 R)) fun a : (κ → ℂ) × ℂ => ev a.1 P :=
    (K.P.mNePolynomial ℂ _ _ _ g' n1 (n0.trans l.le)).2.2.2.2.1 ℂ _ (ev · P) f1 fun _ => ⟨P, matrixInProof_151 p l.le, fun _ => rfl⟩
  have f4 : addSubmonoidInProof ℂ (A 1 R) fun _ : (κ → ℂ) × ℂ => (-1 : ℂ) := K.P.coeffEqSupport fun _ => K.P.polynomialMonomial (z := (-1 : ℂ)) g' 1 (by omega) (by norm_num)
  obtain ⟨G, submonoidInProof, G2⟩ := (addSubmonoidGtMul_2 g' n1 3 (addSubmonoidGtMul_2 g' n1 2 (addSubmonoidGtMul_2 g' n1 1 (K.P.mono f2 (Z.rBound_3 1 _)) (f3Impl P p)).2 (K.P.mono f4 (Z.rBound_3 2 _))).1
    (K.P.mono (addSubmonoidGtMul_2 g' n1 1 (addSubmonoidGtMul_2 g' n1 0 f4 f2).2 (f3Impl Q q)).2 (monotoneIterateOfIdLeLtAckRightLe_2 (by omega) _))).1 ()
  have MvPolynomialIdealCondition (t : ℂ) : ev (η, t) G = t * (ev η P - ev η Q) - 1 := (G2 _).symm.trans (by
    change t * ev η P + -1 + -1 * t * ev η Q = _
    ring)
  have i := inv_mul_cancel₀ (sub_ne_zero.2 b : ev η P - ev η Q ≠ 0)
  have addBound_3 := Z.rBound_3 5 R
  have argumentInProof_5 := l.trans_le (monotoneIterateOfIdLeLtAckRightLe_2 (show 1 ≤ 8 by omega) R)
  obtain ⟨y, hy, rfl⟩ := sp s (Option κ) (·.elim (ev η P - ev η Q)⁻¹ η) (some ∘ I) (A 8 R) (logLePow_3 g argumentInProof_5.le)
    (Fintype.card_option.trans_le (n.trans_lt argumentInProof_5)) ⟨h.1, Option.forall.2 ⟨addIdentity_20 3 5 R ▸ evalElimGt p1 p2 p3Impl s κ η I _ (logLePow_3 g addBound_3) (n.trans addBound_3)
      (h.mono addBound_3) _ fun _ => ⟨G, addIdentity_20 4 1 R ▸ submonoidInProof, (MvPolynomialIdealCondition _).trans (sub_eq_zero.2 i), 0, (MvPolynomialIdealCondition 0).trans_ne (by simp)⟩,
      fun j => (h.2 j).mono argumentInProof_5.le⟩⟩ κ some I rfl x hx (addEqAck 8 R ▸ ind)
  have := aevalEqZero_12.1 hy (X none * rename some (rename Prod.fst (P' - Q')) - 1) (by
    rw [map_sub, map_mul, aeval_X, aeval_rename, v, map_one]; exact sub_eq_zero.2 i)
  rw [map_sub, map_mul, aeval_rename, v, sub_eq_zero.2 (show ev (y ∘ some) P = ev (y ∘ some) Q from a)] at this
  simp at this

end PureShimuraBounds.Z.EraseLeadNatDegreeLeAuxEraseLeadTheory
