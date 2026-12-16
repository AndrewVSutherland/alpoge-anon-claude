import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ScalarColumnImage
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.PolynomialMvPolynomial
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.SignIsIntegralOne

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A.subgroupInProof
open MvPolynomial Metric Matrix PureShimura.W
variable {n : ℕ}
structure matrixInProof_9 (p : MvPolynomial (Fin n) ℂ) (C : ℕ) (x ρ : Fin n → ℂ) (ψ : (Fin n → ℂ) → Fin n → ℂ) : Prop where
  z : ψ 0 = x
  d : DifferentiableOn ℂ ψ (ball 0 1)
  ne : ∀ v ∈ ball 0 1, eval (ψ v) p ≠ 0
  tr : ∀ j, ∃ a, ‖x j - ρ j‖ ≤ C * ‖a‖ ∧ ∀ t, ψ (Pi.single j t) j = x j + t * a ∧ ∀ i, j < i → ψ (Pi.single j t) i = x i
  al : ∀ w, ‖w‖ ≤ 1 → ∃ V : Submodule ℂ (mvPowerSeries_7 → ℂ), filterPadicAlgCl V C ∧ Subtype.val ∈ V ∧ ∀ i, (fun s : mvPowerSeries_7 => ψ (s.1 • w) i) ∈ V
theorem matrixInProof_9.mono {p p' C C' x ρ ψ} (h : matrixInProof_9 (n := n) (p' * p) C x ρ ψ) (c : C ≤ C') : matrixInProof_9 p C' x ρ ψ :=
  ⟨h.z, h.d, fun v m => right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne (h.ne v m)), fun j => (h.tr j).imp fun _ a =>
    ⟨a.1.trans (by gcongr), a.2⟩, fun w m => (h.al w m).imp fun _ a => ⟨a.1.mono c, a.2⟩⟩
theorem aevalNeIdeal {w : Fin n → ℂ} (h : ‖w‖ ≤ 1) : Set.MapsTo (· • w) mvPowerSeries_7 (ball 0 1) := fun s m => mem_ball_zero_iff.2
  ((norm_smul s w).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (mem_ball_zero_iff.1 m) h))
theorem aevalIdentity_116 (y : Fin n → mvPowerSeries_7 → ℂ) (p : MvPolynomial (Fin n) ℂ) (s : mvPowerSeries_7) : aeval y p s = eval (y · s) p := by
  induction p using MvPolynomial.induction_on <;> simp [*]
theorem finSuccEquivLeTotalDegree_9 (f : MvPolynomial (Fin (n + 1)) ℂ) (i : ℕ) : ((finSuccEquiv ℂ n f).coeff i).totalDegree ≤ f.totalDegree := by
  by_cases h : (finSuccEquiv ℂ n f).coeff i = 0
  exacts [by simp [h], le_self_add.trans (totalDegree_coeff_finSuccEquiv_add_le f i h)]
theorem finSuccEquivLeTotalDegree (f : MvPolynomial (Fin (n + 1)) ℂ) : (finSuccEquiv ℂ n f).natDegree ≤ f.totalDegree :=
  (natDegree_finSuccEquiv f).trans_le (degreeOf_le_totalDegree f 0)
theorem rtImpl {f : MvPolynomial (Fin (n + 1)) ℂ} {Z C : ℕ} (d : f.totalDegree < Z) {V : Submodule ℂ (mvPowerSeries_7 → ℂ)} (h : filterPadicAlgCl V C)
    {y : Fin n → mvPowerSeries_7 → ℂ} (m : ∀ i, y i ∈ V) {g : mvPowerSeries_7 → ℂ} (e : ∀ s, eval (y · s) (finSuccEquiv ℂ n f).leadingCoeff ≠ 0 ∧
      ((finSuccEquiv ℂ n f).map (eval (y · s))).eval (g s) = 0) : filterPadicAlgCl (V ⊔ ℂ ∙ g) (C * Z * Z) := by
  have : Inhabited mvPowerSeries_7 := ⟨⟨0, mem_ball_self one_pos⟩⟩
  refine (h.countableLeIntermediateField (d := (finSuccEquiv ℂ n f).natDegree) (fun i => h.ev m (finSuccEquivLeTotalDegree_9 f i)) (Pi.isUnit_iff.2 fun s =>
    ((aevalIdentity_116 y _ s).trans_ne (e s).1).isUnit) (funext fun s => ?_)).mono (Nat.mul_le_mul (Nat.mul_le_mul_left C d) ((finSuccEquivLeTotalDegree f).trans d.le))
  simpa [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le Polynomial.natDegree_map_le), aevalIdentity_116] using (e s).2
theorem ballEval (m : ℕ) (G : (Fin n → ℂ) → Polynomial ℂ) (h0 : ∀ k, DifferentiableOn ℂ (fun u => (G u).coeff k) (ball 0 1))
    (h1 : ∀ u ∈ ball 0 1, (G u).natDegree ≤ m ∧ (G u).coeff m ≠ 0) (h2 : ∀ u v, (G u).eval v = 0 → (G u).derivative.eval v ≠ 0) :
    ∀ u₀ ∈ ball 0 1, ∀ v₀, (G u₀).eval v₀ = 0 → ∃ g, DifferentiableOn ℂ g (ball 0 1) ∧ g u₀ = v₀ ∧
      (∀ u ∈ ball 0 1, (G u).eval (g u) = 0) ∧ ∀ g', ContinuousOn g' (ball 0 1) → (∀ u ∈ ball 0 1, (G u).eval (g' u) = 0) →
        ∀ u ∈ ball 0 1, g u = g' u → Set.EqOn g g' (ball 0 1) :=
  fun _ a _ b => DerivDivConstIsClosedMapTheory.existsDifferentiableOnEval isOpen_ball (convex_ball 0 1) m G h0 h1 (fun u _ => h2 u) a b
theorem up {f : MvPolynomial (Fin (n + 1)) ℂ} {Z m : ℕ} (L : submoduleInProof_19 Z) (z : 30 ≤ Z) (d : f.totalDegree < Z) {D} (R : mvPowerSeries (finSuccEquiv ℂ n f) D m)
    {x ρ ψ} (h : matrixInProof_9 ((finSuccEquiv ℂ n f).leadingCoeff * D) Z x ρ ψ) {t : ℂ} (t0 : eval (Fin.cons t x) f ≠ 0) (t1 : eval (Fin.cons 0 x) f = 0) :
    ∃ τ φ, eval (Fin.cons τ x) f = 0 ∧ matrixInProof_9 f (Z ^ 8) (Fin.cons t x) (Fin.cons τ ρ) φ := by
  choose ω R using R
  have n0 := fun u a => mul_ne_zero_iff.1 ((map_mul _ _ _).symm.trans_ne (h.ne u a))
  have de := fun p : MvPolynomial (Fin n) ℂ => (AnalyticOnNhd.eval_mvPolynomial p).differentiableOn.comp h.d (Set.mapsTo_univ _ _)
  have colIdentity := fun u a v k => ballEval m (fun u => fractionRingAlgebraMap ((finSuccEquiv ℂ n f).map (ev (ψ u))))
    (fun k => ((de (ω k)).mul ((de D).inv fun u a => (n0 u a).2)).congr fun u a => (eq_mul_inv_iff_mul_eq₀ (n0 u a).2).2
      ((mul_comm _ _).trans (R k _ (h.ne u a)).2)) (fun u a => by
      rw [← (R 0 _ (h.ne u a)).1, monicInProof_14.coeff_natDegree]; exact ⟨le_rfl, one_ne_zero⟩) (fun _ _ => derivativeNeZero_7) u a v
      ((evalIff_27 (uEqTop (n0 u a).1)).2 k)
  have b0Impl := mem_ball_self (x := (0 : Fin n → ℂ)) (one_pos (α := ℝ))
  simp only [eval_eq_eval_mv_eval', ← h.z] at t0 t1 ⊢
  obtain ⟨τ, hOneBound_28, bsInProof⟩ := Set.exists_min_image _ (fun τ => ‖t - τ‖) (Polynomial.finite_setOf_isRoot (uEqTop (n0 0 b0Impl).1)) ⟨0, t1⟩
  obtain ⟨r, r1, rfl, r2, addBound⟩ := colIdentity 0 b0Impl τ hOneBound_28
  have δ0 : 0 < ‖t - r 0‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => t0 (e ▸ hOneBound_28))
  have cardIdentity_2 : (30 : ℝ) ≤ Z := by exact_mod_cast z
  have connInProof : (1 : ℝ) ≤ Z ^ 5 := one_le_pow₀ (by linarith)
  obtain ⟨ε, e1⟩ : ∃ ε : ℂ, (Z : ℝ) ^ 7 * ‖ε‖ = 1 := ⟨((Z : ℂ) ^ 7)⁻¹, by
    rw [norm_inv, norm_pow, Complex.norm_natCast]; exact mul_inv_cancel₀ (by positivity)⟩
  have e2 : (Z : ℝ) * (2 * (Z * Z * Z * Z * Z) + 1 : ℕ) * ‖ε‖ ≤ 1 / 10 := by
    rw [← e1, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg ε)
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 cardIdentity_2) (show (0 : ℝ) ≤ Z ^ 6 by positivity), mul_le_mul_of_nonneg_left connInProof (Nat.cast_nonneg Z)]
  have e3Impl : ‖ε‖ ≤ 1 / 2 := by nlinarith [norm_nonneg ε, cardIdentity_2.trans (le_self_pow₀ (n := 7) (by linarith) (by omega))]
  have e4 : ε ∈ mvPowerSeries_7 := mem_ball_zero_iff.2 (by linarith)
  have tendstoGtCoeff : ∀ v : Fin (n + 1) → ℂ, ‖v‖ ≤ 1 → ‖Fin.tail v‖ ≤ 1 := fun v a =>
    (pi_norm_le_iff_of_nonneg one_pos.le).2 fun i => (norm_le_pi_norm v _).trans a
  have mp : Set.MapsTo (fun v : Fin (n + 1) → ℂ => ε • Fin.tail v) (ball 0 1) (ball 0 1) := fun v a =>
    aevalNeIdeal (tendstoGtCoeff v (mem_ball_zero_iff.1 a).le) e4
  have dt : DifferentiableOn ℂ (fun v : Fin (n + 1) → ℂ => ε • Fin.tail v) (ball 0 1) := by unfold Fin.tail; fun_prop
  have fl := fun (w : Fin n → ℂ) (a : ‖w‖ ≤ 1) (g : (Fin n → ℂ) → ℂ) 
      (b : ∀ u ∈ ball 0 1, (fractionRingAlgebraMap ((finSuccEquiv ℂ n f).map (ev (ψ u)))).eval (g u) = 0) V C (k : filterPadicAlgCl V C) m =>
    rtImpl d k (y := fun i s => ψ (s.1 • w) i) (g := fun s => g (s.1 • w)) m fun s => ⟨(n0 _ (aevalNeIdeal a s.2)).1, (evalIff_27 (uEqTop (n0 _ (aevalNeIdeal a s.2)).1)).1 (b _ (aevalNeIdeal a s.2))⟩
  refine ⟨_, fun v => Fin.cons (r (ε • Fin.tail v) + (t - r 0) * (1 + v 0 / 4)) (ψ (ε • Fin.tail v)), hOneBound_28, ?g1,
    differentiableOn_pi.2 (Fin.cases ((r1.comp dt mp).add (by fun_prop)) (differentiableOn_pi.1 (h.d.comp dt mp))), fun v a k => ?g2,
    Fin.cases ⟨(t - r 0) / 4, ?continuousLinearMapInProof, fun s => ?subgroupInProof_2⟩ fun j => ?decayLog, fun w a => ?liftExistsNatGe⟩
  case g1 => simp [show Fin.tail (0 : Fin (n + 1) → ℂ) = 0 from rfl]
  case g2 =>
    rw [eval_eq_eval_mv_eval'] at k
    obtain ⟨g, g1, g2, continuousLinearMapInProof, -⟩ := colIdentity _ (mp a) _ k
    replace a := (mem_ball_zero_iff.1 a).le
    have v0 : ‖(t - r 0) * (v 0 / 4)‖ ≤ ‖t - r 0‖ / 4 := by
      rw [← mul_div_assoc, norm_div, norm_mul, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right δ0.le ((norm_le_pi_norm v 0).trans a)) zero_le_four
    have lw := aevalNeIdeal (tendstoGtCoeff v a)
    obtain ⟨V, v1, v2, v3⟩ := h.al _ (tendstoGtCoeff v a)
    have dg : DifferentiableOn ℂ (fun s : ℂ => r (s • Fin.tail v) - g (s • Fin.tail v)) mvPowerSeries_7 := (r1.sub g1).comp (by fun_prop) lw
    have := existsArithmeticAbelianHeights L dg (fun s b e => by
      rw [show (t - r 0) * (v 0 / 4) = -(t - r 0) by
        linear_combination -g2 - addBound g g1.continuousOn continuousLinearMapInProof _ (lw b) (sub_eq_zero.1 e) (lw e4), norm_neg] at v0
      linarith) (val (fl _ (tendstoGtCoeff v a) g continuousLinearMapInProof _ _ (fl _ (tendstoGtCoeff v a) r r2 _ _ v1 v3) fun i => Submodule.mem_sup_left (v3 i))
      (Submodule.mem_sup_left (Submodule.mem_sup_left v2)) (sub_mem (Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _))) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))) dg) e3Impl
      (Nat.cast_nonneg Z) e2
    rw [g2, zero_smul, show ∀ c, c - (c + (t - r 0) * (1 + v 0 / 4)) - (r 0 - g 0) = -(t - g 0) - (t - r 0) * (v 0 / 4) from
      fun c => by ring, ← sub_sub_sub_cancel_left (g 0) (r 0) t] at this
    linarith [bsInProof _ ((evalIff_27 (uEqTop (n0 0 b0Impl).1)).1 (continuousLinearMapInProof 0 b0Impl)), norm_sub_le (t - g 0) (t - r 0), norm_neg (t - g 0),
      norm_sub_norm_le (-(t - g 0)) ((t - r 0) * (v 0 / 4))]
  case continuousLinearMapInProof =>
    rw [Fin.cons_zero, Fin.cons_zero, norm_div, Complex.norm_ofNat, Nat.cast_pow]
    nlinarith [cardIdentity_2.trans (le_self_pow₀ (n := 8) (by linarith) (by omega))]
  case subgroupInProof_2 =>
    beta_reduce
    rw [show ε • Fin.tail (Pi.single 0 s : Fin (n + 1) → ℂ) = 0 from funext fun i => by simp [Fin.tail]]
    exact ⟨by simp only [Fin.cons_zero, Pi.single_eq_same]; ring, Fin.cases (fun k => absurd k (lt_irrefl _)) fun _ _ => rfl⟩
  case decayLog =>
    obtain ⟨c, c1, c2⟩ := h.tr j
    refine ⟨ε * c, ?_, fun s => ?_⟩
    · rwa [h.z, norm_mul, Nat.cast_pow, pow_succ', mul_assoc, ← mul_assoc _ ‖ε‖, e1, one_mul]
    beta_reduce
    rw [show ε • Fin.tail (Pi.single j.succ s : Fin (n + 1) → ℂ) = Pi.single j (s * ε) from funext fun i => by
      simp [Fin.tail, Pi.single_apply, mul_comm], h.z, ← mul_assoc]
    exact ⟨(c2 _).1, Fin.cases (fun k => absurd k (Fin.not_lt_zero _)) fun i k => (c2 _).2 i (Fin.succ_lt_succ_iff.1 k)⟩
  case liftExistsNatGe =>
    have b := (mem_ball_zero_iff.1 (aevalNeIdeal (tendstoGtCoeff w a) e4)).le
    obtain ⟨V, v1, v2, v3⟩ := h.al _ b
    simp only [show ∀ s : ℂ, ε • Fin.tail (s • w) = s • ε • Fin.tail w from fun s => smul_comm ε s (Fin.tail w)]
    refine ⟨_, (fl _ b r r2 _ _ v1 v3).mono (by rw [← pow_three']; exact Nat.pow_le_pow_right (by omega) (by omega)),
      Submodule.mem_sup_left v2, Fin.cases (Set.mem_of_eq_of_mem (funext fun s => ?_) (add_mem (Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _)) (Submodule.mem_sup_left (V.smul_mem (t - r 0) (add_mem v1.1 (V.smul_mem (w 0 / 4) v2))))))
      fun i => Submodule.mem_sup_left (v3 i)⟩
    simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; ring

variable {σ : Type} {p q : MvPolynomial σ ℂ} {B B' : ℝ} {N N' : ℕ}
variable (B N p) in
def HsInProof : Prop := p.totalDegree ≤ N ∧ ∀ μ, PowLePowRightOneLeTwoCondition B (p.coeff μ)
theorem HsInProof.mono (h : HsInProof p B N) (b : B ≤ B') (c : N ≤ N') : HsInProof p B' N' := ⟨h.1.trans c, fun μ => ConsInjectiveIffLinearIndependentTheory.mono (h.2 μ) b⟩
theorem HsInProof.natDegreeNeEval {ι : Type} (s : Finset ι) (c : ι → ℤ) (f : ι → MvPolynomial σ ℂ) (h : ∀ i, HsInProof (f i) B N)
    (k : ∑ i ∈ s, |(c i : ℝ)| ≤ Real.exp B') : HsInProof (∑ i ∈ s, (c i : MvPolynomial σ ℂ) * f i) (B' + B) N := by
  simp only [← map_intCast (C : ℂ →+* MvPolynomial σ ℂ), C_mul']
  exact ⟨totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (h i).1, fun μ => by
    rw [coeff_sum]; exact ConsInjectiveIffLinearIndependentTheory.natDegreeNeEval s c _ (fun i _ => (h i).2 μ) k⟩
open Finset.HasAntidiagonal in
theorem HsInProof.mul (h : HsInProof p B N) (h' : HsInProof q B' N') : HsInProof (p * q) ((N + N' : ℕ) + (B + B')) (N + N') := by
  classical
  have d := (totalDegree_mul p q).trans (add_le_add h.1 h'.1)
  refine ⟨d, fun μ => (em (μ ∈ (p * q).support)).elim (fun m => ?_) fun m => by rw [notMem_support_iff.1 m]; exact ConsInjectiveIffLinearIndependentTheory.aevalIff⟩
  have := ConsInjectiveIffLinearIndependentTheory.natDegreeNeEval (B' := (N + N' : ℕ)) (antidiagonal μ) 1 _ (fun x _ => ConsInjectiveIffLinearIndependentTheory.mul (h.2 x.1) (h'.2 x.2)) (by
    have c := Finset.card_le_card_of_injOn (s := antidiagonal μ) (t := Finset.Iic μ) Prod.fst (fun x a => Finset.mem_Iic.2
      (le_self_add.trans_eq (mem_antidiagonal.1 a))) fun x a y b e => Prod.ext e (add_left_cancel (a := x.1)
        ((mem_antidiagonal.1 a).trans ((mem_antidiagonal.1 b).symm.trans (congrArg (· + y.2) e.symm))))
    rw [Finsupp.card_Iic, ← Nat.cast_le (α := ℝ), Nat.cast_prod] at c
    refine (le_of_eq (by simp)).trans (c.trans (le_trans ?_ (Real.exp_le_exp.2 (Nat.cast_le.2 ((le_totalDegree m).trans d)))))
    rw [Finsupp.sum, Nat.cast_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => by rw [Nat.card_Iic, Nat.cast_succ]; exact Real.add_one_le_exp _)
  simpa only [coeff_mul, Pi.one_apply, Int.cast_one, one_mul] using this
theorem HsInProof.inlMemInr {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℂ) (h : ∀ i, HsInProof (f i) B N) :
    HsInProof (∏ i ∈ s, f i) (s.card * (B + s.card * N)) (s.card * N) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun μ => by
      rw [Finset.prod_empty, coeff_one]; split_ifs; exacts [ConsInjectiveIffLinearIndependentTheory.mono ConsInjectiveIffLinearIndependentTheory.ackMembership (by simp), ConsInjectiveIffLinearIndependentTheory.aevalIff]⟩
  | insert i s k ih =>
    rw [Finset.prod_insert k, Finset.card_insert_of_notMem k]
    exact ((h i).mul ih).mono (by push_cast; nlinarith [show (0 : ℝ) ≤ s.card * N by positivity]) (by rw [add_mul, one_mul, add_comm])
theorem HsInProof.det {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ (MvPolynomial σ ℂ)) (h : ∀ i j, HsInProof (M i j) B N) {r : ℕ}
    (e : Fintype.card κ = r) : HsInProof M.det (r * r + r * (B + r * N)) (r * N) := by
  rw [det_apply', ← e]
  refine HsInProof.natDegreeNeEval _ (fun π : Equiv.Perm κ => (π.sign : ℤ)) _ (fun π => HsInProof.inlMemInr _ _ fun i => h _ _) ?_
  simp only [← Int.cast_abs, Int.abs_eq_natAbs, Int.units_natAbs, Finset.sum_const, Finset.card_univ, Fintype.card_perm, e]
  rw [Real.exp_nat_mul]
  refine le_trans (by simpa using Nat.cast_le (α := ℝ).2 (Nat.factorial_le_pow r)) (pow_le_pow_left₀ (Nat.cast_nonneg r) ?_ r)
  linarith [Real.add_one_le_exp (r : ℝ)]
theorem HsInProof.supportEqAlgebraMap {τ : Type} (h : HsInProof p B N) {f : σ → τ} (i : Function.Injective f) : HsInProof (rename f p) B N :=
  ⟨(totalDegree_rename_le f p).trans h.1, fun μ => (em ((rename f p).coeff μ = 0)).elim (fun z => by rw [z]; exact ConsInjectiveIffLinearIndependentTheory.aevalIff) fun z => by
    obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero f p μ z
    rw [coeff_rename_mapDomain f i]; exact h.2 u⟩
theorem HsInProof.finSuccEquivGtScalarColumnImage {f : MvPolynomial (Fin (n + 1)) ℂ} (h : HsInProof f B N) (n2Impl : 2 ≤ N) (b : N ≤ B) {m : ℕ} (d : m ≤ N) (I : Fin m ⊕ Fin m → ℕ) :
    HsInProof ((finSuccEquiv ℂ n f).leadingCoeff * (of fun p => scalarColumnImage (finSuccEquiv ℂ n f) m (I p)).det) (B ^ 7) (N ^ 7) := by
  have finrankEqProd : (2 : ℝ) ≤ N := by exact_mod_cast n2Impl
  have matrixInProof_6 : (m : ℝ) ≤ N := by exact_mod_cast d
  have z : HsInProof (0 : MvPolynomial (Fin n) ℂ) (N + B) N := ⟨by simp, fun _ => ConsInjectiveIffLinearIndependentTheory.aevalIff⟩
  have c : ∀ i, HsInProof ((finSuccEquiv ℂ n f).coeff i) B N := fun i => ⟨(finSuccEquivLeTotalDegree_9 f i).trans h.1, fun μ => by
    rw [finSuccEquiv_coeff_coeff]; exact h.2 _⟩
  have c' : ∀ i, HsInProof ((finSuccEquiv ℂ n f).derivative.coeff i) (N + B) N := fun i => by
    rw [Polynomial.coeff_derivative]
    rcases le_or_gt (i + 1) N with k | k
    · simpa [mul_comm] using HsInProof.natDegreeNeEval (B' := N) {i} (fun i => i + 1) _ (fun i => c (i + 1)) (by
        rw [Finset.sum_singleton, abs_of_nonneg (by positivity)]
        exact le_trans (by exact_mod_cast k.trans N.le_succ) (Real.add_one_le_exp N))
    · rwa [Polynomial.coeff_eq_zero_of_natDegree_lt (((finSuccEquivLeTotalDegree f).trans h.1).trans_lt k), zero_mul]
  refine ((c _).mul (HsInProof.det (B := N + B) (N := N) (r := m + m) _ (fun p q => ?_) (by simp))).mono ?_ ?_
  · cases q <;> simp only [scalarColumnImage, of_apply, Sum.elim_inl, Sum.elim_inr, Polynomial.coeff_X_pow_mul'] <;> split_ifs
    exacts [(c _).mono (by linarith) le_rfl, z, c' _, z]
  · push_cast
    have b0Impl : 0 ≤ B := by linarith
    have := matrixInProof_6.trans b
    calc _ ≤ B + (B + B) * B + (B + ((B + B) * (B + B) + (B + B) * (B + B + (B + B) * B))) := by gcongr
      _ ≤ 2 ^ 4 * B ^ 3 := by nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.2 (finrankEqProd.trans b))]
      _ ≤ B ^ 4 * B ^ 3 := by gcongr; linarith
      _ = _ := by ring
  · calc _ ≤ 2 ^ 5 * N ^ 2 := by nlinarith
      _ ≤ N ^ 5 * N ^ 2 := by gcongr
      _ = _ := by ring
theorem tow {c₀ : ℕ} (L : ∀ Z : ℕ, c₀ ≤ Z → submoduleInProof_19 Z) (n : ℕ) : ∃ c : ℕ, ∀ (p : MvPolynomial (Fin n) ℂ) (N : ℕ) (B : ℝ), p ≠ 0 → 2 ≤ N → N ≤ B →
    HsInProof p B N → ∃ q : Fin n → MvPolynomial (Fin n) ℂ, (∀ j, q j ≠ 0 ∧ HsInProof (q j) (B ^ c) (N ^ c) ∧ ∀ i ∈ (q j).vars, j ≤ i) ∧
      ∀ x, (∀ j, eval x (q j) ≠ 0) → ∃ ρ ψ, (∀ j, eval (Function.update x j (ρ j)) (q j) = 0) ∧ matrixInProof_9 p (N ^ c) x ρ ψ := by
  induction n with
  | zero => exact ⟨0, fun p N B p0 _ _ _ => ⟨0, finZeroElim, fun x _ => ⟨0, 0, finZeroElim, Subsingleton.elim _ _, differentiableOn_const _,
      fun v _ e => p0 (MvPolynomial.funext fun y => (congrArg (eval · p) (Subsingleton.elim y _)).trans (e.trans (map_zero _).symm)), finZeroElim, fun _ _ =>
      ⟨_, submoduleInProof_327 _, by simpa using powMemSubmodule (Subtype.val : mvPowerSeries_7 → ℂ) one_lt_two, finZeroElim⟩⟩⟩⟩
  | succ n ih =>
    obtain ⟨c, ih⟩ := ih
    refine ⟨(2 * 7 * c + c₀ + 5) * 8, fun p N B p0 n2Impl b h => ?_⟩
    have b1Impl : 1 ≤ B := le_trans (by exact_mod_cast one_le_two.trans n2Impl) b
    have existsIsUnitFactorial_2 : ∀ {i j}, i ≤ j → N ^ i ≤ N ^ j := Nat.pow_le_pow_right (by omega)
    have pairIdentity := mul_ne_zero (X_ne_zero 0) p0
    have hf : HsInProof (X 0 * p) (B ^ 2) (N ^ 2) := ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; nlinarith [h.1]), fun μ => by
      rw [coeff_X_mul']; split_ifs; exacts [ConsInjectiveIffLinearIndependentTheory.mono (h.2 _) (le_self_pow₀ b1Impl two_ne_zero), ConsInjectiveIffLinearIndependentTheory.aevalIff]⟩
    have z : ∀ y, eval (Fin.cons 0 y) (X 0 * p) = 0 := fun y => by simp
    obtain ⟨m, m1, I, prodEqMul, maxLeMaxRightMap⟩ := vanishingIdealIff ((map_ne_zero_iff _ (finSuccEquiv ℂ n).injective).2 pairIdentity) fun y => (eval_eq_eval_mv_eval' _ _ _).symm.trans (z y)
    have b2Impl : ∀ k, (N ^ k : ℕ) ≤ B ^ k := fun k => (Nat.cast_pow N k).trans_le (pow_le_pow_left₀ (Nat.cast_nonneg N) b k)
    have hd := hf.finSuccEquivGtScalarColumnImage (by nlinarith) (b2Impl 2) (m1.trans ((finSuccEquivLeTotalDegree _).trans hf.1)) I
    rw [← pow_mul, ← pow_mul] at hd
    obtain ⟨q, q1Impl, q2Impl⟩ := ih _ _ _ prodEqMul (n2Impl.trans (Nat.le_self_pow (by omega) N)) (b2Impl _) hd
    simp only [← pow_mul] at q1Impl q2Impl
    refine ⟨Fin.cons (X 0 * p) fun j => rename Fin.succ (q j), Fin.cases ⟨pairIdentity, hf.mono (pow_le_pow_right₀ b1Impl (by omega)) (existsIsUnitFactorial_2 (by omega)),
      fun i _ => Fin.zero_le i⟩ fun j => ⟨(map_ne_zero_iff _ (rename_injective _ (Fin.succ_injective n))).2 (q1Impl j).1,
      ((q1Impl j).2.1.supportEqAlgebraMap (Fin.succ_injective n)).mono (pow_le_pow_right₀ b1Impl (by omega)) (existsIsUnitFactorial_2 (by omega)), fun i k => (mem_vars_rename _ _ k).elim
      fun l g => g.2 ▸ Fin.succ_le_succ_iff.2 ((q1Impl j).2.2 l g.1)⟩, fun x k => ?_⟩
    obtain ⟨t, x, rfl⟩ : ∃ t y, x = Fin.cons t y := ⟨_, _, (Fin.cons_self_tail x).symm⟩
    obtain ⟨ρ, ψ, r1, r2⟩ := q2Impl x fun j => (eval_rename Fin.succ (Fin.cons t x) _).symm.trans_ne (k j.succ)
    obtain ⟨τ, φ, t1, t2⟩ := up (L (N ^ (2 * 7 * c + c₀ + 5)) ((Nat.lt_pow_self n2Impl).le.trans (existsIsUnitFactorial_2 (by omega)))) (le_trans (le_trans (by omega)
      (Nat.pow_le_pow_left n2Impl 5)) (existsIsUnitFactorial_2 (by omega))) (hf.1.trans_lt (Nat.pow_lt_pow_right n2Impl (by omega))) maxLeMaxRightMap
      (matrixInProof_9.mono (p' := 1) (by rwa [one_mul]) (existsIsUnitFactorial_2 (by omega))) (k 0) (z x)
    refine ⟨_, φ, Fin.cases (by rwa [Fin.update_cons_zero]) fun j => ?_, t2.mono (pow_mul _ _ _).ge⟩
    rw [← Fin.cons_update]; exact (eval_rename _ _ _).trans (r1 j)

theorem towerImpl (l : DifferentiableOnMetricCondition_2) : TendstoFilterCondition_2 := fun e => by
  obtain ⟨c₀, l⟩ := l
  obtain ⟨c, h⟩ := tow (c₀ := ⌈c₀⌉₊) (fun Z a g r n b d z v => (l g r n b d z v).trans
    (mul_le_mul_of_nonneg_right (Nat.ceil_le.1 a) n.cast_nonneg)) e
  refine ⟨c * e + c, fun p Q B p0 d b hz => ?_⟩
  have relIndexNeZero := Fin.rev_injective (n := e)
  have q0 : (0 : ℝ) ≤ Q := Q.cast_nonneg
  obtain ⟨q, q1Impl, q2Impl⟩ := h (rename Fin.rev p) (Q + 2) (Q + B + 2) ((map_ne_zero_iff _ (rename_injective _ relIndexNeZero)).2 p0) le_add_self
    (by push_cast; linarith) ((HsInProof.supportEqAlgebraMap ⟨d, hz⟩ relIndexNeZero).mono (by linarith) le_self_add)
  refine ⟨1, fun j => rename Fin.rev (q j.rev), det_one, fun i j => le_trans ?_ (one_le_pow₀ (by omega)), fun j => ?_, fun x k => ?_⟩
  · rw [one_apply]; split_ifs <;> simp
  · have := ((q1Impl j.rev).2.1.supportEqAlgebraMap relIndexNeZero).mono (pow_le_pow_right₀ (by linarith) (le_add_self (b := c * e)))
      (Nat.pow_le_pow_right (by omega) (le_add_self (b := c * e)))
    refine ⟨(map_ne_zero_iff _ (rename_injective _ relIndexNeZero)).2 (q1Impl _).1, this.1, fun i k => by_contra fun z => ?_, this.2⟩
    obtain ⟨i, t, rfl⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.2 z)
    exact k.not_ge (Fin.rev_le_iff.1 ((q1Impl _).2.2 i t))
  obtain ⟨ρ, ψ, r1, r2⟩ := q2Impl (x ∘ Fin.rev) fun j => by simpa [eval_rename] using k j.rev
  have mp : Set.MapsTo (fun v : Fin e → ℂ => v ∘ Fin.rev) (ball 0 1) (ball 0 1) := fun v a => mem_ball_zero_iff.2
    ((pi_norm_lt_iff one_pos).2 fun i => (norm_le_pi_norm v _).trans_lt (mem_ball_zero_iff.1 a))
  have ddImpl : DifferentiableOn ℂ (fun v : Fin e → ℂ => ψ (v ∘ Fin.rev) ∘ Fin.rev) (ball 0 1) := differentiableOn_pi.2 fun i =>
    differentiableOn_pi.1 (r2.d.comp (differentiableOn_pi.2 fun i => differentiableOn_apply _ _) mp) i.rev
  refine ⟨ρ ∘ Fin.rev, _, fun j => ?_, funext fun i => (congrFun r2.z i.rev).trans (congrArg x i.rev_rev), ddImpl, fun v a => ?_, ?_⟩
  · have := r1 j.rev
    rwa [← Function.update_comp_eq_of_injective x relIndexNeZero, Fin.rev_rev, ← eval_rename] at this
  · rw [Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec, ← eval_rename]; exact r2.ne _ (mp a)
  choose a a1 a2 using r2.tr
  have fd := (ddImpl.differentiableAt (ball_mem_nhds 0 one_pos)).hasFDerivAt
  generalize fderiv ℂ (fun v : Fin e → ℂ => ψ (v ∘ Fin.rev) ∘ Fin.rev) 0 = A at fd
  have en : ∀ (i j : Fin e) (s u : ℂ), (∀ t, ψ (Pi.single j.rev t) i.rev = s + t * u) → LinearMap.toMatrix' A.toLinearMap i j = u := fun i j s u g => by
    have := hasDerivAt_pi.1 (fd.comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_single j 0) (Pi.single_zero j).symm) i
    exact this.unique (((hasDerivAt_mul_const u).const_add s).congr_of_eventuallyEq (.of_forall fun t => (congrArg (ψ · i.rev)
      (show Pi.single j t ∘ Fin.rev = Pi.single j.rev t from funext fun l => by simp [Pi.single_apply, Fin.rev_eq_iff])).trans (g t)))
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', det_of_lowerTriangular _ fun i j t => en i j _ 0 fun s =>
    ((a2 _ s).2 _ (Fin.rev_lt_rev.2 t)).trans (by rw [mul_zero, add_zero]), norm_prod, pow_add, pow_mul]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => (congrArg (‖x · - ρ j.rev‖) j.rev_rev).ge.trans (a1 j.rev)).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_congr rfl fun j _ =>
    congrArg norm (en j j _ _ fun s => (a2 _ s).1)]
  push_cast
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))) (by positivity)

end PureShimura.LT.A.subgroupInProof
