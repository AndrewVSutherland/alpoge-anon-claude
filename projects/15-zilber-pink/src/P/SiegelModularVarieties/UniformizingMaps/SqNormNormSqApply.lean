import P.SiegelModularVarieties.UniformizingMaps.ProductSubmodules
import P.SiegelModularVarieties.UniformizingMaps.PairIdentityValuationBound
import P.SiegelModularVarieties.UniformizingMaps.IsOpenZeroLocus

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ModelSequenceOfBlowupsCondition
open Matrix Complex MvPolynomial Filter Topology SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps
open OptimalSubvarieties.UniformizingMaps.P (expBound_91)

def ex (A : Set ℂ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {F | ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ A, 0 < u.im → ‖F u‖ ≤ C * Real.exp (C * u.im)}
  mul_mem' := fun ⟨C, a, h⟩ ⟨C', a', h'⟩ => ⟨C * C' + (C + C'), by positivity, fun u m p => by
    refine ((norm_mul_le _ _).trans (mul_le_mul (h u m p) (h' u m p) (norm_nonneg _) (by positivity))).trans ?_
    rw [mul_mul_mul_comm, ← Real.exp_add, ← add_mul]
    exact mul_le_mul (le_add_of_nonneg_right (add_nonneg a a')) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (mul_nonneg a a')) p.le)) (Real.exp_pos _).le (by positivity)⟩
  add_mem' := fun ⟨C, a, h⟩ ⟨C', a', h'⟩ => ⟨C + C', add_nonneg a a', fun u m p => by
    refine ((norm_add_le _ _).trans (add_le_add (h u m p) (h' u m p))).trans ?_
    rw [add_mul C C' (Real.exp _)]
    gcongr
    exacts [le_add_of_nonneg_right a', le_add_of_nonneg_left a]⟩
  algebraMap_mem' := fun t => ⟨‖t‖, norm_nonneg _, fun u _ p =>
    le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))⟩
def mulEqDiagonal : Set ℂ := {u | |u.re| ≤ 1 ∧ 1 ≤ u.im}
variable {A : Set ℂ} {F F' : ℂ → ℂ}
theorem algebraMapMembership_6 {C : ℝ} (h : ∀ u ∈ A, 0 < u.im → ‖F u‖ ≤ C * Real.exp (C * u.im)) : F ∈ ex A :=
  ⟨|C|, abs_nonneg _, fun u m p => (h u m p).trans (expBound_91 (le_abs_self C) (abs_nonneg C) p.le)⟩
theorem sumLeCard (h : F' ∈ ex A) (e : ∀ u ∈ A, 0 < u.im → ‖F u‖ ≤ ‖F' u‖) : F ∈ ex A :=
  h.imp fun _ h => ⟨h.1, fun u m p => (e u m p).trans (h.2 u m p)⟩
theorem fMembership_9 {f : ℂ → ℝ} (h : (fun u => (f u : ℂ)) ∈ ex A) (e : ∀ u ∈ A, 0 < u.im → ‖F u‖ ≤ f u) : F ∈ ex A :=
  sumLeCard h fun u m p => (e u m p).trans ((le_abs_self _).trans_eq (norm_real _).symm)
theorem expConditionIff : F ∈ ex mulEqDiagonal ↔ ExpCondition_11 F :=
  ⟨fun ⟨C, _, h⟩ => ⟨C, fun u a b => h u ⟨a, b⟩ (one_pos.trans_le b)⟩, fun ⟨_, h⟩ => algebraMapMembership_6 fun u a _ => h u a.1 a.2⟩
theorem normIff_6 {ι : Type} [Fintype ι] {f : ℂ → ι → ℂ} : (fun u => (‖f u‖ : ℂ)) ∈ ex A ↔ ∀ i, (fun u => f u i) ∈ ex A :=
  ⟨fun h i => fMembership_9 h fun u _ _ => norm_le_pi_norm (f u) i, fun h => fMembership_9 (f := fun u => ∑ i, ‖f u i‖) (by
    simp only [ofReal_sum, ← Finset.sum_fn]
    exact sum_mem fun i _ => sumLeCard (h i) fun u _ _ => by simp) fun u _ _ => by
      rw [norm_real, norm_norm]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => Finset.single_le_sum (fun j _ => norm_nonneg (f u j)) (Finset.mem_univ i)⟩
theorem powLePowRightLeTransLe {u : ℂ} (a : |u.re| ≤ 1) (b : 1 / 2 ≤ u.im) : zilberPinkHeightsIdentity u ≤ 13 * u.im := by
  rw [zilberPinkHeightsIdentity, div_le_iff₀ (by linarith), Complex.sq_norm, normSq_apply]
  simp only [add_re, add_im, I_re, I_im]
  nlinarith [abs_le.1 a, sq_le_one_iff_abs_le_one u.re]
theorem normRealNormOfNonnegMem : (fun u => (zilberPinkHeightsIdentity u : ℂ)) ∈ ex mulEqDiagonal := algebraMapMembership_6 (C := 13) fun u a p => by
  rw [norm_real, Real.norm_of_nonneg (show 0 ≤ zilberPinkHeightsIdentity u from div_nonneg (sq_nonneg _) p.le)]
  exact (powLePowRightLeTransLe a.1 (by linarith [a.2])).trans (by nlinarith [Real.add_one_le_exp (13 * u.im)])
theorem evalIffArithmeticAction {T d : Type} {R : Subalgebra ℂ (T → ℂ)} {a : T → d → ℂ} (h : ∀ i, (fun u => a u i) ∈ R) (P : MvPolynomial d ℂ) :
    (fun u => eval (a u) P) ∈ R := by
  induction P using MvPolynomial.induction_on with
  | C t => simp only [eval_C]; exact R.algebraMap_mem t
  | add P Q a b => simp only [map_add]; exact R.add_mem a b
  | mul_X P i a => simp only [map_mul, eval_X]; exact R.mul_mem a (h i)
section
variable {T a b c : Type} [Fintype a] [Fintype b] {R : Subalgebra ℂ (T → ℂ)} {f f' : T → Matrix a b ℂ}
omit [Fintype a] [Fintype b] in
theorem ConstAlgebraMapMemCondition.existsNeZeroInjective (h : ConstAlgebraMapMemCondition R f) (i j) : (fun z => f z i j) ∈ R := h (entryLinearMap ℂ ℂ i j)
theorem ConstAlgebraMapMemCondition.algebraMapLeMul (h : ∀ i j, (fun z => f z i j) ∈ R) : ConstAlgebraMapMemCondition R f := by classical exact .productSubmodules fun i => .productSubmodules fun j => .subringLinearMap (h i j)
theorem ConstAlgebraMapMemCondition.mul {g : T → Matrix b c ℂ} (h : ConstAlgebraMapMemCondition R f) (h' : ConstAlgebraMapMemCondition R g) : ConstAlgebraMapMemCondition R fun z => f z * g z := h.singleIdentity_8 h' (mulLinearMap ℂ)
theorem ConstAlgebraMapMemCondition.algebraicIndependentEqZero (h : ConstAlgebraMapMemCondition R f) : ConstAlgebraMapMemCondition R fun z => (f z)ᵀ := .algebraMapLeMul fun i j => h.existsNeZeroInjective j i
variable {E : Type} [AddCommGroup E] [Module ℂ E]
theorem ConstAlgebraMapMemCondition.smul {f : T → E} (h : ConstAlgebraMapMemCondition R f) (t : ℂ) : ConstAlgebraMapMemCondition R fun z => t • f z := h.natDegreeNeEval (t • LinearMap.id)
theorem ConstAlgebraMapMemCondition.intermediateFieldGt {f f' : T → E} (h : ConstAlgebraMapMemCondition R f) (h' : ConstAlgebraMapMemCondition R f') : ConstAlgebraMapMemCondition R fun z => f z - f' z := fun φ => by
  simp only [map_sub]; exact R.sub_mem (h φ) (h' φ)
theorem ConstAlgebraMapMemCondition.evalInProof_2 {f f' : ℂ → E} (h : ConstAlgebraMapMemCondition (ex A) f) (e : ∀ u ∈ HsInProof, f' u = f u) : ConstAlgebraMapMemCondition (ex A) f' :=
  fun φ => sumLeCard (h φ) fun u _ p => by rw [e u p]
end
theorem differentiableOnEqExp (a : DifferentiableOn ℂ F HsInProof) (n : ∀ u ∈ HsInProof, F u ≠ 0) :
    ∃ k, DifferentiableOn ℂ k HsInProof ∧ ∀ u ∈ HsInProof, F u = exp (I * k u) := by
  have b : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 ∧ I * (1 + z) / (1 - z) ∈ HsInProof := fun z m => by
    rw [mem_ball_zero_iff] at m
    have e : 1 - z ≠ 0 := fun e => by simp [← sub_eq_zero.1 e] at m
    refine ⟨e, show 0 < im _ from ?_⟩
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, normSq_apply] at m
    rw [div_im, ← sub_div]
    exact div_pos (by simp; nlinarith) (normSq_pos.2 e)
  have c : ∀ u ∈ HsInProof, u + I ≠ 0 ∧ (u - I) / (u + I) ∈ Metric.ball (0 : ℂ) 1 := fun u (m : 0 < u.im) => by
    have e : u + I ≠ 0 := fun e => by have := congrArg im e; simp at this; linarith
    refine ⟨e, ?_⟩
    rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 e), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
      Complex.sq_norm, normSq_apply, normSq_apply]
    simp; nlinarith
  have d : DifferentiableOn ℂ (fun z => F (I * (1 + z) / (1 - z))) (Metric.ball 0 1) :=
    a.comp (DifferentiableOn.div (by fun_prop) (by fun_prop) fun z m => (b z m).1) fun z m => (b z m).2
  generalize e : (fun z => F (I * (1 + z) / (1 - z))) = G at d
  have n' : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z ≠ 0 := fun z m => e ▸ n _ (b z m).2
  obtain ⟨L, l⟩ := ((d.deriv Metric.isOpen_ball).div d n').isExactOn_ball
  have p : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt (fun z => G z * exp (-L z)) 0 z := fun z m => by
    convert (d.hasDerivAt (Metric.isOpen_ball.mem_nhds m)).fun_mul (l z m).fun_neg.cexp using 1
    simp only [Pi.div_apply]
    field_simp [n' z m]
    ring
  obtain ⟨t, q⟩ := Metric.isOpen_ball.exists_is_const_of_deriv_eq_zero (convex_ball 0 1).isPreconnected
    (fun z m => (p z m).differentiableAt.differentiableWithinAt) fun z m => (p z m).deriv
  refine ⟨fun u => -I * (log t + L ((u - I) / (u + I))), .const_mul (.const_add _ (DifferentiableOn.comp
    (fun z m => (l z m).differentiableAt.differentiableWithinAt) (DifferentiableOn.div (by fun_prop) (by fun_prop) fun u m => (c u m).1)
      fun u m => (c u m).2)) _, fun u m => ?_⟩
  have i := q _ (c u m).2
  rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, exp_add, exp_log (i ▸ mul_ne_zero (n' _ (c u m).2) (exp_ne_zero _)), ← i,
    mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, ← e]
  refine congrArg F (eq_div_of_mul_eq (b _ (c u m).2).1 ?_)
  field_simp [(c u m).1]
  ring
theorem oneLePowNormMulMem (k3 : DifferentiableOnMapsToCondition) (a : DifferentiableOn ℂ F HsInProof) (n : ∀ u ∈ HsInProof, F u ≠ 0) {C : ℝ} {c : ℕ} (h : ∀ u ∈ HsInProof, ‖F u‖ ≤ C * zilberPinkHeightsIdentity u ^ c) :
    (fun u => (F u)⁻¹) ∈ ex mulEqDiagonal := by
  have s : ∀ u ∈ HsInProof, u + I / 2 ∈ HsInProof := fun u (m : 0 < u.im) => show 0 < (u + I / 2).im by simp; linarith
  have w : ∀ u ∈ HsInProof, 1 ≤ ‖2 * (u + I) ^ 2‖ ^ c ∧ ‖((|C| + 1 : ℝ) : ℂ) * (2 * (u + I) ^ 2) ^ c‖ = (|C| + 1) * ‖2 * (u + I) ^ 2‖ ^ c :=
    fun u (m : 0 < u.im) => ⟨one_le_pow₀ (by
      rw [norm_mul, norm_pow, Complex.sq_norm, normSq_apply]; simp; nlinarith [mul_self_nonneg u.re]), by
        rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (by positivity)]⟩
  have w' : ∀ u ∈ HsInProof, 1 ≤ ‖((|C| + 1 : ℝ) : ℂ) * (2 * (u + I) ^ 2) ^ c‖ := fun u m =>
    (w u m).2 ▸ one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (abs_nonneg C)) (w u m).1
  obtain ⟨k, d, e⟩ := differentiableOnEqExp (F := fun u => F (u + I / 2) / (((|C| + 1 : ℝ) : ℂ) * (2 * (u + I / 2 + I) ^ 2) ^ c))
    ((a.comp (by fun_prop) s).div (by fun_prop) fun u m => norm_pos_iff.1 (one_pos.trans_le (w' _ (s u m))))
    fun u m => div_ne_zero (n _ (s u m)) (norm_pos_iff.1 (one_pos.trans_le (w' _ (s u m))))
  replace e := fun u m => (norm_div _ _).symm.trans ((congrArg norm (e u m)).trans (norm_exp _))
  simp only [I_mul_re] at e
  have p : Set.MapsTo k HsInProof HsInProof := fun u (m : 0 < u.im) => neg_lt_zero.1 (Real.exp_lt_one_iff.1 (by
    rw [← e u m, div_lt_one (one_pos.trans_le (w' _ (s u m))), (w _ (s u m)).2, add_mul, one_mul]
    refine ((h _ (s u m)).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (div_nonneg (sq_nonneg _) (s u m).le) ?_ c)
      (pow_nonneg (div_nonneg (sq_nonneg _) (s u m).le) c) (abs_nonneg C))).trans_lt (lt_add_of_pos_right _ (one_pos.trans_le (w _ (s u m)).1))
    rw [div_le_iff₀ (s u m), norm_mul, norm_pow]
    simp; nlinarith [sq_nonneg ‖u + I / 2 + I‖]))
  have idealValuationSubring : 0 < (k I).im := p (show 0 < I.im by simp)
  refine algebraMapMembership_6 (C := 1 + 13 * (k I).im) fun u m m' => ?_
  have b : 1 / 2 ≤ (u - I / 2).im := by simp; linarith [m.2]
  have m₁ : u - I / 2 ∈ HsInProof := lt_of_lt_of_le one_half_pos b
  have i := e _ m₁
  have j := ((le_abs_self _).trans (abs_im_le_norm _)).trans (k3 k d p _ m₁).2
  have l := powLePowRightLeTransLe (u := u - I / 2) (by simpa using m.1) b
  rw [sub_add_cancel, div_eq_iff (one_pos.trans_le (w' u m')).ne'] at i
  rw [norm_inv, i, mul_inv, ← Real.exp_neg, neg_neg, mul_comm]
  refine mul_le_mul ((inv_le_one_of_one_le₀ (w' u m')).trans (by linarith)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  simp at j l
  nlinarith

theorem elimCardEqEval {κ κ' : Type} (j : κ' ↪ κ) {𝒰 : Finset κ} {𝒰' : Finset κ'} (h : 𝒰'.map j ⊆ 𝒰) :
    ∃ Q : Option κ' → MvPolynomial (Option κ) ℂ, ∀ (T T' : Type) (θ : T → κ → ℂ) (θ' : T' → κ' → ℂ) z z' c (s : ℂ), c ∈ 𝒰' →
      (∀ k, θ z (j k) = θ' z' k * s) → ∏ k ∈ 𝒰, θ z k ≠ 0 → elimCard_2 θ' c 𝒰' z' = fun o => eval (elimCard_2 θ (j c) 𝒰 z) (Q o) := by
  classical
  refine ⟨fun o => o.elim (X none * ∏ k ∈ 𝒰 \ 𝒰'.map j, X (some k)) fun k => X (some (j k)), fun T T' θ θ' z z' c s m e n => ?_⟩
  have n' := Finset.prod_ne_zero_iff.1 n _ (h (Finset.mem_map_of_mem j m))
  rw [e, mul_ne_zero_iff] at n'
  funext o
  rcases o with _ | k
  · rw [← Finset.prod_sdiff h, mul_ne_zero_iff] at n
    simp only [elimCard_2, Option.elim, map_mul, map_prod, eval_X, SiegelModularVarieties.F.totalDegreeEqAeval, ← Finset.prod_sdiff h, ← Finset.card_sdiff_add_card_eq_card h,
      Finset.prod_div_distrib, Finset.prod_const, Finset.prod_map, e, Finset.prod_mul_distrib, Finset.card_map, pow_add, mul_pow]
    field_simp [n.1, n'.1, n'.2]
  · simp only [elimCard_2, Option.elim, eval_X, SiegelModularVarieties.F.totalDegreeEqAeval, e, mul_div_mul_right _ _ n'.2]
theorem totalDegreeEqElim {σ σ' m m' : Type} [Fintype σ] [Fintype σ'] [Fintype m] [Fintype m'] {x : (σ → ℂ) → m → ℂ} {i : (σ → ℂ) → σ' → ℂ}
    {x' : (σ' → ℂ) → m' → ℂ} {Q : m' → MvPolynomial m ℂ} {v z} (a : AnalyticAt ℂ x v) (b : AnalyticAt ℂ i v) (c : AnalyticAt ℂ x' (i v))
    (e : ∀ᶠ y in 𝓝 v, x' (i y) = fun o => eval (x y) (Q o)) (j : ∃ f : σ' → m', Function.Injective (fderiv ℂ (fun y p => x' y (f p)) (i v)))
    (h : fderiv ℂ x v z = 0) : fderiv ℂ i v z = 0 := by
  obtain ⟨f, j⟩ := j
  have h1 := differentialEqAevalAeval (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 c (f p)) (differentialEqAevalAeval b (aevalNeIdeal v z) (by simp)) (by simp)
  have h2 := differentialEqAevalAeval (φ := fun y p => eval y (Q (f p))) (p := x v) (analyticAt_pi_iff.2 fun p => P.analyticAtGtMvPolynomial_2 analyticAt_id _)
    (differentialEqAevalAeval a (aevalNeIdeal v z) (by simp)) (by simp)
  rw [h, map_zero] at h2
  exact j ((h1.unique (h2.congr_of_eventuallyEq (((tendstoGtAdd v z).eventually e).mono fun t e => funext fun p => congrFun e (f p)))).trans
    (map_zero _).symm)
end MixedShimura.ModelSequenceOfBlowupsCondition
