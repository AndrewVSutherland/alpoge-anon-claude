import P.PureShimuraBounds.ModelsAndOptimalHeights.RelIndexAnalyticAt
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FintypeLinearCombinationInjectiveHasDerivAt

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SepSmulRightInjectiveTheory.MvPolynomialContainsSpecialLinear
open PureShimura MvPolynomial Function Finset Filter Topology PureShimura.AutomorphicForms.P PureShimura.AlgebraicCoordinates.K
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)
variable {κ μ : Type} [Fintype κ] [Fintype μ] {N j : ℕ}
theorem normLeC {l : Fin N → ℂ} {C : ℝ} (h : ∀ z : ℂ, ‖z‖ ≤ 2 * N → ‖∏ q, (z - l q)‖ ≤ C) (q : Fin N) : ‖l q‖ ≤ C + 2 * N := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : Fin (N + 1), ∀ p, 1 ≤ ‖2 * (i.1 : ℂ) - l p‖ := by
    by_contra! n
    choose f hf using n
    obtain ⟨i, i', ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have a := norm_sub_le (2 * (i.1 : ℂ) - l (f i)) (2 * (i'.1 : ℂ) - l (f i'))
    have b := (Int.cast_le (R := ℝ)).2 (Int.one_le_abs (z := (i.1 - i'.1 : ℤ)) (by have := Fin.val_ne_of_ne ne; omega))
    rw [Int.cast_one, Int.cast_abs] at b
    rw [show 2 * (i.1 : ℂ) - l (f i) - (2 * (i'.1 : ℂ) - l (f i')) = 2 * ((i.1 - i'.1 : ℤ) : ℂ) by rw [e]; push_cast; ring, norm_mul,
      Complex.norm_intCast, Complex.norm_ofNat] at a
    linarith [hf i, hf i']
  have z : ‖2 * (i.1 : ℂ)‖ ≤ 2 * N := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.le_of_lt_succ i.2)) two_pos.le
  have a := h _ z
  rw [← mul_prod_erase _ _ (mem_univ q), norm_mul, norm_prod] at a
  have b := (le_mul_of_one_le_right (norm_nonneg _) (prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
    fun p _ => hi p)).trans a
  have c := norm_sub_le (2 * (i.1 : ℂ)) (2 * (i.1 : ℂ) - l q)
  rw [sub_sub_cancel] at c
  linarith
theorem matrixEqFinitePlace (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) (N j : ℕ) :
    ∃ C : ℝ, ∀ x (u : Fin N → μ → ℂ), x ≠ 0 → polynomialMvPolynomial_6 Φ j x u → ‖u‖ ≤ C * ‖x‖ ^ j := by
  classical
  obtain ⟨C, h⟩ := ((isCompact_closedBall (0 : κ → ℂ) 1).prod (isCompact_closedBall (0 : ℂ) (2 * N))).exists_bound_of_continuousOn
    (f := fun p a => ev Φ p.1 p.2 (Pi.single a 1)) (continuous_pi fun a => (continuous_eval Φ).comp (continuous_pi
      (Sum.rec (fun i => (continuous_apply i).comp continuous_fst) (Option.rec continuous_snd fun _ => continuous_const)))).continuousOn
  refine ⟨|C| + 2 * N, fun x u n p => ?_⟩
  have n0 := norm_pos_iff.2 n
  have e : ‖(‖x‖ : ℂ)⁻¹‖ = ‖x‖⁻¹ := by simp
  replace p := p (‖x‖ : ℂ)⁻¹ (by simpa using n)
  have : ‖(‖x‖ : ℂ)⁻¹ ^ j • u‖ ≤ |C| + 2 * N := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => normLeC (l := fun q => ((‖x‖ : ℂ)⁻¹ ^ j • u) q a) (fun z m => by
      have := p z (Pi.single a 1)
      simp only [single_one_dotProduct] at this
      rw [← this]
      exact (norm_le_pi_norm (fun a => ev Φ _ z (Pi.single a 1)) a).trans ((h (_, z) ⟨mem_closedBall_zero_iff.2 (by
        rw [norm_smul, e, inv_mul_cancel₀ n0.ne']), mem_closedBall_zero_iff.2 m⟩).trans (le_abs_self C))) q
  rwa [norm_smul, norm_pow, e, inv_pow, inv_mul_le_iff₀' (pow_pos n0 j)] at this
theorem minpolyIdentity {D : Dt} {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (h : ∀ i, (θ · i) ∈ D.castGtDet) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (a : D.OpensDifferentiableAtToMulData f) {C : ℝ}
    (b : ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖θ y‖ ^ j) : f ∈ D.castGtDet := by
  choose c k p using fun i => (h i).2
  refine ⟨a, |C| * (∑ i, |c i|) ^ j, (∑ i, k i) * j, fun y m => (b y m).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow]
  refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (p i y m).trans ?_) j) (by positivity) (abs_nonneg C)
  exact mul_le_mul ((le_abs_self _).trans (single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (mem_univ i)))
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg y)) (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)))
    (by positivity) (by positivity)

theorem colIdentityOneNeZero (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (loc : IsCompactSpanBoundCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (subringInProof_501 : AutomorphicForms.SubalgebraCastGtCondition) (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (mon : SubmoduleCondition_7) : PolynomialMvPowerSeriesCondition :=
    fun D M k κ μ _ _ θ j N Φ isHomogeneousIdentity h => by
  obtain ⟨β, hβ⟩ := (colIdentity D).1
  obtain ⟨cd, c⟩ := AlgebraicCoordinates.K.ex colIdentity hβ
  have p1 : ∀ {x} {u : Fin N → μ → ℂ}, polynomialMvPolynomial_6 Φ j x u → PrImpl Φ x u := fun h => by simpa using h 1 one_ne_zero
  have key : ∀ y ∈ D.X, ∀ u : Fin N → μ → ℂ, PrImpl Φ (θ y) u → Injective u ∧ polynomialMvPolynomial_6 Φ j (θ y) u := fun y m u a => by
    obtain ⟨u₀, i, p⟩ := (h y m).2
    obtain ⟨e, rfl⟩ := (((aevalEqPolynomial _ _ _ _ _ _ (p1 p)).2.1 i).2 _).1 a
    exact ⟨i.comp e.injective, fun s s0 t₀ t => (p s s0 t₀ t).trans (Equiv.prod_comp e fun q => t₀ - t ⬝ᵥ (s ^ j • u₀) q).symm⟩
  obtain ⟨g, g1, g2⟩ := mon _ (Fin N × μ) (Equiv.Perm (Fin N)) _ (fun v => {z | PrImpl Φ (θ (AlgebraicCoordinates.mvPolynomialEqAeval D β v)) (curry z)}) c.op c.comapIffValuation fun w m => by
    obtain ⟨u₀, i, p⟩ := (h _ (c.mem w m).1).2
    obtain ⟨u, a, rfl, b⟩ := loc _ κ μ N Φ (fun v => θ (AlgebraicCoordinates.mvPolynomialEqAeval D β v)) w u₀ (analyticAt_pi_iff.2 fun i => c.analyticAtGtPolynomial (isHomogeneousIdentity i).1.1 w m) (p1 p) i
      ((c.op.eventually_mem m).mono fun v m => (h _ (c.mem v m).1).2.imp fun _ a => p1 a.2)
    refine ⟨fun e v z => u v (e z.1) z.2, fun e => analyticAt_pi_iff.2 fun z => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 a _) _,
      fun e e' q => Equiv.ext fun t => i (funext fun s => congrFun q (t, s)), ?_⟩
    filter_upwards [b, c.op.mem_nhds m] with v b m
    exact Set.ext fun z => (((aevalEqPolynomial _ _ _ _ _ _ b).2.1 (key _ (c.mem v m).1 _ b).1).2 _).trans (exists_congr fun e =>
      ⟨fun q => funext fun t => (congrFun (congrFun q t.1) t.2).symm, fun q => funext fun t => funext fun s => (congrFun q (t, s)).symm⟩)
  obtain ⟨u, hu⟩ : ∃ u : MatrixMvPolynomialCondition D.n ℝ → Fin N → μ → ℂ, ∀ y, u y = curry (g (cd y)) := ⟨_, fun _ => rfl⟩
  have ho : ∀ q a, D.OpensDifferentiableAtToMulData (u · q a) := fun q a => c.differentiableAtGtTop.2 (DifferentiableOn.congr (f := fun v => g v (q, a))
    (fun v m => (analyticAt_pi_iff.1 (g1 v m) _).differentiableAt.differentiableWithinAt) fun v m => by rw [hu, (c.mem v m).2]; rfl)
  have primrecGtUnpair_2 : ∀ y ∈ D.X, Injective (u y) ∧ polynomialMvPolynomial_6 Φ j (θ y) (u y) := fun y m => key y m _ <| by
    have := g2 _ (c.inv y m).1
    rwa [Set.mem_setOf, (c.inv y m).2, ← hu] at this
  clear hu g1 g2
  obtain ⟨C, hC⟩ := matrixEqFinitePlace Φ N j
  have valuationLePow := fun y m => hC _ _ (h y m).1 (primrecGtUnpair_2 y m).2
  have finsuppAntidiagIffDegree : ∀ q a, (u · q a) ∈ D.castGtDet := fun q a => minpolyIdentity (fun i => (isHomogeneousIdentity i).1) (ho q a) fun y m =>
    ((norm_le_pi_norm _ a).trans (norm_le_pi_norm _ q)).trans (valuationLePow y m)
  refine ⟨u, ⟨finsuppAntidiagIffDegree, fun γ i => ?_⟩, fun y m => (primrecGtUnpair_2 y m).1, fun y m => (primrecGtUnpair_2 y m).2, C, valuationLePow⟩
  have z := fun y m => (valuationSubringValuation cn (y := y) (canonicalHeightsMulNonneg i) m).1
  obtain ⟨y₀, m₀, matrixVandermondeEq⟩ := c.matrixVandermondeEq (fun (p : Fin N × Fin N × μ) y => AutomorphicForms.idealInProof D γ (k * j) (u · p.1 p.2.2) y - u y p.2.1 p.2.2) fun p =>
    (submoduleInProof_44 D).sub_mem (((subringInProof_501 D).2.2 γ _ _ (canonicalHeightsMulNonneg i)).1 (finsuppAntidiagIffDegree _ _)).1 (ho _ _)
  have a := p1 (primrecGtUnpair_2 _ (arithmeticActionMembership (canonicalHeightsMulNonneg i) m₀)).2
  rw [show θ (arithmeticAction γ y₀) = D.castGt (AutomorphicForms.adjoinEqA D γ) y₀ ^ k • θ y₀ from funext fun t => (isHomogeneousIdentity t).2 γ i y₀ m₀] at a
  obtain ⟨e, q⟩ := (((aevalEqPolynomial _ _ _ _ _ _ ((primrecGtUnpair_2 y₀ m₀).2 _ (pow_ne_zero k (z y₀ m₀)))).2.1
    ((smul_right_injective _ (pow_ne_zero j (pow_ne_zero k (z y₀ m₀)))).comp (primrecGtUnpair_2 y₀ m₀).1)).2 _).1 a
  rw [← pow_mul] at q
  exact ⟨e, fun t y m => funext fun s => ((div_eq_iff (pow_ne_zero _ (z y m))).1 (sub_eq_zero.1 (matrixVandermondeEq (t, e t, s) (sub_eq_zero.2
    ((div_eq_iff (pow_ne_zero _ (z y₀ m₀))).2 ((congrFun (congrFun q t) s).trans (mul_comm _ _)))) y m))).trans (mul_comm _ _)⟩

end PureShimuraBounds.SepSmulRightInjectiveTheory.MvPolynomialContainsSpecialLinear
