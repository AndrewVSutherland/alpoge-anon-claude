import P.SpecialClosureComplexity.AlgebraicDependenceBounds.AbsAbsLeAbsSelf
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.Tower

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.LT.A.subgroupInProof
open MvPolynomial Metric Matrix PureShimura.W
theorem addLeTow {c₀ : ℕ} (L : ∀ Z : ℕ, c₀ ≤ Z → submoduleInProof_19 Z) (n : ℕ) :
    ∃ c, c + (c₀ + 5) ≤ (c₀ + 5) * 120 ^ n ∧ PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun _ : True => tow L n) c := by
  induction n with
  | zero => exact ⟨0, by simp, fun p N B p0 _ _ _ => ⟨0, finZeroElim, fun x _ => ⟨0, 0, finZeroElim, Subsingleton.elim _ _, differentiableOn_const _,
      fun v _ e => p0 (MvPolynomial.funext fun y => (congrArg (eval · p) (Subsingleton.elim y _)).trans (e.trans (map_zero _).symm)), finZeroElim, fun _ _ =>
      ⟨_, submoduleInProof_327 _, by simpa using powMemSubmodule (Subtype.val : mvPowerSeries_7 → ℂ) one_lt_two, finZeroElim⟩⟩⟩⟩
  | succ n ih =>
    obtain ⟨c, hc, ih⟩ := ih
    refine ⟨(2 * 7 * c + c₀ + 5) * 8, by rw [pow_succ]; linarith [Nat.zero_le c, Nat.zero_le c₀], fun p N B p0 n2Impl b h => ?_⟩
    clear hc
    replace ih := fun p => ih p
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
theorem existsSubmodule_13 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {c₀ : ℝ} (l : PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : DifferentiableOnMetricCondition_2 => h) c₀) (_ : ⌈c₀⌉₊ ≤ submoduleInProof_30) {e : ℕ} (_ : e ≤ submoduleInProof_30) :
    ∃ c ≤ PureShimuraBounds.A 4 submoduleInProof_30, PureShimuraBounds.ContainsSpecialLinearCardCondition_7.valuationLePow (fun h : TendstoFilterCondition_2 => h e) c := by
  replace l := fun g => l g
  obtain ⟨c, hc, h⟩ := addLeTow (c₀ := ⌈c₀⌉₊) (fun Z a g r n b d z v => (l g r n b d z v).trans
    (mul_le_mul_of_nonneg_right (Nat.ceil_le.1 a) n.cast_nonneg)) e
  replace h := fun p => h p
  replace hc : c ≤ PureShimuraBounds.A 2 submoduleInProof_30 := (le_of_add_le_left hc).trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  refine ⟨c * e + c, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun p Q B p0 d b hz => ?_⟩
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
