import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.IsWeightedHomogeneousOptionEquivLeft
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.MatrixAIdentityGt
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.SumDotProductMulVecSum
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FintypeLinearCombinationInjectiveHasDerivAt
import P.SiegelSubdomainBounds.SiegelReductionTheory.SIdentityIsUnitIffNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix Filter Topology W.LtPowSelfAddOneLeExpTheory AlgebraicCoordinates.A
open MvPolynomial (eval X aeval)
open SiegelModularVarieties (Pt matrixSymplecticGroup pNeEval matrixInProof_37 grpOver zmultiplesInProof spanBound IdealIndRenameBindData toLexInProof)
open W (matrixInProof_6 subgroupRingAut IsStarProjectionCondition Int existsFderivContDiff PrimeMatrixCondition)
open AutomorphicForms (cardEqT adjoinEqA)
open AlgebraicCoordinates (mvPolynomialEqAeval submoduleInProof)
open AlgebraicCoordinates.K (subalgebraInProof_5)
open H (valuePos_19)
open FixedLocusForms.ModCastBetaReduceTheory (arithmeticActionIff subgroupEquiv_2)
variable {D : Dt} {g B M N p b k Y d : ℕ} {q : ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x y : MatrixMvPolynomialCondition D.n ℝ} {𝒥 f : MatrixMvPolynomialCondition D.n ℝ → ℂ}
  {Γ : Subgroup (memPts D.n)} {γ : memPts D.n} {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} {cd : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D) → ℂ}

def up (n : 0 < N) (c : toLexInProof g M) : toLexInProof g (M * N) := fun i => ⟨c i * N, Nat.mul_lt_mul_of_pos_right (c i).2 n⟩
theorem spanBoundIdentity_5 (n : 0 < N) (σ : Pt g) (c : toLexInProof g M) : spanBound (M * N) σ (up n c) = spanBound M σ c := congrArg (SiegelModularVarieties.polynomialMvPolynomial σ) (funext fun i => by
  simp only [up, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.2 n.ne'))
theorem univGtPow {A κ κ' : Type} {S : Set A} {z : A → κ → ℂ} {j f : A → ℂ} (ε : κ' → κ) (n : ∀ y ∈ S, j y ≠ 0)
    (h : Int S Set.univ k f fun y i => j y * z y (ε i) ^ b) : Int S Set.univ (b * k) (fun y => f y / j y ^ k) z := by
  obtain ⟨P, p1, p2, p3Impl⟩ := h
  refine ⟨P.map (aeval fun i => X (ε i) ^ b : _ →ₐ[ℂ] MvPolynomial κ ℂ).toRingHom, p1.map _, fun m => ⟨?_, fun _ => trivial⟩, fun y a => ?_⟩
  · rw [p1.natDegree_map, Polynomial.coeff_map, mul_left_comm]
    exact (p2 m).1.aeval _ fun i => MvPolynomial.isHomogeneous_X_pow _ _
  refine mul_left_cancel₀ (pow_ne_zero (P.natDegree * k) (n y a)) (.trans ?_ ((p3Impl y a).trans (mul_zero _).symm))
  rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m l => ?_
  obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.1 (Finset.mem_range.1 l))
  have := n y a
  rw [show eval (fun i => j y * z y (ε i) ^ b) _ = _ * eval _ _ from W.NsmulLeNsmulLeftAddNsmulTheory.evalIdentity_28 (RingHom.id ℂ) (p2 m).1 _ _, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalIdentity_19, e, Nat.add_sub_cancel, div_pow, mul_div_assoc', mul_div_assoc',
    div_eq_iff (pow_ne_zero _ (pow_ne_zero _ this))]
  simp only [map_pow, MvPolynomial.eval_X]
  ring
theorem yMemMatrix (polynomialMvPolynomial : intermediateFieldInProof D 1 τ p b 𝒥) (j : ℕ) : intermediateFieldInProof D 1 τ (p * j) (b * j) (𝒥 ^ j) :=
  ⟨⟨(AlgebraicCoordinates.K.submoduleInProof_44 D).pow_mem polynomialMvPolynomial.differentiableAtGtTop.1 j, polynomialMvPolynomial.differentiableAtGtTop.2⟩, polynomialMvPolynomial.idealEqLog.elim fun C a => ⟨C ^ j, pow_pos a.1 j, fun y m => by
    rw [Pi.pow_apply, norm_pow, pow_right_comm, pow_mul, pow_mul, ← mul_pow, ← mul_pow, a.2 y m]⟩, fun γ a δ c e h y m => by
    rw [Pi.pow_apply, Pi.pow_apply, pow_mul, pow_mul, ← mul_pow, ← mul_pow, polynomialMvPolynomial.eqv γ a δ c e h y m]⟩
variable (D τ p b 𝒥) in
def SubgroupEquivSubmoduleCondition (M : ℕ) (γ : memPts D.n) : Prop := ∀ y ∈ D.X, ∃ s : ℂ, s ≠ 0 ∧ spanBound M (τ (arithmeticAction γ y)) = s • spanBound M (τ y) ∧
  𝒥 (arithmeticAction γ y) * s ^ (2 * b) = D.castGt (adjoinEqA D γ) y ^ p * 𝒥 y

variable (h : submonoidEnd_2 D 1 r τ B q)
include h
theorem aIdentity_15 (c : subalgebraInProof_5 D β cd) (ho : ∀ i j, D.OpensDifferentiableAtToMulData (τ · i j)) (m : y ∈ D.X) : SiegelModularVarieties.EtaleCoordinates ((fun v => τ (mvPolynomialEqAeval D β (cd y + v))) ''
    ((cd y + ·) ⁻¹' submoduleInProof D β)) (τ y) (existsFderivContDiff D) ((cd y + ·) ⁻¹' submoduleInProof D β) fun v => τ (mvPolynomialEqAeval D β (cd y + v)) := by
  have m0 := aIdentity_5 (AutomorphicForms.P.mvPolynomialEqSum (D := D))
  obtain ⟨L, hL⟩ : ∃ L : (Fin (existsFderivContDiff D) → ℂ) →ₗ[ℂ] Pt g, ∀ x ∈ D.X, (τ x - grpOver (τ D.y₀)) * (1 + L (cd x)) = τ D.y₀ - grpOver (τ D.y₀) :=
    ⟨Fintype.linearCombination ℂ fun i => (R.zMod_7 r (β i) * matrixInProof_37 (τ D.y₀)).toRows₂, fun x a => by
      obtain ⟨V, v1, v2⟩ := R.matrixEqExp h (aIdentity_5 a) m0
      replace v1 := congrArg toRows₂ v1
      rw [show (matrixInProof_37 (τ x) * V).toRows₂ = V by rw [matrixInProof_37, fromRows_mul, toRows₂_fromRows, Matrix.one_mul], ← c.co x a] at v1
      rw [← v2, ← v1]
      congr 1
      ext i j
      simp only [Fintype.linearCombination_apply, map_sum, map_smul, Matrix.add_mul, Matrix.one_mul, Matrix.sum_mul, Matrix.smul_mul,
        toRows₂_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
      rfl⟩
  have op := c.op.preimage (continuous_const_add (cd y))
  have z0 : 0 ∈ (cd y + ·) ⁻¹' submoduleInProof D β := by simpa using (c.inv y m).1
  have e0 : mvPolynomialEqAeval D β (cd y + 0) = y := by rw [add_zero, (c.inv y m).2]
  have ln : ∀ v, ∀ᶠ t : ℂ in 𝓝 0, cd y + t • v ∈ submoduleInProof D β := fun v =>
    (show Continuous fun t : ℂ => cd y + t • v by fun_prop).continuousAt.eventually_mem (c.op.mem_nhds (by simpa using (c.inv y m).1))
  have u := fun x a => (R.grpOverNeZero h (aIdentity_5 (y := x) a) m0).isUnit
  obtain ⟨L', l1⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun v e => by
    obtain ⟨t, a, t0⟩ := (((ln v).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
    have k := hL _ (c.mem _ a).1
    rw [(c.mem _ a).2, map_add, map_smul, e, smul_zero, add_zero, ← hL y m] at k
    have := congrArg cd (R.inj h (aIdentity_5 (c.mem _ a).1) (aIdentity_5 m) (sub_left_injective (((isUnit_iff_isUnit_det _).2 (right_ne_zero_of_mul
      (by rw [← det_mul, hL y m]; exact (u _ m0.1).ne_zero)).isUnit).mul_right_cancel k)))
    rw [(c.mem _ a).2, add_eq_left] at this
    exact (smul_eq_zero.1 this).resolve_left t0)
  have hd : DifferentiableOn ℂ (fun v i j => τ (mvPolynomialEqAeval D β (cd y + v)) i j) ((cd y + ·) ⁻¹' submoduleInProof D β) := differentiableOn_pi.2 fun i =>
    differentiableOn_pi.2 fun j => (c.differentiableAtGtTop.1 (ho i j)).comp (differentiableOn_id.const_add _) fun _ a => a
  refine ⟨op, c.comapIffValuation.translate_preimage_right _, z0, congrArg τ e0, hd, rfl, ⟨fun σ => L' (SiegelModularVarieties.co (τ D.y₀) σ * (τ D.y₀ - grpOver (τ D.y₀))) - cd y,
    ((L'.continuous_of_finiteDimensional.comp (continuous_id.matrix_mul continuous_const)).comp_continuousOn
      (SiegelModularVarieties.sIdentityIsUnitIffNeZero g _ (singleInProof_4 h m0.1)).2.2.2.2.2.1).sub continuousOn_const, fun v a => ?_⟩, (injective_iff_map_eq_zero _).2 fun v e => ?_⟩
  · have k := hL _ (c.mem _ a).1
    beta_reduce
    rw [SiegelModularVarieties.co, sub_mul, nonsing_inv_mul _ (u _ m0.1), ← k, nonsing_inv_mul_cancel_left _ _ (u _ (c.mem _ a).1), add_sub_cancel_left,
      (c.mem _ a).2, show L' (L _) = _ from LinearMap.congr_fun l1 _, LinearMap.id_apply, add_sub_cancel_left]
  have d1 := (hd.differentiableAt (op.mem_nhds z0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const v) (by simp)
  rw [one_smul, e] at d1
  have : (τ y - grpOver (τ D.y₀)) * L v = 0 := Matrix.ext fun i j => by
    have d2 := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => ((hasDerivAt_pi.1 (hasDerivAt_pi.1 d1 i) l).sub_const
      (grpOver (τ D.y₀) i l)).fun_mul (((hasDerivAt_id (0 : ℂ)).mul_const (L v l j)).const_add ((1 + L (cd y)) l j))
    have := d2.unique ((hasDerivAt_const (0 : ℂ) ((τ D.y₀ - grpOver (τ D.y₀)) i j)).congr_of_eventuallyEq ((ln v).mono fun t a => by
      rw [← hL _ (c.mem _ a).1, (c.mem _ a).2, map_add, map_smul, ← add_assoc]
      rfl))
    simpa [mul_apply, (c.inv y m).2] using this
  exact (LinearMap.congr_fun l1 v).symm.trans ((congrArg L' (((isUnit_iff_isUnit_det _).2 (u y m)).mul_right_eq_zero.1 this)).trans
    (map_zero _))

variable (polynomialMvPolynomial : intermediateFieldInProof D 1 τ p b 𝒥)
include polynomialMvPolynomial
theorem elimBound_2 (m : y ∈ D.X) : 𝒥 y ≠ 0 := polynomialMvPolynomial.idealEqLog.elim fun _ a => R.valueNeZero_11 h a.1 a.2 (aIdentity_5 m)
theorem SubgroupEquivSubmoduleCondition.instMulIdentityCard (v : SubgroupEquivSubmoduleCondition D p b τ 𝒥 M γ) (L : Γ ≤ D.subMembership 3) (a : γ ∈ Γ) (hf : mvPowerSeries_2 D Γ 1 (p * k) f) (m : y ∈ D.X) : ∃ s : ℂ, s ≠ 0 ∧
    spanBound M (τ (arithmeticAction γ y)) = s • spanBound M (τ y) ∧ f (arithmeticAction γ y) / 𝒥 (arithmeticAction γ y) ^ k = s ^ (2 * b * k) * (f y / 𝒥 y ^ k) :=
  (v y m).imp fun s c => ⟨c.1, c.2.1, by
    rw [mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (elimBound_2 h polynomialMvPolynomial (AutomorphicForms.P.arithmeticActionMembership (subgroupEquiv_2 (L a)) m))) (pow_ne_zero _ (elimBound_2 h polynomialMvPolynomial m)),
      (arithmeticActionIff.1 hf).2 γ a y m, mul_right_comm, pow_mul, ← mul_pow, ← c.2.2]
    ring⟩

theorem arithmeticActionIdentity_73 (bp : SubmoduleSubmoduleSubringCondition) (pr : ClosureRangeCondition) (s : IsStarProjectionCondition D) (c : subalgebraInProof_5 D β cd) (p0 : 0 < p) (L : MatrixZModCondition D Γ Y)
    (normIff : ∀ k f, D.subringInProof_4 3 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖fderivEqAdd D τ M b 𝒥 y‖ ^ k) (ρ : ℝ) :
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, isUnitIffEval M (τ y) ≤ ρ → ∃ y' ∈ K, ∃ γ ∈ Γ, y = arithmeticAction γ y' := by
  obtain ⟨_, bp⟩ := bp D.n
  obtain ⟨w, n, finsuppStrictBound, -, ζ, b1Impl, b2Impl⟩ := bp D _ le_rfl s (Int.natCast_natAbs _).ge 3 three_pos dvd_rfl
  obtain ⟨ξ, b3Impl, b4Impl⟩ : ∃ ξ : MatrixMvPolynomialCondition D.n ℝ → Fin (n + 1) → ℂ, (∀ i, D.subringInProof_4 3 w (ξ · i)) ∧ ∀ y, ‖ζ y‖ ≤ ‖ξ y‖ := ⟨fun y => Fin.cons 0 (ζ y),
    Fin.forall_fin_succ.2 ⟨AlgebraicCoordinates.K.sumIdentity_26 (ι := Unit) (F := 0) ∅ (by simp), b1Impl⟩, fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      fun i => norm_le_pi_norm (Fin.cons 0 (ζ y) : Fin (n + 1) → ℂ) i.succ⟩
  choose C hC using fun i => normIff w _ (AlgebraicCoordinates.K.subringGtPow (b3Impl i) p)
  obtain ⟨C₀, c0, e⟩ := polynomialMvPolynomial.idealEqLog
  obtain ⟨K, k1Impl, k2Impl, k3⟩ := (pr D 3 w _ ξ β 0 three_pos dvd_rfl b3Impl c.bs).2.2 (‖C‖ ^ 2 * (C₀ * |ρ| ^ b) ^ w + 1) finsuppStrictBound fun k f a =>
    (b2Impl k f a).elim fun A hA => ⟨|A|, fun y m => (hA y m).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (norm_nonneg _) (b4Impl y) k)
      (by positivity) (abs_nonneg A))⟩
  obtain ⟨S, -, hS⟩ := cardBound_12 L
  refine ⟨⋃ δ ∈ (S : Set (memPts D.n)) ∩ (D.subMembership 3 : Set (memPts D.n)), arithmeticAction δ '' K, Set.iUnion₂_subset fun δ a => Set.image_subset_iff.2 fun x m =>
    AutomorphicForms.P.arithmeticActionMembership (subgroupEquiv_2 a.2) (k1Impl m), (S.finite_toSet.inter_of_left _).isCompact_biUnion fun δ _ =>
      k2Impl.image (continuous_const.matrix_mulVec continuous_id), fun y m l => ?_⟩
  obtain ⟨γ, g1, x, g2, rfl⟩ : y ∈ fixedFieldMemIcc (D.subMembership 3) K := by_contra fun o => by
    have k4 := k3 y ⟨m, o⟩
    have hvImpl := fun i => hC i y m
    generalize ξ y = v at k4 hvImpl
    have k6 := belowMax v 1 p
    simp only [norm_one, one_mul] at k6
    have g0Impl := valuePos_19 m
    have n0 := (singleInProof_4 h m).2.det_pos
    have k5 : ‖v‖ ^ p ≤ ‖C‖ * (‖𝒥 y‖ * ‖spanBound M (τ y)‖ ^ (2 * b)) ^ w := (k6.trans
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ((hvImpl i).trans (mul_le_mul
        ((le_abs_self _).trans (norm_le_pi_norm C i)) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2
          fun j => by rw [fderivEqAdd, norm_mul, norm_pow]; gcongr; exact norm_le_pi_norm _ j) w) (by positivity) (norm_nonneg _)))))
    refine (lt_add_one _).not_ge (k4.trans ((le_self_pow₀ (le_trans (le_add_of_nonneg_left (by positivity)) k4)
      (mul_pos two_pos p0).ne').trans ?_))
    calc _ = (‖v‖ ^ p) ^ 2 * (cardEqT D y ^ p) ^ w := by rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ (‖C‖ * (‖𝒥 y‖ * ‖spanBound M (τ y)‖ ^ (2 * b)) ^ w) ^ 2 * (cardEqT D y ^ p) ^ w := by gcongr
      _ = ‖C‖ ^ 2 * (‖𝒥 y‖ ^ 2 * cardEqT D y ^ p * ‖spanBound M (τ y)‖ ^ (4 * b)) ^ w := by ring
      _ = ‖C‖ ^ 2 * (C₀ * isUnitIffEval M (τ y) ^ b) ^ w := by rw [e y (aIdentity_5 m), isUnitIffEval]; ring
      _ ≤ _ := by
        have : 0 ≤ isUnitIffEval M (τ y) := by rw [isUnitIffEval]; positivity
        have := l.trans (le_abs_self ρ)
        gcongr
  obtain ⟨δ, d1, d2, d3⟩ := hS _ (inv_mem g1)
  exact ⟨_, Set.mem_biUnion ⟨d1, d2⟩ ⟨x, g2, rfl⟩, _, inv_mem d3, by rw [← AutomorphicForms.P.arithmeticActionIdentity, _root_.mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩

variable {𝒯 : _} (L' : SiegelModularVarieties.MatrixZModCondition g (M * N) 𝒯) (n0 : 0 < N) (submoduleInProof_8 : ArithmeticActionDenCondition g M b)
include L' n0 submoduleInProof_8
theorem spanBoundArithmeticAction (a : γ ∈ D.subMembership 3) {δ : SiegelModularVarieties.submoduleAddSubmonoid g} (s : ∀ σ ∈ pNeEval g, IdealIndRenameBindData (spanBound (M * N) σ) (spanBound (M * N) (SiegelModularVarieties.arithmeticActionImpl δ.1 σ))) (c : SiegelModularVarieties.CoreCondition 3 δ.1 1)
    (e : ∀ y ∈ subgroupRingAut D (matrixInProof_6 1), τ (arithmeticAction γ y) = SiegelModularVarieties.arithmeticActionImpl δ.1 (τ y)) : SubgroupEquivSubmoduleCondition D p b τ 𝒥 (M * N) γ := fun y m => by
  have totalDegreeIffEval : ∀ σ (t : ℂ), spanBound (M * N) (SiegelModularVarieties.arithmeticActionImpl δ.1 σ) = t • spanBound (M * N) σ → spanBound M (SiegelModularVarieties.arithmeticActionImpl δ.1 σ) = (t : ℂ) • spanBound M σ := fun σ t e =>
    funext fun i => by simpa only [Pi.smul_apply, spanBoundIdentity_5] using congrFun e (up n0 i)
  refine (s _ (singleInProof_4 h m)).imp fun t v => ⟨v.1, e y (aIdentity_5 m) ▸ v.2, ?_⟩
  rw [submoduleInProof_8 δ t _ (singleInProof_4 h m) (Subgroup.subset_closure fun σ o => (s σ o).imp fun t => And.imp_right (totalDegreeIffEval σ t)) (totalDegreeIffEval _ t v.2)]
  exact polynomialMvPolynomial.eqv γ a δ c (by simp) e y (aIdentity_5 m)

theorem minpolySeparable (L : Γ ≤ D.subMembership 3) (totalDegreeIffEval : d * 3 ∣ N) (sp : SubmoduleLiftCondition D 1 τ (fun _ => Γ) D.X d) (m : x ∈ D.X) (m' : y ∈ D.X)
    (e : IdealIndRenameBindData (spanBound (M * N) (τ x)) (spanBound (M * N) (τ y))) : ∃ γ ∈ Γ, arithmeticAction γ x = y ∧ SubgroupEquivSubmoduleCondition D p b τ 𝒥 (M * N) γ := by
  obtain ⟨-, -, _, _, _, -, -, -, -, -, boundedDegreePolynomial⟩ := id L'
  obtain ⟨δ, d1, d2⟩ := boundedDegreePolynomial.sep _ (singleInProof_4 h m) _ (singleInProof_4 h m') e
  obtain ⟨δ', c, a⟩ : ∃ δ' : SiegelModularVarieties.submoduleAddSubmonoid g, SiegelModularVarieties.CoreCondition (2 * (M * N)) δ'.1 1 ∧ ∀ σ ∈ pNeEval g, SiegelModularVarieties.arithmeticActionImpl δ'.1 σ = SiegelModularVarieties.arithmeticActionImpl δ.1 σ := by
    refine (boundedDegreePolynomial.idealIdentity_2 δ d1).elim (fun c => ⟨δ, c, fun _ _ => rfl⟩) fun c => ⟨⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩, fun i j => ?_, fun σ o => ?_⟩
    · rw [← dvd_neg]
      convert c i j using 1
      simp [add_comm]
    obtain ⟨l1, l2Impl, expLeNorm, logLeMul⟩ := zmultiplesInProof g
    rw [l1, l1, ← (expLeNorm (SiegelModularVarieties.castToBlocks (SiegelModularVarieties.derivationInProof δ.1) σ)).2, ← ((logLeMul _ (l2Impl δ).1).2 σ o).2.2 _ (SymplecticGroup.neg_mem (one_mem _)), neg_one_mul]
    exact congrArg (SiegelModularVarieties.castToBlocks · σ) (Matrix.ext fun _ _ => Int.cast_neg _)
  have c' : SiegelModularVarieties.CoreCondition (d * 3) δ'.1 1 := fun i j => (Int.natCast_dvd_natCast.2 ((totalDegreeIffEval.mul_left M).mul_left 2)).trans (c i j)
  obtain ⟨γ, g1, -, -, g2, continuousLinearMapInProof⟩ := sp.2 3 three_pos dvd_rfl x m y m' δ' c' (d2.trans (a _ (singleInProof_4 h m)).symm)
  exact ⟨γ, g1, g2, spanBoundArithmeticAction h polynomialMvPolynomial L' n0 submoduleInProof_8 (L g1) (fun σ o => a σ o ▸ ((SiegelModularVarieties.submoduleMatrix_24 g _ 𝒯 L').1 δ).1 d1 σ o)
    (fun i j => (Int.natCast_dvd_natCast.2 (Dvd.intro_left d rfl)).trans (c' i j)) continuousLinearMapInProof⟩

omit h polynomialMvPolynomial L' n0 submoduleInProof_8
theorem existsDetMatrixNeIff {κ : Type} {z : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (detMatrix : LieCardCondition) (s : IsStarProjectionCondition D) (ir : D.MvPolynomialEvalCondition_6 D.X) (L : MatrixZModCondition D Γ Y) (b0Impl : 0 < b) (p0 : 0 < p)
    (hz : ∀ i, D.OpensDifferentiableAtToMulData (z · i)) (nz : z D.y₀ ≠ 0) (elimBound_2 : ∀ y ∈ D.X, 𝒥 y ≠ 0) (starIdentity_2 : ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous (b * j) →
      mvPowerSeries_2 D Γ 1 (p * j) fun y => 𝒥 y ^ j * eval (z y) P) : ∃ Δ, TotalDegreeTopCondition D.X 1 z (existsFderivContDiff D) Δ := by
  obtain ⟨c, detMatrix⟩ := detMatrix D s D.n
  obtain ⟨i, hi⟩ := Function.ne_iff.1 nz
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero b0Impl.ne'
  refine ⟨((isKillingDistinct D.L ℤ).det.natAbs + 2) ^ c * Y * p ^ existsFderivContDiff D, fun j n P u li => (detMatrix D 1 ((isKillingDistinct D.L ℤ).det.natAbs) Γ Y _ n _ s le_rfl
    ⟨⟨1, one_pos, Int.natAbs_pos.2 ((Int.cast_ne_zero (α := ℝ)).1 (matrixIdentityNeZero_2 (D := D))), fun i j => by rw [one_apply]; split_ifs <;> simp⟩, by simp, by simp,
      fun y m => (powIdentityIdentity y).symm ▸ m, (Int.natCast_natAbs _).ge, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ L
    (fun a => starIdentity_2 j (X i ^ (b * j) * P a) (add_one_mul b j ▸ (MvPolynomial.isHomogeneous_X_pow i _).mul (u a)))
    (Fintype.linearIndependent_iff.2 fun t e => Fintype.linearIndependent_iff.1 li t (funext fun y => ?_))).trans ?_⟩
  · have := (ir _ _ ((AlgebraicCoordinates.K.submoduleInProof_44 D).pow_mem (hz i) (b * j)) (AlgebraicCoordinates.K.analyticOnNhdGtEval (RingHom.id ℂ) hz (∑ a, t a • P a)) fun y m =>
      mul_left_cancel₀ (pow_ne_zero j (elimBound_2 y m)) (by
        simpa [Finset.mul_sum, mul_left_comm] using congrFun e ⟨y, m⟩)).resolve_left (fun o => pow_ne_zero _ hi (o _ AutomorphicForms.P.mvPolynomialEqSum)) y y.2
    simpa using this
  · rw [mul_assoc _ (p ^ _), ← mul_pow]
    gcongr
    rw [mul_add]
    omega

end PureShimura.InvariantKernel.U
