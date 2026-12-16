import P.ExplicitAbelianVarieties.ThetaFunctions.IntegralClosureAlgebraicClosure
import P.ExplicitAbelianVarieties.ThetaFunctions.ExistsRingAutAlgebraicClosure
import P.ExplicitAbelianVarieties.ThetaFunctions.TEqZero
import P.ExplicitAbelianVarieties.ThetaFunctions.MatrixAdjPosConstrData

open ExplicitBounds.MvPolynomialIdealCondition_2 ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

def SubmoduleCondition_71 {k : Type} [NormedField k] (r : ℕ) (θ : ExplicitBoundsCarrier n → k) : Prop :=
  ∃ (j : ℕ) (C : ℝ), ∀ a b, r ^ (j + 1) • b ∈ submoduleInProof_55 n →
    ∃ b', r ^ j • b' ∈ submoduleInProof_55 n ∧ θ (a + b') ≠ 0 ∧ ‖θ (a + b)‖ ≤ C * ‖θ (a + b')‖

theorem aevalLeC {σ F k : Type} [Field F] [NormedField k] (e : F →+* k)
    (Q : MvPolynomial σ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → F, (∀ i, ‖e (x i)‖ ≤ 1) → ‖e (aeval x Q)‖ ≤ C := by
  refine ⟨∑ d ∈ Q.support, ‖e (Q.coeff d)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun x hx => ?_⟩
  rw [aeval_def, eval₂_eq, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_mul, norm_mul, map_prod, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => ?_)
  rw [map_pow, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx i)

theorem xNeNorm {σ A F k : Type} [Fintype σ] [CommRing A]
    [Field F] [IsAlgClosed F]
    [NormedField k] (e : F →+* k) (e₀ : A →+* F) (S : Finset (MvPolynomial σ A)) (J : σ → Prop)
    (h : ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) →
      (∀ j, J j → x j = 0) → x = 0) :
    ∃ C : ℝ, ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) → x ≠ 0 →
      ∀ i, ∃ j, J j ∧ x j ≠ 0 ∧ ‖e (x i)‖ ≤ C * ‖e (x j)‖ := by
  classical
  let Z : Set (σ → F) := {x | ∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0}
  let g : σ → MvPolynomial σ F := fun j => if J j then X j else 0
  have key : ∀ i, ∃ (E : ℕ) (Q : σ → MvPolynomial σ F), ∀ x ∈ Z,
      x i ^ E = ∑ j, aeval x (Q j) * if J j then x j else 0 := fun i => by
    have : (X i : MvPolynomial σ F) ∈ (vanishingIdeal F Z ⊔ Ideal.span (Set.range g)).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := F)]
      intro x hx
      rw [h x (fun c m hm => ?_) fun j hj => ?_]
      · simp
      · have e1 : ∀ (m : MvPolynomial σ A) (y : σ → F),
          aeval y (eval₂ (C.comp e₀) (fun i => C c * X i) m :
            MvPolynomial σ F) = eval₂ e₀ (fun i => c * y i) m := fun m y => by
          induction m using MvPolynomial.induction_on with
          | C a => simp
          | add p q a b => simp only [eval₂_add, map_add, a, b]
          | mul_X p i a => simp only [eval₂_mul, eval₂_X, map_mul, a, aeval_C, aeval_X,
              Algebra.algebraMap_self, RingHom.id_apply]
        rw [← e1]
        exact hx _ (Ideal.mem_sup_left fun y hy => (e1 m y).trans (hy c m hm))
      · simpa [g, hj] using hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
    obtain ⟨E, hE⟩ := this
    obtain ⟨β, hβ, y, hy, e1⟩ := Submodule.mem_sup.1 hE
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy
    refine ⟨E, Q, fun x hx => ?_⟩
    have := congrArg (aeval x) e1
    rw [map_add, hβ x hx, zero_add, map_sum, map_pow, aeval_X] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, g]
    split_ifs <;> simp
  choose E Q hQ using key
  choose c c0 hc using fun i j => aevalLeC e (Q i j)
  refine ⟨∑ i, ∑ j, c i j, fun x hx x0 i => ?_⟩
  have : Nonempty σ := ⟨i⟩
  obtain ⟨i₀, hi⟩ := Finite.exists_max fun i => ‖e (x i)‖
  obtain ⟨j₀, hj⟩ := Finite.exists_max fun j => ‖e (if J j then x j else 0)‖
  have n0 : 0 < ‖e (x i₀)‖ := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 x0
    exact (norm_pos_iff.2 ((map_ne_zero e).2 ha)).trans_le (hi a)
  have x1 : x i₀ ≠ 0 := (map_ne_zero e).1 (norm_pos_iff.1 n0)
  have h1 := hQ i₀ (fun a => (x i₀)⁻¹ * x a) fun c m hm => by
    simpa only [mul_assoc] using hx (c * (x i₀)⁻¹) m hm
  simp only [inv_mul_cancel₀ x1, one_pow] at h1
  have h2 : ‖e (x i₀)‖ ≤ (∑ j, c i₀ j) * ‖e (if J j₀ then x j₀ else 0)‖ := by
    have := congrArg (fun z => ‖e (x i₀ * z)‖) h1
    simp only [mul_one, Finset.mul_sum, map_sum] at this
    rw [this, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_left_comm, map_mul, norm_mul]
    refine mul_le_mul (hc _ _ _ fun a => ?_) (le_trans (le_of_eq ?_) (hj j)) (norm_nonneg _)
      (c0 _ _)
    · rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ n0, mul_one]
      exact hi a
    · split_ifs
      · rw [mul_inv_cancel_left₀ x1]
      · rw [mul_zero]
  by_cases hJImpl : J j₀
  · rw [ite_eq_left hJImpl] at h2
    refine ⟨j₀, hJImpl, fun k => ?_, (hi i).trans (h2.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => ∑ j, c i j)
        (fun a _ => Finset.sum_nonneg fun b _ => c0 a b) (Finset.mem_univ i₀)) (norm_nonneg _)))⟩
    rw [k, map_zero, norm_zero, mul_zero] at h2
    exact h2.not_gt n0
  · rw [ite_eq_right hJImpl, map_zero, norm_zero, mul_zero] at h2
    exact absurd n0 h2.not_gt

def explicitBounds_72 (l : (n → ℤ) × (n → ℤ)) : ExplicitBoundsCarrier n := (fun i => l.1 i, fun i => l.2 i)

omit [Fintype n] [DecidableEq n] in
theorem submoduleIff_25 {a : ExplicitBoundsCarrier n} :
    a ∈ submoduleInProof_55 n ↔ ∃ l, a = explicitBounds_72 l := by
  constructor
  · rintro ⟨h1, h2⟩
    choose u hu using fun i => AddSubgroup.mem_zmultiples_iff.1 (h1 i trivial)
    choose v hvImpl using fun i => AddSubgroup.mem_zmultiples_iff.1 (h2 i trivial)
    exact ⟨(u, v), Prod.ext (funext fun i => by simp [explicitBounds_72, ← hu])
      (funext fun i => by simp [explicitBounds_72, ← hvImpl])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [explicitBounds_72]⟩, fun i _ => ⟨l.2 i, by simp [explicitBounds_72]⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem explicitBoundsIdentity_15 (m : ℕ) (a : ExplicitBoundsCarrier n) :
    explicitBounds_6 (m • a) = (m : ℝ) • explicitBounds_6 a := by
  ext i <;> simp [explicitBounds_6]

omit [Fintype n] [DecidableEq n] in
theorem explicitBoundsIdentity_12 (l : (n → ℤ) × (n → ℤ)) :
    explicitBounds_6 (explicitBounds_72 l) = explicitBounds_2 l := by
  ext i <;> simp [explicitBounds_6, explicitBounds_72, explicitBounds_2]

omit [Fintype n] [DecidableEq n] in
theorem explicitBoundsIdentity_11 {m : ℕ} (b : FactorialCarrier n m) :
    explicitBounds_6 (explicitBounds_9 b) = explicitBounds_4 b := by
  ext i <;> simp [explicitBounds_6, explicitBounds_9, explicitBounds_4]

omit [DecidableEq n] in
theorem dotProductEq_8 (a b : ExplicitBoundsCarrier n) :
    explicitBounds (explicitBounds_6 a) (explicitBounds_6 b) = explicitBounds_7 a b := by
  simp [explicitBounds, explicitBounds_7, explicitBounds_6, dotProduct]

omit [Fintype n] [DecidableEq n] in
theorem addIdentity_338 {m : ℕ} (hm : m ≠ 0) {b : ExplicitBoundsCarrier n}
    (h : m • b ∈ submoduleInProof_55 n) :
    ∃ (i : FactorialCarrier n m) (l : (n → ℤ) × (n → ℤ)), b = explicitBounds_9 i + explicitBounds_72 l := by
  obtain ⟨l, hl⟩ := submoduleIff_25.1 h
  have m0 : (0 : ℤ) < m := by omega
  have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have key : ∀ (q : ℚ) (z : ℤ), m * q = z → ∃ (i : Fin m) (w : ℤ), q = (i : ℚ) / m + w := by
    intro q z e
    have h1 := Int.emod_nonneg z m0.ne'
    have h2 := Int.emod_lt_of_pos z m0
    refine ⟨⟨(z % m).toNat, by omega⟩, z / m, ?_⟩
    have h3 : (((z % m).toNat : ℕ) : ℚ) = (z % m : ℤ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((z % m : ℤ) : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast Int.emod_add_mul_ediv z m
    simp only [h3]
    field_simp
    linear_combination e - h4
  choose u u' hu using fun i => key (b.1 i) (l.1 i) (by
    simpa [explicitBounds_72] using congrFun (congrArg Prod.fst hl) i)
  choose v v' hvImpl using fun i => key (b.2 i) (l.2 i) (by
    simpa [explicitBounds_72] using congrFun (congrArg Prod.snd hl) i)
  exact ⟨(u, v), (u', v'), Prod.ext (funext hu) (funext hvImpl)⟩

theorem addEqExp_6 (h : IsSymmPosDefCondition Ω) (x : FinInProof n) (l : (n → ℤ) × (n → ℤ)) :
    expInProof_6 Ω (x + explicitBounds_2 l) = expInProof_3 ((l.1 ⬝ᵥ l.2 : ℤ) - explicitBounds
      (explicitBounds_2 l) x) * expInProof_6 Ω x := by
  have := congrFun (h.expDifferentiableEqPow l) x
  simp only [expDifferentiable, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
  refine mul_left_cancel₀ (expNeZero (explicitBounds (explicitBounds_2 l) x)) ?_
  rw [this, ← mul_assoc, ← expIdentity_4, add_sub_cancel, expEqPow_4]

theorem expIdentity_177 (ι : algebraicClosureInProof →+* ℂ) {k : Type} [NormedField k]
    (e : algebraicClosureInProof →+* k) (q : ℚ) :
    ∃ w, ι w = expInProof_3 q ∧ ‖e w‖ = 1 := by
  have n0 : 2 * q.den ≠ 0 := mul_ne_zero two_ne_zero q.den_nz
  have h1 : expInProof_3 q ^ (2 * q.den) = 1 := by
    rw [← expEqOne_3 q.num, expInProof_3, expInProof_3, ← Complex.exp_nat_mul]
    congr 1
    have : (q.num : ℂ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
    rw [this]; push_cast; ring
  obtain ⟨w, hw⟩ := xIdentity_109 ι (IsAlgebraic.of_pow (Nat.pos_of_ne_zero n0)
    (h1 ▸ isAlgebraic_one) : IsAlgebraic ℚ (expInProof_3 q))
  refine ⟨w, hw, (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 ?_⟩
  rw [← norm_pow, ← map_pow, show w ^ (2 * q.den) = 1 from ι.injective (by
    rw [map_pow, hw, h1, map_one]), map_one,
    norm_one]

omit [DecidableEq n] in
theorem isCompactEqAdd_3 : ∃ K : Set (FinInProof n), IsCompact K ∧ ∀ a, ∃ x ∈ K,
    ∃ l, a = x + explicitBounds_2 l := by
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun a =>
    ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_,
      (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), by ext i <;> simp [explicitBounds_2]⟩⟩
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩

omit [DecidableEq n] in
theorem denseMemSubmodule {r : ℕ} (hr : 2 ≤ r) :
    Dense (explicitBounds_6 '' {b : ExplicitBoundsCarrier n | ∃ j, r ^ j • b ∈ submoduleInProof_55 n}) := by
  rw [Metric.dense_iff]
  intro a ε ε0
  have r1 : (1 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ε⁻¹ r1
  have m0 : (0 : ℝ) < (r : ℝ) ^ j := by positivity
  have tendstoGtAtTop : (r : ℚ) ≠ 0 := by positivity
  have key : ∀ x : ℝ, dist ((((⌊(r : ℝ) ^ j * x⌋ : ℚ) / r ^ j : ℚ) : ℝ)) x < ε := by
    intro x
    have h1 := Int.floor_le ((r : ℝ) ^ j * x)
    have h2 := Int.lt_floor_add_one ((r : ℝ) ^ j * x)
    push_cast
    rw [Real.dist_eq, show (⌊(r : ℝ) ^ j * x⌋ : ℝ) / r ^ j - x =
      (⌊(r : ℝ) ^ j * x⌋ - r ^ j * x) / r ^ j by field_simp, abs_div, abs_of_pos m0, div_lt_iff₀ m0]
    have := (inv_lt_iff_one_lt_mul₀' ε0).1 hj
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) this <;> linarith
  refine ⟨_, ?_, (fun i => (⌊(r : ℝ) ^ j * a.1 i⌋ : ℚ) / r ^ j,
    fun i => (⌊(r : ℝ) ^ j * a.2 i⌋ : ℚ) / r ^ j), ⟨j, submoduleIff_25.2
      ⟨(fun i => ⌊(r : ℝ) ^ j * a.1 i⌋, fun i => ⌊(r : ℝ) ^ j * a.2 i⌋), ?_⟩⟩, rfl⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [explicitBounds_72] <;> field_simp

theorem submoduleNeZero_6 (h : IsSymmPosDefCondition Ω) {r : ℕ} (hr : 2 ≤ r) :
    ∃ j, ∀ a : FinInProof n, ∃ b : ExplicitBoundsCarrier n, r ^ j • b ∈ submoduleInProof_55 n ∧
      expInProof_6 Ω (a + explicitBounds_6 b) ≠ 0 := by
  obtain ⟨K, k1Impl, k2Impl⟩ := isCompactEqAdd_3 (n := n)
  have addBound_2 := h.isOpenUnivDifferentiableOnConst.continuousInProof
  have up : ∀ {i j : ℕ} {b : ExplicitBoundsCarrier n}, i ≤ j → r ^ i • b ∈ submoduleInProof_55 n →
    r ^ j • b ∈ submoduleInProof_55 n := by
    intro i j b e hb
    rw [← Nat.sub_add_cancel e, pow_add, mul_smul]
    exact nsmul_mem hb _
  obtain ⟨j, hj⟩ := k1Impl.elim_directed_family_closed
    (fun j : ℕ => {a | ∀ b : ExplicitBoundsCarrier n, r ^ j • b ∈ submoduleInProof_55 n →
      expInProof_6 Ω (a + explicitBounds_6 b) = 0})
    (fun j => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_eq (addBound_2.comp (continuous_id.add continuous_const)) continuous_const)
    (Set.disjoint_left.2 fun a _ ha => h.valueNeZero_35 (by
      have := Continuous.ext_on (denseMemSubmodule (n := n) hr) (addBound_2.comp (continuous_const_add a))
        (continuous_const (y := 0)) (by
          rintro _ ⟨b, ⟨j, hb⟩, rfl⟩
          exact Set.mem_iInter.1 ha j b hb)
      funext x
      simpa using congrFun this (x - a)))
    (directed_of_isDirected_le fun i j e a ha b hb => ha b (up e hb))
  refine ⟨j, fun a => ?_⟩
  obtain ⟨x, hx, l, rfl⟩ := k2Impl a
  by_contra! H
  refine Set.disjoint_left.1 hj hx fun b hb => ?_
  have := H b hb
  rw [add_right_comm, addEqExp_6 h] at this
  exact (mul_eq_zero.1 this).resolve_left (expNeZero _)

theorem expIdentity_99 (h : IsSymmPosDefCondition Ω) (m : ℕ) (a : FinInProof n) :
    expInProof_24 m Ω (explicitBounds_3 Ω a) =
      (expInProof_3 (m ^ 2 * (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a)))⁻¹ • subalgebraOpens_2 m Ω a := by
  rw [h.subalgebraOpensEqExp, smul_smul,
    inv_mul_cancel₀ (expNeZero _), one_smul]

theorem evalConditionIffUniv (h : IsSymmPosDefCondition Ω) {m : ℕ} (hm : Even m)
    (m0 : m ≠ 0) (ι : algebraicClosureInProof →+* ℂ)
    (ha : ∀ a : ExplicitBoundsCarrier n, ∃ (c : ℂ) (w : FactorialCarrier n m → algebraicClosureInProof),
      expInProof_24 m Ω (explicitBounds_3 Ω (explicitBounds_6 a)) = c • fun i => ι (w i)) :
    ∃ S : Finset (MvPolynomial (Σ _ : Unit, FactorialCarrier n m) IntegralClosureAlgebraicClosure), ∀ P : Unit →
      FactorialCarrier n m → ℂ, (∀ j, P j ≠ 0) →
      (EvalCondition_4 (ι.comp (algebraMap IntegralClosureAlgebraicClosure algebraicClosureInProof)) S P ↔
        ∃ u ∈ Set.univ, ∀ j, ∃ c : ℂ, P j = c • expInProof_24 m Ω u) := by
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  obtain ⟨K, k1Impl, k2Impl⟩ := isCompactEqAdd_3 (n := n)
  have analyticAtGtPolynomial : ∀ m, AnalyticOnNhd ℂ (expInProof_24 m Ω) Set.univ := fun m =>
    analyticOnNhdGt_3 (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ =>
      differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m
  have ne : ∀ m, Even m → m ≠ 0 → ∀ u, expInProof_24 m Ω u ≠ 0 := fun m e e0 u => by
    obtain ⟨a, rfl⟩ := P.surjective u
    rw [hP, expIdentity_99 h]
    exact smul_ne_zero (inv_ne_zero (expNeZero _)) (h.subalgebraOpensNeZero e e0 a)
  have valuationLtOne_3 : ∀ m, Even m → ∀ x l, ∃ c : ℂ,
    expInProof_24 m Ω (P (x + explicitBounds_2 l)) = c • expInProof_24 m Ω (P x) :=
    fun m e x l => ⟨_, by
      rw [hP, expIdentity_99 h, h.subalgebraOpensEqExp_2 e,
        h.subalgebraOpensEqExp, smul_smul, smul_smul]⟩
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ u ∈ Set.univ, ∃ x ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, expInProof_24 m Ω u = c • expInProof_24 m Ω x) ∧
        ∀ _ : Unit, ∃ c : ℂ, expInProof_24 2 Ω u = c • expInProof_24 2 Ω x :=
    ⟨P '' K, k1Impl.image P.continuous, Set.subset_univ _, fun u _ => by
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨x, hx, l, rfl⟩ := k2Impl a
      exact ⟨_, ⟨x, hx, rfl⟩, fun _ => valuationLtOne_3 m hm x l, fun _ => valuationLtOne_3 2 even_two x l⟩⟩
  obtain ⟨S, hS⟩ :=
    IsOpenIsOpenConnIteratedFDerivData_2.evalConditionIff_2 (K := Unit) (J := Unit) (g := fun _ =>
    expInProof_24 2 Ω)
    (f := fun _ => expInProof_24 m Ω) ⟨isOpen_univ, isPreconnected_univ, fun _ => analyticAtGtPolynomial 2,
      fun u _ _ => ne 2 even_two two_ne_zero u,
      cp.imp fun C k => ⟨k.1, k.2.1, fun u hu => (k.2.2 u hu).imp fun x hx => ⟨hx.1, hx.2.2⟩⟩,
      fun u _ t k => (k ()).elim fun c hc => h.tEqZero_2 hc⟩ (fun _ => analyticAtGtPolynomial m)
    (fun u _ _ => ne m hm m0 u) cp
  exact EvalCondition_4.evalConditionIff_3 (fun _ => analyticAtGtPolynomial m) (fun u _ _ => ne m hm m0 u) hS ι
    (T := P '' (explicitBounds_6 '' {b : ExplicitBoundsCarrier n | ∃ j, 2 ^ j • b ∈ submoduleInProof_55 n}))
      (Set.subset_univ _)
    (fun g hg z y _ => congrFun (Continuous.ext_on
      (P.surjective.denseRange.dense_image P.continuous (denseMemSubmodule le_rfl))
      (continuousOn_univ.1 hg.continuousOn) continuous_const z) y) (by
      rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩ _
      rw [hP]
      exact ha a)

theorem algebraicClosureIffEvalCondition {I : Type} (ι : algebraicClosureInProof →+* ℂ)
    (S : Finset (MvPolynomial (Σ _ : Unit, I) IntegralClosureAlgebraicClosure))
    (x : (Σ _ : Unit, I) → algebraicClosureInProof) : (∀ c : algebraicClosureInProof, ∀ p ∈ S,
      eval₂ (algebraMap IntegralClosureAlgebraicClosure algebraicClosureInProof) (fun i => c * x i) p = 0) ↔
      EvalCondition_4 (ι.comp (algebraMap IntegralClosureAlgebraicClosure algebraicClosureInProof)) S fun u i => ι (x ⟨u, i⟩) := by
  rw [EvalCondition_4.map ι (P := fun u i => x ⟨u, i⟩)]
  exact ⟨fun k c => k (c ()), fun k c => k fun _ => c⟩

theorem submoduleConditionGt_4 (h : IsSymmPosDefCondition Ω) {r : ℕ} (hr : 2 ≤ r)
    (ι : algebraicClosureInProof →+* ℂ) {θ : ExplicitBoundsCarrier n → algebraicClosureInProof} {c : ℂ}
    (hθ : ∀ a, expInProof_6 Ω (explicitBounds_6 a) = c * ι (θ a)) {k : Type} [NormedField k]
      (e : algebraicClosureInProof →+* k) :
    SubmoduleCondition_71 r fun a => e (θ a) := by
  obtain ⟨j, hj⟩ := submoduleNeZero_6 h hr
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * r ^ (j + 1) := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega))
  have toSubmoduleInProof_2 : Even m := hm ▸ even_two_mul _
  have c0 : c ≠ 0 := by
    obtain ⟨b, -, hb⟩ := hj 0
    rw [zero_add, hθ] at hb
    exact left_ne_zero_of_mul hb
  have up : ∀ b : ExplicitBoundsCarrier n, r ^ (j + 1) • b ∈ submoduleInProof_55 n → m • b ∈ submoduleInProof_55 n :=
    fun b hb => by
    rw [hm, mul_smul]; exact nsmul_mem hb _
  have pts : ∀ a : ExplicitBoundsCarrier n, ∃ (d : ℂ) (w : FactorialCarrier n m → algebraicClosureInProof), d ≠ 0 ∧
    (∀ i, ‖e (w i)‖ = 1) ∧
      expInProof_24 m Ω (explicitBounds_3 Ω (explicitBounds_6 a)) = d • fun i =>
        ι (w i * θ (m • a + explicitBounds_9 i)) := fun a => by
    choose w w1Impl w2Impl using fun i : FactorialCarrier n m =>
      expIdentity_177 ι e (explicitBounds_7 (explicitBounds_9 i) (m • a))
    refine ⟨_, w, mul_ne_zero (inv_ne_zero (expNeZero
      (m ^ 2 * (explicitBounds_5 (explicitBounds_6 a).1 ⬝ᵥ explicitBounds_3 Ω (explicitBounds_6 a))))) c0, w2Impl, ?_⟩
    rw [expIdentity_99 h, mul_smul]
    congr 1
    funext i
    simp only [subalgebraOpens_2, expDifferentiable, Pi.smul_apply, smul_eq_mul]
    rw [← explicitBoundsIdentity_15, ← explicitBoundsIdentity_11, ← explicitBoundsIdentity_7, hθ,
      dotProductEq_8, map_mul, w1Impl]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ratCast]
    ring
  obtain ⟨S, hS⟩ := evalConditionIffUniv h toSubmoduleInProof_2 m0 ι fun a => by
    obtain ⟨d, w, -, -, k⟩ := pts a
    exact ⟨d, _, k⟩
  have idealMvPolynomial : ∀ x : (Σ _ : Unit, FactorialCarrier n m) → algebraicClosureInProof, (∀ c : algebraicClosureInProof, ∀ p ∈ S,
      eval₂ (algebraMap IntegralClosureAlgebraicClosure algebraicClosureInProof) (fun i => c * x i) p = 0) ↔
      EvalCondition_4 (ι.comp (algebraMap IntegralClosureAlgebraicClosure algebraicClosureInProof)) S fun u i => ι (x ⟨u, i⟩) :=
        algebraicClosureIffEvalCondition ι S
  have nz : ∀ x : (Σ _ : Unit, FactorialCarrier n m) → algebraicClosureInProof, x ≠ 0 →
      ∀ u : Unit, (fun i => ι (x ⟨u, i⟩)) ≠ 0 := fun x x0 u k =>
    x0 (funext fun i => (map_eq_zero ι).1 (congrFun k i.2))
  obtain ⟨C, hC⟩ :=
    xNeNorm e (algebraMap IntegralClosureAlgebraicClosure algebraicClosureInProof) S (fun i =>
    r ^ j • explicitBounds_9 i.2 ∈ submoduleInProof_55 n)
    fun x hx hJImpl => by_contra fun x0 => by
      obtain ⟨u, -, k⟩ := (hS _ (nz x x0)).1 ((idealMvPolynomial x).1 hx)
      obtain ⟨d, hd⟩ := k ()
      obtain ⟨P, hP⟩ := h.existsToFunMapAdd
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨b, b1Impl, b2Impl⟩ := hj ((m : ℝ) • a)
      obtain ⟨i, l, rfl⟩ :=
        addIdentity_338 m0 (up b (by
          rw [pow_succ', mul_smul]; exact nsmul_mem b1Impl _))
      rw [explicitBoundsIdentity_7, explicitBoundsIdentity_12, explicitBoundsIdentity_11, ← add_assoc,
        addEqExp_6 h] at b2Impl
      rw [smul_add] at b1Impl
      have k1Impl := congrFun hd i
      rw [hJImpl ⟨(), i⟩ ((add_mem_cancel_right (nsmul_mem (submoduleIff_25.2 ⟨l,
        rfl⟩) _)).1 b1Impl), map_zero, hP,
        expIdentity_99 h] at k1Impl
      simp only [Pi.smul_apply, smul_eq_mul, subalgebraOpens_2, expDifferentiable, zero_eq_mul,
        mul_eq_zero, inv_eq_zero,
        expNeZero, right_ne_zero_of_mul b2Impl, or_false] at k1Impl
      exact nz x x0 () (by rw [hd, k1Impl, zero_smul])
  refine ⟨j, C, fun a b hb => ?_⟩
  obtain ⟨i, l, rfl⟩ := addIdentity_338 m0 (up b hb)
  obtain ⟨d, w, d0, w1Impl, k⟩ := pts ((m : ℚ)⁻¹ • a)
  rw [← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)] at k
  have x0 : (fun i : Σ _ : Unit, FactorialCarrier n m => w i.2 * θ (a + explicitBounds_9 i.2)) ≠ 0 :=
    fun z => by
    have k1Impl := h.subalgebraOpensNeZero toSubmoduleInProof_2 m0 (explicitBounds_6 ((m : ℚ)⁻¹ • a))
    rw [h.subalgebraOpensEqExp, k] at k1Impl
    refine k1Impl (funext fun i => ?_)
    have : w i * θ (a + explicitBounds_9 i) = 0 := congrFun z ⟨(), i⟩
    simp only [Pi.smul_apply, this, map_zero, smul_zero, Pi.zero_apply]
  have x1 := (hS _ (nz _ x0)).2 ⟨explicitBounds_3 Ω (explicitBounds_6 ((m : ℚ)⁻¹ • a)), trivial, fun _ =>
    ⟨d⁻¹, by rw [k, inv_smul_smul₀ d0]⟩⟩
  obtain ⟨i', h1, h2, h3⟩ :=
    hC (fun i : Σ _ : Unit, FactorialCarrier n m => w i.2 * θ (a + explicitBounds_9 i.2))
    ((idealMvPolynomial _).2 x1) x0 ⟨(), i⟩
  refine ⟨explicitBounds_9 i'.2, h1, (map_ne_zero e).2 (right_ne_zero_of_mul h2), ?_⟩
  simp only [map_mul, norm_mul, w1Impl, one_mul] at h3
  obtain ⟨v, v1, v2⟩ :=
    expIdentity_177 ι e ((l.1 ⬝ᵥ l.2 : ℤ) - explicitBounds_7 (explicitBounds_72 l)
    (a + explicitBounds_9 i))
  have : θ (a + (explicitBounds_9 i + explicitBounds_72 l)) = v * θ (a + explicitBounds_9 i) :=
    ι.injective (mul_left_cancel₀ c0 (by
    rw [← hθ, ← add_assoc, explicitBoundsIdentity_7, explicitBoundsIdentity_12, addEqExp_6 h, hθ,
      map_mul, v1, ← explicitBoundsIdentity_12, dotProductEq_8]
    push_cast
    ring))
  simpa only [this, map_mul, norm_mul, v2, one_mul] using h3

end ExplicitBounds.ThetaFunctions
