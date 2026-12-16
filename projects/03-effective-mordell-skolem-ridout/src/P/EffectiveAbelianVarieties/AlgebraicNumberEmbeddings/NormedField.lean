import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubIffIdeal
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.Subring
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.RangeIffPresheaf
import P.EffectiveAbelianVarieties.ComplexTori.TEqZero

namespace ChartsAndUniformization

open Matrix MvPolynomial ThetaCharacteristics.K
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

def SubmoduleCondition {k : Type} [NormedField k] (r : ℕ) (θ : ZmultiplesCarrier n → k) : Prop :=
  ∃ (j : ℕ) (C : ℝ), ∀ a b, r ^ (j + 1) • b ∈ submoduleInProof_19 n →
    ∃ b', r ^ j • b' ∈ submoduleInProof_19 n ∧ θ (a + b') ≠ 0 ∧ ‖θ (a + b)‖ ≤ C * ‖θ (a + b')‖

theorem aevalLeC_2 {σ F k : Type} [Field F] [NormedField k] (e : F →+* k) (Q : MvPolynomial σ F) :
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

theorem xNeNorm_3 {σ A F k : Type} [Fintype σ] [CommRing A] [Field F] [IsAlgClosed F]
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
      · have e1 : ∀ (m : MvPolynomial σ A) (y : σ → F), aeval y (eval₂ (C.comp e₀) (fun i => C c * X i) m :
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
  choose c c0 hc using fun i j => aevalLeC_2 e (Q i j)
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
    refine mul_le_mul (hc _ _ _ fun a => ?_) (le_trans (le_of_eq ?_) (hj j)) (norm_nonneg _) (c0 _ _)
    · rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ n0, mul_one]
      exact hi a
    · split_ifs
      · rw [mul_inv_cancel_left₀ x1]
      · rw [mul_zero]
  by_cases hJImpl : J j₀
  · rw [if_pos hJImpl] at h2
    refine ⟨j₀, hJImpl, fun k => ?_, (hi i).trans (h2.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => ∑ j, c i j)
        (fun a _ => Finset.sum_nonneg fun b _ => c0 a b) (Finset.mem_univ i₀)) (norm_nonneg _)))⟩
    rw [k, map_zero, norm_zero, mul_zero] at h2
    exact h2.not_gt n0
  · rw [if_neg hJImpl, map_zero, norm_zero, mul_zero] at h2
    exact absurd n0 h2.not_gt

def normedFieldInProof (l : (n → ℤ) × (n → ℤ)) : ZmultiplesCarrier n := (fun i => l.1 i, fun i => l.2 i)

omit [Fintype n] [DecidableEq n] in
theorem iffAddSubgroupMemZmultiplesIff {a : ZmultiplesCarrier n} : a ∈ submoduleInProof_19 n ↔ ∃ l, a = normedFieldInProof l := by
  constructor
  · rintro ⟨h1, h2⟩
    choose u hu using fun i => AddSubgroup.mem_zmultiples_iff.1 (h1 i trivial)
    choose v hvImpl using fun i => AddSubgroup.mem_zmultiples_iff.1 (h2 i trivial)
    exact ⟨(u, v), Prod.ext (funext fun i => by simp [normedFieldInProof, ← hu])
      (funext fun i => by simp [normedFieldInProof, ← hvImpl])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [normedFieldInProof]⟩, fun i _ => ⟨l.2 i, by simp [normedFieldInProof]⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem addIdentity_259 (a b : ZmultiplesCarrier n) : existsEncArr (a + b) = existsEncArr a + existsEncArr b := by
  ext i <;> simp [existsEncArr]

omit [Fintype n] [DecidableEq n] in
theorem normedFieldEq_2 (m : ℕ) (a : ZmultiplesCarrier n) : existsEncArr (m • a) = (m : ℝ) • existsEncArr a := by
  ext i <;> simp [existsEncArr]

omit [Fintype n] [DecidableEq n] in
theorem normedFieldIdentity (l : (n → ℤ) × (n → ℤ)) : existsEncArr (normedFieldInProof l) = weierstrassPIdentity l := by
  ext i <;> simp [existsEncArr, normedFieldInProof, weierstrassPIdentity]

omit [Fintype n] [DecidableEq n] in
theorem normedFieldEq {m : ℕ} (b : toLexInProof n m) : existsEncArr (natDegreeEqEval b) = mvPolynomialEqAeval b := by
  ext i <;> simp [existsEncArr, natDegreeEqEval, mvPolynomialEqAeval]

omit [DecidableEq n] in
theorem symIdentity_28 (a b : ZmultiplesCarrier n) : sym (existsEncArr a) (existsEncArr b) = subIsSymm a b := by
  simp [sym, subIsSymm, existsEncArr, dotProduct]

omit [Fintype n] [DecidableEq n] in
theorem addIdentity_214 {m : ℕ} (hm : m ≠ 0) {b : ZmultiplesCarrier n} (h : m • b ∈ submoduleInProof_19 n) :
    ∃ (i : toLexInProof n m) (l : (n → ℤ) × (n → ℤ)), b = natDegreeEqEval i + normedFieldInProof l := by
  obtain ⟨l, hl⟩ := iffAddSubgroupMemZmultiplesIff.1 h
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
    simpa [normedFieldInProof] using congrFun (congrArg Prod.fst hl) i)
  choose v v' hvImpl using fun i => key (b.2 i) (l.2 i) (by
    simpa [normedFieldInProof] using congrFun (congrArg Prod.snd hl) i)
  exact ⟨(u, v), (u', v'), Prod.ext (funext hu) (funext hvImpl)⟩

theorem addEqSym_3 (h : subringMvPolynomial Ω) (x : V n) (l : (n → ℤ) × (n → ℤ)) :
    intermediateFieldInProof Ω (x + weierstrassPIdentity l) = ex ((l.1 ⬝ᵥ l.2 : ℤ) - sym (weierstrassPIdentity l) x) * intermediateFieldInProof Ω x := by
  have := congrFun (h.intermediateFieldIdentity_2 l) x
  simp only [algebraicIndependentEqZero, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
  refine mul_left_cancel₀ (valueNeZero_7 (sym (weierstrassPIdentity l) x)) ?_
  rw [this, ← mul_assoc, ← addEqMul_2, add_sub_cancel, powIdentity_69]

theorem normIdentity_100 (ι : AlgebraicNumberSetting.AlgebraicNumbers →+* ℂ) {k : Type} [NormedField k] (e : AlgebraicNumberSetting.AlgebraicNumbers →+* k) (q : ℚ) :
    ∃ w, ι w = ex q ∧ ‖e w‖ = 1 := by
  have n0 : 2 * q.den ≠ 0 := mul_ne_zero two_ne_zero q.den_nz
  have h1 : ex q ^ (2 * q.den) = 1 := by
    rw [← mulEqOne_10 q.num, ex, ex, ← Complex.exp_nat_mul]
    congr 1
    have : (q.num : ℂ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
    rw [this]; push_cast; ring
  obtain ⟨w, hw⟩ := mvPolynomialDistBound.rangeIffPresheaf ι (IsAlgebraic.of_pow (Nat.pos_of_ne_zero n0)
    (h1 ▸ isAlgebraic_one) : IsAlgebraic ℚ (ex q))
  refine ⟨w, hw, (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 ?_⟩
  rw [← norm_pow, ← map_pow, show w ^ (2 * q.den) = 1 from ι.injective (by rw [map_pow, hw, h1, map_one]), map_one,
    norm_one]

omit [DecidableEq n] in
theorem isCompactEqAdd : ∃ K : Set (V n), IsCompact K ∧ ∀ a, ∃ x ∈ K, ∃ l, a = x + weierstrassPIdentity l := by
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun a =>
    ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_,
      (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), by ext i <;> simp [weierstrassPIdentity]⟩⟩
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩

omit [DecidableEq n] in
theorem denseMembership_2 {r : ℕ} (hr : 2 ≤ r) : Dense (existsEncArr '' {b : ZmultiplesCarrier n | ∃ j, r ^ j • b ∈ submoduleInProof_19 n}) := by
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
    fun i => (⌊(r : ℝ) ^ j * a.2 i⌋ : ℚ) / r ^ j), ⟨j, iffAddSubgroupMemZmultiplesIff.2
      ⟨(fun i => ⌊(r : ℝ) ^ j * a.1 i⌋, fun i => ⌊(r : ℝ) ^ j * a.2 i⌋), ?_⟩⟩, rfl⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [normedFieldInProof] <;> field_simp

theorem powNeZero_14 (h : subringMvPolynomial Ω) {r : ℕ} (hr : 2 ≤ r) :
    ∃ j, ∀ a : V n, ∃ b : ZmultiplesCarrier n, r ^ j • b ∈ submoduleInProof_19 n ∧ intermediateFieldInProof Ω (a + existsEncArr b) ≠ 0 := by
  obtain ⟨K, k1Impl, k2Impl⟩ := isCompactEqAdd (n := n)
  have addBound_2 := h.differentiableAtGtTop.continuousInProof
  have up : ∀ {i j : ℕ} {b : ZmultiplesCarrier n}, i ≤ j → r ^ i • b ∈ submoduleInProof_19 n → r ^ j • b ∈ submoduleInProof_19 n := by
    intro i j b e hb
    rw [← Nat.sub_add_cancel e, pow_add, mul_smul]
    exact nsmul_mem hb _
  obtain ⟨j, hj⟩ := k1Impl.elim_directed_family_closed
    (fun j : ℕ => {a | ∀ b : ZmultiplesCarrier n, r ^ j • b ∈ submoduleInProof_19 n → intermediateFieldInProof Ω (a + existsEncArr b) = 0})
    (fun j => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_eq (addBound_2.comp (continuous_id.add continuous_const)) continuous_const)
    (Set.disjoint_left.2 fun a _ ha => h.intermediateFieldNeZero_2 (by
      have := Continuous.ext_on (denseMembership_2 (n := n) hr) (addBound_2.comp (continuous_const_add a))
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
  rw [add_right_comm, addEqSym_3 h] at this
  exact (mul_eq_zero.1 this).resolve_left (valueNeZero_7 _)

theorem inlIdentityIdentity_7 (h : subringMvPolynomial Ω) (m : ℕ) (a : V n) :
    periodPair m Ω (mapsToIdentity Ω a) = (ex (m ^ 2 * (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a)))⁻¹ • ThetaCharacteristics.K.inlIdentity m Ω a := by
  rw [h.inlIdentityEqPow, smul_smul, inv_mul_cancel₀ (valueNeZero_7 _), one_smul]

theorem algebraMapIffUniv (h : subringMvPolynomial Ω) {m : ℕ} (hm : Even m) (m0 : m ≠ 0) (ι : AlgebraicNumberSetting.AlgebraicNumbers →+* ℂ)
    (ha : ∀ a : ZmultiplesCarrier n, ∃ (c : ℂ) (w : toLexInProof n m → AlgebraicNumberSetting.AlgebraicNumbers),
      periodPair m Ω (mapsToIdentity Ω (existsEncArr a)) = c • fun i => ι (w i)) :
    ∃ S : Finset (MvPolynomial (Σ _ : Unit, toLexInProof n m) subringInProof_16), ∀ P : Unit → toLexInProof n m → ℂ, (∀ j, P j ≠ 0) →
      (EvalCondition_2 (ι.comp (algebraMap subringInProof_16 AlgebraicNumberSetting.AlgebraicNumbers)) S P ↔
        ∃ u ∈ Set.univ, ∀ j, ∃ c : ℂ, P j = c • periodPair m Ω u) := by
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  obtain ⟨K, k1Impl, k2Impl⟩ := isCompactEqAdd (n := n)
  have analyticAtGtPolynomial : ∀ m, AnalyticOnNhd ℂ (periodPair m Ω) Set.univ := fun m =>
    analyticOnNhdGt (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m
  have ne : ∀ m, Even m → m ≠ 0 → ∀ u, periodPair m Ω u ≠ 0 := fun m e e0 u => by
    obtain ⟨a, rfl⟩ := P.surjective u
    rw [hP, inlIdentityIdentity_7 h]
    exact smul_ne_zero (inv_ne_zero (valueNeZero_7 _)) (h.valueNeZero_10 e e0 a)
  have valuationLtOne_3 : ∀ m, Even m → ∀ x l, ∃ c : ℂ, periodPair m Ω (P (x + weierstrassPIdentity l)) = c • periodPair m Ω (P x) :=
    fun m e x l => ⟨_, by rw [hP, inlIdentityIdentity_7 h, h.inlIdentityEqSym e, h.inlIdentityEqPow, smul_smul, smul_smul]⟩
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ u ∈ Set.univ, ∃ x ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, periodPair m Ω u = c • periodPair m Ω x) ∧
        ∀ _ : Unit, ∃ c : ℂ, periodPair 2 Ω u = c • periodPair 2 Ω x :=
    ⟨P '' K, k1Impl.image P.continuous, Set.subset_univ _, fun u _ => by
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨x, hx, l, rfl⟩ := k2Impl a
      exact ⟨_, ⟨x, hx, rfl⟩, fun _ => valuationLtOne_3 m hm x l, fun _ => valuationLtOne_3 2 even_two x l⟩⟩
  obtain ⟨S, hS⟩ := IsOpenIsOpenConnConnData.ringHomIff_2 (K := Unit) (J := Unit) (g := fun _ => periodPair 2 Ω)
    (f := fun _ => periodPair m Ω) ⟨isOpen_univ, isPreconnected_univ, fun _ => analyticAtGtPolynomial 2,
      fun u _ _ => ne 2 even_two two_ne_zero u,
      cp.imp fun C k => ⟨k.1, k.2.1, fun u hu => (k.2.2 u hu).imp fun x hx => ⟨hx.1, hx.2.2⟩⟩,
      fun u _ t k => (k ()).elim fun c hc => h.tEqZero hc⟩ (fun _ => analyticAtGtPolynomial m)
    (fun u _ _ => ne m hm m0 u) cp
  exact EvalCondition_2.vanishingIdealIff (fun _ => analyticAtGtPolynomial m) (fun u _ _ => ne m hm m0 u) hS ι
    (T := P '' (existsEncArr '' {b : ZmultiplesCarrier n | ∃ j, 2 ^ j • b ∈ submoduleInProof_19 n})) (Set.subset_univ _)
    (fun g hg z y _ => congrFun (Continuous.ext_on
      (P.surjective.denseRange.dense_image P.continuous (denseMembership_2 le_rfl))
      (continuousOn_univ.1 hg.continuousOn) continuous_const z) y) (by
      rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩ _
      rw [hP]
      exact ha a)

theorem algebraicNumbersIffAlgebraMap {I : Type} (ι : AlgebraicNumberSetting.AlgebraicNumbers →+* ℂ) (S : Finset (MvPolynomial (Σ _ : Unit, I) subringInProof_16))
    (x : (Σ _ : Unit, I) → AlgebraicNumberSetting.AlgebraicNumbers) : (∀ c : AlgebraicNumberSetting.AlgebraicNumbers, ∀ p ∈ S,
      eval₂ (algebraMap subringInProof_16 AlgebraicNumberSetting.AlgebraicNumbers) (fun i => c * x i) p = 0) ↔
      EvalCondition_2 (ι.comp (algebraMap subringInProof_16 AlgebraicNumberSetting.AlgebraicNumbers)) S fun u i => ι (x ⟨u, i⟩) := by
  rw [EvalCondition_2.map ι (P := fun u i => x ⟨u, i⟩)]
  exact ⟨fun k c => k (c ()), fun k c => k fun _ => c⟩

theorem mulNeZeroTwoNeZeroGt_2 (h : subringMvPolynomial Ω) {r : ℕ} (hr : 2 ≤ r) (ι : AlgebraicNumberSetting.AlgebraicNumbers →+* ℂ) {θ : ZmultiplesCarrier n → AlgebraicNumberSetting.AlgebraicNumbers} {c : ℂ}
    (hθ : ∀ a, intermediateFieldInProof Ω (existsEncArr a) = c * ι (θ a)) {k : Type} [NormedField k] (e : AlgebraicNumberSetting.AlgebraicNumbers →+* k) :
    SubmoduleCondition r fun a => e (θ a) := by
  obtain ⟨j, hj⟩ := powNeZero_14 h hr
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * r ^ (j + 1) := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega))
  have toSubmoduleInProof_2 : Even m := hm ▸ even_two_mul _
  have c0 : c ≠ 0 := by
    obtain ⟨b, -, hb⟩ := hj 0
    rw [zero_add, hθ] at hb
    exact left_ne_zero_of_mul hb
  have up : ∀ b : ZmultiplesCarrier n, r ^ (j + 1) • b ∈ submoduleInProof_19 n → m • b ∈ submoduleInProof_19 n := fun b hb => by
    rw [hm, mul_smul]; exact nsmul_mem hb _
  have pts : ∀ a : ZmultiplesCarrier n, ∃ (d : ℂ) (w : toLexInProof n m → AlgebraicNumberSetting.AlgebraicNumbers), d ≠ 0 ∧ (∀ i, ‖e (w i)‖ = 1) ∧
      periodPair m Ω (mapsToIdentity Ω (existsEncArr a)) = d • fun i => ι (w i * θ (m • a + natDegreeEqEval i)) := fun a => by
    choose w w1Impl w2Impl using fun i : toLexInProof n m => normIdentity_100 ι e (subIsSymm (natDegreeEqEval i) (m • a))
    refine ⟨_, w, mul_ne_zero (inv_ne_zero (valueNeZero_7
      (m ^ 2 * (ofRealIdentity (existsEncArr a).1 ⬝ᵥ mapsToIdentity Ω (existsEncArr a))))) c0, w2Impl, ?_⟩
    rw [inlIdentityIdentity_7 h, mul_smul]
    congr 1
    funext i
    simp only [ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero, Pi.smul_apply, smul_eq_mul]
    rw [← normedFieldEq_2, ← normedFieldEq, ← addIdentity_259, hθ, symIdentity_28, map_mul, w1Impl]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ratCast]
    ring
  obtain ⟨S, hS⟩ := algebraMapIffUniv h toSubmoduleInProof_2 m0 ι fun a => by
    obtain ⟨d, w, -, -, k⟩ := pts a
    exact ⟨d, _, k⟩
  have idealMvPolynomial : ∀ x : (Σ _ : Unit, toLexInProof n m) → AlgebraicNumberSetting.AlgebraicNumbers, (∀ c : AlgebraicNumberSetting.AlgebraicNumbers, ∀ p ∈ S,
      eval₂ (algebraMap subringInProof_16 AlgebraicNumberSetting.AlgebraicNumbers) (fun i => c * x i) p = 0) ↔
      EvalCondition_2 (ι.comp (algebraMap subringInProof_16 AlgebraicNumberSetting.AlgebraicNumbers)) S fun u i => ι (x ⟨u, i⟩) := algebraicNumbersIffAlgebraMap ι S
  have nz : ∀ x : (Σ _ : Unit, toLexInProof n m) → AlgebraicNumberSetting.AlgebraicNumbers, x ≠ 0 →
      ∀ u : Unit, (fun i => ι (x ⟨u, i⟩)) ≠ 0 := fun x x0 u k =>
    x0 (funext fun i => (map_eq_zero ι).1 (congrFun k i.2))
  obtain ⟨C, hC⟩ := xNeNorm_3 e (algebraMap subringInProof_16 AlgebraicNumberSetting.AlgebraicNumbers) S (fun i => r ^ j • natDegreeEqEval i.2 ∈ submoduleInProof_19 n)
    fun x hx hJImpl => by_contra fun x0 => by
      obtain ⟨u, -, k⟩ := (hS _ (nz x x0)).1 ((idealMvPolynomial x).1 hx)
      obtain ⟨d, hd⟩ := k ()
      obtain ⟨P, hP⟩ := h.algebraMapEqAeval
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨b, b1Impl, b2Impl⟩ := hj ((m : ℝ) • a)
      obtain ⟨i, l, rfl⟩ := addIdentity_214 m0 (up b (by rw [pow_succ', mul_smul]; exact nsmul_mem b1Impl _))
      rw [addIdentity_259, normedFieldIdentity, normedFieldEq, ← add_assoc, addEqSym_3 h] at b2Impl
      rw [smul_add] at b1Impl
      have k1Impl := congrFun hd i
      rw [hJImpl ⟨(), i⟩ ((add_mem_cancel_right (nsmul_mem (iffAddSubgroupMemZmultiplesIff.2 ⟨l, rfl⟩) _)).1 b1Impl), map_zero, hP,
        inlIdentityIdentity_7 h] at k1Impl
      simp only [Pi.smul_apply, smul_eq_mul, ThetaCharacteristics.K.inlIdentity, algebraicIndependentEqZero, zero_eq_mul, mul_eq_zero, inv_eq_zero,
        valueNeZero_7, right_ne_zero_of_mul b2Impl, or_false] at k1Impl
      exact nz x x0 () (by rw [hd, k1Impl, zero_smul])
  refine ⟨j, C, fun a b hb => ?_⟩
  obtain ⟨i, l, rfl⟩ := addIdentity_214 m0 (up b hb)
  obtain ⟨d, w, d0, w1Impl, k⟩ := pts ((m : ℚ)⁻¹ • a)
  rw [← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)] at k
  have x0 : (fun i : Σ _ : Unit, toLexInProof n m => w i.2 * θ (a + natDegreeEqEval i.2)) ≠ 0 := fun z => by
    have k1Impl := h.valueNeZero_10 toSubmoduleInProof_2 m0 (existsEncArr ((m : ℚ)⁻¹ • a))
    rw [h.inlIdentityEqPow, k] at k1Impl
    refine k1Impl (funext fun i => ?_)
    have : w i * θ (a + natDegreeEqEval i) = 0 := congrFun z ⟨(), i⟩
    simp only [Pi.smul_apply, this, map_zero, smul_zero, Pi.zero_apply]
  have x1 := (hS _ (nz _ x0)).2 ⟨mapsToIdentity Ω (existsEncArr ((m : ℚ)⁻¹ • a)), trivial, fun _ =>
    ⟨d⁻¹, by rw [k, inv_smul_smul₀ d0]⟩⟩
  obtain ⟨i', h1, h2, h3⟩ := hC (fun i : Σ _ : Unit, toLexInProof n m => w i.2 * θ (a + natDegreeEqEval i.2))
    ((idealMvPolynomial _).2 x1) x0 ⟨(), i⟩
  refine ⟨natDegreeEqEval i'.2, h1, (map_ne_zero e).2 (right_ne_zero_of_mul h2), ?_⟩
  simp only [map_mul, norm_mul, w1Impl, one_mul] at h3
  obtain ⟨v, v1, v2⟩ := normIdentity_100 ι e ((l.1 ⬝ᵥ l.2 : ℤ) - subIsSymm (normedFieldInProof l) (a + natDegreeEqEval i))
  have : θ (a + (natDegreeEqEval i + normedFieldInProof l)) = v * θ (a + natDegreeEqEval i) := ι.injective (mul_left_cancel₀ c0 (by
    rw [← hθ, ← add_assoc, addIdentity_259, normedFieldIdentity, addEqSym_3 h, hθ, map_mul, v1, ← normedFieldIdentity, symIdentity_28]
    push_cast
    ring))
  simpa only [this, map_mul, norm_mul, v2, one_mul] using h3

end ChartsAndUniformization
