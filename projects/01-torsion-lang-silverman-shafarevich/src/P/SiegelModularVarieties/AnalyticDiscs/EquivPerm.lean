import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleCondition
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof zilberPinkHeightsIdentity SubMatrixLowRelEqCases)
open MvPolynomial (eval)

theorem totalDegreeNeZero_3 {d : Type} [Fintype d] (D : MvPolynomial d ℂ) (hD : D ≠ 0) :
    ∃ o : d → ℕ, (∀ i, o i ≤ D.totalDegree) ∧ eval (fun i => (o i : ℂ)) D ≠ 0 := by
  classical
  by_contra hc
  refine hD (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset D
    (fun _ => (Finset.range (D.totalDegree + 1)).image (Nat.cast : ℕ → ℂ)) (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree D i)
  · choose o ho e using fun i => Finset.mem_image.1 (hx i)
    by_contra h0
    exact hc ⟨o, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (ho i)), by rwa [funext e]⟩

theorem addLePow_101 (X Z : ℝ) (hX : 2 ≤ X) (hZImpl : Z = X ^ 3 + X + 8) :
    2 * X + 3 ≤ Z ∧ 2 * Z + 1 ≤ X ^ 14 ∧ X * (2 * Z + 2) + 3 ≤ X ^ 9 ∧ 2 * (X + 1) ^ 2 ≤ X ^ 5 ∧ X ^ 9 ≤ X ^ 14 := by
  have d : ∀ n : ℕ, 2 * X ^ n ≤ X ^ (n + 1) := fun n => by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_right hX (by positivity)
  have d1 := d 1; have d2 := d 2; have d3 := d 3; have mulLePow := d 4; have valuationIdentity_8 := d 5; have valueEqZero_18 := d 6
  have hPrimrecGtZip := d 7; have eventuallyMem := d 8
  have e : X ^ 9 ≤ X ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
  norm_num at d1 d2 d3 mulLePow valuationIdentity_8 valueEqZero_18 hPrimrecGtZip eventuallyMem
  have h7 : 2 * Z + 2 ≤ X ^ 7 := by linarith
  have h8Impl : X * (2 * Z + 2) ≤ X ^ 8 := by
    rw [pow_succ' X 7]; exact mul_le_mul_of_nonneg_left h7 (by linarith)
  refine ⟨by linarith, by linarith, by linarith, ?_, e⟩
  rw [add_sq]
  linarith

theorem equivPerm_5 : SymCondition_4 := by
  classical
  intro metricStrictBound sep res mvPolynomialNeZero_14
  refine ⟨14, fun d _ h X hX hS h0 hz => ?_⟩
  obtain ⟨a, ε, hε, ha, hNeInProof⟩ := mvPolynomialNeZero_14 d h X hX hS h0
  obtain ⟨Z, hZImpl⟩ : ∃ Z, Z = X ^ 3 + X + 8 := ⟨_, rfl⟩
  obtain ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := addLePow_101 X Z hX hZImpl
  obtain ⟨q, hq1Impl, hq2Impl⟩ : ∃ q : ℕ, Real.exp (X ^ 3 + 7) ≤ q ∧ (q : ℝ) ≤ Real.exp (X ^ 3 + 8) := by
    refine ⟨⌈Real.exp (X ^ 3 + 7)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_⟩
    have h1 : 1 ≤ Real.exp (X ^ 3 + 7) := Real.one_le_exp (by positivity)
    rw [show X ^ 3 + 8 = X ^ 3 + 7 + 1 by ring, Real.exp_add _ 1]
    nlinarith [Real.add_one_le_exp 1]
  have hq0Impl : (0 : ℝ) < q := (Real.exp_pos _).trans_le hq1Impl
  have hqnImpl : 0 < q := by exact_mod_cast hq0Impl
  have hqCImpl : (q : ℂ) ≠ 0 := by exact_mod_cast hqnImpl.ne'
  have hAlgebraMapIdentity_19 : (q : ℝ) ≤ Real.exp Z := hq2Impl.trans (Real.exp_le_exp.2 (by linarith))
  have hZ1 : 1 ≤ Real.exp Z := Real.one_le_exp (by linarith)
  have hr : 0 < Real.exp (2 * Real.pi) / q := by positivity
  have logInProof_154 : ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ u ∈ HsInProof,
      eval (mvPolynomialEqLam (Real.exp (2 * Real.pi) / q) y u) (mvPolynomialInProof_16 h) ≠ 0 := by
    intro y hy u hu
    refine hNeInProof y hy _ (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)) ?_
    have hu' : 0 < u.im := hu
    have e1 : ‖ex u‖ ≤ 1 := by
      unfold ex
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp
      positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine (mul_le_of_le_one_right hr.le e1).trans ?_
    rw [div_le_iff₀ hq0Impl]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hq1Impl (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
  let A : Option d → ℤ := fun i => i.elim 1 fun j => a j * q
  have hb : mvPolynomialEqLam (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I = fun i => (A i : ℂ) / q := by
    funext i
    rcases i with _ | i
    · change ((Real.exp (2 * Real.pi) / q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * I) = ((1 : ℤ) : ℂ) / q
      rw [mul_assoc, I_mul_I]
      push_cast
      rw [div_mul_eq_mul_div, ← Complex.exp_add]
      simp
    · change (a i : ℂ) = ((a i * q : ℤ) : ℂ) / q
      push_cast
      rw [mul_div_cancel_right₀ _ hqCImpl]
  have hA : ∀ i, |(A i : ℝ)| ≤ Real.exp Z := by
    rintro (_ | i)
    · simpa [A] using hZ1
    · change |((a i * q : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_pos hq0Impl, hZImpl, show X ^ 3 + X + 8 = X + (X ^ 3 + 8) by ring, Real.exp_add]
      exact mul_le_mul ((ha i).trans (by linarith [Real.add_one_le_exp X])) hq2Impl hq0Impl.le (Real.exp_pos _).le
  have hb0Impl := logInProof_154 _ (mem_ball_self hε) I (by simp [HsInProof])
  obtain ⟨hfin, D, hD0, hDd, hD⟩ := metricStrictBound _ _ _ hb0Impl
  have hdegImpl : ((mvPolynomialInProof_16 h).totalDegree : ℝ) ≤ X :=
    le_trans (Nat.cast_le.2 (Finset.sup_mono (MvPolynomial.support_map_subset _ _))) hS.1
  obtain ⟨o, ho, hLeTransIdentity_86⟩ := totalDegreeNeZero_3 D hD0
  have hWithZeroIdentity_4 : ∀ i, (o i : ℝ) ≤ Real.exp Z := by
    intro i
    have a1 : (o i : ℝ) ≤ 4 * (((mvPolynomialInProof_16 h).totalDegree : ℝ) + 1) ^ 2 := by exact_mod_cast (ho i).trans hDd
    refine a1.trans (le_trans ?_ (Real.exp_le_exp.2 n1))
    rw [add_comm (2 * X), Real.exp_add, two_mul, Real.exp_add, ← sq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 3])
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp X]) 2) (by positivity) (by positivity)
  refine ⟨_, ε, _, fun i => (o i : ℂ), D, hr, hε, logInProof_154, hD, hLeTransIdentity_86, (hfin _).1, ?_,
    le_trans (Nat.cast_le.2 (hfin _).2) hdegImpl, ?_, fun m Q hQ hm => ?_⟩
  · refine Set.nonempty_of_ncard_ne_zero (lt_of_lt_of_le ?_ (hD _ hLeTransIdentity_86 (Pi.single none 1))).ne'
    refine (Set.ncard_pos (hfin _).1).2 ⟨-mvPolynomialEqLam (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I none, ?_⟩
    obtain ⟨h', rfl⟩ := hz
    simp [evalGt, mvPolynomialInProof_16]
  · obtain ⟨f, hf1, hf2, hf3Impl⟩ := res _ h X Z q A (fun i => o i) hS hqnImpl hAlgebraMapIdentity_19 fun i => ⟨hA i, by simpa using hWithZeroIdentity_4 i⟩
    simp only [Int.cast_natCast, ← hb] at hf3Impl
    have rEqZero : f ≠ 0 := by
      rintro rfl
      have := hf3Impl 0
      rw [map_zero, zero_smul, add_zero] at this
      exact mul_ne_zero (pow_ne_zero _ hqCImpl) hb0Impl this.symm
    have hs := sep (Polynomial.X * f) (f.natDegree + 1) _ (mul_ne_zero Polynomial.X_ne_zero rEqZero)
      (Polynomial.natDegree_X_mul rEqZero).le (fun i => by
        rcases i with _ | i
        · simpa using (Real.exp_pos (X * (2 * Z + 2))).le
        · rw [Polynomial.coeff_X_mul]; exact hf2 i)
    have hH : 1 ≤ Real.exp (X * (2 * Z + 2)) := Real.one_le_exp (by nlinarith)
    have h4 : 4 * Real.exp (X * (2 * Z + 2)) ≤ Real.exp (X ^ 9) := by
      refine le_trans ?_ (Real.exp_le_exp.2 toNNRealSubmodule)
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    have h5 : (4 * Real.exp (X * (2 * Z + 2))) ^ (2 * (f.natDegree + 1) ^ 2) ≤ Real.exp (X ^ 14) := by
      refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
      rw [← Real.exp_nat_mul, show X ^ 14 = X ^ 5 * X ^ 9 by ring]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_trans ?_ powBoundInProof_3) (by positivity))
      push_cast
      gcongr
    have h6Impl : ∀ α β : ℂ, Polynomial.aeval α (Polynomial.X * f) = 0 → Polynomial.aeval β (Polynomial.X * f) = 0 →
        α ≠ β → Real.exp (-X ^ 14) ≤ ‖α - β‖ := by
      intro α β h1 h2 h3
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact ((hs α h1).2 β h2 h3).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
    have h7 : ∀ p ∈ evalGt (mvPolynomialInProof_16 h) (mvPolynomialEqLam (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I) (fun i => (o i : ℂ)),
        Polynomial.aeval p (Polynomial.X * f) = 0 := by
      intro p hp
      rw [map_mul, hf3Impl, show eval _ (mvPolynomialInProof_16 h) = 0 from hp, mul_zero, mul_zero]
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)), fun p hp => ⟨?_, ?_⟩,
      fun p hp p' hp' => h6Impl p p' (h7 p hp) (h7 p' hp')⟩
    · have := h6Impl p 0 (h7 p hp) (by simp) (by
        rintro rfl
        exact hb0Impl (by simpa [evalGt] using hp))
      rwa [sub_zero] at this
    · rw [Real.exp_neg, one_div, inv_inv]
      exact (hs p (h7 p hp)).1.trans (le_trans (by linarith) (h4.trans (Real.exp_le_exp.2 addLePow)))
  · have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hqcImpl : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have hMLeIntermediateField : (m : ℝ) ≤ Q := by exact_mod_cast hm
    have h2 : Real.exp Z * Real.exp   Z * 2 ≤ Real.exp (X ^ 14) := by
      refine le_trans ?_ (Real.exp_le_exp.2 n2Impl)
      rw [Real.exp_add, two_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)
    have h3 : Real.exp Z ≤ Real.exp   Z * Real.exp Z := le_mul_of_one_le_right (by positivity) hZ1
    refine ⟨q * Q, fun i => A i *     Q + q * o i * m, by positivity, ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [Real.exp_add, Real.exp_log  hAevalGtElim]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) hAevalGtElim.le
    · rw [Real.exp_add, Real.exp_log  hAevalGtElim]
      push_cast
      refine (abs_add_le _ _).trans   ?_
      rw [abs_mul, abs_of_pos hAevalGtElim, abs_of_nonneg (a := (q : ℝ) * o i * m) (by positivity)]
      have a1 := mul_le_mul_of_nonneg_right ((hA i).trans h3) hAevalGtElim.le
      have a2 : (q : ℝ) * o i * m     ≤ Real.exp Z * Real.exp Z * Q :=
        mul_le_mul (mul_le_mul hAlgebraMapIdentity_19 (hWithZeroIdentity_4 i) (by positivity) (by positivity)) hMLeIntermediateField (by positivity) (by positivity)
      have a3 := mul_le_mul_of_nonneg_right h2 hAevalGtElim.le
      linarith
    · rw [hb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp

end SiegelModularVarieties.GaloisOrbitLemmas
