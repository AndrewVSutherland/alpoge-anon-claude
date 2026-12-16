import P.PureShimuraVarieties.DerivativeEstimates.Nonnegative

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.hasSumTerm
open PureShimura PureShimura.Dt Matrix Complex Metric K Function
open AutomorphicForms (cardEqT adjoinEqA)
open H (valuationStrictBound)
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (auImpl : N.SubfieldCountableCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition) (g : submoduleCompletion F)

theorem normLeMvPolynomial {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {i} (h : {i} ∈ C.𝒯 3) (y) : ‖C.θ 3 y i‖ ≤ mvPolynomialInProof_20 C y * ‖C.θ 3 y‖ := by
  have := Finset.single_le_sum (f := fun T => ∏ i ∈ T, ‖C.θ 3 y i‖ / ‖C.θ 3 y‖) (fun T _ => by positivity) h
  rw [Finset.prod_singleton] at this
  rcases (norm_nonneg (C.θ 3 y)).eq_or_lt with e | e
  · exact (norm_le_pi_norm _ i).trans_eq (by rw [← e, mul_zero])
  · exact (div_le_iff₀ e).1 this
include auImpl cn matrixInProof_30 g

theorem up (toAffinePoint : AutomorphicForms.ComputableUniformlyCondition) (p1 : Z.ballInProof_2) (nm : ExplicitInequalitiesImpl F S) (isUnitComap : subringConditionYPairCondition_2 F) (cN : subringConditionYPairCondition F) (nu : ForAllDataFrameCondition F S) : LieFinrankCondition (casesZero F) S := fun D R b s l y hy => by
  obtain ⟨γ, i, a, caImpl, q⟩ := isUnitComap.at g s 0 1 (by omega) y hy
  have n := cN.at g s 1 2 (by omega) a caImpl
  obtain ⟨r1, ⟨k, k1Impl, -, mvPolynomialInProof, isHomogeneousIdentity, -⟩, one, -⟩ := nm.nm D 3 R s ⟨three_pos, dvd_rfl, nonnegativeInProof g s 0⟩
  have u : SubMembershipArithmeticAction_6 (F^[2] R) (S.C D) := nu.at g s 0 2
  generalize S.C D = C at *
  have hb := (C.base 3 three_pos dvd_rfl).1
  have : mulIdentity (monoMvPolynomial g s.1) k 1 := ⟨k1Impl⟩
  have : mulIdentity (monoMvPolynomial g s.1) (C.r 3) 1 := ⟨r1⟩
  refine ⟨γ, i, a, integralBoundBound_3 caImpl (powBoundInProof_31 g l), q, (Z.submonoidCondition.arithmeticActionIdentity_31 hb hy i).ge.trans ?_⟩
  generalize arithmeticAction γ y = y at q ⊢
  obtain ⟨t, t0, x, hx, tr⟩ := q
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨E, hE⟩ := p1 D _ _ _ k hb isHomogeneousIdentity 1
  have y1Impl := (n.ht x hx t t0 _ tr).1
  have p := @valuePos_23 (F^[2] R) _ _ y
  have key : ∀ T ∈ C.𝒯 3, ∏ i ∈ T, ‖C.θ 3 y i‖ / ‖C.θ 3 y‖ ≤ (F^[12] R : ℕ) * Real.exp (-‖t‖) * natDegreeNeEval_2 (F^[7] R) t := fun T hT => by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (one T hT)
    obtain ⟨Θ, d, valuationLePow, e⟩ := normEqCastGt auImpl cn matrixInProof_30 n (nonnegativeInProof g s 2) (nonnegativeInProof g s 6) hx (isHomogeneousIdentity i) fun y v =>
      (norm_le_pi_norm _ i).trans ((u y v.1).1.trans (powBoundInProof_53 v.2 (nonnegativeInProof g s 9)))
    have w : ((F^[9] R : ℕ) : ℝ) * (F^[6] R : ℕ) ^ k ≤ (F^[12] R : ℕ) := by exact_mod_cast nonnegativeInProof g s 12
    have z := toAffinePoint D k _ mvPolynomialInProof (show AutomorphicForms.Bd D k (C.θ 3 · i) from ⟨E ^ 2, fun y v => by
      obtain ⟨γ, -, a⟩ := hE y v
      have a1 := pow_le_pow_left₀ (norm_nonneg _) (normLeMvPolynomial hT y) 2
      have a0 : 0 ≤ cardEqT D y := norm_nonneg _
      have a2 := pow_nonneg a0 k
      have a3 : 0 ≤ mvPolynomialInProof_20 C y := Finset.sum_nonneg fun _ _ => by positivity
      have a4Impl : 0 ≤ ‖C.θ 3 y‖ ^ 2 * cardEqT D y ^ k := by positivity
      refine (mul_le_mul_of_nonneg_right a1 a2).trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) a 2))
      rw [mul_pow, mul_assoc, mul_pow, pow_one]
      have ackBound_2 := le_mul_of_one_le_left (add_nonneg zero_le_one a4Impl) (le_add_of_nonneg_right (norm_nonneg (arithmeticAction γ y)) : (1 : ℝ) ≤ _)
      exact mul_le_mul_of_nonneg_left (((le_add_of_nonneg_left zero_le_one).trans ackBound_2).trans
        (le_self_pow₀ ((le_add_of_nonneg_right a4Impl).trans ackBound_2) two_ne_zero)) (sq_nonneg _)⟩)
    have m := castIdentityClosedBall (b := F^[2] R) im
    have r : (1 : ℝ) < 1 + 1 / (F^[2] R : ℕ) := lt_add_of_pos_right _ (one_div_pos.2 (Nat.cast_pos.2 (nonnegativeInProof g s 2 : 1 ≤ _)))
    have A := aLeExp_2 t0 ((valuationLePow _ m).1.trans w) fun j => by
      have v : ‖castIdentity (fun j => I * t j) j‖ ≤ Real.exp (-t j) := (castIdentityEqExp _ j).trans_le (Real.exp_le_exp.2 (by
        rw [I_mul_im, ofReal_re]; nlinarith [t0 j, Real.pi_gt_three]))
      have z0 := (valuationLePow _ (commuteInProof.valuationEqOne_6 m j (mem_closedBall_self (zero_le_one.trans r.le)))).2 z ⟨j, update_self ..⟩
      have := dist_le_div_mul_dist_of_mapsTo_ball ((commuteInProof.isHomogeneousEqEval_3 d m j).mono ball_subset_closedBall) (R₂ := (F^[12] R : ℕ)) (fun w' v' => by
        beta_reduce; rw [z0, mem_closedBall_zero_iff]; exact (valuationLePow _ (commuteInProof.valuationEqOne_6 m j (ball_subset_closedBall v'))).1.trans w)
        (mem_ball_zero_iff.2 ((v.trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (t0 j)))).trans_lt r))
      beta_reduce at this
      rw [z0, update_eq_self, dist_zero_right, dist_zero_right] at this
      exact this.trans (mul_le_mul (div_le_self (Nat.cast_nonneg _) r.le) v (norm_nonneg _) (Nat.cast_nonneg _))
    have B := (pow_le_pow_left₀ (norm_nonneg _) ((padicAlgCl_2 n hx im).1.trans (unfoldGcongrLe_3 (normGt_3 t))) k).trans (powBoundInProof_199 (nonnegativeInProof g s 4))
    rw [Finset.prod_singleton, div_eq_mul_inv, e _ _ im tr, mul_assoc]
    exact mul_le_mul A ((mul_le_mul B (((one_div _).ge.trans (div_le_of_le_mul₀ (norm_nonneg _) p.le (u y tr.1).2)).trans
      (leTransPowLePowLeftLe (y1Impl.trans (normBoundInProof_17 (nonnegativeInProof g s 2))) (nonnegativeInProof g s 6))) (by positivity) valuePos_23.le).trans (primrecSuccIdentity_6 (nonnegativeInProof g s 7))) (by positivity) (by positivity)
  have c : (C.𝒯 3).card ≤ 2 ^ C.r 3 := (Finset.card_le_univ _).trans_eq (by simp)
  have b1Impl : ((2 * F^[2] R : ℕ) : ℝ) ≤ b := Nat.cast_le.2 ((nonnegativeInProof g s 3).trans (powBoundInProof_31 g l))
  have b0Impl : (0 : ℝ) < b := Nat.cast_pos.2 ((nonnegativeInProof g s 0 : 1 ≤ _).trans (powBoundInProof_31 g l))
  have v : ‖y‖ / b ≤ (1 + ‖t‖) / 2 := by
    rw [div_le_iff₀ b0Impl]
    push_cast at b1Impl
    nlinarith [norm_nonneg t]
  calc _ ≤ _ := Finset.sum_le_card_nsmul _ _ _ key
    _ ≤ (2 ^ C.r 3 : ℕ) * ((F^[12] R : ℕ) * Real.exp (-‖t‖) * (((2 * F^[7] R * F^[7] R) ^ F^[7] R : ℕ) * Real.exp ((1 + ‖t‖) / 2))) := by
      have := @valuePos_23 (F^[7] R) _ _ t
      rw [nsmul_eq_mul]
      exact mul_le_mul (Nat.cast_le.2 c) (mul_le_mul_of_nonneg_left (expBound_92 (nonnegativeInProof g s 7)) (by positivity)) (by positivity) (by positivity)
    _ = (2 ^ C.r 3 * F^[12] R * (2 * F^[7] R * F^[7] R) ^ F^[7] R : ℕ) * Real.exp 1 * Real.exp (-((1 + ‖t‖) / 2)) := by
      rw [mul_assoc _ (Real.exp 1), ← Real.exp_add, show 1 + -((1 + ‖t‖) / 2) = -‖t‖ + (1 + ‖t‖) / 2 by ring, Real.exp_add,
        Nat.cast_mul, Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul ((mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le (Nat.cast_nonneg _)).trans
      (by norm_cast; exact (nonnegativeInProof g s 15).trans (powBoundInProof_31 g l))) (Real.exp_le_exp.2 (neg_le_neg v)) (by positivity) b0Impl.le

end PureShimuraBounds.SiegelSetBounds.hasSumTerm
