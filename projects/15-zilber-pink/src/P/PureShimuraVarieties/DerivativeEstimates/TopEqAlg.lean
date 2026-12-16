import P.PureShimuraVarieties.DerivativeEstimates.Nonnegative

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.hasSumTerm
open PureShimura PureShimura.Dt Matrix Complex Metric K Function
open AutomorphicForms (cardEqT adjoinEqA)
open H (valuationStrictBound)
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (auImpl : N.SubfieldCountableCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition) (g : submoduleCompletion F)

include auImpl cn matrixInProof_30 g

theorem topEqAlg (cN : subringConditionYPairCondition F) : ContainsSpecialLinearCardCondition_2 (casesZero F) := fun D R b s l k k1Impl f σ a caImpl h m x hx hs t t0 y tr => by
  have n := cN.at g s 0 1 (by omega) a caImpl
  have X := a.existsValuationSubringAlgebraMap.2 hx
  have : mulIdentity (monoMvPolynomial g s.1) k 0 := ⟨k1Impl⟩
  have : mulIdentity (monoMvPolynomial g s.1) (Finset.univ : Finset (Fin a.m)).card 0 := ⟨(a.ind.fintype_card_le_finrank.trans_eq (by simp)).trans s.2.1.1⟩
  have hValueNonneg_29 : 0 ≤ σ := (mul_nonneg_iff_of_pos_right valuePos_23).1 ((norm_nonneg _).trans (m x X))
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨Θ, d, valuationLePow, e⟩ := normEqCastGt auImpl cn matrixInProof_30 n (nonnegativeInProof g s 1) (nonnegativeInProof g s 4) hx h fun y v =>
    (m y v.1).trans (mul_le_mul_of_nonneg_left (powBoundInProof_53 v.2 (nonnegativeInProof g s 8)) hValueNonneg_29)
  have w : ((F^[8] R : ℕ) : ℝ) * (F^[4] R : ℕ) ^ k ≤ (F^[9] R : ℕ) := by exact_mod_cast nonnegativeInProof g s 9
  have e0 := e 0 x (fun _ => le_rfl) ⟨X, by simp [Dt.e2, Dt.IsCompactIndLinearIndependentYData.subringExt, ad]⟩
  rw [show castIdentity (0 : Fin a.m → ℂ) = 1 from funext fun j => by simp [castIdentity, SiegelModularVarieties.ex]] at e0
  have j0Impl := (padicAlgCl_2 n hx (z := 0) fun _ => le_rfl).1.trans (powBoundInProof_53 (a := 0) (by simp) (nonnegativeInProof g s 4))
  obtain ⟨p, p1, -, p3Impl⟩ := commuteInProof.cardBound_138 (castIdentity fun j => I * t j) (Real.exp_pos (-(2 * ‖t‖))) (Real.exp_le_one_iff.2 (by simp)) (fun j => by
      rw [castIdentityEqExp, I_mul_im, ofReal_re, Real.exp_le_exp, Real.exp_le_one_iff]
      constructor <;> nlinarith [t0 j, Real.pi_pos, Real.pi_le_four, (le_abs_self _).trans (norm_le_pi_norm t j)])
    Finset.univ (F^[12] R) Θ (σ * (F^[9] R : ℕ)) (nonnegativeInProof g s 12) (add_le_add le_rfl (one_div_le_one_div_of_le
      (Nat.cast_pos.2 (nonnegativeInProof g s 1 : 1 ≤ _)) (Nat.cast_le.2 (nonnegativeInProof g s 12)))) d
    (fun q v => (valuationLePow q v).1.trans ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_left w hValueNonneg_29))) (by
      calc _ ≤ R * (‖Θ 1‖ * (F^[4] R : ℕ) ^ k) * (F^[9] R : ℕ) := by
            gcongr
            exact hs.trans (by rw [e0]; gcongr)
        _ = (R * F^[4] R ^ k * F^[9] R : ℕ) * ‖Θ 1‖ := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (nonnegativeInProof g s 12)) (norm_nonneg _))
  have submonoidInProof : F^[12] R ^ 12 ^ (Finset.univ : Finset (Fin a.m)).card ≤ F^[13] R := nonnegativeInProof g s 13
  generalize F^[12] R ^ 12 ^ (Finset.univ : Finset (Fin a.m)).card = G at p1 p3Impl submonoidInProof
  have : mulIdentity (monoMvPolynomial g s.1) G 13 := ⟨submonoidInProof⟩
  choose u v u1 primrecGtUnpair wittVector using fun j => p1 j (Finset.mem_univ j)
  have MvPolynomialTotalDegreeCondition_6 : 6 * G ≤ F^[14] R := nonnegativeInProof g s 14
  obtain ⟨α, hα, sh⟩ := (cN.at g s 14 15 (by omega) a (integralBoundBound_3 caImpl (nonnegativeInProof g s 14))).sh (fun j => ((6 * u j : ℕ) : ℚ) / v j) fun j =>
    polynomialNatDegreeLinearLe (by have := u1 j; omega) (by have := u1 j; have := primrecGtUnpair j; omega) (by have := primrecGtUnpair j; omega)
  replace sh := sh _ x y tr
  obtain ⟨z, ez⟩ : ∃ z : Fin a.m → ℂ, z = fun j => I * t j + ((((6 * u j : ℕ) : ℚ) / v j : ℚ) : ℂ) := ⟨_, rfl⟩
  rw [← ez] at sh
  have existsEqNegOfNatSmul : ∀ j, 0 ≤ (z j).im := fun j => by rw [ez, add_im, ratCast_im, add_zero]; exact im j
  have epImpl : castIdentity z = p := funext fun j => by
    rw [wittVector, castIdentity, castIdentity, SiegelModularVarieties.ex, SiegelModularVarieties.ex, commuteInProof.mvPolynomialInProof_7, ← exp_nat_mul, ← exp_add, ez]
    congr 1
    push_cast
    ring
  have t1 := (n.ht x hx t t0 y tr).2
  have y0Impl := norm_nonneg y
  have instMaxInProof_2 : ‖z‖ ≤ natDegreeNeEval_2 (F^[1] R + 6) y := le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    have a1 : ((6 * u j : ℕ) : ℝ) / v j ≤ 6 := div_le_of_le_mul₀ (by positivity) (by positivity) (by have := u1 j; norm_cast; omega)
    rw [ez]
    refine (norm_add_le _ _).trans ?_
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, norm_div, Complex.norm_natCast, Complex.norm_natCast, Nat.cast_add, Nat.cast_ofNat]
    linarith [(norm_le_pi_norm (fun j => I * t j) j).trans (normGt_3 t)]) (normBoundInProof_17 (by omega))
  have B := powBoundInProof_11 (k := k) ((padicAlgCl_2 n hx existsEqNegOfNatSmul).2.trans (mul_le_mul_of_nonneg_right (leTransPowLePowLeftLe instMaxInProof_2 (nonnegativeInProof g s 6)) (norm_nonneg _))) (norm_nonneg (Θ (castIdentity z)))
  rw [← e z _ existsEqNegOfNatSmul sh, epImpl] at B
  have c : ((F^[15] R * F^[15] R + G * (2 * F^[1] R) : ℕ) : ℝ) ≤ b := Nat.cast_le.2 ((nonnegativeInProof g s 17).trans (powBoundInProof_31 g l))
  refine ⟨α, castLeImp hα (powBoundInProof_31 g l), le_of_mul_le_mul_right ?_ (Real.exp_pos ((F^[15] R : ℕ) * (F^[15] R : ℕ) * (1 + ‖y‖)))⟩
  calc _ ≤ σ * (F^[9] R : ℕ) * Real.exp (-(2 * ‖t‖)) ^ G := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
        refine mul_le_mul (le_mul_of_one_le_right hValueNonneg_29 (Nat.one_le_cast.2 (nonnegativeInProof g s 9))) (Real.exp_le_exp.2 ?_) (by positivity) (by positivity)
        push_cast at c
        nlinarith [mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 1 + ‖y‖), mul_le_mul_of_nonneg_left t1 G.cast_nonneg]
    _ ≤ G * (‖f (valuationStrictBound D α y)‖ * natDegreeNeEval_2 (F^[6] R) y ^ k) := p3Impl.trans (mul_le_mul_of_nonneg_left B G.cast_nonneg)
    _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul ((Nat.cast_le.2 submonoidInProof).trans (bBound_5 (nonnegativeInProof g s 13))) (powBoundInProof_199 (nonnegativeInProof g s 8))
          (pow_nonneg valuePos_23.le k) valuePos_23.le).trans ((primrecSuccIdentity_6 (nonnegativeInProof g s 15)).trans expBound_136)) (norm_nonneg _)

end PureShimuraBounds.SiegelSetBounds.hasSumTerm
