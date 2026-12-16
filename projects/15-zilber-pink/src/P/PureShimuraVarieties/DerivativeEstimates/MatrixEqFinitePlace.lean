import P.PureShimuraVarieties.DerivativeEstimates.Nonnegative

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.hasSumTerm
open PureShimura PureShimura.Dt Matrix Complex Metric K Function
open AutomorphicForms (cardEqT adjoinEqA)
open H (valuationStrictBound)
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (auImpl : N.SubfieldCountableCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (matrixInProof_30 : AutomorphicForms.IsCompactIsOpenCondition) (g : submoduleCompletion F)

include auImpl cn matrixInProof_30 g

theorem matrixEqFinitePlace (isUnitComap : subringConditionYPairCondition_2 F) (cN : subringConditionYPairCondition F) (co : BasisAevalIdentityCondition F) : ForAllDataMatrixCondition_2 (casesZero F) := fun D R b s l k f σ h m y hy => by
  obtain ⟨γ, i, a, caImpl, q⟩ := isUnitComap.at g s 0 1 (by omega) y hy
  have n := cN.at g s 1 2 (by omega) a caImpl
  have u := MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i
  have y1Impl := (n.sys y hy γ u q).trans (normBoundInProof_17 (nonnegativeInProof g s 2))
  obtain ⟨t, t0, x, hx, tr⟩ := q
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨Θ, -, valuationLePow, e⟩ := normEqCastGt auImpl cn matrixInProof_30 n (nonnegativeInProof g s 2) (nonnegativeInProof g s 6) hx h fun y u => m y (impCastMul (powBoundInProof_31 g l) u)
  have j1Impl := (padicAlgCl_2 n hx im).1.trans (leTransPowLePowLeftLe ((normGt_3 t).trans (((n.ht x hx t t0 _ tr).2.trans (normBoundInProof_17 (nonnegativeInProof g s 2))).trans
    (leTransPowLePowLeftLe y1Impl (nonnegativeInProof g s 6)))) (nonnegativeInProof g s 10))
  replace valuationLePow := (valuationLePow _ (castIdentityClosedBall im)).1
  replace e := e _ _ im tr
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have j2Impl : cardEqT D y ≤ ‖D.castGt (adjoinEqA D γ) y‖ := (abs_le_of_sq_le_sq' (by
    nlinarith [sq_nonneg ‖D.castGt (adjoinEqA D γ) y‖, (c0 y hy).1, (c0 y hy).2.1, (c0 _ tr.1).2.1, (AutomorphicForms.P.valuationSubringValuation cn u hy).2.2]) (norm_nonneg _)).2
  have c1 : (1 : ℝ) ≤ (F^[6] R : ℕ) := Nat.one_le_cast.2 (nonnegativeInProof g s 6)
  have hValueNonneg_29 : 0 ≤ σ := (mul_nonneg_iff_of_pos_right (by positivity)).1 ((norm_nonneg _).trans valuationLePow)
  have p := @valuePos_23 (F^[2] R) _ _ y
  have p' := @valuePos_23 (F^[10] R) _ _ y
  rw [h.2 γ i y hy, norm_mul, norm_pow, mul_comm] at e
  calc _ ≤ _ := powBoundInProof_11 (k := k) (((co.at g s 0 2).1 y hy).2.1.trans (mul_le_mul_of_nonneg_left j2Impl p.le)) (norm_nonneg (f y))
    _ ≤ σ * (F^[6] R : ℕ) ^ k * natDegreeNeEval_2 (F^[10] R) y ^ k * natDegreeNeEval_2 (F^[2] R) y ^ k := by rw [adjoinEqA, e]; gcongr
    _ = σ * ((F^[6] R : ℕ) * natDegreeNeEval_2 (F^[10] R) y * natDegreeNeEval_2 (F^[2] R) y) ^ k := by ring
    _ ≤ σ * natDegreeNeEval_2 b y ^ k := by
      gcongr
      exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (bBound_5 (nonnegativeInProof g s 6)) p'.le).trans (primrecSuccIdentity_6 (nonnegativeInProof g s 11))) p.le).trans
        (primrecSuccIdentity_6 ((nonnegativeInProof g s 12).trans (powBoundInProof_31 g l)))
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ oneBound_64 k.le_succ) hValueNonneg_29

end PureShimuraBounds.SiegelSetBounds.hasSumTerm
