import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem meanValuationIdentity : MatrixFderivPositivityCondition := by
  intro hA hK hC hP hJImpl L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs b q e c hq he
  obtain ⟨hu, ⟨w, hw, hwu⟩, hint⟩ := (hA.mean L Ω t hb).valuationIdentity_2 C.N b
  obtain ⟨d0, mulIdentity_9, -⟩ := hC L Ω t hb C.N b d₀ hs.filterInProof_3.1 hs.filterInProof_3.2 w hw hwu
  obtain ⟨-, j1Impl, -, -, j2Impl⟩ := hJImpl L Ω F t hb hg C r d₀ d a₀ a hs
  have keep := (hK L Ω t hb C.N).2
  have n0 := (keep d₀ (.inr hs.filterInProof_3.1) fun c => ⟨0, by rw [hs.filterInProof_3.2, map_zero]⟩).1 w hw
  have n1 := fun i => (keep (d i) (.inl (hs.existsFrameFlat i).1) (hs.existsFrameFlat i).2).1 w hw
  have bne : ∀ {x : Ω}, x ≠ 0 → b.1 x ≠ 0 := fun h => (Valuation.ne_zero_iff _).2 h
  have hc0 : ∀ j, c j ≠ 0 := fun j h => hq.on.linearIndependentGtPow.ne_zero j (by rw [h, zero_smul])
  have hMulLeM : ∀ j, q j ∈ C.X.R 2 0 := fun j => hq.span ▸ Submodule.subset_span ⟨j, rfl⟩
  have hν : ∀ j, C.ν 2 b (q j) = (b.1 (c j))⁻¹ := fun j => by
    have := hq.on.smul (c j)⁻¹ (Submodule.subset_span ⟨j, rfl⟩)
    rwa [hq.on.apply, mul_one, inv_smul_smul₀ (hc0 j), map_inv₀] at this
  have existsNeZeroInjective : ∀ j, ∀ y ∈ C.N.1, b.1 y ≤ C.ν 2 b (q j) → y ∈ b.1.integer := fun j y hy h => by
    rcases eq_or_ne y 0 with rfl | h0
    · exact zero_mem _
    obtain ⟨n, hn⟩ := hint y hy
    have h1 := negLeNegIffLogLeLogLe (pos_iff_ne_zero.2 (bne h0)) h
    rw [hν, logInvEq, hn] at h1
    have h2 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right (by linarith [(hq.size j).2]) hu.le
    have h3 : (0 : ℝ) ≤ n := by exact_mod_cast (by exact_mod_cast h2 : (-1 : ℤ) < n)
    exact (iffUnfoldNegLeNegIff one_ne_zero (bne h0)).1 (by rw [valueEqZero_15, hn]; positivity)
  obtain ⟨x, x0, hExpEqBy_5, xl, hx⟩ : ∃ x, x ≠ 0 ∧ x ∈ C.N.1 ∧ logLeNatAbs (b.1 x) = (if C.ValuationCondition b then 0 else b.mvPolynomialIdentity C.N) ∧
      (if C.ValuationCondition b then 1 else w) = x := by
    split_ifs
    · exact ⟨1, one_ne_zero, one_mem _, by rw [map_one, valueEqZero_15], rfl⟩
    · refine ⟨w, ?_, hw, hwu, rfl⟩
      rintro rfl
      rw [map_zero, valueEqZero_57] at hwu
      exact hu.ne hwu
  have mNePolynomial := fun j => hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu _ (hMulLeM j)
  have rat := fun j => j1Impl _ (hMulLeM j) fun γ => hq.inv γ j
  rw [hx] at mNePolynomial
  have key : x / d₀ w * arithmeticEqMvPolynomial C.X a₀ a q ∈ b.1.integer := by
    let B : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω := Matrix.of fun i j => flipCondition C.X (Matrix.vecCons a₀ a i) (q j)
    let k : Fin (r + 1) → Ω := Matrix.vecCons 0 fun i => -(d i w / d₀ w)
    have h1 := Matrix.det_eq_of_forall_row_eq_smul_add_const (A := Matrix.of fun i j => B i j + k i * B 0 j) (B := B)
      k 0 rfl fun _ _ => rfl
    have h2 := Matrix.det_mul_column (Matrix.vecCons (x / d₀ w) 1) (Matrix.of fun i j => B i j + k i * B 0 j)
    rw [h1, Fin.prod_univ_succ] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.one_apply, prod_const_one, mul_one] at h2
    rw [arithmeticEqMvPolynomial, ← h2, Matrix.det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => ?_)
    refine Fin.cases ?_ (fun i => ?_) (σ j)
    · simpa [B, k] using existsNeZeroInjective j _ (mul_mem (div_mem hExpEqBy_5 n0) (rat j).1) (mNePolynomial j).1
    · simpa [B, k, sub_eq_add_neg] using
        existsNeZeroInjective j _ (sub_mem ((rat j).2 i) (mul_mem (div_mem (n1 i) n0) (rat j).1)) ((mNePolynomial j).2 i)
  obtain ⟨-, q0, matrixSubmodule_3⟩ := j2Impl q hq.span
  choose g hg' using fun i => UnivSupCondition.yMemSubmodule_2 (e i) (hq.span ▸ he ▸ Submodule.subset_span ⟨i, rfl⟩ :
    e i ∈ Submodule.span Ω (Set.range q))
  have e1 : arithmeticEqMvPolynomial C.X a₀ a e = (Matrix.of g).det * arithmeticEqMvPolynomial C.X a₀ a q := by
    rw [← matrixSubmodule_3]
    exact congrArg _ (funext hg')
  have g0Impl : (Matrix.of g).det ≠ 0 := left_ne_zero_of_mul (e1 ▸ (j2Impl e he).2.1)
  have e2 : integralIdentity Ω (C.ν 2 b) e = (∏ j, b.1 (c j))⁻¹ * b.1 (Matrix.of g).det := by
    rw [← map_prod, ← map_inv₀, ← map_mul, ← prod_inv_distrib, ← Matrix.det_mul_row,
      ← (hA.norm Ω F F b.1).integralIdentityEqProd _ _ _ _ hq.on]
    refine congrArg _ (funext fun i => (hg' i).trans (sum_congr rfl fun j _ => ?_))
    rw [smul_smul, Matrix.of_apply, Matrix.of_apply, mul_comm, mul_inv_cancel_left₀ (hc0 j)]
  have h5 := (iffUnfoldNegLeNegIff one_ne_zero (bne (mul_ne_zero (div_ne_zero x0 d0) q0))).2 key
  rw [valueEqZero_15, map_mul, mulBoundInProof_5 (bne (div_ne_zero x0 d0)) (bne q0), div_eq_mul_inv, map_mul,
    mulBoundInProof_5 (bne x0) (bne (inv_ne_zero d0)), map_inv₀, logInvEq, mulIdentity_9, xl] at h5
  rw [polynomialMvPolynomial_2, e1, e2, map_mul, mulBoundInProof_5 (bne g0Impl) (bne q0),
    mulBoundInProof_5 (inv_ne_zero (prod_ne_zero_iff.2 fun j _ => bne (hc0 j))) (bne g0Impl), logInvEq,
    prodEqSum _ _ fun j _ => bne (hc0 j)]
  linarith

end Arithmetic.FunctionFieldCurves.AutomorphismAge
