import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial

theorem distBound_98 {A : ArithmeticGaussianGeometry} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).isUnitIffEval ((m : ℝ≥0) • x)) ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).integralIdentityIdentity _ _).1.trans ?_
  rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.distIdentity, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2Filtration.distBound_2 (A.pl q).totalRank_eq_one x y) (Nat.cast_nonneg m)

theorem distIdentity_82 {A : ArithmeticGaussianGeometry} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [RadialMetricAction.distIdentity, NNReal.coe_inv, NNReal.coe_natCast]

theorem distLeMul_26 {A : ArithmeticGaussianGeometry} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [distIdentity_82 (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hk1Impl he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem varArithmeticVar : HeightTransferDepConditionCondition_2 := by
  intro varArithmetic liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3 A d n K hK σ _ _ Z z α γ a y hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hHZLocVarArithmetic, hZLoc⟩ := varArithmetic.var
  have hN := hK.num
  obtain ⟨h, arithmeticCondition_166, parInProof_21⟩ := hK.step Z z α γ a y hc
  obtain ⟨B, hB, parInProof_21⟩ := parInProof_21
  refine ⟨B, hB, fun q hqW coeffInProof_55 m hMatrixBound hJImpl => ?_⟩
  have hstepImpl := parInProof_21 q hqW coeffInProof_55 m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have hPowEqExp_3 : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have finsuppSingle_53 : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.realInProof_2) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), hPowEqExp_3, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.realInProof_2) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hN.powStrictBound_2 60), mul_comm]
      exact hN.arithmeticOrder.2.1
    have h3 := hN.powBoundInProof_20 hN.arithmeticOrder.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hN.arithmeticOrder.1.le (hN.powStrictBound_2 60).le
    rw [mul_assoc]
    linarith
  have elimInProof_171 := hc.hElimGt
  have computableInProof_145 := hHZLocVarArithmetic Z z 0 elimInProof_171 α γ hc.ne (u : ℤ)
  obtain ⟨g, hg⟩ := hZLoc Z (submoduleInProof_42 Z α γ 1 (u : ℤ)) z 0 _ elimInProof_171 computableInProof_145
  have onePointInfty_2 : subalgebraMvPolynomial (submoduleInProof_21 g Z) (submoduleInProof_42 Z α γ 1 (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) := by
    unfold subalgebraMvPolynomial at hg ⊢
    linarith
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hN.arithmeticOrder.1.le (hN.oneLeLam 20)
  have hSubmoduleEqBy_23 : subalgebraMvPolynomial (submoduleInProof_21 g Z) (submoduleInProof_42 Z α γ 1 (u : ℤ)) K.π := by
    unfold subalgebraMvPolynomial at onePointInfty_2 ⊢
    linarith
  have happ : eNNRealIdentity (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z = submoduleInProof_42 Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [eNNRealIdentity, submoduleInProof_42, hu]
    · simp [eNNRealIdentity, submoduleInProof_42, hβ]
  refine ⟨g, happ ▸ onePointInfty_2, ?_⟩
  have hk1Impl : 1 ≤ K.k := le_trans (by norm_num) hN.nodes.1
  have he1 : 1 ≤ K.erImpl 60 := hN.oneBound_7 le_rfl
  have hL := liouvilleInProof_2 K hN σ
  have finInfLeD := liouvilleInProof_44 K hN Z (submoduleInProof_42 Z α γ 1 (u : ℤ)) z g elimInProof_171 hc.factorialBound hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 := le_trans (by norm_num) (hN.hLe_4.trans (Nat.le_self_pow (by norm_num) _))
  have hy : K.subsemiringMvPolynomial Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.erImpl 60) 100 1 :=
    hL.cardGt_2 Z a y (K.erImpl 60) 100 hc.cardGt_2 hc.residueEqZero
  have hSubmoduleIdentity_64 : submoduleInProof_42 Z α γ 1 ((0 : ℕ) : ℤ) = Z := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [submoduleInProof_42]
    · simp [submoduleInProof_42, hβ]
  have h0 : K.subsemiringMvPolynomial Z ((K.k : ℝ≥0) • a) (h 0) (K.k * (2 * K.erImpl 60)) 98 2 := by
    have := arithmeticCondition_166 0 (by simpa using (Real.exp_pos K.J).le)
    rwa [hSubmoduleIdentity_64] at this
  have d0 := liouvilleInProof_3 K hN Z _ _ _ _ _ _ 100 98 1 2 finInfLeD.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have A0Impl : dist y ((K.k : ℝ≥0)⁻¹ • h 0) ≤ 4 * K.erImpl 60 := by
    refine distLeMul_26 hk1Impl he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hu_le : (u : ℝ) ≤ Real.exp K.J := by
    rw [hPowEqExp_3]
    exact Real.exp_le_exp.2 hJImpl
  have hU := arithmeticCondition_166 u hu_le
  have hgy : K.subsemiringMvPolynomial (submoduleInProof_42 Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y)) (K.k * K.erImpl 60) 99 1 :=
    hL.off _ _ _ _ _ _ _ hSubmoduleEqBy_23 (hL.mv Z _ _ _ _ _ g elimInProof_171.1 hy)
  have d1 := liouvilleInProof_3 K hN (submoduleInProof_42 Z α γ 1 (u : ℤ)) _ _ _ _ _ _ 99 98 1 2 (finInfLeD.2.2 hSubmoduleEqBy_23) hgy hU
    (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.subgroupEquivNatAbsEq g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • h u) ≤ 4 * K.erImpl 60 := by
    refine distLeMul_26 hk1Impl he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have hnuImpl : g • (A.pl q).isUnitIffEval ((m : ℝ≥0) • y) = (A.pl q).isUnitIffEval ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.placeEq q g ((m : ℝ≥0) • y) 0 ((A.pl q).isUnitIffEval 0)).1]
    exact congrArg _ (A.subgroupEquivNatAbsEq g _ y)
  have e1 := (distBound_98 q m (g • y) ((K.k : ℝ≥0)⁻¹ • h u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have e3Impl := (distBound_98 q m y ((K.k : ℝ≥0)⁻¹ • h 0)).trans
    (mul_le_mul_of_nonneg_left A0Impl (Nat.cast_nonneg m))
  rw [dist_comm] at e3Impl hstepImpl
  have hMulLeMulOfNonnegLeftIdentity_5 := mul_le_mul_of_nonneg_left (hN.mulBoundInProof_6 (show 59 < 60 by norm_num)) (Nat.cast_nonneg (α := ℝ) m)
  have hme : 0 ≤ (m : ℝ) * K.erImpl 60 := mul_nonneg (Nat.cast_nonneg m) (hN.valuePos_4 60).le
  rw [hnuImpl]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h u))
        ((A.pl q).isUnitIffEval ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0)) _
    _ ≤ m * (4 * K.erImpl 60) + m * K.erImpl 60 + m * (4 * K.erImpl 60) := add_le_add (add_le_add e1 hstepImpl) e3Impl
    _ ≤ m * K.erImpl 59 := by linarith

end Arithmetic.E.RuleSystemTransfer
