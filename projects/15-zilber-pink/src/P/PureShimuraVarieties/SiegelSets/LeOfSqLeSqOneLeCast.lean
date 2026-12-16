import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.SysFin
import P.PureShimuraVarieties.SiegelSets.MvPolynomial
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.MaxStepsAnalyticAtPiIffTheory
open PureShimura PureShimura.Z Matrix
open AutomorphicForms (cardEqT)
open H (valuationStrictBound)
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {R a b c d e k : ℕ} {x y : MatrixMvPolynomialCondition D.n ℝ}

def mvPolynomialInProof_2 (a b : ℕ) : Prop := 9 ≤ a ∧ 4 * a + 4 ≤ b ∧ a * (a * a) ≤ b ∧ (a * (1 + a)) ^ a ≤ b ∧ a * a ^ a ≤ b
theorem submoduleMembership_49 (h : 9 ≤ a) : mvPolynomialInProof_2 a (AckLeAckLtAckRightTheory.finrankEqSubmodule^[2] a) := by
  have l1 : AckLeAckLtAckRightTheory.finrankEqSubmodule a ≤ AckLeAckLtAckRightTheory.finrankEqSubmodule^[2] a := AckLeAckLtAckRightTheory.bLePow_2 _
  have l2Impl := AckLeAckLtAckRightTheory.idealLeValuationBound a
  refine ⟨h, le_trans (le_trans (by nlinarith only) l2Impl) l1, le_trans ((pow_three a).ge.trans (AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le (Nat.le_add_right _ _)
    (Nat.add_le_add_right (le_trans (by decide) h) 2))) l1, AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le (x := AckLeAckLtAckRightTheory.finrankEqSubmodule a) (le_trans (le_trans (by nlinarith only) l2Impl)
      (Nat.le_add_right _ _)) ((AckLeAckLtAckRightTheory.bLePow_2 a).trans (Nat.le_add_right _ _)), le_trans ((pow_succ' a a).ge.trans
        (AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le (Nat.le_add_right _ _) (Nat.le_succ _))) l1⟩
theorem mvPolynomialInProof_2.up (h : mvPolynomialInProof_2 a b) (l : b ≤ c) : mvPolynomialInProof_2 a c := ⟨h.1, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.trans l⟩
theorem mulEqDiagonal (g : submoduleCompletion F) (s : mvPowerSeries_3 D R) (j : ℕ) : mvPolynomialInProof_2 (F^[j] R) (F^[j + 1] R) :=
  have B := (ackBoundZeroLe g s j).1
  (submoduleMembership_49 (le_trans (by decide) B)).up ((AckLeAckLtAckRightTheory.powBoundUnfold B).trans (powBoundInProof_22 g R))
theorem differentiableOnIdentity_2 (g : submoduleCompletion F) (fractionRingAlgebraMap : PureShimuraBounds.SubmoduleIsHomogeneousCondition F) (isUnitComap : supportMonomial_19 F) : subringConditionYPairCondition_2 (casesZero F) := fun D R b s l y m =>
  let ⟨γ, p, q⟩ := (fractionRingAlgebraMap D R s).1 y m; ⟨γ, p, isUnitComap D _ b (ackBoundZeroLe g s 1) (powBoundInProof_31 (j := 2) g l) _ q⟩
theorem leRflSys (g : submoduleCompletion F) (isUnitComap : supportMonomial_19 F) (cn : subringConditionYPairCondition F) : supportMonomialSubalgebraCondition_3 (casesZero F) := fun D R b s l y m γ p => by
  obtain ⟨a, q, r⟩ := isUnitComap D R _ s le_rfl y m
  have := (cn D _ b (ackBoundZeroLe g s 1) (powBoundInProof_31 (j := 2) g l) a q).sys _ (AutomorphicForms.P.arithmeticActionMembership p (idealMvPolynomial_2.yMembership_9 r)) γ⁻¹
    (idealMvPolynomial_2.subgroupEquiv_2 (M := 1) (inv_mem (Subgroup.subset_closure ⟨p, fun _ _ => by simp⟩)))
  rw [← AutomorphicForms.P.arithmeticActionIdentity, inv_mul_cancel, AutomorphicForms.P.arithmeticActionEqEval] at this
  exact this r
theorem mulLeMulOfNonnegRightLeAddOfNonneg (h : mvPolynomialInProof_2 a b) (up : SubMembershipArithmeticAction_8 a C) : ExpMvPolynomialCondition b C := fun y m Y ContainsSpecialLinearPtsCondition e => by
  obtain ⟨γ, p, -, -, -, q⟩ := up y m
  have a1 : (9 : ℝ) ≤ a := by exact_mod_cast h.1
  have := (e.trans q).trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (Real.exp_pos _).le)
  rw [← Real.exp_add, Real.exp_le_exp] at this
  refine ⟨γ, p, ((div_le_iff₀' (by positivity)).1 (show _ / (a : ℝ) ≤ a + Y by linarith)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h.2.2.1) (by positivity)))⟩
  push_cast
  rw [mul_assoc]
  have : (1 : ℝ) ≤ a * a := by nlinarith
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
theorem matrixIdentity_5 (g : submoduleCompletion F) (up : LieFinrankCondition F S) : ExpSpanBoundCondition (casesZero F) S := fun D R _ s l => mulLeMulOfNonnegRightLeAddOfNonneg ((mulEqDiagonal g s 1).up (powBoundInProof_31 g l)) (up D R _ s le_rfl)
theorem algebraicIndependentLtCard (IsAlgebraicCondition_2 : R ≤ a) (h1 : mvPolynomialInProof_2 a c) (h2 : mvPolynomialInProof_2 d e) (ad : a ≤ d) (h3 : mvPolynomialInProof_2 e k) (h4 : mvPolynomialInProof_2 k b) (up : SubMembershipArithmeticAction_8 a C) (lo : ExpMvPolynomialCondition_2 a C) (cn : SubringCondition_24 D c d) :
    MvPolynomialCondition_30 R b C := by
  obtain ⟨a1, a2, a3, -⟩ := h1
  obtain ⟨-, d1, -, -, d2⟩ := h2
  obtain ⟨-, e1, e2, -⟩ := h3
  obtain ⟨mvPolynomialInProof, k1Impl, -, -, k2Impl⟩ := h4
  refine ⟨d.factorial, (d.factorial_le_pow.trans (Nat.le_mul_of_pos_left _ (by omega))).trans (d2.trans (by omega)), d.factorial_pos,
    fun m l y hy => ?_⟩
  obtain ⟨γ, p, u, q, r, t⟩ := up y hy
  obtain ⟨α, i, w⟩ := (cn u (integralBoundBound_3 q (by omega))).isMaximalIffAlgebraMap
  refine ⟨α * algebraMapIffMul γ, submonoidCondition.rankMulEqLeftOfIsUnitDetIsUnitDet ⟨i.1, fun j j' => let ⟨_, z, _, z', kInProof_2⟩ := i.2 j j'; Nat.dvd_factorial (α j j').den_pos (K.OptMemAlgebraicClosureIffTheory.den z z' kInProof_2)⟩
    (idealMvPolynomial_2.subgroupEquiv_2 p), t.trans ?_⟩
  rw [submonoidCondition.arithmeticActionIdentity_13]
  have cardFactorial : a * Real.exp k ≤ b := by
    rw [← Real.exp_one_pow]
    exact (mul_le_mul (Nat.cast_le.2 (show a ≤ k by omega)) (pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans
      (le_trans (by norm_num) (Nat.cast_le.2 mvPolynomialInProof))) k) (by positivity) k.cast_nonneg).trans (by exact_mod_cast k2Impl)
  refine le_trans ?_ (mul_le_mul cardFactorial (pow_le_pow_left₀ (Real.exp_pos _).le (lo _ (i.1.2.2.2 _ (idealMvPolynomial_2.yMembership_9 r))) m) (by positivity) b.cast_nonneg)
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) a.cast_nonneg
  have v1 := mul_le_mul_of_nonneg_left (w _ r) (by positivity : (0 : ℝ) ≤ m * a)
  have v2 : (m : ℝ) * (a * (1 + d)) ≤ k := by
    exact_mod_cast (Nat.mul_le_mul (show m ≤ e by omega) (Nat.mul_le_mul (show a ≤ e by omega) (show 1 + d ≤ e by omega))).trans e2
  have v3 : (m : ℝ) * a * (‖arithmeticAction γ y‖ / c) ≤ ‖arithmeticAction γ y‖ / a := by
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega)), mul_right_comm, mul_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mul_le_mul_right _ (l.trans IsAlgebraicCondition_2)).trans a3) (norm_nonneg _)
  change _ ≤ k + m * -(a * (1 + ‖valuationStrictBound D α (arithmeticAction γ y)‖))
  linarith
theorem mvPolynomialEqZero (g : submoduleCompletion F) (up : LieFinrankCondition F S) (lo : IntermediateFieldFiniteDimensional_2 F S) (cn : subringConditionYPairCondition F) : TotalDegreeIdealCondition (casesZero F) S := fun D R _ s l =>
  algebraicIndependentLtCard (J.ackBound_7 g zero_le_one R) (mulEqDiagonal g s 1) (mulEqDiagonal g s 3) (J.ackBound_7 g (by omega) R) (mulEqDiagonal g s 4) ((mulEqDiagonal g s 5).up (powBoundInProof_31 g l)) (up D R _ s le_rfl)
    (lo D R _ s le_rfl) (cn.at g s 2 3)
variable (cn : AutomorphicForms.BasisAevalIdentityCondition)
include cn
theorem sqrtBound_5 (m : y ∈ D.X) : ‖C.θ 3 y‖ ^ 2 * cardEqT D y ^ k ≤ ‖C.θ 3 y‖ ^ 2 :=
  let ⟨_, _, g, _⟩ := (cn D).2.2.2.2; mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (g y m).1.le (g y m).2.1)
theorem arithmeticActionEqNorm (f : ∀ i, D.subringInProof_4 3 k (C.θ 3 · i)) {γ : memPts D.n} (p : γ ∈ D.subMembership 3) (m : y ∈ D.X) :
    ‖C.θ 3 (arithmeticAction γ y)‖ ^ 2 * cardEqT D (arithmeticAction γ y) ^ k = ‖C.θ 3 y‖ ^ 2 * cardEqT D y ^ k := by
  rw [show C.θ 3 (arithmeticAction γ y) = D.castGt (AutomorphicForms.adjoinEqA D γ) y ^ k • C.θ 3 y from funext fun i => (f i).2 γ p y m, ← (AutomorphicForms.P.valuationSubringValuation cn (idealMvPolynomial_2.subgroupEquiv_2 p) m).2.2,
    norm_smul, norm_pow]
  ring
theorem subringSubgroupEquiv (IsAlgebraicCondition_2 : R ≤ a) (h1 : mvPolynomialInProof_2 a c) (h2 : mvPolynomialInProof_2 c d) (h3 : mvPolynomialInProof_2 d b) (up : SubMembershipArithmeticAction_8 a C) (nu : SubMembershipArithmeticAction_6 a C) : SubringSubMembershipCondition_3 R b C := fun k f y m => by
  obtain ⟨γ, p, -, -, -, q⟩ := up y m
  obtain ⟨a1, a2, a3, -⟩ := h1
  obtain ⟨-, c2, c3Impl, -⟩ := h2
  have m' := AutomorphicForms.P.arithmeticActionMembership (idealMvPolynomial_2.subgroupEquiv_2 p) m
  refine ⟨γ, p, ?_⟩
  rw [← arithmeticActionEqNorm cn f p m]
  have g0Impl : 0 ≤ cardEqT D (arithmeticAction γ y) := norm_nonneg _
  have v1 := (sqrtBound_5 (C := C) (k := k) cn m').trans ((pow_le_pow_left₀ (norm_nonneg _) (nu _ m').1 2).trans ((sq _).trans_le (primrecSuccIdentity_6 le_rfl)))
  generalize arithmeticAction γ y = z at *
  have v2 : (1 + ‖z‖) * (1 + ‖C.θ 3 z‖ ^ 2 * cardEqT D z ^ k) ≤ natDegreeNeEval_2 (2 + (a + a)) z := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (normBoundInProof_17 one_le_two) valuePos_23.le).trans (primrecSuccIdentity_6 le_rfl))
    rw [mul_comm (_ : ℝ) (1 + ‖z‖), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by push_cast; linarith [oneBound_64 (b := a + a) (y := z)]) (by positivity)
  have a0 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 (by omega)
  have c0 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 (by omega)
  have v3 : 1 + ‖z‖ ≤ a * c * Real.exp (‖z‖ / (a * c)) := le_trans (by rw [mul_add, mul_div_cancel₀ _ (by positivity)]; nlinarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  refine (mul_le_mul q ((pow_le_pow_left₀ (by positivity) v2 R).trans ((powBoundInProof_199 (b := c) (le_trans (by nlinarith) a3)).trans
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left v3 c.cast_nonneg) c))) (by positivity) (by positivity)).trans ?_
  rw [← mul_assoc (c : ℝ), mul_pow, ← Real.exp_nat_mul, mul_mul_mul_comm, ← Real.exp_add,
    show -(‖z‖ / a) + c * (‖z‖ / (a * c)) = 0 by field_simp; ring, Real.exp_zero, mul_one]
  exact_mod_cast (Nat.mul_le_mul (show a ≤ d by omega) ((Nat.pow_le_pow_left ((Nat.mul_le_mul_left c (Nat.mul_le_mul_right c
    (show a ≤ c by omega))).trans c3Impl) c).trans (Nat.pow_le_pow_right (by omega) (show c ≤ d by omega)))).trans h3.2.2.2.2
theorem intermediateFieldSingleMembership (g : submoduleCompletion F) (up : LieFinrankCondition F S) (nu : ForAllDataFrameCondition F S) : ballInProof_2 (casesZero F) S := fun D R _ s l =>
  subringSubgroupEquiv cn (J.ackBound_7 g zero_le_one R) (mulEqDiagonal g s 1) (mulEqDiagonal g s 2) ((mulEqDiagonal g s 3).up (powBoundInProof_31 g l)) (up D R _ s le_rfl) (nu D R _ s le_rfl)
omit cn in
theorem existsIsLUBMulLeMul (bs : GaloisActionOnPoints.BsImpl 3 k (C.θ 3)) (isNonarchimedeanFactorial : k ≤ a) (h1 : mvPolynomialInProof_2 a c) (h2 : mvPolynomialInProof_2 c d) (h3 : mvPolynomialInProof_2 d e) (starIdentity_2 : SubringCondition_16 D a c) (hk : MvPolynomialCondition_36 c d C)
    (co : BallCondition_3 D c) (m : x ∈ Bl D a) (n : y ∈ D.X) : ‖C.θ 3 y‖ ^ 2 ≤ e * (‖C.θ 3 x‖ ^ 2 * cardEqT D x ^ k) * natDegreeNeEval_2 c y ^ 2 := by
  obtain ⟨a1, a2, -⟩ := h1
  obtain ⟨-, c2, -, c3Impl, -⟩ := h2
  have g0Impl : ∀ x, 0 ≤ cardEqT D x := fun _ => norm_nonneg _
  have w : 0 ≤ ‖C.θ 3 x‖ ^ 2 * cardEqT D x ^ k := mul_nonneg (sq_nonneg _) (pow_nonneg (g0Impl x) k)
  rw [← Real.sq_sqrt (mul_nonneg e.cast_nonneg w), ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) valuePos_23.le)).2 fun i =>
    starIdentity_2 k isNonarchimedeanFactorial _ _ (bs.2.2.1 i) x m (fun α p q => (norm_le_pi_norm _ i).trans (Real.le_sqrt_of_sq_le ?_)) y n) 2
  have v1 := hk α p k (by omega) bs x m.1
  have v2 := (co.1 _ (p.1.2.2.2 x m.1)).2.1
  have v3 : ‖valuationStrictBound D α x‖ ≤ c := (norm_le_insert' _ x).trans ((add_le_add m.2 (q.trans (div_le_one_of_le₀ (Nat.one_le_cast.2 (by omega))
    a.cast_nonneg))).trans (by exact_mod_cast (show a + 1 ≤ c by omega)))
  have gLePow := one_le_pow₀ (n := k) (v2.trans (mul_le_mul_of_nonneg_right (powBoundInProof_53 v3 c3Impl) (g0Impl _)))
  refine (le_mul_of_one_le_right (sq_nonneg _) gLePow).trans ?_
  rw [mul_pow, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left v1 (by positivity)).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right ?_ w))
  exact_mod_cast (mul_comm _ _).trans_le ((Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (show k ≤ d by omega))).trans h3.2.2.2.2)
theorem powBoundOneBound {r : ℕ → ℕ} (h : ∀ j, mvPolynomialInProof_2 (r j) (r (j + 1))) (l : r 10 ≤ b) (nm : matrixInProof_2 C 3 (r 1)) (hk : ∀ j, MvPolynomialCondition_36 (r j) (r (j + 1)) C)
    (starIdentity_2 : SubringCondition_16 D (r 5) (r 6)) (isUnitComap : SubMembershipArithmeticAction_12 D (r 1)) (c1 : ∀ j, SubringCondition_24 D (r j) (r (j + 1))) (co : BallCondition_3 D (r 6)) (y0Impl : ‖D.y₀‖ ≤ r 5) :
    SubMembershipArithmeticAction_6 b C := fun y m => by
  obtain ⟨k, k1Impl, bs⟩ := nm.bs
  have o : ∀ j, 4 * r j + 4 ≤ r (j + 1) := fun j => (h j).2.1
  have oneMemPow : 4 * r 1 + 4 ≤ r 2 := o 1
  have powBoundInProof : 4 * r 2 + 4 ≤ r 3 := o 2
  have oneBound : 4 * r 3 + 4 ≤ r 4 := o 3
  have mulBoundInProof_4 : 4 * r 4 + 4 ≤ r 5 := o 4
  have powBoundInProof_18 : 4 * r 5 + 4 ≤ r 6 := o 5
  have powDivisibility_2 : 4 * r 6 + 4 ≤ r 7 := o 6
  have mulLePow_13 : 4 * r 7 + 4 ≤ r 8 := o 7
  have addBound_44 : 4 * r 8 + 4 ≤ r 9 := o 8
  have oneBound_53 : 4 * r 9 + 4 ≤ r 10 := o 9
  have s : ∀ x ∈ Bl D (r 5), ∀ y ∈ D.X, _ ≤ (r 8 : ℝ) * _ * _ := fun x p y q => existsIsLUBMulLeMul bs (by omega) (h 5) (h 6) (h 7) starIdentity_2 (hk 6) co p q
  have w : ∀ x, 0 ≤ ‖C.θ 3 x‖ ^ 2 * cardEqT D x ^ k := fun x => mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) k)
  have ind : ∀ j : ℕ, ∀ y ∈ D.X, ‖y‖ ≤ 2 ^ j * r 5 → 1 ≤ r 9 * (r 5 ^ j * (‖C.θ 3 y‖ ^ 2 * cardEqT D y ^ k)) := fun j => by
    induction j with
    | zero =>
      intro y m q
      have := s y ⟨m, by simpa using q⟩ _ AutomorphicForms.P.mvPolynomialEqSum
      rw [nm.sc, one_pow, mul_right_comm] at this
      rw [pow_zero, one_mul]
      refine this.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ valuePos_23.le (powBoundInProof_53 (b := r 8)
        (y0Impl.trans (Nat.cast_le.2 (show r 5 ≤ r 6 by omega))) ((h 6).2.2.2.1.trans (show r 7 ≤ r 8 by omega))) 2) (Nat.cast_nonneg _)).trans ?_) (w y))
      rw [sq]
      exact_mod_cast (h 8).2.2.1
    | succ j ih =>
      intro y m q
      obtain ⟨γ, p, u, t, v⟩ := isUnitComap y m
      obtain ⟨α, i, z⟩ := (c1 3 u (integralBoundBound_3 t (by omega))).isMaximalIffAlgebraMap
      have v1 : ‖arithmeticAction γ y‖ / r 3 ≤ (1 + ‖y‖) / 4 := by
        rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) four_pos]
        refine (mul_le_mul_of_nonneg_right ((c1 1 u t).sys y m γ (idealMvPolynomial_2.subgroupEquiv_2 p) v) zero_le_four).trans ?_
        rw [mul_right_comm, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show r 2 * 4 ≤ r 3 by omega)) (by positivity)
      have v2 : (4 : ℝ) * r 4 + 4 ≤ 2 ^ j * r 5 := le_trans (by exact_mod_cast mulBoundInProof_4) (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ one_le_two))
      have v3 : ‖valuationStrictBound D α (arithmeticAction γ y)‖ ≤ r 4 + _ := z _ v
      have gLePow : (0 : ℝ) ≤ r 4 := Nat.cast_nonneg _
      rw [pow_succ, mul_right_comm] at q
      refine (ih (valuationStrictBound D α (arithmeticAction γ y)) (i.1.2.2.2 _ (idealMvPolynomial_2.yMembership_9 v)) (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [pow_succ _ j, mul_assoc, ← arithmeticActionEqNorm cn bs.2.2.1 p m]
      exact mul_le_mul_of_nonneg_left (hk 4 α i k (by omega) bs _ (idealMvPolynomial_2.yMembership_9 v)) (pow_nonneg (Nat.cast_nonneg _) j)
  refine ⟨le_trans (le_of_sq_le_sq ((s _ ⟨AutomorphicForms.P.mvPolynomialEqSum, y0Impl⟩ y m).trans ?_) (mul_pos valuePos_23 valuePos_23).le) (primrecSuccIdentity_6 (a := r 8) (a' := r 6) (by omega)), ?_⟩
  · rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) ((sqrtBound_5 cn AutomorphicForms.P.mvPolynomialEqSum).trans_eq (by rw [nm.sc, one_pow]))).trans
      ((bBound_5 (by omega)).trans (le_self_pow₀ oneBound_64 two_ne_zero))) (sq_nonneg _)
  obtain ⟨j, j1Impl, j2Impl⟩ := exists_nat_pow_near (AutomorphicForms.P.logBound_2 y) one_lt_two
  have v1 : (r 5 : ℝ) ^ j ≤ natDegreeNeEval_2 (r 5) y := (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (r 5).lt_two_pow_self.le) j).trans
    ((pow_right_comm 2 (r 5) j).trans_le (pow_le_pow_left₀ (by positivity) (j1Impl.trans (le_mul_of_one_le_left (zero_le_one.trans (AutomorphicForms.P.logBound_2 y))
      (Nat.one_le_cast.2 (by omega)))) _))
  have v2 := (ind j y m ((le_add_of_nonneg_left zero_le_one).trans (j2Impl.le.trans ((pow_succ _ _).trans_le (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show 2 ≤ r 5 by omega)) (by positivity)))))).trans (mul_le_mul (bBound_5 (y := y) (by omega))
      (mul_le_mul v1 (sqrtBound_5 cn m) (w y) valuePos_23.le) (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) j) (w y)) valuePos_23.le)
  refine le_of_sq_le_sq ((one_pow 2).trans_le (v2.trans ?_)) (mul_nonneg valuePos_23.le (norm_nonneg _))
  rw [← mul_assoc, mul_pow]
  exact mul_le_mul_of_nonneg_right ((primrecSuccIdentity_6 (by omega)).trans (le_self_pow₀ oneBound_64 two_ne_zero)) (sq_nonneg _)
theorem isUnitIffEval (g : submoduleCompletion F) (nm : ExplicitInequalitiesImpl F S) (hk : YPairCondition F S) (starIdentity_2 : EvalExpCondition F) (isUnitComap : subringConditionYPairCondition_2 F) (c1 : subringConditionYPairCondition F) (co : BasisAevalIdentityCondition F) (sz : MatrixIsHomogeneousCondition_2 F) : ForAllDataFrameCondition (casesZero F) S :=
  fun D R _ s l => powBoundOneBound cn (r := fun j => F^[j] R) (mulEqDiagonal g s) (powBoundInProof_31 g l) (nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩)
    (fun j => ValuationSubringIsTranscendenc.at hk g s j (j + 1)) (starIdentity_2.at g s 5 6) (isUnitComap D R _ s le_rfl) (fun j => c1.at g s j (j + 1)) (co.at g s 0 6) (sz.at g s 0 5).2.1
end PureShimuraBounds.SiegelSetBounds.MaxStepsAnalyticAtPiIffTheory
