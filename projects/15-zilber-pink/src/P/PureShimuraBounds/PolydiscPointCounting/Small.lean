import P.PureShimuraBounds.PolydiscPointCounting.FwdDiffAnalyticAtConst

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.MvPolynomialCardCondition_2
open Finset Filter Topology Function Complex
open scoped Classical Real
variable {a R : ℕ} {z : V a}

def mvPolynomialPolynomial_3 (z : V a) : ℝ := ∑ j, ((z j).im + 1)
def MoreCondition (R : ℕ) (z : V a) : ℝ := Real.exp (2 * π * R * ∑ j, (z j).im)
theorem valuePos_243 : 0 < MoreCondition R z := Real.exp_pos _
theorem valueNonneg_421 (c : z ∈ U a) : 0 ≤ mvPolynomialPolynomial_3 z := sum_nonneg fun j _ => by linarith [c j]
theorem expLeMul_7 (b : ContainsSpecialLinearImpl R) (h : a ≤ R) {X : ℕ} (x : 3 ^ (8 * R ^ 2) ≤ X) (c : z ∈ U a) :
    Real.exp (R * mvPolynomialPolynomial_3 z) * Real.exp (2 * mvPolynomialPolynomial_3 z) * Real.exp (2 * mvPolynomialPolynomial_3 z) ≤ X * MoreCondition R z := by
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have r' : (a : ℝ) ≤ R := by exact_mod_cast h
  have e : ∑ j, (z j).im = mvPolynomialPolynomial_3 z - a := by simp [mvPolynomialPolynomial_3, sum_add_distrib]
  have y : Real.exp ((8 * R ^ 2 : ℕ) * 1) ≤ X := by
    rw [Real.exp_nat_mul]; exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _).trans (by exact_mod_cast x)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right y valuePos_243.le)
  rw [MoreCondition, e, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have p1 : π * (R * a) ≤ 4 * (R * R) := by gcongr; exact Real.pi_le_four
  have s := valueNonneg_421 c
  have p2 : 3 * (R * mvPolynomialPolynomial_3 z) ≤ π * (R * mvPolynomialPolynomial_3 z) := by gcongr; exact Real.pi_gt_three.le
  push_cast
  nlinarith
theorem prodIdentity_154 : ‖∏ j, (eeImpl z j)⁻¹ ^ R‖ = MoreCondition R z := by
  simp only [norm_prod, norm_pow, eeImpl, ← Complex.exp_neg, Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_sum, MoreCondition, mul_sum]
  congr 1; exact sum_congr rfl fun j _ => by simp; ring
theorem prodEqOne_5 : (∏ j, eeImpl z j ^ R) * ∏ j, (eeImpl z j)⁻¹ ^ R = 1 := by
  rw [← prod_mul_distrib]; exact prod_eq_one fun j _ => by rw [← mul_pow, eeImpl, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow]
theorem singleIdentity_158 (j : Fin a) : eeImpl (z + Pi.single j 1) = eeImpl z := funext fun l => by
  rw [eeImpl, eeImpl, Pi.add_apply, mul_add, Complex.exp_add, Pi.single_apply]; split_ifs <;> simp
theorem natDegreeEqEval {n : ℕ} {Θ : V a → PrimrecConstCondition n} {N : Fin a → PrimrecConstCondition n} (h1 : ∀ z w, Θ (z + w) = Θ z * Θ w) (h2 : ∀ j ξ, Θ (Pi.single j ξ) = matrixInProof_7 (N j) ξ)
    (k i : Fin n) (z : V a) (j : Fin a) : ∃ u : Polynomial ℂ, u.natDegree < 3 ∧ idealInProof (Θ · i k) z j = u.eval := by
  refine ⟨.C (Θ (update z j 0) i k) + .C ((N j * Θ (update z j 0)) i k) * .X + .C (2⁻¹ * (N j * N j * Θ (update z j 0)) i k) * (.X * (.X - 1)),
    Nat.lt_succ_of_le (by compute_degree), funext fun ξ => ?_⟩
  have : Θ (update z j ξ) = matrixInProof_7 (N j) ξ * Θ (update z j 0) := by rw [← h2, ← h1, add_comm, ← updateIdentity_3, zero_add]
  simp only [idealInProof, this, matrixInProof_7, add_mul, one_mul, smul_mul_assoc]
  simp; ring
theorem finsuppEqSum : wt (2 * R) ∅ z = MoreCondition R z * MoreCondition R z := by rw [MoreCondition, ← Real.exp_add, wt, compl_empty]; congr 1; push_cast; ring
theorem prodLeMul_3 {u v : ℂ} {δ : ℝ} (h : ‖(∏ j, eeImpl z j ^ R) * u - v‖ ≤ δ) : ‖v * ∏ j, (eeImpl z j)⁻¹ ^ R - u‖ ≤ δ * MoreCondition R z := by
  rw [← prodIdentity_154, ← one_mul u, ← prodEqOne_5 (R := R) (z := z), mul_right_comm, ← sub_mul, norm_mul, norm_sub_rev]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
theorem small {n X L κ : ℕ} (n1 : 0 < n) (x0 : n ≤ X) (x : 2 ≤ X) (x1 : κ ≤ X) (powBoundInProof_8 : X ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L) :
    (κ : ℝ) ^ a * (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) ≤ 1 / (2 * n) ∧ (1 : ℝ) / (2 * n) ≤ A 1 R := by
  have y0Impl : (2 : ℝ) ≤ X := by exact_mod_cast x
  have hRLeY : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have maxInProof : (X : ℝ) ^ (a + 13) * (9 * (L + 1)) ^ a ≤ 2 ^ L := by exact_mod_cast powBoundInProof_8
  refine ⟨?_, ((div_le_one (by positivity)).2 (by linarith)).trans (Nat.one_le_cast.2 (ack_pos 6 R))⟩
  rw [le_div_iff₀ (by positivity)]
  calc _ ≤ (X : ℝ) ^ a * (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) * (X * X) := by gcongr
    _ = X ^ (a + 13) * (9 * (L + 1)) ^ a / 2 ^ L := by ring
    _ ≤ 1 := (div_le_one (by positivity)).2 maxInProof

theorem logHeightBound (one : SubringPullCondition_2) (degreeEqPow : SubmoduleCardCondition_2) : IsAlgClosedMvPolynomialCondition := by
  intro R a n q m f G G' T b M oneLtValuation subIsSymm co
  obtain ⟨p, dp, evalIdentity_4, subringIdentityColIdentity⟩ := one 3 (2 * R)
  obtain ⟨ha, hn, hq⟩ := M.dim
  obtain ⟨X, L, x0, x1, x2Impl, powBoundInProof_2, powBoundInProof_8, valuePos_6⟩ := ackBound b ha
  have r : (65536 : ℝ) ≤ R := by exact_mod_cast b
  have matrixZModIdentity_4 : (R : ℝ) ≤ X := by exact_mod_cast x0
  obtain ⟨Θ, h1, h2, -, h4, h5, h6Impl⟩ := aevalIdentity_4 b hn (N := fun j => T j - 1) (fun j => ⟨(M.aevalIdentity j).1, fun l =>
    (((M.aevalIdentity j).2.1 l).sub_right (.one_right _)).sub_left (.one_left _), fun i k => (norm_sub_le _ _).trans (by
      linarith [(M.aevalIdentity j).2.2 i k, matrixInProof_122 i k])⟩) univ
  simp only [mem_univ, if_true, card_univ, Fintype.card_fin] at h2 h6Impl
  have hT : ∀ j, Θ (Pi.single j 1) = T j := fun j => by simp [h2, matrixInProof_7]
  have hp : ∀ z j, Θ (z + Pi.single j 1) = T j * Θ z := fun z j => by rw [add_comm, h1, hT]
  have tb : ∀ z ∈ U a, (∀ j, |(z j).re| ≤ 5) → ∀ w, (∀ j, ‖w j‖ = ‖z j‖) → Bd (X * Real.exp (2 * mvPolynomialPolynomial_3 z)) (Θ w) := fun z c y w e =>
    (h6Impl w (fun j => (z j).im + 1) fun j => ⟨by linarith [c j], (e j).trans_le ((norm_le_abs_re_add_abs_im _).trans (by
      linarith [y j, (abs_le.2 ⟨by linarith [c j], by linarith⟩ : |(z j).im| ≤ (z j).im + 2)]))⟩).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast x2Impl) (Real.exp_pos _).le)
  have s1 : ∀ z ∈ U a, 1 ≤ Real.exp (2 * mvPolynomialPolynomial_3 z) := fun z c => Real.one_le_exp (by linarith [valueNonneg_421 c])
  have mp : ∀ z ∈ U a, ∀ j, G' (z + Pi.single j 1) * Θ (z + Pi.single j 1) = G' z * Θ z := fun z c j => by
    rw [hp, ← Matrix.mul_assoc, ((M.mapsToIdentity z c).2 j).2]
  have f5 : ∀ {w : V a}, (∀ j, |(w j).re| ≤ 1) → ∀ j, |(w j).re| ≤ 5 := fun y j => (y j).trans (by norm_num)
  have submoduleInProof_8 : ∀ z ∈ U a, Bd (X ^ 4 * MoreCondition R z) (G' z * Θ z) := fun z c => by
    obtain ⟨w, u, e, y, t⟩ := polynomialIdentity (H := fun z => G' z * Θ z) mp c
    rw [← show G' w * Θ w = G' z * Θ z from t, show MoreCondition R z = MoreCondition R w by simp only [MoreCondition, e]]
    refine (Bd.mul (c := R * Real.exp (R * mvPolynomialPolynomial_3 w)) (fun k i => (M.grImpl w u y i k).2) (tb w u (f5 y) w fun _ => rfl) hn (by positivity) (by positivity)).mono ?_
    calc _ = R * R * X * (Real.exp (R * mvPolynomialPolynomial_3 w) * Real.exp (2 * mvPolynomialPolynomial_3 w) * 1) := by ring
      _ ≤ X * X * X * (Real.exp (R * mvPolynomialPolynomial_3 w) * Real.exp (2 * mvPolynomialPolynomial_3 w) * Real.exp (2 * mvPolynomialPolynomial_3 w)) := by gcongr; exact s1 w u
      _ ≤ X * X * X * (X * MoreCondition R w) := mul_le_mul_of_nonneg_left (expLeMul_7 b ha powBoundInProof_2 u) (by positivity)
      _ = _ := by ring
  have gb : ∀ z ∈ U a, (∀ j, |(z j).re| ≤ 5) → Bd (X ^ 6 * MoreCondition R z) (G z) := fun z c v => by
    obtain ⟨w, u, e, y, t⟩ := polynomialIdentity (H := fun z => Θ (-z) * G z) (fun z c j => by
      rw [((M.mapsToIdentity z c).2 j).1, ← Matrix.mul_assoc, ← hT, ← h1, neg_add, neg_add_cancel_right]) c
    have e' : mvPolynomialPolynomial_3 w = mvPolynomialPolynomial_3 z := by simp only [mvPolynomialPolynomial_3, e]
    rw [show G z = Θ z * (Θ (-w) * G w) by rw [show Θ (-w) * G w = Θ (-z) * G z from t, ← Matrix.mul_assoc, ← h1, add_neg_cancel, h5, Matrix.one_mul]]
    refine ((tb z c v z fun _ => rfl).mul ((tb w u (f5 y) (-w) fun _ => norm_neg _).mul (c' := R * Real.exp (R * mvPolynomialPolynomial_3 w)) (fun i k => (M.grImpl w u y i k).1) hn
      (by positivity) (by positivity)) hn (by positivity) (by positivity)).mono ?_
    rw [e']
    calc _ = R * R * R * X ^ 2 * (Real.exp (R * mvPolynomialPolynomial_3 z) * Real.exp (2 * mvPolynomialPolynomial_3 z) * Real.exp (2 * mvPolynomialPolynomial_3 z)) := by ring
      _ ≤ X * X * X * X ^ 2 * (X * MoreCondition R z) := mul_le_mul (by gcongr) (expLeMul_7 b ha powBoundInProof_2 c) (by positivity) (by   positivity)
      _ = _ := by ring
  have xa : ∀ z ∈ U a, AnalyticAt ℂ (fun z => ∏ j, eeImpl z j ^ R) z := (valuationSubringInProof.inlMemInr univ fun j _ => (co j).2.1.pow R).analyticAtGtPolynomial isOpenMatrix_2 oneLtValuation.1
  choose P derivationSubmodule ePImpl using fun (t : Fin q) (k : Fin n) => degreeEqPow a L (fun z => (∏ j, eeImpl z j ^ R) * (G' z * Θ z) t k) (X ^ 4)
    (fun z c => (xa z c).mul (analyticAtGtMul_2 (fun k i => (M.analyticAtGtPolynomial i k).2 z c) (h4 z) t k)) fun z c => ⟨by
      refine le_of_mul_le_mul_right ?_ (valuePos_243 (R := R) (z := z))
      rw [norm_mul, mul_right_comm]
      nth_rw 1 [← prodIdentity_154]
      rw [← norm_mul, prodEqOne_5, norm_one, one_mul]; exact submoduleInProof_8 z c t k, fun j => by simp only [singleIdentity_158, mp z c]⟩
  obtain ⟨B, hB, Bp⟩ : ∃ B : V a → matrixDim q n, (∀ z t k, B z t k = MvPolynomial.eval (eeImpl z) (P t k) * ∏ j, (eeImpl z j)⁻¹ ^ R) ∧
      ∀ z j, B (z + Pi.single j 1) = B z := ⟨fun z => .of fun t k => MvPolynomial.eval (eeImpl z) (P t k) * ∏ j, (eeImpl z j)⁻¹ ^ R, fun _ _ _ => rfl, fun z j => by simp only [singleIdentity_158]⟩
  have pB : ∀ t k, valuationSubringInProof (a * L * R + a * (R * R)) (U a) f (B · t k) := fun t k =>
    ((valuationSubringInProof.aevalEqEval (derivationSubmodule t k) fun j => (co j).2.1).mul ((valuationSubringInProof.inlMemInr univ fun j _ => (co j).2.2.pow R).mono (by simp))).congr fun z _ => hB z t k
  have ga := fun i k => (M.analyticAtGtPolynomial i k).1
  have genIdentity : ∀ k, GeneralPositionImpl f G (a * L * R + a * (R * R)) fun i z => (G z * B z) i k := fun k => ⟨_, fun t => pB t k, fun _ _ _ => Matrix.mul_apply⟩
  have wp : ∀ j, ∀ z ∈ U a, G (z + Pi.single j 1) * B (z + Pi.single j 1) - Θ (z + Pi.single j 1) = T j * (G z * B z - Θ z) := fun j z c => by
    rw [Bp, hp, ((M.mapsToIdentity z c).2 j).1, Matrix.mul_assoc, Matrix.mul_sub]
  have i0 : ∀ k i, IsAlgebraicInlIdentityCondition (2 * R) ∅ (X ^ 7 * ((9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L)) fun z => (G z * B z) i k - Θ z i k := fun k i => by
    refine ⟨fun z c => ((genIdentity k).analyticAtGtPolynomial ga oneLtValuation i z c).sub (h4 z i k), fun j _ z c ξ x => (fwdDiffEqUpdate (W := fun z => G z * B z - Θ z) (wp j) c i k 3 x).trans
      (by rw [(M.aevalIdentity j).1, zero_mul]; rfl), fun z c => ?_, fun j x => absurd x (notMem_empty j)⟩
    have u := zMembership_14 c
    have y := valuePos_243 (R := R) (z := z)
    have := (gb z u fun j => (c j).1.2).mul (M' := B z - G' z * Θ z) (c' := (9 * (L + 1)) ^ a * X ^ 4 / 2 ^ L * MoreCondition R z) (fun t k => by
      rw [Matrix.sub_apply, hB]; exact prodLeMul_3 (ePImpl t k z fun j => (c j).1.1)) hq (by positivity) (by positivity) i k
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, (M.mapsToIdentity z u).1, Matrix.one_mul] at this
    refine this.trans ((mul_le_mul_of_nonneg_right matrixZModIdentity_4 (by positivity)).trans_eq ?_)
    rw [finsuppEqSum]; ring
  choose v inrLeValuation lieLeNorm using fun k => rangeEqIdeal ga oneLtValuation subIsSymm (κ := iteratedTower 3 (3 + 2 * R + 9)) (fun g B y1Impl y2 hRLeY => subringIdentityColIdentity g B y1Impl y2 fun z x y => hRLeY z x (y.trans (by norm_num)))
    dp evalIdentity_4 (fun j => (co j).1) (genIdentity k) (natDegreeEqEval h1 h2 k) (i0 k) univ
  choose A pAImpl eA using inrLeValuation
  rw [card_univ, Fintype.card_fin] at pAImpl lieLeNorm
  refine ⟨fun z => .of fun t k => A k t z, fun t k => (pAImpl k t).mono valuePos_6, fun z c i k => ?_⟩
  obtain ⟨k1Impl, k2Impl⟩ := ((lieLeNorm k i).congr (e' := fun z => (G z * (Matrix.of fun t k => A k t z) : PrimrecConstCondition n) i k - (1 : PrimrecConstCondition n) i k) fun z c => by
    simp only [piecewise_univ, h5, eA k i z c, Matrix.mul_apply, Matrix.of_apply]).fin c
  obtain ⟨w, w'⟩ := small (R := R) i.pos (hn.trans x0) (le_trans (by norm_num) (le_trans b x0)) x1 powBoundInProof_8
  refine ⟨k1Impl.trans w, fun j => le_trans (le_of_eq ?_) ((k2Impl j).trans (mul_le_mul_of_nonneg_right (w.trans w') (Real.exp_pos _).le))⟩
  rw [arithmeticInProof_15, fderiv_sub_const]

end PureShimuraBounds.PolydiscPointCounting.MvPolynomialCardCondition_2
