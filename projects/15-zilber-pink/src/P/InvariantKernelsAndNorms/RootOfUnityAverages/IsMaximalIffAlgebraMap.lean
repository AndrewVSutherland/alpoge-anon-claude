import P.InvariantKernelsAndNorms.RootOfUnityAverages.PosSemidefPosDef
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MulEqDiagonal
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MapSmulEqMulMapAddLeAdd
import P.InvariantKernelsAndNorms.RootOfUnityAverages.RedMap

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.submoduleInProof_47.LeLogOneAddOfNonnegMapSmulEqMulTheory
open Matrix Complex Metric PureShimura PureShimura.L PureShimura.InvariantKernel PureShimura.SupportMonomialDegCondition
variable {n j : ℕ} {L : LieLattice n} {x y b : MatrixMvPolynomialCondition n ℝ} {N : Seminorm ℝ (MatrixMvPolynomialCondition n ℝ)} (m : matrixInProof_2 L y N) (h : y ∈ pts L)
include m h
theorem toNNRealInProof (k : b ∈ fromBlocksIdentity L y) {r : ℝ} (l : N (primrecGtUnpair_2 L y b - y) ≤ r) (l' : N b ≤ r) {u : MatrixMvPolynomialCondition n ℝ} (o : N u ≤ 1) :
    N ((matrixInProof_21 L y * matrixInProof_21 L (primrecGtUnpair_2 L y b)) *ᵥ u - u + (4 : ℝ) • ad L ℝ b *ᵥ u) ≤ 6 * r ^ 2 := by
  have oneLtValuation : ∀ w, N (matrixInProof_21 L y *ᵥ w) ≤ N w := fun w => absLeOfSqLeSqPts (by rw [m.sq, m.sq, idealIdentity_4, idealIdentity_4, sumIffAeval h, traceIdentityTraceMulCommEq])
  have e := eq_add_of_sub_eq (subIdentity_50 k)
  obtain ⟨d, hd⟩ : ∃ d, primrecGtUnpair_2 L y b = y + d := ⟨primrecGtUnpair_2 L y b - y, by simp⟩
  rw [hd, add_sub_cancel_left] at e l
  have tendstoGtAtTop := (apply_nonneg N d).trans l
  have e0 : N (ad L ℝ b *ᵥ d) ≤ r ^ 2 := (m.colIdentity b d).trans ((mul_le_mul l' l (apply_nonneg N d) tendstoGtAtTop).trans_eq (sq r).symm)
  generalize ad L ℝ b *ᵥ d = f at e e0
  have h0 : ∀ w, ad L ℝ d *ᵥ w = (2 : ℝ) • (ad L ℝ b *ᵥ ad L ℝ y *ᵥ w - ad L ℝ y *ᵥ ad L ℝ b *ᵥ w) + ad L ℝ f *ᵥ w := fun w => by
    simp only [e, addIdentity_2, matrixMapSmulEq, mulIdentity_3, add_mulVec, smul_mulVec, sub_mulVec, mulVec_mulVec]
  have h1 := congrArg (ad L ℝ y *ᵥ ·) (h0 u)
  have h2 := h0 (ad L ℝ y *ᵥ u)
  have analyticAtGtPolynomial := congrArg (· *ᵥ u) (k.1.normLeSingle h)
  have e1 : matrixInProof_21 L (y + d) *ᵥ u = matrixInProof_21 L y *ᵥ u - (4 : ℝ) • matrixInProof_21 L y *ᵥ ad L ℝ b *ᵥ u +
      (2 : ℝ) • (ad L ℝ y *ᵥ ad L ℝ f *ᵥ u + ad L ℝ f *ᵥ ad L ℝ y *ᵥ u + ad L ℝ d *ᵥ ad L ℝ d *ᵥ u) := by
    simp only [matrixInProof_21, addIdentity_2, pow_two, add_mulVec, one_mulVec, smul_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_smul,
      mulVec_sub] at analyticAtGtPolynomial h1 ⊢
    linear_combination (norm := module) (2 : ℝ) • h1 + (2 : ℝ) • h2 + (2 : ℝ) • analyticAtGtPolynomial
  rw [hd, ← mulVec_mulVec, e1, mulVec_add, mulVec_sub, mulVec_smul, sumIffAeval h, sumIffAeval h, show ∀ a b c : MatrixMvPolynomialCondition n ℝ, a - b + c - a + b = c from
    fun a b c => by abel]
  refine (oneLtValuation _).trans ?_
  have p : ∀ {v w : MatrixMvPolynomialCondition n ℝ} {s t : ℝ}, N v ≤ s → N w ≤ t → N (ad L ℝ v *ᵥ w) ≤ s * t := fun a c =>
    (m.colIdentity _ _).trans (mul_le_mul a c (apply_nonneg _ _) ((apply_nonneg _ _).trans a))
  rw [map_smul_eq_mul, Real.norm_two]
  linarith [(map_add_le_add N _ _).trans (add_le_add ((map_add_le_add N _ _).trans (add_le_add ((m.J _).trans (p e0 o))
    (p e0 ((m.J u).trans o)))) (p l (p l o)))]
theorem pullPosSemidef (hx : x ∈ pts L) (l : N (x - y) ≤ 1) : ((16 : ℝ) • matrixInProof_17 L y - matrixInProof_17 L x).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (((matrixPosDef h).smul (by norm_num : (0 : ℝ) < 16)).1.sub (matrixPosDef hx).1) fun z => by
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg, star_trivial, ← m.sq]
    exact (m.aevalIdentity_5 x z).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (by linarith : _ ≤ (2 : ℝ)) 4).trans
      (by norm_num)) (sq_nonneg _))
theorem matrixBound_229 (algebraMapIffMul : MatrixPosDefCondition_12) (hx : x ∈ pts L) (l : N (x - y) ≤ 1) {B : Matrix (Fin n) (Fin j) ℝ} (r : B.rank = j) {δ : ℝ} {u : MatrixMvPolynomialCondition j ℝ}
    (o : N (B *ᵥ u) ≤ 1) (d0 : 0 ≤ δ) (k : ∀ z, 16 ^ 2 * δ ≤ N ((matrixInProof_21 L y * matrixInProof_21 L x) *ᵥ B *ᵥ u - B *ᵥ z) ^ 2) :
    (1 + δ) * valuationLtOne (matrixInProof_17 L y) B ^ 2 ≤ valuationLtOne (matrixInProof_17 L x) B * valuationLtOne (matrixInProof_17 L (matrixInProof_21 L y *ᵥ x)) B := by
  have i : (matrixInProof_21 L y * matrixInProof_21 L x)⁻¹ = matrixInProof_21 L x * matrixInProof_21 L y := inv_eq_right_inv (by
    rw [mul_assoc, ← mul_assoc (matrixInProof_21 L x), matrixEqOne_6 hx.1, one_mul, matrixEqOne_6 h.1])
  have a : matrixInProof_17 L y * (matrixInProof_21 L y * matrixInProof_21 L x) = matrixInProof_17 L x := by rw [matrixInProof_17, matrixInProof_17, neg_mul, mul_assoc, ← mul_assoc (matrixInProof_21 L y), matrixEqOne_6 h.1, one_mul]
  have a' : matrixInProof_17 L y * (matrixInProof_21 L x * matrixInProof_21 L y) = matrixInProof_17 L (matrixInProof_21 L y *ᵥ x) := by
    rw [matrixInProof_17, matrixInProof_17, (matrixInProof_71 h.1).matrixInProof_21 (matrixEqOne_6 h.1), neg_mul, mul_assoc, mul_assoc]
  have := algebraMapIffMul n j (matrixInProof_17 L y) (matrixInProof_21 L y * matrixInProof_21 L x) B 16 δ u (matrixPosDef h) (a ▸ matrixPosDef hx) r (by norm_num) (a ▸ pullPosSemidef m h hx l)
    ((m.sq _).ge.trans (pow_le_one₀ (apply_nonneg _ _) o)) d0 fun z => (k z).trans_eq (m.sq _)
  rwa [i, a, a'] at this
omit m h
theorem factorialBound {R : ℝ} (l : 8192 ≤ R) : R ^ 100 ≤ X 2 R := by
  have a := Real.quadratic_le_exp_of_nonneg (x := R) (by linarith)
  refine (pow_le_pow_left₀ (by linarith) (by nlinarith : R ≤ Real.exp R) 100).trans ?_
  rw [← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by push_cast; nlinarith)

theorem isMaximalIffAlgebraMap : IsFieldAdjoinCondition_2 := fun _ algebraMapIffMul D t P R c d β χ notBallCountable hI id ir matrixInProof_11 inrGt ch => by
  have h := D.mem
  obtain ⟨N, m⟩ := existsMatrix_4 h
  have e : ∀ v, instValuationSubringMax D D.y₀ v = N v ^ 2 := fun v => (m.sq v).symm
  have AlgebraicNumbersProjCondition_2 : (8192 : ℝ) ≤ R := by exact_mod_cast notBallCountable.1
  replace matrixInProof_11 : (c : ℝ) ≤ R := Nat.cast_le.2 matrixInProof_11
  replace inrGt : (d : ℝ) ≤ R := Nat.cast_le.2 inrGt
  have nR : (D.n : ℝ) ≤ R := Nat.cast_le.2 notBallCountable.2.1
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  generalize (R : ℝ) = ϱ at ir AlgebraicNumbersProjCondition_2 matrixInProof_11 inrGt nR
  have factorialBoundIdentity := factorialBound AlgebraicNumbersProjCondition_2
  obtain ⟨r, tendstoGtAtTop, hr⟩ : ∃ r : ℝ, 0 < r ∧ ϱ ^ 3 * r = 1 := ⟨(ϱ ^ 3)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  have r1 : 8192 * (ϱ * (ϱ * r)) ≤ 1 := by nlinarith [mul_pos (show 0 < ϱ * ϱ by positivity) tendstoGtAtTop]
  have r2 : 8192 * (ϱ * r) ≤ ϱ * (ϱ * r) := mul_le_mul_of_nonneg_right AlgebraicNumbersProjCondition_2 (by positivity)
  have addBound : 8192 * r ≤ ϱ * r := mul_le_mul_of_nonneg_right AlgebraicNumbersProjCondition_2 tendstoGtAtTop.le
  have residueEqZero : ∀ i, r ^ i ≤ 1 := fun i => pow_le_one₀ tendstoGtAtTop.le (by linarith)
  let ρ : (Fin d → ℂ) →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℝ := reLm.compLeft _ ∘ₗ β.toLinearMap.restrictScalars ℝ
  have hb : ∀ a ∈ ball 0 1, ρ a ∈ fromBlocksIdentity D.L D.y₀ ∧ χ a = primrecGtUnpair_2 D.L D.y₀ (ρ a) ∧ N (χ a - D.y₀) ≤ ‖a‖ ∧ ‖a‖ ≤ ϱ * N (ρ a) := fun a o => by
    obtain ⟨b, k, f⟩ := (isClosedIdentity h).1.le (ch.pt a o).1.1
    have t := (ch.pt a o).2.1
    rw [← f, lieIdentity h k] at t
    obtain rfl : ρ a = b := (congrArg (fun v i => re (v i)) t.symm).trans (lieEqB _ b)
    obtain ⟨u, w⟩ := (ch.pt 0 (mem_ball_self one_pos)).2.2 a o
    rw [ch.gEqInl.1, derivLogDeriv, e, zero_sub, norm_neg] at u w
    have w' := absLeOfSqLeSqPts w
    refine ⟨k, f.symm, w', absLeOfSqLeSqPts (u.trans ?_)⟩
    have a1 := map_add_le_add N ((2 : ℝ) • ad D.L ℝ (ρ a) *ᵥ D.y₀) (ad D.L ℝ (ρ a) *ᵥ (primrecGtUnpair_2 D.L D.y₀ (ρ a) - D.y₀))
    rw [← eq_add_of_sub_eq (subIdentity_50 k), map_smul_eq_mul, Real.norm_two, (m.pp _ k.1).1, f] at a1
    have a2 := (m.colIdentity (ρ a) _).trans (mul_le_of_le_one_right (apply_nonneg _ _) (w'.trans (mem_ball_zero_iff.1 o).le))
    have a3 := mul_le_mul matrixInProof_11 (pow_le_pow_left₀ (apply_nonneg _ _) (show N (χ a - D.y₀) ≤ 3 * N (ρ a) by linarith) 2) (sq_nonneg _)
      (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ ϱ * (ϱ - 9) by nlinarith) (sq_nonneg (N (ρ a)))]
  have hn : ∀ a, ‖a‖ ≤ ϱ * N (ρ a) := fun a => by
    rcases (norm_nonneg a).eq_or_lt with z | z
    · rw [← z]; positivity
    have i : 0 < (2 * ‖a‖)⁻¹ := by positivity
    have := (hb ((2 * ‖a‖)⁻¹ • a) (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg i.le, inv_mul_lt_iff₀ (by positivity)]; linarith)).2.2.2
    rw [map_smul, map_smul_eq_mul, norm_smul, Real.norm_of_nonneg i.le, mul_left_comm] at this
    exact le_of_mul_le_mul_left this i
  have q0 : 0 < 2 * (4 * (d : ℝ) + 1) := by positivity
  have q1Impl : 1 ≤ 2 * (4 * (d : ℝ) + 1) := by linarith
  have q2Impl : (r ^ 6) ^ 4 / (2 * (4 * d + 1)) ^ 2 ≤ (r ^ 6) ^ 3 / (2 * (4 * d + 1)) :=
    div_le_div₀ (by positivity) (pow_le_pow_of_le_one (by positivity) (residueEqZero 6) (by norm_num)) q0 (by nlinarith)
  have q3Impl : (r ^ 6) ^ 3 / (2 * (4 * d + 1)) ≤ 1 := (div_le_one q0).2 ((pow_le_one₀ (by positivity) (residueEqZero 6)).trans q1Impl)
  have q4Impl : 1 ≤ X 2 ϱ * ((r ^ 6) ^ 4 / (2 * (4 * d + 1)) ^ 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right factorialBoundIdentity (by positivity))
    rw [← mul_div_assoc, one_le_div (by positivity), show ϱ ^ 100 * (r ^ 6) ^ 4 = (ϱ ^ 14) ^ 2 * (ϱ ^ 3 * r) ^ 24 by ring, hr, one_pow,
      mul_one]
    exact pow_le_pow_left₀ q0.le (le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 14))) 2
  refine ⟨r, _, _, tendstoGtAtTop, by linarith, q4Impl.trans (mul_le_mul_of_nonneg_left q2Impl (le_trans (by positivity) factorialBoundIdentity)), q3Impl, q4Impl, q2Impl.trans q3Impl,
    fun ζ hζ j B rk iso ⟨A, hA⟩ ne => ?_⟩
  have nm : ∀ (i : Fin d) (k : ℕ), ‖(Pi.single i (I ^ k * ζ) : Fin d → ℂ)‖ = r := fun i k => by
    rw [Pi.norm_single, norm_mul, norm_pow, norm_I, hζ, one_pow, one_mul]
  have ms : ∀ (i : Fin d) (k : ℕ), Pi.single i (I ^ k * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun i k => by
    rw [mem_ball_zero_iff, nm]; linarith
  have pxImpl := fun a o => yMemPts (ch.pt a o).1.1
  have g0Impl : 0 < valuationLtOne (matrixInProof_17 D.L D.y₀) B := (E.posDefInProof_7 (matrixPosDef h) rk).det_pos
  have gp : ∀ a ∈ ball 0 1, 0 < valuationLtOne (matrixInProof_17 D.L (χ a)) B / valuationLtOne (matrixInProof_17 D.L D.y₀) B := fun a o =>
    div_pos (E.posDefInProof_7 (matrixPosDef (pxImpl a o)) rk).det_pos g0Impl
  have l1 : ∀ a ∈ ball 0 1, N (χ a - D.y₀) ≤ 1 := fun a o => (hb a o).2.2.1.trans (mem_ball_zero_iff.1 o).le
  have valuationSubringInProof_2 : ∀ a ∈ ball (0 : Fin d → ℂ) 1, -a ∈ ball 0 1 := fun a o => by simpa using o
  let ℓ := fun a => Real.log (valuationLtOne (matrixInProof_17 D.L (χ a)) B / valuationLtOne (matrixInProof_17 D.L D.y₀) B)
  have pr : ∀ a ∈ ball 0 1, ∀ (δ : ℝ) u, N (B *ᵥ u) ≤ 1 → 0 ≤ δ →
      (∀ z, 16 ^ 2 * δ ≤ N ((matrixInProof_21 D.L D.y₀ * matrixInProof_21 D.L (χ a)) *ᵥ B *ᵥ u - B *ᵥ z) ^ 2) → Real.log (1 + δ) ≤ ℓ a + ℓ (-a) :=
    fun a o δ u u1 δ0 k => by
      rw [show ℓ a + ℓ (-a) = _ from (Real.log_mul (gp a o).ne' (gp _ (valuationSubringInProof_2 a o)).ne').symm, div_mul_div_comm, ← sq, ch.topInProof a o]
      exact Real.log_le_log (by linarith) ((le_div_iff₀ (by positivity)).2 (matrixBound_229 m h algebraMapIffMul (pxImpl a o) (l1 a o) rk u1 δ0 k))
  have p0 : ∀ a ∈ ball 0 1, 0 ≤ ℓ a + ℓ (-a) := fun a o => by simpa using pr a o 0 0 (by simp) le_rfl fun z => by simp
  have up : ∀ a ∈ ball 0 1, ℓ a ≤ 16 * ϱ := fun a o => by
    refine (Real.log_le_log (gp a o) ((div_le_iff₀ g0Impl).2 (powBoundInProof_815 (matrixPosDef (pxImpl a o)) (pullPosSemidef m h (pxImpl a o) (l1 a o)) B (injectiveMulVec_4 B rk)))).trans ?_
    rw [Real.log_pow, mul_comm]
    exact mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 by norm_num)])
      ((Nat.cast_le.2 (rk.ge.trans (rank_le_height B))).trans nR) (by positivity) (by norm_num)
  have s2 : ∀ p : Fin d × Fin 4, r ^ 6 * |ℓ (Pi.single p.1 (I ^ p.2.1 * ζ))| ≤ 1 := fun p => by
    have a := ms p.1 p.2
    have : r ^ 6 ≤ r := by rw [pow_succ]; exact mul_le_of_le_one_left tendstoGtAtTop.le (residueEqZero 5)
    linarith [mul_le_mul this (abs_le.2 ⟨by linarith [p0 _ a, up _ (valuationSubringInProof_2 _ a)], up _ a⟩) (abs_nonneg _) tendstoGtAtTop.le]
  have s1 : r ^ 6 ≤ ∑ p : Fin d × Fin 4, ℓ (Pi.single p.1 (I ^ p.2.1 * ζ)) := not_lt.1 fun lt => by
    have e2 : ∀ (i : Fin d) (k : ℕ), (Pi.single i (I ^ (k + 2) * ζ) : Fin d → ℂ) = -Pi.single i (I ^ k * ζ) := fun i k => by
      rw [← Pi.single_neg, pow_add, I_sq, mul_neg_one, neg_mul]
    have smImpl : ∑ i, (ℓ (Pi.single i (I ^ 0 * ζ)) + ℓ (-Pi.single i (I ^ 0 * ζ)) + (ℓ (Pi.single i (I ^ 1 * ζ)) +
        ℓ (-Pi.single i (I ^ 1 * ζ)))) < r ^ 6 := lt_of_eq_of_lt (by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => by rw [Fin.sum_univ_four, ← e2, ← e2, add_add_add_comm, ← add_assoc]; rfl) lt
    obtain ⟨v, mv, f, v1, _, ⟨w, rfl⟩, x1, signIdentity⟩ := ir (LinearMap.range (P * B).mulVecLin)
      (fun z => ne (mulVec_injective (funext fun u => (z.le ⟨u, rfl⟩).trans (zero_mulVec u).symm))) (by
        rintro _ ⟨u, rfl⟩
        rw [mulVecLin_apply]
        exact ⟨by rw [mulVec_mulVec, ← Matrix.mul_assoc, id.2.1], by rw [hA, ← mulVec_mulVec, mulIdentity_442, iso, zero_mulVec, dotProduct_zero]⟩)
    have finrankEqSubmodule : P *ᵥ (P * B) *ᵥ w = (P * B) *ᵥ w := by rw [mulVec_mulVec, ← Matrix.mul_assoc, id.2.1]
    replace signIdentity := fun z => signIdentity _ ⟨z, rfl⟩
    simp only [mulVecLin_apply] at x1 signIdentity
    obtain ⟨u, hu⟩ : ∃ u, (P * B) *ᵥ w = B *ᵥ u := ⟨A *ᵥ w, by rw [hA, mulVec_mulVec]⟩
    rw [hu] at x1 signIdentity finrankEqSubmodule
    rw [e] at x1 v1
    replace x1 : N (B *ᵥ u) ≤ 1 := absLeOfSqLeSqPts (x1.trans_eq (one_pow 2).symm)
    replace v1 : N v ≤ 1 := absLeOfSqLeSqPts (v1.trans_eq (one_pow 2).symm)
    let subringInProof_13 := fun a (ε : ℝ) => ∃ z, N (ad D.L ℝ (ρ a) *ᵥ B *ᵥ u - B *ᵥ z) ≤ ε
    have addLePow_6 : ∀ a a' ε ε', subringInProof_13 a ε → subringInProof_13 a' ε' → subringInProof_13 (a + a') (ε + ε') := fun a a' ε ε' ⟨z, k⟩ ⟨z', k'⟩ => ⟨z + z', by
      rw [map_add, addIdentity_2, add_mulVec, mulVec_add, add_sub_add_comm]
      exact (map_add_le_add N _ _).trans (add_le_add k k')⟩
    have one : ∀ i k (s : ℝ), |s| * r ≤ ϱ → ℓ (Pi.single i (I ^ k * ζ)) + ℓ (-Pi.single i (I ^ k * ζ)) < r ^ 6 →
        subringInProof_13 (s • Pi.single i (I ^ k * ζ)) (2 * (ϱ * r)) := fun i k s hs lo => by
      obtain ⟨k1Impl, k2Impl, k3, -⟩ := hb _ (ms i k)
      have logLeNatAbs : r ^ 6 ≤ Real.log (1 + r ^ 5) := le_trans (by
        rw [le_div_iff₀ (by positivity), pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left (show r * (r ^ 5 + 2) ≤ 2 by nlinarith [residueEqZero 5]) (pow_pos tendstoGtAtTop 5).le])
        (Real.le_log_one_add_of_nonneg (pow_pos tendstoGtAtTop 5).le)
      obtain ⟨z, hz⟩ := not_forall.1 (mt (pr _ (ms i k) _ u x1 (pow_pos tendstoGtAtTop 5).le) (lo.trans_le logLeNatAbs).not_ge)
      replace hz := absLeOfSqLeSqPts (b := r ^ 2) ((not_le.1 hz).le.trans (by nlinarith [pow_pos tendstoGtAtTop 4]))
      rw [nm, k2Impl] at k3
      have a := toNNRealInProof m h k1Impl k3 ((m.valuationLePow h k1Impl).2.trans k3) x1
      rw [k2Impl] at hz
      have a' := (map_sub_le_add N _ _).trans (add_le_add a hz)
      refine ⟨(s / 4) • (u - z), le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left a' (show 0 ≤ |s| / 4 by positivity)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right hs tendstoGtAtTop.le]))⟩
      rw [show |s| / 4 = ‖s / 4‖ by simp, ← map_smul_eq_mul, map_smul, matrixMapSmulEq, smul_mulVec, mulVec_smul, mulVec_sub]
      congr 1
      module
    obtain ⟨a, singleIdentity⟩ := (ch.mulMemLinearMap (Lie.xiImpl D.L D.y₀ v)).2 ⟨wIdentity_4 (lieIdentity_2 ((iffMulVecLinApplyMulVecNeg h).1 mv)), by
      rw [Lie.xiImpl, mulVec_add, mulVec_smul, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal, f, Lie.colIdentity, MvPolynomialIsHomogeneousCondition.colIdentity hI.1.1.2, f, hI.2.2.1]⟩
    obtain rfl : ρ a = v := (congrArg (fun v i => re (v i)) singleIdentity).trans (lieEqB _ v)
    have al : ∀ s : Finset (Fin d), subringInProof_13 (∑ i ∈ s, Pi.single i (a i)) (∑ i ∈ s, (2 * (ϱ * r) + 2 * (ϱ * r))) := fun s => by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp [valueEqZero]⟩
      | insert i s k ih =>
        rw [Finset.sum_insert k, Finset.sum_insert k]
        refine addLePow_6 _ _ _ _ ?_ ih
        have s := (Finset.single_le_sum (fun i _ => add_nonneg (p0 _ (ms i 0)) (p0 _ (ms i 1))) (Finset.mem_univ i)).trans_lt smImpl
        have z0 : ζ ≠ 0 := norm_ne_zero_iff.1 (hζ.trans_ne tendstoGtAtTop.ne')
        have b : ‖a i / ζ‖ * r ≤ ϱ := by
          rw [norm_div, hζ, div_mul_cancel₀ _ tendstoGtAtTop.ne']
          exact (norm_le_pi_norm a i).trans ((hn a).trans (mul_le_of_le_one_right (by linarith) v1))
        rw [show a i = (a i / ζ).re • (I ^ 0 * ζ) + (a i / ζ).im • (I ^ 1 * ζ) by
          rw [real_smul, real_smul, pow_zero, pow_one, one_mul, ← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ z0],
          Pi.single_add, Pi.single_smul', Pi.single_smul']
        exact addLePow_6 _ _ _ _ (one i 0 _ ((mul_le_mul_of_nonneg_right (abs_re_le_norm _) tendstoGtAtTop.le).trans b) (by linarith [p0 _ (ms i 1)]))
          (one i 1 _ ((mul_le_mul_of_nonneg_right (abs_im_le_norm _) tendstoGtAtTop.le).trans b) (by linarith [p0 _ (ms i 0)]))
    obtain ⟨z, hz⟩ := al Finset.univ
    rw [Finset.univ_sum_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hz
    have k := FixedLocusForms.CentralizerPairTheory.subalgebraMatrixTraceIdentityLe hI.2.2.2 (fun x => (id.2.2 x).symm) id.2.1 (ad D.L ℝ (ρ a) *ᵥ B *ᵥ u - B *ᵥ z)
    rw [mulVec_sub, mulVec_mulVec _ P, id.2.2, ← mulVec_mulVec, finrankEqSubmodule, mulVec_mulVec z] at k
    have k' := (signIdentity z).trans (mul_le_mul_of_nonneg_left (k.trans ((e _).trans_le (pow_le_pow_left₀ (apply_nonneg _ _)
      (hz.trans (mul_le_mul_of_nonneg_right inrGt (by positivity))) 2))) (by linarith))
    have : ϱ * (ϱ * (2 * (ϱ * r) + 2 * (ϱ * r))) ^ 2 = 16 * (ϱ * (ϱ * r)) * (ϱ ^ 3 * r) := by ring
    rw [this, hr] at k'
    linarith
  refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at s1; linarith [pow_pos tendstoGtAtTop 6]), le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
    (E.ackBound (pow_pos tendstoGtAtTop 6) (residueEqZero 6) (by simp [mul_comm]) s1 s2) (Real.rpow_nonneg g0Impl.le _))⟩
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have u := gp _ (ms p.1 p.2)
  exact (congrArg (· ^ _) (div_mul_cancel₀ _ g0Impl.ne').symm).trans ((Real.mul_rpow u.le g0Impl.le).trans
    (congrArg (· * _) (Real.rpow_def_of_pos u _)))

end PureShimuraBounds.submoduleInProof_47.LeLogOneAddOfNonnegMapSmulEqMulTheory
