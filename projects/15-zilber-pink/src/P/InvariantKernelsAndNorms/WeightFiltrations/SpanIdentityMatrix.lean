import P.InvariantKernelsAndNorms.RootOfUnityAverages.ReprMulVecMulVec

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix PureShimura.L
open W (matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut submoduleResidueField submoduleAddSubmonoid IsStarProjectionCondition)
open N.A (matrixInProof_56 AddSubgroupIsOpenDifferentiableOn dualNumber Dual submoduleInProof_29 TotalDegreeCondition grImpl bBound submoduleLeP antitoneSubmodule submoduleMembership_8 matrixIdentity_39)
open N.endInProof (mvPolynomialIff matrixGtEval inlInProof DifferentiableAtMatrixCondition idealIdentity_4 detNeSingle)
open scoped N.endInProof
variable {D : Dt} {T C : ℕ} {x y h : MatrixMvPolynomialCondition D.n ℝ} {t : FlipCondition D.n ℚ}

theorem matrixEqH (c : 3 ≤ C) (s : subringMvPolynomial D T C y x h) (a : N.IsUnitCondition D (matrixInProof_6 t)) (d : DenMatrixCondition T t) (e : matrixInProof_6 t *ᵥ y = y) : matrixInProof_6 t *ᵥ h = h := by
  obtain ⟨q, q0, q1Impl, d⟩ := d
  obtain ⟨P, b, ψ, S, B, rfl⟩ := elimEqInl s
  have S' := valuationStrictBound S B.1 (lie_self h)
  refine S'.aevalEqU (t := (matrixInProof_6 t).mulVecLin) (vIdentity_43 a) (colIdentityVecMulTransposeEq a) (fun v => (mulVecAddMulVecSmulEq a _ v).symm.trans (congrArg (matrixGtEval D · _) e))
    fun i j l => by_contra fun z => ?_
  have k1Impl := (sq1Impl (mIdentity (elimMemLaurentSeries (P := P) j) (matrixMemLaurentSeries d (elimMemLaurentSeries (P := P) i))) (by
    rw [map_smul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 q0.ne') z)).trans (S'.C.matrixInProof_58 _ _)
  have k2Impl := idealIdentityMulVecMulVecEq a (inlInProof D h x) (elimInProof_5 P i) (elimInProof_5 P i)
  have k3 := fun i => (inlLeExp S (some i) (submoduleMembership_8 i)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))
  obtain ⟨k, e1, e2⟩ := S.zMemSubmodule (some i)
  have k4 := S.completionIdentity (some j) k (by omega)
  have t2 := B.2.1
  have c' : (3 : ℝ) ≤ C := by exact_mod_cast c
  have q' : (q : ℝ) ≤ T := by exact_mod_cast q1Impl
  have k5 : Real.exp (-ψ (b (some j))) * Real.exp (-ψ (b (some i))) * T ^ 3 ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_log (show (0 : ℝ) < T ^ 3 by positivity), ← Real.exp_add, Real.exp_le_one_iff, Real.log_pow]
    push_cast
    nlinarith [Real.log_natCast_nonneg T]
  rw [e] at k2Impl
  rw [matrixIdentity_39, k2Impl] at k1Impl
  replace k1Impl := k1Impl.trans (mul_le_mul (k3 j) (mul_le_mul (pow_le_pow_left₀ q.cast_nonneg q' 2) (k3 i) (S'.C.valueNonneg_12 _)
    (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (S'.C.valueNonneg_12 _)) (by positivity))
  have k6 := ((mul_le_mul_of_nonneg_right k1Impl (sq_nonneg (T : ℝ))).trans_eq (by ring)).trans
    (pow_le_pow_left₀ (by positivity) k5 2)
  nlinarith

theorem oneLeInvMul : MatrixConditionMatrixCondition_2 := fun _ => ⟨3, by norm_num, fun _ _ _ _ _ _ _ _ c s a => matrixEqH c s a.1⟩

theorem pNeNatDegree_2 (h x : MatrixMvPolynomialCondition D.n ℝ) : inlInProof D (-h) (inlInProof D h x) = x := by simpa only [neg_neg] using (denProdPos D).inv (-h) x

theorem inlIdentity_25 {g : FlipCondition D.n ℝ} (a : N.IsUnitCondition D g) (e : g *ᵥ h = h) (k : g *ᵥ y = y) : g *ᵥ inlInProof D h y = inlInProof D h y :=
  (denProdPos D).subgroupInProof_5 h (LinearMap.eqLocus g.mulVecLin LinearMap.id)
    (fun v (m : g *ᵥ v = v) => show g *ᵥ ⁅h, v⁆ = ⁅h, v⁆ by rw [colIdentityVecMulTransposeEq a, e, m]) y k

theorem impCastLe (s : subringMvPolynomial D T C y x h) {Z : ℕ} (k : SecNilIsNilpotentSecData D Z y) (v : MatrixMvPolynomialCondition D.n ℝ) : 𝐐[D, x] v v ≤ (Z + 1) * T * 𝐐[D, y] v v := by
  obtain ⟨P, b, ψ, S, B, rfl⟩ := elimEqInl s
  have t2 := B.2.1
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  refine canonicalHeights_10 S B.1 (fun i => ?_) v
  rcases i with _ | i
  · rw [S.z.1, S.z.2.1, Real.exp_zero]
    nlinarith
  have k1Impl := (canonicalHeights_27 k (elimMemLaurentSeries i) ((elimInProof_5 P).ne_zero i)).trans (mul_le_mul_of_nonneg_left
    ((inlLeExp S (some i) (submoduleMembership_8 i)).trans (mul_le_mul_of_nonneg_left (B.2.2 i) (sq_nonneg _))) z)
  rw [Real.exp_neg, inv_pow, mul_left_comm, one_le_inv_mul₀ (by positivity)] at k1Impl
  linarith

theorem addBoundMinpolyIdentity_2 (u : CardMatrixConditionCondition) : SubsemiringDepMatrixCondition := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 3 n
  refine ⟨1 + c + n + 1 + 1, fun D X l s d B t y a ⟨q, q0, q1Impl, totalDegreeIffEval⟩ m => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + B) l s (d.trans (by exact_mod_cast Nat.le_add_right X B)) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := (subringMatrix_3 a).1
  have e := matrixEqH le_rfl S r ⟨q, q0, by omega, totalDegreeIffEval⟩ m.2
  obtain ⟨P, b, ψ, -, K, eyImpl⟩ := elimEqInl S
  refine ⟨x, ⟨K.1, ?_⟩, K.maximalIdealIdentity (by exact_mod_cast t2.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun Z k => ?_⟩
  · have := inlIdentity_25 (h := -h) r (by rw [mulVec_neg, e]) m.2
    rwa [eyImpl, pNeNatDegree_2] at this
  have p : (0 : ℝ) ≤ X + B := by positivity
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have Y : (2 : ℝ) ≤ X + B + Z + 2 := by linarith
  have t3Impl : (T : ℝ) ≤ (X + B + Z + 2) ^ c := by exact_mod_cast t2.trans (Nat.pow_le_pow_left (by omega) c)
  have k1Impl := (impCastLe S k y).trans (forallFinTwoSignIdentityMap Y (forallFinTwoSignIdentityMap Y (i := 1) (by rw [pow_one]; linarith) t3Impl T.cast_nonneg)
    ((negMulNegMulAssocLe (yMemPts m.1)).trans (powBoundInProof_40 l Y)) ((addBound_2 m.1).valueNonneg_12 _))
  have k2Impl := linearMapAddApply Y k1Impl (((negMulNegMulAssocLe (yMemPts K.1)).trans (powBoundInProof_40 l Y)).trans (idealBound Y (by omega)))
  rw [derivLogDeriv, matrixIdentity_37]
  linarith [linearMapAddApply Y k2Impl k2Impl, (addBound_2 K.1).matrixGt_4 y x]

theorem spanIdentityMatrix : InfDistCondition_2 := fun _ u _ => addBoundMinpolyIdentity_2 u

end PureShimura.InvariantKernel.U
