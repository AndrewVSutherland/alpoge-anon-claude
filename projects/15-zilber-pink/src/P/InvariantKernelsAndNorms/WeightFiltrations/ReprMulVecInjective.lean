import P.InvariantKernelsAndNorms.WeightFiltrations.SpanIdentityMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix PureShimura.L
open W (matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut submoduleResidueField submoduleAddSubmonoid IsStarProjectionCondition)
open N.A (matrixInProof_56 AddSubgroupIsOpenDifferentiableOn dualNumber Dual submoduleInProof_29 TotalDegreeCondition grImpl bBound submoduleLeP antitoneSubmodule submoduleMembership_8 matrixIdentity_39)
open N.endInProof (mvPolynomialIff matrixGtEval inlInProof DifferentiableAtMatrixCondition idealIdentity_4 detNeSingle)
open scoped N.endInProof
open NormedSpace (exp)
variable {n : ℕ} {D : Dt} {x x' y u v : MatrixMvPolynomialCondition D.n ℝ} {P P' γ : memPts D.n} {T : ℝ}

theorem isOpenMemTarget (hy : y ∈ D.X) (hu : u ∈ pts D.L) (d : 𝐐[D, y] (u - y) (u - y) < 2 / 3) : u ∈ D.X := by
  have p := yMemPts hy
  have C := addBound_2 hy
  obtain ⟨Y, a, z, b, t, e⟩ := aevalIff_3 p hu
  suffices k : z = y by
    rw [e, k]
    exact expMembership Y hy
  obtain ⟨-, e1, e2, -⟩ := a.ex p
  have tendstoGtAtTop_2 : matrixInProof_21 D.L y *ᵥ z = z := t ▸ matrixEqY
  have submoduleInProof_36 : exp (-ad D.L ℝ Y) *ᵥ z = matrixGtEval D y u := by
    show _ = matrixInProof_21 D.L y *ᵥ u
    rw [e, ← tendstoGtAtTop_2, mulVec_mulVec z (exp (ad D.L ℝ Y)), e1, ← mulVec_mulVec, sumIffAeval p, tendstoGtAtTop_2]
  have bu : exp (-ad D.L ℝ Y) *ᵥ u = z := by rw [e, mulVec_mulVec, mul_eq_one_comm.1 (expEqOne_2 _), one_mulVec]
  have psImpl := e2.posSemidef.dotProduct_mulVec_nonneg (u - z)
  rw [← mulVec_mulVec, mulVec_sub, bu, submoduleInProof_36] at psImpl
  replace psImpl := psImpl.trans_eq (idealIdentity_4 y (u - z) (z - matrixGtEval D y u)).symm
  replace tendstoGtAtTop_2 : matrixGtEval D y z = z := tendstoGtAtTop_2
  have k1Impl : 𝐐[D, y] u (matrixGtEval D y u) = 𝐐[D, y] z z := by
    rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, C.sq, tendstoGtAtTop_2, e]
    exact congrArg _ ((denProdPos D).iso Y z z)
  have k2Impl := C.matrixIdentity_166 z u
  have k3 := C.matrixGt_4 (u - y) (matrixGtEval D y (u - y))
  have k4 := C.matrixGt_4 (u - z) (u - y)
  rw [tendstoGtAtTop_2] at k2Impl
  rw [C.matrixIdentity_166, map_sub (matrixGtEval D y), show matrixGtEval D y y = y from matrixEqY, sub_sub_sub_cancel_right] at k3
  rw [sub_sub_sub_cancel_left] at k4
  generalize 𝐐[D, y] (u - y) (u - y) = δ at d k3 k4
  have k5 : 𝐐[D, y] (y - z) (y - z) < 4 := by
    generalize 𝐐[D, y] (y - z) (y - z) = ε at k4 ⊢
    simp only [map_sub, LinearMap.sub_apply, C.matrixIdentity_166, C.matrixIdentity_134 (matrixGtEval D y u) u, C.matrixIdentity_134 u z] at psImpl k3 k4
    linarith
  refine statement_eq_proof_type p b t fun k => ?_
  obtain ⟨v, v0, k⟩ := exists_mulVec_eq_zero_iff.2 k
  rw [← subIdentity, add_mulVec, ofNat_mulVec, pow_two, ← mulVec_mulVec, add_comm, add_eq_zero_iff_eq_neg, ← neg_smul] at k
  have k6 := C.mvPowerSeriesDvdDiagonal (y - z) ⁅y - z, v⁆
  rw [show ⁅y - z, ⁅y - z, v⁆⁆ = _ from k, matrixIdentity_39] at k6
  have frameInProof_6 := mul_le_mul_of_nonneg_left (C.mvPowerSeriesDvdDiagonal (y - z) v) (C.valueNonneg_12 (y - z))
  nlinarith [mul_lt_mul_of_pos_right (mul_self_lt_mul_self (C.valueNonneg_12 _) k5) (C.invPosOutLt v0)]

theorem aevalInProof_4 {g : FlipCondition D.n ℝ} (H : ∀ u v : MatrixMvPolynomialCondition D.n ℝ, g *ᵥ ⁅u, v⁆ = ⁅g *ᵥ u, g *ᵥ v⁆) : MvPolynomialIsHomogeneousCondition D.L g := fun u =>
  mulVec_injective (funext fun v => (mulVec_mulVec v _ _).symm.trans ((H u v).trans (mulVec_mulVec v _ _)))

theorem ratLog (H : MvPolynomialIsHomogeneousCondition D.L (idealIdentity ℝ γ)) (m : x ∈ D.X) (m' : idealIdentity ℝ γ *ᵥ x ∈ D.X) {M : ℕ} (c : expSym M γ.1 1) : γ ∈ D.subMembership M :=
  Subgroup.subset_closure ⟨⟨fun a => mulVec_injective (funext fun b => injectiveCardIdentity (by
      rw [← mulVec_mulVec, ← mulVec_mulVec, cardIdentityCast, ← cardIdentityIdentity_6, ← cardIdentityIdentity_6, cardIdentityCast, cardIdentityCast]
      exact H.colIdentity _ _)),
    Set.Subset.antisymm (Set.image_subset_iff.2 fun _ k => R.connectedComponentInEqMulVecMem H (idealIdentityIdentity γ).1 (yMemPts m) m' ((connectedComponentInEqPtsEq m).ge k)) fun v k =>
      ⟨_, (connectedComponentInEqPtsEq m).le (R.fderivIdentityMulEqOneCommMem H (idealIdentityIdentity γ).1 (yMemPts m) m' k), by rw [arithmeticAction, mulVec_mulVec, (idealIdentityIdentity γ).1, one_mulVec]⟩⟩, c⟩

theorem idealIdentityEqElim (i : Fin D.n) : idealIdentity ℝ (P' * P⁻¹) *ᵥ elimInProof_5 P i = elimInProof_5 P' i := by rw [← cardInProof_67, inv_mul_cancel_right]
theorem elimIdentity_37 (v : MatrixMvPolynomialCondition D.n ℝ) (i : Fin D.n) : (elimInProof_5 P').repr (idealIdentity ℝ (P' * P⁻¹) *ᵥ v) i = (elimInProof_5 P).repr v i := by
  rw [elimEqIdealIdentity, elimEqIdealIdentity, mulVec_mulVec, ← idealIdentityIdentity_2, inv_mul_cancel_left]

theorem equivPerm_21 (m : x ∈ D.X) (m' : x' ∈ D.X) (h1 : ∀ i j k, (elimInProof_5 P').repr ⁅elimInProof_5 P' i, elimInProof_5 P' j⁆ k = (elimInProof_5 P).repr ⁅elimInProof_5 P i, elimInProof_5 P j⁆ k)
    (h2 : ∀ i j, P'.1 i j % 3 = P.1 i j % 3)
    (h3 : 𝐐[D, x'] (idealIdentity ℝ (P' * P⁻¹) *ᵥ x - x') (idealIdentity ℝ (P' * P⁻¹) *ᵥ x - x') < 2 / 3) : P' * P⁻¹ ∈ D.subMembership 3 := by
  have k : ∀ i j, idealIdentity ℝ (P' * P⁻¹) *ᵥ ⁅elimInProof_5 P i, elimInProof_5 P j⁆ = ⁅elimInProof_5 P' i, elimInProof_5 P' j⁆ := fun i j =>
    (elimInProof_5 P').ext_elem fun k => (elimIdentity_37 _ k).trans (h1 i j k).symm
  have H : MvPolynomialIsHomogeneousCondition D.L (idealIdentity ℝ (P' * P⁻¹)) := aevalInProof_4 fun u v => by
    rw [← (elimInProof_5 P).sum_repr u, ← (elimInProof_5 P).sum_repr v]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, mulVec_sum, mulVec_smul, k, idealIdentityEqElim]
  refine ratLog H m (isOpenMemTarget m' (H.pts (idealIdentityIdentity _).1 (yMemPts m)) h3) fun p q => ?_
  rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (Int.ModEq.dvd (h2 p k).symm) _

theorem submoduleZModEqAlg {A ι : Type} [Fintype ι] (f : A → ι → ℝ) {N : ι → ℝ} (inlInr_2 : ∀ i, 0 ≤ N i) (h : ∀ a i, |f a i| ≤ N i) :
    ∃ s : Finset A, (s.card : ℝ) ≤ ∏ i, (2 * N i + 3) ∧ ∀ a, ∃ a' ∈ s, ∀ i, |f a' i - f a i| < 1 := by
  classical
  rcases isEmpty_or_nonempty A with _ | _
  · exact ⟨∅, Nat.cast_zero.trans_le (Finset.prod_nonneg fun i _ => by linarith [inlInr_2 i]), fun a => isEmptyElim a⟩
  refine ⟨(Fintype.piFinset fun i => Finset.Icc (-(⌈N i⌉₊ : ℤ)) ⌈N i⌉₊).image (Function.invFun fun a i => ⌊f a i⌋),
    (Nat.cast_le.2 Finset.card_image_le).trans ?_, fun a => ⟨_, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => ?_),
      fun i => Int.abs_sub_lt_one_of_floor_eq_floor (congrFun (Function.invFun_eq (f := fun a i => ⌊f a i⌋) ⟨a, rfl⟩) i)⟩⟩
  · rw [Fintype.card_piFinset, Nat.cast_prod]
    gcongr with i
    rw [Int.card_Icc, show ((⌈N i⌉₊ : ℤ) + 1 - -⌈N i⌉₊).toNat = 2 * ⌈N i⌉₊ + 1 by omega]
    push_cast
    linarith [Nat.ceil_lt_add_one (inlInr_2 i)]
  · have := abs_le.1 ((h a i).trans (Nat.le_ceil _))
    exact Finset.mem_Icc.2 ⟨Int.le_floor.2 (by exact_mod_cast this.1), by exact_mod_cast (Int.floor_le _).trans this.2⟩

theorem aEqB_37 {a b : ℝ} (p : ∃ m : ℤ, a = m) (q : ∃ m : ℤ, b = m) (h : |a - b| < 1) : a = b := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro p q
  have : |a - b| < 1 := by exact_mod_cast h
  rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)]
theorem differentiableOnIdentity (t : 2 ≤ T) {r : ℝ} {i j : ℕ} (h : r ^ 2 ≤ T ^ i) (l : i ≤ j) : |r| ≤ T ^ j :=
  abs_le.2 (abs_le_of_sq_le_sq' (h.trans ((idealBound t (by omega)).trans_eq (pow_mul T j 2))) (by positivity))
theorem powBoundInProof_67 (t : 2 ≤ T) {r : ℝ} {i : ℕ} (z : 0 ≤ r) (h : r ≤ T ^ i) : r ^ 2 ≤ T ^ (i + i) := (pow_two r).trans_le (forallFinTwoSignIdentityMap t h h z)
theorem powBoundInProof_458 (t : 2 ≤ T) (i : ℕ) {k l : ℕ} (h : k ≤ l) : (2 * T ^ i + 3) ^ k ≤ T ^ ((i + 3) * l) := by
  have a : 1 ≤ T ^ i := one_le_pow₀ (by linarith)
  have b : 2 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ zero_le_two t 3
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ T ^ (i + 3) by rw [pow_add]; nlinarith) k).trans ?_
  rw [← pow_mul]
  exact idealBound t (Nat.mul_le_mul_left _ h)

theorem mBound_2 (m : x ∈ D.X) {A : ℝ} (A0Impl : 0 ≤ A) {R : Fin D.n → ℝ} (h : ∀ i, |R i * (elimInProof_5 P).repr u i - R i * (elimInProof_5 P).repr v i| < 1)
    (k : ∀ i, D.n ^ 2 * 𝐐[D, x] (elimInProof_5 P i) (elimInProof_5 P i) ≤ A * R i ^ 2) : 𝐐[D, x] (u - v) (u - v) ≤ A ∧ 𝐐[D, x] (v - u) (v - u) ≤ A := by
  refine (and_iff_left_of_imp fun a => ?_).2 ((diagonalLePow m (P := P) (A := A / D.n ^ 2) fun i => ?_).trans ?_)
  · rwa [← neg_sub, ← neg_one_smul ℝ, matrixIdentity_39, neg_one_sq, one_mul]
  · have := (sq_lt_one_iff_abs_lt_one _).2 (h i)
    rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 i.pos) 2), map_sub, Finsupp.sub_apply]
    nlinarith [mul_le_mul_of_nonneg_left (k i) (sq_nonneg ((elimInProof_5 P).repr u i - (elimInProof_5 P).repr v i)),
      mul_le_mul_of_nonneg_left this.le A0Impl]
  · by_cases z : (D.n : ℝ) ^ 2 = 0
    · rwa [z, zero_mul]
    · exact (mul_div_cancel₀ _ z).le

theorem MatrixEncardCondition.isTranscendenceBasisEqTrdeg (s : MatrixEncardCondition D x P T) (l : D.n ≤ n) {j : ℕ} (h : 𝐐[D, x] v v ≤ T ^ j) (i : Fin D.n) :
    (elimInProof_5 P).repr v i ^ 2 ≤ T ^ (j + eeImpl n) := (U.isTranscendenceBasisEqTrdeg s.1 v i).trans (forallFinTwoSignIdentityMap s.2.1 h ((s.evalIdentity_3 l).2 i) ((addBound_2 s.1).valueNonneg_12 _))
theorem MatrixEncardCondition.ackMembership (s : MatrixEncardCondition D x P T) (i : Fin D.n) : 𝐐[D, x] (elimInProof_5 P i) (elimInProof_5 P i) ≤ T ^ 1 := (s.2.2 i).trans_eq (pow_one T).symm
theorem MatrixEncardCondition.mvPolynomialEqAeval (s : MatrixEncardCondition D x P T) (l : D.n ≤ n) (j : ℕ) (i : Fin D.n) : (T ^ j * (elimInProof_5 P).repr x i) ^ 2 ≤ T ^ (j + j + (n + eeImpl n)) :=
  (mul_pow _ _ 2).trans_le (forallFinTwoSignIdentityMap s.2.1 (powBoundInProof_67 s.2.1 (pow_nonneg (by linarith [s.2.1]) j) le_rfl)
    (s.isTranscendenceBasisEqTrdeg l ((negMulNegMulAssocLe (yMemPts s.1)).trans (powBoundInProof_40 l s.2.1)) i) (sq_nonneg _))
theorem subgroupEquivEval (l : D.n ≤ n) (t : 2 ≤ T) {q : ℝ} (z : 0 ≤ q) (h : q ≤ T ^ 1) : D.n ^ 2 * q ≤ T ^ (n + n + 1) :=
  forallFinTwoSignIdentityMap t (powBoundInProof_67 t (Nat.cast_nonneg _) (powBoundInProof_40 l t)) h z

def e2 (n : ℕ) : ℕ := (eeImpl n + 3 * n + 2 + 3) * (3 * (n * (n * n)))
theorem idealInclusion (l : D.n ≤ n) (t : 2 ≤ T) {A ι : Type} [Fintype ι] (x : A → MatrixMvPolynomialCondition D.n ℝ) (P : A → memPts D.n) (s : ∀ a, MatrixEncardCondition D (x a) (P a) T)
    (f : A → ι → ℝ) {N : ι → ℝ} (inlInr_2 : ∀ i, 0 ≤ N i) (h : ∀ a i, |f a i| ≤ N i) : ∃ S : Finset A,
      (S.card : ℝ) ≤ T ^ e2 n * ∏ i, (2 * N i + 3) ∧ ∀ a, ∃ a' ∈ S, P a' * (P a)⁻¹ ∈ D.subMembership 3 ∧ ∀ i, |f a' i - f a i| < 1 := by
  refine (submoduleZModEqAlg (ι := (Fin 3 × Fin D.n × Fin D.n × Fin D.n) ⊕ ι) (fun a => Sum.elim (fun p =>
    ![(elimInProof_5 (P a)).repr ⁅elimInProof_5 (P a) p.2.1, elimInProof_5 (P a) p.2.2.1⁆ p.2.2.2, ((P a).1 p.2.1 p.2.2.1 % 3 : ℤ),
      T ^ (n + 1) * (elimInProof_5 (P a)).repr (x a) p.2.1] p.1) (f a)) (N := Sum.elim (fun _ => T ^ (eeImpl n + 3 * n + 2)) N)
    (Sum.forall.2 ⟨fun _ => pow_nonneg (by linarith) _, inlInr_2⟩) fun a => Sum.forall.2 ⟨fun ⟨c, i, j, k⟩ => ?_, h a⟩).imp fun S =>
      And.imp (le_trans' ?_) (forall_imp fun a => Exists.imp fun a' => And.imp_right fun k => ⟨?_, fun i => k (.inr i)⟩)
  · have C := addBound_2 (s a).1
    fin_cases c
    · exact differentiableOnIdentity t ((s a).isTranscendenceBasisEqTrdeg l ((C.mvPowerSeriesDvdDiagonal _ _).trans (forallFinTwoSignIdentityMap t ((s a).ackMembership i) ((s a).ackMembership j) (C.valueNonneg_12 _))) k) (by omega)
    · have : |(P a).1 i j % 3| ≤ 2 := abs_le.2 (by omega)
      exact le_trans (b := 2) (show |(((P a).1 i j % 3 : ℤ) : ℝ)| ≤ 2 by exact_mod_cast this)
        (t.trans (le_self_pow₀ (by linarith) (by omega)))
    · exact differentiableOnIdentity t ((s a).mvPolynomialEqAeval l _ i) (by omega)
  · rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (powBoundInProof_458 t _ (by gcongr)) (Finset.prod_nonneg fun i _ => by linarith [inlInr_2 i])
  · refine equivPerm_21 (s a).1 (s a').1 (fun i j r => aEqB_37 (elimEqM (laurentSeriesMembership (elimMemLaurentSeries i) (elimMemLaurentSeries j)) r) (elimEqM (laurentSeriesMembership (elimMemLaurentSeries i) (elimMemLaurentSeries j)) r)
      (k (.inl (0, i, j, r)))) (fun i j => Int.cast_injective (aEqB_37 ⟨_, rfl⟩ ⟨_, rfl⟩ (k (.inl (1, i, j, j)))))
      ((mBound_2 (s a').1 (P := P a') (A := 1 / 2) (by norm_num) (R := fun _ => T ^ (n + 1)) (fun i => ?_) fun i => ?_).2.trans_lt
        (by norm_num))
    · rw [elimIdentity_37]
      exact k (.inl (2, i, i, i))
    · have := subgroupEquivEval l t ((addBound_2 (s a').1).valueNonneg_12 _) ((s a').ackMembership i)
      linarith [linearMapAddApply t this this, show (T ^ (n + 1)) ^ 2 = T ^ (n + n + 1 + 1) by ring]

end PureShimura.InvariantKernel.U
