import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SNeMass
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FintypeLinearCombinationInjectiveHasDerivAt
import P.PureShimuraVarieties.SiegelSets.NsmulMemCastSmulEqNsmul

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.StarRatCastExistsLtOfLtCsSupTheory
open PureShimura PureShimura.Dt Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.K
open PowerSeriesExpansions.Q (isOpenMemTarget subsemiringDep_5 castGtDistinct_2 castGtIdentity_8 mulIdentity_199 subMembershipEqRestrict)
open AutomorphicForms (cardEqT)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open SubgroupZModCondition (isAlgebraicIff)
variable {D : Dt} {R d k a b e K W L : ℕ} {α : FlipCondition D.n ℚ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {x y : MatrixMvPolynomialCondition D.n ℝ}

theorem comapEqValuation {ι : Type} (T : Finset ι) (u : ι → ℂ) : ∃ c ≤ T.card, ∀ t ∈ T, 1 ≤ ‖(2 * c : ℂ) - u t‖ := by
  by_contra! h
  have : Nonempty ι := ⟨(h 0 (Nat.zero_le _)).choose⟩
  choose! g g1 g2 using h
  obtain ⟨p, p1, q, q1Impl, n, z⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (T.card + 1)) (t := T) (f := g)
    (by simp) fun c m => g1 c (Finset.mem_range_succ_iff.1 m)
  have u1 := g2 p (Finset.mem_range_succ_iff.1 p1)
  have primrecGtUnpair := g2 q (Finset.mem_range_succ_iff.1 q1Impl)
  have := norm_sub_le_norm_sub_add_norm_sub (2 * p : ℂ) (u (g q)) (2 * q)
  rw [norm_sub_rev (u _), show (2 * p - 2 * q : ℂ) = ((2 * p - 2 * q : ℤ) : ℂ) by push_cast; rfl, Complex.norm_intCast] at this
  rw [z] at u1
  have w : |(2 * p - 2 * q : ℤ)| < 2 := by exact_mod_cast (by linarith : |((2 * p - 2 * q : ℤ) : ℝ)| < 2)
  rw [abs_lt] at w
  omega
theorem ackMembership {ι : Type} {S : Finset ι} {w : ι → ℝ} {τ c : ℝ} (t : 0 < τ) (h : ∀ i ∈ S, τ ≤ w i) {i} (m : i ∈ S)
    (l : ∏ i ∈ S, w i ≤ c * τ ^ S.card) : w i ≤ c * τ := by
  classical
  rw [← Finset.mul_prod_erase _ _ m, ← Finset.card_erase_add_one m, pow_succ', ← mul_assoc] at l
  refine le_of_mul_le_mul_right (le_trans (mul_le_mul_of_nonneg_left ?_ (t.le.trans (h i m))) l) (pow_pos t _)
  exact (Finset.prod_const τ).ge.trans (Finset.prod_le_prod₀ (fun _ _ => t.le) fun j n => h j (Finset.mem_of_mem_erase n))
theorem mulMemOfReal {E : Type} {s : Set E} {u : E → ℝ} (c : BddAbove (u '' s)) :
    (∀ p ∈ s, u p ≤ 0) ∨ ∃ q ∈ s, 0 < u q ∧ ∀ p ∈ s, u p ≤ 2 * u q := by
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  obtain ⟨p, m, v⟩ := h
  have l := fun p (m : p ∈ s) => le_csSup c (Set.mem_image_of_mem u m)
  obtain ⟨_, ⟨q, n, rfl⟩, w⟩ := exists_lt_of_lt_csSup ⟨_, Set.mem_image_of_mem u m⟩ (half_lt_self (v.trans_le (l p m)))
  exact ⟨q, n, by linarith [l p m], fun p m => by linarith [l p m]⟩

theorem factorialInProof_2 (B : ContainsSpecialLinearImpl R) (n : D.n ≤ R) (h : TrdegGeneralTypeCondition D R α) : (∀ i j, |(α i j : ℝ)| ≤ R + 1) ∧ ∃ d ≤ A 6 R, DenEqvCondition D D d α := by
  have l := fun i j => PureShimuraBounds.K.ForAllDataInProof.denIsIntegral R _ (PureShimuraBounds.K.P.algebraMapIff_2 (Rat.castHom ℂ) (h.2 i j))
  have s : ∀ i j, |(α i j : ℝ)| ≤ R + 1 := fun i j => (Complex.norm_ratCast _).ge.trans (l i j).1
  obtain ⟨Z, z⟩ := (isIntegralIffPolynomial (d := R.factorial) (α := α)).1 fun i j => by
    obtain ⟨k, e⟩ := Nat.dvd_factorial (α i j).den_pos ((l i j).2.2.2.2.2.2 (α i j) rfl).1
    rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
  have u := PureShimura.Z.subringInProof.isUnitDet_4 h.1
  have d0 : Z.det ≠ 0 := fun o => by
    have : (isAlgebraicIff Z).det = 0 := (Int.cast_det Z).symm.trans (by rw [o, Int.cast_zero])
    rw [z, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 R.factorial_ne_zero)) u.ne_zero this
  have c : ((R.factorial * Z.det.natAbs ^ 2 : ℕ) : ℚ) = Z.det ^ 2 * R.factorial := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm]
  have smImpl : ∀ (t : ℤ) (Y : FlipCondition D.n ℤ), isAlgebraicIff (t • Y) = (t : ℚ) • isAlgebraicIff Y := fun t Y => Matrix.ext fun _ _ => Int.cast_mul _ _
  have j : (R.factorial : ℚ) • isAlgebraicIff Z.adjugate = (Z.det : ℚ) • α⁻¹ := by
    have := congrArg (α⁻¹ * isAlgebraicIff ·) Z.mul_adjugate
    simp only [mulIdentity_7, smImpl, matrixEqOne_5, z] at this
    rwa [smul_mul_assoc, mul_smul_comm, mul_smul_comm, mul_one, ← mul_assoc, nonsing_inv_mul _ u, one_mul] at this
  refine ⟨s, R.factorial * Z.det.natAbs ^ 2, ?_, addIff_2.2 ⟨mul_pos R.factorial_pos (pow_pos (Int.natAbs_pos.2 d0) 2),
    mul_nonsing_inv _ u, h.1.2.2, (PureShimura.Z.subringInProof.subsemiringDep_3 h.1).2.2, ⟨Z.det ^ 2 • Z, ?_⟩, (Z.det * R.factorial * R.factorial) • Z.adjugate, ?_⟩⟩
  · have f := ValInvImpTheory.traceEqZero B (j := 0) le_rfl
    have t := det_le (A := Z) (abv := AbsoluteValue.abs) (x := (R.factorial * (R + 1) : ℕ)) fun i j => by
      have v : ((Z i j : ℤ) : ℝ) = R.factorial * (α i j : ℝ) := by exact_mod_cast (congrFun₂ z i j : ((Z i j : ℤ) : ℚ) = R.factorial * α i j)
      have w := mul_le_mul_of_nonneg_left (s i j) (Nat.cast_nonneg R.factorial)
      rw [← Nat.abs_cast R.factorial, ← abs_mul, ← v, Nat.abs_cast] at w
      rw [AbsoluteValue.abs_apply]
      exact_mod_cast w
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, Int.abs_eq_natAbs] at t
    exact ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.up f) (ValInvImpTheory.finrankEqSubmodule B (le_trans (by exact_mod_cast t) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.up (ValInvImpTheory.traceEqZero B (j := 0) n))
      (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.evalGtIdentity B f (ValInvImpTheory.ad B (j := 0) le_rfl (ValInvImpTheory.coeffEqSupport B (by decide)))) (ValInvImpTheory.powIdentity_2 n)))) (ValInvImpTheory.coeffEqSupport B (by decide)))
  · rw [smImpl, z, c, smul_smul, Int.cast_pow]
  · rw [smImpl, c, Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_smul, j, smul_smul]
    congr 1
    ring
theorem piNormLeIffOfNonnegNormSumLe (h : ∀ i j, |(α i j : ℝ)| ≤ e) (n : D.n ≤ e) : ‖algebraicIndependentEqZero (D' := D) α x‖ ≤ e ^ 2 * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le .univ fun j => (α i j : ℝ) * x j).trans
    ((Finset.sum_le_card_nsmul _ _ (e * ‖x‖) fun j _ => ?_).trans ?_)
  · exact (norm_mul _ _).trans_le (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) e.cast_nonneg)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two, mul_assoc]
    gcongr

variable (cn : AutomorphicForms.BasisAevalIdentityCondition)
include cn
theorem grImpl (h : DenEqvCondition D D d α) (m : x ∈ D.X) : cardEqT D (algebraicIndependentEqZero α x) * ‖D.castGt (idealEqFinrank α) x‖ ^ 2 = cardEqT D x := by
  have a : N.IsUnitCondition D (matrixInProof_4 α) := ⟨isUnit_det_of_right_inverse (B := matrixInProof_4 α⁻¹) (by rw [← PureShimura.L.mulIdentity_4, mulEqOne_3 h, PureShimura.L.matrixEqOne]),
    PureShimura.L.matrixIdentity_14 h.2.1⟩
  have u := (AdelicGaloisAction.Ab.ofRealInProof_3 a).1
  have := ((cn D).1 _ (AdelicGaloisAction.Ab.ofRealInProof_3 a) x m _ (((cn D).2.1 _ ⟨a, h.2.1.2⟩).2 x m)).2.2
  rw [show (matrixInProof_4 α).map Complex.ofReal = idealEqFinrank α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this u
  rwa [show (idealEqFinrank α).map star = idealEqFinrank α from Matrix.ext fun i j => star_ratCast _, mul_assoc, nonsing_inv_mul _ u, mul_one] at this
variable (sl : AdelicGaloisAction.SL)
include sl
theorem subringInProof_479 (h : DenEqvCondition D D d α) (w : D.subringInProof_4 3 k f) : D.subringInProof_4 (3 * d ^ 2) k (PowerSeriesExpansions.Q.sNeMass k α f) := by
  refine ⟨(((sl D _ (subsemiringDep_5 h)).1 3 three_pos).choose_spec.2 k f w).1, fun γ g y m => ?_⟩
  obtain ⟨Z, z⟩ := (addIff_2.1 h).2.2.2.2.1
  obtain ⟨δ, u, v⟩ := isOpenMemTarget (M := 3) ((mul_one d).subst (motive := fun d => DenEqvCondition D D d _) (mulApplyOfRealAdd h (subMembershipAddIff g))) h (A := Z * γ.1)
    (by rw [mulIdentity_7, z, smul_mul_assoc]; rfl) z fun i j => by
      rw [← mul_sub_one, mul_apply]
      exact Finset.dvd_sum fun l _ => ((subMembershipIff.1 g).2 l j).mul_left _
  rw [← arithmeticActionMulIdentity, castGtIdentity_8 cn (subMembershipAddIff g) m, v, mulIdentity_199 cn w u h m, castInProof_4]

theorem sMemEval (subIsSymm : HeckeWronskians.SubmoduleMvPolynomialCondition_2) {C : D.BaseBaseIsAlgebraicYData} (h : DenEqvCondition D D d α) (s : ∀ i j, |(α i j : ℝ)| ≤ e) (n : D.n ≤ e) (bs : GaloisActionOnPoints.BsImpl 3 k (C.θ 3))
    (genIdentity : SubMembershipSubgroupCondition D (3 * d ^ 2) b) (subInProof_6 : SubringCondition_15 D b) (co : BallCondition_3 D b) (cm : MvPolynomialIsHomogeneousCondition_77 a e C) (l1 : b ≤ a) (l2Impl : a ≤ e)
    (expLeNorm : ((2 * b + 1) ^ D.n) ^ D.n ≤ a) (logLeMul : (b * (1 + e ^ 5)) ^ b ≤ K) (addBound_3 : K ^ (k + 1) ≤ W) (addLePow_2 : 2 * a ≤ W)
    (powerSeriesCardLe : e * (4 * W ^ 2) ^ a + W ≤ L) (m : y ∈ D.X) (i) : ‖PowerSeriesExpansions.Q.sNeMass k α (C.θ 3 · i) y‖ ≤ L * ‖C.θ 3 y‖ := by
  classical
  obtain ⟨-, mvPolynomialInProof, isHomogeneousIdentity, -, primeInProof⟩ := bs
  have : Nonempty _ := ⟨i⟩
  obtain ⟨o, valuationBound⟩ := Finite.exists_max fun i => ‖C.θ 3 y i‖
  have t : ‖C.θ 3 y‖ = ‖C.θ 3 y o‖ := ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 valuationBound).antisymm (norm_le_pi_norm _ o)
  have t0 : 0 < ‖C.θ 3 y o‖ := t ▸ norm_pos_iff.2 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  obtain z | ⟨x, x1, x2Impl, powBoundInProof_2⟩ := mulMemOfReal (s := Bl D b) (u := fun x => ‖C.θ 3 x‖) (by
    choose c p q using fun i => (isHomogeneousIdentity i).1.2
    refine ⟨∑ i, |c i| * (1 + b) ^ p i, ?_⟩
    rintro _ ⟨x, v, rfl⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => le_trans ((q i x v.1).trans ?_)
      (Finset.single_le_sum (f := fun i => |c i| * (1 + b : ℝ) ^ p i) (fun _ _ => by positivity) (Finset.mem_univ i))
    have := v.2
    gcongr
    exact le_abs_self _)
  · exact absurd (subInProof_6 k _ 0 (isHomogeneousIdentity o) (fun p v => (norm_le_pi_norm _ o).trans (z p v)) y m) (by rw [zero_mul]; exact t0.not_ge)
  let T := Fintype.piFinset fun _ : Fin D.n => Fintype.piFinset fun _ : Fin D.n => Finset.Icc (-(b : ℤ)) b
  have inrInl : T.card ≤ a := by
    refine le_trans (le_of_eq ?_) expLeNorm
    simp only [T, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 2
    omega
  obtain ⟨c, c1, c2⟩ := comapEqValuation T fun Z => PowerSeriesExpansions.Q.sNeMass k (α * isAlgebraicIff Z) (C.θ 3 · i) y / C.θ 3 y o
  have c3Impl : ‖(2 * c : ℂ)‖ ≤ W := by exact_mod_cast (by omega : 2 * c ≤ W)
  have specInProof_3 := subringInProof_479 cn sl h (isHomogeneousIdentity i)
  have fg : D.subringInProof_4 (3 * d ^ 2) k fun p => 2 * c * C.θ 3 p o - PowerSeriesExpansions.Q.sNeMass k α (C.θ 3 · i) p :=
    have u := AlgebraicCoordinates.K.subringGtMul_2 (2 * c) (AlgebraicCoordinates.K.subringInProof_38 (isHomogeneousIdentity o) (dvd_mul_right 3 (d ^ 2)))
    ⟨(AutomorphicForms.P.subalgebraInProof_6 D).sub_mem u.1 specInProof_3.1, fun γ g p v => (congrArg₂ (· - ·) (u.2 γ g p v) (specInProof_3.2 γ g p v)).trans (mul_sub ..).symm⟩
  obtain ⟨S, s0, s1, s2⟩ := subMembershipEqRestrict cn sl (mul_pos three_pos (pow_pos h.1 2)) fg
  obtain ⟨P, -, p1, p2, p3Impl⟩ := subIsSymm D 3 k 1 _ _ S ⟨mvPolynomialInProof, fun j f => ⟨primeInProof j f, fun ⟨P, u, v⟩ => AlgebraicCoordinates.K.subringInProof_61
    (AlgebraicCoordinates.K.subringGtEval (wt := 1) (fun o => (mul_one k).symm.subst (motive := fun k => D.subringInProof_4 3 k _) (isHomogeneousIdentity o)) u) v⟩⟩ (by rw [mul_one]; exact s2)
  have valuationLtOne_3 : ∀ p : D.X, ‖MvPolynomial.eval (C.θ 3 p) (P.coeff 0)‖ = ∏ G ∈ S, ‖G p‖ := fun p => by
    rw [← Polynomial.eval₂_at_zero, p3Impl, norm_prod]
    simp only [zero_sub, norm_neg]
  have grpOverEqSpan : ∀ G ∈ S, ∃ Z ∈ T, DenEqvCondition D D 1 (isAlgebraicIff Z) ∧
      G = D.X.restrict fun p => 2 * c * C.θ 3 p o - PowerSeriesExpansions.Q.sNeMass k (α * isAlgebraicIff Z) (C.θ 3 · i) p := fun G v => by
    obtain ⟨γ, g, rfl⟩ := (s0 G).1 v
    obtain ⟨τ, u1, -, primrecGtUnpair⟩ := genIdentity.2 γ⁻¹ (inv_mem (subMembershipLePow (one_dvd 3) g))
    have wittVector : τ⁻¹ ∈ D.subMembership 3 := by simpa using mul_mem (subMembershipLePow (dvd_mul_right 3 _) primrecGtUnpair) g
    refine ⟨τ⁻¹.1, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 (abs_le.1 (u1 i j).2),
      subMembershipAddIff wittVector, funext fun p => ?_⟩
    have u4 := mulIdentity_199 cn fg (inv_mem primrecGtUnpair) (subMembershipAddIff wittVector) p.2
    rw [← mulIdentity_35, show (τ⁻¹ * γ⁻¹)⁻¹ * τ⁻¹ = γ by group] at u4
    refine u4.trans ((div_eq_iff (pow_ne_zero _ (castGtDistinct_2 cn (subMembershipAddIff wittVector) p.2).1)).2 ?_)
    have hNLeT_2 : C.θ 3 (arithmeticAction τ⁻¹ p) o = _ * C.θ 3 p o := (isHomogeneousIdentity o).2 _ wittVector p p.2
    beta_reduce
    rw [castGtIdentity_8 cn (subMembershipAddIff wittVector) p.2, arithmeticActionMulIdentity, hNLeT_2, castInProof_4]
    change _ = (2 * c * C.θ 3 p o - PowerSeriesExpansions.Q.sNeMass k (α * algebraMapIffMul τ⁻¹) (C.θ 3 · i) p) * _
    ring
  have Sc : S.card ≤ a := (Finset.card_le_card fun G v => let ⟨Z, u, _, w⟩ := grpOverEqSpan G v
    Finset.mem_image.2 ⟨Z, u, w.symm⟩).trans (Finset.card_image_le.trans inrInl)
  have e1 : 1 ≤ e := ((Nat.one_le_pow _ _ (by positivity)).trans expLeNorm).trans l2Impl
  have valuationLePow : ∀ p ∈ D.X, ‖p‖ ≤ (e ^ 5 : ℕ) → natDegreeNeEval_2 b p ≤ K ∧ ∀ j, ‖C.θ 3 p j‖ ≤ 2 * ‖C.θ 3 x‖ * W := fun p v w =>
    ⟨powBoundInProof_53 w logLeMul, fun j => (subInProof_6 k _ _ (isHomogeneousIdentity j) (fun q u => (norm_le_pi_norm _ j).trans (powBoundInProof_2 q u)) p v).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ valuePos_23.le (powBoundInProof_53 w logLeMul) _).trans (by exact_mod_cast addBound_3)) (by positivity))⟩
  have := cm S.card Sc (P.coeff 0) ((4 * W ^ 2 * ‖C.θ 3 x‖) ^ S.card) (by simpa [p1] using p2 0) (fun p v => by
    refine (valuationLtOne_3 ⟨p, v.1⟩).trans_le ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun G u => ?_).trans_eq (Finset.prod_const _))
    obtain ⟨Z, u1, primrecGtUnpair, rfl⟩ := grpOverEqSpan G u
    have q := mulApplyOfRealAdd h primrecGtUnpair
    obtain ⟨b1Impl, b2Impl⟩ := valuationLePow p v.1 (v.2.trans (Nat.cast_le.2 (Nat.le_self_pow (by decide) e)))
    have b3Impl := (valuationLePow (algebraicIndependentEqZero (α * isAlgebraicIff Z) p) (q.2.1.2 p v.1) (by
      rw [mulIdentity_6]
      refine (piNormLeIffOfNonnegNormSumLe s n).trans ((mul_le_mul_of_nonneg_left ((piNormLeIffOfNonnegNormSumLe (fun i j => ?_) n).trans
        (mul_le_mul_of_nonneg_left v.2 (by positivity))) (by positivity)).trans_eq (by push_cast; ring))
      have := (abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Fintype.mem_piFinset.1 u1 i) j))).trans (Nat.cast_le.2 (l1.trans l2Impl))
      change |(((Z i j : ℤ) : ℚ) : ℝ)| ≤ _
      exact_mod_cast this)).2 i
    obtain ⟨_, _, cbImpl, -⟩ := (cn D).2.2.2.2
    have g1 := grImpl cn q v.1
    have g2 := (cbImpl _ (q.2.1.2 p v.1)).2.1
    have continuousLinearMapInProof := (co.1 p v.1).2.1.trans (mul_le_mul_of_nonneg_right b1Impl (cbImpl p v.1).1.le)
    have j0Impl := norm_pos_iff.2 (castGtDistinct_2 cn q v.1).1
    have K1 : (1 : ℝ) ≤ K := oneBound_64.trans b1Impl
    have subgroupInProof_2 : 1 ≤ W * ‖D.castGt (idealEqFinrank (α * isAlgebraicIff Z)) p‖ ^ k := by
      refine le_trans (le_trans (one_le_pow₀ ?_) (mul_pow _ _ _).le) (mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ K1 k.le_succ).trans (by exact_mod_cast addBound_3)) (by positivity))
      replace continuousLinearMapInProof := continuousLinearMapInProof.trans (mul_le_mul_of_nonneg_left (g1.ge.trans (mul_le_of_le_one_left (sq_nonneg _) g2)) K.cast_nonneg)
      by_contra! w
      nlinarith
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_mul _ _).trans_le (mul_le_mul c3Impl (b2Impl o) (norm_nonneg _) W.cast_nonneg))
      (show _ ≤ 2 * ‖C.θ 3 x‖ * W * W from ?_)).trans_eq (by ring))
    rw [PowerSeriesExpansions.Q.sNeMass, norm_div, norm_pow, div_le_iff₀ (pow_pos j0Impl k), mul_assoc]
    exact b3Impl.trans (le_mul_of_one_le_right (by positivity) subgroupInProof_2)) x (impCastMul l1 x1) y m
  rw [valuationLtOne_3 ⟨y, m⟩, mul_pow, ← mul_assoc, mul_right_comm, t] at this
  have r := ackMembership t0 (fun G u => by
    obtain ⟨Z, u1, -, rfl⟩ := grpOverEqSpan G u
    have := mul_le_mul_of_nonneg_right (c2 Z u1) t0.le
    rwa [one_mul, ← norm_mul, sub_mul, div_mul_cancel₀ _ (norm_pos_iff.1 t0)] at this) s1 (le_of_mul_le_mul_right this (pow_pos x2Impl _))
  have uniformPointsIffValuationSubring : 1 ≤ W := by have := (Nat.one_le_pow _ _ (by positivity)).trans expLeNorm; omega
  have l : (e * (4 * W ^ 2) ^ S.card + W : ℝ) ≤ L := by
    exact_mod_cast le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left e (Nat.pow_le_pow_right (by positivity) Sc)) W) powerSeriesCardLe
  rw [t]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l t0.le)
  rw [add_mul, ← sub_sub_cancel (2 * c * C.θ 3 y o) (PowerSeriesExpansions.Q.sNeMass ..), add_comm]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right c3Impl t0.le)) r)

theorem existsDetNatAbs (subIsSymm : HeckeWronskians.SubmoduleMvPolynomialCondition_2) {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (g : submoduleCompletion F) (red : SubmoduleIsHomogeneousCondition F) (co : BasisAevalIdentityCondition F) (subInProof_6 : ForAllDataMatrixCondition_2 F) (cm : IntermediateFieldGeneralType F S) : YPairCondition (casesZero F) S := by
  intro D R b s l α q k hLe_87 bs y m
  obtain ⟨a1, d, d1, h⟩ := factorialInProof_2 s.1 s.2.1.1 q
  have B := (ackBoundZeroLe g s 4).1
  have B2Impl := (ackBoundZeroLe g s 2).1
  have r : ∀ j, R ≤ F^[j] R := fun j => J.ackBound_7 g j.zero_le R
  have n2Impl : ∀ j, D.n ≤ A j (F^[2] R) := fun j => ValInvImpTheory.powIdentity_2 (s.2.1.1.trans (r 2))
  have b4Impl : ∀ j, F^[2] R ≤ A j (F^[4] R) := fun j => ValInvImpTheory.powIdentity_2 (J.ackBound_7 g (by decide) R)
  have a4Impl : ∀ j, F^[3] R ≤ A j (F^[4] R) := fun j => ValInvImpTheory.powIdentity_2 (J.ackBound_7 g (by decide) R)
  have c := sMemEval cn sl subIsSymm (K := A 4 (F^[4] R)) (W := A 5 (F^[4] R)) (L := A 10 (F^[4] R)) h
    (fun i j => (a1 i j).trans (by exact_mod_cast (ValInvImpTheory.ad s.1 (j := 0) le_rfl (ValInvImpTheory.coeffEqSupport s.1 (by decide))).trans (powBoundInProof_22 g (i := 0) (k := 4) R)))
    (s.2.1.1.trans (r 4)) bs
    ((red D _ (ackBoundZeroLe g s 1)).2.2 _ (mul_pos three_pos (pow_pos h.1 2))
      ((ValInvImpTheory.evalGtIdentity s.1 (ValInvImpTheory.coeffEqSupport s.1 (by decide)) (ValInvImpTheory.finrankEqSubmodule s.1 d1 (ValInvImpTheory.coeffEqSupport s.1 (by decide)))).trans (powBoundInProof_22 g (i := 0) (k := 1) R)))
    (ValuationSubringIsTranscendenc.at subInProof_6 g s 0 2) (ValuationSubringIsTranscendenc.at co g s 0 2) (ValuationSubringIsTranscendenc.at cm g s 3 4) (J.ackBound_7 g (a := 2) (by decide) R) (a4Impl 0)
    ((ValInvImpTheory.finrankEqSubmodule B2Impl (ValInvImpTheory.finrankEqSubmodule B2Impl (ValInvImpTheory.ad B2Impl (ValInvImpTheory.evalGtIdentity B2Impl (j := 0) (ValInvImpTheory.coeffEqSupport B2Impl (by decide)) le_rfl) (ValInvImpTheory.coeffEqSupport B2Impl (by decide))) (n2Impl _)) (n2Impl _)).trans
      (powBoundInProof_22 g (i := 2) (k := 3) R))
    (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.evalGtIdentity B (b4Impl _) (ValInvImpTheory.ad B (ValInvImpTheory.coeffEqSupport B (by decide)) (ValInvImpTheory.finrankEqSubmodule B (j := 0) le_rfl (ValInvImpTheory.coeffEqSupport B (by decide))))) (b4Impl _))
    (ValInvImpTheory.finrankEqSubmodule B le_rfl (ValInvImpTheory.ad B (ValInvImpTheory.powIdentity_2 (hLe_87.trans (r 4))) (ValInvImpTheory.coeffEqSupport B (by decide)))) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.coeffEqSupport B (by decide)) (a4Impl _))
    (ValInvImpTheory.ad B (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 le_rfl) (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.coeffEqSupport B (by decide)) (ValInvImpTheory.finrankEqSubmodule B le_rfl (ValInvImpTheory.coeffEqSupport B (by decide)))) (a4Impl _)))
      (ValInvImpTheory.up le_rfl)) m
  have u : ((A 10 (F^[4] R) : ℕ) : ℝ) ^ 2 ≤ b := by
    exact_mod_cast ((ValInvImpTheory.finrankEqSubmodule B le_rfl (ValInvImpTheory.coeffEqSupport B (by decide : 2 ≤ _))).trans (powBoundInProof_22 g (i := 4) (k := 6) R)).trans (powBoundInProof_31 g l)
  obtain ⟨_, _, cbImpl, -⟩ := (cn D).2.2.2.2
  have g0Impl := (cbImpl y m).1
  have g1 := (cbImpl _ (h.2.1.2 y m)).1
  have v : ‖(S.C D).θ 3 (algebraicIndependentEqZero α y)‖ ≤ A 10 (F^[4] R) * ‖(S.C D).θ 3 y‖ * ‖D.castGt (idealEqFinrank α) y‖ ^ k :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      have := c i
      rwa [PowerSeriesExpansions.Q.sNeMass, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (castGtDistinct_2 cn h m).1) k)] at this
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) v 2) (pow_pos g1 k).le).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right u (by positivity)))
  rw [← grImpl cn h m]
  change _ * cardEqT D (algebraicIndependentEqZero α y) ^ k = _
  ring

end PureShimuraBounds.SiegelSetBounds.StarRatCastExistsLtOfLtCsSupTheory
