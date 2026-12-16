import P.SpecialClosureComplexity.Eigenspaces.ToValMapMatrixApply

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations.MonoCondition
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Finset IsUltrametricDist
open IsNilpotent (exp)
open SpecialClosureComplexity (MvPolynomialCardCondition_2 adjoinFiniteDimensional inlEqMvPolynomial adjugateMatrix)
open A (normIff normBoundInProof_12 normBoundInProof_3 addGt_3 submatrixIdentity_3 addLeMax_4 normalizerIffMul valueEqZero_420 xIdentity_50 aevalIdentityMembership_5 vecMulTransposeDotProductMulVecEq_2 tailGt)
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice n} {a x : MatrixMvPolynomialCondition n ℚ_[l]} {g N N' : FlipCondition n ℚ_[l]} {t : ℚ_[l]}

theorem normBoundInProof_100 (a : ‖N‖ ≤ 1) (b : ‖N'‖ ≤ 1) (j : ℕ) : ‖N ^ j - N' ^ j‖ ≤ ‖N - N'‖ := by
  induction j with
  | zero => simp
  | succ j i =>
    rw [show N ^ (j + 1) - N' ^ (j + 1) = N * (N ^ j - N' ^ j) + (N - N') * N' ^ j by rw [pow_succ', pow_succ']; noncomm_ring]
    exact addLeMax_4 ((nlImpl a _).trans i) (finrankEqProd (pow_mem (S := tailGt n l) b j) _)
theorem powGt_53 (h : IsNilpotent N) : N ^ (n + 1) = 0 := by
  have := aeval_self_charpoly N
  rw [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero] at this
  exact pow_eq_zero_of_le n.le_succ (by simpa using this)
theorem expIdentity_7 (h : IsNilpotent N) (t : ℚ_[l]) : exp (t • N) = ∑ k ∈ range (n + 1), (t ^ k / k.factorial) • N ^ k := by
  rw [IsNilpotent.exp_eq_sum (powGt_53 (h.smul t))]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_pow, ← Rat.cast_smul_eq_qsmul ℚ_[l], smul_smul, div_eq_inv_mul]
  simp
theorem rangeLePow (ln : n < l) (h : ‖t‖ ≤ l) {M : ℕ → FlipCondition n ℚ_[l]} {r : ℝ} (b : ∀ k, ‖M k‖ ≤ r) :
    ‖∑ k ∈ range (n + 1), (t ^ k / k.factorial) • M k‖ ≤ l ^ n * r := by
  have tendstoGtAtTop := (norm_nonneg _).trans (b 0)
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k m => ?_
  rw [mem_range_succ_iff] at m
  rw [norm_smul, norm_div, valuationEqOne_17 fun d => ((Fact.out : l.Prime).dvd_factorial.1 d).not_gt (m.trans_lt ln), div_one, norm_pow]
  exact mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) h k).trans (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) m)) (b k)
    (norm_nonneg _) (by positivity)
theorem topEquivFin (d : ‖(isKillingDistinct L ℚ_[l]).det‖ = 1) (h : ∀ y, ‖y‖ ≤ 1 → ‖(ad L ℚ_[l] y * ad L ℚ_[l] x).trace‖ < 1) : ‖x‖ < 1 := by
  have a : ‖(isKillingDistinct L ℚ_[l]).adjugate‖ ≤ 1 := by
    rw [← mapMatrixIdentity_6 (Int.castRingHom ℚ_[l]), ← RingHom.map_adjugate]
    exact (normLeHouse zero_le_one).2 fun i j => Padic.norm_int_le_one _
  have := normBoundInProof_3 a (isKillingDistinct L ℚ_[l] *ᵥ x)
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, norm_smul, d, one_mul] at this
  refine this.trans_lt ((pi_norm_lt_iff one_pos).2 fun i => ?_)
  rw [← single_one_dotProduct i (_ *ᵥ _), traceIdentity]
  exact h _ (by rw [Pi.norm_single, norm_one])
theorem traceLtOne (h : ‖N‖ ≤ 1) {k : ℕ} (h' : ‖N ^ k‖ < 1) : ‖N.trace‖ < 1 := injectivePolynomial ((normLeHouse zero_le_one).1 h) ((normIff_3 one_pos).1 h')

theorem submoduleCastPos (pxImpl : AdicIndexBounds.MatrixSubalgebraCondition) (is : DetDiagonalFMembershipCondition_2) : DetDiagonalFMembershipCondition := by
  rintro n L l _ ⟨J, hJImpl⟩ ln d a π V g s t pj sumLeMul neBotIffMemIff flipCondition fx submoduleInProof_2 coeffIffRange
  have l1 : (0 : ℝ) < l := Nat.cast_pos.2 (Fact.out : l.Prime).pos
  have hLbInProof : n < l := by omega
  obtain ⟨P, p1, p2, p3Impl, primrecGtPair, primrecGt, mulVecAddMulVecSmul, baseInProof⟩ := proj pxImpl hJImpl t neBotIffMemIff (fun x m => (fx x m).1) (r := ((l : ℝ) ^ (2 * n))⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)))
  have mvPolynomialInProof : ∀ x : MatrixMvPolynomialCondition n ℚ_[l], (∀ y, y ⬝ᵥ isKillingDistinct L ℚ_[l] *ᵥ x = 0) → x = 0 := fun x e =>
    eq_zero_of_mulVec_eq_zero (detNeZero hJImpl) (funext fun i => (single_one_dotProduct i _).symm.trans (e _))
  have c := primrecGt π (ext_of_mulVec_single fun i => sub_eq_zero.1 (mvPolynomialInProof _ fun y => by
    have e := fun x => xIdentity_50 pj (normalizerIffMul.1 sumLeMul _ (aevalIdentityMembership_5 pj x))
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← e, mulVec_sub, dotProduct_sub, ← vecMulTransposeDotProductMulVecEq_2 pj, ← vecMulTransposeDotProductMulVecEq_2 pj, sub_eq_zero, ← neg_inj, ← vecMulTransposeDotProductMulVecEq, ← vecMulTransposeDotProductMulVecEq,
      ← vecMulTransposeDotProductMulVecEq_2 pj, e]))
  have q : diagonalFMembership L (P * π) (V ⊓ LinearMap.eqLocus P.mulVecLin .id) := ⟨(normIff zero_le_one).2 ((nlImpl p1 _).trans ((normIff zero_le_one).1 pj.1)),
    by rw [c.symm.mul_mul_mul_comm, p2, pj.2.1], by rw [transpose_mul, mul_assoc, p3Impl, ← mul_assoc, pj.2.2.1, mul_assoc, c.eq],
    le_antisymm (by
      rintro _ ⟨x, rfl⟩
      exact ⟨by rw [c.eq, mulVecLin_apply, ← mulVec_mulVec]; exact aevalIdentityMembership_5 pj _, (mulVec_mulVec x P (P * π)).trans (by rw [← mul_assoc, p2]; rfl)⟩)
      fun x m => ⟨x, (mulVec_mulVec x P π).symm.trans (by rw [xIdentity_50 pj m.1]; exact m.2)⟩,
    fun x u y w => ⟨pj.2.2.2.2 x u.1 y w.1, primrecGtPair x y u.2 w.2⟩⟩
  obtain ⟨x, u, z, w, y0Impl, y1Impl⟩ := is n L l ⟨J, hJImpl⟩ hLbInProof d _ _ q (by_contra fun e => coeffIffRange fun x m => by
    have m' := aevalIdentityMembership_5 q x
    rw [← mulVec_mulVec, xIdentity_50 pj m] at m'
    refine ⟨_, ⟨m'.1, mvPolynomialInProof (ad L ℚ_[l] a *ᵥ P *ᵥ x) fun y => ?_⟩, inv_inv ((l : ℝ) ^ (2 * n)) ▸ baseInProof x⟩
    have f : P *ᵥ ad L ℚ_[l] a *ᵥ P *ᵥ x = ad L ℚ_[l] a *ᵥ P *ᵥ x := by
      rw [mulVec_mulVec, (primrecGt _ (.refl _)).eq, ← mulVec_mulVec, show P *ᵥ P *ᵥ x = P *ᵥ x from m'.2]
    rw [← xIdentity_50 q (x := ad L ℚ_[l] a *ᵥ P *ᵥ x) ⟨normalizerIffMul.1 sumLeMul _ m'.1, f⟩, ← vecMulTransposeDotProductMulVecEq_2 q, mulVecDotProductEq, mulVec_neg, dotProduct_neg, ← vecMulTransposeDotProductMulVecEq,
      A.iffAndCongrLeftMulVecMulVec.1 (not_not.1 (fun k => e ⟨_, m', k⟩) (aevalIdentityMembership_5 q y)), zero_dotProduct])
  obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ : ∃ Z ∈ V ⊓ LinearMap.eqLocus P.mulVecLin .id, IsNilpotent (ad L ℚ_[l] Z) ∧ ‖Z‖ = 1 := by
    obtain ⟨j, -⟩ := Function.ne_iff.1 y0Impl
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖(ad L ℚ_[l] x *ᵥ z) i‖) ⟨j, mem_univ j⟩
    refine ⟨_, Submodule.smul_mem _ ((ad L ℚ_[l] x *ᵥ z) i)⁻¹ (q.2.2.2.2 x u z w), by rw [matrixMapSmulEq]; exact y1Impl.smul _, ?_⟩
    rw [norm_smul, norm_inv, (norm_le_pi_norm _ i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (mem_univ j))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 y0Impl)
  have n1 := (addGt_3 (L := L) Z).trans powMemAddSubmonoid.le
  have lieLeNorm : ∀ t : ℚ_[l], exp (-t • ad L ℚ_[l] Z) * exp (t • ad L ℚ_[l] Z) = 1 := fun t => by
    rw [neg_smul]; exact (z2Impl.smul t).exp_neg_mul_exp_self
  have valuationLePow : ∀ t : ℚ_[l], ‖t‖ ≤ l → ‖exp (t • ad L ℚ_[l] Z)‖ ≤ l ^ n := fun t e => by
    rw [expIdentity_7 z2Impl]; exact (rangeLePow hLbInProof e fun k => pow_mem (S := tailGt n l) n1 k).trans_eq (mul_one _)
  have tendstoGtCoeff : ∀ c : ℕ, ‖(c : ℚ_[l]) / l‖ ≤ l := fun c => by
    rw [norm_div, Padic.norm_p, div_inv_eq_mul]; exact mul_le_of_le_one_left l1.le (norm_natCast_le_one _ c)
  by_contra e
  replace e : ∀ c : ℕ, ‖exp (-((c : ℚ_[l]) / l) • ad L ℚ_[l] Z) * s * exp (((c : ℚ_[l]) / l) • ad L ℚ_[l] Z)‖ ≤ 1 := fun c => by_contra fun k =>
    e ⟨_, V.smul_mem ((c : ℚ_[l]) / l) z1Impl.1, by
      have b := valuationLePow _ ((norm_neg _).trans_le (tendstoGtCoeff c))
      rw [matrixMapSmulEq]
      refine ⟨z2Impl.smul _, ?_⟩
      intro u
      rw [inv_eq_left_inv (lieLeNorm _)]
      refine ⟨(normIff (by positivity)).2 (valuationLePow _ (tendstoGtCoeff c)), (normIff (by positivity)).2 b, (normIff zero_le_one).2 ?_, fun k' => k ((normIff zero_le_one).1 k')⟩
      have : g * u = (u + ∑ k ∈ range (n + 1), (((c : ℚ_[l]) / l) ^ k / k.factorial) • (ad L ℚ_[l] (g *ᵥ Z) ^ k - ad L ℚ_[l] Z ^ k)) * g := by
        simp only [u, expIdentity_7 z2Impl, smul_sub, sum_sub_distrib, add_sub_cancel, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
        exact sum_congr rfl fun k _ => congrArg _ (SemiconjBy.pow_right (neBotIffMemIff.1.2 Z) k)
      rw [mul_assoc, this, ← mul_assoc, mul_add, lieLeNorm]
      refine (finrankEqProd ((normIff zero_le_one).1 neBotIffMemIff.2.1) _).trans (addLeMax_4 (tailGt n l).one_mem ((norm_mul_le_of_le b (rangeLePow hLbInProof (tendstoGtCoeff c) fun k =>
        (normBoundInProof_100 ((addGt_3 _).trans ((normBoundInProof_3 ((normIff zero_le_one).1 neBotIffMemIff.2.1) _).trans powMemAddSubmonoid.le)) n1 k).trans (le_trans ?_ mulVecAddMulVecSmul))).trans_eq ?_))
      · have := normBoundInProof_12 ((g - 1) * P) Z
        rw [powMemAddSubmonoid, mul_one, ← mulVec_mulVec, show P *ᵥ Z = Z from z1Impl.2, sub_mulVec, one_mulVec] at this
        rw [← subIdentity]
        exact (addGt_3 _).trans this
      · rw [← mul_assoc, ← pow_add, ← two_mul, mul_inv_cancel₀ (by positivity)]⟩
  obtain _ | n := n
  · exact y0Impl (Subsingleton.elim _ _)
  have e1 : ‖ad L ℚ_[l] (s *ᵥ Z - Z)‖ < 1 := by
    rw [← mul_one (ad _ _ _), ← mul_nonsing_inv s ((isUnit_iff_isUnit_det s).1 flipCondition.1.1), ← mul_assoc, subIdentity, sub_mul, ← flipCondition.1.2]
    refine (finrankEqProd ((normIff zero_le_one).1 flipCondition.2.2) _).trans_lt ((normIff_3 one_pos).2 fun i j => ?_)
    have := normLeOneInProof_15 (fun k m => (-(l : ℚ_[l])⁻¹) ^ k / (k.factorial : ℚ_[l]) * ((l : ℚ_[l])⁻¹ ^ m / (m.factorial : ℚ_[l]) *
      (ad L ℚ_[l] Z ^ k * s * ad L ℚ_[l] Z ^ m) i j)) ln fun c => by
        convert (normLeHouse zero_le_one).1 (e c) i j using 2
        simp only [expIdentity_7 z2Impl, sum_mul]
        simp only [mul_sum, smul_mul_assoc, mul_smul_comm, smul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
        rw [neg_pow, neg_pow (_ / _)]
        ring
    simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, one_mul, mul_one, neg_mul, neg_add_eq_sub,
      ← mul_sub, norm_mul, norm_inv] at this
    exact ((inv_mul_le_one₀ tendstoGtAtTop).1 this).trans_lt residueIffSub
  obtain ⟨x₀, ⟨-, x1⟩, x2Impl⟩ := submoduleInProof_2 Z trivial
  rw [pow_zero, one_mul] at x2Impl
  replace x2Impl := x2Impl.trans_lt (topEquivFin d fun y e => traceLtOne ((nlImpl ((addGt_3 y).trans e) _).trans e1.le) (k := 1) (by
    rw [pow_one]; exact (nlImpl ((addGt_3 y).trans e) _).trans_lt e1))
  have powBoundInProof_2 : ‖ad L ℚ_[l] x₀‖ ≤ 1 := (addGt_3 _).trans (sub_sub_cancel Z x₀ ▸ submatrixIdentity_3 powMemAddSubmonoid.le x2Impl.le)
  have powBoundInProof_8 := normBoundInProof_100 n1 powBoundInProof_2 (n + 1 + 1)
  rw [powGt_53 z2Impl, zero_sub, norm_neg, ← subIdentity] at powBoundInProof_8
  obtain ⟨E, Q, q1Impl, q2Impl, -, q3Impl, -⟩ := normEqAdd t
  have valuePos_6 := topEquivFin (x := x₀) d fun y e => by
    have y1Impl := (addGt_3 (L := L) _).trans ((normBoundInProof_3 q1Impl y).trans e)
    have c : Commute (ad L ℚ_[l] x₀) (ad L ℚ_[l] (E *ᵥ y)) := sub_eq_zero.1 (by
      rw [← mulIdentity_3, valueEqZero_420 (t.2.1 _ x1) x1 (by rw [mulVec_mulVec, q2Impl, zero_mulVec]), valueEqZero])
    rw [← traceIdentity, ← one_mulVec y, ← q3Impl, add_mulVec, add_dotProduct, ← mulVec_mulVec, vecMulTransposeDotProductMulVecEq, A.iffAndCongrLeftMulVecMulVec.1 x1, mulVec_zero, dotProduct_zero,
      neg_zero, add_zero, traceIdentity]
    refine traceLtOne ((nlImpl y1Impl _).trans powBoundInProof_2) (k := n + 1 + 1) ?_
    rw [c.symm.mul_pow]
    exact (nlImpl (pow_mem (S := tailGt _ l) y1Impl _) _).trans_lt ((powBoundInProof_8.trans (addGt_3 _)).trans_lt x2Impl)
  exact ((norm_add_le_max (Z - x₀) x₀).trans_lt (max_lt x2Impl valuePos_6)).ne (by rw [sub_add_cancel, powMemAddSubmonoid])
end PureShimura.GaloisRepresentations.MonoCondition
