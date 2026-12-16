import P.InvariantKernelsAndNorms.FundamentalDomains.ToAffineIdentity
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.InfDistIsBounded
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMulContinuousConst

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.M
open Matrix Filter Topology PureShimura.L PureShimura.E PureShimura.E.IsRegularIsAdicCompleteCondition
open W (subgroupInProof_4 matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData)
variable {D : Dt} {r M : ℕ} [hr : Fact r.Prime] {α β : FlipCondition D.n ℚ}

theorem denDvdQ {x : ℚ} {q : ℕ} {z : ℤ} (q0 : 0 < q) (h : q * x = z) : x.den ∣ q := by
  have := Rat.den_dvd z q
  rwa [Rat.divInt_eq_div, ← h, Int.cast_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 q0.ne'), Int.natCast_dvd_natCast] at this
theorem mulEqZ_5 {x : ℚ} {q : ℕ} (h : x.den ∣ q) : ∃ z : ℤ, q * x = z :=
  h.elim fun c e => ⟨c * x.num, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]; push_cast; ring⟩
theorem continuousInProof_2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : MatrixMvPolynomialCondition D.n R) : (ad D.L R x).map φ = ad D.L S (φ ∘ x) := by
  ext; simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp]
theorem injectiveCanonicalHeights {n : ℕ} : Function.Injective (canonicalHeights_3 (l := r) (n := n)) := Matrix.map_injective Rat.cast_injective
theorem mulIdentity_96 (a : α ∈ subfieldInProof_2 D r M) (b : β ∈ subfieldInProof_2 D r M) : α * β ∈ subfieldInProof_2 D r M :=
  let ⟨_, c, e⟩ := (detNeAlgebraMap r D M).mul_mem ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
  injectiveCanonicalHeights (r := r) ((map_mul (idealEqFinrank ℚ_[r]) α β).trans e) ▸ c
theorem arithmeticActionEqPow (a : α ∈ subfieldInProof_2 D r M) : ∃ β ∈ subfieldInProof_2 D r M, α * β = 1 := by
  obtain ⟨h, β, B, i, a1, a2, a3, e⟩ := (isUnitIff hr.1.pos).1 a
  have i' : matrixInProof_4 α * matrixInProof_4 β = 1 := by rw [← mulIdentity_4, i, matrixEqOne]
  refine ⟨β, (isUnitIff hr.1.pos).2 ⟨⟨MvPolynomialIsHomogeneousCondition.fderivIdentity h.1 i, (inv_eq_right_inv i' ▸ AutomorphicForms.P.fderivIdentityMulNonsingInv ⟨⟨isUnit_det_of_right_inverse i', matrixIdentity_14 h⟩, h.2⟩).2⟩,
    α, -(B * β), mul_eq_one_comm.1 i, a2, a1, fun p q => neg_mem (a3.mul a2 p q), ?_⟩, i⟩
  rw [← i, e, add_mul, one_mul, smul_mul_assoc, smul_neg, add_neg_cancel_right]
theorem matrixMemSubgroup_2 (addBound : 3 < r) (withLpEqStar : ∀ α (q : ℕ), D.subsemiringDep D α → q.Coprime 3 → IsIntegral ℤ (((q : ℚ) / 3) • (α - 1)) → matrixInProof_6 α ∈ subgroupInProof_4 D)
    (a : α ∈ subfieldInProof_2 D r 3) : matrixInProof_6 α ∈ subgroupInProof_4 D := by
  obtain ⟨j, A, e⟩ := a.2.2
  refine withLpEqStar α (r ^ j) (subsemiringDep_8 a) (((Nat.coprime_primes hr.1 Nat.prime_three).2 addBound.ne').pow_left j) ?_
  rw [div_eq_inv_mul, mul_smul, Nat.cast_pow, e, Nat.cast_ofNat, inv_smul_smul₀ three_ne_zero]
  exact A.isIntegral.map (adjoinEqA ℚ).toIntAlgHom
theorem posLogInProof (a : α ∈ subfieldInProof_2 D r M) {B : ℕ} (constantZeroImpl : B ≠ 0) (h : ‖canonicalHeights_3 (l := r) α‖ ≤ B) : DenMatrixCondition (B * r) α := by
  obtain ⟨-, _, _, -, a1, -⟩ := (isUnitIff hr.1.pos).1 a
  refine ⟨r ^ (Nat.log r B + 1), pow_pos hr.1.pos _, Nat.mul_le_mul_right r (Nat.pow_log_le_self r constantZeroImpl), fun p q =>
    (xEqZ (mul_mem (natCast_mem _ _) (a1 p q)) ?_).elim fun z => denDvdQ (pow_pos hr.1.pos _)⟩
  rw [Rat.cast_mul, norm_mul, Rat.cast_natCast, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_one₀ (pow_pos (Nat.cast_pos.2 hr.1.pos) _)]
  exact ((normLeHouse (Nat.cast_nonneg B)).1 h p q).trans (by exact_mod_cast (Nat.lt_pow_succ_log_self hr.1.one_lt B).le)
theorem canonicalHeights_37 {j : ℕ} {γ : memPts D.n} (m : γ ∈ D.subMembership (3 * r ^ j)) : ‖canonicalHeights_3 (l := r) (isAlgebraicIff γ) - 1‖ ≤ ‖(r : ℚ_[r])‖ ^ j := by
  choose B hB using (((canonicalHeights D _).1 γ).1 m).2
  have e : γ.1 - 1 = ((r : ℤ) ^ j) • ((3 : ℤ) • of B) := Matrix.ext fun p q => (hB p q).trans (by simp; ring)
  rw [show canonicalHeights_3 (isAlgebraicIff γ) = adjoinEqA ℚ_[r] γ.1 from ContinuousOnPiNormIntLeOneTheory.mapMatrixIdentity_9 γ, ← (adjoinEqA ℚ_[r]).map_one, ← map_sub, e, torsionPointsEq, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (nz _)).trans_eq (by simp)
theorem subMembershipPos (addBound : 3 < r) (a : α ∈ subfieldInProof_2 D r 3) {j : ℕ} (h : ‖canonicalHeights_3 (l := r) α - 1‖ < ‖(r : ℚ_[r])‖ ^ j) : ∃ γ ∈ D.subMembership (3 * r ^ j), isAlgebraicIff γ = α := by
  obtain ⟨β, b, i⟩ := arithmeticActionEqPow a
  obtain ⟨-, _, B, -, a1, -, a3, e⟩ := (isUnitIff hr.1.pos).1 a
  obtain ⟨-, _, _, -, b1Impl, -⟩ := (isUnitIff hr.1.pos).1 b
  obtain ⟨v, lieLeNorm, n1, n2Impl⟩ := unfoldInl (h.trans_le (pow_le_one₀ tendstoGtAtTop.le residueIffSub.le))
  obtain rfl : v = canonicalHeights_3 β := (inv_eq_right_inv lieLeNorm).symm.trans (inv_eq_right_inv ((map_mul (idealEqFinrank ℚ_[r]) α β).symm.trans (by rw [i, map_one])))
  choose A hA using fun p q => xEqZ (a1 p q) ((normLeHouse zero_le_one).1 n1 p q)
  choose A' hA' using fun p q => xEqZ (b1Impl p q) ((normLeHouse zero_le_one).1 n2Impl p q)
  obtain rfl : α = adjoinEqA ℚ (of A) := Matrix.ext hA
  obtain rfl : β = adjoinEqA ℚ (of A') := Matrix.ext hA'
  have existsEqNegOfNatSmul : Function.Injective (adjoinEqA ℚ (n := D.n)) := Matrix.map_injective Int.cast_injective
  have i' : of A * of A' = 1 := existsEqNegOfNatSmul (by rw [map_mul, i, map_one])
  have c : ∀ x, adjoinEqA ℚ (ad D.L ℤ x) = ad D.L ℚ (Int.castRingHom ℚ ∘ x) := continuousInProof_2 _
  have iR : adjoinEqA ℝ (of A) * matrixInProof_4 (adjoinEqA ℚ (of A')) = 1 :=
    (congrArg (· * matrixInProof_4 (adjoinEqA ℚ (of A'))) (flipConditionEq (K := ℝ) _).symm).trans ((mulIdentity_4 _ _).symm.trans (by rw [i, matrixEqOne]))
  refine ⟨⟨_, _, i', mul_eq_one_comm.1 i'⟩, ((canonicalHeights D _).1 _).2 ⟨⟨?_, subset_antisymm ?_ ?_⟩, ?_⟩, rfl⟩
  · refine fun x => existsEqNegOfNatSmul ?_
    rw [map_mul, map_mul, c, c, a.1.1]
    exact congrArg (ad D.L ℚ · * _) (funext fun k => (RingHom.map_mulVec _ _ x k).symm)
  · rintro _ ⟨y, m, rfl⟩
    exact Set.mem_of_eq_of_mem (congrArg (· *ᵥ y) (flipConditionEq (K := ℝ) _).symm) (a.1.2 y m)
  · exact fun y m => ⟨_, b.1.2 y m, (mulVec_mulVec y _ _).trans ((congrArg (· *ᵥ y) iR).trans (one_mulVec y))⟩
  intro p q
  have e1 : (((of A - 1 : FlipCondition D.n ℤ) p q : ℤ) : ℚ) = (3 : ℕ) * B p q :=
    congrFun₂ (show adjoinEqA ℚ (of A - 1) = ((3 : ℕ) : ℚ) • B by rw [map_sub, map_one, e, add_sub_cancel_left]) p q
  have e2 := ((normIff_3 (pow_pos tendstoGtAtTop j)).1 h p q).le
  rw [show canonicalHeights_3 (adjoinEqA ℚ (of A)) = adjoinEqA ℚ_[r] (of A) from flipConditionEq _, ← (adjoinEqA ℚ_[r]).map_one, ← map_sub] at e2
  obtain ⟨k, z, e3Impl⟩ := a3 p q
  have cp : ∀ k, IsCoprime ((3 : ℕ) : ℤ) (r ^ k) := fun k =>
    (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes Nat.prime_three hr.1).2 addBound.ne)).pow_right
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (cp j).mul_dvd ((cp k).dvd_of_dvd_mul_left ⟨z, Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, e1, Int.cast_mul, ← e3Impl]; push_cast; ring)⟩) (natDegreeBound e2)

omit hr in
theorem maximalIdealIdentity (num : PrimrecPrimrecRelCondition_2) (tr : FlipClosedCondition) (isHomogeneousIdentity : SubmoduleMatrixAlgebraicCondition_2) {D₀ : Dt} (s₀ : W.IsStarProjectionCondition D₀) {y₀} (hy : y₀ ∈ D₀.X) (n : ℕ) : ∃ d : ℕ, ∀ D ι (X : ℕ),
    W.IsStarProjectionCondition D → D.n ≤ n → W.PrimeMatrixCondition D₀ D ι X X → SecNilIsNilpotentSecData D (2 * (d * X) ^ 2) (aevalIff_2 ι y₀) := by
  obtain ⟨c, c0, num⟩ := num n
  have ev : ∀ m : Fin (n + 1), ∀ᶠ t in 𝓝 y₀, ∀ D ι (X : ℕ), W.IsStarProjectionCondition D → D.n = m → W.PrimeMatrixCondition D₀ D ι X X →
      256 * c * instValuationSubringMax D (aevalIff_2 ι y₀) (aevalIff_2 ι (t - y₀)) < 1 := fun m => by
    by_cases! h : ∀ D ι (X : ℕ), W.IsStarProjectionCondition D → D.n = m → ¬ W.PrimeMatrixCondition D₀ D ι X X
    · exact .of_forall fun _ D ι X a b c => (h D ι X a b c).elim
    obtain ⟨D', ι', X', a', b', c'⟩ := h
    have k : Continuous fun t => aevalIff_2 ι' (t - y₀) := continuous_const.matrix_mulVec (continuous_sub_right y₀)
    filter_upwards [(((k.dotProduct ((continuous_const (y := D'.summableGtExp (aevalIff_2 ι' y₀))).matrix_mulVec k)).const_mul (256 * c : ℝ)).tendsto
      y₀).eventually_lt_const (u := 1) (by simp [aevalIff_2])] with t l D ι X a b d
    obtain ⟨g, g1, g2, -⟩ := isHomogeneousIdentity D₀ D ι D' ι' _ _ _ _ s₀ a a' d c' (b.trans b'.symm)
    have e : ∀ v, g *ᵥ aevalIff_2 ι v = aevalIff_2 ι' v := fun v => (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) g2)
    rwa [← (tr D D' g g1).2.1, e, e]
  obtain ⟨t, ht⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds (eventually_all.2 ev)
  refine ⟨∏ i, (t i).den, fun D ι X sp le toAffinePoint => ⟨toAffinePoint.2.2.2.1 _ hy, fun a a0 => ?_⟩⟩
  replace ht : 256 * c * instValuationSubringMax D (aevalIff_2 ι y₀) (matrixInProof_4 ι *ᵥ (isAdicCompleteIdeal t - y₀)) < 1 := ht ⟨D.n, Nat.lt_succ_of_le le⟩ D ι X sp rfl toAffinePoint
  obtain ⟨⟨q, q0, mvPolynomialGt_2, totalDegreeIffEval⟩, -, -, m, -⟩ := toAffinePoint
  obtain ⟨-, -, -, -, -, -, n1, n2Impl⟩ := num D le _ (m _ hy) _ (m _ hy)
  have pd : ∀ v, v ≠ 0 → 0 < instValuationSubringMax D (aevalIff_2 ι y₀) v := fun v => (yMemPts (m _ hy)).2.dotProduct_mulVec_pos
  have nn : ∀ v, 0 ≤ instValuationSubringMax D (aevalIff_2 ι y₀) v := fun v => (yMemPts (m _ hy)).2.posSemidef.dotProduct_mulVec_nonneg v
  choose u hu using fun i k => mulEqZ_5 (totalDegreeIffEval i k)
  choose w hw using fun k => mulEqZ_5 (Finset.dvd_prod_of_mem (fun i => (t i).den) (Finset.mem_univ k))
  have d0 : 0 < ∏ i, (t i).den := Finset.prod_pos fun i _ => (t i).pos
  generalize ∏ i, (t i).den = d at hw d0 ⊢
  have eT : isAdicCompleteIdeal (zeroLocusGt (of u *ᵥ w)) = (d * q : ℝ) • (aevalIff_2 ι y₀ + matrixInProof_4 ι *ᵥ (isAdicCompleteIdeal t - y₀)) := by
    rw [mulVec_sub, show aevalIff_2 ι y₀ = matrixInProof_4 ι *ᵥ y₀ from rfl, add_sub_cancel, matrixIdentity_8]
    refine funext fun i => (congrArg Rat.cast (show zeroLocusGt (of u *ᵥ w) i = d * q * (ι *ᵥ t) i from ?_)).trans (by simp [isAdicCompleteIdeal])
    simp only [zeroLocusGt, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, of_apply, ← hu, ← hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have mulLeCast : ∀ x : MatrixMvPolynomialCondition D.n ℤ, isAdicCompleteIdeal (zeroLocusGt x) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ isAdicCompleteIdeal (zeroLocusGt x) = (x ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ x : ℤ) := fun x => by
    simp [isAdicCompleteIdeal, zeroLocusGt, isKillingDistinct, mulVec, dotProduct]
  have k1Impl := mulLeCast (ad D.L ℤ (of u *ᵥ w) *ᵥ a)
  rw [show isAdicCompleteIdeal (zeroLocusGt (ad D.L ℤ (of u *ᵥ w) *ᵥ a)) = ad D.L ℝ (isAdicCompleteIdeal (zeroLocusGt (of u *ᵥ w))) *ᵥ isAdicCompleteIdeal (zeroLocusGt a) from funext fun i =>
    (RingHom.map_mulVec ((Rat.castHom ℝ).comp (Int.castRingHom ℚ)) _ a i).trans (by rw [continuousInProof_2]; rfl), eT, matrixMapSmulEq, addIdentity_2, smul_mulVec, add_mulVec,
    mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    traceIdentityTraceMulCommEq (ad D.L ℝ (matrixInProof_4 ι *ᵥ _) *ᵥ _) (ad D.L ℝ (aevalIff_2 ι y₀) *ᵥ _), smul_eq_mul, smul_eq_mul] at k1Impl
  have inlInr_2 := pd (isAdicCompleteIdeal (zeroLocusGt a)) fun e => a0 (funext fun i => by simpa [isAdicCompleteIdeal, zeroLocusGt] using congrFun e i)
  have k2Impl := mulLeCast a
  change 1 ≤ _ * instValuationSubringMax D _ _
  generalize isAdicCompleteIdeal (zeroLocusGt a) = b at k1Impl k2Impl inlInr_2 ⊢
  generalize matrixInProof_4 ι *ᵥ (isAdicCompleteIdeal t - y₀) = v at k1Impl ht
  generalize aevalIff_2 ι y₀ = y at *
  have f : instValuationSubringMax D y b = -(b ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ b) + 2 * ((ad D.L ℝ y *ᵥ b) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ ad D.L ℝ y *ᵥ b) := by
    rw [vecMulTransposeDotProductMulVecEq, instValuationSubringMax, show D.summableGtExp y = -(isKillingDistinct D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) from rfl]
    simp only [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_smul, dotProduct_neg,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast c0
  have b1Impl := abs_le.1 (abs_le_of_sq_le_sq (b := instValuationSubringMax D y b / 16) ((n2Impl _ _).2.trans ((mul_le_mul ((n2Impl y b).1.trans
    (mul_le_mul_of_nonneg_right n1 inlInr_2.le)) (n2Impl v b).1 (nn _) (by positivity)).trans (by nlinarith [mul_pos inlInr_2 inlInr_2]))) (by positivity))
  have b2Impl := abs_le.1 ((abs_le_of_sq_le_sq ((n2Impl _ _).2.trans_eq (sq _).symm) (nn _)).trans ((n2Impl v b).1.trans
    (mul_le_mul_of_nonneg_right (show instValuationSubringMax D y v ≤ 1 / 16 by nlinarith [nn v]) inlInr_2.le)))
  have s0 : (0 : ℝ) < (d * q) ^ 2 := by positivity
  have z : (0 : ℝ) < (2 * ((ad D.L ℤ (of u *ᵥ w) *ᵥ a) ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ ad D.L ℤ (of u *ᵥ w) *ᵥ a) - (d * q) ^ 2 * (a ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ a) : ℤ) := by
    push_cast; rw [← k1Impl, ← k2Impl]; nlinarith
  have z1Impl := (Int.cast_one_le_of_pos (R := ℝ) (Int.cast_pos.1 z))
  have l : ((d : ℝ) * q) ^ 2 ≤ (d * X) ^ 2 := by gcongr
  push_cast at z1Impl ⊢
  rw [← k1Impl, ← k2Impl] at z1Impl
  nlinarith

end PureShimura.InvariantKernel.M
