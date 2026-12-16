import P.SiegelSubdomainBounds.SubdomainZilberPink.SubringIdentity
import P.SiegelModularVarieties.UniformOptimalBounds.BlockDiagonalToBlocksFromBlocks

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B
open Matrix PureShimura PureShimura.L
open SymplecticEmbeddingZilberPink (UniformlyEncardCondition)
open SymplecticEmbeddingZilberPink.B (continuousLinearMapProj_2 lowOnePoint mulIdentity_146 injectiveInProof_30 matrixIdentity_208 commuteInProof_5 commuteInProof_14 toRIdentity_6 toRIdentity_8)
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 ofRealIdentity toR matrixInProof_33 SubringIsHomogeneousOneData coefficientNormInProof_2 submoduleIdentityLie)
open SiegelOptimalBounds (ContainsSpecialLinearImpl E Le)
open SiegelOptimalBounds.U.IdealInjectiveCondition (φ iffMulIdentityMapMul coeffIdentityMapZero finProdFinEquivIdentity injectiveInProof_66 mulMembership_4 coeffMembershipOfRealGt e2)
variable {D : Dt} {g m R : ℕ} (c : UniformlyEncardCondition D.L D.y₀ g m) {x y v : MatrixMvPolynomialCondition D.n ℝ} {σ : Pt g}

theorem normLeBoundedContinuousFunction {e : FlipCondition D.n ℝ} (i : e * e = e) (h : ∀ x, e * ad D.L ℝ x = ad D.L ℝ x * e) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    e *ᵥ x + (1 - e) *ᵥ y ∈ D.X := by
  have h' : ∀ x, (1 - e) * ad D.L ℝ x = ad D.L ℝ x * (1 - e) := fun x => by rw [sub_mul, mul_sub, h, one_mul, mul_one]
  have k : ∀ x ∈ D.X, e *ᵥ x + (1 - e) *ᵥ y ∈ pts D.L := fun x hx => by
    obtain ⟨a1, a2⟩ := yMemPts hx
    obtain ⟨b1Impl, b2Impl⟩ := yMemPts hy
    have ha := h x
    have hb := h y
    have t := mulIdentity_603 h
    rw [pts, Set.mem_setOf, addIdentity_2, mulIdentity_622 h, mulIdentity_622 h']
    generalize ad D.L ℝ x = a, ad D.L ℝ y = b, isKillingDistinct D.L ℝ = κ at *
    have m : ∀ a b a' b' : FlipCondition D.n ℝ, e * a = a * e → e * b = b * e →
        (e * a + (1 - e) * b) * (e * a' + (1 - e) * b') = e * (a * a') + (1 - e) * (b * b') := fun a b a' b' p q => by
      linear_combination (norm := noncomm_ring) (i * (a - b) - e * p - (1 - e) * q) * (a' - b')
    refine ⟨by rw [pow_three, m a b a b ha hb, m a b _ _ ha hb, ← pow_three, ← pow_three, a1, b1Impl, mul_neg, mul_neg, neg_add], ?_⟩
    have f : -(κ * (1 + (2 : ℝ) • (e * a + (1 - e) * b) ^ 2)) = eᴴ * -(κ * (1 + (2 : ℝ) • a ^ 2)) * e +
        (1 - e)ᴴ * -(κ * (1 + (2 : ℝ) • b ^ 2)) * (1 - e) := by
      rw [sq, m a b a b ha hb, conjTranspose_sub, conjTranspose_one, conjTranspose_eq_transpose_of_trivial]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) t * ((1 + (2 : ℝ) • a ^ 2) * e - (1 + (2 : ℝ) • b ^ 2) * (1 - e)) + (2 : ℝ) • (κ * (i + i * a ^ 2 +
        i * b ^ 2 - e * (ha * a + a * ha) + (1 - e) * (hb * b + b * hb)))
    have p1 := a2.posSemidef.conjTranspose_mul_mul_same e
    have p2 := b2Impl.posSemidef.conjTranspose_mul_mul_same (1 - e)
    rw [f]
    refine .of_dotProduct_mulVec_pos (p1.add p2).1 fun v v0 => ?_
    have q : ∀ Q A : FlipCondition D.n ℝ, star v ⬝ᵥ (Aᴴ * Q * A) *ᵥ v = star (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v := fun Q A => by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    rw [add_mulVec, dotProduct_add]
    by_cases z : e *ᵥ v = 0
    · exact add_pos_of_nonneg_of_pos (p1.dotProduct_mulVec_nonneg v) (q _ _ ▸ b2Impl.dotProduct_mulVec_pos (by
        rwa [sub_mulVec, one_mulVec, z, sub_zero]))
    · exact add_pos_of_pos_of_nonneg (q _ _ ▸ a2.dotProduct_mulVec_pos z) (p2.dotProduct_mulVec_nonneg v)
  exact (connectedComponentInEqPtsEq hy).le ((isPreconnected_connectedComponentIn.image (fun x => e *ᵥ x + (1 - e) *ᵥ y) (Continuous.continuousOn
    ((continuous_const.matrix_mulVec continuous_id).add continuous_const))).subset_connectedComponentIn
    ⟨y, hy, by simp [sub_mulVec]⟩ (by rintro _ ⟨x, hx, rfl⟩; exact k x hx) ⟨x, hx, rfl⟩)

theorem totalDegreeEqAeval (hy : y ∈ D.X) (o : c.subringMvPolynomial_3 σ y) (p : v ∈ D.pp y) (v0 : v ≠ 0) {a : ℝ} (e : subringIdentity c ℝ *ᵥ v = a • v) :
    ∃ i k : ℕ, 0 < i ∧ i ≤ g + g ∧ 0 < k ∧ k ≤ 5 * D.n ∧ a = i / k := by
  obtain ⟨s, t, u, f, -, traceEqZero⟩ := lieInProof_9 _ D.L y (yMemPts hy) v ((lieInProof_6 D y hy).2.1.ge p)
  have st : ∀ z, ∀ x ∈ LinearMap.eqLocus (subringIdentity c ℝ).mulVecLin (a • LinearMap.id),
      Lie.colIdentity D.L ℝ z x ∈ LinearMap.eqLocus (subringIdentity c ℝ).mulVecLin (a • LinearMap.id) := fun z x (h : subringIdentity c ℝ *ᵥ x = a • x) =>
    show subringIdentity c ℝ *ᵥ ad D.L ℝ z *ᵥ x = a • ad D.L ℝ z *ᵥ x by rw [mulVec_mulVec, subringIdentityIdentity_27, ← mulVec_mulVec, h, mulVec_smul]
  obtain ⟨i⟩ : Nonempty (Fin s) := not_isEmpty_iff.1 fun _ => v0 (f.sum.trans (Finset.sum_of_isEmpty _))
  replace traceEqZero : subringIdentity c ℝ *ᵥ u i = a • u i := traceEqZero _ (fun x _ => st x) (st y) e i
  obtain ⟨-, u0, u1, primrecGtUnpair⟩ := f.pos i
  generalize u i = w at traceEqZero u0 u1 primrecGtUnpair
  have j := ((coefficientNormInProof_2 g).1 _ o.1.1).1
  have h1 := SymplecticEmbeddingZilberPink.U.polynomialMvPolynomial coefficientNormInProof_2 o w
  have h2 := matrixIdentity_208 c y w
  have k := congrArg (continuousLinearMapProj_2 ℝ c) primrecGtUnpair
  rw [show (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ w = -w from lieIff_2.1 u1, map_neg, neg_neg] at h1
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, mulIdentity_146, mulIdentity_146 c w (_ *ᵥ y), mulVecDotProductEq, map_neg] at k
  rw [← o.2] at h2
  have analyticAtGtPolynomial : continuousLinearMapProj_2 ℝ c w * ofRealIdentity σ = -(ofRealIdentity σ * continuousLinearMapProj_2 ℝ c w) := by
    linear_combination (norm := noncomm_ring) j * continuousLinearMapProj_2 ℝ c w * ofRealIdentity σ - ofRealIdentity σ * h1
  rw [show continuousLinearMapProj_2 ℝ c (ad D.L ℝ y *ᵥ w) = -(continuousLinearMapProj_2 ℝ c w * ofRealIdentity σ) by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (analyticAtGtPolynomial - h2), neg_neg] at k
  have powBoundInProof : (4 : ℝ) • continuousLinearMapProj_2 ℝ c w ^ 3 = continuousLinearMapProj_2 ℝ c w := by
    generalize ofRealIdentity σ = J, continuousLinearMapProj_2 ℝ c w = A at k j analyticAtGtPolynomial
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 : ℝ) • A ^ 3 - A) * j - (k + (3 : ℝ) • (A * A * analyticAtGtPolynomial) - A * analyticAtGtPolynomial * A) * J
  have β : (4 : ℝ) • ad D.L ℝ w ^ 5 + ad D.L ℝ w = (5 : ℝ) • ad D.L ℝ w ^ 3 := mulVec_injective (funext fun x => injectiveInProof_30 c (by
    simp only [add_mulVec, smul_mulVec, pow_succ, pow_zero, one_mul, ← mulVec_mulVec, map_add, map_smul, mulIdentity_146]
    generalize continuousLinearMapProj_2 ℝ c w = A, continuousLinearMapProj_2 ℝ c x = X at powBoundInProof
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) A * A * powBoundInProof * X - powBoundInProof * X - (5 : ℝ) • (A * powBoundInProof * X * A) - (10 : ℝ) • (A * A * X * powBoundInProof) +
      (10 : ℝ) • (powBoundInProof * X * A * A) + (5 : ℝ) • (A * X * powBoundInProof * A) - X * powBoundInProof * A * A + X * powBoundInProof))
  have t0 := coeffIdentity_73 c w w
  rw [← subringIdentityIdentity_29, ← mulVec_mulVec, traceEqZero, mulVec_smul, dotProduct_smul, traceIdentity, smul_eq_mul] at t0
  have A0Impl : continuousLinearMapProj_2 ℝ c w ≠ 0 := fun z => u0 (injectiveInProof_30 c (z.trans (map_zero _).symm))
  generalize continuousLinearMapProj_2 ℝ c w = A, ad D.L ℝ w = B at powBoundInProof β t0 A0Impl
  have t1 := SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.finrankEqA_2 (e := (4 : ℝ) • (A * A)) (by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (4 : ℝ) • (powBoundInProof * A))
  have t2 := SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.finrankEqA_2 (e := (4 / 3 : ℝ) • B ^ 4 - (1 / 3 : ℝ) • (B * B)) (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 / 9 : ℝ) • B ^ 3 + (1 / 3 : ℝ) • B) * β)
  have t3Impl := SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.finrankEqA_2 (e := (16 / 3 : ℝ) • (B * B) - (16 / 3 : ℝ) • B ^ 4) (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((64 / 9 : ℝ) • B ^ 3 - (16 / 3 : ℝ) • B) * β)
  have tendstoGtAtTop : ((4 : ℝ) • (A * A)).rank ≠ 0 := fun z => A0Impl (by
    have : ((4 : ℝ) • (A * A)).mulVecLin = 0 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z)
    rw [← powBoundInProof, pow_three', ← smul_mul_assoc, toLin'.map_eq_zero_iff.1 this, zero_mul])
  have r1 := rank_le_card_width ((4 : ℝ) • (A * A))
  have r2 := rank_le_width ((4 / 3 : ℝ) • B ^ 4 - (1 / 3 : ℝ) • (B * B))
  have addBound := rank_le_width ((16 / 3 : ℝ) • (B * B) - (16 / 3 : ℝ) • B ^ 4)
  simp only [trace_sub, trace_smul, smul_eq_mul, Fintype.card_sum, Fintype.card_fin] at t1 t2 t3Impl r1
  generalize Matrix.rank ((4 : ℝ) • (A * A)) = i, Matrix.rank (_ - (1 / 3 : ℝ) • (B * B)) = k₁ at *
  generalize Matrix.rank (_ - (16 / 3 : ℝ) • B ^ 4) = k₂ at *
  have q : a * (4 * k₁ + k₂ : ℕ) = i := by push_cast; linear_combination t1 + 4 * t0 - a * (4 * t2 + t3Impl)
  have mvPolynomialInProof : ((4 * k₁ + k₂ : ℕ) : ℝ) ≠ 0 := right_ne_zero_of_mul (q.trans_ne (Nat.cast_ne_zero.2 tendstoGtAtTop))
  exact ⟨i, _, by omega, r1, Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 mvPolynomialInProof), by omega, eq_div_of_mul_eq mvPolynomialInProof q⟩

theorem continuousLinearMapProj {n : ℕ} {Q T G : FlipCondition n ℝ} (C : subalgebraValuationSubring Q T) {l : ℝ} (h : (T - l • 1) * (T - l • 1) * G * ((T - l • 1) * (T - l • 1)) =
    (T - l • 1) * (T - l • 1)) : 1 - (T - l • 1) * G * (T - l • 1) = C.E l := by
  have e : T - l • 1 = C.F (id - l • 1) := by rw [map_sub, C.id, map_smul, map_one]
  have k : C.F (id - l • 1)⁻¹ * ((T - l • 1) * (T - l • 1)) = T - l • 1 := by
    rw [e, ← map_mul, ← map_mul]
    exact congrArg _ (funext fun x => (mul_assoc _ _ _).symm.trans (inv_mul_mul_self _))
  refine C.ext' fun a _ v ev => ?_
  have n : (T - l • 1) *ᵥ v = (a - l) • v := by rw [sub_mulVec, ev, smul_mulVec, one_mulVec, sub_smul]
  generalize T - l • 1 = ν at h k n
  by_cases z : a = l
  · rw [sub_mulVec, ← mulVec_mulVec, n, ← z, C.vIdentity_9 ev, sub_self, zero_smul, mulVec_zero, sub_zero, one_mulVec]
  · rw [C.valueEqZero_187 ev z, ← smul_eq_zero_iff_right (sub_ne_zero.2 z), ← mulVec_smul, ← n, mulVec_mulVec, show (1 - ν * G * ν) * ν = 0 by
      linear_combination (norm := noncomm_ring) k * G * ν * ν - C.F (id - l • 1)⁻¹ * h - k, zero_mulVec]
theorem injectiveMatrix_3 {n : ℕ} {A B : FlipCondition n ℚ} (h : matrixInProof_4 A = matrixInProof_4 B) : A = B := Matrix.map_injective Rat.cast_injective h
variable {c}
theorem evalEqZero_3 (lin : CardCondition_2) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) (n : CondSuccCondition D R) (s : MatrixCondition_22 c R) : ∃ j ≤ E 1 R, ∃ (ε : Fin j → FlipCondition D.n ℚ) (q : ℕ), 0 < q ∧ q ≤ E 1 R ∧
    (∀ i, matrixInProof_4 (ε i) * matrixInProof_4 (ε i) = matrixInProof_4 (ε i) ∧ (∀ x, matrixInProof_4 (ε i) * ad D.L ℝ x = ad D.L ℝ x * matrixInProof_4 (ε i)) ∧ ∀ a b, matrixInProof_38 (E 5 R) (ε i a b)) ∧
    (∀ x, (∀ i, ε i *ᵥ x = 0) → x = 0) ∧ ∀ y ∈ D.X, ∀ v ∈ D.pp y, ∑ i, subringIdentity c ℝ *ᵥ matrixInProof_4 (ε i) *ᵥ v = (q : ℝ) • v := by
  classical
  have b := n.1
  have n1 := n.2.1.1
  have l : Fintype.card (Fin D.n) ≤ R := by simpa using n1
  obtain ⟨Q, q1Impl, q2Impl⟩ : ∃ Q : Finset ℚ, Q.card ≤ (g + g) * (5 * D.n) ∧ ∀ a, a ∈ Q ↔
      ∃ i k : ℕ, 0 < i ∧ i ≤ g + g ∧ 0 < k ∧ k ≤ 5 * D.n ∧ a = i / k :=
    ⟨(Finset.Ioc 0 (g + g) ×ˢ Finset.Ioc 0 (5 * D.n)).image fun p => p.1 / p.2, Finset.card_image_le.trans (by simp), fun a => by
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ioc, Prod.exists, and_assoc, eq_comm]⟩
  have x1 : Le 1 R (g + g) := .add (.subInProof_2 s.1) (.subInProof_2 s.1)
  have x2Impl : Le 1 R (5 * D.n) := .mul .ackBound (.subInProof_2 n1)
  have : ∀ a : Q, ∃ (μ : ℕ) (e : FlipCondition D.n ℚ), 0 < μ ∧ μ ≤ (g + g).factorial * (5 * D.n) ∧ μ * a.1 = (g + g).factorial ∧ ProjectiveVarietiesCondition_4 10 (E 4 R) e ∧
      ∀ y (C : subalgebraValuationSubring (matrixInProof_17 D.L y) (subringIdentity c ℝ)), matrixInProof_4 e = C.E a.1 := fun ⟨a, ha⟩ => by
    obtain ⟨i, k, i0, i1Impl, mvPolynomialInProof, k1Impl, e⟩ := (q2Impl a).1 ha
    obtain ⟨μ, hμ⟩ := Nat.dvd_factorial i0 i1Impl
    have ν : ProjectiveVarietiesCondition_4 13 (E 2 R) (subringIdentity c ℚ - a • 1) := (subringIdentity_20 lin n s).intermediateFieldGt (ProjectiveVarietiesCondition_4.smul (.subInProof_2 (matrixIffNatAbs.2 ⟨i, k, Nat.le_add_right_of_le i1Impl, mvPolynomialInProof,
      Nat.le_add_left_of_le k1Impl, by simpa using e⟩) (SiegelOptimalBounds.up (SiegelOptimalBounds.integralBoundEqMin b (x1.add x2Impl).mono))) .ackMembership)
    obtain ⟨G, g1, g2⟩ := lin _ _ (E 3 R) _ (b.E 3) (SiegelOptimalBounds.cardLeMinpoly 3 l) (SiegelOptimalBounds.cardLeMinpoly 3 l) fun x y => (ν.mul (b.E 2) (SiegelOptimalBounds.cardLeMinpoly 2 l) ν x y).polynomialIdentity_2 b
    have ν' : ProjectiveVarietiesCondition_4 0 (E 4 R) (subringIdentity c ℚ - a • 1) := fun x y => .subInProof_2 ((ν x y).polynomialIdentity_2 b) (SiegelOptimalBounds.up le_rfl)
    have valueNeZero_2 : 0 < μ := Nat.pos_of_mul_pos_left (hμ ▸ Nat.factorial_pos _)
    rw [SiegelOptimalBounds.addIdentity_3] at g2
    refine ⟨μ * k, 1 - (subringIdentity c ℚ - a • 1) * G * (subringIdentity c ℚ - a • 1), by positivity, Nat.mul_le_mul (hμ ▸ Nat.le_mul_of_pos_left _ i0) k1Impl,
      by simp only [hμ, e]; push_cast; field_simp, ProjectiveVarietiesCondition_4.ackMembership.intermediateFieldGt ((ν'.mul (b.E 4) (SiegelOptimalBounds.cardLeMinpoly 4 l) fun x y => .subInProof_2 (g2 x y) le_rfl).mul (b.E 4)
        (SiegelOptimalBounds.cardLeMinpoly 4 l) ν'.mono), fun y C => ?_⟩
    have r : matrixInProof_4 (subringIdentity c ℚ - a • 1) = subringIdentity c ℝ - (a : ℝ) • 1 := by
      rw [← matrixEqSubringIdentity]
      ext i j
      simp only [matrixInProof_4, map_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
      split_ifs <;> simp
    replace g1 := congrArg matrixInProof_4 g1
    simp only [mulIdentity_4, r] at g1
    rw [← continuousLinearMapProj C g1, ← r, ← mulIdentity_4, ← mulIdentity_4, ← matrixEqOne]
    exact Matrix.map_sub _ Rat.cast_sub _ _
  choose μ e valueNeZero_2 μ1 μ2 e1 e2 using this
  have e0 : matrixInProof_4 (1 - ∑ a, e a) = 1 - ∑ a, matrixInProof_4 (e a) := by
    rw [← matrixEqOne]; ext; simp only [matrixInProof_4, map_apply, Matrix.sub_apply, Matrix.sum_apply, Rat.cast_sub, Rat.cast_sum]
  have traceEqZero := fun y (hy : y ∈ D.X) => mulEqOneCommMatrix (matrixPosDef (yMemPts hy)) (subringIdentityEqMatrix_2 c y)
  obtain ⟨C⟩ := traceEqZero _ AutomorphicForms.P.mvPolynomialEqSum
  have eeImpl : ∀ a a', matrixInProof_4 (e a) * matrixInProof_4 (e a') = if a = a' then matrixInProof_4 (e a) else 0 := fun a a' => mulVec_injective (funext fun v => by
    change _ *ᵥ v = _ *ᵥ v
    rw [← mulVec_mulVec, e2 a _ C, e2 a' _ C]
    split_ifs with h
    · rw [h, C.vIdentity_9 (C.mulVecMulVecSmulMulVecEq _ v)]
    · rw [C.valueEqZero_187 (C.mulVecMulVecSmulMulVecEq _ v) fun o => h (Subtype.ext (Rat.cast_injective o.symm)), zero_mulVec])
  have singleIdentity : ∀ a x, matrixInProof_4 (e a) * ad D.L ℝ x = ad D.L ℝ x * matrixInProof_4 (e a) := fun a x => by
    rw [e2 a _ C]
    exact C.mapDomainEqDegree C (φ := id) (fun a _ v h => by rw [mulVec_mulVec, subringIdentityIdentity_27, ← mulVec_mulVec, h, mulVec_smul, id]) _
  have isAdicCompleteIdeal : Le 2 R (Fintype.card Q) := (x1.mul x2Impl).lamInProof_2 (by simpa using q1Impl)
  let π := (Fintype.equivFin (Option (Σ a : Q, Fin (μ a)))).symm
  refine ⟨_, SiegelOptimalBounds.integralBoundEqMin b ?_, fun i => (π i).elim (1 - ∑ a, e a) fun p => e p.1, (g + g).factorial, Nat.factorial_pos _,
    SiegelOptimalBounds.integralBoundEqMin b x1.primrecGtFactorial.mono, fun i => ?_, fun x h => ?_, fun y hy v p => ?_⟩
  · simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]
    exact Le.add (Le.mprInProof isAdicCompleteIdeal.mono fun a _ => ((x1.primrecGtFactorial.mul x2Impl.mono).lamInProof_2 (μ1 a)).mono) .ackBound
  · beta_reduce
    obtain _ | p := π i
    · refine ⟨?_, fun x => ?_, fun x y => (ProjectiveVarietiesCondition_4.ackMembership.intermediateFieldGt (ProjectiveVarietiesCondition_4.mprInProof (b.E 4) (SiegelOptimalBounds.up (SiegelOptimalBounds.integralBoundEqMin b isAdicCompleteIdeal.mono)) e1) x y).polynomialIdentity_2 b⟩ <;>
        rw [Option.elim, e0]
      · simp [sub_mul, mul_sub, Finset.sum_mul_sum, eeImpl]
      · simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, singleIdentity, one_mul, mul_one]
    · exact ⟨(eeImpl _ _).trans (if_pos rfl), singleIdentity _, fun x y => (e1 _ x y).polynomialIdentity_2 b⟩
  · have h0 := h (π.symm none)
    have h1 := fun a => h (π.symm (some ⟨a, 0, valueNeZero_2 a⟩))
    simp only [π.apply_symm_apply, Option.elim] at h0 h1
    simpa [sub_mulVec, sum_mulVec, h1] using h0
  obtain ⟨C⟩ := traceEqZero y hy
  obtain ⟨σ, o⟩ := on g _ m _ _ c D.mem y hy
  have hvImpl : ∑ a, matrixInProof_4 (e a) *ᵥ v = v := by
    rw [← C.sumEqV v]
    simp only [mulVec_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases z : C.E a *ᵥ v = 0
    · simp [z]
    obtain ⟨i, k, i0, i1Impl, mvPolynomialInProof, k1Impl, r⟩ := totalDegreeEqAeval c hy o (C.adjoinLeSubmodule (by
      rintro _ ⟨x, rfl⟩
      exact ⟨subringIdentity c ℝ *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, subringIdentityIdentity_27]⟩) _ v p) z (C.mulVecMulVecSmulMulVecEq a v)
    have r' : a = ((i / k : ℚ) : ℝ) := by rw [r]; push_cast; rfl
    rw [Finset.sum_eq_single ⟨_, (q2Impl _).2 ⟨i, k, i0, i1Impl, mvPolynomialInProof, k1Impl, rfl⟩⟩ (fun a' _ d => by
      rw [e2 a' _ C, C.valueEqZero_187 (C.mulVecMulVecSmulMulVecEq _ v) fun o => d (Subtype.ext (Rat.cast_injective (o.symm.trans r')))]) (by simp), e2 _ _ C, ← r',
      C.vIdentity_9 (C.mulVecMulVecSmulMulVecEq _ v)]
  rw [π.sum_comp fun o => subringIdentity c ℝ *ᵥ matrixInProof_4 (o.elim (1 - ∑ a, e a) fun p => e p.1) *ᵥ v, Fintype.sum_option, Fintype.sum_sigma]
  simp only [Option.elim, e0, sub_mulVec, one_mulVec, sum_mulVec, hvImpl, sub_self, mulVec_zero, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  conv_rhs => rw [← hvImpl, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [e2 a _ C, C.mulVecMulVecSmulMulVecEq, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  exact congrArg (· • _) (by exact_mod_cast μ2 a)
theorem traceIdentity_63 {j : ℕ} (A : Fin j → matrixSymplecticGroup g ℝ) : (φ ℝ A).trace = ∑ i, (A i).trace := by
  rw [← trace_blockDiagonal]
  exact (e2 g j).symm.sum_comp fun p => blockDiagonal A p p
theorem ProjectiveVarietiesCondition_4.φ {j k : ℕ} {A : Fin j → matrixSymplecticGroup g ℚ} (h : ∀ i, ProjectiveVarietiesCondition_4 k R (A i)) : ProjectiveVarietiesCondition_4 k R (φ ℚ A) := fun x y => by
  obtain ⟨⟨p, i⟩, rfl⟩ := (e2 g j).surjective x
  obtain ⟨⟨q, i'⟩, rfl⟩ := (e2 g j).surjective y
  rw [finProdFinEquivIdentity]
  exact subgroupInProof_24.computableGt_2 _ (h i p q)

theorem sumBoundExistsPowLtOfLtOne (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) : CardConditionSubmonoidEndCondition_4 := fun lin commuteRefl D g m c R n s => by
  obtain ⟨j, j1Impl, ε, q, q0, q1Impl, h1, h2, h3⟩ := evalEqZero_3 lin on n s
  obtain ⟨y, u, ⟨hy, u1, primrecGtUnpair⟩, wittVector⟩ := commuteRefl D R n
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 primrecGtUnpair
  choose τ hτ using fun i => on g _ m _ _ c D.mem _ (normLeBoundedContinuousFunction (h1 i).1 (h1 i).2.1 AutomorphicForms.P.mvPolynomialEqSum hy)
  have b := n.1
  have l := SiegelOptimalBounds.cardLeMinpoly 5 (show Fintype.card (Fin D.n) ≤ R by simpa using n.2.1.1)
  have i1Impl : ∀ i, ε i * ε i = ε i := fun i => injectiveMatrix_3 (by rw [mulIdentity_4, (h1 i).1])
  have i2Impl : ∀ i x, ε i * ad D.L ℚ x = ad D.L ℚ x * ε i := fun i x => injectiveMatrix_3 (by rw [mulIdentity_4, mulIdentity_4, ← matrixIdentity_12, (h1 i).2.1])
  have colIdentity : ∀ (e e' : FlipCondition D.n ℚ) x x', (∀ x, e * ad D.L ℚ x = ad D.L ℚ x * e) → (∀ x, e' * ad D.L ℚ x = ad D.L ℚ x * e') →
      ad D.L ℚ (e *ᵥ x) *ᵥ e' *ᵥ x' = (e * e') *ᵥ ad D.L ℚ x *ᵥ x' := fun e e' x x' p p' => by
    rw [mulIdentity_622 p, mulVec_mulVec, mul_assoc, ← p', ← mul_assoc, mulVec_mulVec]
  have i3Impl : ∀ i x, (1 - ε i) * ad D.L ℚ x = ad D.L ℚ x * (1 - ε i) := fun i x => by rw [sub_mul, mul_sub, i2Impl, one_mul, mul_one]
  obtain ⟨P, W, p1, p2, p3Impl⟩ : ∃ (P : Fin (m + D.n) → MatrixMvPolynomialCondition D.n ℚ) (W : Fin (m + D.n) → MatrixMvPolynomialCondition m ℚ), (∀ k l, ad D.L ℚ (P k) *ᵥ P l = 0) ∧
      (∀ k, (∀ i, subgroupInProof_24 0 (E 5 R) (P k i)) ∧ ∀ i, subgroupInProof_24 0 (E 5 R) (W k i)) ∧
      ∃ t : MatrixMvPolynomialCondition (m + D.n) ℝ, ∑ k, t k • isAdicCompleteIdeal (P k) = (2 : ℝ) • y ∧ ∑ k, t k • isAdicCompleteIdeal (W k) = c.t :=
    ⟨Fin.append 0 u, Fin.append (fun k i => if i = k then 1 else 0) 0, fun k l => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [valueEqZero, u1],
      fun k => by
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp only [Fin.append_left, Fin.append_right]
        exacts [⟨fun _ => .computableGt_2 False .ackMembership, fun _ => .computableGt_2 _ .ackMembership⟩, ⟨fun i => .subInProof_2 (wittVector k i) le_rfl, fun _ => .computableGt_2 False .ackMembership⟩],
      Fin.append c.t ((2 : ℝ) • a), by rw [← ha]; ext i; simp [Fin.sum_univ_add, isAdicCompleteIdeal, Finset.mul_sum, mul_assoc], by
        ext i; simp [Fin.sum_univ_add, isAdicCompleteIdeal, apply_ite]⟩
  obtain ⟨t, t1, t2⟩ := p3Impl
  have sp : ∀ x w, SubringIsHomogeneousOneData (continuousLinearMapProj_2 ℚ c x + lowOnePoint ℚ c w) := fun x w => SymplecticEmbeddingZilberPink.B.toSubringInProof_3 c submoduleIdentityLie _ ((SymplecticEmbeddingZilberPink.B.addIff_7 c _).2 ⟨x, w, rfl⟩)
  have smImpl : ∀ x : MatrixMvPolynomialCondition D.n ℚ, ∑ k, x k • φ ℚ (fun i => continuousLinearMapProj_2 ℚ c (ε i *ᵥ Pi.single k 1)) = φ ℚ fun i => continuousLinearMapProj_2 ℚ c (ε i *ᵥ x) := fun x => by
    simp only [← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, ← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ' x]
  have sr : ∀ x : MatrixMvPolynomialCondition D.n ℝ, ∑ k, x k • (φ ℚ fun i => continuousLinearMapProj_2 ℚ c (ε i *ᵥ Pi.single k 1)).map (Rat.cast : ℚ → ℝ) =
      φ ℝ fun i => continuousLinearMapProj_2 ℝ c (matrixInProof_4 (ε i) *ᵥ x) := fun x => by
    simp only [coeffIdentityMapZero _ (Rat.cast : ℚ → ℝ) Rat.cast_zero, ← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, show ∀ z, (continuousLinearMapProj_2 ℚ c z).map Rat.cast = continuousLinearMapProj_2 ℝ c (isAdicCompleteIdeal z) from toRIdentity_6 c, ← map_smul, ← map_sum]
    exact congrArg _ (funext fun k => by simp [isAdicCompleteIdeal, matrixInProof_4, mulVec, dotProduct, Pi.single_apply, mul_comm])
  have cm : ∀ (A B : Fin j → MatrixMvPolynomialCondition D.n ℚ) w w', (∀ i, ad D.L ℚ (A i) *ᵥ B i = 0) → φ ℚ (fun i => continuousLinearMapProj_2 ℚ c (A i) + lowOnePoint ℚ c w) *
      φ ℚ (fun i => continuousLinearMapProj_2 ℚ c (B i) + lowOnePoint ℚ c w') = φ ℚ (fun i => continuousLinearMapProj_2 ℚ c (B i) + lowOnePoint ℚ c w') * φ ℚ fun i => continuousLinearMapProj_2 ℚ c (A i) + lowOnePoint ℚ c w :=
    fun A B w w' h => by
      rw [← map_mul, ← map_mul]
      exact congrArg _ (funext fun i => sub_eq_zero.1 ((SymplecticEmbeddingZilberPink.B.addIdentity_90 c _ _ _ _).trans (by rw [h, map_zero])))
  have hs : ∀ {κ : Type} [Fintype κ] {k} {x : κ → ℚ} {A : κ → matrixSymplecticGroup g ℚ}, Fintype.card κ ≤ E 5 R → (∀ i, subgroupInProof_24 k (E 5 R) (x i)) →
      (∀ i a b, matrixInProof_38 R (A i a b)) → ProjectiveVarietiesCondition_4 (k + 4) (E 5 R) (∑ i, x i • (A i).map (Rat.cast : ℚ → ℚ)) := fun l p p' =>
    ProjectiveVarietiesCondition_4.mprInProof (b.E 5) l fun i => ProjectiveVarietiesCondition_4.smul (p i) fun _ _ => .subInProof_2 (p' i _ _) (SiegelOptimalBounds.rBound _ _)
  have he : ∀ i, ProjectiveVarietiesCondition_4 0 (E 5 R) (ε i) := fun i x y => .subInProof_2 ((h1 i).2.2 x y) le_rfl
  refine ⟨j * g, m + D.n, ⟨fun k => φ ℚ fun i => continuousLinearMapProj_2 ℚ c (ε i *ᵥ Pi.single k 1),
    fun k => φ ℚ fun i => continuousLinearMapProj_2 ℚ c ((1 - ε i) *ᵥ P k) + lowOnePoint ℚ c (W k), t, SiegelOptimalBounds.U.fromBlocksIdentity τ, Fintype.linearIndependent_iff.2 fun x h =>
      congrFun (h2 x fun i => injectiveInProof_30 c ((congrFun (injectiveInProof_66 _ ((smImpl x).symm.trans (h.trans (map_zero _).symm))) i).trans (map_zero _).symm)),
    fun k l => ?_, fun k => (iffMulIdentityMapMul _).2 fun i => by simpa using sp _ 0, fun k => (iffMulIdentityMapMul _).2 fun i => sp _ _,
    fun k => ⟨fun l => by
      simpa only [map_zero, add_zero] using cm _ (fun i => ε i *ᵥ Pi.single l 1) (W k) 0 fun i => by
        rw [colIdentity _ _ _ _ (i3Impl i) (i2Impl i), sub_mul, one_mul, i1Impl, sub_self, zero_mulVec],
      fun l => cm _ _ _ _ fun i => by rw [colIdentity _ _ _ _ (i3Impl i) (i3Impl i), p1, mulVec_zero]⟩,
    mulMembership_4 fun i => (hτ i).1.1, (((coefficientNormInProof_2 _).1 _ (mulMembership_4 fun i => (hτ i).1.1)).2.2.2.2 _).2 ?_⟩, q, q0, SiegelOptimalBounds.up q1Impl,
    ⟨SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 b (.mul (.subInProof_2 j1Impl) (.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 1 s.1)))), SiegelOptimalBounds.up (SiegelOptimalBounds.integralBoundEqMin b (.add (.subInProof_2 s.2.1) (.subInProof_2 n.2.1.1))),
      fun k x y => logHeightBound_2 ((ProjectiveVarietiesCondition_4.φ (fun i => hs l (fun x => subgroupInProof_24.mprInProof (b.E 5) (.subInProof_2 l) fun z => (he i x z).mul (by
        rw [Pi.single_apply]; exact .computableGt_2 _ .ackMembership)) s.2.2.1) x y).polynomialIdentity_2 b) (SiegelOptimalBounds.up le_rfl),
      fun k x y => logHeightBound_2 ((ProjectiveVarietiesCondition_4.φ (fun i => (hs l (fun x => subgroupInProof_24.mprInProof (b.E 5) (.subInProof_2 l) fun z => (ProjectiveVarietiesCondition_4.ackMembership.intermediateFieldGt (he i) x z).mul
        ((p2 k).1 z).mono) s.2.2.1).add (hs (SiegelOptimalBounds.cardLeMinpoly 5 (by simpa using s.2.1)) (p2 k).2 s.2.2.2).mono) x y).polynomialIdentity_2 b) (SiegelOptimalBounds.up le_rfl)⟩,
    fun y hy v p => ?_⟩
  · rw [smImpl fun s => D.L.c k s l, ← map_mul, ← map_mul, ← map_sub]
    refine congrArg _ (funext fun i => (mulIdentity_146 c _ _).symm.trans (congrArg _ ?_))
    rw [colIdentity _ _ _ _ (i2Impl i) (i2Impl i), i1Impl, matrixIdentity_13, matrixInProof_14, Fintype.linearCombination_apply_single, one_smul, mulVec_single_one]
    rfl
  · rw [coeffMembershipOfRealGt fun i => (hτ i).1.1, sr]
    simp only [coeffIdentityMapZero _ (Rat.cast : ℚ → ℝ) Rat.cast_zero, ← map_smul, ← map_sum, ← map_add]
    refine congrArg _ (funext fun i => ?_)
    have r : matrixInProof_4 (1 - ε i) = 1 - matrixInProof_4 (ε i) := matrixEqOne ▸ Matrix.map_sub _ Rat.cast_sub _ _
    simp only [(hτ i).2, SymplecticEmbeddingZilberPink.B.cardEqAdd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, show ∀ z w, (continuousLinearMapProj_2 ℚ c z + lowOnePoint ℚ c w).map Rat.cast =
      continuousLinearMapProj_2 ℝ c (isAdicCompleteIdeal z) + lowOnePoint ℝ c (isAdicCompleteIdeal w) from fun z w => (SymplecticEmbeddingZilberPink.B.toRIdentity_4 _ _).trans (congrArg₂ (· + ·) (toRIdentity_6 c z) (toRIdentity_8 c w)), smul_add,
      Finset.sum_add_distrib, ← matrixIdentity_8, r, map_add]
    simp only [← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, t1, t2, add_assoc]
  · rw [SymplecticEmbeddingZilberPink.UniformlyEncardCondition.matrixZMod, sr, sq, ← map_mul, traceIdentity_63, ← smul_eq_mul (q : ℝ), ← dotProduct_smul, ← mulVec_smul, ← h3 y hy v p, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : matrixInProof_4 (ε i) *ᵥ subringIdentity c ℝ *ᵥ matrixInProof_4 (ε i) *ᵥ v = subringIdentity c ℝ *ᵥ matrixInProof_4 (ε i) *ᵥ v := injectiveLieAlgebra D.mem (by
      rw [mulIdentity_622 (h1 i).2.1, (h1 i).2.1, mulIdentity_622 (subringIdentityIdentity_27 c), mulIdentity_622 (h1 i).2.1, (h1 i).2.1, mul_assoc, mul_assoc, (h1 i).1])
    rw [Pi.mul_apply, ← coeffIdentity_73, ← subringIdentityIdentity_29, ← mulVec_mulVec, ← vecMul_transpose (matrixInProof_4 (ε i)) v, ← dotProduct_mulVec, vecMul_transpose,
      mulVec_mulVec _ _ (isKillingDistinct D.L ℝ), mulIdentity_603 (h1 i).2.1, ← mulVec_mulVec, e]

end PureShimuraBounds.B
