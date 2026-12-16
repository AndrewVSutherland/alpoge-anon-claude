import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SubmatrixMulEquivSubmatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.R
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (PowLePowRightOneLeTwoCondition CardCondition subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open mvPolynomialInProof_2 (starIdentity_3)
variable {D : Dt} {g B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x y : MatrixMvPolynomialCondition D.n ℝ} {B₀ : FrameMatrix D.L D.y₀}

theorem submonoidEnd_12 (h : submonoidEnd_2 D l r τ B q) {B' : ℕ} (k : B ≤ B') : submonoidEnd_2 D l r τ B' q := by
  obtain ⟨⟨a1, a2, a3, a4Impl, ackBound_2⟩, b, ⟨ζ, Z, c1, c2, c3Impl⟩, d⟩ := h
  exact ⟨⟨a1, a2, a3.imp fun _ e => ⟨e.1, e.2.1.trans k, e.2.2⟩, fun i => (a4Impl i).imp fun _ e => ⟨e.1, e.2.1.trans k, e.2.2⟩, ackBound_2⟩, b,
    ⟨ζ, Z, c1, fun A a => ⟨(c2 A a).1.trans (Nat.cast_le.2 k), (c2 A a).2⟩, c3Impl⟩, fun y hy v f => ⟨(d y hy v f).1, fun e =>
      ((d y hy v f).2 e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 k) (submoduleCardGtLe hy.1 v))⟩⟩
theorem matrixIdentity_305 : matrixInProof_49 (J (Fin g) ℤ) = J (Fin g) ℂ := Matrix.map_J _ (Int.castRingHom ℂ)
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
theorem matrixIdentity_426 (A : Matrix ι ι ℤ) : (matrixInProof_49 A)ᴴ = (matrixInProof_49 A)ᵀ := Matrix.ext fun i j => map_intCast (starRingEnd ℂ) (A j i)
theorem detIdentity_3 {K M : Matrix ι ι ℂ} (e : Mᴴ * K * M = K) {F F' G G' : Matrix ι d ℂ} {u u' : Matrix d d ℂ} (a : M * F = F' * u)
    (b : M * G = G' * u') : (G'ᴴ * K * F').det * u.det * star u'.det = (Gᴴ * K * F).det := by
  rw [← det_conjTranspose, ← det_mul, mul_comm, ← det_mul, Matrix.mul_assoc, ← a, ← Matrix.mul_assoc, ← Matrix.mul_assoc u'ᴴ,
    ← conjTranspose_mul, ← b, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Gᴴ, Matrix.mul_assoc Gᴴ, e]
theorem toSubringInProof_6 {H : Matrix ι ι ℂ} (h : ContinuousDifferentiableCondition comapIffValuation_2.toSubring H) : ContinuousDifferentiableCondition comapIffValuation_2.toSubring (noncommRing H) :=
  fun i j => mul_mem (comapIffValuation_2.inv_mem (ofNat_mem comapIffValuation_2 2)) (sub_mem (h.mul h i j) (h i j))
theorem matrixMembership_49 {H : Matrix ι ι ℂ} (h : ContinuousDifferentiableCondition comapIffValuation_2.toSubring H) (M : Matrix ι ι ℤ) : (noncommRing H * matrixInProof_49 M * noncommRing H + (1 - noncommRing H)).det ∈ comapIffValuation_2 :=
  ContinuousDifferentiableCondition.det (S := comapIffValuation_2.toSubring) fun i j => add_mem (((toSubringInProof_6 h).mul (matrixInProof_284 _ M)).mul (toSubringInProof_6 h) i j)
    (sub_mem (map_one (matrixInProof_49 (ι := ι)) ▸ matrixInProof_284 _ 1 i j) (toSubringInProof_6 h i j))
end

section
variable (h : submonoidEnd_2 D l r τ B q) (hB : IsFrame D.L D.y₀ D.y₀ B₀) {𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ} {p b : ℕ} {C : ℂ} (P : addSubmonoidInProof l τ B₀ p b 𝒥 C)
  (hy : y ∈ subgroupRingAut D (matrixInProof_6 l))
include hB
theorem matrixEqArithmeticAction_2 {γ : memPts D.n} (a : γ ∈ D.subMembership 3) (hx : x ∈ D.X) : ∃ u : Matrix (Fin (W.existsFderivContDiff D)) (Fin (W.existsFderivContDiff D)) ℂ,
    matrixInProof_49 γ.1 * starIdentity_3 D B₀ x = starIdentity_3 D B₀ (arithmeticAction γ x) * u ∧ u.det = D.castGt (adjoinEqA D γ) x :=
  starIdentityIdentity_2 hB hx (AutomorphicForms.P.mulEqArithmeticAction (subgroupEquiv_2 a)).1 ((AutomorphicForms.P.mulEqArithmeticAction (subgroupEquiv_2 a)).2.2 x hx)
theorem starIdentityIdentity_4 {γ : memPts D.n} (a : γ ∈ D.subMembership 3) (hx : x ∈ D.X) (hy : y ∈ D.X) : ((starIdentity_3 D B₀ (arithmeticAction γ y))ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B₀ (arithmeticAction γ x)).det *
    D.castGt (adjoinEqA D γ) x * star (D.castGt (adjoinEqA D γ) y) = ((starIdentity_3 D B₀ y)ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B₀ x).det := by
  obtain ⟨u, u1, primrecGtUnpair⟩ := matrixEqArithmeticAction_2 hB a hx
  obtain ⟨u', ofRealInv_2, hDivisors⟩ := matrixEqArithmeticAction_2 hB a hy
  rw [← primrecGtUnpair, ← hDivisors]
  exact detIdentity_3 (by rw [matrixIdentity_426]; exact idealIdentityIdentity_4 (subgroupEquiv_2 a)) u1 ofRealInv_2
theorem castGtNeZero {γ : memPts D.n} (a : γ ∈ D.subMembership 3) (hx : x ∈ D.X) : D.castGt (adjoinEqA D γ) x ≠ 0 :=
  right_ne_zero_of_mul (left_ne_zero_of_mul ((starIdentityIdentity_4 hB a hx hx).trans_ne (starIdentityDistinct hB hx).1))
omit hB in
theorem aevalIdentity_100 (a : PrImpl h 3) (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) : matrixInProof_49 a.1.2.1 * matrixInProof_37 (τ x) = matrixInProof_37 (τ (arithmeticAction a.1.1 x)) * SiegelModularVarieties.den a.1.2.1 (τ x) := by
  rw [a.2.2.2.2 x hx, matrixIdentity_846 _ (mvPolynomialPolynomial_3 h hx)]
include P hy
theorem aevalIdentity_3 : ∃ φ : PrImpl h 3 →* ℂ, ∀ a, φ a * star (φ a) = 1 ∧ ∀ x ∈ subgroupRingAut D (matrixInProof_6 l),
    𝒥 (arithmeticAction a.1.1 x) * (SiegelModularVarieties.den a.1.2.1 (τ x)).det ^ b = φ a * (D.castGt (adjoinEqA D a.1.1) x ^ p * 𝒥 x) := by
  have fx : ∀ a : PrImpl h 3, ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), arithmeticAction a.1.1 x ∈ subgroupRingAut D (matrixInProof_6 l) := fun a x => arithmeticActionMemMatrix_2 a.2.1 a.2.2.2.1
  have j0Impl : ∀ a : PrImpl h 3, ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), D.castGt (adjoinEqA D a.1.1) x ^ p * 𝒥 x ≠ 0 := fun a x hx =>
    mul_ne_zero (pow_ne_zero _ (castGtNeZero hB a.2.1 hx.1)) (P.2 x hx).1
  obtain ⟨χ, c0⟩ : ∃ χ : PrImpl h 3 → MatrixMvPolynomialCondition D.n ℝ → ℂ, ∀ a, ∀ x ∈ subgroupRingAut D (matrixInProof_6 l),
      𝒥 (arithmeticAction a.1.1 x) * (SiegelModularVarieties.den a.1.2.1 (τ x)).det ^ b = χ a x * (D.castGt (adjoinEqA D a.1.1) x ^ p * 𝒥 x) :=
    ⟨fun a x => 𝒥 (arithmeticAction a.1.1 x) * (SiegelModularVarieties.den a.1.2.1 (τ x)).det ^ b / (D.castGt (adjoinEqA D a.1.1) x ^ p * 𝒥 x),
      fun a x hx => (div_mul_cancel₀ _ (j0Impl a x hx)).symm⟩
  have c1 : ∀ a, ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), χ a x * star (χ a y) = 1 := fun a x hx => by
    have k2Impl := detIdentity_3 (K := J (Fin g) ℂ) (by
      rw [matrixIdentity_426, ← SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_75, ← matrixIdentity_305, ← map_mul, ← map_mul, SymplecticGroup.mem_iff'.1 a.1.2.2]) (aevalIdentity_100 h a hx) (aevalIdentity_100 h a hy)
    have e1 := (P.2 _ (fx a x hx)).2 _ (fx a y hy)
    have e2 := (P.2 x hx).2 y hy
    have e3Impl := congrArg star (c0 a y hy)
    have e4 := grpOverNeZero h hx hy
    rw [(inlInr_3 (mvPolynomialPolynomial_3 h hy).1).1, (inlInr_3 (mvPolynomialPolynomial_3 h (fx a y hy)).1).1] at k2Impl
    rw [← matrixEqZero_34] at e4
    simp only [star_mul', star_pow] at e3Impl
    refine mul_right_cancel₀ (mul_ne_zero P.1 (pow_ne_zero b e4)) ?_
    nth_rw 1 [← e2]
    rw [← k2Impl, ← starIdentityIdentity_4 hB a.2.1 hx.1 hy.1]
    linear_combination (SiegelModularVarieties.den a.1.2.1 (τ x)).det ^ b * star (SiegelModularVarieties.den a.1.2.1 (τ y)).det ^ b * e1 -
      ((starIdentity_3 D B₀ (arithmeticAction a.1.1 y))ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B₀ (arithmeticAction a.1.1 x)).det ^ p * (star (𝒥 (arithmeticAction a.1.1 y)) *
        star (SiegelModularVarieties.den a.1.2.1 (τ y)).det ^ b * c0 a x hx + χ a x * (D.castGt (adjoinEqA D a.1.1) x ^ p * 𝒥 x) * e3Impl)
  have c2 : ∀ a, ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), χ a x = χ a y := fun a x hx =>
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (c1 a y hy)) ((c1 a x hx).trans (c1 a y hy).symm)
  have c3Impl : ∀ a a', χ (a * a') y = χ a y * χ a' y := fun a a' => mul_right_cancel₀ (j0Impl (a * a') y hy) (by
    rw [← c0 _ y hy, Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, intermediateFieldEqTop_5, (((zmultiplesInProof g).2.1 a'.1.2).2 _ (mvPolynomialPolynomial_3 h hy)).2,
      ← a'.2.2.2.2 y hy, show adjoinEqA D (a.1.1 * a'.1.1) = adjoinEqA D a.1.1 * adjoinEqA D a'.1.1 from idealIdentityIdentity_2 _ _, AutomorphicForms.P.castGtIdentity continuousContinuous comapIdentityConnectedComponentIn hy.1
        (AutomorphicForms.P.mulEqArithmeticAction (subgroupEquiv_2 a'.2.1)).1 ((AutomorphicForms.P.mulEqArithmeticAction (subgroupEquiv_2 a'.2.1)).2.2 y hy.1), det_mul, ← c2 a _ (fx a' y hy)]
    linear_combination (SiegelModularVarieties.den a'.1.2.1 (τ y)).det ^ b * c0 a _ (fx a' y hy) +
      χ a (arithmeticAction a'.1.1 y) * D.castGt (adjoinEqA D a.1.1) (arithmeticAction a'.1.1 y) ^ p * c0 a' y hy)
  exact ⟨⟨⟨fun a => χ a y, mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (c1 1 y hy)) (by rw [← c3Impl, one_mul, one_mul])⟩, c3Impl⟩,
    fun a => ⟨c1 a y hy, fun x hx => (c0 a x hx).trans (congrArg (· * _) (c2 a x hx))⟩⟩
theorem comapAlgebraMap_2 (s1 : ContinuousDifferentiableCondition comapIffValuation_2.toSubring (homogeneousComponentEqBind D.L (comapIdentity y))) (s2 : ContinuousDifferentiableCondition comapIffValuation_2.toSubring (I • matrixInProof_12 (ofRealIdentity (τ y)))) (a : PrImpl h 3)
    (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) : 𝒥 (arithmeticAction a.1.1 x) * (SiegelModularVarieties.den a.1.2.1 (τ x)).det ^ b = D.castGt (adjoinEqA D a.1.1) x ^ p * 𝒥 x := by
  obtain ⟨φ, c⟩ := aevalIdentity_3 h hB P hy
  have g2 := grpOverNeZero_2 (mvPolynomialPolynomial_3 h hy)
  rw [← matrixEqZero_34] at g2
  have p1 := (comapIdentityIdentity_2 D y).symm.trans (starIdentityDistinct hB hy.1).2
  have p2 := matrixIdentity_253 (mvPolynomialPolynomial_3 h hy)
  generalize homogeneousComponentEqBind D.L (comapIdentity y) = H, I • matrixInProof_12 (ofRealIdentity (τ y)) = H' at s1 s2 p1 p2
  have ofNatCond : ∀ a : PrImpl h 3, φ a * (noncommRing H * matrixInProof_49 a.1.1.1 * noncommRing H + (1 - noncommRing H)).det ^ p = (noncommRing H' * matrixInProof_49 a.1.2.1 * noncommRing H' + (1 - noncommRing H')).det ^ b ∧
      (noncommRing H' * matrixInProof_49 a.1.2.1 * noncommRing H' + (1 - noncommRing H')).det ^ b ≠ 0 := fun a => by
    obtain ⟨u, u1, primrecGtUnpair⟩ := matrixEqArithmeticAction_2 hB a.2.1 hy.1
    have f := arithmeticActionMemMatrix_2 a.2.1 a.2.2.2.1 hy
    have e1 := detIdentity_34 (starIdentityDistinct hB hy.1).1 p1 (matrixInProof_49 a.1.1.1)
    have e2 := detIdentity_34 g2 p2 (matrixInProof_49 a.1.2.1)
    have e3Impl := grpOverNeZero h f hy
    rw [← matrixEqZero_34] at e3Impl
    rw [u1, ← Matrix.mul_assoc _ _ u, det_mul _ u, primrecGtUnpair] at e1
    rw [aevalIdentity_100 h a hy, ← Matrix.mul_assoc (matrixInProof_36 _), det_mul] at e2
    refine ⟨mul_right_cancel₀ (mul_ne_zero P.1 (pow_ne_zero b g2)) ?_, pow_ne_zero _ (left_ne_zero_of_mul (e2.trans_ne
      (mul_ne_zero e3Impl (((zmultiplesInProof g).2.1 _).2 _ (mvPolynomialPolynomial_3 h hy)).1)))⟩
    nth_rw 1 [← (P.2 y hy).2 y hy]
    rw [mul_left_comm _ C, ← mul_pow, e2, mul_mul_mul_comm, ← mul_pow, e1]
    linear_combination (SiegelModularVarieties.den a.1.2.1 (τ y)).det ^ b * (P.2 _ f).2 y hy -
      star (𝒥 y) * ((starIdentity_3 D B₀ y)ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B₀ (arithmeticAction a.1.1 y)).det ^ p * (c a).2 y hy
  have u0 := fun a => right_ne_zero_of_mul ((ofNatCond a).1.trans_ne (ofNatCond a).2)
  have g1 := pow_mem (detMembership_2 (A := fun m : ℤ => matrixInProof_49 (a ^ m).1.1.1) (powMembership_41 ((Units.coeHom _).comp ((MonoidHom.fst _ _).comp
    (PrImpl h 3).subtype)) (γ := a) (((canonicalHeights D 3).1 _).1 a.2.1).2) (noncommRing H) (noncommRing H) (1 - noncommRing H)) p
  have continuousLinearMapInProof := pow_mem (detMembership_2 (A := fun m : ℤ => matrixInProof_49 (a ^ m).1.2.1) (powMembership_41 ((Submonoid.subtype _).comp ((MonoidHom.snd _ _).comp
    (PrImpl h 3).subtype)) (γ := a) a.2.2.1) (noncommRing H') (noncommRing H') (1 - noncommRing H')) b
  have i := detNePow (left_ne_zero_of_mul_eq_one (c a).1) (Function.ne_iff.2 ⟨0, u0 (a ^ (0 : ℤ))⟩) g1 (Set.mem_of_eq_of_mem
    (funext fun m => (congrArg (· * _) (map_zpow φ a m).symm).trans (ofNatCond (a ^ m)).1) continuousLinearMapInProof)
  have z : φ a ∈ comapIffValuation_2 := Set.mem_of_eq_of_mem (eq_div_of_mul_eq (u0 a) (ofNatCond a).1)
    (comapIffValuation_2.div_mem (pow_mem (matrixMembership_49 s2 _) b) (pow_mem (matrixMembership_49 s1 _) p))
  have := small i fun σ => by
    have := normEqStar z σ
    rw [(c a).1, map_one, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
    rw [map_div₀, map_sub, map_one, map_ofNat, norm_div, Complex.norm_ofNat, div_lt_one three_pos]
    linarith [norm_sub_le (σ (φ a)) 1, norm_one (α := ℂ)]
  rw [(c a).2 x hx, sub_eq_zero.1 ((div_eq_zero_iff.1 this).resolve_right three_ne_zero), one_mul]
end

theorem onePosOneMul_2 (k : ModelClosedConditionCondition) (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (nu : PrimrecPrimrecRelCondition_2) (morSubalgebraEndGt : MemPtsSubMembershipCondition) (mvPolynomialInProof_15 : ContainsSpecialLinearCardCondition_4) (sp : PosDefSubmoduleCondition) (polynomialMvPolynomial : SubsemiringDepMatrixCondition) (topEquivFin : SubsemiringDepAevalIffCondition_2) : FixedLocusForms.SubmonoidEndMatrixCondition := fun n g =>
  ⟨1, one_pos, fun D l r τ B q p b 𝒥 C n1 s1 h a _ C0 e => by
    rw [one_mul, one_mul, pow_one]
    refine ⟨⟨a, differentiableAtGtTop h k⟩, ⟨C, C0, e⟩, fun γ m δ c1 c2 c3Impl x hx => ?_⟩
    replace h := submonoidEnd_12 h (Nat.le_add_right B (isKillingDistinct D.L ℤ).det.natAbs)
    have k1Impl : |(isKillingDistinct D.L ℤ).det| ≤ (B + (isKillingDistinct D.L ℤ).det.natAbs : ℕ) := by push_cast; omega
    obtain ⟨B₀, hB⟩ := AutomorphicForms.P.fieldIdentity (D := D)
    obtain ⟨C', P⟩ := existsAddSubmonoid h hB k a C0 e
    obtain ⟨y, hy, Z, -, s⟩ := (commuteRefl polynomialMvPolynomial topEquivFin n g q).choose_spec D l r τ _ n1 s1 k1Impl h x hx
    obtain ⟨_, _, _, -, t⟩ := (mvPolynomialEqAeval_2 fractionRingAlgebraMap nu morSubalgebraEndGt mvPolynomialInProof_15 sp n g q).choose_spec D l r τ _ n1 s1 k1Impl h
    obtain ⟨_, _, -, t1, t2⟩ := (t Z _ le_rfl).2 y hy s
    exact comapAlgebraMap_2 h hB P hy t1.1 t2.1 ⟨(γ, δ), m, c1, c2, c3Impl⟩ hx⟩

end PureShimura.InvariantKernel.R
