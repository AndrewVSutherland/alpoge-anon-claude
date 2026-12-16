import P.InvariantKernelsAndNorms.RootOfUnityAverages.Matrix
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.TendstoUniformlyOnHasSum
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.Std
open Matrix Complex Filter Topology PureShimura.InvariantKernel
open W (idealEqLog matrixInProof_6 aevalIff_2 DenMatrixCondition SecNilIsNilpotentSecData subgroupRingAut submoduleResidueField subgroupInProof_4 idealMvPolynomial_8 SubmoduleIsSaturatedCondition IsStarProjectionCondition PrimeMatrixCondition matrixInProof_7 submoduleAddSubmonoid)
open AutomorphicForms (adjoinEqA BasisAevalIdentityCondition StarCastGtCondition)
open L (idealIdentity)
open L (mulIdentity_4 matrixEqOne matrixIdentity_14 canonicalHeights idealIdentityIdentity)
open W (TrdegOverCondition_2)
open AutomorphicForms.P (idealIdentity_19 arithmeticActionMembership normLeC connectedComponentInEqCastGtEq)
variable {D₀ D D' : Dt} {γ : memPts D.n} {x y : MatrixMvPolynomialCondition D.n ℝ} {l t α : FlipCondition D.n ℚ} {B Z : ℕ}

theorem matrixIdentity_984 {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ} {N X : ℕ} (b : PrimeMatrixCondition D₀ D' ι' N X) {t₀ : FlipCondition D₀.n ℚ}
    {t' : FlipCondition D'.n ℚ} {g : Matrix (Fin D.n) (Fin D'.n) ℝ} (a : t * ι = ι * t₀ ∧ ∀ ω ∈ TrdegOverCondition_2 D, ω * t = t * ω)
    (a' : t' * ι' = ι' * t₀ ∧ ∀ ω ∈ TrdegOverCondition_2 D', ω * t' = t' * ω) (e : g * matrixInProof_4 ι' = matrixInProof_4 ι)
    (h : ∀ ω ∈ TrdegOverCondition_2 D', ∃ ω' ∈ Submodule.span ℝ (matrixInProof_6 '' TrdegOverCondition_2 D), g * matrixInProof_6 ω = ω' * g) : matrixInProof_4 t * g = g * matrixInProof_4 t' := by
  have k := b.2.2.2.2.2.trans ((Submodule.span_le (p := LinearMap.ker ((matrixInProof_4 t * g - g * matrixInProof_4 t').mulVecLin.restrictScalars ℚ ∘ₗ
      (Algebra.linearMap ℚ ℝ).compLeft _))).2 (by
    rintro _ ⟨ω, x, w, rfl⟩
    obtain ⟨ω', w', e'⟩ := h ω w
    have c : ω' * matrixInProof_4 t = matrixInProof_4 t * ω' := (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ (matrixInProof_4 t))
      (LinearMap.mulLeft ℝ (matrixInProof_4 t)))).2 (Set.forall_mem_image.2 fun z m => (mulIdentity_4 z t).symm.trans
        ((congrArg matrixInProof_4 (a.2 z m)).trans (mulIdentity_4 t z))) w'
    change (matrixInProof_4 t * g - g * matrixInProof_4 t') *ᵥ isAdicCompleteIdeal (ω *ᵥ ι' *ᵥ x) = 0
    rw [mulVec_mulVec, show isAdicCompleteIdeal ((ω * ι') *ᵥ x) = matrixInProof_4 (ω * ι') *ᵥ isAdicCompleteIdeal x from funext fun i => by simp [isAdicCompleteIdeal, matrixInProof_4, mulVec, dotProduct],
      mulVec_mulVec, Matrix.sub_mul, Matrix.mul_assoc g, ← mulIdentity_4, ← Matrix.mul_assoc t', ← a'.2 ω w, Matrix.mul_assoc ω, a'.1,
      mulIdentity_4, mulIdentity_4, mulIdentity_4, Matrix.mul_assoc, ← Matrix.mul_assoc g, ← Matrix.mul_assoc g, show g * matrixInProof_4 ω = _ from e',
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc g, e, ← mulIdentity_4, ← a.1, mulIdentity_4, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c, sub_self, zero_mulVec]))
  refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
  have : (matrixInProof_4 t * g - g * matrixInProof_4 t') *ᵥ isAdicCompleteIdeal (Pi.single j 1) = 0 := k (Submodule.mem_top (x := Pi.single j 1))
  rw [show isAdicCompleteIdeal (Pi.single j 1) = Pi.single j 1 from funext fun i => by by_cases e : i = j <;> simp [isAdicCompleteIdeal, e], mulVec_single_one] at this
  exact congrFun this i
theorem matrixEqOne_52 (a : D.subsemiringDep D l) (e : l * l = 1) : StarCastGtCondition D (matrixInProof_6 l) ∧ matrixInProof_6 l * matrixInProof_6 l = 1 :=
  have k := (mulIdentity_4 l l).symm.trans ((congrArg matrixInProof_4 e).trans matrixEqOne)
  ⟨⟨⟨isUnit_det_of_right_inverse k, matrixIdentity_14 a.2.2⟩, a.2.2.2⟩, k⟩
theorem derivationEqTop (cn : BasisAevalIdentityCondition) (tr : FlipClosedCondition) (gp : IsHomogeneousAevalCondition) (st : SubmoduleIsSaturatedCondition) (isHomogeneousIdentity : SubmoduleMatrixAlgebraicCondition_2) (toAffinePoint : ContainsSpecialLinearAevalIff) {η : ℝ} (hValuePos_3 : 0 < η) :
    FinrankConditionDimCondition fun c D _ y t => ∃ c₁ ≤ c, matrixInProof_34 c₁ η D y fun i => matrixInProof_6 (t i) := fun D₀ y₀ t₀ C n => by
  have : ∀ m, ∃ c, ∀ D ι X t, IsStarProjectionCondition D → D.n = m → PrimeMatrixCondition D₀ D ι X X → matrixInProof_7 D ι t₀ t → matrixInProof_34 c η D (aevalIff_2 ι y₀) fun i => matrixInProof_6 (t i) := fun m => by
    by_cases h : ∃ D ι X t, IsStarProjectionCondition D ∧ D.n = m ∧ PrimeMatrixCondition D₀ D ι X X ∧ matrixInProof_7 D ι t₀ t
    swap
    · exact ⟨0, fun D ι X t a b c d => absurd ⟨D, ι, X, t, a, b, c, d⟩ h⟩
    obtain ⟨D', ι', X', t', a, rfl, b, d⟩ := h
    obtain ⟨_, _, -, toAffinePoint⟩ := toAffinePoint D₀ y₀ t₀ C D'.n
    obtain ⟨-, ⟨hy, -⟩, b1Impl, b2Impl⟩ := toAffinePoint D' ι' X' t' a le_rfl b d
    obtain ⟨c, hc⟩ := existsMatrix_17 cn tr gp st (normLeC hy) (fun i => matrixInProof_6 (t' i)) hValuePos_3 (fun i => let r := matrixEqOne_52 (b2Impl i).1 (b2Impl i).2.1
      ⟨⟨r.1.1, fun y m => (connectedComponentInEqCastGtEq hy).ge (r.1.2 y ((connectedComponentInEqCastGtEq hy).le m))⟩, r.2, (b2Impl i).2.2.1⟩) b1Impl
    refine ⟨c, fun D ι X t a' e b' d' => ?_⟩
    obtain ⟨g, g1, g2, continuousLinearMapInProof⟩ := isHomogeneousIdentity D₀ D' ι' D ι _ _ _ _ C.existsMvPolynomialIdeal.1 a a' b b' e.symm
    have k : g *ᵥ aevalIff_2 ι' y₀ = aevalIff_2 ι y₀ := (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y₀) g2)
    exact k ▸ hc D g _ ⟨g1.1, g1.2.1, g1.2.2.1, k.symm ▸ b'.2.2.2.1 _ C.existsMvPolynomialIdeal.2.2.2⟩ fun i => matrixIdentity_984 b (d' i) (d i) g2 continuousLinearMapInProof
  choose c hc using this
  exact ⟨(Finset.range (n + 1)).sup c, (), trivial, fun D ι X t a l b d => ⟨_, Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l)),
    hc _ D ι X t a rfl b d⟩⟩

theorem subgroupEquiv_2 (h : γ ∈ D.subMembership 3) : ArithmeticActionCondition_2 D.L D.y₀ γ := (((canonicalHeights D 3).1 γ).1 h).1
theorem matrixEqIdealIdentity (γ : memPts D.n) : matrixInProof_4 (isAlgebraicIff γ) = idealIdentity ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem castRingHomMemSubgroup (withLpEqStar : SubsemiringDepCoprimeCondition) (s : IsStarProjectionCondition D) (h : γ ∈ D.subMembership 3) : idealIdentity ℝ γ ∈ subgroupInProof_4 D := by
  choose A hA using (((canonicalHeights D 3).1 γ).1 h).2
  exact matrixEqIdealIdentity γ ▸ withLpEqStar D _ 1 s ((canonicalHeights D 3).2 γ (subgroupEquiv_2 h)) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [isAlgebraicIff, Matrix.one_apply, this])
theorem matrixMulIdentity (gp : IsHomogeneousAevalCondition) (h : γ ∈ D.subMembership 3) (g : idealIdentity ℝ γ ∈ subgroupInProof_4 D) (m : KInProof D B t l) : KInProof D B t (isAlgebraicIff γ * l * isAlgebraicIff γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, q, q0, q1Impl, a3⟩, e⟩ := m
  have k := ((gp D).2.2.1 _ g).2.2 _ a2
  rw [← matrixEqIdealIdentity, show matrixInProof_6 α = matrixInProof_4 α from rfl, ← mulIdentity_4] at k
  refine ⟨isAlgebraicIff γ * α, ⟨⟨(rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (idealIdentityIdentity γ).1)).trans a1.1, rfl,
    L.MvPolynomialIsHomogeneousCondition.mul (L.idealIdentityIdentity_3 (subgroupEquiv_2 h)) a1.2.2.1, ((gp D).2.2.1 _ k).1.2⟩, k, q, q0, q1Impl, fun i j => ?_⟩, by
      rw [mul_assoc, ← mul_assoc (isAlgebraicIff γ⁻¹), show isAlgebraicIff γ⁻¹ * isAlgebraicIff γ = 1 from (idealIdentityIdentity γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
  rw [mul_apply]
  exact Finset.sum_induction _ (fun r : ℚ => r.den ∣ q) (fun a b p p' => (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd p p'))
    (one_dvd q) fun p _ => (Rat.mul_den_dvd _ _).trans (by simpa [isAlgebraicIff] using a3 p j)
theorem valueNonneg_24 (h : y ∈ D.X) (v : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ instValuationSubringMax D y v := (AutomorphicForms.P.mvPolynomialEqAeval h).2.posSemidef.dotProduct_mulVec_nonneg v
theorem mulLeMulOfNonnegRightCastLe_3 {Z' : ℕ} (h : SecNilIsNilpotentSecData D Z y) (l : Z ≤ Z') : SecNilIsNilpotentSecData D Z' y :=
  ⟨h.1, fun a n => (h.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (valueNonneg_24 h.1 _))⟩
theorem arithmeticActionInProof_15 (h : γ ∈ D.subMembership 3) (m : SecNilIsNilpotentSecData D Z y) : SecNilIsNilpotentSecData D Z (arithmeticAction γ y) := ⟨arithmeticActionMembership (subgroupEquiv_2 h) m.1, fun a n => by
  have e : γ.1 *ᵥ γ⁻¹.1 *ᵥ a = a := by rw [mulVec_mulVec, γ.mul_inv, one_mulVec]
  have := m.2 (γ⁻¹.1 *ᵥ a) fun z => n (by rw [← e, z, mulVec_zero])
  rwa [← instValuationSubringMax, ← subringMatrixIdentityEq (idealIdentity_19 (subgroupEquiv_2 h)), show idealIdentity ℝ γ *ᵥ isAdicCompleteIdeal (zeroLocusGt (γ⁻¹.1 *ᵥ a)) = isAdicCompleteIdeal (zeroLocusGt (γ.1 *ᵥ γ⁻¹.1 *ᵥ a)) from funext fun i => by
    generalize γ⁻¹.1 *ᵥ a = b; simp [isAdicCompleteIdeal, zeroLocusGt, mulVec, dotProduct], e] at this⟩
theorem matrixCondition_90 (kroneckerMapEqTrace : ModelClosedConditionCondition) (nm : PrimrecPrimrecRelCondition_2) : MatrixCondition_15 fun c D => ∀ Z x y, SecNilIsNilpotentSecData D Z y → submoduleResidueField D 1 x y → SecNilIsNilpotentSecData D (2 ^ c * Z) x := fun n =>
  (nm n).imp fun c h => ⟨h.1, fun D l Z x y m k => ⟨k.1, fun a z => (m.2 a z).trans (by
    rw [Nat.cast_mul, mul_comm _ (Z : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (((h.2 D l y m.1 x k.1).2.2.2.1 _).trans (mul_le_mul_of_nonneg_right ?_ (valueNonneg_24 k.1 _)))
      Z.cast_nonneg
    rw [← ((kroneckerMapEqTrace D y m.1).2.2.1 x k.1).2.2.1, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_one.2 (show derivLogDeriv D y x ≤ 1 from k.2.trans_eq (one_pow 2))]) c)⟩⟩
theorem fin (h : y ∈ D.X) (r : ℝ) : {γ ∈ D.subMembership 3 | submoduleResidueField D r (arithmeticAction γ y) y}.Finite := by
  obtain ⟨C, C0, b⟩ := AutomorphicForms.P.existsArithmeticActionSqrtBound (D := D) L.lieInProof_3
  obtain ⟨μ, _, valueNeZero_2, -, a⟩ := starIdentity h
  obtain ⟨R, hR⟩ := exists_nat_ge (C * ((1 + ‖y‖) * (1 + (‖y‖ + √(r ^ 2 / μ)))))
  refine ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).preimage (f := fun γ : memPts D.n => γ.1)
    Units.val_injective.injOn).subset fun γ m i j => abs_le.1 ?_
  have k := Real.le_sqrt_of_sq_le ((le_div_iff₀' valueNeZero_2).2 ((a _).1.trans m.2.2))
  exact_mod_cast (b γ (subgroupEquiv_2 m.1) y h i j).trans (le_trans (by gcongr; linarith [norm_sub_norm_le (arithmeticAction γ y) y]) hR)
theorem isIntegralDistinct {S B X k Z c₁ c a w b e : ℕ} (h : X + k + Z + 2 ≤ S) (l : c₁ ≤ c) (p : S ^ (c + (2 * a + 1) + (a + c + 4) * w + e) ≤ B) :
    (X + (2 ^ a * Z + c₁ * k ^ 2) + 2) ^ w ≤ B ∧ 2 ^ a * (2 ^ a * Z) ≤ B ∧ S ≤ B ∧ X + ((X + B + 2) ^ b + B) + 2 ≤ B ^ (2 * b + 3) := by
  have s : ∀ {i j}, i ≤ j → S ^ i ≤ S ^ j := Nat.pow_le_pow_right (by omega)
  have mvPolynomialInProof : 2 ^ a ≤ S ^ a := Nat.pow_le_pow_left (by omega) a
  have k1Impl : 2 ^ a * Z ≤ S ^ (a + 1) := Nat.mul_le_mul mvPolynomialInProof (by omega)
  have k2Impl : c₁ * k ^ 2 ≤ S ^ (c + 2) := pow_add S c 2 ▸ Nat.mul_le_mul (l.trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_left (by omega) 2)
  have k3 : S ≤ B := (Nat.le_self_pow (by omega) S).trans p
  have k4 : S ^ (a + c + 2) * 2 ^ 2 ≤ S ^ (a + c + 4) := pow_add S (a + c + 2) 2 ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have k5 : B * 2 ≤ B ^ 2 := sq B ▸ Nat.mul_le_mul_left _ (by omega)
  have k6 : B ^ (2 * b + 2) * 2 ≤ B ^ (2 * b + 3) := Nat.mul_le_mul_left _ (by omega)
  have frameInProof_6 := (Nat.pow_le_pow_left (show X + B + 2 ≤ B ^ 2 by omega) b).trans ((pow_mul B 2 b).ge.trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ 2)))
  have frameInProof_7 : B ^ 2 ≤ B ^ (2 * b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨(Nat.pow_le_pow_left (m := S ^ (a + c + 4)) ?_ w).trans ((pow_mul _ _ _).ge.trans ((s (by omega)).trans p)),
    (Nat.mul_le_mul mvPolynomialInProof k1Impl).trans ((pow_add _ _ _).ge.trans ((s (by omega)).trans p)), k3, by omega⟩
  have := Nat.le_self_pow (n := a + c + 2) (by omega) S
  have := s (show a + 1 ≤ a + c + 2 by omega)
  have := s (show c + 2 ≤ a + c + 2 by omega)
  omega
theorem normBoundInProof_21 (cn : BasisAevalIdentityCondition) {Γ : Subgroup (memPts D.n)} {k : ℕ} {u : MatrixMvPolynomialCondition D.n ℝ → ℂ} {c : ℝ} (h : D.OpensDifferentiableAtToMulData u)
    (b : ∀ y ∈ D.X, idealEqLog D k u y ≤ c ∧ ∀ γ ∈ Γ, u (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ k * u y) : mvPowerSeries_2 D Γ 1 k u := by
  obtain ⟨C, e, a, -⟩ := (cn D).2.2.2.2
  refine ⟨⟨h, c * |C| ^ k, e * k, fun y m => ?_⟩, fun γ i _ y m => (b y m.1).2 γ i⟩
  obtain ⟨a1, a2, -, a3, -⟩ := a y m.1
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (a3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) a1.le)))).trans ?_
  rw [mul_pow, mul_comm _ (AutomorphicForms.cardEqT D y ^ k), ← mul_assoc, mul_assoc c, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity)
    (pow_le_one₀ a1.le a2) two_ne_zero)) (norm_nonneg _)).trans (b y m.1).1) (by positivity)

theorem hasFDerivAtIdentity (cn : BasisAevalIdentityCondition) (tr : FlipClosedCondition) (kroneckerMapEqTrace : ModelClosedConditionCondition) (gp : IsHomogeneousAevalCondition) (nm : PrimrecPrimrecRelCondition_2) (isHomogeneousIdentity : SubmoduleMatrixAlgebraicCondition_2) (withLpEqStar : SubsemiringDepCoprimeCondition) (wbImpl : SubmoduleMatrixAlgebraicCondition) (topEquivFin : SubsemiringDepAevalIffCondition_2) (st : SubmoduleIsSaturatedCondition)
    (toAffinePoint : ContainsSpecialLinearAevalIff) : ForAllDataCondition_4 := fun η hValuePos_3 D₀ y₀ t₀ C n => by
  obtain ⟨c, _, -, minpolyIdentity⟩ := derivationEqTop cn tr gp st isHomogeneousIdentity toAffinePoint hValuePos_3 D₀ y₀ t₀ C n
  obtain ⟨b, _, -, toAffinePoint⟩ := toAffinePoint D₀ y₀ t₀ C n
  obtain ⟨w, _, -, wbImpl⟩ := wbImpl D₀ y₀ t₀ C n
  obtain ⟨e, topEquivFin⟩ := topEquivFin n
  obtain ⟨a, -, polynomialMvPolynomial⟩ := matrixCondition_90 kroneckerMapEqTrace nm n
  refine ⟨c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e, (), trivial, fun D ι X t s l b1Impl b2Impl Γ Y B v k Z f toSubringInProof p T q => ?_⟩
  obtain ⟨c₁, c1, minpolyIdentity⟩ := minpolyIdentity D ι X t s l b1Impl b2Impl
  obtain ⟨-, ⟨hy, -⟩, -, toAffinePoint⟩ := toAffinePoint D ι X t s l b1Impl b2Impl
  replace wbImpl := wbImpl D ι X t s l b1Impl b2Impl
  replace topEquivFin := topEquivFin D X l s b1Impl.2.2.2.2.1
  replace polynomialMvPolynomial := polynomialMvPolynomial D l
  obtain ⟨p1, p2, p3Impl, primrecGtPair⟩ := isIntegralDistinct (X := X) (k := k) (Z := Z) (b := b) (by omega) c1 p
  have primrecGt := (Nat.pow_le_pow_left primrecGtPair e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_left _ (c + (2 * a + 1) + (a + c + 4) * w))))
  have mvPolynomialInProof : 0 < k ∧ c₁ ≤ k ∧ c₁ ≤ c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e := by omega
  generalize c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e = c' at *
  generalize aevalIff_2 ι y₀ = y at *
  have logLeNatAbs := fun γ (m : γ ∈ Γ) => castRingHomMemSubgroup withLpEqStar s (v.1 m)
  obtain ⟨-, g1, g2, -, continuousLinearMapInProof⟩ := gp D
  have natDegreeEqQ : ∀ i l, KInProof D B (t i) l → ∃ α ∈ subgroupInProof_4 D, matrixInProof_6 l * α = α * matrixInProof_6 (t i) ∧ α *ᵥ y ∈ subgroupRingAut D (matrixInProof_6 l) := fun i l ⟨α, m, e⟩ =>
    have e' : matrixInProof_6 l * matrixInProof_6 α = matrixInProof_6 α * matrixInProof_6 (t i) := (mulIdentity_4 _ _).symm.trans ((congrArg matrixInProof_4 e).trans (mulIdentity_4 _ _))
    ⟨_, m.2.1, e', m.1.2.2.2 y hy, by rw [mulVec_mulVec, e', ← mulVec_mulVec, show matrixInProof_6 (t i) *ᵥ y = y from (toAffinePoint i).2.2.1]⟩
  letI : MulAction Γ {q : Fin 2 × FlipCondition D.n ℚ // KInProof D B (t q.1) q.2} :=
    { smul := fun γ q => ⟨(q.1.1, isAlgebraicIff γ.1 * q.1.2 * isAlgebraicIff γ.1⁻¹), matrixMulIdentity gp (v.1 γ.2) (logLeNatAbs _ γ.2) q.2⟩
      one_smul := fun q => Subtype.ext (Prod.ext rfl (show isAlgebraicIff 1 * _ * isAlgebraicIff 1⁻¹ = _ by
        rw [inv_one, show isAlgebraicIff 1 = 1 from L.idealIdentityEqOne, one_mul, mul_one]))
      mul_smul := fun γ δ q => Subtype.ext (Prod.ext rfl (show idealIdentity ℚ (γ.1 * δ.1) * _ * idealIdentity ℚ (γ.1 * δ.1)⁻¹ =
        idealIdentity ℚ γ.1 * (idealIdentity ℚ δ.1 * _ * idealIdentity ℚ δ.1⁻¹) * idealIdentity ℚ γ.1⁻¹ by simp only [_root_.mul_inv_rev, L.idealIdentityIdentity_2, mul_assoc])) }
  obtain ⟨u, u1, primrecGtUnpair, wittVector⟩ := minpolyIdentity k mvPolynomialInProof.2.1 Γ {x | SecNilIsNilpotentSecData D (2 ^ a * Z) x} {q : Fin 2 × FlipCondition D.n ℚ // KInProof D B (t q.1) q.2} (·.1.1)
    (fun q => matrixInProof_6 q.1.2) (fun q => f q.1.1 q.1.2)
    ⟨fun q x m => by
      obtain ⟨α, a1, a2, a3⟩ := natDegreeEqQ _ _ q.2
      obtain ⟨z, -, z1Impl, z2Impl⟩ := (continuousLinearMapInProof _ a3.1).2.2.1 x m.1
      have r := (toAffinePoint _).2.2.2.2 B _ q.2
      have r := (matrixEqOne_52 r.1 r.2.1).1
      have cm : Commute (matrixInProof_6 q.1.2) (ad D.L ℝ z) := (r.1.2 z).trans (by rw [z2Impl _ r m.2 a3.2])
      exact ⟨_, (g2 _ (g1 z)).2.2 α a1, by rw [← mulVec_mulVec, ← z1Impl], by rw [← mul_assoc, cm.exp_right.eq, mul_assoc, a2, mul_assoc]⟩,
    fun h h1 h2 i => by
      obtain ⟨α, ⟨a1, a2, q, q0, q1Impl, a3⟩, a4Impl⟩ := wbImpl _ h h1 (mulLeMulOfNonnegRightCastLe_3 h2 (Nat.le_add_right _ (c₁ * k ^ 2)))
      have d : IsUnit α.det := Ne.isUnit fun z => (g2 _ a2).1.1.1.ne_zero (((Rat.castHom ℝ).map_det α).symm.trans (by rw [z, map_zero]))
      have e := nonsing_inv_mul_cancel_right α (α * t i) d
      refine ⟨⟨(i, _), α, ⟨a1, a2, q, q0, q1Impl.trans p1, a3⟩, e⟩, rfl, _, a2, (mulIdentity_4 _ _).symm.trans ((congrArg matrixInProof_4 e).trans
        (mulIdentity_4 _ _)), fun v => (mul_le_mul_of_nonneg_right ?_ (valueNonneg_24 h2.1 _)).trans (a4Impl v)⟩
      exact_mod_cast Nat.le_add_left _ _,
    fun h h1 h2 q q1Impl x m d => by
      have r := fun i => (toAffinePoint _).2.2.2.2 B _ (q i).2
      obtain ⟨x', x1, x2Impl, powBoundInProof_2⟩ := topEquivFin ((X + B + 2) ^ b + B) (fun i => (q i).1.2) x (by omega) (fun i => ⟨(r i).1, (r i).2.2.imp
        fun _ z => ⟨z.1, z.2.1.trans (Nat.le_add_right _ _), z.2.2⟩, (m i).2⟩) (mulLeMulOfNonnegRightCastLe_3 (polynomialMvPolynomial _ _ _ h2 d) (by omega))
      refine ⟨x', fun i => ⟨x2Impl.1, powBoundInProof_2 i⟩, ?_, x2Impl.1, x2Impl.2.trans (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
        (Nat.cast_pos.2 mvPolynomialInProof.1) (Nat.cast_le.2 (by omega))) 2)⟩
      rw [(q1Impl 0).1, (q1Impl 1).1]
      exact T.2 (fun i => (q i).1.2) x' (fun i => (q1Impl i).1.subst (motive := fun z => KInProof D B (t z) _) (q i).2) ⟨⟨mulLeMulOfNonnegRightCastLe_3 x1.1 primrecGt, x1.2.1, x1.2.2.imp fun _ z =>
        ⟨z.1.trans primrecGt, z.2⟩⟩, powBoundInProof_2, h, h1, fun i => (q1Impl i).2⟩,
    fun γ m => ⟨logLeNatAbs γ m, fun _ => arithmeticActionInProof_15 (v.1 m), fun x n e => congrArg Subtype.val (AutomorphicForms.P.vEqAlgebraicIndependent canonicalHeights dvd_rfl n ⟨γ, v.1 m⟩ e)⟩,
    fun r => (fin hy r).subset fun γ m => ⟨v.1 m.1, m.2⟩,
    fun γ q => ⟨rfl, by
      change matrixInProof_4 (isAlgebraicIff γ.1 * q.1.2 * isAlgebraicIff γ.1⁻¹) * _ = _
      rw [mulIdentity_4, mulIdentity_4, matrixEqIdealIdentity, matrixEqIdealIdentity, mul_assoc, (idealIdentityIdentity γ.1).2, mul_one]; rfl, fun x m => (T.1 _ _ q.2 x m).2 γ γ.2⟩,
    fun z => ⟨let ⟨_, _, _, m⟩ := natDegreeEqQ _ _ z.2; (T.1 _ _ z.2 _ m).1.1, q _ _ z.2⟩⟩
  exact ⟨u, normBoundInProof_21 cn u1 primrecGtUnpair, fun x m => (primrecGtUnpair x m).1.trans (Nat.cast_le.2 mvPolynomialInProof.2.2), fun i l m x n z => wittVector ⟨(i, l), m⟩ x n fun _ => polynomialMvPolynomial _ _ _ z⟩

end PureShimura.FixedLocusForms.Std
