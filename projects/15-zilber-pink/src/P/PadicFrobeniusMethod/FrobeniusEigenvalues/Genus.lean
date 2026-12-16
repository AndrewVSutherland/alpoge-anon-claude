import P.PadicFrobeniusMethod.FrobeniusEigenvalues.CoeUnitsInvGrp
import P.PureShimuraVarieties.HermitianSymmetricDomains.PolynomialIdentityEqIdeal

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.hMap_11
open Matrix Dt
open L (MvPolynomialIsHomogeneousCondition matrixInProof_21 matrixInProof_71)
open R (matrixInProof_20 mapMatrixIff)
open SiegelModularVarieties (matrixInProof_33 submoduleInProof_3)
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
open scoped Kronecker
variable {n : ℕ} {Λ : LieLattice n} {S S' : Type} [CommRing S] [CommRing S'] {P Q : FlipCondition n S}

theorem mulBoundInProof (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) (κ : Type) [Fintype κ] [DecidableEq κ] {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q A P P' : Matrix κ κ ℝ)
    (Z : Matrix κ κ ℤ) χ (ν : ℝ), P * P' = 1 → matrixInProof_33 Z = P' * A * P → submoduleInProof_3 c (Pᵀ * Q * P) χ → Q.det ≠ 0 → Aᵀ * Q = Q * A → 0 < ν →
      (A * A).trace ≤ ν → ∀ i j, |(Z i j : ℝ)| ≤ C * ν := (R.mulBoundInProof cardGt κ hc).imp fun C H Q A P P' Z χ ν e z w d s h0 t => by
  have o : matrixInProof_33 (1 : Matrix κ κ ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, P * (P' * X) = X := fun X => by rw [← mul_assoc, e, one_mul]
  have e3Impl : ∀ X, P'ᵀ * (Pᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e, transpose_one, one_mul]
  have := (isUnit_det_of_right_inverse e).ne_zero
  simpa only [mul_one, one_mul] using H (Pᵀ * Q * P) Z 1 1 χ ν (mul_one _) (by rwa [o, transpose_one, one_mul, mul_one])
    (by rw [det_mul, det_mul, det_transpose]; positivity) (by
      simp only [z, transpose_mul, mul_assoc, e2, e3Impl]; rw [← mul_assoc _ Q, s, mul_assoc]) h0 (by
      simp only [z, mul_assoc, e2]; rwa [trace_mul_comm, mul_assoc, mul_assoc, e, mul_one])
theorem mapMatrixInProof (f : S →+* S') (h : MvPolynomialIsHomogeneousCondition Λ P) : MvPolynomialIsHomogeneousCondition Λ (P.map f) := mapMatrixIff.2 (by
  ext k p; simpa [mul_apply, matrixInProof_20] using congrArg f (congrFun (congrFun (mapMatrixIff.1 h) k) p))
abbrev intermediateFieldAlgebraicClosure (n : ℕ) := (Fin n × Fin n) ⊕ Fin n
def matrixInProof_24 (P : FlipCondition n S) : Matrix (intermediateFieldAlgebraicClosure n) (intermediateFieldAlgebraicClosure n) S := fromBlocks (P ⊗ₖ P) 0 0 P
theorem matrixIdentity_1281 : matrixInProof_24 (P * Q) = matrixInProof_24 P * matrixInProof_24 Q := by simp [matrixInProof_24, fromBlocks_multiply, mul_kronecker_mul]
theorem matrixEqOne_113 (h : P * Q = 1) : matrixInProof_24 P * matrixInProof_24 Q = 1 := by rw [← matrixIdentity_1281, h, matrixInProof_24, one_kronecker_one, fromBlocks_one]
theorem matrixIdentity_979 (f : S →+* S') : (matrixInProof_24 P).map f = matrixInProof_24 (P.map f) := by ext (a | a) (b | b) <;> simp [matrixInProof_24]
theorem matrixIdentity_1241 : (matrixInProof_24 P)ᵀ = matrixInProof_24 Pᵀ := by ext (a | a) (b | b) <;> simp [matrixInProof_24]
theorem matrixMembership_24 {A : Subring S} (h : P ∈ A.matrix) : matrixInProof_24 P ∈ A.matrix := by
  rintro (a | a) (b | b)
  exacts [A.mul_mem (h _ _) (h _ _), zero_mem _, zero_mem _, h _ _]
variable (Λ S) in
def adjugateMatrix := adjugate (isKillingDistinct Λ S ⊗ₖ isKillingDistinct Λ S)
variable (Λ S) in
def matrixInProof_19 : Matrix (intermediateFieldAlgebraicClosure n) (intermediateFieldAlgebraicClosure n) S := fromBlocks 0 (-(adjugateMatrix Λ S * (matrixInProof_20 Λ S)ᵀ * isKillingDistinct Λ S)) ((isKillingDistinct Λ S ⊗ₖ isKillingDistinct Λ S).det • matrixInProof_20 Λ S) 0
theorem matrixIdentity_1066 (f : S →+* S') : (matrixInProof_19 Λ S).map f = matrixInProof_19 Λ S' := by
  have k : f.mapMatrix (isKillingDistinct Λ S ⊗ₖ isKillingDistinct Λ S) = isKillingDistinct Λ S' ⊗ₖ isKillingDistinct Λ S' := by ext; simp [isKillingDistinct]
  rw [matrixInProof_19, matrixInProof_19, adjugateMatrix, adjugateMatrix, ← k, ← f.map_adjugate, ← f.map_det]
  generalize isKillingDistinct Λ S ⊗ₖ isKillingDistinct Λ S = K
  generalize adjugate K = K', K.det = d
  ext (a | a) (b | b) <;> simp [matrixInProof_20, isKillingDistinct, mul_apply]
theorem matrixMembership_51 (A : Subring S) : matrixInProof_19 Λ S ∈ A.matrix := matrixIdentity_1066 (Int.castRingHom S) ▸ fun i j => intCast_mem A (matrixInProof_19 Λ ℤ i j)
theorem detNeZero_20 {F : Type} [Field F] [CharZero F] (D : Dt) : (isKillingDistinct D.L F ⊗ₖ isKillingDistinct D.L F).det ≠ 0 := by
  rw [det_kronecker]; exact mul_ne_zero (pow_ne_zero _ (L.detNeZero D.mem)) (pow_ne_zero _ (L.detNeZero D.mem))
theorem matrixIdentity_1089 (u : IsUnit (isKillingDistinct Λ S ⊗ₖ isKillingDistinct Λ S)) (h : MvPolynomialIsHomogeneousCondition Λ P) (e : P * Q = 1) : matrixInProof_19 Λ S * matrixInProof_24 P = matrixInProof_24 P * matrixInProof_19 Λ S := by
  have k1Impl : isKillingDistinct Λ S * P = Qᵀ * isKillingDistinct Λ S := by
    nth_rewrite 2 [← h.isKillingDistinct e]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, e, transpose_one, one_mul]
  have k2Impl : (P ⊗ₖ P) * adjugateMatrix Λ S = adjugateMatrix Λ S * (Q ⊗ₖ Q)ᵀ := u.mul_left_cancel (by
    rw [← mul_assoc, ← mul_assoc, ← mul_kronecker_mul, k1Impl, mul_kronecker_mul, kroneckerMap_transpose, mul_assoc, adjugateMatrix, mul_adjugate,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
  simp only [matrixInProof_19, matrixInProof_24, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
    mapMatrixIff.1 h, Matrix.mul_neg, Matrix.neg_mul, smul_zero, neg_zero]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, k2Impl, Matrix.mul_assoc _ _ P, k1Impl, Matrix.mul_assoc _ _ (matrixInProof_20 Λ S)ᵀ, ← transpose_mul,
    ← mapMatrixIff.1 (h.fderivIdentity e), transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
theorem matrixIdentity_933 (D : Dt) : (matrixInProof_19 D.L ℝ)ᵀ * matrixInProof_24 (D.summableGtExp D.y₀) = matrixInProof_24 (D.summableGtExp D.y₀) * matrixInProof_19 D.L ℝ := by
  have q : D.summableGtExp D.y₀ = -((matrixInProof_21 D.L D.y₀)ᵀ * isKillingDistinct D.L ℝ) := by rw [R.idealInProof_2 D.mem]; rfl
  have subIsSymm : (D.summableGtExp D.y₀)ᵀ = D.summableGtExp D.y₀ := D.mem.2.1
  have a1 : ((isKillingDistinct D.L ℝ ⊗ₖ isKillingDistinct D.L ℝ).det • matrixInProof_20 D.L ℝ)ᵀ * D.summableGtExp D.y₀ =
      (D.summableGtExp D.y₀ ⊗ₖ D.summableGtExp D.y₀) * -(adjugateMatrix D.L ℝ * (matrixInProof_20 D.L ℝ)ᵀ * isKillingDistinct D.L ℝ) := by
    rw [q, show ∀ X : FlipCondition D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (adjugateMatrix D.L ℝ),
      adjugateMatrix, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (matrixInProof_20 D.L ℝ), ← mapMatrixIff.1 (matrixInProof_71 D.mem.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have a2 := congrArg transpose a1
  rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, subIsSymm, transpose_transpose] at a2
  simp only [matrixInProof_19, matrixInProof_24, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, a1, a2]
def evalGtIdentity (f : S →+* S') : (FlipCondition n S)ˣ →* (FlipCondition n S')ˣ := Units.map f.mapMatrix.toMonoidHom
variable (D : Dt)
def subgroupInProof_3 (P : (FlipCondition D.n ℚ)ˣ) : Prop := (∃ N, MvPolynomialIsHomogeneousCondition_2 N P.1) ∧ ∀ l : primesSubringMonomial 0, ∃ g k : (FlipCondition D.n ℚ_[l.1.1])ˣ, MvPolynomialIsHomogeneousCondition D.L g.1 ∧
  k.1 ∈ (PadicInt.subring _).matrix ∧ k⁻¹.1 ∈ (PadicInt.subring _).matrix ∧ evalGtIdentity (Rat.castHom _) P = g * k
def mvPowerSeries (c : ℝ) := {P // subgroupInProof_3 D P ∧ ∃ χ, submoduleInProof_3 c ((evalGtIdentity (Rat.castHom ℝ) P).1ᵀ * D.summableGtExp D.y₀ * (evalGtIdentity (Rat.castHom ℝ) P).1) χ}
variable {D}
theorem sumIdentity_13 (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) {c : ℝ} (hc : 0 < c) :
    (Set.range fun P : mvPowerSeries D c => P.1⁻¹.1 * matrixInProof_20 D.L ℚ * (P.1.1 ⊗ₖ P.1.1)).Finite := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  obtain ⟨C, H⟩ := mulBoundInProof cardGt (intermediateFieldAlgebraicClosure D.n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|(matrixInProof_19 D.L ℝ * matrixInProof_19 D.L ℝ).trace| + 1))
  refine ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).image fun Z : Matrix (intermediateFieldAlgebraicClosure D.n) (intermediateFieldAlgebraicClosure D.n) ℤ =>
    (isKillingDistinct D.L ℚ ⊗ₖ isKillingDistinct D.L ℚ).det⁻¹ • (Z.map (Int.cast : ℤ → ℚ)).toBlocks₂₁).subset ?_
  rintro _ ⟨⟨P, ⟨_, genIdentity⟩, χ, w⟩, rfl⟩
  have w2Impl := ((s3Impl _ _ c _ χ hc w).2 _ χ w).1
  have submoduleExpSym := ((s3Impl _ _ _ _ _ m0 ((s3Impl _ Unit _ _ _ (pow_pos hc 2) w2Impl).1 _ m0 (min_le_right _ _))).2 _ χ
    ((s3Impl _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have y : ∀ (F : Type) [Field F] [CharZero F], (matrixInProof_24 P⁻¹.1 * matrixInProof_19 D.L ℚ * matrixInProof_24 P.1).map (Rat.castHom F) =
      matrixInProof_24 (evalGtIdentity (Rat.castHom F) P)⁻¹.1 * matrixInProof_19 D.L F * matrixInProof_24 (evalGtIdentity (Rat.castHom F) P).1 := fun F _ _ => by
    rw [Matrix.map_mul, Matrix.map_mul, matrixIdentity_979, matrixIdentity_979, matrixIdentity_1066]; rfl
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Matrix _ _ ℤ, Z.map (Int.cast : ℤ → ℚ) = matrixInProof_24 P⁻¹.1 * matrixInProof_19 D.L ℚ * matrixInProof_24 P.1 :=
    ⟨.map _ Rat.num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l hl =>
      denDivisibility (q := ⟨⟨l, hl⟩, hl.ne_zero⟩) (by
        obtain ⟨g, k, a, b, b', e⟩ := genIdentity ⟨⟨l, hl⟩, hl.ne_zero⟩
        have := mul_mem (mul_mem (matrixMembership_24 b') (matrixMembership_51 (Λ := D.L) _)) (matrixMembership_24 b)
        rw [← one_mul (matrixInProof_19 _ _), ← matrixEqOne_113 g.inv_mul, mul_assoc (matrixInProof_24 g⁻¹.1), ← matrixIdentity_1089 ((isUnit_iff_isUnit_det _).2 (detNeZero_20 D).isUnit) a g.mul_inv,
          ← mul_assoc, ← mul_assoc, mul_assoc _ (matrixInProof_24 g.1), ← matrixIdentity_1281, ← matrixIdentity_1281, ← Units.val_mul, ← Units.val_mul, ← _root_.mul_inv_rev,
          ← e, ← y] at this
        exact this i j))⟩
  refine ⟨Z, fun i j => abs_le.1 ?_, ?_⟩
  · exact_mod_cast (H _ _ _ _ Z _ _ (matrixEqOne_113 (Units.mul_inv _)) (by rw [← y, ← hZImpl]; ext; simp [matrixInProof_33])
      (by rw [matrixIdentity_1241, ← matrixIdentity_1281, ← matrixIdentity_1281]; exact submoduleExpSym) (by
        have : 0 < (D.summableGtExp D.y₀).det := D.mem.2.det_pos
        rw [matrixInProof_24, det_fromBlocks_zero₂₁, det_kronecker]; positivity) (matrixIdentity_933 D) (by positivity)
      ((le_abs_self _).trans (lt_add_one _).le) i j).trans hN
  · simp only [hZImpl, matrixInProof_24, matrixInProof_19, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, toBlocks_fromBlocks₂₁,
      Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ (detNeZero_20 (F := ℚ) D)]
theorem castRingHomInProof_5 (γ : memPts n) : MvPolynomialIsHomogeneousCondition_2 1 (evalGtIdentity (Int.castRingHom ℚ) γ).1 := ⟨one_pos, ((isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero, γ.1, γ⁻¹.1,
  by rw [Nat.cast_one, one_smul]; rfl, by rw [Nat.cast_one, one_smul, ← coe_units_inv]; rfl⟩
theorem castHomMemPadicInt {N : ℕ} {P : (FlipCondition n ℚ)ˣ} (h : MvPolynomialIsHomogeneousCondition_2 N P.1) (l : primesSubringMonomial 0) (c : N.Coprime l.1.1) :
    (evalGtIdentity (Rat.castHom _) P).1 ∈ (PadicInt.subring l.1.1).matrix ∧ (evalGtIdentity (Rat.castHom _) P)⁻¹.1 ∈ (PadicInt.subring l.1.1).matrix := by
  have := (dualNumber_4.1 (aEqZero_5 (p := 0) h)).2 l
  rw [← mul_one (1 : ℝ)] at this
  nth_rewrite 1 [← Padic.norm_natCast_eq_one_iff.2 c.symm] at this
  nth_rewrite 2 [← Padic.norm_natCast_eq_one_iff.2 c.symm] at this
  exact ⟨(sMODIffPow h.1).1 this.1, (sMODIffPow h.1).1 this.2⟩
theorem subgroupInProof_3.mul {P} (h : subgroupInProof_3 D P) (γ : memPts D.n) : subgroupInProof_3 D (P * evalGtIdentity (Int.castRingHom ℚ) γ) :=
  ⟨h.1.elim fun _ a => ⟨_, MvPolynomialIsHomogeneousCondition_2.detIdentity_13 a (castRingHomInProof_5 γ)⟩, fun l =>
    let ⟨g, k, a, b, c, d⟩ := h.2 l; let ⟨b', c'⟩ := castHomMemPadicInt (castRingHomInProof_5 γ) l (Nat.coprime_one_left _)
    ⟨g, k * _, a, mul_mem b b', mul_mem c' c, by rw [map_mul, d, mul_assoc]⟩⟩
theorem algebraMapIdentity {p N : ℕ} (hp : p.Prime) {a : U D.n p} (h : MvPolynomialIsHomogeneousCondition D.L a.1) (d : AddSubgroupCondition N a) : ∃ P, subgroupInProof_3 D P ∧ AddSubgroupCondition 1 (a⁻¹ * aLePow p P) := by
  obtain ⟨N, c, d⟩ : ∃ N : ℕ, N.Coprime p ∧ AddSubgroupCondition N a := by
    obtain ⟨M, m0, c, -, e⟩ := K.zMemRange hp d.1
    have : ∀ (q : primesSubringMonomial p) (b : FlipCondition D.n (expAevalIdentity p)), PosLinMonLinData q 1 ((N : expAevalIdentity p) • b) → PosLinMonLinData q 1 ((M : expAevalIdentity p) • b) := fun q b k => by
      rw [← mul_inv_cancel₀ (K.valuePos_20 q d.1).ne', sMODIffPow d.1] at k
      rwa [← mul_inv_cancel₀ (K.valuePos_20 q m0).ne', sMODIffPow m0, e]
    exact ⟨M, c, dualNumber_4.2 ⟨m0, fun q => ((dualNumber_4.1 d).2 q).imp (this q _) (this q _)⟩⟩
  have n0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
  obtain ⟨B, hB⟩ := existsMatrix_14 (pow_pos d.1 2).ne' d.2.2.1
  obtain ⟨P, X, Y, X', Y', e1, e2, e3Impl⟩ := PureShimura.hMap_11.weierstrassPIdentity B (M := N ^ 2) (by exact_mod_cast (pow_pos d.1 2).ne')
  have i : (N : ℚ)⁻¹ • isAlgebraicIff P * (N : ℚ)⁻¹ • isAlgebraicIff Y' = 1 := by
    rw [smul_mul_smul_comm, ← mulIdentity_7, ← e3Impl, ← Nat.cast_pow, matrixMapInjectiveEq, K.matrixEqOne_5, smul_smul, Nat.cast_pow, ← pow_two, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ n0), one_smul]
  let P₀ : (FlipCondition D.n ℚ)ˣ := ⟨_, _, i, mul_eq_one_comm.1 i⟩
  have totalDegreeIffEval : MvPolynomialIsHomogeneousCondition_2 N P₀.1 := ⟨d.1, ((isUnit_iff_isUnit_det _).1 P₀.isUnit).ne_zero, P, Y', (smul_inv_smul₀ n0 _).symm,
    coe_units_inv P₀ ▸ (smul_inv_smul₀ n0 _).symm⟩
  have ε : subringMonomial p (N : ℚ)⁻¹ * N = 1 := by rw [← map_natCast (subringMonomial p), ← map_mul, inv_mul_cancel₀ n0, map_one]
  have s : ∀ A : FlipCondition D.n ℚ, matrixInProof_10 p ((N : ℚ)⁻¹ • A) = subringMonomial p (N : ℚ)⁻¹ • matrixInProof_10 p A := fun A => Matrix.ext fun i j => map_mul (subringMonomial p) _ _
  obtain ⟨E, hE⟩ : ∃ E, matrixInProof_10 p (isAlgebraicIff B) - (N : expAevalIdentity p) • a.1 = (N : expAevalIdentity p) ^ 2 • E :=
    ⟨subringMonomial p (N : ℚ)⁻¹ ^ 2 • _, by rw [smul_smul, ← mul_pow, mul_comm, ε, one_pow, one_smul]⟩
  have hBoundedDegreeIdentity_2 : ∀ q, PosLinMonLinData q 1 E := fun q => (sMODIffPow (pow_pos d.1 2)).1 (by rw [mul_one, Nat.cast_pow (α := expAevalIdentity p), ← hE]; exact normIff_2.1 hB q)
  let φ : FlipCondition D.n ℤ →+* FlipCondition D.n (expAevalIdentity p) := (subringMonomial p).mapMatrix.comp (Int.castRingHom ℚ).mapMatrix
  obtain ⟨k1Impl, k2Impl⟩ := PureShimura.hMap_11.mulEqAdd_62 (P := φ P) (X := φ X) (Y := φ Y) (X' := φ X') (Y' := φ Y') ε a.inv_mul
    (by rw [← eq_add_of_sub_eq' hE, e1, map_add, map_mul, map_zsmul, ← Int.cast_smul_eq_zsmul (expAevalIdentity p), Int.cast_pow, Int.cast_natCast]; rfl)
    ((eq_add_of_sub_eq' hE).symm.trans ((congrArg φ e2).trans (map_mul φ _ _)))
    ((congrArg₂ (· * ·) (s _) (s _)).symm.trans (aLePow p P₀).inv_mul)
  have k : AddSubgroupCondition 1 (a⁻¹ * aLePow p P₀) := iffDualNumberOnePos.2 fun q =>
    ⟨mulPosCastMul ((congrArg (a⁻¹.1 * ·) (s _)).trans k1Impl) <| (matrixInProof_126 X).add (((dualNumber_4.1 d).2 q).2.valuationIdentity_13 (((hBoundedDegreeIdentity_2 q).valuationIdentity_13 (matrixInProof_126 X)).add (matrixInProof_126 Y))),
      mulPosCastMul ((congrArg (· * a.1) (s _)).trans (k2Impl.trans (sub_eq_add_neg _ _))) <| (matrixInProof_126 X').add ((matrixInProof_126 Y').valuationIdentity_13 (hBoundedDegreeIdentity_2 q)).existsCharZeroIsAlgClosed⟩
  refine ⟨P₀, ⟨⟨N, totalDegreeIffEval⟩, fun l => ?_⟩, k⟩
  by_cases e : l.1.1 = p
  · exact ⟨1, _, fun x => by simp, (castHomMemPadicInt totalDegreeIffEval l (e ▸ c)).1, (castHomMemPadicInt totalDegreeIffEval l (e ▸ c)).2, (one_mul _).symm⟩
  · let f := Pi.evalRingHom (fun q : primesSubringMonomial p => ℚ_[q.1.1]) ⟨l.1, e⟩
    exact ⟨evalGtIdentity f a, evalGtIdentity f (a⁻¹ * aLePow p P₀), mapMatrixInProof f h, (iffDualNumberOnePos.1 k ⟨l.1, e⟩).1, (iffDualNumberOnePos.1 k ⟨l.1, e⟩).2, by
      rw [← map_mul, mul_inv_cancel_left]; rfl⟩
theorem genusImpl (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (l2Impl : SiegelModularVarieties.TendstoFilterCondition) (s3Impl : SiegelModularVarieties.NumberFieldIndepConditionCondition) (cardGt : SiegelModularVarieties.NumberFieldFinrankCondition_7) : PrimeLieCondition_2 := fun D => by
  obtain ⟨c, hc, H⟩ := R.castRingHomIdentity fractionRingAlgebraMap l2Impl D.n
  let ρ := evalGtIdentity (n := D.n) (Rat.castHom ℝ)
  have ex : ∀ P, subgroupInProof_3 D P → ∃ (γ : memPts D.n) (y : mvPowerSeries D c), y.1 = P * evalGtIdentity (Int.castRingHom ℚ) γ := fun P h => by
    obtain ⟨γ, χ, w⟩ := H _ (D.mem.2.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (ρ P).isUnit))
    refine ⟨γ, ⟨_, h.mul γ, χ, ?_⟩, rfl⟩
    rw [map_mul, Units.val_mul, show (evalGtIdentity (Rat.castHom ℝ) (evalGtIdentity (Int.castRingHom ℚ) γ)).1 = matrixInProof_33 γ.1 from
      Matrix.ext fun _ _ => Rat.cast_intCast _, transpose_mul]
    simpa only [mul_assoc, conjTranspose_eq_transpose_of_trivial, Dt.summableGtExp] using w
  cases isEmpty_or_nonempty (mvPowerSeries D c)
  · refine ⟨1, ∅, by simp, fun p N a hp auImpl d => ?_⟩
    obtain ⟨a, rfl⟩ := auImpl.1
    obtain ⟨P, g, -⟩ := algebraMapIdentity hp auImpl.2 d
    exact isEmptyElim (ex P g).choose_spec.choose
  let β := fun y : mvPowerSeries D c => y.1⁻¹.1 * matrixInProof_20 D.L ℚ * (y.1.1 ⊗ₖ y.1.1)
  have hm : ∀ a b, β a = β b → MvPolynomialIsHomogeneousCondition D.L (a.1 * b.1⁻¹).1 := fun a b e => mapMatrixIff.2 (by
    have := congrArg (fun X => a.1.1 * X * (b.1⁻¹.1 ⊗ₖ b.1⁻¹.1)) e
    simp only [β, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  have h1 : ∀ y, MvPolynomialIsHomogeneousCondition D.L (ρ _).1 := fun y => mapMatrixInProof _ (hm (Function.invFun β (β y)) y (Function.invFun_eq ⟨y, rfl⟩))
  choose Y z z1Impl z2Impl powMemAddSubmonoid using fun y => R.aevalIffImp _ _ _ D.mem _ ((h1 y).pts (Units.mul_inv _) D.mem)
  have finCasesExacts := fun y => (powMemAddSubmonoid y).symm ▸ L.expMembership (Y y) (mem_connectedComponentIn (z1Impl y))
  let f := fun y => (β y, z y)
  have fin : (Set.range f).Finite := ((sumIdentity_13 s3Impl cardGt hc).prod (R.existsRangeAtTop D.mem)).subset
    (Set.range_subset_iff.2 fun y => ⟨⟨y, rfl⟩, z1Impl y, z2Impl y⟩)
  choose M hM using fun y : mvPowerSeries D c => y.2.1.1
  classical
  refine ⟨∏ t ∈ fin.toFinset, M (Function.invFun f t), fin.toFinset.image fun t => (Function.invFun f t).1.1,
    Finset.forall_mem_image.2 fun t m => ?_, fun p N a hp auImpl d => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ m]
    exact MvPolynomialIsHomogeneousCondition_2.mul (hM _) (Finset.prod_pos fun _ _ => (hM _).1)
  obtain ⟨a, rfl⟩ := auImpl.1
  obtain ⟨P, g, k⟩ := algebraMapIdentity hp auImpl.2 d
  obtain ⟨γ, y, hy⟩ := ex P g
  obtain ⟨x, hx⟩ : ∃ x, x = Function.invFun f (f y) := ⟨_, rfl⟩
  obtain ⟨e1, e2⟩ : β y = β x ∧ z y = z x := Prod.mk.inj (hx ▸ Function.invFun_eq ⟨_, rfl⟩ : f x = f y).symm
  have a1 := hm _ _ e1
  have a2 : MvPolynomialIsHomogeneousCondition D.L (ρ _).1 := mapMatrixInProof _ a1
  have m : (ρ (y.1 * x.1⁻¹)).1 *ᵥ D.y₀ ∈ D.X := by
    have := R.fderivIdentityMulEqOneCommMem (h1 y) (Units.mul_inv _) D.mem (finCasesExacts y) (e2 ▸ finCasesExacts x)
    rwa [mulVec_mulVec, ← Units.val_mul, ← map_inv, ← map_mul, e1, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  obtain ⟨d0, -, A, B, d1, d2⟩ := MvPolynomialIsHomogeneousCondition_2.detIdentity_13 (hM y) (MvPolynomialIsHomogeneousCondition_2.fderivIdentity (hM x) x.1.inv_mul)
  refine ⟨x.1.1, Finset.mem_image.2 ⟨_, fin.mem_toFinset.2 ⟨y, rfl⟩, hx ▸ rfl⟩, _, (y.1 * x.1⁻¹).1, K.addIff_2.2 ⟨d0, ?_,
    ⟨a1, fun _ => R.connectedComponentInEqMulVecMem a2 (Units.mul_inv _) D.mem m⟩, ?_, ⟨A, d1⟩, B, d2⟩, ?_⟩
  · rw [← coe_units_inv, Units.mul_inv]
  · rw [← coe_units_inv]
    exact ⟨a1.fderivIdentity (Units.mul_inv _), fun _ => R.fderivIdentityMulEqOneCommMem a2 (Units.mul_inv _) D.mem m⟩
  · rw [← Units.val_mul, inv_mul_cancel_right, hy, ← coe_units_inv]
    exact (k.mul (aEqZero_5 (castRingHomInProof_5 γ))).subringLinearMap (y := a⁻¹ * aLePow p (P * _)) (by rw [map_mul, mul_assoc]) (mul_one 1)

theorem vIdentityToLin (vIdentity_7 : CharZeroCastCondition) : GroundNumberFieldCondition_5 := fun D 𝔱 x s m i => by
  obtain ⟨t, a, b⟩ := (vIdentity_7 D 𝔱 x m).2
  obtain ⟨P, e⟩ := PureShimura.hMap_11.existsEquivPerm (f := toLin' (ad D.L ℚ (zeroLocusGt t))) (s := toLin' s) (W := 𝔱) (fun z h => ⟨(m.2 z).1 h _ a, i.2.2 z h⟩)
    (by rwa [Module.finrank_fin_fun, minpoly_toLin']) (fun z h => TorCondition.wEqZero ⟨m.1.1, m.1.2.1, fun v k => by
      rw [mulIdentity_32 m.1.2.2 ((m.2 v).1 k)]; exact zero_mem _⟩ h fun v k => by
      rw [toLin'_apply, L.vecMulTransposeDotProductMulVecEq, (m.2 v).1 k _ a, mulVec_zero, dotProduct_zero, neg_zero])
    (Commute.map (show Commute s _ from (i.1.1 _).trans (by rw [i.2.2 _ a])) toLinAlgEquiv')
  refine ⟨_, a, toLinAlgEquiv'.injective (e.trans (Polynomial.aeval_algHom_apply toLinAlgEquiv' _ P)) ▸ ?_⟩
  exact Polynomial.aeval_mem_adjoin_singleton _ _

end PureShimura.PadicFrobenius.hMap_11
