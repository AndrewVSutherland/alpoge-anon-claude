import P.PureShimuraVarieties.AdelicGaloisAction.Split
import P.PureShimuraVarieties.AdelicGaloisAction.DenMapMulVec
import P.PureShimuraBounds.AlgebraicPointConditions.Restrict
import P.InvariantKernelsAndNorms.FundamentalDomains.DiagonalEigenvectorUnitary

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Top.MulVecNegTopTheory
open Module Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.CountGeneralPositionCondition

variable {n m : ℕ}
theorem aEqB_15 {R : Type} [CommRing R] {φ : PrimrecConstCondition n m R} (h : Function.Injective φ.mulVec) {A B : FlipCondition m R} (e : φ * A = φ * B) :
    A = B := ext_iff_mulVec.2 fun v => h (by rw [mulVec_mulVec, e, mulVec_mulVec])

theorem castInProof_8 {L : LieLattice n} {L' : LieLattice m} {φ : PrimrecConstCondition n m ℤ} (h : ∀ x, φ * ad L' ℤ x = ad L ℤ (φ *ᵥ x) * φ) (R : Type)
    [CommRing R] (x : MatrixMvPolynomialCondition m R) :
    φ.map (Int.cast : ℤ → R) * ad L' R x = ad L R (φ.map Int.cast *ᵥ x) * φ.map (Int.cast : ℤ → R) := by
  have e : ∀ i, φ.map (Int.cast : ℤ → R) * matrixInProof_14 L' R (Pi.single i 1) =
      matrixInProof_14 L R (φ.map Int.cast *ᵥ Pi.single i 1) * φ.map (Int.cast : ℤ → R) := fun i => by
    have := congrArg (·.map (Int.castRingHom R)) (h (Pi.single i 1))
    simp only [Matrix.map_mul, SubmoduleCondition_4.algebraMapIdentity_2] at this
    have s : Int.castRingHom R ∘ (Pi.single i 1 : MatrixMvPolynomialCondition m ℤ) = Pi.single i 1 := funext fun k => by simp [Pi.single_apply]
    rw [s, show Int.castRingHom R ∘ (φ *ᵥ Pi.single i 1) = φ.map Int.cast *ᵥ Pi.single i 1 from funext fun k => by simp] at this
    exact this
  rw [matrixIdentity_13, matrixIdentity_13, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, e]

theorem weierstrassPIdentity {D : Dt} {U : CoeffConstantZeroCondition D.n} (h : D.Sub U) : ∃ (m : ℕ) (L : LieLattice m) (φ : PrimrecConstCondition D.n m ℤ), Function.Injective φ.mulVec ∧
    (∀ x, φ * ad L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) ∧ ∀ x, zeroLocusGt x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁ := by
  let ι : MatrixMvPolynomialCondition D.n ℤ →ₗ[ℤ] MatrixMvPolynomialCondition D.n ℚ := ((Int.castAddHom ℚ).compLeft (Fin D.n)).toIntLinearMap
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin D.n)) ((U.restrictScalars ℤ).comap ι)
  obtain ⟨φ, hφ⟩ : ∃ φ : PrimrecConstCondition D.n m ℤ, ∀ x, φ *ᵥ x = (b.equivFun.symm x).1 := ⟨Matrix.of fun i j => (b j).1 i, fun x =>
    funext fun i => by simp [mulVec, dotProduct, mul_comm]⟩
  have inj : Function.Injective φ.mulVec := fun x y e => b.equivFun.symm.injective (Subtype.ext (by rw [← hφ, e, hφ]))
  have la : ∀ x, zeroLocusGt x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁ := fun x => ⟨fun a => ⟨b.equivFun ⟨x, a⟩, by
    rw [hφ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [e, hφ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la (ad D.L ℤ (φ *ᵥ Pi.single i 1) *ᵥ φ *ᵥ Pi.single j 1)).1
    ((congrArg (· ∈ U) (SubmoduleCondition_4.colIdentityEqAlgebraMap D.L (Int.castRingHom ℚ) _ _)).mp (h _ ((la _).2 ⟨_, rfl⟩) _ ((la _).2 ⟨_, rfl⟩)))
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin m → FlipCondition m ℤ, (∀ i k j, c i k j = w i j k) ∧
      ∀ i, φ * c i = ad D.L ℤ (φ *ᵥ Pi.single i 1) * φ := ⟨fun i => Matrix.of fun k j => w i j k, fun _ _ _ => rfl,
    fun i => Matrix.ext fun p j => (congrFun (hw i j) p).symm.trans (by rw [mulVec_mulVec, mulVec_single_one]; rfl)⟩
  have smImpl : ∀ x : MatrixMvPolynomialCondition m ℤ, φ * ∑ i, x i • c i = ad D.L ℤ (φ *ᵥ x) * φ := fun x => by
    rw [congrArg φ.mulVec (pi_eq_sum_univ' x)]
    simp only [matrixIdentity_13, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  refine ⟨m, ⟨c, fun i j k => ?_, fun i j => aEqB_15 inj ?_⟩, φ, inj, smImpl, la⟩
  · rw [c1, c1]
    exact congrFun (inj (show φ *ᵥ w i j = φ *ᵥ -w j i by rw [mulVec_neg, ← hw, ← hw, mulVecDotProductEq])) k
  · simp only [c1]
    rw [smImpl, ← hw, mulIdentity_3, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc,
      Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]

theorem traceMemSpan {Q A B : FlipCondition n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := mulEqDiagonal_3 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul, ← mul_one (Aᵀ * _), ← i', ← mul_assoc _ P', mul_assoc Aᵀ, e, neg_mul, mul_neg, neg_neg,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, t, one_mul]
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    rw [← one_mul A, ← mul_one A, ← i, mul_assoc, ← mul_assoc A, ← mul_assoc P', ← mul_assoc P', e, zero_mul, mul_zero])
  rw [← mul_one (A * B), ← mul_one A, ← i, ← mul_assoc _ P P', trace_mul_comm,
    show P' * (A * (P * P') * B * P) = P' * A * P * (P' * B * P) by simp only [mul_assoc], b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)

theorem linearMapEqBot {φ : PrimrecConstCondition n m ℤ} (h : Function.Injective φ.mulVec) : LinearMap.ker (isAlgebraicIff φ).mulVecLin = ⊥ :=
  le_bot_iff.1 fun x (e : isAlgebraicIff φ *ᵥ x = 0) => by
    obtain ⟨d, A, -, d0, a, -⟩ := existsElimInl x x
    obtain rfl : A = 0 := h (injectiveMatrix (by rw [castInProof, a, mulVec_smul, e, smul_zero, mulVec_zero, aevalIff_16]))
    exact (overEqLift d0).1 (a.symm.trans (aevalIff_16.trans (smul_zero _).symm))
theorem injectiveMatrix_8 {α : PrimrecConstCondition n m ℚ} (h : LinearMap.ker α.mulVecLin = ⊥) : Function.Injective (matrixInProof_4 α).mulVec :=
  (injective_iff_map_eq_zero (matrixInProof_4 α).mulVecLin).2 fun x (e : matrixInProof_4 α *ᵥ x = 0) =>
    SubmoduleCondition_4.xEqZero_3 (h ▸ (submoduleIffMatrix (U' := ⊥)).2 (e ▸ zero_mem _))
theorem matrixEqCast_2 (φ : PrimrecConstCondition n m ℤ) : matrixInProof_4 (isAlgebraicIff φ) = φ.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem uEqSubmodule {U : CoeffConstantZeroCondition n} {φ : PrimrecConstCondition n m ℤ} (h : ∀ x, zeroLocusGt x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) : U = Submodule.map (isAlgebraicIff φ).mulVecLin ⊤ := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨d, A, -, d0, a, -⟩ := existsElimInl x x
    obtain ⟨B, rfl⟩ := (h A).1 (a ▸ U.smul_mem _ hx)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ) ≠ 0), ← a, castInProof]
    exact ⟨_, trivial, rfl⟩
  · rintro _ ⟨x, -, rfl⟩
    obtain ⟨d, A, -, d0, a, -⟩ := existsElimInl x x
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ) ≠ 0), ← map_smul, ← a, mulVecLin_apply, ← castInProof]
    exact (h _).2 ⟨A, rfl⟩

theorem xEqZero_13 (sp : MvPolynomialSubgroupCondition) {D : Dt} {U : CoeffConstantZeroCondition D.n} {y x : MatrixMvPolynomialCondition D.n ℝ} (h : D.SubSubmoduleCondition U y) (d : D.aevalEqPolynomial U = U) (a : x ∈ submoduleInProof_2 U)
    (b : x ∈ submoduleInProof_2 (D.cenImpl U)) : x = 0 := by_contra fun ne => by
  have p := (TorCondition.posDefInProof h.1).dotProduct_mulVec_pos ne
  rw [star_trivial, TorCondition.traceIdentity_2, traceIdentityTraceMulCommEq, show _ ⬝ᵥ _ = _ from ((sp D).2 y h.1).2.2 U d _ (TorCondition.matrixMemSubmodule h a) x b, neg_zero] at p
  exact p.false

theorem valueEqZero_126 (addBound_3 : F.LieSubmoduleCondition) (sp : MvPolynomialSubgroupCondition) {D : Dt} {U : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ} (h : D.SubSubmoduleCondition U y) (d : D.aevalEqPolynomial U = U) :
    ∃ (D₁ : Dt) (φ : PrimrecConstCondition D.n D₁.n ℤ), Function.Injective φ.mulVec ∧ (∀ x, φ * ad D₁.L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) ∧
      (∀ x, zeroLocusGt x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁) ∧ ad D.L ℝ (y - φ.map Int.cast *ᵥ D₁.y₀) * φ.map (Int.cast : ℤ → ℝ) = 0 := by
  obtain ⟨m, L, φ, inj, hom, la⟩ := weierstrassPIdentity h.2.1
  have ir := injectiveMatrix_8 (linearMapEqBot inj)
  have powIdentity_6 : ∀ x, x ∈ submoduleInProof_2 U ↔ ∃ z, matrixInProof_4 (isAlgebraicIff φ) *ᵥ z = x := fun x => by
    rw [uEqSubmodule la, submoduleIdentity_3]
    exact exists_congr fun z => and_iff_right yMemSubmodule
  have hr := castInProof_8 hom ℝ
  rw [matrixEqCast_2] at ir powIdentity_6
  obtain ⟨a, a1, a2⟩ := (addBound_3 D U y h).2.2.1
  obtain ⟨y₁, rfl⟩ := (powIdentity_6 a).1 a1
  have z : ad D.L ℝ (y - φ.map Int.cast *ᵥ y₁) * φ.map (Int.cast : ℤ → ℝ) = 0 := ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, mulVecDotProductEq, submoduleIff_4.1 a2 _ ((powIdentity_6 _).2 ⟨v, rfl⟩), neg_zero, zero_mulVec]
  refine ⟨⟨m, L, y₁, ?_⟩, φ, inj, hom, la, z⟩
  generalize φ.map (Int.cast : ℤ → ℝ) = Φ at *
  have e : Φ * ad L ℝ y₁ = ad D.L ℝ y * Φ := by rwa [subIdentity, Matrix.sub_mul, sub_eq_zero, ← hr, eq_comm] at z
  have e' : ∀ A : FlipCondition m ℝ, Φ * (ad L ℝ y₁ * A) = ad D.L ℝ y * (Φ * A) := fun A => by
    rw [← Matrix.mul_assoc, e, Matrix.mul_assoc]
  have isUnitComap := (TorCondition.xMemPts h.1).1
  have etaleLam : Φ * matrixInProof_21 L y₁ = matrixInProof_21 D.L y * Φ := by
    rw [matrixInProof_21, matrixInProof_21, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, e', e, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  refine ⟨aEqB_15 ir (by rw [pow_three, e', e', Matrix.mul_neg, e, ← Matrix.neg_mul, ← isUnitComap, pow_three, Matrix.mul_assoc,
    Matrix.mul_assoc]), .of_dotProduct_mulVec_pos ?_ fun x x0 => ?_⟩
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_neg, transpose_mul, matrixCastEq, transpose_add, transpose_one, transpose_smul, sq, transpose_mul, add_mul,
      mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, mulIdentity_13, mul_neg, ← mul_assoc, mulIdentity_13, neg_mul, neg_neg, one_mul,
      mul_one, mul_assoc]
  · rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, traceIdentity, neg_pos]
    refine traceMemSpan ((TorCondition.posDefInProof h.1).conjTranspose_mul_mul_same ir) ?_ fun e0 => x0 (ir ((xEqZero_13 sp h d ((powIdentity_6 _).2 ⟨x, rfl⟩)
      (submoduleIff_4.2 fun w hw => ?_)).trans (mulVec_zero _).symm))
    · have t := matrixInProof_71 isUnitComap (matrixInProof_21 D.L y *ᵥ Φ *ᵥ x)
      rw [mulVec_mulVec _ (matrixInProof_21 D.L y) (matrixInProof_21 D.L y), matrixEqOne_6 isUnitComap, one_mulVec] at t
      change _ = -(_ * ad L ℝ (matrixInProof_21 L y₁ *ᵥ x))
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc _ Φ, hr, mulVec_mulVec, etaleLam, ← mulVec_mulVec,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hr, transpose_mul, show D.summableGtExp y = -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L y) from rfl,
        ← Matrix.mul_assoc, Matrix.mul_assoc Φᵀ, Matrix.mul_assoc Φᵀ (-_), neg_mul, mul_assoc (isKillingDistinct D.L ℝ), t, mul_neg,
        ← mul_assoc, mulIdentity_13, neg_mul, mul_assoc (isKillingDistinct D.L ℝ), Matrix.mul_neg Φᵀ (-_), Matrix.neg_mul]
    · obtain ⟨v, rfl⟩ := (powIdentity_6 w).1 hw
      rw [mulVecDotProductEq, mulVec_mulVec, ← hr, e0, Matrix.mul_zero, zero_mulVec, neg_zero]

end PureShimura.Top.MulVecNegTopTheory
