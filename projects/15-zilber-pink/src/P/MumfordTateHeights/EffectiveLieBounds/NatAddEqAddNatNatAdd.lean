import P.MumfordTateHeights.EffectiveLieBounds.SubringSubalgebra
import P.MumfordTateHeights.EffectiveLieBounds.Submodule
import P.MumfordTateHeights.EffectiveLieBounds.WittVector
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.EffectiveLieBounds
open Matrix Complex SiegelModularVarieties
open OptimalSubvarieties.ThetaValueBounds (valuationLePow Ext)
open OptimalSubvarieties.PolynomialBounds (IBImpl aevalIdentity_14 matrixInProof_208 cardFactorial ofRealEqOne MvPolynomialTotalDegreeCondition_2 SmoothHypersurfacesImpl)
variable {g r : ℕ}
variable {g₀ g₁ : ℕ}

theorem intermediateFieldTsumMulTsumOf : UpdateFielCondition := fun g₀ g₁ τ₀ h₀ τ₁ h₁ y => by
  rw [B.intermediateFieldIdentity_14, B.intermediateFieldIdentity_14, B.intermediateFieldIdentity_14, ThetaGaloisAction.intermediateFieldInProof_2, ThetaGaloisAction.intermediateFieldInProof_2, ThetaGaloisAction.intermediateFieldInProof_2,
    tsum_mul_tsum_of_summable_norm (ThetaGaloisAction.summableGtTerm h₀ _) (ThetaGaloisAction.summableGtTerm h₁ _), ← (Fin.appendEquiv g₀ g₁).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [ThetaGaloisAction.term, ThetaGaloisAction.term, ThetaGaloisAction.term, ← B.addEqMul]
  congr 1
  simp [dotProduct, mulVec, Fin.sum_univ_add, ThetaGaloisAction.matrixMatrixEq]
  ring

section bbImpl
variable {R : Type} [CommRing R] {a b c d e f : ℕ}
def bbImpl (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R) : Matrix (Fin (a + b)) (Fin (c + d)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)
variable (A A' : Matrix (Fin a) (Fin c) R) (B B' : Matrix (Fin b) (Fin d) R)
theorem xEqY_58 {X Y : Matrix (Fin (a + b)) (Fin (c + d)) R}
    (h : ∀ x y, X (finSumFinEquiv x) (finSumFinEquiv y) = Y (finSumFinEquiv x) (finSumFinEquiv y)) : X = Y :=
  Matrix.ext (finSumFinEquiv.surjective.forall.2 fun x => finSumFinEquiv.surjective.forall.2 (h x))
theorem mulIdentity_1090 (C : Matrix (Fin c) (Fin e) R) (D : Matrix (Fin d) (Fin f) R) : bbImpl A B * bbImpl C D = bbImpl (A * C) (B * D) := by
  simp [bbImpl, fromBlocks_multiply]
theorem addIdentity_993 : bbImpl A B + bbImpl A' B' = bbImpl (A + A') (B + B') := xEqY_58 (by rintro (x | x) (y | y) <;> simp [bbImpl])
theorem subIdentity_324 : bbImpl A B - bbImpl A' B' = bbImpl (A - A') (B - B') := xEqY_58 (by rintro (x | x) (y | y) <;> simp [bbImpl])
theorem elimCardEq : -bbImpl A B = bbImpl (-A) (-B) := xEqY_58 (by rintro (x | x) (y | y) <;> simp [bbImpl])
theorem elimCardEq_2 (t : R) : t • bbImpl A B = bbImpl (t • A) (t • B) := xEqY_58 (by rintro (x | x) (y | y) <;> simp [bbImpl])
theorem matrixIsUnitEq : (bbImpl A B)ᵀ = bbImpl Aᵀ Bᵀ := xEqY_58 (by rintro (x | x) (y | y) <;> simp [bbImpl])
theorem matrixIsUnitEq_2 {S : Type} [CommRing S] {φ : R → S} (h : φ 0 = 0) : (bbImpl A B).map φ = bbImpl (A.map φ) (B.map φ) :=
  xEqY_58 (by rintro (x | x) (y | y) <;> simp [bbImpl, h])
theorem invEqRightInvMulIdentityEq {A : Matrix (Fin a) (Fin a) R} {B : Matrix (Fin b) (Fin b) R} (h : IsUnit A.det) (h' : IsUnit B.det) :
    (bbImpl A B)⁻¹ = bbImpl A⁻¹ B⁻¹ := inv_eq_right_inv (by rw [mulIdentity_1090, mul_nonsing_inv _ h, mul_nonsing_inv _ h']; simp [bbImpl])
theorem fromBlocksEqCastAdd (A₁ A₂ A₃ A₄ : Matrix (Fin a) (Fin a) R) (B₁ B₂ B₃ B₄ : Matrix (Fin b) (Fin b) R) :
    fromBlocks (bbImpl A₁ B₁) (bbImpl A₂ B₂) (bbImpl A₃ B₃) (bbImpl A₄ B₄) =
      up (Fin.castAdd b) (fromBlocks A₁ A₂ A₃ A₄) + up (Fin.natAdd a) (fromBlocks B₁ B₂ B₃ B₄) := by
  refine Eq.trans ?_ (reindexEqInl finSumFinEquiv _ _)
  ext (i | i) (j | j) <;> induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [bbImpl]
theorem split {n : Type} (X : Matrix (idealMvPowerSeries_2 (a + b)) n R) : X = evalEqZero_2 R (Fin.castAdd b : Fin a → _) * ((evalEqZero_2 R (Fin.castAdd b : Fin a → _))ᵀ * X) +
    evalEqZero_2 R (Fin.natAdd a : Fin b → _) * ((evalEqZero_2 R (Fin.natAdd a : Fin b → _))ᵀ * X) := by
  conv_lhs => rw [← Matrix.one_mul X, ← castAddEqOne a b]
  simp only [up, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
theorem matrixEqCastAdd_4 {m : Type} (X : Matrix m (Fin (r + r)) R) (x j) :
    (X * (ringHomEqSupport r).map (Int.cast : ℤ → R) : Matrix m (Fin r) R) x j = X x (Fin.castAdd r j) + X x (Fin.natAdd r j) := by
  simp [ringHomEqSupport, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply, -Fin.natAdd_eq_addNat]
theorem distBound_5 (x : Fin a) (y : Fin b) : Fin.castAdd b x ≠ Fin.natAdd a y := fun e => by
  have := congrArg Fin.val e; have := x.2; simp at *; omega
theorem mulEqY_2 {n : Type} (X : Matrix (idealMvPowerSeries_2 a) n R) (Y : Matrix (idealMvPowerSeries_2 b) n R) :
    (evalEqZero_2 R (Fin.castAdd b : Fin a → _))ᵀ * (evalEqZero_2 R (Fin.castAdd b : Fin a → _) * X + evalEqZero_2 R (Fin.natAdd a : Fin b → _) * Y) = X ∧
      (evalEqZero_2 R (Fin.natAdd a : Fin b → _))ᵀ * (evalEqZero_2 R (Fin.castAdd b : Fin a → _) * X + evalEqZero_2 R (Fin.natAdd a : Fin b → _) * Y) = Y := by
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, mulEqOne_31 (Fin.castAdd_injective a b), mulEqOne_31 (Fin.natAdd_injective b a),
    mulEqZero_5 distBound_5, mulEqZero_5 fun x y => (distBound_5 y x).symm]
  simp
theorem castAddNatAdd_3 {n : Type} (C : matrixSymplecticGroup a R) (D : matrixSymplecticGroup b R) (X : Matrix (idealMvPowerSeries_2 a) n R) (Y : Matrix (idealMvPowerSeries_2 b) n R) :
    (up (Fin.castAdd b) C + up (Fin.natAdd a) D) * (evalEqZero_2 R (Fin.castAdd b : Fin a → _) * X + evalEqZero_2 R (Fin.natAdd a : Fin b → _) * Y) =
      evalEqZero_2 R (Fin.castAdd b : Fin a → _) * (C * X) + evalEqZero_2 R (Fin.natAdd a : Fin b → _) * (D * Y) := by
  rw [Matrix.add_mul, up, up, Matrix.mul_assoc, Matrix.mul_assoc _ _ (_ + _), (mulEqY_2 X Y).1, (mulEqY_2 X Y).2, Matrix.mul_assoc,
    Matrix.mul_assoc]
theorem mulEqAdd_92 {m n : Type} (X' : Matrix (idealMvPowerSeries_2 a) m R) (Y' : Matrix (idealMvPowerSeries_2 b) m R) (X : Matrix (idealMvPowerSeries_2 a) n R) (Y : Matrix (idealMvPowerSeries_2 b) n R) :
    (evalEqZero_2 R (Fin.castAdd b : Fin a → _) * X' + evalEqZero_2 R (Fin.natAdd a : Fin b → _) * Y')ᵀ * J (Fin (a + b)) R *
      (evalEqZero_2 R (Fin.castAdd b : Fin a → _) * X + evalEqZero_2 R (Fin.natAdd a : Fin b → _) * Y) =
      X'ᵀ * J (Fin a) R * X + Y'ᵀ * J (Fin b) R * Y := by
  rw [transpose_add, transpose_mul, transpose_mul, Matrix.add_mul, Matrix.mul_assoc, mulIdentity_197, Matrix.mul_assoc, mulIdentity_197,
    Matrix.add_mul]
  simp only [Matrix.mul_assoc, (mulEqY_2 X Y).1, (mulEqY_2 X Y).2]
def bddSigmaLe (a : ℕ) (C : matrixSymplecticGroup b R) : matrixSymplecticGroup (a + b) R := up (Fin.castAdd b) 1 + up (Fin.natAdd a) C
theorem castAddIdentity_6 (C C' : matrixSymplecticGroup a R) (D D' : matrixSymplecticGroup b R) :
    (up (Fin.castAdd b) C + up (Fin.natAdd a) D) * (up (Fin.castAdd b) C' + up (Fin.natAdd a) D') =
      up (Fin.castAdd b) (C * C') + up (Fin.natAdd a) (D * D') := by
  simp only [mul_add, add_mul, mulIdentity_140 (Fin.castAdd_injective a b), mulIdentity_140 (Fin.natAdd_injective b a), mulEqZero_24 distBound_5,
    mulEqZero_24 fun x y => (distBound_5 y x).symm, add_zero, zero_add]
theorem symplecticGroupMembership_10 {C : matrixSymplecticGroup b R} (h : C ∈ symplecticGroup (Fin b) R) : bddSigmaLe a C ∈ symplecticGroup (Fin (a + b)) R := by
  have hJImpl : J (Fin (a + b)) R = up (Fin.castAdd b) (J _ R) + up (Fin.natAdd a) (J _ R) := by
    rw [← mul_one (J (Fin (a + b)) R), ← castAddEqOne a b, mul_add, tagEq (mulIdentity_137 _), tagEq (mulIdentity_137 _), mul_one, mul_one]
  rw [SymplecticGroup.mem_iff, hJImpl, bddSigmaLe, transpose_add, mvPolynomialInProof_158, mvPolynomialInProof_158, castAddIdentity_6, castAddIdentity_6, SymplecticGroup.mem_iff.1 h]
  simp
end bbImpl

theorem mulEqAdd_29 {R : Type} [Field R] (p q : OptimalSubvarieties.subringInProof_9 g₀ r R) (p' q' : OptimalSubvarieties.subringInProof_9 g₁ r R) :
    bkImpl (evalEqZero_2 R (Fin.castAdd g₁ : Fin g₀ → _) * p + evalEqZero_2 R (Fin.natAdd g₀ : Fin g₁ → _) * p') (evalEqZero_2 R (Fin.castAdd g₁ : Fin g₀ → _) * q + evalEqZero_2 R (Fin.natAdd g₀ : Fin g₁ → _) * q') =
      bkImpl p q + bkImpl p' q' := by unfold bkImpl; rw [mulEqAdd_92, mulEqAdd_92]; abel
theorem castAddIdentity_7 {τ₀ : Pt g₀} {τ₁ : Pt g₁} (h₀ : τ₀ ∈ pNeEval g₀) (h₁ : τ₁ ∈ pNeEval g₁) :
    ofRealIdentity (bbImpl τ₀ τ₁) = up (Fin.castAdd g₁) (ofRealIdentity τ₀) + up (Fin.natAdd g₀) (ofRealIdentity τ₁) := by
  simp only [ofRealIdentity, matrixIsUnitEq_2 _ _ zero_re, matrixIsUnitEq_2 _ _ zero_im, invEqRightInvMulIdentityEq h₀.2.det_pos.ne'.isUnit h₁.2.det_pos.ne'.isUnit, mulIdentity_1090,
    addIdentity_993, elimCardEq, fromBlocksEqCastAdd]
theorem submatrixIdentityEq (T₀ : Pt (g₀ + r)) (T₁ : Pt (g₁ + r)) : rankLeMinpoly (boundedDegreeMembership T₀ T₁) = bbImpl (rankLeMinpoly T₀) (rankLeMinpoly T₁) :=
  xEqY_58 (by rintro (x | x) (y | y) <;> simp [bbImpl, rankLeMinpoly, boundedDegreeMembership, elimBoxEq])
theorem castAddMorGt {T₀ : Pt (g₀ + r)} {T₁ : Pt (g₁ + r)} (h₀ : T₀ ∈ detEqUniv g₀ r) (h₁ : T₁ ∈ detEqUniv g₁ r) : morSubalgebraEndGt T₀ T₁ =
    mvPolynomialEqAeval (bbImpl (rankLeMinpoly T₀) (rankLeMinpoly T₁)) (evalEqZero_2 ℝ (Fin.castAdd g₁ : Fin g₀ → _) * morGt T₀ + evalEqZero_2 ℝ (Fin.natAdd g₀ : Fin g₁ → _) * morGt T₁) (ssImpl T₀ + ssImpl T₁) := by
  have e2 : zzImpl (boundedDegreeMembership T₀ T₁) = bbImpl (zzImpl T₀) (zzImpl T₁) := xEqY_58 (by rintro (x | x) (y | y) <;> simp [bbImpl, zzImpl, boundedDegreeMembership, elimBoxEq, -Fin.natAdd_eq_addNat])
  have e3Impl : (boundedDegreeMembership T₀ T₁).submatrix (Fin.natAdd _) (Fin.natAdd _) = bbImpl (T₀.submatrix (Fin.natAdd _) (Fin.natAdd _))
      (T₁.submatrix (Fin.natAdd _) (Fin.natAdd _)) := xEqY_58 (by rintro (x | x) (y | y) <;> simp [bbImpl, boundedDegreeMembership, elimBoxEq, -Fin.natAdd_eq_addNat])
  have u₀ : IsUnit ((rankLeMinpoly T₀).map im).det := h₀.2.2.det_pos.ne'.isUnit
  have u₁ : IsUnit ((rankLeMinpoly T₁).map im).det := h₁.2.2.det_pos.ne'.isUnit
  have e4 : morGt (boundedDegreeMembership T₀ T₁) = fromRows (bbImpl (morGt T₀).toRows₁ (morGt T₁).toRows₁) (bbImpl (morGt T₀).toRows₂ (morGt T₁).toRows₂) := by
    simp only [morGt, submatrixIdentityEq, e2, matrixIsUnitEq_2 _ _ zero_re, matrixIsUnitEq_2 _ _ zero_im, invEqRightInvMulIdentityEq u₀ u₁, mulIdentity_1090, subIdentity_324, elimCardEq,
      toRows₁_fromRows, toRows₂_fromRows]
  have e5 : ssImpl (boundedDegreeMembership T₀ T₁) = bbImpl (ssImpl T₀) (ssImpl T₁) := by
    simp only [ssImpl, e2, e3Impl, e4, toRows₂_fromRows, matrixInProof_12, matrixIsUnitEq_2 _ _ ofReal_zero, matrixIsUnitEq, mulIdentity_1090, addIdentity_993, elimCardEq_2]
  rw [morSubalgebraEndGt, pull, submatrixIdentityEq, e4, e5, show matrixInProof_12 (matrixInProof_4 ((ringHomEqSupport r).map Int.cast)) = (ringHomEqSupport r).map Int.cast by ext; simp [matrixInProof_12, matrixInProof_4],
    show matrixInProof_4 ((ringHomEqSupport r).map Int.cast) = (ringHomEqSupport r).map Int.cast by ext; simp [matrixInProof_4]]
  congr 1
  · refine (split _).trans ?_
    rw [mulEqSubmatrix, mulEqSubmatrix]
    congr 2 <;> ext (x | x) j <;> simp [matrixEqCastAdd_4, bbImpl, -Fin.natAdd_eq_addNat]
  · ext i j
    rw [← transpose_transpose (bbImpl _ _), ← transpose_mul, matrixEqCastAdd_4, transpose_apply, transpose_apply, matrixEqCastAdd_4, matrixEqCastAdd_4]
    simp [bbImpl, -Fin.natAdd_eq_addNat]

theorem iffAndCongrRightUniv {m n : Type} [Fintype m] [Fintype n] {D : ℕ} {α : Matrix m n ℚ} :
    MvPolynomialIsHomogeneousCondition_2 D α ↔ 0 < D ∧ ∃ X, D ≤ X ∧ IBImpl X ((D : ℚ) • α) :=
  and_congr_right fun _ => ⟨fun ⟨A, h⟩ => ⟨D + Finset.univ.sup fun p : m × n => (A p.1 p.2).natAbs, Nat.le_add_right _ _, A,
    fun i j => by
      have : (A i j).natAbs ≤ _ := Finset.le_sup (f := fun p : m × n => (A p.1 p.2).natAbs) (Finset.mem_univ (i, j))
      rw [Int.abs_eq_natAbs]; exact_mod_cast this.trans (Nat.le_add_left _ _), h⟩, fun ⟨_, _, A, _, h⟩ => ⟨A, h⟩⟩
theorem iffMatrixSmul {D X : ℕ} (h : D ≤ X) {a : matrixSymplecticGroup g ℚ} {v : OptimalSubvarieties.subringInProof_9 g r ℚ} {v' : Matrix (Fin r) (idealMvPowerSeries_2 g) ℚ} {S : subalgebraInProof_3 r ℚ} :
    IBImpl X ((D : ℚ) • detEqFromCols a v v' S 1 1) ↔
      IBImpl X ((D : ℚ) • a) ∧ IBImpl X ((D : ℚ) • v) ∧ IBImpl X ((D : ℚ) • v') ∧ IBImpl X ((D : ℚ) • S) := by
  have h1 := PolynomialBounds.iffMatrixMono.1 (((PolynomialBounds.matrixInProof_270 (n := Fin r)).smul D).mono ((mul_one D).trans_le h))
  simp only [PolynomialBounds.iffMatrixMono, (e3Impl g r).surjective.forall, Matrix.smul_apply, PolynomialBounds.fromBlocksIdentity_4] at h1 ⊢
  refine ⟨fun H => ⟨fun i j => H (.inl i) (.inl j), fun i j => H (.inl i) (.inr (.inr j)),
    fun i j => H (.inr (.inl i)) (.inl j), fun i j => H (.inr (.inl i)) (.inr (.inr j))⟩, fun ⟨a1, a2, a3, a4Impl⟩ => ?_⟩
  have z : ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = (D : ℚ) • (0 : ℚ) := ⟨0, by simp, by simp⟩
  rintro (i | i | i) (j | j | j)
  exacts [a1 i j, z, a2 i j, a3 i j, h1 i j, a4Impl i j, z, z, h1 i j]

end OptimalSubvarieties.EffectiveLieBounds
