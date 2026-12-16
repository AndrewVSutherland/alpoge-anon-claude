import P.LocalDegreesAtPrimes.ImageDefectSums.SubStepCondition

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SummableNeTopOfTsumNeTopTheory
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod Matrix

private theorem mulIdentity_694 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem matrixEqOne_73 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    intMatrixCast R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem matrixIdentity_108 {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι ℤ) :
    mvPolynomialFractionRing (intMatrixCast (𝓞 F) t) = intMatrixCast F t := by
  ext k i
  simp [mvPolynomialFractionRing, intMatrixCast]

variable {A₀ : ArithmeticGaussianGeometry} {F : Type} [Field F] [NumberField F]

private theorem valueNonneg_29 (B : NumberFieldPrimesPlaceDegData A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ)
    (S : B.M.Sub ι) : 0 ≤ B.rankLeMinpoly t S :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem grpOverBound_5 (B : NumberFieldPrimesPlaceDegData A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (ℓ : Nat.Primes)
    (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : (B.grpOver ℓ S).map t ≤ B.grpOver ℓ (S.map (intMatrixCast F t)) :=
  calc (B.grpOver ℓ S).map t = B.op ℓ (intMatrixCast (𝓞 F) t) (B.grpOver ℓ S) := (B.matrixInProof_101 ℓ t _).symm
    _ ≤ B.grpOver ℓ (S.map (mvPolynomialFractionRing (intMatrixCast (𝓞 F) t))) := B.matrixSub_2 ℓ _ S
    _ = B.grpOver ℓ (S.map (intMatrixCast F t)) := by rw [matrixIdentity_108]

private theorem grpOverBound_8 (B : NumberFieldPrimesPlaceDegData A₀ F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ℓ : Nat.Primes)
    {u v : Matrix ι ι ℤ} (hvu : v * u = 1) (huv : u * v = 1) (S : B.M.Sub ι) :
    B.grpOver ℓ (S.map (intMatrixCast F u)) ≤ (B.grpOver ℓ S).map u := by
  have h := grpOverBound_5 B ℓ v (S.map (intMatrixCast F u))
  rw [SubmoduleSystem.Sub.hIdentity, ← mulIdentity_694, hvu, matrixEqOne_73, SubmoduleSystem.Sub.matrixEqS] at h
  calc B.grpOver ℓ (S.map (intMatrixCast F u)) = ((B.grpOver ℓ (S.map (intMatrixCast F u))).map v).map u := by
        rw [SubmoduleSystem.Sub.hIdentity, huv, SubmoduleSystem.Sub.matrixEqS]
    _ ≤ (B.grpOver ℓ S).map u := SubmoduleSystem.Sub.monoIdentity u h

private def mvPolynomialDvdAeval : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 1 0 1

private def mvPolynomialInProof_72 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 (-1) 0 1

private theorem mvPolynomialEqOne_9 : mvPolynomialInProof_72 * mvPolynomialDvdAeval = 1 := by
  simp [mvPolynomialDvdAeval, mvPolynomialInProof_72, fromBlocks_multiply]

private theorem mvPolynomialEqOne_16 : mvPolynomialDvdAeval * mvPolynomialInProof_72 = 1 := by
  simp [mvPolynomialDvdAeval, mvPolynomialInProof_72, fromBlocks_multiply]

private theorem matrixEqFromCols : projLeftMatrix Unit Unit * mvPolynomialDvdAeval = fromCols 1 1 := by
  ext k (i | i) <;> simp [mvPolynomialDvdAeval, mul_apply, projLeftMatrix]

private theorem fromBlocksIdentity_20 (R : Type) [CommRing R] : intMatrixCast R mvPolynomialDvdAeval = fromBlocks 1 1 0 1 := by
  ext (k | k) (i | i) <;> simp [mvPolynomialDvdAeval, intMatrixCast]

private theorem matrixIdentity_150 (R : Type) [CommRing R] :
    intMatrixCast R (fromCols (1 : Matrix Unit Unit ℤ) 1) =
        (fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) R) := by
  ext i (j | j) <;> simp [intMatrixCast]

private theorem arithmeticActionMatrix {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W]
    (x : Unit → W) :
    arithmeticAction W (intMatrixCast R (inclRightMatrix Unit Unit)) x = Sum.elim (0 : Unit → W) x := by
  ext (i | k) <;> simp [arithmeticActionEqSum, inclRightMatrix, intMatrixCast]

private theorem directSumSubmodulesIdentity_22 (B : NumberFieldPrimesPlaceDegData A₀ F) (S S' : B.M.Sub Unit) :
    ((S.directSum S').map (intMatrixCast F mvPolynomialDvdAeval)).map (intMatrixCast F (projLeftMatrix Unit Unit)) = S ⊔ S' := by
  rw [SubmoduleSystem.Sub.hIdentity, ← mulIdentity_694, matrixEqFromCols, matrixIdentity_150, SubmoduleSystem.Sub.directSumSubmodulesIdentity,
      SubmoduleSystem.Sub.matrixEqS,
    SubmoduleSystem.Sub.matrixEqS]

private theorem directSumSubmodulesIdentity_19 (B : NumberFieldPrimesPlaceDegData A₀ F) (S S' : B.M.Sub Unit) :
    ((S.directSum S').map (intMatrixCast F mvPolynomialDvdAeval)).comap (intMatrixCast F (inclRightMatrix Unit Unit)) = S ⊓ S' :=
        SubmoduleSystem.Sub.aEqB fun y => by
  simp only [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.specIffTop, SubmoduleSystem.Sub.iffIff, SubmoduleSystem.Sub.directSumSubmodulesIffInl, arithmeticActionMatrix,
      fromBlocksIdentity_20,
    arithmeticActionEqElim_2, arithmeticActionEqEval, arithmeticActionEqZero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, e⟩
    have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 :=
        funext fun i => congrFun e (.inl i)
    obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
    exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
    ext (i | i) <;> simp

private theorem matrixBound_146 (B : NumberFieldPrimesPlaceDegData A₀ F) (ℓ : Nat.Primes) (S S' : B.M.Sub Unit)
    (h : B.relGrpOver ℓ (projLeftMatrix Unit Unit) ((S.directSum S').map (intMatrixCast F mvPolynomialDvdAeval)) ≠ ∞) :
    B.relGrpOver_2 ℓ S S' ≤ (B.relGrpOver ℓ (projLeftMatrix Unit Unit) ((S.directSum S').map (intMatrixCast F mvPolynomialDvdAeval))).toReal := by
  have hle : (B.grpOver ℓ ((S.directSum S').map (intMatrixCast F mvPolynomialDvdAeval))).map (projLeftMatrix Unit Unit) ≤
      B.grpOver ℓ S ⊔ B.grpOver ℓ S' :=
    calc (B.grpOver ℓ ((S.directSum S').map (intMatrixCast F mvPolynomialDvdAeval))).map (projLeftMatrix Unit Unit)
        ≤ ((B.grpOver ℓ (S.directSum S')).map mvPolynomialDvdAeval).map (projLeftMatrix Unit Unit) :=
          SubmoduleSystem.Sub.monoIdentity _ (grpOverBound_8 B ℓ mvPolynomialEqOne_9 mvPolynomialEqOne_16 _)
      _ = B.grpOver ℓ S ⊔ B.grpOver ℓ S' := by
          rw [SubmoduleSystem.Sub.hIdentity, matrixEqFromCols, B.subInProof_17, SubmoduleSystem.Sub.directSumSubmodulesIdentity, SubmoduleSystem.Sub.matrixEqS,
              SubmoduleSystem.Sub.matrixEqS]
  unfold NumberFieldPrimesPlaceDegData.relGrpOver at h ⊢
  rw [directSumSubmodulesIdentity_22] at h ⊢
  exact ENNReal.toReal_mono h (MeasuredSubmoduleSystem.relBound _ _ hle)

private theorem relBound_45 (B : NumberFieldPrimesPlaceDegData A₀ F) (S S' : B.M.Sub Unit)
    (h : B.primesENNReal (projLeftMatrix Unit Unit) ((S.directSum S').map (intMatrixCast F mvPolynomialDvdAeval)) ≠ ∞) :
    B.withZeroMultiplicative S S' ≤ B.rankLeMinpoly (projLeftMatrix Unit Unit) ((S.directSum S').map (intMatrixCast F mvPolynomialDvdAeval)) := by
  have fin : ∀ ℓ : Nat.Primes, B.relGrpOver ℓ (projLeftMatrix Unit Unit)
      ((S.directSum S').map (intMatrixCast F mvPolynomialDvdAeval)) ≠ ∞ := by
    intro ℓ htop
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (B.relGrpOver ℓ (projLeftMatrix Unit Unit) ((S.directSum S').map (intMatrixCast F mvPolynomialDvdAeval))).toReal := by
    have := ENNReal.summable_toReal h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using this
  have hle : ∀ ℓ : Nat.Primes, Real.log ℓ * B.relGrpOver_2 ℓ S S' ≤
      Real.log ℓ * (B.relGrpOver ℓ (projLeftMatrix Unit Unit) ((S.directSum S').map (intMatrixCast F mvPolynomialDvdAeval))).toReal :=
          fun ℓ =>
    mul_le_mul_of_nonneg_left (matrixBound_146 B ℓ S S' (fin ℓ)) (Real.log_natCast_nonneg _)
  have houseNonneg : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * B.relGrpOver_2 ℓ S S' := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le houseNonneg hle) hsum

private theorem univSupLeOne : maxEntryNatAbs mvPolynomialDvdAeval ≤ 1 :=
  Finset.sup_le fun p _ => by rcases p with ⟨k | k, i | i⟩ <;> simp [mvPolynomialDvdAeval]

private theorem logUnivLeLog_2 : logRowSupportCost mvPolynomialDvdAeval ≤
    Real.log (1 + (2 : ℕ)) + Real.log (1 + (1 : ℕ)) := by
  have e : mvPolynomialDvdAeval = fromRows (fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) := rfl
  have h₁ := MatrixDegreeCalculus.cardBound_11 (g := fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 2) fun k =>
    ⟨{.inl k, .inr k}, Finset.card_le_two, by rintro (i | i) <;> simp⟩
  have h₂ := MatrixDegreeCalculus.cardBound_11 (g := fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 1) fun k =>
    ⟨{.inr k}, (Finset.card_singleton _).le, by rintro (i | i) <;> simp⟩
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [e, MatrixDegreeCalculus.matrixEqAdd_9]
  exact_mod_cast add_le_add h₁ h₂

theorem subCondition_2 : SubCondition_5 := by
  intro A S S' hS hS'
  have hX : A.B.IsStepGenerated (S.directSum S') := SubmoduleSystem.GeneratedBy.directSumSubmodules hS hS'
  have hSubmoduleSubfieldIdentity_2 : A.B.IsStepGenerated ((S.directSum S').map (intMatrixCast A.F mvPolynomialDvdAeval)) := SubmoduleSystem.GeneratedBy.map _ hX
  have inj : Function.Injective mvPolynomialDvdAeval.mulVec := fun x y e => by
    have := congrArg mvPolynomialInProof_72.mulVec e
    simpa [mulVec_mulVec, mvPolynomialEqOne_9] using this
  have himgImpl := A.dg.evalDistinct mvPolynomialDvdAeval _ hX inj
  have hCutEqMin := A.dg.cut _ hSubmoduleSubfieldIdentity_2
  rw [directSumSubmodulesIdentity_22, directSumSubmodulesIdentity_19] at hCutEqMin
  rw [A.dg.directSumSubmodules _ _ hS hS'] at himgImpl
  have hUnfoldIdentity := valueNonneg_29 A.B mvPolynomialDvdAeval (S.directSum S')
  have hRelBoundIdentity_4 := relBound_45 A.B S S' (A.dg.summable (projLeftMatrix Unit Unit) _ hSubmoduleSubfieldIdentity_2)
  have hnorm : Real.log (maxEntryNatAbs mvPolynomialDvdAeval) ≤ 0 :=
    Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast univSupLeOne)
  have hlg := mul_nonpos_of_nonneg_of_nonpos (FiniteMassSubmoduleSystem.valueNonneg_5 (S.directSum S')) hnorm
  have hrows := logUnivLeLog_2
  have oneLeLog_6 : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have existsAdjoinRange_2 : Real.log (1 + (1 : ℕ)) = Real.log 2 := by norm_num
  have hFromCols := Real.log_two_lt_d9
  simp only [Fintype.card_sum, Fintype.card_unit] at hCutEqMin
  simp only [SubmoduleMaskElimMaskData.asIdealEqP]
  push_cast at hCutEqMin
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SummableNeTopOfTsumNeTopTheory
