import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SiegelReductionTheory.Submodule
import P.SiegelSubdomainBounds.SiegelReductionTheory.SubmoduleCoefficientNorm
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix Complex

variable {g : ℕ}

private lemma toCIdentity (A B : matrixSymplecticGroup g ℝ) : toC (A * B) = toC A * toC B := by
  ext i j; simp [toC, Matrix.mul_apply]

private abbrev matrixZMod_33 (g : ℕ) : matrixSymplecticGroup g ℂ →+* matrixSymplecticGroup g ℂ := (starRingEnd ℂ).mapMatrix

private lemma aEqB_135 {A B : matrixSymplecticGroup g ℂ} (h : A + A = B + B) : A = B := by
  have h2 : (2 : ℂ) • A = (2 : ℂ) • B := by rw [two_smul, two_smul, h]
  exact smul_right_injective _ two_ne_zero h2

private lemma aEqB_89 {A B : matrixSymplecticGroup g ℂ} (h : A + A + A + A = B + B + B + B) : A = B :=
  aEqB_135 (aEqB_135 (by rw [show A + A + (A + A) = A + A + A + A by abel, h]; abel))

private lemma addIdentity_1120 (L : matrixSymplecticGroup g ℂ) (hL : L * L = L + L) :
    L + (1 + 1 - L) = 1 + 1 ∧ (1 + 1 - L) * (1 + 1 - L) = (1 + 1 - L) + (1 + 1 - L) ∧
      L * (1 + 1 - L) = 0 ∧ (1 + 1 - L) * L = 0 := by
  refine ⟨by abel, ?_, by rw [mul_sub, mul_add, mul_one, hL, sub_self],
    by rw [sub_mul, add_mul, one_mul, hL, sub_self]⟩
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hL]
  abel

private lemma mulEqAdd_124 (L : matrixSymplecticGroup g ℂ) (E : matrixSymplecticGroup g ℂ →ₗ[ℂ] matrixSymplecticGroup g ℂ) (hL : L * L = L + L)
    (hE : ∀ X, E (L * X - X * L) = L * E X - E X * L) :
    (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
    (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
  obtain ⟨-, -, indepInProof_39, -⟩ := addIdentity_1120 L hL
  have hL' : ∀ Z : matrixSymplecticGroup g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : matrixSymplecticGroup g ℂ := 1 + 1 - L with hSubmoduleConditionEqMaxSubmodule
  have hA : ∀ Y : matrixSymplecticGroup g ℂ, L * Y * R + L * Y * R =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) + (L * Y - Y * L) + (L * Y - Y * L) := by
    intro Y; rw [hSubmoduleConditionEqMaxSubmodule]
    simp only [mul_sub, sub_mul, mul_add, mul_one, mul_assoc, hL, hL']
    abel
  have hB : ∀ Y : matrixSymplecticGroup g ℂ, R * Y * L + R * Y * L =
      (L * (L * Y - Y * L) - (L * Y - Y * L) * L) - (L * Y - Y * L) - (L * Y - Y * L) := by
    intro Y; rw [hSubmoduleConditionEqMaxSubmodule]
    simp only [mul_sub, sub_mul, mul_add, add_mul, one_mul, mul_assoc, hL, hL']
    abel
  have hEAImpl : ∀ X, E (L * X * R) = L * E X * R := by
    intro X; apply aEqB_135
    rw [← map_add, hA]
    simp only [map_add, hE]
    rw [hA]
  have algebraMapInProof_155 : ∀ X, E (R * X * L) = R * E X * L := by
    intro X; apply aEqB_135
    rw [← map_add, hB]
    simp only [map_sub, hE]
    rw [hB]
  refine ⟨fun X hX => by rw [← hEAImpl, hX, map_zero], fun X hX1 hX2 => ?_⟩
  have derivInProof_3 : X * L = X + X := by
    have h := hX2
    rw [hSubmoduleConditionEqMaxSubmodule, mul_sub, mul_add, mul_one] at h
    exact (sub_eq_zero.1 h).symm
  have h4 : R * X * L = X + X + X + X := by
    rw [hSubmoduleConditionEqMaxSubmodule, mul_assoc, derivInProof_3]
    simp only [sub_mul, add_mul, one_mul, mul_add, hX1]
    abel
  have hMap_7 : E X + E X + E X + E X = R * E X * L := by
    rw [← algebraMapInProof_155, h4, map_add, map_add, map_add]
  constructor
  · apply aEqB_89
    rw [add_zero, add_zero, add_zero, ← mul_add, ← mul_add, ← mul_add, hMap_7, ← mul_assoc,
      ← mul_assoc, indepInProof_39, zero_mul, zero_mul]
  · apply aEqB_89
    rw [add_zero, add_zero, add_zero, ← add_mul, ← add_mul, ← add_mul, hMap_7, mul_assoc, indepInProof_39, mul_zero]

private lemma mulIdentity_1302 (L : matrixSymplecticGroup g ℂ) (E : matrixSymplecticGroup g ℂ →ₗ[ℂ] matrixSymplecticGroup g ℂ) (hL : L * L = L + L)
    (hMatrixZModEqAdd : matrixZMod_33 g L = 1 + 1 - L) (matrixZMod_47 : ∀ X, matrixZMod_33 g (E X) = E (matrixZMod_33 g X))
    (h0 : ∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0)
    (h1 : ∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) :
    ∀ X, E (L * X - X * L) = L * E X - E X * L := by
  obtain ⟨hsum, hCardLeR, indepInProof_39, injectiveAlgebraMap_25⟩ := addIdentity_1120 L hL
  have hL' : ∀ Z : matrixSymplecticGroup g ℂ, L * (L * Z) = L * Z + L * Z := fun Z => by rw [← mul_assoc, hL, add_mul]
  set R : matrixSymplecticGroup g ℂ := 1 + 1 - L with hSubmoduleConditionEqMaxSubmodule
  have hR' : ∀ Z : matrixSymplecticGroup g ℂ, R * (R * Z) = R * Z + R * Z := fun Z => by rw [← mul_assoc, hCardLeR, add_mul]
  have hMulEqMulAssoc_6 : ∀ Z : matrixSymplecticGroup g ℂ, L * (R * Z) = 0 := fun Z => by rw [← mul_assoc, indepInProof_39, zero_mul]
  have hMulEqMulAssoc : ∀ Z : matrixSymplecticGroup g ℂ, R * (L * Z) = 0 := fun Z => by rw [← mul_assoc, injectiveAlgebraMap_25, zero_mul]
  have rangeConsConsEmpty : ∀ X, matrixZMod_33 g (matrixZMod_33 g X) = X := fun X => by ext i j; simp [matrixZMod_33]
  have hMatrixZModEqMapSub : matrixZMod_33 g R = L := by rw [hSubmoduleConditionEqMaxSubmodule, map_sub, map_add, map_one, hMatrixZModEqAdd, hSubmoduleConditionEqMaxSubmodule]; abel
  intro X
  have hp := h1 (R * X * L) (by rw [← mul_assoc, ← mul_assoc, indepInProof_39, zero_mul, zero_mul])
    (by rw [mul_assoc, indepInProof_39, mul_zero])
  have hS := h1 (R * matrixZMod_33 g X * L) (by rw [← mul_assoc, ← mul_assoc, indepInProof_39, zero_mul, zero_mul])
    (by rw [mul_assoc, indepInProof_39, mul_zero])
  have hT : E (L * X * R) = matrixZMod_33 g (E (R * matrixZMod_33 g X * L)) := by
    rw [matrixZMod_47, map_mul (matrixZMod_33 g), map_mul (matrixZMod_33 g), hMatrixZModEqMapSub, hMatrixZModEqAdd, rangeConsConsEmpty]
  have hn1 : R * E (L * X * R) = 0 := by
    have h := congrArg (matrixZMod_33 g) hS.1
    rw [map_mul, map_zero, hMatrixZModEqAdd] at h
    rw [hT, h]
  have hn2 : E (L * X * R) * L = 0 := by
    have h := congrArg (matrixZMod_33 g) hS.2
    rw [map_mul, map_zero, hMatrixZModEqMapSub] at h
    rw [hT, h]
  obtain ⟨X₀, hValuationIdentity_3⟩ : ∃ X₀ : matrixSymplecticGroup g ℂ, X₀ = X + X + X + X - R * X * L - L * X * R := ⟨_, rfl⟩
  have varsX_5 : L * X₀ * R = 0 := by
    rw [hValuationIdentity_3]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hCardLeR, hMulEqMulAssoc_6, hL', zero_mul]
    abel
  have hVarsX : R * X₀ * L = 0 := by
    rw [hValuationIdentity_3]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, hL, hMulEqMulAssoc, hR', zero_mul]
    abel
  have hz1Impl : L * E X₀ * R = 0 := h0 X₀ varsX_5
  have hz2 : R * E X₀ * L = 0 := by
    have hc : matrixZMod_33 g (R * X₀ * L) = L * matrixZMod_33 g X₀ * R := by rw [map_mul, map_mul, hMatrixZModEqMapSub, hMatrixZModEqAdd]
    have h := h0 (matrixZMod_33 g X₀) (by rw [← hc, hVarsX, map_zero])
    rw [← matrixZMod_47] at h
    have h' := congrArg (matrixZMod_33 g) h
    rwa [map_mul, map_mul, hMatrixZModEqAdd, hMatrixZModEqMapSub, rangeConsConsEmpty, map_zero] at h'
  have hz : L * E X₀ = E X₀ * L := by
    apply aEqB_135
    calc L * E X₀ + L * E X₀ = L * E X₀ * (L + R) := by rw [hsum, mul_add, mul_one]
      _ = (L + R) * E X₀ * L := by rw [mul_add, hz1Impl, add_zero, add_mul, add_mul, hz2, add_zero]
      _ = E X₀ * L + E X₀ * L := by rw [hsum, add_mul, add_mul, one_mul]
  have hpL : E (R * X * L) * L = E (R * X * L) + E (R * X * L) := by
    calc E (R * X * L) * L = E (R * X * L) * (L + R) - E (R * X * L) * R := by rw [mul_add]; abel
      _ = _ := by rw [hsum, hp.2, mul_add, mul_one, sub_zero]
  have hltImpl : L * E (L * X * R) = E (L * X * R) + E (L * X * R) := by
    calc L * E (L * X * R) = (L + R) * E (L * X * R) - R * E (L * X * R) := by rw [add_mul]; abel
      _ = _ := by rw [hsum, hn1, add_mul, one_mul, sub_zero]
  have hsplit : R * X * L + L * X * R + X₀ = X + X + X + X := by rw [hValuationIdentity_3]; abel
  have h4 : E X + E X + E X + E X = E (R * X * L) + E (L * X * R) + E X₀ := by
    have hMap_7 : E (X + X + X + X) = E X + E X + E X + E X := by simp only [map_add]
    rw [← hMap_7, ← hsplit, map_add, map_add]
  have hI : E (L * X - X * L) + E (L * X - X * L) = E (L * X * R) - E (R * X * L) := by
    rw [← map_add, ← map_sub]
    congr 1
    rw [hSubmoduleConditionEqMaxSubmodule]
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_assoc]
    abel
  have step : L * (E X + E X + E X + E X) - (E X + E X + E X + E X) * L =
      (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) + (L * E X - E X * L) := by
    simp only [mul_add, add_mul]; abel
  apply aEqB_89
  rw [← step, h4, show E (L * X - X * L) + E (L * X - X * L) + E (L * X - X * L) +
      E (L * X - X * L) = (E (L * X - X * L) + E (L * X - X * L)) +
      (E (L * X - X * L) + E (L * X - X * L)) by abel, hI]
  simp only [mul_add, add_mul, hp.1, hpL, hltImpl, hn2, hz]
  abel

private lemma fromColsIdentity_7 (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromCols A B = fromCols (c • A) (c • B) := by
  ext i (j | j) <;> simp

private lemma fromRowsIdentity_5 (c : ℂ) (A B : Matrix (Fin g) (Fin g) ℂ) :
    c • fromRows A B = fromRows (c • A) (c • B) := by
  ext (i | i) j <;> simp

private lemma fromColsIdentity_11 (X Y hLeOfSuccLe : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * hLeOfSuccLe = 1) :
    fromCols 1 (-(X + s • Y)) * fromBlocks (X * hLeOfSuccLe) (-(Y + X * hLeOfSuccLe * X)) hLeOfSuccLe (-(hLeOfSuccLe * X)) =
      -s • fromCols 1 (-(X + s • Y)) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (hLeOfSuccLe * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromCols_mul_fromBlocks _ _ _ _ _ _).trans ?_
  rw [fromColsIdentity_7]
  refine (fromCols_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [one_mul, add_mul, mul_add, neg_mul, mul_neg, smul_mul_assoc, mul_assoc, h, h',
      neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add, smul_smul, hs] <;>
    module

private lemma fromBlocksEqFromRows_2 (X Y hLeOfSuccLe : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : hLeOfSuccLe * Y = 1) :
    fromBlocks (X * hLeOfSuccLe) (-(Y + X * hLeOfSuccLe * X)) hLeOfSuccLe (-(hLeOfSuccLe * X)) * fromRows (X + s • Y) 1 =
      s • fromRows (X + s • Y) 1 := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, hLeOfSuccLe * (Y * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  refine (fromBlocks_mul_fromRows _ _ _ _ _ _).trans ?_
  rw [fromRowsIdentity_5]
  refine (fromRows_ext_iff _ _ _ _).2 ⟨?_, ?_⟩ <;>
    simp only [mul_one, mul_add, mul_smul_comm, mul_assoc, h, neg_add_rev, smul_add,
      smul_smul, hs] <;>
    module

private lemma fromBlocksEqFromRows (X Y hLeOfSuccLe : Matrix (Fin g) (Fin g) ℂ) (s : ℂ) (hs : s * s = -1)
    (h : Y * hLeOfSuccLe = 1) (h₂ : hLeOfSuccLe * Y = 1) :
    1 + s • fromBlocks (X * hLeOfSuccLe) (-(Y + X * hLeOfSuccLe * X)) hLeOfSuccLe (-(hLeOfSuccLe * X)) =
      fromRows (X - s • Y) 1 * (fromCols (s • hLeOfSuccLe) (-(s • (hLeOfSuccLe * (X + s • Y))))) := by
  have h' : ∀ Z : Matrix (Fin g) (Fin g) ℂ, Y * (hLeOfSuccLe * Z) = Z := fun Z => by
    rw [← mul_assoc, h, one_mul]
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  congr 1 <;>
    simp only [one_mul, mul_one, mul_add, sub_mul, mul_neg, smul_mul_assoc,
      mul_smul_comm, mul_assoc, h, h', h₂, neg_add_rev, smul_neg, neg_smul, neg_neg, smul_add,
      smul_sub, smul_smul, hs] <;>
    module

private lemma matrixIdentity_1103 (τ : Pt g) (hτ : τ ∈ pNeEval g) :
    matrixInProof_36 τ * toC (ofRealIdentity τ) = -I • matrixInProof_36 τ ∧ toC (ofRealIdentity τ) * matrixInProof_37 τ = I • matrixInProof_37 τ ∧
    (∃ M : Matrix (idealMvPowerSeries_2 g) (Fin g) ℂ, 1 + I • toC (ofRealIdentity τ) = M * matrixInProof_36 τ) ∧
    (∃ K : Matrix (Fin g) (idealMvPowerSeries_2 g) ℂ, 1 - I • toC (ofRealIdentity τ) = matrixInProof_37 τ * K) := by
  set x := τ.map re
  set y := τ.map im
  have hdetImpl : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.2.isUnit
  have hC : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A * B).map ofReal = A.map ofReal * B.map ofReal :=
    fun A B => Matrix.map_mul (f := ofRealHom)
  have h₁ : y.map ofReal * y⁻¹.map ofReal = 1 := by
    rw [← hC, mul_nonsing_inv _ hdetImpl, Matrix.map_one _ ofReal_zero ofReal_one]
  have h₂ : y⁻¹.map ofReal * y.map ofReal = 1 := by
    rw [← hC, nonsing_inv_mul _ hdetImpl, Matrix.map_one _ ofReal_zero ofReal_one]
  have hOfRealIdentity_6 : τ = x.map ofReal + I • y.map ofReal := by
    ext i j; apply Complex.ext <;> simp [x, y]
  have hJImpl : toC (ofRealIdentity τ) = fromBlocks (x.map ofReal * y⁻¹.map ofReal)
      (-(y.map ofReal + x.map ofReal * y⁻¹.map ofReal * x.map ofReal)) (y⁻¹.map ofReal)
      (-(y⁻¹.map ofReal * x.map ofReal)) := by
    have hN : ∀ A : Matrix (Fin g) (Fin g) ℝ, (-A).map ofReal = -(A.map ofReal) := fun A => by
      ext; simp
    have hA : ∀ A B : Matrix (Fin g) (Fin g) ℝ, (A + B).map ofReal = A.map ofReal + B.map ofReal :=
      fun A B => by ext; simp
    simp only [toC, ofRealIdentity, Matrix.fromBlocks_map, hN, hA, hC]
    rfl
  have hQ : matrixInProof_36 τ = fromCols 1 (-(x.map ofReal + I • y.map ofReal)) := by rw [matrixInProof_36, ← hOfRealIdentity_6]
  have hP : matrixInProof_37 τ = fromRows (x.map ofReal + I • y.map ofReal) 1 := by rw [matrixInProof_37, ← hOfRealIdentity_6]
  have hIooIdentity : I * I = -1 := I_mul_I
  have hMulEqNegMulNeg : -I * -I = -1 := by rw [neg_mul_neg, I_mul_I]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hJImpl, hQ]; exact fromColsIdentity_11 _ _ _ I hIooIdentity h₁
  · rw [hJImpl, hP]; exact fromBlocksEqFromRows_2 _ _ _ I hIooIdentity h₂
  · refine ⟨fromRows (x.map ofReal - I • y.map ofReal) 1 * (I • y⁻¹.map ofReal), ?_⟩
    rw [hJImpl, fromBlocksEqFromRows _ _ _ I hIooIdentity h₁ h₂, hQ, Matrix.mul_assoc]
    congr 1
    rw [mul_fromCols, mul_one, mul_neg, smul_mul_assoc]
  · refine ⟨fromCols (-I • y⁻¹.map ofReal)
      (-(-I • (y⁻¹.map ofReal * (x.map ofReal + -I • y.map ofReal)))), ?_⟩
    have := fromBlocksEqFromRows (x.map ofReal) (y.map ofReal) (y⁻¹.map ofReal) (-I) hMulEqNegMulNeg h₁ h₂
    rw [neg_smul, ← sub_eq_add_neg, neg_smul, sub_neg_eq_add] at this
    rw [hJImpl, this, hP]
    simp only [neg_smul]

private lemma blockTriangularIff (Q : Matrix (Fin g) (idealMvPowerSeries_2 g) ℂ) (P : Matrix (idealMvPowerSeries_2 g) (Fin g) ℂ) (MatrixSuccCondition : matrixSymplecticGroup g ℂ)
    (realInProof_73 : Q * MatrixSuccCondition = -I • Q) (hJP : MatrixSuccCondition * P = I • P)
    (hL : ∃ M : Matrix (idealMvPowerSeries_2 g) (Fin g) ℂ, 1 + I • MatrixSuccCondition = M * Q)
    (hR : ∃ K : Matrix (Fin g) (idealMvPowerSeries_2 g) ℂ, 1 - I • MatrixSuccCondition = P * K) (W : matrixSymplecticGroup g ℂ) :
    (Q * W * P = 0 ↔ (1 + I • MatrixSuccCondition) * W * (1 - I • MatrixSuccCondition) = 0) ∧
    (Q * W = 0 ↔ (1 + I • MatrixSuccCondition) * W = 0) ∧ (W * P = 0 ↔ W * (1 - I • MatrixSuccCondition) = 0) := by
  obtain ⟨M, hM⟩ := hL
  obtain ⟨K, hK⟩ := hR
  have hLogLeJ : Q * (1 + I • MatrixSuccCondition) = (2 : ℂ) • Q := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, realInProof_73, smul_smul, mul_neg, I_mul_I, neg_neg,
      one_smul, two_smul]
  have hRP : (1 - I • MatrixSuccCondition) * P = (2 : ℂ) • P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJP, smul_smul, I_mul_I, neg_smul, one_smul,
      sub_neg_eq_add, two_smul]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hM, hK, show M * Q * W * (P * K) = M * (Q * W * P) * K by simp only [Matrix.mul_assoc], h,
      Matrix.mul_zero, Matrix.zero_mul]
  · have e : Q * ((1 + I • MatrixSuccCondition) * W * (1 - I • MatrixSuccCondition)) * P = (2 : ℂ) • (2 : ℂ) • (Q * W * P) := by
      rw [show Q * ((1 + I • MatrixSuccCondition) * W * (1 - I • MatrixSuccCondition)) * P = Q * (1 + I • MatrixSuccCondition) * W * ((1 - I • MatrixSuccCondition) * P) by
        simp only [Matrix.mul_assoc], hLogLeJ, hRP]
      simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [h, Matrix.mul_zero, Matrix.zero_mul] at e
    simpa [h2] using e.symm
  · rw [hM, Matrix.mul_assoc, h, Matrix.mul_zero]
  · have e : Q * ((1 + I • MatrixSuccCondition) * W) = (2 : ℂ) • (Q * W) := by
      rw [← Matrix.mul_assoc, hLogLeJ, Matrix.smul_mul]
    rw [h, Matrix.mul_zero] at e
    simpa [h2] using e.symm
  · rw [hK, ← Matrix.mul_assoc, h, Matrix.zero_mul]
  · have e : W * (1 - I • MatrixSuccCondition) * P = (2 : ℂ) • (W * P) := by
      rw [Matrix.mul_assoc, hRP, Matrix.mul_smul]
    rw [h, Matrix.zero_mul] at e
    simpa [h2] using e.symm

private def toFunMapAdd_29 (v : DerivationConstLinOrdCases g ℂ) : matrixSymplecticGroup g ℂ →ₗ[ℂ] matrixSymplecticGroup g ℂ where
  toFun := eNNRealIdentity v
  map_add' A B := by ext i j; simp [eNNRealIdentity, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by ext i j; simp [eNNRealIdentity, Finset.mul_sum, mul_left_comm]

private lemma toCIdentity_3 (A B : matrixSymplecticGroup g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

private lemma injectiveToC : Function.Injective (toC : matrixSymplecticGroup g ℝ → matrixSymplecticGroup g ℂ) :=
  Matrix.map_injective ofReal_injective

private lemma xEqToC (X : matrixSymplecticGroup g ℂ) : X = toC (X.map re) + I • toC (X.map im) := by
  ext i j; apply Complex.ext <;> simp [toC]

private lemma castToC (v : DerivationConstLinOrdCases g ℤ) (U : matrixSymplecticGroup g ℝ) :
    toFunMapAdd_29 (v.map (Int.cast : ℤ → ℂ)) (toC U) = toC (eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) U) := by
  ext i j; simp [toFunMapAdd_29, eNNRealIdentity, toC]

private lemma iffCastToC (v : DerivationConstLinOrdCases g ℤ) (J : matrixSymplecticGroup g ℝ) :
    (∀ X, toFunMapAdd_29 (v.map (Int.cast : ℤ → ℂ)) ((1 + I • toC J) * X - X * (1 + I • toC J)) =
      (1 + I • toC J) * toFunMapAdd_29 (v.map (Int.cast : ℤ → ℂ)) X -
        toFunMapAdd_29 (v.map (Int.cast : ℤ → ℂ)) X * (1 + I • toC J)) ↔
    ∀ Y, eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) (J * Y - Y * J) =
      J * eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) Y - eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) Y * J := by
  have logInProof_160 : ∀ X : matrixSymplecticGroup g ℂ,
      (1 + I • toC J) * X - X * (1 + I • toC J) = I • (toC J * X - X * toC J) := by
    intro X
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have hD : ∀ U : matrixSymplecticGroup g ℝ, toC J * toC U - toC U * toC J = toC (J * U - U * J) := by
    intro U; rw [toCIdentity_3, toCIdentity, toCIdentity]
  have hsplit : ∀ A B : matrixSymplecticGroup g ℂ,
      toC J * (A + I • B) - (A + I • B) * toC J = (toC J * A - A * toC J) + I • (toC J * B - B * toC J) := by
    intro A B
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  simp only [logInProof_160, map_smul]
  constructor
  · intro h Y
    have h' := smul_right_injective (matrixSymplecticGroup g ℂ) I_ne_zero (h (toC Y))
    simp only [hD, castToC] at h'
    exact injectiveToC h'
  · intro h X
    congr 1
    rw [xEqToC X, hsplit, map_add, map_smul, map_add, map_smul, hD, hD, castToC, castToC,
      castToC, castToC, hsplit, hD, hD, h, h]

theorem hJdefCast : LieCastCondition_2 := by
  intro g 𝔩 N v τ₀ h₀ hP τ hτ
  set J := ofRealIdentity τ with hJdef
  set E := toFunMapAdd_29 (v.map (Int.cast : ℤ → ℂ)) with hBallIdentity_2
  set L : matrixSymplecticGroup g ℂ := 1 + I • toC J with hLdef
  have hJJ : J * J = -1 := ((coefficientNormInProof_2 g).1 τ hτ).1
  have hJcImpl : toC J * toC J = -1 := by
    rw [← toCIdentity, hJJ]; ext i j; simp [toC, Matrix.one_apply]; split_ifs <;> simp
  have hL2 : L * L = L + L := by
    simp only [hLdef, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hJcImpl,
      smul_add, smul_smul, I_mul_I]
    module
  have hR : (1 + 1 - L : matrixSymplecticGroup g ℂ) = 1 - I • toC J := by rw [hLdef]; abel
  have hMatrixZModEqAdd : matrixZMod_33 g L = 1 + 1 - L := by
    rw [hR]; ext i j; simp [hLdef, toC, matrixZMod_33, Matrix.one_apply]; ring
  have matrixZMod_47 : ∀ X, matrixZMod_33 g (E X) = E (matrixZMod_33 g X) := by
    intro X; ext i j; simp [hBallIdentity_2, toFunMapAdd_29, eNNRealIdentity, matrixZMod_33]
  obtain ⟨realInProof_73, hJP, hM, hK⟩ := matrixIdentity_1103 τ hτ
  have hf1 : ∀ W, (matrixInProof_36 τ * W * matrixInProof_37 τ = 0 ↔ L * W * (1 - I • toC J) = 0) :=
    fun W => (blockTriangularIff _ _ _ realInProof_73 hJP hM hK W).1
  have hf2 : ∀ W, (matrixInProof_36 τ * W = 0 ↔ L * W = 0) := fun W => (blockTriangularIff _ _ _ realInProof_73 hJP hM hK W).2.1
  have hf3Impl : ∀ W, (W * matrixInProof_37 τ = 0 ↔ W * (1 - I • toC J) = 0) :=
    fun W => (blockTriangularIff _ _ _ realInProof_73 hJP hM hK W).2.2
  have hK0 : DifferentiableOnIccCondition (v.map (Int.cast : ℤ → ℂ)) τ ↔
      (∀ X, L * X * (1 + 1 - L) = 0 → L * E X * (1 + 1 - L) = 0) ∧
      (∀ X, L * X = 0 → X * (1 + 1 - L) = 0 → L * E X = 0 ∧ E X * (1 + 1 - L) = 0) := by
    rw [hR]
    simp only [DifferentiableOnIccCondition, hf1, hf2, hf3Impl]
    exact ⟨fun h => ⟨fun X hX => (h X).1 hX, fun X h1 h2 => (h X).2 ⟨h1, h2⟩⟩,
      fun h X => ⟨h.1 X, fun hX => h.2 X hX.1 hX.2⟩⟩
  have h5 := (submoduleInProof_102 g 𝔩 τ₀ h₀).2.2.2.2.2 N v hP
  rw [hK0]
  constructor
  · rintro ⟨h0, h1⟩
    have hc := (iffCastToC v J).1 (mulIdentity_1302 L E hL2 hMatrixZModEqAdd matrixZMod_47 h0 h1)
    refine ⟨hτ, h₀.2.1, fun A hA => ?_⟩
    have hY : toR A ∈ submoduleInProof_2 𝔩 := Submodule.subset_span ⟨A, hA, rfl⟩
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
    have hSubmoduleDistinct := h5.2.1 _ hY
    have key : J * toR A - toR A * J =
        (N : ℝ)⁻¹ • eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) (J * toR A - toR A * J) := by
      rw [hc, hSubmoduleDistinct, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, inv_mul_cancel₀ hN, one_smul]
    rw [key]
    exact Submodule.smul_mem _ _ (h5.1 _)
  · intro hN
    exact mulEqAdd_124 L E hL2 ((iffCastToC v J).2 ((submoduleInProof_102 g 𝔩 τ hN).2.2.2.2.2 N v hP).2.2.2)

end SiegelModularVarieties
