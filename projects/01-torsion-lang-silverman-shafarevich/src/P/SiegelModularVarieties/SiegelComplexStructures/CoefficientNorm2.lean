import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma mulEqSub_16 (t u : Pt g) : matrixInProof_36 t * matrixInProof_37 u = u - t := by
  simp [matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows, sub_eq_add_neg]

private lemma addEqOne_30 (u D : Pt g) (h₁ : D * D⁻¹ = 1) (h₂ : D⁻¹ * D = 1) :
    matrixInProof_37 (u + D) * D⁻¹ * matrixInProof_36 u - matrixInProof_37 u * D⁻¹ * matrixInProof_36 (u + D) = 1 := by
  have hl : ∀ X : Pt g, D * (D⁻¹ * X) = X := fun X => by rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  simp only [matrixInProof_37, matrixInProof_36]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_fromCols D⁻¹, mul_fromCols D⁻¹, fromRows_mul_fromCols,
    fromRows_mul_fromCols, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, ← fromBlocks_one, fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, h₁, h₂, hl]
    abel

private lemma addIdentity_667 (u D W s : Pt g) (hD : D⁻¹ * D = 1) (hW : W * (D⁻¹ + s) = 1) :
    (1 + matrixInProof_37 u * s * matrixInProof_36 u) * matrixInProof_37 (u + D) = matrixInProof_37 (u + W) * (1 + s * D) := by
  have hWD : W + W * s * D = D := by
    calc W + W * s * D = W * (D⁻¹ + s) * D := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc W D⁻¹ D, hD, Matrix.mul_one]
      _ = D := by rw [hW, Matrix.one_mul]
  have hkeyImpl : (u + W) * (1 + s * D) = u + D + u * s * D := by
    have h : (u + W) * (1 + s * D) = u + u * s * D + (W + W * s * D) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, hWD]; abel
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc (matrixInProof_37 u * s), mulEqSub_16, add_sub_cancel_left]
  simp only [matrixInProof_37, fromRows_mul, hkeyImpl, Matrix.one_mul]
  ext (i | i) j <;> simp [add_assoc]

private lemma addIdentity_932 (u D W s : Pt g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    matrixInProof_36 (u + D) * (1 - matrixInProof_37 u * s * matrixInProof_36 u) = (1 + D * s) * matrixInProof_36 (u + W) := by
  have hDW : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have hkeyImpl : (1 + D * s) * (-(u + W)) = -(u + D) + D * s * (-u) := by
    have h : (1 + D * s) * (-(u + W)) = -(u + D * s * u) - (W + D * s * W) := by
      simp only [Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]; abel
    rw [h, hDW, Matrix.mul_neg]; abel
  have h1 : matrixInProof_36 (u + D) * (matrixInProof_37 u * s * matrixInProof_36 u) = -(D * s * matrixInProof_36 u) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mulEqSub_16, sub_add_cancel_left, Matrix.neg_mul,
      Matrix.neg_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, h1, sub_neg_eq_add]
  simp only [matrixInProof_36, mul_fromCols, hkeyImpl, Matrix.mul_one]
  ext i (j | j) <;> simp

private lemma addIdentity_1071 (u D W s : Pt g) (hD : D * D⁻¹ = 1) (hW : (D⁻¹ + s) * W = 1) :
    (1 - matrixInProof_37 u * s * matrixInProof_36 u) * matrixInProof_37 (u + W) = matrixInProof_37 (u + D) * (1 - s * W) := by
  have hDW : W + D * s * W = D := by
    calc W + D * s * W = D * (D⁻¹ + s) * W := by
          rw [Matrix.mul_add, Matrix.add_mul, hD, Matrix.one_mul]
      _ = D := by rw [Matrix.mul_assoc, hW, Matrix.mul_one]
  have hkeyImpl : (u + D) * (1 - s * W) = u + W - u * s * W := by
    have h : (u + D) * (1 - s * W) = u - u * s * W + (D - D * s * W) := by
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
    rw [h, sub_eq_of_eq_add hDW.symm]; abel
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (matrixInProof_37 u * s), mulEqSub_16, add_sub_cancel_left]
  simp only [matrixInProof_37, fromRows_mul, hkeyImpl, Matrix.one_mul]
  ext (i | i) j <;> simp [sub_eq_add_neg]

private lemma mulEqZero_56 (τ₀ s : Pt g) : xiImpl τ₀ s * xiImpl τ₀ s = 0 := by
  simp only [xiImpl, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (matrixInProof_36 (grpOver τ₀)) (matrixInProof_37 (grpOver τ₀)), mulEqSub_16, sub_self]
  simp

private lemma toCIdentity_24 (τ : Pt g) (hτ : (τ.map im).PosDef) (c : ℂ) (hc : c * c = -1) (z : Pt g)
    (hz : z = (τ.map re).map ofReal + c • (τ.map im).map ofReal) :
    toC (ofRealIdentity τ) * matrixInProof_37 z = c • matrixInProof_37 z ∧ matrixInProof_36 z * toC (ofRealIdentity τ) = -c • matrixInProof_36 z := by
  set F : Matrix (Fin g) (Fin g) ℝ →+* Pt g := (ofRealHom : ℝ →+* ℂ).mapMatrix
  have hF : ∀ A : Matrix (Fin g) (Fin g) ℝ, A.map ofReal = F A := fun _ => rfl
  have hdetImpl : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).1 hτ.isUnit
  have h₁ : F (τ.map im) * F (τ.map im)⁻¹ = 1 := by
    rw [← map_mul, Matrix.mul_nonsing_inv _ hdetImpl, map_one]
  have h₂ : F (τ.map im)⁻¹ * F (τ.map im) = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul _ hdetImpl, map_one]
  have h₁' : ∀ M : Pt g, F (τ.map im) * (F (τ.map im)⁻¹ * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₁, Matrix.one_mul]
  have h₂' : ∀ M : Pt g, F (τ.map im)⁻¹ * (F (τ.map im) * M) = M := fun M => by
    rw [← Matrix.mul_assoc, h₂, Matrix.one_mul]
  have hcx : toC (ofRealIdentity τ) = fromBlocks (F (τ.map re) * F (τ.map im)⁻¹)
      (-(F (τ.map im) + F (τ.map re) * F (τ.map im)⁻¹ * F (τ.map re))) (F (τ.map im)⁻¹)
      (-(F (τ.map im)⁻¹ * F (τ.map re))) := by
    rw [toC, ofRealIdentity, fromBlocks_map]
    simp only [hF, map_mul, map_add, map_neg]
  rw [hF, hF] at hz
  subst hz
  have hr : ∀ (A B : Pt g), c • fromRows A B = fromRows (c • A) (c • B) := fun A B => by
    ext (i | i) j <;> simp
  have hl : ∀ (A B : Pt g), -c • fromCols A B = fromCols (-c • A) (-c • B) := fun A B => by
    ext i (j | j) <;> simp
  refine ⟨?_, ?_⟩
  · rw [hcx, matrixInProof_37, fromBlocks_mul_fromRows, hr]
    congr 1
    · simp only [mul_add, Matrix.mul_smul, Matrix.mul_assoc, h₂, Matrix.mul_one, smul_add, smul_smul,
        hc, neg_one_smul, neg_add]
      abel
    · simp only [mul_add, Matrix.mul_smul, h₂, Matrix.mul_one]
      abel
  · rw [hcx, matrixInProof_36, fromCols_mul_fromBlocks, hl]
    congr 1
    · simp only [Matrix.one_mul, Matrix.neg_mul, add_mul, Matrix.smul_mul, h₁, neg_add, neg_smul]
      abel
    · simp only [Matrix.one_mul, Matrix.mul_neg, add_mul, Matrix.smul_mul, Matrix.mul_assoc,
        h₁', neg_neg, smul_add, smul_neg, smul_smul, hc, neg_smul, one_smul, neg_add, neg_mul]
      abel

private lemma ofRealIdentity_43 (τ : Pt g) : τ = (τ.map re).map ofReal + I • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp

private lemma addEqStarRingEnd (τ : Pt g) : grpOver τ = (τ.map re).map ofReal + (-I) • (τ.map im).map ofReal := by
  ext i j
  apply Complex.ext <;> simp [grpOver]

private lemma mulIdentity_1036 {τ : Pt g} (hτ : τ ∈ pNeEval g) : evalGtIdentity τ * matrixInProof_37 τ = matrixInProof_37 τ := by
  rw [evalGtIdentity, Matrix.smul_mul, (toCIdentity_24 τ hτ.2 I I_mul_I τ (ofRealIdentity_43 τ)).1, smul_smul]
  simp

private lemma grpOverIdentity_39 {τ : Pt g} (hτ : τ ∈ pNeEval g) : evalGtIdentity τ * matrixInProof_37 (grpOver τ) = -matrixInProof_37 (grpOver τ) := by
  rw [evalGtIdentity, Matrix.smul_mul, (toCIdentity_24 τ hτ.2 (-I) (by simp) (grpOver τ) (addEqStarRingEnd τ)).1, smul_smul]
  simp

private lemma grpOverIdentity_34 {τ : Pt g} (hτ : τ ∈ pNeEval g) : matrixInProof_36 (grpOver τ) * evalGtIdentity τ = matrixInProof_36 (grpOver τ) := by
  rw [evalGtIdentity, Matrix.mul_smul, (toCIdentity_24 τ hτ.2 (-I) (by simp) (grpOver τ) (addEqStarRingEnd τ)).2, smul_smul]
  simp

private lemma mulIdentity_1124 {τ₀ : Pt g} (isSymmInProof_32 : τ₀ ∈ pNeEval g) (s : Pt g) :
    xiImpl τ₀ s * evalGtIdentity τ₀ = xiImpl τ₀ s ∧ evalGtIdentity τ₀ * xiImpl τ₀ s = -xiImpl τ₀ s := by
  refine ⟨?_, ?_⟩
  · rw [xiImpl, Matrix.mul_assoc, grpOverIdentity_34 isSymmInProof_32]
  · simp only [xiImpl, ← Matrix.mul_assoc, grpOverIdentity_39 isSymmInProof_32, Matrix.neg_mul]

private lemma addEqZero_28 {τ₀ : Pt g} (isSymmInProof_32 : τ₀ ∈ pNeEval g) (hD : IsUnit (τ₀ - grpOver τ₀).det)
    (s : Pt g) (hs : IsUnit ((τ₀ - grpOver τ₀)⁻¹ + s).det) (w : DerivationConstLinOrdCases g ℂ) (hw : DifferentiableOnIccCondition w (grpOverComplexOrder τ₀ s)) :
    matrixInProof_36 τ₀ * (1 - xiImpl τ₀ s) * eNNRealIdentity w (evalGtIdentity τ₀ + (2 : ℂ) • xiImpl τ₀ s) * (1 + xiImpl τ₀ s) * matrixInProof_37 τ₀ = 0 := by
  have hD1 : (τ₀ - grpOver τ₀) * (τ₀ - grpOver τ₀)⁻¹ = 1 := mul_nonsing_inv _ hD
  have hD2Impl : (τ₀ - grpOver τ₀)⁻¹ * (τ₀ - grpOver τ₀) = 1 := nonsing_inv_mul _ hD
  have hW1Impl : ((τ₀ - grpOver τ₀)⁻¹ + s) * ((τ₀ - grpOver τ₀)⁻¹ + s)⁻¹ = 1 := mul_nonsing_inv _ hs
  have hW2Impl : ((τ₀ - grpOver τ₀)⁻¹ + s)⁻¹ * ((τ₀ - grpOver τ₀)⁻¹ + s) = 1 := nonsing_inv_mul _ hs
  have hAddEqAddSubCancel : grpOver τ₀ + (τ₀ - grpOver τ₀) = τ₀ := add_sub_cancel _ _
  have hξ : xiImpl τ₀ s = matrixInProof_37 (grpOver τ₀) * s * matrixInProof_36 (grpOver τ₀) := rfl
  have hτ : grpOverComplexOrder τ₀ s = grpOver τ₀ + ((τ₀ - grpOver τ₀)⁻¹ + s)⁻¹ := rfl
  have hR := addIdentity_667 (grpOver τ₀) (τ₀ - grpOver τ₀) _ s hD2Impl hW2Impl
  have hL := addIdentity_932 (grpOver τ₀) (τ₀ - grpOver τ₀) _ s hD1 hW1Impl
  have hR' := addIdentity_1071 (grpOver τ₀) (τ₀ - grpOver τ₀) _ s hD1 hW1Impl
  rw [hAddEqAddSubCancel, ← hξ, ← hτ] at hR hL hR'
  have hZImpl : evalGtIdentity τ₀ + (2 : ℂ) • xiImpl τ₀ s = (1 + xiImpl τ₀ s) * evalGtIdentity τ₀ * (1 - xiImpl τ₀ s) := by
    obtain ⟨h₁, h₂⟩ := mulIdentity_1124 isSymmInProof_32 s
    rw [add_mul, Matrix.one_mul, h₁, mul_sub, Matrix.mul_one, add_mul, h₂, mulEqZero_56, add_zero, two_smul]
    abel
  have hk : matrixInProof_36 (grpOverComplexOrder τ₀ s) * (evalGtIdentity τ₀ + (2 : ℂ) • xiImpl τ₀ s) * matrixInProof_37 (grpOverComplexOrder τ₀ s) = 0 := by
    rw [hZImpl]
    simp only [Matrix.mul_assoc]
    rw [hR', ← Matrix.mul_assoc (evalGtIdentity τ₀), mulIdentity_1036 isSymmInProof_32, ← Matrix.mul_assoc (1 + xiImpl τ₀ s), hR]
    simp only [← Matrix.mul_assoc, mulEqSub_16, sub_self, Matrix.zero_mul]
  have hk' := (hw _).1 hk
  rw [Matrix.mul_assoc _ (1 + xiImpl τ₀ s), hR, hL]
  calc _ = (1 + (τ₀ - grpOver τ₀) * s) * (matrixInProof_36 (grpOverComplexOrder τ₀ s) * eNNRealIdentity w (evalGtIdentity τ₀ + (2 : ℂ) • xiImpl τ₀ s) *
        matrixInProof_37 (grpOverComplexOrder τ₀ s)) * (1 + s * (τ₀ - grpOver τ₀)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hk', Matrix.mul_zero, Matrix.zero_mul]

private lemma addIdentity_51 (v : DerivationConstLinOrdCases g ℂ) (Y Z : matrixSymplecticGroup g ℂ) : eNNRealIdentity v (Y + Z) = eNNRealIdentity v Y + eNNRealIdentity v Z := by
  ext i j
  simp [eNNRealIdentity, mul_add, Finset.sum_add_distrib]

private lemma powIdentity_11 (v : DerivationConstLinOrdCases g ℂ) (c : ℂ) (Y : matrixSymplecticGroup g ℂ) : eNNRealIdentity v (c • Y) = c • eNNRealIdentity v Y := by
  ext i j
  simp [eNNRealIdentity, Finset.mul_sum, mul_left_comm]

private lemma subIdentity_52 (v : DerivationConstLinOrdCases g ℂ) (Y Z : matrixSymplecticGroup g ℂ) : eNNRealIdentity v (Y - Z) = eNNRealIdentity v Y - eNNRealIdentity v Z := by
  ext i j
  simp [eNNRealIdentity, mul_sub, Finset.sum_sub_distrib]

private lemma castToC (v : DerivationConstLinOrdCases g ℤ) (Y : matrixSymplecticGroup g ℝ) :
    eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (toC Y) = toC (eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) Y) := by
  ext i j
  simp [eNNRealIdentity, toC]

private lemma toCIdentity (A B : matrixSymplecticGroup g ℝ) : toC (A * B) = toC A * toC B :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma toCIdentity_3 (A B : matrixSymplecticGroup g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j
  simp [toC]

private lemma toCIdentity_14 (r : ℝ) (A : matrixSymplecticGroup g ℝ) : toC (r • A) = (r : ℂ) • toC A := by
  ext i j
  simp [toC]

private lemma yEqToC (Y : matrixSymplecticGroup g ℂ) : Y = toC (Y.map re) + I • toC (Y.map im) := by
  ext i j
  simp [toC, Complex.ext_iff]

private lemma qEqZero_24 {μ Q : matrixSymplecticGroup g ℂ} {a b : Matrix (idealMvPowerSeries_2 g) (Fin g) ℂ} {a' b' : Matrix (Fin g) (idealMvPowerSeries_2 g) ℂ}
    {E : Pt g} (hμ : μ * μ = 1) (hQ : μ * Q - Q * μ = -((2 : ℂ) • Q)) (hb : μ * b = -b) (hb' : b' * μ = b')
    (h1 : a * E * b' - b * E * a' = 1) (ha : a' * Q * a = 0) : Q = 0 := by
  have hMulEqSubEqZero_2 : μ * Q = Q * μ - (2 : ℂ) • Q := by rw [← sub_eq_zero, ← sub_add, hQ]; simp
  have mvPowerSeriesConstantCoeff_6 : Q * μ = μ * Q + (2 : ℂ) • Q := by rw [hMulEqSubEqZero_2]; abel
  have e1 : μ * (Q * b) = (-3 : ℂ) • (Q * b) := by
    rw [← Matrix.mul_assoc, hMulEqSubEqZero_2, Matrix.sub_mul, Matrix.mul_assoc, hb, Matrix.smul_mul, Matrix.mul_neg]
    module
  have hQb : Q * b = 0 := by
    have h9Impl : Q * b = (9 : ℂ) • (Q * b) := by
      calc Q * b = (μ * μ) * (Q * b) := by rw [hμ, Matrix.one_mul]
        _ = (9 : ℂ) • (Q * b) := by
          rw [Matrix.mul_assoc, e1, Matrix.mul_smul, e1, smul_smul]; norm_num
    have h8Impl : (8 : ℂ) • (Q * b) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← h9Impl, one_smul, sub_self]
    exact (smul_eq_zero.1 h8Impl).resolve_left (by norm_num)
  have e2 : b' * Q * μ = (3 : ℂ) • (b' * Q) := by
    rw [Matrix.mul_assoc, mvPowerSeriesConstantCoeff_6, Matrix.mul_add, ← Matrix.mul_assoc, hb', Matrix.mul_smul]
    module
  have hBMemRoots : b' * Q = 0 := by
    have h9Impl : b' * Q = (9 : ℂ) • (b' * Q) := by
      calc b' * Q = b' * Q * (μ * μ) := by rw [hμ, Matrix.mul_one]
        _ = (9 : ℂ) • (b' * Q) := by
          rw [← Matrix.mul_assoc, e2, Matrix.smul_mul, e2, smul_smul]; norm_num
    have h8Impl : (8 : ℂ) • (b' * Q) = 0 := by
      rw [show (8 : ℂ) = 9 - 1 by norm_num, sub_smul, ← h9Impl, one_smul, sub_self]
    exact (smul_eq_zero.1 h8Impl).resolve_left (by norm_num)
  have k1Impl : ∀ X : matrixSymplecticGroup g ℂ, b' * (Q * X) = 0 := fun X => by rw [← Matrix.mul_assoc, hBMemRoots, Matrix.zero_mul]
  have k2Impl : ∀ X : Matrix (Fin g) (idealMvPowerSeries_2 g) ℂ, Q * (b * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, hQb, Matrix.zero_mul]
  have k3 : ∀ X : Matrix (Fin g) (idealMvPowerSeries_2 g) ℂ, a' * (Q * (a * X)) = 0 := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, Matrix.zero_mul]
  calc Q = (a * E * b' - b * E * a') * Q * (a * E * b' - b * E * a') := by
        rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = 0 := by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, k1Impl, k2Impl, k3, Matrix.mul_zero,
        sub_self]

private lemma mulEqSlice (h1 : coefficientNormImpl) (h3 : SubmoduleFinrankCondition) (h5 : LieSubmoduleCondition) (h7 : IsSymmMatrixCondition) {τ₀ : Pt g}
    (isSymmInProof_32 : τ₀ ∈ pNeEval g) (hD : IsUnit (τ₀ - grpOver τ₀).det) {𝔥 : Lie g} {N : ℕ} {v : DerivationConstLinOrdCases g ℤ}
    (hN : SubSubmoduleCondition 𝔥 τ₀) (hA : IntegralIdentityLogCondition 𝔥 τ₀) (hP : AddSubmonoidFormIsHomogeneousData 𝔥 N v) :
    eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (evalGtIdentity τ₀) = (N : ℂ) • evalGtIdentity τ₀ ∧ ∀ s : Pt g, s.IsSymm →
      matrixInProof_36 τ₀ * (eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (xiImpl τ₀ s) - (N : ℂ) • xiImpl τ₀ s) * matrixInProof_37 τ₀ = 0 →
        s ∈ slice 𝔥 τ₀ := by
  obtain ⟨-, -, -, -, -, hproj⟩ := h5 g 𝔥 τ₀ hN
  obtain ⟨heR, heN, -, hHproj⟩ := hproj N v hP
  have hK : ∀ A : matrixSymplecticGroup g ℝ, eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (toC (ofRealIdentity τ₀) * toC A - toC A * toC (ofRealIdentity τ₀)) =
      toC (ofRealIdentity τ₀) * eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (toC A) -
        eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (toC A) * toC (ofRealIdentity τ₀) := by
    intro A
    rw [← toCIdentity, ← toCIdentity, ← toCIdentity_3, castToC, hHproj, castToC, toCIdentity_3, toCIdentity, toCIdentity]
  have hcomImpl : ∀ Y : matrixSymplecticGroup g ℂ, eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (evalGtIdentity τ₀ * Y - Y * evalGtIdentity τ₀) =
      evalGtIdentity τ₀ * eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) Y - eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) Y * evalGtIdentity τ₀ := by
    intro Y
    have hY := yEqToC Y
    have key : toC (ofRealIdentity τ₀) * Y - Y * toC (ofRealIdentity τ₀) =
        (toC (ofRealIdentity τ₀) * toC (Y.map re) - toC (Y.map re) * toC (ofRealIdentity τ₀)) +
          I • (toC (ofRealIdentity τ₀) * toC (Y.map im) - toC (Y.map im) * toC (ofRealIdentity τ₀)) := by
      conv_lhs => rw [hY]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    have hToCIdentity : eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (toC (ofRealIdentity τ₀) * Y - Y * toC (ofRealIdentity τ₀)) =
        toC (ofRealIdentity τ₀) * eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) Y - eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) Y * toC (ofRealIdentity τ₀) := by
      rw [key, addIdentity_51, powIdentity_11, hK, hK]
      conv_rhs => rw [hY, addIdentity_51, powIdentity_11]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    simp only [evalGtIdentity, Matrix.smul_mul, Matrix.mul_smul]
    rw [← smul_sub, powIdentity_11, hToCIdentity, smul_sub]
  have hmuImpl : eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (evalGtIdentity τ₀) = (N : ℂ) • evalGtIdentity τ₀ := by
    rw [evalGtIdentity, powIdentity_11, castToC, heN _ hA.2.2, toCIdentity_14, smul_comm, Complex.ofReal_natCast]
  refine ⟨hmuImpl, fun s hs h => ?_⟩
  have hPowEqBy_188 : evalGtIdentity τ₀ * evalGtIdentity τ₀ = 1 := by
    have hm1 : toC (-1 : matrixSymplecticGroup g ℝ) = -1 := by ext i j; simp [toC, Matrix.one_apply, apply_ite]
    rw [evalGtIdentity, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← toCIdentity, ((h1 g).1 τ₀ isSymmInProof_32).1, hm1]
    simp
  obtain ⟨hξμ, hMulIdentity_539⟩ := mulIdentity_1124 isSymmInProof_32 s
  have sumBound : evalGtIdentity τ₀ * xiImpl τ₀ s - xiImpl τ₀ s * evalGtIdentity τ₀ = (-2 : ℂ) • xiImpl τ₀ s := by
    rw [hMulIdentity_539, hξμ]; module
  have hMulIdentity_235 : evalGtIdentity τ₀ * eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (xiImpl τ₀ s) - eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (xiImpl τ₀ s) * evalGtIdentity τ₀ =
      (-2 : ℂ) • eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (xiImpl τ₀ s) := by
    rw [← hcomImpl, sumBound, powIdentity_11]
  have hQ : evalGtIdentity τ₀ * (eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (xiImpl τ₀ s) - (N : ℂ) • xiImpl τ₀ s) -
      (eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (xiImpl τ₀ s) - (N : ℂ) • xiImpl τ₀ s) * evalGtIdentity τ₀ =
        -((2 : ℂ) • (eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (xiImpl τ₀ s) - (N : ℂ) • xiImpl τ₀ s)) := by
    have e : evalGtIdentity τ₀ * (eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (xiImpl τ₀ s) - (N : ℂ) • xiImpl τ₀ s) -
        (eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (xiImpl τ₀ s) - (N : ℂ) • xiImpl τ₀ s) * evalGtIdentity τ₀ =
        (evalGtIdentity τ₀ * eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (xiImpl τ₀ s) - eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (xiImpl τ₀ s) * evalGtIdentity τ₀) -
          (N : ℂ) • (evalGtIdentity τ₀ * xiImpl τ₀ s - xiImpl τ₀ s * evalGtIdentity τ₀) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      abel
    rw [e, hMulIdentity_235, sumBound]
    module
  have hsplit : matrixInProof_37 τ₀ * (τ₀ - grpOver τ₀)⁻¹ * matrixInProof_36 (grpOver τ₀) - matrixInProof_37 (grpOver τ₀) * (τ₀ - grpOver τ₀)⁻¹ * matrixInProof_36 τ₀ = 1 := by
    have := addEqOne_30 (grpOver τ₀) (τ₀ - grpOver τ₀) (Matrix.mul_nonsing_inv _ hD) (Matrix.nonsing_inv_mul _ hD)
    have hb : grpOver τ₀ + (τ₀ - grpOver τ₀) = τ₀ := by abel
    rwa [hb] at this
  have hValuationIdentity_32 : eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (xiImpl τ₀ s) = (N : ℂ) • xiImpl τ₀ s :=
    sub_eq_zero.1 (qEqZero_24 hPowEqBy_188 hQ (grpOverIdentity_39 isSymmInProof_32) (grpOverIdentity_34 isSymmInProof_32) hsplit h)
  have happ : eNNRealIdentity (v.map (Int.cast : ℤ → ℂ)) (xiImpl τ₀ s) =
      toC (eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) ((xiImpl τ₀ s).map re)) +
        I • toC (eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) ((xiImpl τ₀ s).map im)) := by
    conv_lhs => rw [yEqToC (xiImpl τ₀ s)]
    rw [addIdentity_51, powIdentity_11, castToC, castToC]
  have hNormLeX : ∀ i j, eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) ((xiImpl τ₀ s).map re) i j = N * (xiImpl τ₀ s).map re i j ∧
      eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) ((xiImpl τ₀ s).map im) i j = N * (xiImpl τ₀ s).map im i j := by
    intro i j
    have := congrFun (congrFun (happ.symm.trans hValuationIdentity_32) i) j
    simp only [toC, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.ext_iff] at this
    simpa using this
  have hpos : (N : ℝ) ≠ 0 := by exact_mod_cast hP.1.ne'
  have hmem : ∀ X : matrixSymplecticGroup g ℝ, (∀ i j, eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) X i j = N * X i j) → X ∈ submoduleInProof_2 𝔥 := by
    intro X hX
    have hX' : X = (N : ℝ)⁻¹ • eNNRealIdentity (v.map (Int.cast : ℤ → ℝ)) X := by
      ext i j
      rw [Matrix.smul_apply, hX, smul_eq_mul, inv_mul_cancel_left₀ hpos]
    rw [hX']
    exact Submodule.smul_mem _ _ (heR X)
  have hcs : xiImpl τ₀ s ∈ integralBound 𝔥 := by
    rw [yEqToC (xiImpl τ₀ s)]
    exact (((h3 g).2.2 𝔥).1 _ _).2 ⟨hmem _ fun i j => (hNormLeX i j).1, hmem _ fun i j => (hNormLeX i j).2⟩
  exact (((h7 g τ₀ isSymmInProof_32).2.2.2 𝔥 hN).2.1 s).2 ⟨hs, hcs⟩


theorem QuotientGroupMkOutEqMulTheory.coefficientNormInProof_17 : coefficientNormImpl → SubmoduleFinrankCondition → LieSubmoduleCondition → GrpOverDetCondition → IsSymmMatrixCondition → LieSubmoduleSubmoduleCondition_3 → comapIdentityEqU := by
  intro h1 h3 h5 h6Impl h7 h11Impl g τ₀ isSymmInProof_32
  obtain ⟨hcoImpl, hFrame_75, hFrame_79, -⟩ := h6Impl g τ₀ isSymmInProof_32
  have hD : IsUnit (τ₀ - grpOver τ₀).det := by
    have h0 : (0 : Pt g) ∈ metricStrictBound τ₀ := by rw [← hFrame_79]; exact (hcoImpl τ₀ isSymmInProof_32).1
    have h := (hFrame_75 0 h0).2.2
    rw [add_zero] at h
    exact isUnit_nonsing_inv_det_iff.1 (isUnit_iff_ne_zero.2 h)
  refine ⟨mulIdentity_1124 isSymmInProof_32, fun s hs w hw =>
    addEqZero_28 isSymmInProof_32 hD s (isUnit_iff_ne_zero.2 (hFrame_75 s hs).2.2) w hw, ?_⟩
  intro 𝔥 N v hA hP
  exact mulEqSlice h1 h3 h5 h7 isSymmInProof_32 hD ((h11Impl g τ₀).2.1 𝔥 hA).1 hA hP

end SiegelModularVarieties
