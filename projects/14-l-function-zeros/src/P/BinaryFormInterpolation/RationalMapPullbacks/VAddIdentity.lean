module
public import P.BinaryFormInterpolation.RationalMapPullbacks.Matrix3
public import P.Framework.PointHyperplaneModels.SL2Representations.RangeCoeff
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DirectedE

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinLSeries.NatDegreeCMulLeOfMulRightRightTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.ResidueGeometry ArtinLSeries.SubalgebraAbsoluteValueCondition

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem famBound_3 (g : GL (Fin 2) K) (a : GradedFamily M) (e : ℕ) :
    (a.famInProof_9 e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e) ≤
      GradedFamily.famInProof_9 (fun e => (a e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e)) e := by
  rw [ValCastSuccValSuccTheory.rootIffIdentity, FiniteMassSubmoduleSystem.submoduleSystemEqSub]
  refine iSup_le fun x => ?_
  obtain ⟨⟨q, m⟩, hq⟩ := x
  simp only [ValCastSuccValSuccTheory.rootIff_2]
  have hmat : polyMulMatrix q e (e + m) * symPowMatrix ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e =
      symPowMatrix ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) (e + m) *
        polyMulMatrix (matrixInProof_453 m (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (rowPolynomial (g : Matrix (Fin 2) (Fin 2) K) 1) q) e
          (e + m) := by
    have hdegImpl := matrixLeMul_12 (D := m) (matrixMatrixLeOne (g : Matrix (Fin 2) (Fin 2) K) 0)
      (matrixMatrixLeOne (g : Matrix (Fin 2) (Fin 2) K) 1) q
    rw [matrixIdentity_423 _ (by omega), show e + m - e = m by omega]
    have := matrixEqU_3 g⁻¹ (D := m) (u := q) hq.minpolyBound
    rw [inv_inv] at this
    rw [this]
  rw [ValCastSuccValSuccTheory.matrixEqComapSubmodule_2, SubmoduleSystem.Sub.comapEqV, hmat, ← SubmoduleSystem.Sub.comapEqV,
    ← ValCastSuccValSuccTheory.matrixEqComapSubmodule_2]
  exact ValCastSuccValSuccTheory.comapSubmoduleBound_2 (a := fun e => (a e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e))
    (matrixMatrixMatrix_2 g hq) rfl

theorem famIdentity_13 (g : GL (Fin 2) K) (a : GradedFamily M) (e : ℕ) :
    (a.famInProof_9 e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e) =
      GradedFamily.famInProof_9 (fun e => (a e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e)) e := by
  refine le_antisymm (famBound_3 g a e) ?_
  have h1 := famBound_3 g⁻¹ (fun e => (a e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e)) e
  have h2 : (fun e => ((a e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e)).map
      (symPowMatrix ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e)) = a := by
    funext e
    rw [SubmoduleSystem.Sub.hIdentity, ← matrixIdentity_16, ← Units.val_mul, mul_inv_cancel, Units.val_one, matrixEqOne_3,
      SubmoduleSystem.Sub.matrixEqS]
  simp only [h2] at h1
  calc GradedFamily.famInProof_9 (fun e => (a e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e)) e
      = ((GradedFamily.famInProof_9 (fun e => (a e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e)) e).map
          (symPowMatrix ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) e)).map
          (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e) := by
        rw [SubmoduleSystem.Sub.hIdentity, ← matrixIdentity_16, ← Units.val_mul, inv_mul_cancel, Units.val_one, matrixEqOne_3,
          SubmoduleSystem.Sub.matrixEqS]
    _ ≤ (a.famInProof_9 e).map (symPowMatrix (g : Matrix (Fin 2) (Fin 2) K) e) := SubmoduleSystem.Sub.monoIdentity _ h1

theorem famIdentity_17 (α β : GL (Fin 2) K) {F G F' G' : K[X]} {δ : ℕ} (hF : F.natDegree ≤ δ)
    (hG : G.natDegree ≤ δ)
    (hF' : F' = C ((α⁻¹ : GL (Fin 2) K) 1 0) * matrixInProof_453 δ (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
        (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 1) G +
      C ((α⁻¹ : GL (Fin 2) K) 1 1) * matrixInProof_453 δ (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
        (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 1) F)
    (hG' : G' = C ((α⁻¹ : GL (Fin 2) K) 0 0) * matrixInProof_453 δ (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
        (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 1) G +
      C ((α⁻¹ : GL (Fin 2) K) 0 1) * matrixInProof_453 δ (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
        (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 1) F)
    (a : GradedFamily M) (e : ℕ) :
    (famInProof_20 F G δ a e).map (symPowMatrix (β : Matrix (Fin 2) (Fin 2) K) e) =
      famInProof_20 F' G' δ (fun n => (a n).map (symPowMatrix (α : Matrix (Fin 2) (Fin 2) K) n)) e := by
  subst hF' hG'
  simp only [famInProof_20, FiniteMassSubmoduleSystem.submoduleSystemEqSub, SubmoduleSystem.Sub.hIdentity]
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    have hd := matrixLeMul_12 (D := e - (δ * (n - 1) + 1))
      (matrixMatrixLeOne (β : Matrix (Fin 2) (Fin 2) K) 0) (matrixMatrixLeOne (β : Matrix (Fin 2) (Fin 2) K) 1) u
    refine le_iSup_of_le n (le_iSup_of_le (matrixInProof_453 (e - (δ * (n - 1) + 1)) (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
      (rowPolynomial (β : Matrix (Fin 2) (Fin 2) K) 1) u) (le_iSup_of_le (by omega) (le_of_eq ?_)))
    rw [matrixIdentity_597 α β hF hG hu]
  · refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
    have hd := matrixLeMul_12 (D := e - (δ * (n - 1) + 1))
      (matrixMatrixLeOne ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
      (matrixMatrixLeOne ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u
    have hu2 : (matrixInProof_453 (e - (δ * (n - 1) + 1)) (rowPolynomial ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
        (rowPolynomial ((β⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u).natDegree + (δ * (n - 1) + 1) ≤ e := by
      omega
    refine le_iSup_of_le n (le_iSup_of_le _ (le_iSup_of_le hu2 (le_of_eq ?_)))
    rw [matrixIdentity_597 α β hF hG hu2, matrixEqU_3 β (by omega)]


theorem onePointEqT [DecidableEq K] (t : OnePoint K) :
    ∃ g : GL (Fin 2) K, g • ((0 : K) : OnePoint K) = t := by
  cases t with
  | infty =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [Matrix.det_fin_two]), ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  | coe v =>
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, v; 0, 1] (by simp [Matrix.det_fin_two]), ?_⟩
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem emptyEqMul {ι : Type} (a : ι → ℕ) (b l : ι → OnePoint K) (f g : K[X]) :
    stepBoundOnePoint a ∅ b l f g = -(2 * (maxNatDegree f g : ℤ)) := by
  simp [stepBoundOnePoint]

theorem univEqStepBound (a : Unit → ℕ) (b l : Unit → OnePoint K) (f g : K[X]) :
    stepBoundOnePoint a Finset.univ b l f g = stepBoundInProof_2 (a ()) (b ()) (l ()) f g - 2 * (maxNatDegree f g : ℤ) := by
  simp [stepBoundOnePoint]

theorem elimVAddNeZero {f g : K[X]} (h : IsCoprime f g) (hδ : 1 ≤ maxNatDegree f g) (l : OnePoint K) :
    elimVAdd l f g ≠ 0 := by
  have key : ¬ (f.natDegree = 0 ∧ g.natDegree = 0) := by
    rintro ⟨h1, h2⟩
    simp [maxNatDegree, h1, h2] at hδ
  intro h0
  cases l with
  | infty =>
    have hf : f = 0 := h0
    subst hf
    exact key ⟨natDegree_zero, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)⟩
  | coe v =>
    have hg : g = C v * f := sub_eq_zero.1 h0
    subst hg
    have h1 := natDegree_eq_zero_of_isUnit (isCoprime_self.1 h.of_mul_right_right)
    exact key ⟨h1, Nat.le_zero.1 ((natDegree_C_mul_le v f).trans h1.le)⟩

theorem vAddIdentity_29 {f g f' g' : K[X]} {b l b' l' : OnePoint K} (h : elimVAdd l f g ≠ 0)
    (h' : elimVAdd l' f' g' ≠ 0)
    (hc : stepBoundInProof_2 (vAdd b (maxNatDegree f g) (elimVAdd l f g) + vAdd b' (maxNatDegree f' g') (elimVAdd l' f' g')) b l f g =
      stepBoundInProof_2 (vAdd b (maxNatDegree f g) (elimVAdd l f g) + vAdd b' (maxNatDegree f' g') (elimVAdd l' f' g')) b' l' f' g') :
    vAdd b (maxNatDegree f g) (elimVAdd l f g) = vAdd b' (maxNatDegree f' g') (elimVAdd l' f' g') := by
  simp only [stepBoundInProof_2, h, h', ite_false] at hc
  rw [min_eq_right (by push_cast; omega), min_eq_right (by push_cast; omega)] at hc
  omega

end ArtinLSeries.NatDegreeCMulLeOfMulRightRightTheory
