module
public import P.DiophantineApplications.CrossRatioHeights.ArithmeticConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.PreperiodicPoints

open Matrix

namespace ArithmeticConditionCondition_88

variable {F : Type} [Field F]

def matrixInProof_342 (a b c : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F :=
  !![mLeLog a b * c 0, mLeLog b c * a 0; mLeLog a b * c 1, mLeLog b c * a 1]

theorem matrixIdentity_507 (a b c : Fin 2 → F) :
    (matrixInProof_342 a b c).det = -(mLeLog a b * mLeLog b c * mLeLog a c) := by
  simp only [matrixInProof_342, Matrix.det_fin_two_of, mLeLog]
  ring

theorem matrixIdentity_1232 (a b c : Fin 2 → F) :
    matrixInProof_342 a b c *ᵥ ![1, 0] = mLeLog a b • c := by
  ext i
  fin_cases i <;> simp [matrixInProof_342, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matrixIdentity_1217 (a b c : Fin 2 → F) :
    matrixInProof_342 a b c *ᵥ ![0, 1] = mLeLog b c • a := by
  ext i
  fin_cases i <;> simp [matrixInProof_342, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem matrixIdentity_1172 (a b c : Fin 2 → F) :
    matrixInProof_342 a b c *ᵥ ![1, 1] = mLeLog a c • b := by
  ext i
  fin_cases i <;> simp [matrixInProof_342, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mLeLog] <;> ring

theorem matrixEqV (P : GL (Fin 2) F) (v : Fin 2 → F) :
    ((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *ᵥ ((P : Matrix (Fin 2) (Fin 2) F) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

end ArithmeticConditionCondition_88

open ArithmeticConditionCondition_88 in
theorem matrixDet_23 : ArithmeticConditionCondition_88 := by
  intro naturalInProof_50 logNonneg_4 hVarArithmeticIdentity F _ δ f a b c ha hb hc hab hac hbc
  have hdetImpl : (matrixInProof_342 a b c).det ≠ 0 := by
    rw [matrixIdentity_507]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hab hbc) hac)
  set P : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero (matrixInProof_342 a b c) hdetImpl
  have hPinfEqMax : (P : Matrix (Fin 2) (Fin 2) F) = matrixInProof_342 a b c := rfl
  obtain ⟨g, hg⟩ := naturalInProof_50 F δ f P⁻¹
  have key : ∀ (v x : Fin 2 → F) (s : F), s ≠ 0 → matrixInProof_342 a b c *ᵥ v = s • x → f.LiftCondition_2 x →
      g.LiftCondition_2 v := by
    intro v x s hs hvImpl hx
    have h := (logNonneg_4 F δ f g P⁻¹ hg (s • x)).2 ((hVarArithmeticIdentity F δ f s x hs).2 hx)
    rwa [← hvImpl, ← hPinfEqMax, matrixEqV] at h
  exact ⟨g, P⁻¹, hg, key _ a _ hbc (matrixIdentity_1217 a b c) ha,
    key _ b _ hac (matrixIdentity_1172 a b c) hb, key _ c _ hab (matrixIdentity_1232 a b c) hc⟩

end Arithmetic.PreperiodicPoints
