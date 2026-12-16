module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DirectedE
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ComapSubmoduleIdentity

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms
namespace SubSatTheory
open SubmoduleSystem SubmoduleSystem.Sub
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {g g' : Matrix (Fin 2) (Fin 2) K} {X X' : ℕ → M.Sub Unit}

def freeAlgebraLePow (g : Matrix (Fin 2) (Fin 2) K) (X : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (piSubspace fun j : Fin e => X j).map (symPowMatrix g e)

theorem matrixEqComapSubmodule (hg : g.det ≠ 0) {e : ℕ} (A : M.Sub (Fin e)) :
    A.map (symPowMatrix g e) = A.comap (symPowMatrix g⁻¹ e) := by
  refine SubmoduleSystem.Sub.comapSubmoduleIdentity ?_ ?_ A <;> simp [← matrixIdentity_16, hg, matrixEqOne_3]

theorem topIdentity_24 (hg : g.det ≠ 0) (hX : ∀ j, X j = ⊤) (e : ℕ) : freeAlgebraLePow g X e = ⊤ := by
  simp only [freeAlgebraLePow, hX, subEqTop, matrixEqComapSubmodule hg, SubmoduleSystem.Sub.subEqTop_2]

private theorem matrixEqZero_57 {u : Matrix (Fin 2) (Fin 2) K} (hu : u 0 1 = 0) {e : ℕ} {i j : Fin e} (h : i < j) :
    symPowMatrix u e i j = 0 := by
  show (rowPolynomial u 0 ^ (j : ℕ) * rowPolynomial u 1 ^ (e - 1 - j)).coeff i = 0
  refine Polynomial.X_pow_dvd_iff.1 (dvd_mul_of_dvd_left ?_ _) i h
  simp [rowPolynomial, hu, mul_pow]

private theorem matrixNonsingInvMulCancelRightLe_2 (hg : g.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    freeAlgebraLePow g' X e ≤ freeAlgebraLePow g X e := by
  have hu := isUnit_iff_ne_zero.2 hg
  have h01Impl : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.mul_apply]
    simp_rw [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ hu]
    simp
  rw [freeAlgebraLePow, freeAlgebraLePow, ← Matrix.nonsing_inv_mul_cancel_right g g' hu, matrixIdentity_16, ← SubmoduleSystem.Sub.hIdentity]
  exact SubmoduleSystem.Sub.monoIdentity _ (arithmeticActionSubmoduleLe (fun a b hab => hX hab) fun i j hij => matrixEqZero_57 h01Impl hij)

theorem hgMatrixEq_2 (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {c : K} (h : g' 0 = c • g 0) (hX : Monotone X) (e : ℕ) :
    freeAlgebraLePow g' X e = freeAlgebraLePow g X e := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun k => by simp [h])
  refine le_antisymm (matrixNonsingInvMulCancelRightLe_2 hg h hX e) (matrixNonsingInvMulCancelRightLe_2 hg' (c := c⁻¹) ?_ hX e)
  rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem arithmeticActionEqCons {e : ℕ} (y : Fin e → M.W) : arithmeticAction M.W (linearMulMatrix (1 : K) 0 e) y = Fin.cons 0 y := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [arithmeticActionEqSum, linearMulMatrix, Fin.val_inj]
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp_all

private theorem arithmeticActionEqSnoc {e : ℕ} (y : Fin e → M.W) : arithmeticAction M.W (linearMulMatrix (0 : K) 1 e) y = Fin.snoc y 0 := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k <;>
    simp [arithmeticActionEqSum, linearMulMatrix, Fin.val_inj, fun i : Fin e => i.isLt.ne']

private theorem addIdentity_593 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    (piSubspace fun j : Fin (e + 1) => X' j) = (piSubspace fun j : Fin e => X j).map (linearMulMatrix 1 0 e) := by
  ext x
  rw [SubmoduleSystem.Sub.specIffTop, iffEquivIdentity]
  simp_rw [arithmeticActionEqCons]
  constructor
  · intro hx
    have h0 : x 0 = 0 := congrFun (by simpa [h₀] using hx 0) ()
    refine ⟨Fin.tail x, (iffEquivIdentity _ _).2 fun j => by simpa [h, Fin.tail] using hx j.succ, ?_⟩
    rw [← h0, Fin.cons_self_tail]
  · rintro ⟨y, hy, rfl⟩ j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [h₀]
      rfl
    · simpa [h] using (iffEquivIdentity _ _).1 hy j

private theorem comapSubmoduleIdentity_67 (X : ℕ → M.Sub Unit) (e : ℕ) :
    (piSubspace fun j : Fin (e + 1) => X j).comap (linearMulMatrix 0 1 e) = piSubspace fun j : Fin e => X j := by
  ext y
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionEqSnoc, iffEquivIdentity, iffEquivIdentity, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, and_iff_left_iff_imp]
  exact fun _ => (X e).1.zero_mem

theorem addIdentity_199 (h₀ : X' 0 = ⊥) (h : ∀ j, X' (j + 1) = X j) (e : ℕ) :
    freeAlgebraLePow g X' (e + 1) = (freeAlgebraLePow g X e).map (linearMulMatrix (g 0 0) (g 0 1) e) := by
  simp [freeAlgebraLePow, addIdentity_593 h₀ h, SubmoduleSystem.Sub.hIdentity, ValCastSuccValSuccTheory.addIdentity_104]

private theorem comapSubmoduleIdentity_53 (hg : g.det ≠ 0) (e : ℕ) :
    (freeAlgebraLePow g X (e + 1)).comap (linearMulMatrix (g 1 0) (g 1 1) e) = freeAlgebraLePow g X e := by
  have hu := isUnit_iff_ne_zero.2 hg
  have hm : symPowMatrix g⁻¹ (e + 1) * linearMulMatrix (g 1 0) (g 1 1) e = linearMulMatrix (0 : K) 1 e * symPowMatrix g⁻¹ e := by
    have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv g hu) 1)
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1
    simp [ValCastSuccValSuccTheory.addIdentity_104, h1]
  rw [freeAlgebraLePow, freeAlgebraLePow, matrixEqComapSubmodule hg, matrixEqComapSubmodule hg, SubmoduleSystem.Sub.comapEqV, hm, ← SubmoduleSystem.Sub.comapEqV, comapSubmoduleIdentity_67]

theorem comapSubmoduleIdentity_41 (hg : g.det ≠ 0) {α β : K} (h : g 0 0 * β ≠ g 0 1 * α) (hX : Monotone X) (e : ℕ) :
    (freeAlgebraLePow g X (e + 1)).comap (linearMulMatrix α β e) = freeAlgebraLePow g X e := by
  have hg₁ : (!![g 0 0, g 0 1; α, β]).det ≠ 0 := by rw [Matrix.det_fin_two_of]; exact sub_ne_zero.2 h
  have mulLeAdd : (!![g 0 0, g 0 1; α, β]) 0 = (1 : K) • g 0 := by ext k; fin_cases k <;> simp
  simpa [hgMatrixEq_2 hg hg₁ mulLeAdd hX] using comapSubmoduleIdentity_53 (X := X) hg₁ e

end SubSatTheory
end BinaryForms
end ArithmeticProofFramework
