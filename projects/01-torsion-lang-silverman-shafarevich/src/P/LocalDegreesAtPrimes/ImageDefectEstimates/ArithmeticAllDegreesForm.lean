import P.LocalDegreesAtPrimes.ImageDefectEstimates.ENNRealBigOperators
import P.LocalDegreesAtPrimes.ImageDefectEstimates.SubIdentity
import P.LocalDegreesAtPrimes.ImageDefectEstimates.MatrixGrpOver
import P.LocalDegreesAtPrimes.ImageDefectEstimates.GrpOver
import P.LocalDegreesAtPrimes.ImageDefectEstimates.DegIdentityEquivFin
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Matrix
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace TopAddHasSumLeTheory
open Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition

theorem natAbsLePow_2 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (a b : ℕ) :
    ((-β) ^ a * α ^ b).natAbs ≤ M ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_neg, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hβ a) (Nat.pow_le_pow_left hα b)

theorem natAbsLePow_7 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (BinaryForms.matrixInProof_290 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold BinaryForms.matrixInProof_290
  split_ifs with h
  · have hm := m.2
    have hj := j.2
    calc _ ≤ M ^ ((m - j - 1 : ℕ) + (e - (m - j) : ℕ)) := natAbsLePow_2 hα hβ _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

theorem natAbsLePow_6 {α β : ℤ} {M : ℕ} (hα : α.natAbs ≤ M) (hβ : β.natAbs ≤ M) (e : ℕ) (j : Fin e)
    (m : Fin (e + 1)) : (BinaryForms.matrixInProof_296 α β e j m).natAbs ≤ M ^ (e - 1) := by
  unfold BinaryForms.matrixInProof_296
  split_ifs with h
  · have hj := j.2
    calc _ ≤ M ^ ((j - m : ℕ) + (e - 1 - (j - m) : ℕ)) := natAbsLePow_2 hβ hα _ _
      _ = M ^ (e - 1) := by congr 1; omega
  · simp

variable (A : SubmoduleMaskElimMaskData) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem mulIdentity_45 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast A.F (s * t) = intMatrixCast A.F s * intMatrixCast A.F t :=
  Matrix.map_mul (f := Int.castRingHom A.F)

omit [Fintype ι] [Fintype κ] in
theorem matrixIdentity_165 [DecidableEq ι] (q : ℤ) : intMatrixCast A.F (q • (1 : Matrix ι ι ℤ)) = (q : A.F) • 1 := by
  ext i j
  simp only [intMatrixCast, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem sIdentity_26 [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) : (S.map (intMatrixCast A.F l)).map (intMatrixCast A.F t) = S := by
  rw [SubmoduleSystem.Sub.hIdentity, ← mulIdentity_45, h, matrixIdentity_165,
    SubmoduleSystem.Sub.smulMemMapSmulEq (Int.cast_ne_zero.2 hq).isUnit, SubmoduleSystem.Sub.matrixEqS]

theorem submoduleSystemEqBot [DecidableEq ι] {l : Matrix κ ι ℤ} {t : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : t * l = q • 1) (S : A.M.Sub ι) :
    S.map (intMatrixCast A.F l) ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t) (⊥ : A.M.Sub ι) = ⊥ := by
  rw [← SubmoduleSystem.Sub.comapSubmoduleIdentity_2, SubmoduleSystem.Sub.comapEqV, ← mulIdentity_45, h, matrixIdentity_165,
    SubmoduleSystem.Sub.comapSubmoduleIdentity_6 (Int.cast_ne_zero.2 hq).isUnit, SubmoduleSystem.Sub.comapIffValuation_4, inf_bot_eq, SubmoduleSystem.Sub.subEqBot_2]

theorem submoduleSystemBound_13 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (h : t * l = q • 1) (hs : s * l = 1) (S : A.M.Sub ι) :
    S.map (intMatrixCast A.F l) ≤ SubmoduleSystem.Sub.comap (intMatrixCast A.F t - intMatrixCast A.F (q • s)) (⊥ : A.M.Sub ι) := by
  rw [SubmoduleSystem.Sub.comapSubmoduleIff_3, SubmoduleSystem.Sub.comapEqV, ← PrimesMatrixCondition_7.subIdentity_48, ← mulIdentity_45, Matrix.sub_mul, h,
    Matrix.smul_mul, hs, sub_self, show intMatrixCast A.F (0 : Matrix ι ι ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
    SubmoduleSystem.Sub.comapSubmoduleEqTop]
  exact le_top

theorem padicValIntLeToReal [DecidableEq ι] (ℓ : Nat.Primes) {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ}
    (hq : q ≠ 0) (h : t * l = q • 1) (hs : s * l = 1) {S : A.M.Sub ι}
    (hX : A.B.toGaussianGeometry.IsStepGenerated (S.map (intMatrixCast A.F l))) :
    padicValInt ℓ q * FiniteMassSubmoduleSystem.rank S ≤ (A.B.relGrpOver ℓ t (S.map (intMatrixCast A.F l))).toReal := by
  have hNeInProof : A.B.relGrpOver ℓ t (S.map (intMatrixCast A.F l)) ≠ ∞ := by
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    intro htop
    exact ENNReal.ne_top_of_tsum_ne_top (A.dg.summable t _ hX) ℓ (by
      rw [htop, ENNReal.mul_top hℓ])
  have hslImpl : (S.map (intMatrixCast A.F l)).map (intMatrixCast A.F s) = S := by
    simpa using sIdentity_26 A one_ne_zero (by rw [hs, one_smul]) S
  have e := grpOver_4 subIdentity_23 A ℓ t (q • s) (S.map (intMatrixCast A.F l)) (submoduleSystemBound_13 A h hs S)
  rw [e, matrixGrpOver subIdentity_23 A ℓ q s _ hq, hslImpl] at hNeInProof ⊢
  rw [ENNReal.toReal_add (fun h' => hNeInProof (by rw [h', top_add])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5 _))]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

theorem logBound_265 [DecidableEq ι] {l : Matrix κ ι ℤ} {t s : Matrix ι κ ℤ} {q : ℤ} (hq : q ≠ 0) (h : t * l = q • 1)
    (hs : s * l = 1) {S : A.M.Sub ι} (hX : A.B.toGaussianGeometry.IsStepGenerated (S.map (intMatrixCast A.F l))) :
    FiniteMassSubmoduleSystem.rank S * Real.log |(q : ℝ)| ≤ A.B.rankLeMinpoly t (S.map (intMatrixCast A.F l)) := by
  have hsum : Summable fun ℓ : Nat.Primes => Real.log ℓ * (A.B.relGrpOver ℓ t (S.map (intMatrixCast A.F l))).toReal := by
    refine (ENNReal.summable_toReal (A.dg.summable t _ hX)).congr fun ℓ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
  refine hasSum_le (fun ℓ => ?_) ((hasSum_log_mul_padicValInt q).mul_left (FiniteMassSubmoduleSystem.rank S)) hsum.hasSum
  have := mul_le_mul_of_nonneg_left (padicValIntLeToReal A ℓ hq h hs hX) (Real.log_natCast_nonneg ℓ)
  linarith

theorem mulBoundInProof_180 (e : ℕ) {L m : ℝ} (hL : e = 0 → L = 0) :
    L * m ≤ L * (e * m) - L * (((e - 1 : ℕ) : ℝ) * m) := by
  rcases e with _ | e
  · simp [hL rfl]
  · rw [Nat.add_sub_cancel]
    push_cast
    linarith

theorem degBoundInProof_7 (comonInProof : Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.MatrixSubCondition) {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) ℤ}
    {s t : Matrix (Fin e) (Fin (e + 1)) ℤ} {c : ℤ} (hc : c ≠ 0) (hs : s * l = 1) (h : t * l = c ^ e • 1)
    (hb : ∀ k i, (t k i).natAbs ≤ c.natAbs ^ (e - 1)) {S : A.M.Sub (Fin e)} (hS : A.B.toGaussianGeometry.IsStepGenerated S) :
    A.dg.deg (S.map (intMatrixCast A.F l)) ≤ A.dg.deg S - FiniteMassSubmoduleSystem.rank S * Real.log (c.natAbs : ℝ) + 2 * lamBinEntropy (2 * e + 1) := by
  have hX : A.B.toGaussianGeometry.IsStepGenerated (S.map (intMatrixCast A.F l)) := SubmoduleSystem.GeneratedBy.map _ hS
  have hq : c ^ e ≠ 0 := pow_ne_zero e hc
  have K := comonInProof A t (S.map (intMatrixCast A.F l)) (c.natAbs ^ (e - 1)) hX (pow_ne_zero _ (Int.natAbs_ne_zero.2 hc)) hb
  rw [submoduleSystemEqBot A hq h, sIdentity_26 A hq h, (degIdentityEquivFin A).1, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow] at K
  have T := logBound_265 A hq h hs hX
  rw [Int.cast_pow, abs_pow, Real.log_pow, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at T
  have hm := mulBoundInProof_180 e (L := FiniteMassSubmoduleSystem.rank S) (m := Real.log (c.natAbs : ℝ)) fun he => by
    subst he
    rw [SubmoduleSystem.Sub.sIdentity_2 S ⊥, FiniteMassSubmoduleSystem.rank_bot]
  have card : e + 1 + e = 2 * e + 1 := by omega
  rw [card] at K
  nlinarith

end TopAddHasSumLeTheory

open TopAddHasSumLeTheory in
theorem arithmeticAllDegreesForm_42 : ∀ (_ : Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.MatrixSubCondition), SubIsCoprimeCondition := by
  intro comonInProof A p e S hcop hS
  obtain ⟨s, hs⟩ := BinaryForms.matrixEqOne_15 hcop.symm.neg_right e
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have hc : p.2 ≠ 0 := fun h₀ => by
      have : p.1 = 0 := by rw [h₀] at h; omega
      rw [this, h₀] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degBoundInProof_7 A comonInProof hc hs (BinaryForms.matrixEqPow_6 _ _ e)
      (natAbsLePow_7 le_rfl (by rw [Int.natAbs_neg]; exact h) e) hS
    rw [ht, max_eq_right h]
    exact K
  · have hc : -p.1 ≠ 0 := fun h₀ => by
      have h₁ : p.1 = 0 := neg_eq_zero.1 h₀
      have : p.2 = 0 := by rw [h₁] at h; omega
      rw [h₁, this] at hcop
      exact not_isCoprime_zero_zero hcop
    have K := degBoundInProof_7 A comonInProof hc hs (BinaryForms.matrixEqPow_3 _ _ e)
      (natAbsLePow_6 (M := (-p.1).natAbs) (by rw [Int.natAbs_neg]; exact h) le_rfl e) hS
    rw [ht, max_eq_left h]
    rwa [Int.natAbs_neg] at K

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
