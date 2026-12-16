import P.GaussianGeometryMethod.LiftsAndGenerators.ArithmeticAllDegreesFormCondition
import P.GaussianGeometryMethod.LiftsAndGenerators.MulBound

open scoped NNReal BigOperators
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

private theorem mulGt_38 {g : Nat.Primes → ℝ} {X : ℝ} (h : PrimePadicValNatCondition g X) {k : ℝ}
    (hk : 0 ≤ k) : PrimePadicValNatCondition (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk

private theorem arithmeticAllDegreesForm_51 {g : Nat.Primes → ℝ} {X X' : ℝ} (h : PrimePadicValNatCondition g X) (hX : X ≤ X') :
    PrimePadicValNatCondition g X' :=
  ⟨h.1, fun s => (h.2 s).trans hX⟩

theorem oneBoundBoundedDegree : HeightTransferCondition := by
  intro mk A n S y y' hy hy'
  obtain ⟨xEqZero, ly, algebraMapIdentity_8⟩ := hy
  obtain ⟨closeInProof, hHy_3, hHy_2⟩ := hy'
  have hc := S.bGt.nonneg
  have hR : (1 : ℝ) ≤ S.ratFuncSubmodule := by exact_mod_cast S.one_le
  have hη := S.hValuePos_2
  obtain ⟨hcol, hdist, hip⟩ := S.bGt.box.box y y' S.ratFuncSubmodule S.one_le xEqZero closeInProof ly hHy_3
  have D0Impl := A.valueNonneg_4 xEqZero
  have hSubtypeDistinct_4 := A.valueNonneg_4 closeInProof
  have hBoxIdentity_7 := A.valueNonneg_4 (xEqZero.box closeInProof)
  have differentiableOnEqExp : Real.log (2 * S.ratFuncSubmodule) ≤ 2 * S.ratFuncSubmodule :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hmgImpl : S.c₀ * S.ratFuncSubmodule * Real.log (2 * S.ratFuncSubmodule) ≤ S.lamBinEntropy := by
    calc S.c₀ * S.ratFuncSubmodule * Real.log (2 * S.ratFuncSubmodule) ≤ S.c₀ * S.ratFuncSubmodule * (2 * S.ratFuncSubmodule) := by gcongr
      _ = S.lamBinEntropy := by rw [SubReadSurjReadData.lamBinEntropy]; ring
  have hLeTransIdentity_16 : 0 ≤ S.lamBinEntropy := by rw [SubReadSurjReadData.lamBinEntropy]; positivity
  have hX : PrimePadicValNatCondition (fun ℓ => A.B.scalarColumnImage ℓ y y') (2 * S.TrdegOverCondition + S.lamBinEntropy) := arithmeticAllDegreesForm_51 hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have h8Impl : 0 < 8 * (S.ratFuncSubmodule : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.ratFuncSubmodule : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).hMulGt hdist (mulGt_38 hX (k := 8 * S.ratFuncSubmodule) (by positivity)) h8Impl
  have m₃ := (mk S).hMulGt hip (mulGt_38 hX (k := 4 * S.ratFuncSubmodule) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.ratFuncSubmodule * (2 * S.TrdegOverCondition + S.lamBinEntropy)) / (8 * S.ratFuncSubmodule * S.η) =
        2 * (2 * S.TrdegOverCondition + S.lamBinEntropy) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.ratFuncSubmodule * (2 * S.TrdegOverCondition + S.lamBinEntropy)) / (4 * S.ratFuncSubmodule * S.η) =
        2 * (2 * S.TrdegOverCondition + S.lamBinEntropy) / S.η := by
      field_simp
    rw [e₈, e₄, SubReadSurjReadData.lamBinEntropy_2, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have htrImpl : S.algebraicIndependentEqZero ^ 2 = 8 * (S.ratFuncSubmodule : ℝ) * S.η := Real.sq_sqrt h8Impl.le
    have hTraceIntermediateField : 0 ≤ S.algebraicIndependentEqZero := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.resInProof P y) (y := A.resInProof P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [RadialMetricAction.conePairing, SubmoduleMaskElimMaskData.resIdentity_3] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.resInProof P y) (A.resInProof P y') ^ 2 + S.algebraicIndependentEqZero ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ hTraceIntermediateField]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
