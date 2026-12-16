import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ}

private theorem famInProof_41 (hM : NeZeroSubmoduleCondition_2) (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_16}
    {p p' m : ℝ} (h : FamImpl S Z p m) (hp : p ≤ p') : FamImpl S Z p' m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP logHeightInProof_8
  exact ⟨E, hM _ Z E p p' hE hp⟩

private theorem famSubmodule (hZInProof : NeZeroSubmoduleCondition_7) (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_16}
    {p m : ℝ} (h : FamImpl S Z p m) (hL : ∀ α, Loc (Z α)) (g : subgroupEquiv) : FamImpl S (submoduleInProof_21 g Z) p m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP logHeightInProof_8
  exact ⟨_, hZInProof _ Z E p hE hL g⟩

private theorem famInProof_35 (hO : NeZeroSubmoduleCondition_4) (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ] {Z Z' : σ → submoduleInProof_16}
    {p m π : ℝ} (h : FamImpl S Z p m) (hZImpl : subalgebraMvPolynomial Z Z' π) : FamImpl S Z' (p + π) m := by
  obtain ⟨B, hB, hW⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 => ?_⟩
  obtain ⟨E, hE⟩ := hW P hP logHeightInProof_8
  exact ⟨E, hO _ Z Z' E p π hE hZImpl⟩

theorem varArithmeticHcard : DepConditionCondition_30 := by
  intro varArithmetic A d n K hK σ _ _ Z Z' z g hC hz hcard
  obtain ⟨hclosureImpl, -⟩ := varArithmetic.rep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, onePointInfty_2, hZInProof, -, -, -, -, -, -, primesCondition_5, -, -, -, -⟩ := varArithmetic.var
  have hsum : ∑ α, 2 * Real.exp (n * K.S.memOfValuationLeOne - z α) ≤ K.π := by
    calc ∑ α, 2 * Real.exp (n * K.S.memOfValuationLeOne - z α) ≤ ∑ _α : σ, 2 * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) :=
          Finset.sum_le_sum fun α _ => by
            have := hz α
            gcongr
      _ = (Fintype.card σ : ℝ) * (2 * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K.Q : ℝ) ^ 15 * (2 * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2)) := by
          have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
          have := Real.exp_pos (n * K.S.memOfValuationLeOne - K.realInProof_2)
          gcongr
      _ = 2 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) := by ring
      _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.S.memOfValuationLeOne - K.realInProof_2) := by
          have h₁ := hK.powLeF (i := 15) (j := 60) (by norm_num)
          have h₂ := hK.powStrictBound_2 15
          have h₃ := Real.exp_pos (n * K.S.memOfValuationLeOne - K.realInProof_2)
          gcongr
          linarith
      _ ≤ K.π := hK.arithmeticOrder.2.2
  have hπ := hK.arithmeticOrder.1
  have h₀ := hclosureImpl K.S Z z 0 hC
  have h₁ : FamImpl K.S Z K.π 0 := famInProof_41 primesCondition_5 K.S h₀ (by linarith)
  refine ⟨h₁, famInProof_41 primesCondition_5 K.S h₁ (by linarith), fun hZ' => ?_⟩
  exact famInProof_41 primesCondition_5 K.S (famInProof_35 onePointInfty_2 K.S (famSubmodule hZInProof K.S h₁ hC.1 g) hZ') (by linarith)

end Arithmetic.E.RuleSystemTransfer
