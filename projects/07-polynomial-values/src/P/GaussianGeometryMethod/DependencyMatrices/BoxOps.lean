import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2 oneBound_17)

namespace DepPrimesMatrixDepData
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData d n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}

theorem succPowLePowRightLe (ops : DepSubCondition_2) (hN : K.LamLowDepData) (hS : DepTauCardDepData K dep τ) {T : A.M.Sub Unit} {U : matrixDep_5 A n (matrixInProof_2 dep)}
    {ϱ realInProof_38 : ℝ} {c c' : ℕ} (h : a.submoduleInProof_47 T U ϱ c) (hLamBound_3 : ϱ ≤ realInProof_38) (hc : c ≤ c') : a.submoduleInProof_47 T U realInProof_38 c' :=
  (ops a hN hS T T U U ϱ realInProof_38 c c' h).1 hLamBound_3 hc

theorem evalGt_27 (ops : DepSubCondition_2) (hN : K.LamLowDepData) (hS : DepTauCardDepData K dep τ) {α : Type} (f : α → A.M.Sub Unit)
    (U : α → matrixDep_5 A n (matrixInProof_2 dep)) (ϱ : ℝ) (c : ℕ) (x : submoduleInProof_6 α) (hx : x.ForAllDataInProof fun i => a.submoduleInProof_47 (f i) (U i) ϱ c)
    (hc : subalgebraMvPolynomial_2 x * (c + 1) ≤ K.Q ^ 9) :
    a.submoduleInProof_47 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (subalgebraMvPolynomial_2 x * ϱ + ((subalgebraMvPolynomial_2 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (subalgebraMvPolynomial_2 x * (c + 1) - 1) := by
  induction x with
  | atom i => exact succPowLePowRightLe ops hN hS hx (by simp [subalgebraMvPolynomial_2]) (by simp [subalgebraMvPolynomial_2])
  | sup x y ihx ihy =>
    have hw : subalgebraMvPolynomial_2 (submoduleInProof_6.sup x y) = subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y := rfl
    have hpx : 0 < subalgebraMvPolynomial_2 x * (c + 1) := Nat.mul_pos (oneBound_17 x) c.succ_pos
    have hpy : 0 < subalgebraMvPolynomial_2 y * (c + 1) := Nat.mul_pos (oneBound_17 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine succPowLePowRightLe ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : subalgebraMvPolynomial_2 (submoduleInProof_6.inf x y) = subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y := rfl
    have hpx : 0 < subalgebraMvPolynomial_2 x * (c + 1) := Nat.mul_pos (oneBound_17 x) c.succ_pos
    have hpy : 0 < subalgebraMvPolynomial_2 y * (c + 1) := Nat.mul_pos (oneBound_17 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine succPowLePowRightLe ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2 (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

theorem powBoundInProof_857 (varArithmetic : VarRepInlConditionLiouvilleData) (hR : DepCondition_3) (hF : SubgroupEquivCardCondition_2) (ops : DepSubCondition_2) (hN : K.LamLowDepData)
    (hS : DepTauCardDepData K dep τ) {T T' : A.M.Sub Unit} {U : matrixDep_5 A n (matrixInProof_2 dep)} {ϱ realInProof_38 : ℝ} {c c' : ℕ}
    (hT : a.submoduleInProof_47 T U ϱ c) (hT' : a.submoduleInProof_47 T' U realInProof_38 c') (hcc : c + c' ≤ K.Q ^ 9) :
    RealValuedLattice.rankDistance T T' ≤ 2 * (ϱ + realInProof_38 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ realInProof_38 c c' hT).2 hT' hcc
  obtain ⟨-, -, B₁, hB₁, h₁⟩ := hsup
  obtain ⟨-, -, B₂, hB₂, h₂⟩ := hinf
  obtain ⟨B₃, hEncardLePow, h₃⟩ :=
    (hF K hN a.F a.F a.wittVector_4 1 a.hElimGt (fun α => (a.size α).2) (hR K dep τ hN hS).card.2.2).2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmono, -⟩ := varArithmetic.var
  have hμ : 0 ≤ K.μ := hN.lamBinEntropy_2.1.trans hN.lamBinEntropy_2.2.1
  have hPowEqBy_176 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have hmarkedImpl := hN.powBoundInProof_13 (i := 9) (j := 60) (by norm_num)
    have h1 := hN.oneLePow 9
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, hPW, logHeightInProof_8⟩ : ∃ P ∈ K.S.W, P ∉ B₁ ∪ B₂ ∪ B₃ := by
    by_contra hNeInProof
    push_neg at hNeInProof
    have hsub : K.S.W.card ≤ (B₁ ∪ B₂ ∪ B₃).card := Finset.card_le_card fun P hP => hNeInProof P hP
    have hu₁ := Finset.card_union_le (B₁ ∪ B₂) B₃
    have hu₂ := Finset.card_union_le B₁ B₂
    have hcard : (K.S.W.card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (by omega : K.S.W.card ≤ B₁.card + B₂.card + B₃.card)
    have hm := mul_le_mul_of_nonneg_right hPowEqBy_176 hμ
    linarith [hN.logBound]
  have hP₁ := h₁ P hPW fun h => logHeightInProof_8 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hP₂ := h₂ P hPW fun h => logHeightInProof_8 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  obtain ⟨E, hE⟩ := h₃ P hPW fun h => logHeightInProof_8 (Finset.mem_union_right _ h)
  have hEImpl := hmono ((P : ℕ) ^ n) a.F E (10 * K.π) (90 * K.π) hE (by linarith [hN.arithmeticOrder.1])
  have hd₁ := hP₁.2 E hEImpl
  have hd₂ := hP₂.2 E hEImpl
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := RealValuedLattice.subBound (A.red P (T ⊔ T')) (U P E)
  have v₂ := RealValuedLattice.subBound (A.red P (T ⊓ T')) (U P E)
  have r₁ : RealValuedLattice.val (A.red P (T ⊔ T')) = RealValuedLattice.val (T ⊔ T') := A.rank_red P _
  have r₂ : RealValuedLattice.val (A.red P (T ⊓ T')) = RealValuedLattice.val (T ⊓ T') := A.rank_red P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  show RealValuedLattice.val (T ⊔ T') - RealValuedLattice.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end DepPrimesMatrixDepData

theorem boxOps : DepConditionCondition_26 := by
  intro varArithmetic hR hF ops A d n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ realInProof_38 c c' hT hT' hcc =>
    DepPrimesMatrixDepData.powBoundInProof_857 varArithmetic hR hF ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine DepPrimesMatrixDepData.succPowLePowRightLe ops hN hS (DepPrimesMatrixDepData.evalGt_27 ops hN hS f U ϱ c x hx hc) ?_ (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ subalgebraMvPolynomial_2 x := by exact_mod_cast oneBound_17 x
  nlinarith

end Arithmetic.E.RuleSystemTransfer
