import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (ZModCondition)
open Arithmetic.G (matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2 oneBound_17)

namespace DepSubCondition
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDepData A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}

theorem succPowLePowRightLe (ops : DepSubCondition_2) (hN : K.LamLowDepData) (hS : DepTauCardDepData K dep τ) {T : A.M.Sub Unit}
    {U : matrixDep_5 K dep} {ϱ realInProof_38 : ℝ} {c c' : ℕ} (h : a.submoduleInProof_47 T U ϱ c) (hLamBound_3 : ϱ ≤ realInProof_38) (hc : c ≤ c') :
    a.submoduleInProof_47 T U realInProof_38 c' :=
  (ops a hN hS T T U U ϱ realInProof_38 c c' h).1 hLamBound_3 hc

theorem evalGt_27 (ops : DepSubCondition_2) (hN : K.LamLowDepData) (hS : DepTauCardDepData K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → matrixDep_5 K dep) (ϱ : ℝ) (c : ℕ) (x : submoduleInProof_6 α)
    (hx : x.ForAllDataInProof fun i => a.submoduleInProof_47 (f i) (U i) ϱ c) (hc : subalgebraMvPolynomial_2 x * (c + 1) ≤ K.Q ^ 9) :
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
    refine succPowLePowRightLe ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : subalgebraMvPolynomial_2 (submoduleInProof_6.inf x y) = subalgebraMvPolynomial_2 x + subalgebraMvPolynomial_2 y := rfl
    have hpx : 0 < subalgebraMvPolynomial_2 x * (c + 1) := Nat.mul_pos (oneBound_17 x) c.succ_pos
    have hpy : 0 < subalgebraMvPolynomial_2 y * (c + 1) := Nat.mul_pos (oneBound_17 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine succPowLePowRightLe ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega

theorem powBoundInProof_857 (algebraMapGt : NumberFieldCondition_3) (hR : DepCondition_3) (box : SubmoduleCardCondition_5) (ops : DepSubCondition_2)
    (hN : K.LamLowDepData) (hS : DepTauCardDepData K dep τ) {T T' : A.M.Sub Unit} {U : matrixDep_5 K dep} {ϱ realInProof_38 : ℝ}
    {c c' : ℕ} (hT : a.submoduleInProof_47 T U ϱ c) (hT' : a.submoduleInProof_47 T' U realInProof_38 c') (hcc : c + c' ≤ K.Q ^ 9) :
    RealValuedLattice.rankDistance T T' ≤ 2 * (ϱ + realInProof_38 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ realInProof_38 c c' hT).2 hT' hcc
  obtain ⟨-, -, h₁⟩ := hsup
  obtain ⟨-, -, h₂⟩ := hinf
  have hfam : K.S.FamImpl a.F ((90 : ℕ) * K.π) :=
    ((box K hN).2 a.F a.wittVector_4 a.hElimGt (hR K dep τ hN hS).card.2.2).1 (fun α => (a.size α).2) 90
      (by norm_num)
  have hμ : 0 ≤ K.μ := (mul_nonneg (by positivity) hN.lamBinEntropy_2.1).trans hN.lamBinEntropy_2.2.1
  have hPowEqBy_176 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have h9Impl : K.Q ^ 9 * 4 ≤ K.Q ^ 60 := by
      calc K.Q ^ 9 * 4 ≤ K.Q ^ 9 * K.Q ^ 51 :=
            Nat.mul_le_mul_left _ (le_trans (by have := hN.hLe_4; omega)
              (Nat.le_self_pow (by norm_num) _))
        _ = K.Q ^ 60 := by rw [← pow_add]
    have h1 : 1 ≤ K.Q ^ 9 := Nat.one_le_pow _ _ (by have := hN.hLe_4; omega)
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, hPW, hP₁, hP₂⟩ := (algebraMapGt K.S).cardInProof_4 ((algebraMapGt K.S).and h₁ h₂) (by
    have hm := mul_le_mul_of_nonneg_right hPowEqBy_176 hμ
    push_cast at hm ⊢
    linarith [hN.logBound])
  obtain ⟨E, hE⟩ := hfam P hPW
  have hEImpl : ZModCondition ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  have hd₁ := hP₁ E hEImpl
  have hd₂ := hP₂ E hEImpl
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := RealValuedLattice.subBound (A.polynomialIdentity P (T ⊔ T')) (U P E)
  have v₂ := RealValuedLattice.subBound (A.polynomialIdentity P (T ⊓ T')) (U P E)
  have r₁ : RealValuedLattice.val (A.polynomialIdentity P (T ⊔ T')) = RealValuedLattice.val (T ⊔ T') := A.finrankBoundPolynomialIdentity P _
  have r₂ : RealValuedLattice.val (A.polynomialIdentity P (T ⊓ T')) = RealValuedLattice.val (T ⊓ T') := A.finrankBoundPolynomialIdentity P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  change RealValuedLattice.val (T ⊔ T') - RealValuedLattice.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]

end DepSubCondition

theorem boxOps : DepConditionCondition_26 := by
  intro algebraMapGt hR box ops A n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ realInProof_38 c c' hT hT' hcc =>
    DepSubCondition.powBoundInProof_857 algebraMapGt hR box ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine DepSubCondition.succPowLePowRightLe ops hN hS (DepSubCondition.evalGt_27 ops hN hS f U ϱ c x hx hc) ?_
    (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ subalgebraMvPolynomial_2 x := by exact_mod_cast oneBound_17 x
  nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
