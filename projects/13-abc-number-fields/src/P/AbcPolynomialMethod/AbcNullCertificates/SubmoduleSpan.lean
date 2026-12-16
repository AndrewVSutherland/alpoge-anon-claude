import P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.Arithmetic
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard

namespace MemComplMemFinsetProdTheory

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem supportIdentity_5 (ω : ι → ℝ) (a : ProjectiveVarietiesCondition dep) :
    asIdealEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natDegreeBound p v) := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

end gen

section qMemSubmoduleDep_18
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem qMemSubmoduleDep_18 {Q : idealMvPowerSeries K (arithmeticInProof_2 r m)} (ω : LtImpl r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K (valuationLtOne_2 {LtImpl.aevalEqCoeff}) A)
    (h2 : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K (valuationLtOne_2 {LtImpl.b0Impl}) A)
    (h3 : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K (valuationLtOne_2 {LtImpl.coeffGt}) B)
    (h4 : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K (valuationLtOne_2 {LtImpl.equivPerm_2}) B)
    (h5 : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K (valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.equivPerm_2}ᶜ)) 0) :
    Q ∈ submoduleDep p (arithmeticInProof_2 r m) K ω (ω LtImpl.aevalEqCoeff * A + ω LtImpl.b0Impl * A + ω LtImpl.coeffGt * B + ω LtImpl.equivPerm_2 * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω LtImpl.aevalEqCoeff * valuationLtOne_2 {LtImpl.aevalEqCoeff} x + ω LtImpl.b0Impl * valuationLtOne_2 {LtImpl.b0Impl} x + ω LtImpl.coeffGt * valuationLtOne_2
      {LtImpl.coeffGt} x +
      ω LtImpl.equivPerm_2 * valuationLtOne_2 {LtImpl.equivPerm_2} x + (∑ y, ω y) * valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.equivPerm_2}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω LtImpl.aevalEqCoeff) (SigDepTheory.valueNonneg_21 {LtImpl.aevalEqCoeff} x)
    have n2Impl := mul_nonneg (hω LtImpl.b0Impl) (SigDepTheory.valueNonneg_21 {LtImpl.b0Impl} x)
    have toNNRealSubmodule := mul_nonneg (hω LtImpl.coeffGt) (SigDepTheory.valueNonneg_21 {LtImpl.coeffGt} x)
    have powBoundInProof_3 := mul_nonneg (hω LtImpl.equivPerm_2) (SigDepTheory.valueNonneg_21 {LtImpl.equivPerm_2} x)
    have addLePow := mul_nonneg hS (SigDepTheory.valueNonneg_21 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.equivPerm_2}ᶜ) x)
    by_cases hx : x ∈ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.equivPerm_2} : Finset (LtImpl r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : valuationLtOne_2 {LtImpl.aevalEqCoeff} (LtImpl.aevalEqCoeff : LtImpl r) = 1 := by simp [valuationLtOne_2]
        rw [this] at n1 ⊢; linarith
      · have : valuationLtOne_2 {LtImpl.b0Impl} (LtImpl.b0Impl : LtImpl r) = 1 := by simp [valuationLtOne_2]
        rw [this] at n2Impl ⊢; linarith
      · have : valuationLtOne_2 {LtImpl.coeffGt} (LtImpl.coeffGt : LtImpl r) = 1 := by simp [valuationLtOne_2]
        rw [this] at toNNRealSubmodule ⊢; linarith
      · have : valuationLtOne_2 {LtImpl.equivPerm_2} (LtImpl.equivPerm_2 : LtImpl r) = 1 := by simp [valuationLtOne_2]
        rw [this] at powBoundInProof_3 ⊢; linarith
    · have : valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.equivPerm_2}ᶜ) x = 1 := by
        show (if x ∈ ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.equivPerm_2}ᶜ : Finset (LtImpl r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at addLePow ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine depIffSupport.2 fun a ha => ?_
  have e : asIdealEqP p (fun x => ω LtImpl.aevalEqCoeff * valuationLtOne_2 {LtImpl.aevalEqCoeff} x + ω LtImpl.b0Impl * valuationLtOne_2 {LtImpl.b0Impl} x + ω LtImpl.coeffGt * valuationLtOne_2
      {LtImpl.coeffGt} x +
      ω LtImpl.equivPerm_2 * valuationLtOne_2 {LtImpl.equivPerm_2} x + (∑ y, ω y) * valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.equivPerm_2}ᶜ) x) a =
      ω LtImpl.aevalEqCoeff * asIdealEqP p (valuationLtOne_2 {LtImpl.aevalEqCoeff}) a + ω LtImpl.b0Impl * asIdealEqP p (valuationLtOne_2 {LtImpl.b0Impl}) a + ω LtImpl.coeffGt * asIdealEqP p
          (valuationLtOne_2 {LtImpl.coeffGt}) a +
      ω LtImpl.equivPerm_2 * asIdealEqP p (valuationLtOne_2 {LtImpl.equivPerm_2}) a + (∑ y, ω y) * asIdealEqP p
          (valuationLtOne_2 ({LtImpl.aevalEqCoeff, LtImpl.b0Impl, LtImpl.coeffGt, LtImpl.equivPerm_2}ᶜ)) a := by
    simp only [supportIdentity_5, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have k1Impl := mul_le_mul_of_nonneg_left (depIffSupport.1 h1 a ha) (hω LtImpl.aevalEqCoeff)
  have k2Impl := mul_le_mul_of_nonneg_left (depIffSupport.1 h2 a ha) (hω LtImpl.b0Impl)
  have k3 := mul_le_mul_of_nonneg_left (depIffSupport.1 h3 a ha) (hω LtImpl.coeffGt)
  have k4 := mul_le_mul_of_nonneg_left (depIffSupport.1 h4 a ha) (hω LtImpl.equivPerm_2)
  have k5 := mul_le_mul_of_nonneg_left (depIffSupport.1 h5 a ha) hS
  have := supportIdentitySumLeSumLe (p := p) hle a
  rw [e] at this
  linarith

end qMemSubmoduleDep_18

end MemComplMemFinsetProdTheory

end Arithmetic.A
