module
public import P.NumberFieldHouses.WeightedWittVectors.SubmoduleSubmodule2

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

namespace PrimeWittVectorCondition_6

theorem keySupport_4 (h : PrimeWittVectorCondition_11) : PrimeWittVectorCondition_6 := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (isRelPrimeBind p (depInProof 2 (m + 1)) K P).support.filter (fun I => asIdealEqP p 1 I < 1),
      ∃ R : idealMvPowerSeries K (arithmeticInProof_2 r m), ev K (depInProof 2 (m + 1))
        ![L, WittVector.map C θ * L + aevalIdentity p (arithmeticInProof_2 r m) K y ^ e * U] (D p K I P) = grpOver_2 p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ asIdealEqP p 1 I := degreeNonneg (p := p) (fun _ => zero_le_one) I
    refine h p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * asIdealEqP p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (isRelPrimeBind p (depInProof 2 (m + 1)) K P).support.filter (fun I => asIdealEqP p 1 I < 1),
    (if hI : I ∈ (isRelPrimeBind p (depInProof 2 (m + 1)) K P).support.filter (fun I => asIdealEqP p 1 I < 1) then R I hI else 0) *
      ev K (depInProof 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [supportFilter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end PrimeWittVectorCondition_6

theorem keySupport : PrimeWittVectorCondition_6 := PrimeWittVectorCondition_6.keySupport_4 submoduleSubmodule_5

end Arithmetic.BinaryForms.WittVectorWeights
