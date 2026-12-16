import P.FixedDegreeWittMethod.WittVectorFiltrations.IndexBound
import P.FixedDegreeWittMethod.WittVectorFiltrations.ArithmeticFixedDegree
import P.FixedDegreeWittMethod.WittVectorFiltrations.Submodule

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)
open Fintype (card)
open MapCoeffCoeffXTheory

private theorem sumEqFinsupp {p : ℕ} {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    ∑ l, mapDomainEqDegree p I l = Finsupp.weight (fun v : elimInr fun _ : ι => m + 1 => p ^ v.1.2) I := by
  simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem sumLeIndex {p : ℕ} {m Γ : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (hΓ : 2 * m + 2 ≤ Γ) (I : ProjectiveVarietiesCondition fun _ : κ => m + 1) : 2 * ∑ k, mapDomainEqDegree p I k ≤ index p m Γ I := by
  rw [sumEqFinsupp, index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hj : v.1.2 < m + 1 := v.2
  simp only [smul_eq_mul]
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

theorem indexBound_2 : ArithmeticFixedDegreeCondition_32 := by
  intro hSLImpl hSub p _ m Γ θ c k K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ x v A w I' I hΓ hk hρ hx hI
  rw [monomialEqSpecialise ρ x v A I' I]
  refine specialiseMemSubmodule ρ x v A _ _ _ fun d hd => ⟨⟨indexBound hSub hΓ ρ x v A I' I d hd,
    finsuppLeSum hSub ρ x v A I' I d hd⟩, monomialMemPow hSLImpl hSub w ρ x v A I' I d
      (by omega) hρ hx ?_⟩
  have h1 := indexBound hSub hΓ ρ x v A I' I d hd
  have h2 := finsuppLeSum hSub ρ x v A I' I d hd
  have h3 := sumLeIndex (p := p) hΓ I
  have h4 := sumLeIndex (p := p) hΓ I'
  rw [sumEqFinsupp] at h4
  have h5 := Finset.sum_compl_add_sum A (fun a => mapDomainEqDegree p I a)
  have h6Impl : (θ + 1) * p ^ m ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  generalize (θ + 1) * p ^ m = B at hI h6Impl
  generalize k * p ^ m = C at h6Impl ⊢
  omega

end Arithmetic.FixedDegree
