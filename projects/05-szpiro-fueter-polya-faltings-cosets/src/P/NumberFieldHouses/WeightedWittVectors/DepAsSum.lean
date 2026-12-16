module
public import P.NumberFieldHouses.WeightedWittVectors.PrimeDepCondition

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace PrimeDepCondition_9

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem qMemDep {γ γ' : ℝ} (h : γ ≤ γ') {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) :
    Q ∈ submoduleDep p dep K ω γ' :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem prodMemDep_3 {σ : Type} (s : Finset σ) (f : σ → idealMvPowerSeries K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ submoduleDep p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ submoduleDep p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powMemDep (p := p) (ω := ω) (γ := 0) (Q := (0 : idealMvPowerSeries K dep)) (zero_mem _) 0
  | insert v s hvImpl ih =>
    rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
    exact mulMemDep (powMemDep (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

theorem powIdentity_266 {n m : ℕ} (v : elimInr (depInProof n (m + 1))) : natDegreeBound p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [natDegreeBound]
  simp only [depInProof]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem supportIdentity_11 {n m : ℕ} (a : ProjectiveVarietiesCondition (depInProof n (m + 1))) :
    asIdealEqP p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, powIdentity_266]

end PrimeDepCondition_9

open PrimeDepCondition_9 in
theorem depAsSum : PrimeDepCondition_9 := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (qMemDep ?_ (prodMemDep_3 a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * asIdealEqP p 1 a := by
        rw [supportIdentity_11, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (depIffSupport.1 hQ a ha) hΛ

end Arithmetic.BinaryForms.WittVectorWeights
