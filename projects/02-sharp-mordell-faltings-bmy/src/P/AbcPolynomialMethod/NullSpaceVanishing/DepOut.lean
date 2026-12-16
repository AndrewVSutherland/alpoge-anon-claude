import P.AbcPolynomialMethod.NullSpaceVanishing.PrimeCharPCondition
import P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.DepMapCoeffTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace DegSubSummableDegData
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ArithmeticAllDegreesFormCondition

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ} {σ : Type}

theorem mvPolynomialEval_10 (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0) {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, WittVectorDegrees.AnalyticAtCondition Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : WittVectorDegrees.AnalyticAtCondition Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun a ha => ?_
  have hprodImpl : ∀ s : Finset σ, WittVectorDegrees.AnalyticAtCondition Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using WittVectorDegrees.AnalyticAtCondition.ackMembership
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).of_eqImpl (by push_cast; ring)
  have hc : WittVectorDegrees.AnalyticAtCondition Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (hprodImpl a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem finsuppIdentity_72 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι) (a : ProjectiveVarietiesCondition dep) :
    Finsupp.weight (fun v => (depInProof_3 p n T v : ℤ)) a = (Finsupp.weight (depInProof_3 p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end DegSubSummableDegData

open DegSubSummableDegData ArakelovDegree ArithmeticAllDegreesFormCondition in
theorem depOut_2 : PrimeCharPCondition_111 := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn powerSeriesCoeff_13 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (depInProof_4 p (fun _ : Fin d => n) K n Finset.univ).F := WittVectorDegrees.monotoneMvPolynomial _
  have h : ev K dep (valuationBoundDep p n K dep Ξ) R ∈
      (depInProof_4 p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine depMembership_7 _ hm (fun c => WittVectorDegrees.mvPolynomialMembership _ c) (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine coeffMemPow (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : Fin d => n) K) (Ξ l)) l
        (mvPolynomialEval_10 hm (fun c => WittVectorDegrees.mvPolynomialMembership _ c) zero_le_one (fun i => ?_) (powerSeriesCoeff_13 l)) (le_refl j)
      simpa using depMembership_3 (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sumEqFinsupp hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (depIffSupport.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  refine depIffSupport.2 fun a ha => ?_
  have h1 := WittVectorDegrees.mvPolynomialIffSupport.1 h a ha
  rw [finsuppIdentity_72, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, finsuppEqPow_3] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.DepMapCoeffTheory
