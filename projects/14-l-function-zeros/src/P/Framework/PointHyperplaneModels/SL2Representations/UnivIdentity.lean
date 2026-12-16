module

public import P.Framework.PointHyperplaneModels.SL2Representations.Isomorphic
public import P.Framework.PointHyperplaneModels.SL2Representations.AevalDistinct
public import P.Framework.PointHyperplaneModels.SL2Representations.SubSubSubCancelRightSumSubDistrib
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.OnePointIdentity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms Matrix
variable {K : Type} [Field K] [IsAlgClosed K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem SpecialLinearGroupSubalgebraEndOne.univIdentity_5 (S : SpecialLinearGroupSubalgebraEndOne M) {m : ℕ} (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m) {k : ℕ} (D D' : Data M k)
    (b : Fin k → K) (l : Fin k → OnePoint K) (n : Fin k → ℕ)
    (hg : ∀ v, D.g v = toZeroMatrix (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.DerivationIntermediateFieldCondition ((D.z v).step a))
    (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.isWeightedHomogeneousIffFilter (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (hbest : ∀ f' g', IsCoprime f' g' →
      stepBoundOnePoint (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      stepBoundOnePoint (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.saturatedFiltration.fiber (s, 1) =
      ((stepBoundOnePoint (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.isWeightedHomogeneousIffFilter (onePoint_4 f g s) ⊞₂ D.saturatedFiltration.fiber (s, 1) := by
  classical
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) :=
    (OnePoint.coe_injective.comp (RatFuncOnePointTheory.injectiveInProof_23 hg)).injOn
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := sumIdentity_46 n Finset.univ _ l hb
  have key {f g} := mulBoundInProof_33 (f := f) (g := g) hb hG h h' hd
  have fib {f g} := RatFuncOnePointTheory.onePointIdentity_19 (f := f) (f' := g) hS hg hg' hy hz hG h h' hd
  by_cases hparImpl : f * y = g * x
  · rw [(key hfg).1 hparImpl, fib hfg hparImpl s]
    norm_cast
  obtain ⟨f₀, g₀, h₀, e₀⟩ : ∃ f₀ g₀ : K[X], IsCoprime f₀ g₀ ∧ f₀ * y = g₀ * x := by
    by_cases h0 : gcd x y = 0
    · exact ⟨1, 0, isCoprime_one_left, by simp [(gcd_eq_zero_iff _ _).1 h0]⟩
    refine ⟨x / gcd x y, y / gcd x y, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero h0, ?_⟩
    rw [mul_comm, ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_left x y), mul_comm,
      EuclideanDomain.mul_div_assoc _ (gcd_dvd_right x y), mul_comm]
  have := (key h₀).1 e₀; have := hbest f₀ g₀ h₀; have h2 := (key hfg).2 hparImpl
  obtain rfl : G = 0 := by omega
  rw [fib h₀ e₀ s, Int.toNat_eq_zero.2 (h2.trans (by simp))]
  simp [RadialMetricAction.zero_smul']

end ArithmeticProofFramework.ResidueGeometry
