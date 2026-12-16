module
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeries2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def weierstrassCurveToAffine_2 (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ c * x ∈ L.lattice) : L'.lattice ≃ L.lattice where
  toFun l := ⟨c * l, (h l).mp l.2⟩
  invFun l := ⟨c⁻¹ * l, (h _).mpr (by rw [mul_inv_cancel_left₀ hc]; exact l.2)⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ hc _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ hc _)

private lemma mulIdentity_1416 (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ c * x ∈ L.lattice) (l : L.lattice) :
    ((weierstrassCurveToAffine_2 L L' hc h).symm l : ℂ) = c⁻¹ * l := rfl

private lemma powIdentity_989 (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ c * x ∈ L.lattice) (n : ℕ) : L'.G n = c ^ n * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (weierstrassCurveToAffine_2 L L' hc h).symm.tsum_eq, ← tsum_mul_left]
  congr with l
  rw [mulIdentity_1416, mul_pow, mul_inv, inv_pow, inv_inv]

private lemma weierstrassPIdentity_19 (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ c * x ∈ L.lattice) (z : ℂ) :
    L'.weierstrassP z = c ^ 2 * L.weierstrassP (c * z) := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP,
    ← (weierstrassCurveToAffine_2 L L' hc h).symm.tsum_eq, ← tsum_mul_left]
  congr with l
  rw [mulIdentity_1416]
  have hz : z - c⁻¹ * (l : ℂ) = c⁻¹ * (c * z - l) := by
    rw [mul_sub, inv_mul_cancel_left₀ hc]
  rw [hz]
  simp only [one_div, mul_pow, mul_inv, inv_pow, inv_inv]
  ring

theorem weierstrassPEqPow (L L' : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ c * x ∈ L.lattice) :
    (∀ z : ℂ, L'.weierstrassP z = c ^ 2 * L.weierstrassP (c * z)) ∧
      L'.g₂ = c ^ 4 * L.g₂ ∧ L'.g₃ = c ^ 6 * L.g₃ := by
  refine ⟨weierstrassPIdentity_19 L L' hc h, ?_, ?_⟩
  · rw [PeriodPair.g₂, PeriodPair.g₂, powIdentity_989 L L' hc h]
    ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, powIdentity_989 L L' hc h]
    ring

end Corollaries
