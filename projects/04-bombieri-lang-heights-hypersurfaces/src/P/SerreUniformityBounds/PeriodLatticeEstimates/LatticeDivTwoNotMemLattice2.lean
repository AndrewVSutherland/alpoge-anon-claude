module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition3

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3

open scoped Classical

namespace CorollariesCondition_37

theorem pEqQ_20 {F : Type} [Field F] {W : WeierstrassCurve F} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h2 : Q + Q = 0) (hx : P.xRep 0 = Q.xRep 0) : P = Q := by
  cases P with
  | zero => exact absurd rfl hP
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x₂ y₂ h₂ =>
      have hx' : x₁ = x₂ := by simpa [WeierstrassCurve.Affine.Point.xRep] using hx
      subst hx'
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with rfl | rfl
      · rfl
      · exact (WeierstrassCurve.Affine.Point.neg_some h₂).symm.trans
          (neg_eq_of_add_eq_zero_left h2)

theorem weierstrassCurve_11 (Λ : PeriodPair) :
    CorollariesCondition_2 (weierstrassCurve (Λ.g₂ / 108) (Λ.g₃ / 216)) Λ := by
  constructor <;>
    simp only [weierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> ring

theorem zNotMemLattice_6 {Λ : PeriodPair} {z : ℂ} (α β : ℚ) (hz : z = α * Λ.ω₁ + β * Λ.ω₂)
    (h : ¬ (α.den = 1 ∧ β.den = 1)) : z ∉ Λ.lattice := by
  rw [hz, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice]
  exact h

theorem derivWeierstrassPEqZero_5 (Λ : PeriodPair) {z : ℂ} (h : 2 * z ∈ Λ.lattice) :
    Λ.derivWeierstrassP z = 0 := by
  have h1 := Λ.derivWeierstrassP_sub_coe z ⟨2 * z, h⟩
  rw [show z - ((⟨2 * z, h⟩ : Λ.lattice) : ℂ) = -z by push_cast; ring,
    Λ.derivWeierstrassP_neg] at h1
  linear_combination -h1 / 2

theorem weierstrassPEqZero (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) (h : 2 * z ∈ Λ.lattice) :
    4 * Λ.weierstrassP z ^ 3 - Λ.g₂ * Λ.weierstrassP z - Λ.g₃ = 0 := by
  rw [← Λ.derivWeierstrassP_sq z hz, derivWeierstrassPEqZero_5 Λ h]
  ring

theorem weierstrassPDistinct (hA : WeierstrassCurvePeriodPairCondition_2) (Λ : PeriodPair) {z w : ℂ} (hz : z ∉ Λ.lattice)
    (hw : w ∉ Λ.lattice) (hw2Impl : 2 * w ∈ Λ.lattice) (hzw : z - w ∉ Λ.lattice) :
    Λ.weierstrassP z ≠ Λ.weierstrassP w := by
  intro he
  obtain ⟨φ, -, hkerImpl, hx⟩ := hA _ Λ (weierstrassCurve_11 Λ)
  have hP : φ z ≠ 0 := fun h => hz ((hkerImpl z).1 h)
  have hQ : φ w ≠ 0 := fun h => hw ((hkerImpl w).1 h)
  have h2 : φ w + φ w = 0 := by
    rw [← map_add, hkerImpl, ← two_mul]
    exact hw2Impl
  have hxe : (φ z).xRep 0 = (φ w).xRep 0 := by rw [hx z hz, hx w hw, he]
  exact hzw ((hkerImpl _).1 (by rw [map_sub, pEqQ_20 hP hQ h2 hxe, sub_self]))

theorem powIdentity_918 (e₁ e₂ e₃ g₂ g₃ : ℂ) (h₁ : 4 * e₁ ^ 3 - g₂ * e₁ - g₃ = 0)
    (h₂ : 4 * e₂ ^ 3 - g₂ * e₂ - g₃ = 0) (h₃ : 4 * e₃ ^ 3 - g₂ * e₃ - g₃ = 0) (h12 : e₁ ≠ e₂)
    (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    (6 * e₁ ^ 2 - g₂ / 2) * (6 * e₂ ^ 2 - g₂ / 2) * (6 * e₃ ^ 2 - g₂ / 2) =
      -(g₂ ^ 3 - 27 * g₃ ^ 2) / 2 := by
  have hLeTransIdentity_58 : 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - g₂ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h12)
    linear_combination h₁ - h₂
  have hPowIdentity_46 : 4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) - g₂ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h13)
    linear_combination h₁ - h₃
  have hs : e₁ + e₂ + e₃ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h23)
    linear_combination (hLeTransIdentity_58 - hPowIdentity_46) / 4
  have hOneBound_34 : e₃ = -e₁ - e₂ := by linear_combination hs
  have hg₃ : g₃ = 4 * e₁ ^ 3 - g₂ * e₁ := by linear_combination -h₁
  have hg₂ : g₂ = 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) := by linear_combination -hLeTransIdentity_58
  rw [hg₃, hg₂, hOneBound_34]
  ring

end CorollariesCondition_37

open CorollariesCondition_37 in
theorem latticeDivTwoNotMemLattice_3 : CorollariesCondition_37 := by
  intro hA Λ
  have h₁ : Λ.ω₁ / 2 ∉ Λ.lattice := Λ.ω₁_div_two_notMem_lattice
  have h₂ : Λ.ω₂ / 2 ∉ Λ.lattice := Λ.ω₂_div_two_notMem_lattice
  have h₃ : (Λ.ω₁ + Λ.ω₂) / 2 ∉ Λ.lattice :=
    zNotMemLattice_6 (1 / 2) (1 / 2) (by push_cast; ring) (by norm_num)
  have d₁ : 2 * (Λ.ω₁ / 2) ∈ Λ.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Λ.ω₁_mem_lattice
  have d₂ : 2 * (Λ.ω₂ / 2) ∈ Λ.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Λ.ω₂_mem_lattice
  have d₃ : 2 * ((Λ.ω₁ + Λ.ω₂) / 2) ∈ Λ.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact add_mem Λ.ω₁_mem_lattice Λ.ω₂_mem_lattice
  refine powIdentity_918 _ _ _ _ _ (weierstrassPEqZero Λ h₁ d₁) (weierstrassPEqZero Λ h₂ d₂)
    (weierstrassPEqZero Λ h₃ d₃) (weierstrassPDistinct hA Λ h₁ h₂ d₂ ?_)
    (weierstrassPDistinct hA Λ h₁ h₃ d₃ ?_) (weierstrassPDistinct hA Λ h₂ h₃ d₃ ?_)
  · exact zNotMemLattice_6 (1 / 2) (-1 / 2) (by push_cast; ring) (by norm_num)
  · exact zNotMemLattice_6 0 (-1 / 2) (by push_cast; ring) (by norm_num)
  · exact zNotMemLattice_6 (-1 / 2) 0 (by push_cast; ring) (by norm_num)

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3
