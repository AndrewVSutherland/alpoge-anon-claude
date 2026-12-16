module
public import P.EllipticGaloisImages.IsogenyMultipliers.MatrixZModIdentity2
public import P.EllipticGaloisImages.IsogenyMultipliers.RIdentity
public import P.EllipticGaloisImages.IsogenyMultipliers.UEqOne

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem multipliersInProof_2 (hF : PeriodPairLatticeCondition) (hL₁ : CorollariesCondition_2 W₁ L₁)
    (hL₂ : CorollariesCondition_2 W₂ L₂) (hp : 3 ≤ p) (he₁ : InjectiveRangeCondition_3 W₁ p e₁)
    (he₂ : InjectiveRangeCondition_3 W₂ p e₂) {ω : ℂ} (hMultipliersMembership : ω ∈ multipliersInProof L₁ L₁)
    {toAffinePoint_52 : W₁.toAffine.Point →+ W₁.toAffine.Point}
    (toAffineInProof_7 : ∀ z, toAffinePoint_52 (toAffinePoint_3 W₁ L₁ z) = toAffinePoint_3 W₁ L₁ (ω * z))
    (hV : ∀ β ∈ multipliersInProof L₁ L₂, ∀ Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point,
      (∀ z, Ψ (toAffinePoint_3 W₁ L₁ z) = toAffinePoint_3 W₂ L₂ (β * z)) →
        ∃ a b : ZMod p, matrixZMod_9 e₁ e₂ Ψ = a • 1 + b • matrixZMod_9 e₁ e₁ toAffinePoint_52)
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hcong : ∀ a b, toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) (hEqInProof_55 : τ ω = ω) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ multipliersInProof L₁ L₂) (hValueNeZero_43 : β₀ ≠ 0) {u : ℂ} (hu : u ^ 12 = 1)
    (huH : ∀ β ∈ multipliersInProof L₁ L₂, τ β = u * β) : ∀ β ∈ multipliersInProof L₁ L₂, τ β = β := by
  classical
  set R := matrixZMod_9 e₁ e₁ (toAffinePoint_11 (τ : ℂ →+* ℂ) hτ₁)
  set N := matrixZMod_9 e₁ e₁ toAffinePoint_52
  have commuteInProof_56 : Commute R N := by
    have h := matrixZModIdentity_13 hF τ hτ₁ hτ₁ hL₁ hL₁ he₁ he₁ (fun _ _ h ↦ h) hMultipliersMembership toAffineInProof_7
      (toAffinePoint_50 := toAffinePoint_52) (by simpa [hEqInProof_55] using toAffineInProof_7)
    exact h.symm
  have aevalInProof_82 : IsUnit R := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun a b hab ↦ he₁.1 ?_
    apply injectiveInProof_15 (τ : ℂ →+* ℂ) hτ₁
    rw [← matrixZModIdentity_8 he₁, ← matrixZModIdentity_8 he₁, hab]
  have key : ∀ β ∈ multipliersInProof L₁ L₂, (τ β - β) / p ∈ multipliersInProof L₁ L₂ := by
    intro β hβ
    have hβ' : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice := hβ
    obtain ⟨Ψ, hΨ⟩ := mulIdentity_203 hF hL₁ hL₂ hβ'
    obtain ⟨toAffinePoint_50, hMulLeLam⟩ := mulIdentity_203 hF hL₁ hL₂
      (mulMemLattice_2 (τ := τ) hF hτ₁ hτ₂ hL₁ hL₂ hβ')
    have hconj := matrixZModIdentity_13 hF τ hτ₁ hτ₂ hL₁ hL₂ he₁ he₂ hcong hβ hΨ hMulLeLam
    obtain ⟨a, b, hab⟩ := hV β hβ Ψ hΨ
    have hcomm : Commute R (matrixZMod_9 e₁ e₂ Ψ) := by
      rw [hab]
      exact ((Commute.one_right R).smul_right a).add_right (commuteInProof_56.smul_right b)
    have hM : matrixZMod_9 e₁ e₂ toAffinePoint_50 = matrixZMod_9 e₁ e₂ Ψ :=
      aevalInProof_82.mul_right_cancel (hconj.trans hcomm.eq)
    have hD : ∀ z, (toAffinePoint_50 - Ψ) (toAffinePoint_3 W₁ L₁ z) = toAffinePoint_3 W₂ L₂ ((τ β - β) * z) := by
      intro z
      rw [AddMonoidHom.sub_apply, hΨ, hMulLeLam, sub_mul]
      exact (map_sub (toAffinePoint_13 hF hL₂) _ _).symm
    refine (multipliersIff hF hL₁ hL₂ he₁ hD).1 fun a ↦ ?_
    rw [AddMonoidHom.sub_apply, ← matrixZModIdentity_8 he₂, ← matrixZModIdentity_8 he₂, hM,
      sub_self]
  have hu1 : u = 1 := uEqOne hp hu
    (fun β hβ ↦ by simpa [huH β hβ] using key β hβ) hβ₀ hValueNeZero_43
  intro β hβ
  rw [huH β hβ, hu1, one_mul]

end Corollaries
