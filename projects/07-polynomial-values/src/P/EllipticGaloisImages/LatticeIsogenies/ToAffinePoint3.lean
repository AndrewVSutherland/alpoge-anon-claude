module
public import P.EllipticGaloisImages.LatticeIsogenies.ToAffinePoint

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine

variable {K K' : Type} [Field K] [Field K'] [DecidableEq K] [DecidableEq K'] (f : K →+* K')
  {W : WeierstrassCurve K}

theorem addIdentity_492 (P Q : W.toAffine.Point) :
    toAffinePoint_16 f (P + Q) = toAffinePoint_16 f P + toAffinePoint_16 f Q := by
  rcases P, Q with ⟨_ | ⟨x₁, y₁, h₁⟩, _ | ⟨x₂, y₂, h₂⟩⟩
  any_goals rfl
  have hneg : (W.map f).toAffine.negY (f x₂) (f y₂) = f (W.toAffine.negY x₂ y₂) :=
    map_negY f x₂ y₂
  simp only [toAffinePoint_16]
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.left hxy.right,
      Point.add_of_Y_eq (congr_arg f hxy.left) (by rw [hneg, hxy.right])]
  · have hxy' : ¬(f x₁ = f x₂ ∧ f y₁ = (W.map f).toAffine.negY (f x₂) (f y₂)) := fun h ↦
      hxy ⟨f.injective h.1, f.injective (h.2.trans hneg)⟩
    rw [Point.add_some hxy, Point.add_some hxy']
    simp only [← map_addX, ← map_addY, ← map_slope]

omit [DecidableEq K] [DecidableEq K'] in
theorem injectiveInProof_37 : Function.Injective (toAffinePoint_16 f (W := W)) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  any_goals cases h
  · rfl
  · obtain ⟨hx, hy⟩ := Point.some.inj h
    simp only [Point.some.injEq]
    exact ⟨f.injective hx, f.injective hy⟩

noncomputable def toAffinePoint_27 : W.toAffine.Point →+ (W.map f).toAffine.Point where
  toFun := toAffinePoint_16 f
  map_zero' := rfl
  map_add' := addIdentity_492 f

end Corollaries
