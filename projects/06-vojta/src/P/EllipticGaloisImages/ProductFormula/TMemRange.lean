module
public import Mathlib

@[expose] public section

namespace Corollaries

open Classical in
theorem tMemRange {K L : Type} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (polynomialEqMvPolynomial : (Fin 2 → ZMod p) →+ (W.map (ι.comp (algebraMap K L))).toAffine.Point)
    (hinj : Function.Injective polynomialEqMvPolynomial) (hallImpl : ∀ T, p • T = 0 → T ∈ polynomialEqMvPolynomial.range)
    (hcoord : ∀ (x y : ℂ) (h : (W.map (ι.comp (algebraMap K L))).toAffine.Nonsingular x y),
      p • WeierstrassCurve.Affine.Point.some x y h = 0 → x ∈ ι.fieldRange ∧ y ∈ ι.fieldRange) :
    ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point,
      (∀ v, ι ((e v).xRep 0) = (polynomialEqMvPolynomial v).xRep 0) ∧ Function.Injective e ∧
        ∀ T : (W.baseChange L).toAffine.Point, p • T = 0 → T ∈ e.range := by
  let _ : Algebra L ℂ := ι.toAlgebra
  let _ : Algebra K ℂ := (ι.comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f : L →ₐ[K] ℂ := IsScalarTower.toAlgHom K L ℂ
  let φ : (W.baseChange L).toAffine.Point →+ (W.map (ι.comp (algebraMap K L))).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := W.toAffine) (S := K) f
  have hφ : Function.Injective φ := WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) f
  have hx : ∀ P, ι (P.xRep 0) = (φ P).xRep 0 := by
    rintro (_ | ⟨x, y, h⟩)
    · exact map_one ι
    · rfl
  have hp : ∀ v, p • polynomialEqMvPolynomial v = 0 := fun v => by
    rw [← map_nsmul, show p • v = 0 from by ext i; simp, map_zero]
  have hrange : ∀ v, polynomialEqMvPolynomial v ∈ φ.range := by
    intro v
    have hvImpl := hp v
    generalize polynomialEqMvPolynomial v = Q at hvImpl
    rcases Q with _ | ⟨x, y, h⟩
    · exact zero_mem _
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hcoord x y h hvImpl
      have h' : (W.baseChange L).toAffine.Nonsingular a b :=
        (W.toAffine.baseChange_nonsingular (A := L) (B := ℂ) f.injective a b).mp h
      exact ⟨.some a b h', rfl⟩
  let e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point :=
    ((AddMonoidHom.ofInjective hφ).symm : φ.range →+ _).comp (polynomialEqMvPolynomial.codRestrict φ.range hrange)
  have he : ∀ v, φ (e v) = polynomialEqMvPolynomial v := fun v => by
    simp [e]
  refine ⟨e, fun v => by rw [hx, he], fun v w hvw => hinj (by rw [← he, ← he, hvw]), ?_⟩
  intro T hT
  obtain ⟨v, hvImpl⟩ := hallImpl (φ T) (by rw [← map_nsmul, hT, map_zero])
  exact ⟨v, hφ (by rw [he, hvImpl])⟩

end Corollaries
