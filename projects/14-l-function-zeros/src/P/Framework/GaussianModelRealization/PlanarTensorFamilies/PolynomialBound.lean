module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ResidualByPow
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Telescope
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.LogHeightLeLog
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.PolynomialIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

private theorem continuousGtPolynomial (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ)
    (y : V → EuclideanPlane) :
    Continuous fun q => F.val (labelledTensor S (elimInProof_20 q y)) :=
  continuousOn_univ.1 ((convexOnGtPolynomial F S y).continuousOn isOpen_univ)

private theorem affineMapMemSegment (o b : EuclideanPlane) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  exact ⟨s / t, ⟨div_nonneg hs ht.le, div_le_one_of_le₀ hst ht.le⟩, by
    rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ ht.ne']⟩

theorem polynomialBound_11 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
    [MulAction G I] [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V}
    {c : X → I} (hG : MatrixAlgCondition G T u c) (y : V → EuclideanPlane) (b : EuclideanPlane) :
    F.val (labelledTensor T y) + (F.g (elimInProof_20 b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (labelledTensor (sMul T u c) (elimInProof_20 b y)) := by
  have key := subBound_6
    (𝔲 := fun r => F.val (labelledTensor (sMul T u c) (elimInProof_20 (AffineMap.lineMap (y u) b r) y)))
    (h := fun r => F.g (elimInProof_20 (AffineMap.lineMap (y u) b r) y) * Real.log (Fintype.card I))
    ((continuousGtPolynomial F _ y).comp AffineMap.lineMap_continuous)
    ((((continuousGtPolynomial F _ y).div_const _).comp AffineMap.lineMap_continuous).mul
      continuous_const) fun η r hη hr hr1 => by
      have := polynomialIdentity_2 F hG h0
        (affineMapMemSegment (y u) b (sub_nonneg.2 hr) (by linarith) (hη.trans_le hr))
        (affineMapMemSegment (y u) b (by linarith) (le_add_of_nonneg_right hη.le)
          (by linarith))
        (by simp [AffineMap.lineMap_apply_module]; module)
      linarith
  have hr : Set.range (elimInProof_20 (y u) y) = Set.range y := by
    ext; constructor
    · rintro ⟨_ | v, rfl⟩ <;> exact ⟨_, rfl⟩
    · exact fun ⟨v, h⟩ => ⟨some v, h⟩
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, F.leAntisymmLogEq hr] at key
  linarith [polynomialBound_9 T u c F.toTensorValuation y]

end ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
