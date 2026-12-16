import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
import P.EffectiveAbelianVarieties.CanonicalHeightBasics.IsOfFinOrderLogHeightZero
set_option autoImplicit false

open CanonicalHeights.P.DenEqvCondition in
theorem CanonicalHeights.P.existsDetNatAbs (he : CanonicalHeights.supportMonomial_2) : CanonicalHeights.YPairCondition := fun _ _ _ _ x y =>
  have : Algebra.IsAlgebraic ℚ CanonicalHeights.Q := AlgebraicClosure.isAlgebraic ℚ
  ⟨aIdentity (h := @CanonicalHeights.ht) he x, fun x' ⟨_, n, e⟩ => e ▸ smImpl (h := @CanonicalHeights.ht) he x' n, cjImpl (h := @CanonicalHeights.ht) he x, matrixInProof_26 (h := @CanonicalHeights.ht) he x y, aevalEqZero (h := @CanonicalHeights.ht) he x,
    constantCoeffEqAdd (h := @CanonicalHeights.ht) he x y, elimBound_2 (h := @CanonicalHeights.ht) he x y, fun a => isHomogeneousMemAlgebraMap (h := @CanonicalHeights.ht) he x fun p => a p.1 p.2⟩
