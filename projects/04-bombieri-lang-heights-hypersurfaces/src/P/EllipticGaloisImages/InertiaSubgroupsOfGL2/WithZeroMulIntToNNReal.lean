module
public import P.EllipticGaloisImages.FrickeFunctions.IsInertiaAt

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem withZeroMulIntToNNReal {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (x : L) (hx : x ≠ 0) :
    (WithZeroMulInt.toNNReal (e := 2) two_ne_zero (w.valuation L x) : ℝ) = (2 : ℝ) ^ (-vAdd w x) := by
  have h0 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [WithZeroMulInt.toNNReal_neg_apply _ h0]
  unfold vAdd
  rw [neg_neg]
  generalize w.valuation L x = v at h0 ⊢
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  simp only [WithZero.unzero_coe, NNReal.coe_zpow, NNReal.coe_ofNat]
  rfl

end Corollaries
