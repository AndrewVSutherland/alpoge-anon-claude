module

public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ArtinLSeries.LocalResolutionData.IsGaloisTopTheory.ValLtCsSupOfNotBddAboveTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem reprIdentity (b : Module.Basis D ℤ O) {n : ℕ} (x : expIdentity D n) (j : D) :
    b.repr (ZeroFreeHalfPlane.Field.lieLeNorm b x) j = ((x j).val : ℤ) := by
  unfold ZeroFreeHalfPlane.Field.lieLeNorm
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
  simp

theorem zModIdentity_2 (b : Module.Basis D ℤ O) {n : ℕ} (a : ℕ) (x : expIdentity D n) :
    expIdentity_2 b a (ZeroFreeHalfPlane.Field.lieLeNorm b x) = fun k => (((x k).val : ℕ) : ZMod a) := by
  funext k
  simp only [expIdentity_2, reprIdentity]
  push_cast
  rfl

theorem qBound_4 (b : Module.Basis D ℤ O) {s : ℕ} [NeZero s] (x : expIdentity D s) : univSup_2 b (ZeroFreeHalfPlane.Field.lieLeNorm b x) ≤ s := by
  unfold univSup_2
  refine Finset.sup_le fun k _ => ?_
  rw [reprIdentity, Int.natAbs_natCast]
  exact (ZMod.val_lt (x k)).le

end ArtinLSeries.LocalResolutionData.IsGaloisTopTheory.ValLtCsSupOfNotBddAboveTheory

end
