module
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubmoduleExpIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisNeZeroTheory_3.NatCastZmodValPropTheory_2

theorem zModIdentity_70 {n m : ℕ} [NeZero n] (h : m ∣ n) (a : ZMod n) :
    ((a.val : ℕ) : ZMod m) = ZMod.castHom h (ZMod m) a := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

theorem powDvdTop (E : LocalResolutionData L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.P ^ r ∣ E.top :=
  pow_dvd_pow _ hr

theorem topEqPow_2 (E : LocalResolutionData L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.top = E.P ^ r * E.localResolutionData r := by
  unfold LocalResolutionData.top LocalResolutionData.localResolutionData
  rw [← pow_add, Nat.add_sub_cancel' hr]

theorem finrankBoundIdentity_21 (E : LocalResolutionData L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ)
    {mvPolynomialGt_2 naturalInProof_52 : ι → ℕ} [∀ i, NeZero (mvPolynomialGt_2 i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (mvPolynomialGt_2 i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i))
    (H : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) (hr : r ≤ ⌈E.Z ^ 5⌉₊) (hX : ∀ i, E.P ^ r ∣ mvPolynomialGt_2 i) (i : ι) :
    E.finrankBound r (submoduleExpIdentity_13 E G (submoduleExpIdentity_7 E G r D H) (fun l => computableGtSub (X l) (D l)) i) = E.submoduleExpIdentity_6 G r X i := by
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  funext o j
  rw [ReduceCtorEqCastEqValTheory.finrankBoundEqZMod, zModIdentity_70 (powDvdTop E hr)]
  simp only [submoduleExpIdentity_13, submoduleExpIdentity_7, computableGtSub, map_add, map_sum, map_mul, map_intCast, Nat.cast_add, Nat.cast_mul]
  simp only [map_natCast, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hx : ∀ l, ((((X l o j - (((D l o j).val : ℕ) : ZMod (mvPolynomialGt_2 l))).val : ℕ) : ZMod (E.P ^ r))) =
      E.finrankBound r (X l) o j - E.finrankBound r (D l) o j := by
    intro l
    rw [zModIdentity_70 (hX l), map_sub, map_natCast, ReduceCtorEqCastEqValTheory.finrankBoundEqZMod, ReduceCtorEqCastEqValTheory.finrankBoundEqZMod,
      zModIdentity_70 (hX l)]
  simp only [hx, LocalResolutionData.submoduleExpIdentity_6, Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end IsGaloisNeZeroTheory_3.NatCastZmodValPropTheory_2

end ArtinLSeries.LocalResolutionData

end
