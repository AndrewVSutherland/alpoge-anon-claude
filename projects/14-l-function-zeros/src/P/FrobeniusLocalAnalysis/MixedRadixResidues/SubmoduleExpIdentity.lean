module
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisNeZeroTheory_3

def topInProof_23 (E : LocalResolutionData L) (j : ℕ) : ℕ := E.P ^ (⌈E.Z ^ 5⌉₊ - j * E.υ)

instance instNeZero_19 (E : LocalResolutionData L) (j : ℕ) : NeZero (topInProof_23 E j) :=
  ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def computableGtSub {D : Type} {q q' : ℕ} (X : MixedSampleSpace → expIdentity D q) (Y : MixedSampleSpace → expIdentity D q') : MixedSampleSpace → expIdentity D q :=
  fun ω j => X ω j - (((Y ω j).val : ℕ) : ZMod q)

def submoduleExpIdentity_7 (E : LocalResolutionData L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q : ι → ℕ}
    (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (H : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) : ι → MixedSampleSpace → expIdentity E.w.D E.top :=
  fun i ω j => (((E.submoduleExpIdentity_6 G r D i ω j).val + E.P ^ r * (H i ω j).val : ℕ) : ZMod E.top)

def submoduleExpIdentity_13 (E : LocalResolutionData L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) {q : ι → ℕ}
    (Y : ι → MixedSampleSpace → expIdentity E.w.D E.top) (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) : ι → MixedSampleSpace → expIdentity E.w.D E.top :=
  fun i ω j => Y i ω j + ∑ l, (G i l : ZMod E.top) * (((X l ω j).val : ℕ) : ZMod E.top)

end IsGaloisNeZeroTheory_3

end ArtinLSeries.LocalResolutionData

end
