module
public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.TruncatedTowers.InlMemCone

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.ValNatCastOfLtNatCastEqNatCastIffTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

def split (n k : ℕ) (x : ZMod (2 ^ k)) : ZMod (2 ^ n) × ZMod (2 ^ (k - n)) :=
  ((x.val : ZMod (2 ^ n)), ((x.val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n))))

theorem bijectiveInProof_7 {n k : ℕ} (hn : n ≤ k) : Function.Bijective (split n k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, ?_⟩
  · simp only [split, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : x.val % 2 ^ n = y.val % 2 ^ n := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
    have e2 : x.val / 2 ^ n = y.val / 2 ^ n := by
      have h3 := congrArg ZMod.val h2
      rwa [ZMod.val_natCast_of_lt (ZeroFreeHalfPlane.powStrictBound_12 hn x), ZMod.val_natCast_of_lt (ZeroFreeHalfPlane.powStrictBound_12 hn y)]
        at h3
    apply ZMod.val_injective
    rw [← Nat.div_add_mod x.val (2 ^ n), ← Nat.div_add_mod y.val (2 ^ n), e1, e2]
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add, Nat.add_sub_cancel' hn]

theorem zModGt_3 {n k : ℕ} (hn : n ≤ k) {B : MixedSampleSpace → ZMod (2 ^ k)} (hB : IsUniformLocal B) :
    IsUniformLocal (pairVariables (fun o => ((B o).val : ZMod (2 ^ n))) fun o => (((B o).val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n)))) :=
  LevelLift.equivOfBijective hB (bijectiveInProof_7 hn)

theorem zModIdentity_30 {K : Type} [Field K] (W : GaussianGeometry K) {n k : ℕ} (hn : n ≤ k) (B : MixedSampleSpace → ZMod (2 ^ k)) :
    entropyFiltration W (pairVariables (fun o => ((B o).val : ZMod (2 ^ n))) fun o => (((B o).val / 2 ^ n : ℕ) : ZMod (2 ^ (k - n)))) =
      entropyFiltration W B := by
  refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => (bijectiveInProof_7 hn).1 h)
  show split n k (B ω) = split n k (B ω')
  rw [h]

end ArtinLSeries.Filter.ValNatCastOfLtNatCastEqNatCastIffTheory
