module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.CorePrimes

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.Pair

open ArtinLSeries.ProjectiveLineCones

variable {Φ : Type} {r : ℕ}

def zMod_90 {m : ℕ} (v : SpecAlgebraicClosureCarrier) (e : Φ × Fin (r + 1) → ZMod m) : Φ × Fin (r + 1) → ZMod m :=
  match v with
  | none => fun p => e (p.1, Fin.rev p.2)
  | some u => fun p => aevalIdentity_6 (u : ZMod m) (fun l => e (p.1, l)) p.2

def wt (ρ₀ : ℝ≥0) (α : Φ × Fin (r + 1)) : ℝ≥0 := ((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀

end ArtinLSeries.Pair
