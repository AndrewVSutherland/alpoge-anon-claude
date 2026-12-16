module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.IccLog

@[expose] public section

namespace ArtinLSeries

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

noncomputable def primeLog_2 (sh : G → ℕ → ℝ) (σ : G) (pj : ℕ × ℕ) : ℝ :=
  if pj.1.Prime ∧ 1 ≤ pj.2 then
    Real.log pj.1 * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ pj.2 = σ), sh c pj.1
  else 0

end ArtinLSeries
