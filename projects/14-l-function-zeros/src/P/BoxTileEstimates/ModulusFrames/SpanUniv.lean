module
public import P.BoxTileEstimates.ModulusFrames.Frame

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def _root_.ZeroFreeHalfPlane.PairMemDomUpperData.spanUniv_30 (w : PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} {q submoduleInProof_35 : σ → ℕ} (t : ℝ)
    (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ) (X₁ : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1))
    (E : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (submoduleInProof_35 k.1)) : w.A.M.F :=
  boxSum (Finset.univ.filter fun k : σ × Fin N => k.1 ∈ A) fun k =>
    t.toNNReal • entropyFiltration w.A.toGaussianGeometry
      (fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (P : ℕ)), (X₁ k ω).val / Ω k.1))

end ArtinLSeries
