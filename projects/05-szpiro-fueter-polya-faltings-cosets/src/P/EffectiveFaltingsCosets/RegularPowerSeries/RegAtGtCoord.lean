module
public import P.EffectiveFaltingsCosets.RegularPowerSeries.IntermediateFieldAlgebraicClosure

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

theorem regAt_2 {ι T F α : Type} [Field F] [Fintype α] {x : ι → F}
    {w : ι → MvPowerSeries T F} {c g : α → MvPowerSeries T F}
    (hc : ∀ a, RegAt x w (c a)) (hg : ∀ a, RegAt x w (g a)) :
    RegAt x w (∑ a, c a * g a) :=
  regAtIff.1 <| Subalgebra.sum_mem _ fun a _ =>
    Subalgebra.mul_mem _ (regAtIff.2 (hc a)) (regAtIff.2 (hg a))

theorem regAtGtCoord {ι T F k σ : Type} [Field F] [Field k] [Algebra k F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (v : σ → ι) (p : MvPolynomial σ k) :
    RegAt x w (aeval (fun s => w (v s)) p) := by
  have h : aeval (fun s => w (v s)) p =
      aeval w (MvPolynomial.map (algebraMap k F) (rename v p)) := by
    rw [aeval_map_algebraMap, aeval_rename]
    rfl
  rw [h]
  exact ⟨MvPolynomial.map (algebraMap k F) (rename v p), 1, by simp, by simp⟩

end Corollaries.GeneratedCotangent
