module

public import P.ArtinLFunctions.GaloisRepresentations.Representation2
public import P.ArtinLFunctions.ArtinLSeriesFactorization.NormLeC

@[expose] public section

namespace ArtinLSeries.RepresentationInvariantsTheory

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem artinLSeriesUniv {φ φ' : (L ≃ₐ[K] L) → ℂ} {m m' : ℕ} {f g : ℂ → ℂ} (hf : DifferentiableExpCondition_5 φ m f)
    (hg : DifferentiableExpCondition_5 φ' m' g) : DifferentiableExpCondition_5 (φ + φ') (m + m') (f * g) := by
  refine ⟨hf.1.mul hg.1, fun s hs => ?_⟩
  have h := ArtinLSeries.GalIsDedekindDomainTheory.sumIdentity_65 (Finset.univ : Finset (Fin 2)) (fun _ => (1 : ℂ)) ![φ, φ'] hs
  simp only [Fin.sum_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have haddImpl : (φ + φ') = fun x => φ x + φ' x := rfl
  rw [Pi.mul_apply, hf.2 s hs, hg.2 s hs, haddImpl, h, Complex.exp_add, pow_add]
  ring

end

end ArtinLSeries.RepresentationInvariantsTheory
