import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.FinrankBound

namespace AlgebraicNumberSetting.MatrixMvPolynomialMatrixZeroLocus

variable {l : ℕ} [hl : Fact l.Prime] (τ : ℤ√2 →+* PadicAlgCl l)
variable {τ}
variable {k : snocLast}

theorem mvPolynomialMemIdealIdentity (M : snocLast) [NumberField M] :
    ∃ S : Finset AlgebraicNumbers, ∀ g : RingAut AlgebraicNumbers, (∀ a ∈ S, g a = a) → g ∈ DualCondition M := by
  classical
  let b := Module.finBasis ℚ M
  refine ⟨Finset.univ.image fun i => (b i : AlgebraicNumbers), fun g hg z hz => ?_⟩
  have e : z = ∑ i, (b.repr ⟨z, hz⟩ i : AlgebraicNumbers) * (b i : AlgebraicNumbers) := by
    have := congrArg (algebraMap M AlgebraicNumbers) (b.sum_repr ⟨z, hz⟩)
    rw [map_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [Rat.smul_def, map_mul, map_ratCast]; rfl
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_ratCast, hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]

end AlgebraicNumberSetting.MatrixMvPolynomialMatrixZeroLocus
