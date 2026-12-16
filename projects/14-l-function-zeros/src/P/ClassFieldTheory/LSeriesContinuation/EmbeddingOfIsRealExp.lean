import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
noncomputable def infinitePlaceMult_6 (y : logSpace K) (v : InfinitePlace K) : ℝ :=
  if h : v = w₀ then -(2 / (w₀ : InfinitePlace K).mult) * ∑ w, y w else 2 * y ⟨v, h⟩ / v.mult

noncomputable def expInProof_37 (y : logSpace K) (v : InfinitePlace K) : ℝ :=
  Real.exp (infinitePlaceMult_6 y v)

variable (K) in
open scoped Classical in
noncomputable def logSpaceInProof : Set (logSpace K) :=
  ZSpan.fundamentalDomain ((basisUnitLattice K).ofZLatticeBasis ℝ _)

open scoped Classical in
noncomputable def logSpaceExp (S : Set K) (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (t : ℝ) : ℂ :=
  ∫ y in logSpaceInProof K, ((∏ v ∈ A, Real.exp (infinitePlaceMult_6 y v.1 / 2) : ℝ) : ℂ) *
    aevalIdentity_4 S w A (fun v ↦ t * expInProof_37 y v)

variable (K) in
open scoped Classical in
noncomputable def explicitBounds_12 (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal}) : ℂ :=
  if A = ∅ then w 0 * ((volume (logSpaceInProof K)).toReal : ℂ) else 0

variable (K) in
noncomputable def finrankCard_2 (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) : ℂ :=
  (Module.finrank ℚ K : ℂ) * s / 2 + (A.card : ℂ) / 2

variable (K) in
noncomputable def finrankCard_3 (A : Finset {v : InfinitePlace K // v.IsReal}) : ℝ :=
  (Module.finrank ℚ K : ℝ) / 2 + A.card

open scoped Classical in
noncomputable def embeddingOfIsRealExp (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (x : InfinitePlace K → ℝ) : ℂ :=
  ((∏ v ∈ A, embedding_of_isReal v.2 a : ℝ) : ℂ) *
    ((Real.exp (-(Real.pi * ∑ v, (v.mult : ℝ) * Real.exp (x v) * v a ^ 2)) : ℝ) : ℂ) *
    exp (∑ v, ((v.mult : ℂ) * s / 2 + (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) * (x v : ℂ))

end LSeriesContinuation

end DeductionImpl
