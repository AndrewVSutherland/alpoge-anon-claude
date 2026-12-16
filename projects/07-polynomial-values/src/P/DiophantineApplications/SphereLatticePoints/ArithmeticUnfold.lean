module

public import P.DiophantineApplications.SphereLatticePoints.PrimesMatrixDetCondition
import P.EffectiveVojtaInequality.HeightBounds.FinitePlaceEquivHeightOneSpectrum

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.FramesImpl
open NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData

variable {Z σ ν : Type} [Fintype σ] [DecidableEq σ]

private lemma infinitePlaceEqLog_4 (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (a : InfinitePlace ℚ → σ → σ ⊕ ν) :
    ∑ w : InfinitePlace ℚ, w.mult * Real.log (w (matrixDet_3 x v (a w))) =
      Real.log |((matrixDet_3 x v (a Rat.infinitePlace) : ℚ) : ℝ)| := by
  rw [Fintype.sum_unique]
  rw [Subsingleton.elim (default : InfinitePlace ℚ) Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one,
    Rat.infinitePlace_apply]
  simp

open Classical in
private lemma padicNormIdentity_11 (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧
      ∀ t : ℚ, w t = Arithmetic.V.UltrafilterLogDerivatives.elimPadicNorm (some (e w)) t)
    (z : Z → ℚ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (b : Nat.Primes → σ → σ ⊕ ν) :
    ∑ᶠ w : FinitePlace ℚ, (Real.log (w (matrixDet_3 x v (b (e w)))) -
        if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (b (e w) s)) ≠ 1 then PairForm.normFinrank w else 0) =
      ∑ᶠ q : Nat.Primes, (Real.log ((padicNorm q (matrixDet_3 x v (b q)) : ℚ) : ℝ) -
        if (∀ j, z j ≠ 0 → padicNorm q (z j) = 1) ∧ ∃ s, padicNorm q (x (b q s)) ≠ 1 then
          Real.log (q : ℕ) else 0) := by
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun w => ?_
  have hvalImpl : ∀ t : ℚ, w t = ((padicNorm (e w) t : ℚ) : ℝ) := (he w).2
  simp only [hvalImpl, PairForm.normFinrank, (he w).1]
  have hcondImpl : ((∀ j, z j ≠ 0 → ((padicNorm (e w) (z j) : ℚ) : ℝ) = 1) ∧
      ∃ s, ((padicNorm (e w) (x (b (e w) s)) : ℚ) : ℝ) ≠ 1) ↔
      ((∀ j, z j ≠ 0 → padicNorm (e w) (z j) = 1) ∧ ∃ s, padicNorm (e w) (x (b (e w) s)) ≠ 1) := by
    norm_cast
  rw [if_congr hcondImpl rfl rfl]

theorem arithmeticUnfold : PrimesMatrixDetCondition := by
  intro Z σ ν _ _ _ _ z x v E
  obtain ⟨e, he⟩ := Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition.finitePlaceEquivHeightOneSpectrum
  unfold ValuationAevalCondition
  constructor
  · intro h I b hI hb
    have hsum := h (fun _ => I) (fun w => b (e w)) (fun _ => hI) (fun w => hb _)
    rw [infinitePlaceEqLog_4, padicNormIdentity_11 e he] at hsum
    exact hsum
  · intro h a b ha hb
    obtain ⟨c, rfl⟩ : ∃ c : Nat.Primes → σ → σ ⊕ ν, b = fun w => c (e w) :=
      ⟨fun q => b (e.symm q), by simp⟩
    rw [infinitePlaceEqLog_4, padicNormIdentity_11 e he]
    exact h (a Rat.infinitePlace) c (ha _) (fun q => by simpa using hb (e.symm q))

end Arithmetic.IntegerPointCounting.FramesImpl
