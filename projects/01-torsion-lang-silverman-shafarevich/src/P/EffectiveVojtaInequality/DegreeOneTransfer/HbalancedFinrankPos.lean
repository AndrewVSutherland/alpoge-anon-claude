module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.ArithmeticVariantsCondition3

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

private lemma infinitePlaceEqFinrank_7 (F : Type) [Field F] [NumberField F] :
    ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem hbalancedFinrankPos : ArithmeticVariantsCondition_41 := by
  intro hL hP d
  refine ⟨2 * d ^ 2 + 2 * d, fun F _ _ hd D T hD hbalanced => ?_⟩
  obtain ⟨hOneLeLogDiscr, hx⟩ := hL F
  have hd1Impl : (1 : ℝ) ≤ d := by
    have := Module.finrank_pos (R := ℚ) (M := F)
    rw [hd] at this
    exact_mod_cast this
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by rw [infinitePlaceEqFinrank_7, hd]
  have hD0 : 0 ≤ varLocalHeight D := (hx D D).2.2.2.1
  have hT : 0 ≤ T := hD0.trans hbalanced
  have hnDImpl : intLogHeight (Algebra.norm ℤ D) ≤ d * varLocalHeight D := by
    have := (hx D D).2.2.2.2.2.2.1
    rwa [hd] at this
  have boundedDegree_140 := (hx D D).2.2.2.2.2.2.2.1 hD
  have hdT : (d : ℝ) * varLocalHeight D ≤ d * T := mul_le_mul_of_nonneg_left hbalanced (by linarith)
  obtain ⟨ζ, -, hζ, hIntermediateFieldIdentity_6⟩ := hP F ⊤ (by simp) (fun w => T - Real.log (w (D : F))) (by
    rw [Ideal.absNorm_top, Nat.cast_one, Real.log_one]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult, ← boundedDegree_140]
    linarith)
  rw [hd] at hIntermediateFieldIdentity_6
  set E : ℝ := 2 * d * logDiscr F with hE
  have hFMembership : (ζ : F) ≠ 0 := by exact_mod_cast hζ
  have hDF : (D : F) ≠ 0 := by exact_mod_cast hD
  have hw : ∀ w : InfinitePlace F, T - E ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ T + E := by
    intro w
    have h := abs_le.mp (hIntermediateFieldIdentity_6 w)
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * D by push_cast; rfl, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr hFMembership).ne'
      (InfinitePlace.pos_iff.mpr hDF).ne']
    constructor <;> linarith [h.1, h.2]
  have hPolynomialNeFindSpec : ζ * D ≠ 0 := mul_ne_zero hζ hD
  have hAddEqBy_122 : varLocalHeight (ζ * D) ≤ T + E := by
    refine ((hx (ζ * D) 0).2.2.2.2.2.2.2.2.1 (T + E) (by positivity)).mpr fun w => ?_
    have hpos : 0 < w ((ζ * D : 𝓞 F) : F) := InfinitePlace.pos_iff.mpr (by exact_mod_cast hPolynomialNeFindSpec)
    exact (Real.log_le_iff_le_exp hpos).mp (hw w).2
  have hNormEqBy_44 : d * (T - E) ≤ intLogHeight (Algebra.norm ℤ (ζ * D)) := by
    rw [(hx (ζ * D) 0).2.2.2.2.2.2.2.1 hPolynomialNeFindSpec, ← hmult, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hw w).1 (Nat.cast_nonneg _)
  have hAddEqBy_203 : varLocalHeight ζ ≤ varLocalHeight (ζ * D) + ((d : ℝ) - 1) * varLocalHeight D := by
    have := (hx ζ D).2.2.2.2.1 hD
    rwa [hd] at this
  have hDBound : ((d : ℝ) - 1) * varLocalHeight D ≤ ((d : ℝ) - 1) * T := mul_le_mul_of_nonneg_left hbalanced (by linarith)
  have hsq : 0 ≤ (d : ℝ) ^ 2 * logDiscr F := by positivity
  have hdl : 0 ≤ (d : ℝ) * logDiscr F := by positivity
  refine ⟨ζ, hζ, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
