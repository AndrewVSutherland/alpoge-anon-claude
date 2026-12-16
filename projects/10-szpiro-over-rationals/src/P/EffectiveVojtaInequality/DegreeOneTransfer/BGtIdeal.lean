module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
open Arithmetic.V.DegreeOneTransfer NumberField Module AbcStatement
open Arithmetic.modularFormCard (varLocalHeight logDiscr)

namespace ArithmeticVariantsCondition_76

theorem infinitePlaceEqFinrank_7 (F : Type) [Field F] [NumberField F] :
    ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem infinitePlaceEqFinrank_11 (F : Type) [Field F] [NumberField F] (c : ℝ) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * c = finrank ℚ F * c := by
  rw [← Finset.sum_mul, infinitePlaceEqFinrank_7]

theorem sumLeCard_22 {F ζ : Type} [Field F] [NumberField F] [Fintype ζ] (z : ζ → F) (H : ℝ)
    (hz : ∀ i, ht (z i) ≤ H) : ∑ i, ht (z i) ≤ Fintype.card ζ * H := by
  have h := Finset.sum_le_card_nsmul Finset.univ (fun i => ht (z i)) H (fun i _ => hz i)
  simpa [nsmul_eq_mul] using h

end ArithmeticVariantsCondition_76

open ArithmeticVariantsCondition_76 in
theorem bGtIdeal : ArithmeticVariantsCondition_76 := by
  intro bGt finrankCastPos ideal submoduleInProof_325 d ζ _
  refine ⟨(d : ℝ) ^ 2 * Fintype.card ζ + 2 * d + 2 * (d : ℝ) ^ 2, ?_⟩
  intro F _ _ hd z H hH hz
  obtain ⟨hOneLeLogDiscr, hframesInProof⟩ := bGt F
  obtain ⟨I, hI, hden, hnorm, hunit⟩ := ideal F ζ z
  have hH0 : 0 ≤ H := by linarith
  have hDPos : (0 : ℝ) < d := by
    rw [← hd]; exact_mod_cast Module.finrank_pos
  have inlInr : 0 ≤ Real.log (Ideal.absNorm I) := Real.log_natCast_nonneg _
  set t : InfinitePlace F → ℝ := fun _ => Real.log (Ideal.absNorm I) / d with adicAbvAddLeMax_2
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * t v = Real.log (Ideal.absNorm I) := by
    rw [adicAbvAddLeMax_2, infinitePlaceEqFinrank_11, hd]; field_simp
  obtain ⟨n, hnI, hn0Impl, hsize⟩ := finrankCastPos F I hI t hsum.ge
  rw [hd] at hsize
  refine ⟨n, hn0Impl, hden n hnI, ?_, ?_⟩
  ·
    have hIdealEqPosOfNeZero_2 : Real.log (Ideal.absNorm I) ≤ (d : ℝ) ^ 2 * (Fintype.card ζ * H) := by
      have := sumLeCard_22 z H hz
      rw [hd] at hnorm
      calc _ ≤ _ := hnorm
        _ ≤ _ := by gcongr
    have htv : Real.log (Ideal.absNorm I) / d ≤ Real.log (Ideal.absNorm I) := by
      rw [div_le_iff₀ hDPos]
      have : (1 : ℝ) ≤ d := by
        rw [← hd]; exact_mod_cast Module.finrank_pos
      nlinarith
    set L := (d : ℝ) ^ 2 * Fintype.card ζ * H + 2 * d * H with hL
    have hL0Impl : 0 ≤ L := by positivity
    have hle : varLocalHeight n ≤ L := by
      rw [(hframesInProof n n).2.2.2.2.2.2.2.2.1 L hL0Impl]
      intro v
      have hvImpl : 0 < v (n : F) := by
        rw [InfinitePlace.pos_iff]; exact_mod_cast hn0Impl
      have h1 := (abs_le.mp (hsize v)).2
      have h2 : Real.log (v (n : F)) ≤ L := by
        simp only [adicAbvAddLeMax_2] at h1
        have : 2 * (d : ℝ) * logDiscr F ≤ 2 * d * H := by gcongr
        nlinarith
      calc v (n : F) = Real.exp (Real.log (v (n : F))) := (Real.exp_log hvImpl).symm
        _ ≤ Real.exp L := Real.exp_le_exp.mpr h2
    calc varLocalHeight n ≤ L := hle
      _ ≤ _ := by
        rw [hL]
        have : 0 ≤ 2 * (d : ℝ) ^ 2 * H := by positivity
        nlinarith
  ·
    have hfin := submoduleInProof_325 F I n hnI hn0Impl {w | ∀ i, w (z i) ≤ 1} (fun w hw => hunit w hw)
    have hlpImpl : intLogHeight (Algebra.norm ℤ n) =
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F)) := (hframesInProof n n).2.2.2.2.2.2.2.1 hn0Impl
    have hNormEqBy_34 : intLogHeight (Algebra.norm ℤ n) ≤ Real.log (Ideal.absNorm I) + 2 * (d : ℝ) ^ 2 * logDiscr F := by
      rw [hlpImpl]
      calc ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (n : F))
          ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * (t v + 2 * d * logDiscr F) := by
            gcongr with v
            exact (abs_le.mp (hsize v)).2 |> fun h => by linarith
        _ = _ := by
            simp only [mul_add, Finset.sum_add_distrib, hsum, infinitePlaceEqFinrank_11, hd]
            ring
    have hfin' : -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z i) ≤ 1), Real.log (w (n : F)) ≤
        2 * (d : ℝ) ^ 2 * logDiscr F := by
      have := hfin
      simp only [Set.mem_ofPred_eq] at this
      linarith
    have hcard : 0 ≤ ((d : ℝ) ^ 2 * Fintype.card ζ + 2 * d) * logDiscr F := by
      have : (0 : ℝ) ≤ logDiscr F := by linarith
      positivity
    nlinarith

end Arithmetic.Variants.DegreeOneTransferLemmas.NumberFieldFinrankCondition_10
