module
public import P.DiophantineApplications.AbcStatementSettings.Pair

@[expose] public section

noncomputable section

namespace Arithmetic.V.PairForm.NumDivDenomAlgebraMapXTheory
open NumberField Height Polynomial Module

variable {F : Type} [Field F] [NumberField F]

theorem oneBound_25 {z : F} (hz : IsIntegral ℤ z) (w : FinitePlace F) : w z ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal (⟨z, hz⟩ : 𝓞 F)
  rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem logHeightLeFinrank_33 {z : F} (hz : IsIntegral ℤ z) {B : ℝ} (hB : 1 ≤ B)
    (hvImpl : ∀ v : InfinitePlace F, v z ≤ B) : logHeight₁ z ≤ finrank ℚ F * Real.log B := by
  have honeImpl : ∀ w : FinitePlace F, max (w z) 1 = 1 := fun w => max_eq_right (oneBound_25 hz w)
  have hfin : (∏ᶠ w : FinitePlace F, max (w z) 1) = 1 := by simp only [honeImpl, finprod_one]
  have hExpBound_8 : (∏ v : InfinitePlace F, max (v z) 1 ^ v.mult) ≤ B ^ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    gcongr with v
    exact max_le (hvImpl v) hB
  have hpos : 0 < ∏ v : InfinitePlace F, max (v z) 1 ^ v.mult :=
    Finset.prod_pos (fun v _ => pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _)
  show Real.log (mulHeight₁ z) ≤ _
  rw [NumberField.mulHeight₁_eq, hfin, mul_one, ← Real.log_pow]
  exact Real.log_le_log hpos hExpBound_8

theorem abcStatementLeB {h : ℚ[X]} (hh : h ≠ 0) :
    ∃ B : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : F), aeval x h = 0 → AbcStatement.ht x ≤ B := by
  classical
  set p : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) h with optionEquivLeftInProof_9
  have hp : p ≠ 0 := by
    rw [optionEquivLeftInProof_9, Ne, IsFractionRing.integerNormalization_eq_zero_iff]
    exact hh
  set a : ℤ := p.leadingCoeff with mvPowerSeriesSlice
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hp
  set q : ℤ[X] := p.integralNormalization with circleMapInProof_6
  have hq : q.Monic := monic_integralNormalization hp
  set mvPolynomialGt : ℂ[X] := q.map (algebraMap ℤ ℂ) with algebraMapInProof_205
  have hqCImpl : mvPolynomialGt ≠ 0 := (hq.map _).ne_zero
  refine ⟨Real.log (max |(a : ℝ)| 1) + Real.log (max (mvPolynomialGt.cauchyBound : ℝ) 1), ?_⟩
  intro F _ _ x hx
  have hxp : aeval x p = 0 := IsLocalization.integerNormalization_aeval_eq_zero _ h hx
  set y : F := algebraMap ℤ F a * x with cardInProof_146
  have hyqImpl : aeval y q = 0 :=
    integralNormalization_aeval_eq_zero hxp (fun n hn => by simpa using hn)
  have hIsIntegralIdentity_2 : IsIntegral ℤ y := ⟨q, hq, by rwa [← aeval_def]⟩
  have hy : ∀ v : InfinitePlace F, v y ≤ max (mvPolynomialGt.cauchyBound : ℝ) 1 := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq]
    have he : eval (v.embedding y) mvPolynomialGt = v.embedding (aeval y q) := by
      rw [algebraMapInProof_205, eval_map, aeval_def, hom_eval₂,
        RingHom.ext_int (v.embedding.comp (algebraMap ℤ F)) (algebraMap ℤ ℂ)]
    have oneLeExpExp : mvPolynomialGt.IsRoot (v.embedding y) := by
      show eval _ mvPolynomialGt = 0
      rw [he, hyqImpl, map_zero]
    have hlt := Polynomial.IsRoot.norm_lt_cauchyBound hqCImpl oneLeExpExp
    have hlt' : ‖v.embedding y‖ < (mvPolynomialGt.cauchyBound : ℝ) := by exact_mod_cast hlt
    exact hlt'.le.trans (le_max_left _ _)
  have hIsIntegralEqIsIntegralAlgebraMap_2 : IsIntegral ℤ (algebraMap ℤ F a) := isIntegral_algebraMap
  have hav : ∀ v : InfinitePlace F, v (algebraMap ℤ F a) ≤ max |(a : ℝ)| 1 := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq]
    simp
  have ha' : algebraMap ℤ F a ≠ 0 := by simpa using ha
  have hXEqAlgebraMap : x = (algebraMap ℤ F a)⁻¹ * y := by
    rw [cardInProof_146, inv_mul_cancel_left₀ ha']
  have h1 := logHeightLeFinrank_33 hIsIntegralIdentity_2 (le_max_right _ _) hy
  have h2 := logHeightLeFinrank_33 hIsIntegralEqIsIntegralAlgebraMap_2 (le_max_right _ _) hav
  have h3 : logHeight₁ x ≤ logHeight₁ (algebraMap ℤ F a)⁻¹ + logHeight₁ y := by
    rw [hXEqAlgebraMap]
    exact logHeight₁_mul_le _ _
  rw [logHeight₁_inv] at h3
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold AbcStatement.ht
  rw [div_le_iff₀ hd]
  calc logHeight₁ x ≤ _ := h3
    _ ≤ finrank ℚ F * Real.log (max |(a : ℝ)| 1) + finrank ℚ F * Real.log (max (mvPolynomialGt.cauchyBound : ℝ) 1) :=
        add_le_add h2 h1
    _ = _ := by ring

end Arithmetic.V.PairForm.NumDivDenomAlgebraMapXTheory
