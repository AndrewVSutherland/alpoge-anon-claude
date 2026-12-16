import P.CanonicalClassInequality.LatticeChernInequality.Count
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem formHeightInProof_5 : ContainsSpecialLinearSubCondition_5 := by
  intro formHeightImpl containsSpecialLinearLog L Ω K _ _ _ _ _ t x ht hx B hB D hD
  obtain ⟨hff, -, hfH, -, -⟩ := formHeightImpl L Ω K t x ht hx B hB
  have s1 : B D (ringHomBound K t) = 0 := by rw [hB.symm]; exact hD
  have s2 : B (isAlgClosedIsLocalRing K ({1, x} : Finset K)) (ringHomBound K t) = 1 := by rw [hB.symm]; exact hfH
  have s3Impl : B D (isAlgClosedIsLocalRing K ({1, x} : Finset K)) = B (isAlgClosedIsLocalRing K ({1, x} : Finset K)) D := hB.symm _ _
  by_contra hn
  push Not at hn
  have hc1 : (0 : ℝ) < min 1 (B D D / (|B (isAlgClosedIsLocalRing K ({1, x} : Finset K)) (isAlgClosedIsLocalRing K ({1, x} : Finset K))| + 1)) :=
    lt_min one_pos (div_pos hn (by positivity))
  obtain ⟨de, hMulNonneg_5, hCardEqMulNonneg⟩ := exists_rat_btwn hc1
  have hd0Impl : (0 : ℝ) < de := hMulNonneg_5
  have hd1Impl : (de : ℝ) ≤ 1 := (hCardEqMulNonneg.trans_le (min_le_left _ _)).le
  have hd2Impl : (de : ℝ) < B D D / (|B (isAlgClosedIsLocalRing K ({1, x} : Finset K)) (isAlgClosedIsLocalRing K ({1, x} : Finset K))| + 1) :=
    hCardEqMulNonneg.trans_le (min_le_right _ _)
  set a := B D D with ha
  set b := B (isAlgClosedIsLocalRing K ({1, x} : Finset K)) D with hb
  set c := B (isAlgClosedIsLocalRing K ({1, x} : Finset K)) (isAlgClosedIsLocalRing K ({1, x} : Finset K)) with hc
  have hD3EqAdd : (de : ℝ) * (|c| + 1) < a := by rwa [lt_div_iff₀ (by positivity)] at hd2Impl
  have key : (de : ℝ) ^ 2 * c < a := by
    have h1 : (de : ℝ) ^ 2 * c ≤ de ^ 2 * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)
    have h2 : (de : ℝ) ^ 2 * |c| ≤ de * |c| := by
      have : (de : ℝ) ^ 2 ≤ de := by nlinarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg c)
    nlinarith [abs_nonneg c]
  have hint : b + de * c < a / (2 * de) + b + de * c / 2 := by
    have : de * c / 2 < a / (2 * de) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨T, coefficientNormInProof, hT2Impl⟩ := exists_rat_btwn hint
  have ePImpl : ∀ E, B (D + de • isAlgClosedIsLocalRing K ({1, x} : Finset K) - T • ringHomBound K t) E =
      B D E + de * B (isAlgClosedIsLocalRing K ({1, x} : Finset K)) E - T * B (ringHomBound K t) E := fun E => by
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Rat.smul_def]
  have hElimIdentity_11 : ∀ E, B E (D + de • isAlgClosedIsLocalRing K ({1, x} : Finset K) - T • ringHomBound K t) =
      B E D + de * B E (isAlgClosedIsLocalRing K ({1, x} : Finset K)) - T * B E (ringHomBound K t) := fun E => by
    simp only [map_add, map_sub, map_smul, Rat.smul_def]
  have hfP : B (ringHomBound K t) (D + de • isAlgClosedIsLocalRing K ({1, x} : Finset K) - T • ringHomBound K t) = de := by
    rw [hElimIdentity_11, hD, hfH, hff]; ring
  have algebraMapInProof_158 : B (isAlgClosedIsLocalRing K ({1, x} : Finset K)) (D + de • isAlgClosedIsLocalRing K ({1, x} : Finset K) - T • ringHomBound K t) = b + de * c - T := by
    rw [hElimIdentity_11, s2]; ring
  have logHeightInProof_11 : B (D + de • isAlgClosedIsLocalRing K ({1, x} : Finset K) - T • ringHomBound K t) (D + de • isAlgClosedIsLocalRing K ({1, x} : Finset K) - T • ringHomBound K t) =
      a + 2 * de * b + de ^ 2 * c - 2 * de * T := by
    rw [ePImpl, hElimIdentity_11, hElimIdentity_11, hElimIdentity_11, hff, hfH, s1, s2, s3Impl, hD]; ring
  have e2 : 2 * (de : ℝ) * (a / (2 * de) + b + de * c / 2) = a + 2 * de * b + de ^ 2 * c := by
    field_simp
  have hE := containsSpecialLinearLog L Ω K t x ht hx B hB _ (by rw [logHeightInProof_11]; nlinarith) (by rw [hfP]; exact hd0Impl)
  have := valueNonneg_82 hB (oneNeZeroInProof_2 x) hE
  rw [algebraMapInProof_158] at this
  linarith

end Arithmetic.Parshin.LatticeChernInequality
