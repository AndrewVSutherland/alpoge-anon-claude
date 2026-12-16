module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition

noncomputable section

namespace Arithmetic.AbelianHeights

open Finset

variable {g : ℕ}

private def arithmeticAbelianHeights_341 (T : arithmeticAbelianHeights g → ℤ) (x : Fin g → ℝ) : ℝ :=
  ∑ p : arithmeticAbelianHeights g, (T p : ℝ) * x p.1.1 * x p.1.2

private def leRfl_7 (j : Fin g) : arithmeticAbelianHeights g := ⟨(j, j), le_rfl⟩

private lemma leRflNonneg_2 {T : arithmeticAbelianHeights g → ℤ} (hT : ArithmeticAbelianHeightsCondition_29 T) (j : Fin g) :
    0 ≤ T (leRfl_7 j) := by
  have h : 0 ≤ arithmeticAbelianHeights_341 T (Pi.single j 1) := hT _
  unfold arithmeticAbelianHeights_341 at h
  rw [Finset.sum_eq_single (leRfl_7 j)] at h
  · simpa [leRfl_7] using h
  · intro p _ hp
    by_cases h1 : p.1.1 = j
    · by_cases h2 : p.1.2 = j
      · exact absurd (Subtype.ext (Prod.ext h1 h2)) hp
      · simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

private lemma singleEqLeRfl (T : arithmeticAbelianHeights g → ℤ) (p : arithmeticAbelianHeights g) (hp : p.1.1 < p.1.2)
    (s : ℝ) : arithmeticAbelianHeights_341 T (Pi.single p.1.1 1 + Pi.single p.1.2 s) =
      T (leRfl_7 p.1.1) + T (leRfl_7 p.1.2) * s ^ 2 + T p * s := by
  classical
  have hNeInProof : p.1.1 ≠ p.1.2 := hp.ne
  have h12 : leRfl_7 p.1.1 ≠ leRfl_7 p.1.2 := by
    intro h; exact hNeInProof (congrArg (fun q : arithmeticAbelianHeights g => q.1.1) h)
  have hIcoEqLeRfl : leRfl_7 p.1.1 ≠ p := by
    intro h; exact hNeInProof (congrArg (fun q : arithmeticAbelianHeights g => q.1.2) h)
  have h2p : leRfl_7 p.1.2 ≠ p := by
    intro h; exact hNeInProof (congrArg (fun q : arithmeticAbelianHeights g => q.1.1) h).symm
  unfold arithmeticAbelianHeights_341
  rw [← Finset.sum_subset (Finset.subset_univ {leRfl_7 p.1.1, leRfl_7 p.1.2, p})]
  · rw [Finset.sum_insert (by simp [h12, hIcoEqLeRfl]), Finset.sum_insert (by simp [h2p]),
      Finset.sum_singleton]
    simp [leRfl_7, hNeInProof, hNeInProof.symm]
    ring
  · intro q _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨hq1Impl, hq2Impl, hq3⟩ := hq
    have key : (Pi.single p.1.1 1 + Pi.single p.1.2 s : Fin g → ℝ) q.1.1 = 0 ∨
        (Pi.single p.1.1 1 + Pi.single p.1.2 s : Fin g → ℝ) q.1.2 = 0 := by
      by_cases a1 : q.1.1 = p.1.1
      · by_cases b1Impl : q.1.2 = p.1.1
        · exact absurd (Subtype.ext (Prod.ext a1 b1Impl : q.1 = (leRfl_7 p.1.1).1)) hq1Impl
        · by_cases b2Impl : q.1.2 = p.1.2
          · exact absurd (Subtype.ext (Prod.ext a1 b2Impl : q.1 = p.1)) hq3
          · right; simp [b1Impl, b2Impl]
      · by_cases a2 : q.1.1 = p.1.2
        · by_cases b2Impl : q.1.2 = p.1.2
          · exact absurd (Subtype.ext (Prod.ext a2 b2Impl : q.1 = (leRfl_7 p.1.2).1)) hq2Impl
          · by_cases b1Impl : q.1.2 = p.1.1
            · exfalso
              have := q.2
              rw [a2, b1Impl] at this
              exact absurd this (not_le.mpr hp)
            · right; simp [b1Impl, b2Impl]
        · left; simp [a1, a2]
    rcases key with h | h <;> simp [h]

private lemma leRflSingle {T : arithmeticAbelianHeights g → ℤ}
    (hT : ArithmeticAbelianHeightsCondition_29 T) (p : arithmeticAbelianHeights g) (hp : p.1.1 < p.1.2) :
    |T p| ≤ T (leRfl_7 p.1.1) + T (leRfl_7 p.1.2) := by
  have h1 : 0 ≤ arithmeticAbelianHeights_341 T (Pi.single p.1.1 1 + Pi.single p.1.2 1) := hT _
  have h2 : 0 ≤ arithmeticAbelianHeights_341 T (Pi.single p.1.1 1 + Pi.single p.1.2 (-1)) := hT _
  rw [singleEqLeRfl T p hp] at h1 h2
  have h1Impl : (0 : ℝ) ≤ T (leRfl_7 p.1.1) + T (leRfl_7 p.1.2) + T p := by nlinarith
  have h2' : (0 : ℝ) ≤ T (leRfl_7 p.1.1) + T (leRfl_7 p.1.2) - T p := by nlinarith
  have i1Impl : 0 ≤ T (leRfl_7 p.1.1) + T (leRfl_7 p.1.2) + T p := by exact_mod_cast h1Impl
  have i2Impl : 0 ≤ T (leRfl_7 p.1.1) + T (leRfl_7 p.1.2) - T p := by exact_mod_cast h2'
  rw [abs_le]
  constructor <;> linarith

private lemma leReflLeRfl {T : arithmeticAbelianHeights g → ℤ} (hT : ArithmeticAbelianHeightsCondition_29 T) (p : arithmeticAbelianHeights g) :
    |T p| ≤ leReflInProof T := by
  classical
  have hnn := leRflNonneg_2 hT
  have htrImpl : leReflInProof T = ∑ j, T (leRfl_7 j) := rfl
  rw [htrImpl]
  rcases lt_or_eq_of_le p.2 with hp | hp
  · have hNeInProof : p.1.1 ≠ p.1.2 := hp.ne
    calc |T p| ≤ T (leRfl_7 p.1.1) + T (leRfl_7 p.1.2) := leRflSingle hT p hp
      _ = ∑ j ∈ {p.1.1, p.1.2}, T (leRfl_7 j) := by rw [Finset.sum_pair hNeInProof]
      _ ≤ ∑ j, T (leRfl_7 j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hnn j)
  · have hpd : p = leRfl_7 p.1.1 := Subtype.ext (Prod.ext rfl hp.symm)
    rw [hpd, abs_of_nonneg (hnn _)]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ _)

private lemma piFinsetGtIcc {T : arithmeticAbelianHeights g → ℤ} (hT : ArithmeticAbelianHeightsCondition_29 T) {X : ℤ}
    (hX : leReflInProof T ≤ X) :
    T ∈ Fintype.piFinset fun _ : arithmeticAbelianHeights g => Finset.Icc (-X) X := by
  rw [Fintype.mem_piFinset]
  intro p
  rw [Finset.mem_Icc]
  exact abs_le.mp ((leReflLeRfl hT p).trans hX)

private lemma cardEqAdd_2 (g : ℕ) : Fintype.card (arithmeticAbelianHeights g) = g * (g + 1) / 2 := by
  have hsum : ∀ n : ℕ, 2 * ∑ i ∈ Finset.range n, (n - i) = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : ∑ i ∈ Finset.range n, (n + 1 - i) = ∑ i ∈ Finset.range n, ((n - i) + 1) :=
        Finset.sum_congr rfl fun i hi => by have := Finset.mem_range.mp hi; omega
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        show n + 1 - n = 1 by omega]
      nlinarith [ih]
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [← Finset.card_filter]
  simp only [Finset.filter_le_eq_Ici, Fin.card_Ici]
  rw [Fin.sum_univ_eq_sum_range (fun i => g - i)]
  have := hsum g
  omega

public theorem piFinsetIcc_6 : LeReflCardCondition := by
  intro g
  refine ⟨2, fun X hX => ⟨Fintype.piFinset fun _ : arithmeticAbelianHeights g => Finset.Icc (-⌊X⌋) ⌊X⌋,
    fun T hT isometryInProof_8 => piFinsetGtIcc hT (Int.le_floor.mpr isometryInProof_8), ?_⟩⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, cardEqAdd_2, Int.card_Icc]
  have h0 : (0 : ℤ) ≤ ⌊X⌋ := Int.floor_nonneg.mpr hX
  have h1 : ((⌊X⌋ + 1 - -⌊X⌋).toNat : ℝ) ≤ 2 * X + 1 := by
    rw [show ⌊X⌋ + 1 - -⌊X⌋ = 2 * ⌊X⌋ + 1 by ring]
    have : ((2 * ⌊X⌋ + 1).toNat : ℤ) = 2 * ⌊X⌋ + 1 := Int.toNat_of_nonneg (by omega)
    have h2 : ((2 * ⌊X⌋ + 1).toNat : ℝ) = ((2 * ⌊X⌋ + 1 : ℤ) : ℝ) := by exact_mod_cast this
    rw [h2]
    push_cast
    linarith [Int.floor_le X]
  push_cast
  exact pow_le_pow_left₀ (by positivity) h1 _

end Arithmetic.AbelianHeights
