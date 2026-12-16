module
public import P.SmallPlaneModels.SectionLatticeNorms.SizeSizeZero
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic
public import P.SmallPlaneModels.AdmissibleFamilies.UEqZero

@[expose] public section

noncomputable section

open NumberField Polynomial
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : ValuationCondition G)
  {b : ℕ}
include hG

omit hG in
private theorem rangeMonomialEqRange {η : Frame F K} {u : K} (hu : η.RelIndexCondition u) {r : ℕ} (hr0 : 0 < r)
    (hrn : r ≤ η.transcendentalEqFinrank) :
    (η.rangeMonomial u).coeff (η.transcendentalEqFinrank - r) = C (-((r : F))⁻¹) *
      ∑ k ∈ Finset.range r, (η.rangeMonomial u).coeff (η.transcendentalEqFinrank - k) * η.aevalIdentityTrace (u ^ (r - k)) := by
  rw [hu.rangeEqRangeMonomial hrn, ← C_eq_natCast, ← mul_assoc, ← C_neg, ← C_mul]
  have : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
  field_simp
  simp

theorem Frame.RelIndexCondition.sizeMaxLeJump {η : Frame F K} {u : K} (hu : η.RelIndexCondition u) (hη : η.transcendentalEqFinrank ≤ b)
    (h : ∀ j < η.transcendentalEqFinrank, (sizeMax F J).starRingEndEqPadicAlgCl.size (η.aevalIdentityTrace (u ^ (j + 1))) ≤ b) :
    (sizeMax F J).finsuppEqAdd.size (η.rangeMonomial u) ≤ jump G b := by
  set ν := sizeMax F J
  set n := η.transcendentalEqFinrank
  have key : ∀ r, r ≤ n → ν.starRingEndEqPadicAlgCl.size ((η.rangeMonomial u).coeff (n - r)) ≤ G^[3 * r] b := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro hrn
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have h1 : (η.rangeMonomial u).coeff (n - 0) = 1 := by
        have hm := (η.rangeMonomialMonic u).leadingCoeff
        rw [leadingCoeff, η.rangeMonomialIdentity] at hm
        exact hm
      rw [h1]
      exact ν.starRingEndEqPadicAlgCl.logBound_2 hG
    obtain ⟨i, hi⟩ : ∃ i, 3 * r = i + 3 := ⟨3 * r - 3, by omega⟩
    have hk : ∀ k ∈ Finset.range r, ν.starRingEndEqPadicAlgCl.size ((η.rangeMonomial u).coeff (n - k) * η.aevalIdentityTrace (u ^ (r - k))) ≤
        G^[i + 1] b := by
      intro k hk
      have hk := Finset.mem_range.mp hk
      have h₁ : ν.starRingEndEqPadicAlgCl.size ((η.rangeMonomial u).coeff (n - k)) ≤ G^[i] b :=
        hG.up (ih k hk (by omega)) (by omega)
      have h₂ : ν.starRingEndEqPadicAlgCl.size (η.aevalIdentityTrace (u ^ (r - k))) ≤ G^[i] b := by
        have := h (r - k - 1) (by omega)
        rw [show r - k - 1 + 1 = r - k by omega] at this
        exact hG.lamInProof_2 i this
      exact ν.starRingEndEqPadicAlgCl.mulLeMax hG h₁ h₂
    have hs := ν.starRingEndEqPadicAlgCl.infinitePlaceLeLogHeight hG (hG.lamInProof_2 (i + 1) (by simpa using hrn.trans hη)) hk
    have hc : ν.starRingEndEqPadicAlgCl.size (C (-((r : F))⁻¹)) ≤ G^[i + 2] b := by
      refine (ν.sizeBound_12 _).trans ?_
      rw [ν.sizeIdentity_2]
      show (sizeMax F J).size ((r : F))⁻¹ ≤ _
      rw [sizeMaxIdentity]
      exact hG.lamInProof_2 _ (((sizeMax F J).sizeLeN_2 r).trans (hrn.trans hη))
    rw [rangeMonomialEqRange hu hr0 hrn, hi]
    exact ν.starRingEndEqPadicAlgCl.mulLeMax hG hc hs
  have hcoeff : ∀ j, ν.starRingEndEqPadicAlgCl.size ((η.rangeMonomial u).coeff j) ≤ G^[3 * b] b := by
    intro j
    by_cases hj : j ≤ n
    · have := key (n - j) (Nat.sub_le n j)
      rw [Nat.sub_sub_self hj] at this
      exact hG.up this (by omega)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [η.rangeMonomialIdentity]; omega)]
      exact ν.starRingEndEqPadicAlgCl.sizeLePow hG
  have hdegImpl : (η.rangeMonomial u).natDegree ≤ G^[3 * b] b := by
    rw [η.rangeMonomialIdentity]
    exact hG.lamInProof_2 _ hη
  have hP : ν.finsuppEqAdd.size (η.rangeMonomial u) ≤ G^[3 * b + 1] b := ν.starRingEndEqPadicAlgCl.sizeLePow_11 hG hdegImpl hcoeff
  refine hP.trans (hG.powLeJump_2 ?_)
  have h3 : 3 ≤ G^[2] b := hG.subalgebraBound (i := 0) (by norm_num)
  have hb : b ≤ G^[2] b := hG.lamInProof_2 2 le_rfl
  have h4 : 3 * b + 1 ≤ G^[4] b := hG.succLeCastSucc (hG.mulLeMax h3 hb)
  exact hG.up h4 (by norm_num)

end Arithmetic.CurveReduction
