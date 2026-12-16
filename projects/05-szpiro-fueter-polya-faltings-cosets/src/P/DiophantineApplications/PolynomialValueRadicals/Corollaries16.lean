module
public import P.DiophantineApplications.PolynomialValueRadicals.CastRingHomSeparableCondition2
public import P.DiophantineApplications.PolynomialValueRadicals.CorollariesCondition4

@[expose] public section

namespace Corollaries

open Real Polynomial AbcStatement NumberField

private lemma naturalRadicalLeY {m : ℕ} (hm : 0 < m) : naturalRadical m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma naturalRadicalLeNatAbs_2 {b F : ℤ} (h : b * F ≠ 0) :
    (naturalRadical (b * F).natAbs : ℝ) ≤ |(b : ℝ)| * |(F : ℝ)| := by
  have h1 : naturalRadical (b * F).natAbs ≤ (b * F).natAbs := naturalRadicalLeY (Int.natAbs_pos.2 h)
  have h2 : ((b * F).natAbs : ℝ) = |(b : ℝ)| * |(F : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul]
  rw [← h2]
  exact_mod_cast h1

def CastRingHomSeparableCondition_58 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n j : ℕ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = n →
    ∀ rangeInProof_4 : ℕ, 2 ≤ rangeInProof_4 → (∀ i, |f.coeff i| ≤ (rangeInProof_4 : ℤ)) → ∀ a b : ℤ, IsCoprime a b →
      rangeNatDegree f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) ≤
          (rangeInProof_4 : ℝ) ^ A n j * |(rangeNatDegree f a b : ℝ)|

def corollariesInProof_89 (M : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ := M n j

theorem rangeHcoef {M : ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_8 M) :
    CastRingHomSeparableCondition_58 (corollariesInProof_89 M) := by
  intro n j f hsep hdegImpl rangeInProof_4 hRankLtAleph0IffIdentity hcoefImpl a b hab hF
  subst hdegImpl
  have hRangeIdentity_47 : (2 : ℝ) ≤ rangeInProof_4 := by exact_mod_cast hRankLtAleph0IffIdentity
  have hRangeIdentity_27 : (1 : ℝ) ≤ (rangeInProof_4 : ℝ) ^ corollariesInProof_89 M f.natDegree j :=
    one_le_pow₀ (by linarith)
  have hRangeIdentity_29 : 1 ≤ |(rangeNatDegree f a b : ℝ)| := by
    have : (1 : ℤ) ≤ |rangeNatDegree f a b| := Int.one_le_abs hF
    exact_mod_cast this
  by_cases hb : b = 0
  · subst hb
    have ha : IsUnit a := isCoprime_zero_right.1 hab
    have ha1Impl : |(a : ℝ)| = 1 := by
      rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp
    rw [ha1Impl, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.one_rpow]
    exact one_le_mul_of_one_le_of_one_le hRangeIdentity_27 hRangeIdentity_29
  · set H := max |(a : ℝ)| |(b : ℝ)| with hH
    have hbF : b * rangeNatDegree f a b ≠ 0 := mul_ne_zero hb hF
    have h1 := h f hsep rangeInProof_4 j hRankLtAleph0IffIdentity hcoefImpl a b hab hbF
    have hb1 : 1 ≤ |(b : ℝ)| := by
      have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
      exact_mod_cast this
    have hBDvdH : |(b : ℝ)| ≤ H := le_max_right _ _
    have hH0 : 0 < H := by linarith
    have hradImpl := naturalRadicalLeNatAbs_2 hbF
    have h2 : H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
        (rangeInProof_4 : ℝ) ^ corollariesInProof_89 M f.natDegree j * |(rangeNatDegree f a b : ℝ)| * H := by
      calc H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1))
          ≤ (rangeInProof_4 : ℝ) ^ M f.natDegree j * (naturalRadical (b * rangeNatDegree f a b).natAbs : ℝ) := h1
        _ ≤ (rangeInProof_4 : ℝ) ^ M f.natDegree j * (|(b : ℝ)| * |(rangeNatDegree f a b : ℝ)|) := by
          gcongr
        _ ≤ (rangeInProof_4 : ℝ) ^ M f.natDegree j * (H * |(rangeNatDegree f a b : ℝ)|) := by
          gcongr
        _ = (rangeInProof_4 : ℝ) ^ corollariesInProof_89 M f.natDegree j * |(rangeNatDegree f a b : ℝ)| * H := by
          rw [corollariesInProof_89]; ring
    have h3 : H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) =
        H ^ ((f.natDegree : ℝ) - 2 - 1 / ((j : ℝ) + 1)) * H := by
      rw [show (f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1) =
          ((f.natDegree : ℝ) - 2 - 1 / ((j : ℝ) + 1)) + 1 by ring, Real.rpow_add hH0, Real.rpow_one]
    rw [h3] at h2
    exact le_of_mul_le_mul_right h2 hH0

theorem computableInProof_122 {M : ℕ → ℕ → ℕ} (hM : Computable₂ M) :
    Computable₂ (corollariesInProof_89 M) := by
  exact hM

theorem hMMLe {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n) (n j : ℕ) :
    corollariesInProof_89 M n j ≤ corollariesInProof_89 M' n j := by
  exact hMM' n j

theorem existsNatOneDivLtRange {A : ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_58 A) :
    CastRingHomSeparableCondition_57 := by
  intro n ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  refine ⟨2 * (A n j : ℝ), ?_⟩
  intro f hsep hdegImpl rangeInProof_4 hRankLtAleph0IffIdentity hcoefImpl a b hab hF
  set N : ℕ := ⌈rangeInProof_4⌉₊ with hN
  have hRangeEqLeCeil : rangeInProof_4 ≤ N := Nat.le_ceil rangeInProof_4
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := le_trans hRankLtAleph0IffIdentity hRangeEqLeCeil
    exact_mod_cast this
  have hCoeffEqBy_7 : ∀ i, |f.coeff i| ≤ (N : ℤ) := by
    intro i
    have : |(f.coeff i : ℝ)| ≤ (N : ℝ) := le_trans (hcoefImpl i) hRangeEqLeCeil
    exact_mod_cast this
  have h1 := h n j f hsep hdegImpl N hN2 hCoeffEqBy_7 a b hab hF
  have expInProof_149 : 1 ≤ max |(a : ℝ)| |(b : ℝ)| := by
    by_cases hb : b = 0
    · subst hb
      have ha : IsUnit a := isCoprime_zero_right.1 hab
      have ha1Impl : |(a : ℝ)| = 1 := by
        rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp
      rw [ha1Impl]
      exact le_max_left _ _
    · have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
      have : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast this
      exact le_trans this (le_max_right _ _)
  have hexpImpl : (n : ℝ) - 2 - ε ≤ (n : ℝ) - 2 - 1 / ((j : ℝ) + 1) := by
    have : 1 / ((j : ℝ) + 1) < ε := hj
    linarith
  have hNle : (N : ℝ) ≤ rangeInProof_4 ^ (2 : ℝ) := by
    have hlt : (N : ℝ) < rangeInProof_4 + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [Real.rpow_two]
    nlinarith
  have hExpEqBy_7 : (N : ℝ) ^ A n j ≤ rangeInProof_4 ^ (2 * (A n j : ℝ)) := by
    rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hNle _
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε)
      ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le expInProof_149 hexpImpl
    _ ≤ (N : ℝ) ^ A n j * |(rangeNatDegree f a b : ℝ)| := h1
    _ ≤ rangeInProof_4 ^ (2 * (A n j : ℝ)) * |(rangeNatDegree f a b : ℝ)| := by
      gcongr

end Corollaries
