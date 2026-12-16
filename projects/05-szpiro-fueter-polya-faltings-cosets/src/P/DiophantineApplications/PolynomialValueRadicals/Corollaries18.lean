module
public import P.DiophantineApplications.PolynomialValueRadicals.Corollaries16
public import P.DiophantineApplications.PolynomialValueRadicals.CorollariesCondition3

@[expose] public section

namespace Corollaries

open Real Polynomial AbcStatement NumberField

def CastRingHomSeparableCondition_64 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n j : ℕ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable → f.natDegree ≤ n →
    n ≤ f.natDegree + 1 → ∀ rangeInProof_4 : ℕ, 2 ≤ rangeInProof_4 → (∀ i, |f.coeff i| ≤ (rangeInProof_4 : ℤ)) →
      ∀ a b : ℤ, IsCoprime a b → rangeCoeff n f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) ≤
          (rangeInProof_4 : ℝ) ^ A n j * |((rangeCoeff n f a b : ℤ) : ℝ)|

def corollariesInProof_150 (M : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ :=
  corollariesInProof_89 M n j + M (n - 1) j

private lemma naturalRadicalBound_8 {F : ℤ} (h : F ≠ 0) : (naturalRadical F.natAbs : ℝ) ≤ |(F : ℝ)| := by
  have h1 : naturalRadical F.natAbs ≤ F.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 h) (Nat.prod_primeFactors_dvd _)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h1

private lemma rangeCoeffIdentity_17 (f : ℤ[X]) (a b : ℤ) :
    rangeCoeff f.natDegree f a b = rangeNatDegree f a b := rfl

private lemma rangeCoeffEqMul (f : ℤ[X]) (a b : ℤ) :
    rangeCoeff (f.natDegree + 1) f a b = b * rangeNatDegree f a b := by
  rw [rangeCoeff, rangeNatDegree, Finset.sum_range_succ _ (f.natDegree + 1),
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), Finset.mul_sum]
  simp only [zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.sub_add_comm hi', pow_succ]
  ring

theorem rangeHcoef_2 {M : ℕ → ℕ → ℕ} (h : CastRingHomSeparableCondition_8 M) :
    CastRingHomSeparableCondition_64 (corollariesInProof_150 M) := by
  intro n j f hsep h1 h2 rangeInProof_4 hRankLtAleph0IffIdentity hcoefImpl a b hab hF
  have hRangeIdentity_27 : (1 : ℝ) ≤ rangeInProof_4 := by exact_mod_cast (by omega : 1 ≤ rangeInProof_4)
  rcases (by omega : n = f.natDegree ∨ n = f.natDegree + 1) with hn | hn
  · subst hn
    rw [rangeCoeffIdentity_17] at hF ⊢
    have hT := rangeHcoef h f.natDegree j f hsep rfl rangeInProof_4 hRankLtAleph0IffIdentity hcoefImpl
      a b hab hF
    refine hT.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact pow_le_pow_right₀ hRangeIdentity_27 (Nat.le_add_right _ _)
  · subst hn
    rw [rangeCoeffEqMul] at hF ⊢
    have hR := h f hsep rangeInProof_4 j hRankLtAleph0IffIdentity hcoefImpl a b hab hF
    have hexpImpl : ((f.natDegree : ℕ) : ℝ) - 1 - 1 / ((j : ℝ) + 1) =
        ((f.natDegree + 1 : ℕ) : ℝ) - 2 - 1 / ((j : ℝ) + 1) := by
      push_cast; ring
    rw [hexpImpl] at hR
    refine hR.trans (mul_le_mul ?_ (naturalRadicalBound_8 hF) (Nat.cast_nonneg _)
      (pow_nonneg (by positivity) _))
    refine pow_le_pow_right₀ hRangeIdentity_27 ?_
    simp only [corollariesInProof_150, Nat.add_sub_cancel]
    exact Nat.le_add_left _ _

theorem computableInProof_125 {M : ℕ → ℕ → ℕ} (hM : Computable₂ M) :
    Computable₂ (corollariesInProof_150 M) := by
  have hsub : Computable₂ fun n _ : ℕ => n - 1 :=
    (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).to_comp
  have hpred : Computable₂ fun n j : ℕ => M (n - 1) j := hM.comp₂ hsub Computable.snd
  exact (Primrec.nat_add.to_comp : Computable₂ (· + · : ℕ → ℕ → ℕ)).comp₂ hM hpred

theorem addLeAddHMMLe {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n)
    (n j : ℕ) : corollariesInProof_150 M n j ≤ corollariesInProof_150 M' n j :=
  Nat.add_le_add (hMM' n j) (hMM' (n - 1) j)

theorem rangeHcoef_5 {A : ℕ → ℕ → ℕ}
    (h : CastRingHomSeparableCondition_64 A) : CastRingHomSeparableCondition_63 := by
  intro n ε hε
  set j := ⌈1 / ε⌉₊ with hj
  refine ⟨2 * (A n j : ℝ), ?_⟩
  intro f hsep h1 h2 rangeInProof_4 hRankLtAleph0IffIdentity hcoefImpl a b hab hF
  set H := ⌈rangeInProof_4⌉₊ with hH
  have hRangeEqLeCeil_2 : rangeInProof_4 ≤ H := Nat.le_ceil rangeInProof_4
  have hH2 : 2 ≤ H := by exact_mod_cast (show (2 : ℝ) ≤ H by linarith)
  have hCoeffEqBy_31 : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    have : ((|f.coeff i| : ℤ) : ℝ) ≤ ((H : ℤ) : ℝ) := by
      push_cast; exact (hcoefImpl i).trans hRangeEqLeCeil_2
    exact_mod_cast this
  have hW := h n j f hsep h1 h2 H hH2 hCoeffEqBy_31 a b hab hF
  have hmax : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
    by_cases ha : a = 0
    · subst ha
      have hb : IsUnit b := isCoprime_zero_left.1 hab
      rcases Int.isUnit_iff.1 hb with rfl | rfl <;> simp
    · exact le_max_of_le_left (by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha)
  have hje : 1 / ((j : ℝ) + 1) ≤ ε := by
    have hcj : 1 / ε ≤ j := Nat.le_ceil _
    rw [div_le_iff₀ hε] at hcj
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpowle : (H : ℝ) ^ A n j ≤ rangeInProof_4 ^ (2 * (A n j : ℝ)) := by
    have expInProof_149 : (H : ℝ) ≤ rangeInProof_4 ^ 2 := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ rangeInProof_4)
      nlinarith
    rw [Real.rpow_mul (by linarith), Real.rpow_two, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) expInProof_149 _
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε)
      ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hmax (by linarith)
    _ ≤ (H : ℝ) ^ A n j * |((rangeCoeff n f a b : ℤ) : ℝ)| := hW
    _ ≤ rangeInProof_4 ^ (2 * (A n j : ℝ)) * |((rangeCoeff n f a b : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_right hpowle (abs_nonneg _)

end Corollaries
