module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CastRingHomSeparableCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial Finset

private lemma sumBound_69 {α : Type*} [DecidableEq α] (s t : Finset α) (g : α → ℝ)
    (hg : ∀ a, 0 ≤ g a) : ∑ a ∈ s ∪ t, g a ≤ ∑ a ∈ s, g a + ∑ a ∈ t, g a := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun a _ => hg a)

private lemma biUnionLeSum_2 {α ι : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) : ∑ a ∈ s.biUnion t, g a ≤ ∑ i ∈ s, ∑ a ∈ t i, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (sumBound_69 _ _ g hg).trans (by linarith)

private lemma blowupMorphism_comp_of_append_length_eq_zero (n : ℕ) (hn : 1 ≤ n) :
    (4 * Real.log ((n + 1 : ℕ) : ℝ) + 3) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤
      (4 * Real.log n + 8) / n - (4 * Real.log ((n + 1 : ℕ) : ℝ) + 8) / ((n + 1 : ℕ) : ℝ) := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ Real.log n := Real.log_nonneg hx
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hb : (n : ℝ) * Real.log ((n : ℝ) + 1) ≤ n * Real.log n + 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < ((n + 1 : ℕ) : ℝ) / n by positivity)
    rw [Real.log_div (by positivity) (by positivity), hcast] at h1
    have h2 : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ n)
    rw [mul_sub, mul_one_div_cancel (by linarith)] at h3
    linarith
  rw [hcast]
  set a := Real.log n
  set b := Real.log ((n : ℝ) + 1)
  set x : ℝ := (n : ℝ)
  have h4 : x * b * (x + 1) ≤ (x * a + 1) * (x + 1) := mul_le_mul_of_nonneg_right hb (by linarith)
  have key : 0 ≤ (4 * a + 8) * (x + 1) ^ 2 - (4 * b + 8) * x * (x + 1) - (4 * b + 3) * x := by
    nlinarith
  rw [← sub_nonneg]
  have hx0 : x ≠ 0 := by positivity
  have hx1 : x + 1 ≠ 0 := by positivity
  have : (4 * a + 8) / x - (4 * b + 8) / (x + 1) - (4 * b + 3) / (x + 1) ^ 2 =
      ((4 * a + 8) * (x + 1) ^ 2 - (4 * b + 8) * x * (x + 1) - (4 * b + 3) * x) / (x * (x + 1) ^ 2) := by
    field_simp
  rw [this]
  exact div_nonneg key (by positivity)

private lemma iocLeLog_3 (z N : ℕ) (hz : 1 ≤ z) :
    ∑ l ∈ Ioc z N, (4 * Real.log l + 3) / (l : ℝ) ^ 2 ≤ (4 * Real.log z + 8) / z := by
  rcases le_or_gt z N with integerInProof_16 | integerInProof_16
  · have addLeMultiplicative : ∀ M, z ≤ M → ∑ l ∈ Ioc z M, (4 * Real.log l + 3) / (l : ℝ) ^ 2 ≤
        (4 * Real.log z + 8) / z - (4 * Real.log M + 8) / M := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hzMImpl ih =>
        rw [sum_Ioc_succ_top hzMImpl]
        have := blowupMorphism_comp_of_append_length_eq_zero M (hz.trans hzMImpl)
        linarith
    have hN : 0 ≤ (4 * Real.log N + 8) / N := by
      have := Real.log_natCast_nonneg N
      positivity
    linarith [addLeMultiplicative N integerInProof_16]
  · rw [Ioc_eq_empty (by omega), sum_empty]
    have := Real.log_natCast_nonneg z
    positivity

open scoped Classical in
private lemma rangeLeLog_17 (f : ℤ[X]) (z X : ℕ) :
    ∑ p ∈ Finset.range (X + 1) with
        ((p : ℕ).Prime ∧ f.eval ((p : ℕ) : ℤ) ≠ 0 ∧
          ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval ((p : ℕ) : ℤ)), Real.log p ≤
      heightOneSpectrumValuation_4 f X * Real.log X +
        ∑ l ∈ Ioc z X with (l.Prime ∧ l ^ 2 ≤ X),
          ∑ x ∈ range (l ^ 2) with ((l ^ 2 : ℕ) : ℤ) ∣ f.eval ((x : ℕ) : ℤ),
            ∑ p ∈ range (X + 1) with
              ((p : ℕ).Prime ∧ ((p : ℕ) : ℤ) ≡ ((x : ℕ) : ℤ) [ZMOD ((l ^ 2 : ℕ) : ℤ)]), Real.log p := by
  set B := {m ∈ Icc 1 X | EvalPrimeCondition f m} with hB
  set L := {l ∈ Ioc z X | l.Prime ∧ l ^ 2 ≤ X} with hL
  set R : ℕ → Finset ℕ := fun l => {x ∈ range (l ^ 2) | ((l ^ 2 : ℕ) : ℤ) ∣ f.eval ((x : ℕ) : ℤ)} with hR
  set P : ℕ → ℕ → Finset ℕ := fun l x => {p ∈ range (X + 1) |
    (p : ℕ).Prime ∧ ((p : ℕ) : ℤ) ≡ ((x : ℕ) : ℤ) [ZMOD ((l ^ 2 : ℕ) : ℤ)]} with hP
  have differentiableOnEqExp : ∀ p : ℕ, 0 ≤ Real.log p := fun p => Real.log_natCast_nonneg p
  have hsub : {p ∈ range (X + 1) | (p : ℕ).Prime ∧ f.eval ((p : ℕ) : ℤ) ≠ 0 ∧
      ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval ((p : ℕ) : ℤ)} ⊆
      B ∪ L.biUnion (fun l => (R l).biUnion (P l)) := by
    intro p hp
    simp only [mem_filter, mem_range] at hp
    obtain ⟨hpX, hp, hNeInProof, l, hl, hzlImpl, hdvd⟩ := hp
    rcases lt_or_ge p (l ^ 2) with hplImpl | hplImpl
    · apply mem_union_left
      simp only [hB, mem_filter, mem_Icc]
      exact ⟨⟨hp.one_lt.le, by omega⟩, hNeInProof, l, hl, hplImpl, hdvd⟩
    · apply mem_union_right
      have hl2Impl : 0 < l ^ 2 := pow_pos hl.pos 2
      have hmodImpl : ((p % l ^ 2 : ℕ) : ℤ) ≡ (p : ℤ) [ZMOD ((l ^ 2 : ℕ) : ℤ)] := by
        rw [Int.natCast_mod]
        exact Int.mod_modEq _ _
      simp only [mem_biUnion]
      refine ⟨l, ?_, p % l ^ 2, ?_, ?_⟩
      · simp only [hL, mem_filter, mem_Ioc]
        have : l ≤ l ^ 2 := Nat.le_self_pow (by norm_num) l
        exact ⟨⟨hzlImpl, by omega⟩, hl, by omega⟩
      · simp only [hR, mem_filter, mem_range]
        refine ⟨Nat.mod_lt _ hl2Impl, ?_⟩
        have h2 := hmodImpl.dvd.trans (sub_dvd_eval_sub (p : ℤ) ((p % l ^ 2 : ℕ) : ℤ) f)
        have h3 : ((l ^ 2 : ℕ) : ℤ) ∣ f.eval (p : ℤ) := by push_cast; exact hdvd
        simpa using dvd_sub h3 h2
      · simp only [hP, mem_filter, mem_range]
        exact ⟨by omega, hp, hmodImpl.symm⟩
  calc _ ≤ ∑ p ∈ B ∪ L.biUnion (fun l => (R l).biUnion (P l)), Real.log p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => differentiableOnEqExp p)
    _ ≤ ∑ p ∈ B, Real.log p + ∑ p ∈ L.biUnion (fun l => (R l).biUnion (P l)), Real.log p :=
        sumBound_69 _ _ _ differentiableOnEqExp
    _ ≤ heightOneSpectrumValuation_4 f X * Real.log X + ∑ l ∈ L, ∑ x ∈ R l, ∑ p ∈ P l x, Real.log p := by
        gcongr ?_ + ?_
        · have h := sum_le_card_nsmul B (fun p : ℕ => Real.log p) (Real.log X) (by
            intro p hp
            simp only [hB, mem_filter, mem_Icc] at hp
            exact Real.log_le_log (by exact_mod_cast hp.1.1) (by exact_mod_cast hp.1.2))
          rw [nsmul_eq_mul] at h
          exact h
        · exact (biUnionLeSum_2 _ _ _ differentiableOnEqExp).trans
            (sum_le_sum fun l _ => biUnionLeSum_2 _ _ _ differentiableOnEqExp)

private lemma rangeLeLog_13 (hU : RangePrimeCondition) (f : ℤ[X]) (A l X : ℕ) (hl : l.Prime) (hSumNeZero : l ^ 2 ≤ X)
    (hA : rootCountMod f (l ^ 2) ≤ A) :
    ∑ x ∈ range (l ^ 2) with ((l ^ 2 : ℕ) : ℤ) ∣ f.eval ((x : ℕ) : ℤ),
      ∑ p ∈ range (X + 1) with
        ((p : ℕ).Prime ∧ ((p : ℕ) : ℤ) ≡ ((x : ℕ) : ℤ) [ZMOD ((l ^ 2 : ℕ) : ℤ)]), Real.log p ≤
      (A : ℝ) * (2 * X) * ((4 * Real.log l + 3) / (l : ℝ) ^ 2) := by
  have hAlgebraMapNeZero : (0 : ℝ) < (l : ℝ) ^ 2 := by have := hl.pos; positivity
  have hPowIdentity_391 : (l : ℝ) ^ 2 ≤ X := by exact_mod_cast hSumNeZero
  have differentiableOnEqExp : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have e : 2 * Real.log ((l ^ 2 : ℕ) : ℝ) + 3 = 4 * Real.log l + 3 := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have hq : ((l ^ 2 : ℕ) : ℝ) = (l : ℝ) ^ 2 := by push_cast; ring
  have h1 : 1 ≤ (X : ℝ) / (l : ℝ) ^ 2 := by rw [le_div_iff₀ hAlgebraMapNeZero]; linarith
  have hV0 : 0 ≤ ((X : ℝ) / ((l ^ 2 : ℕ) : ℝ) + 1) * (2 * Real.log ((l ^ 2 : ℕ) : ℝ) + 3) := by
    rw [e, hq]
    have : (0 : ℝ) ≤ 4 * Real.log l + 3 := by linarith
    have : (0 : ℝ) ≤ (X : ℝ) / (l : ℝ) ^ 2 + 1 := by linarith
    positivity
  have hV : ((X : ℝ) / ((l ^ 2 : ℕ) : ℝ) + 1) * (2 * Real.log ((l ^ 2 : ℕ) : ℝ) + 3) ≤
      2 * X * ((4 * Real.log l + 3) / (l : ℝ) ^ 2) := by
    rw [e, hq]
    calc ((X : ℝ) / (l : ℝ) ^ 2 + 1) * (4 * Real.log l + 3) ≤
          (2 * ((X : ℝ) / (l : ℝ) ^ 2)) * (4 * Real.log l + 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = _ := by ring
  have hq1Impl : 1 ≤ l ^ 2 := Nat.one_le_pow _ _ hl.pos
  calc _ ≤ ∑ x ∈ range (l ^ 2) with ((l ^ 2 : ℕ) : ℤ) ∣ f.eval ((x : ℕ) : ℤ),
          ((X : ℝ) / ((l ^ 2 : ℕ) : ℝ) + 1) * (2 * Real.log ((l ^ 2 : ℕ) : ℝ) + 3) :=
        sum_le_sum fun x _ => hU (l ^ 2) (x : ℤ) X hq1Impl
    _ = (rootCountMod f (l ^ 2) : ℝ) *
          (((X : ℝ) / ((l ^ 2 : ℕ) : ℝ) + 1) * (2 * Real.log ((l ^ 2 : ℕ) : ℝ) + 3)) := by
        rw [sum_const, nsmul_eq_mul]
        rfl
    _ ≤ (A : ℝ) * (2 * X * ((4 * Real.log l + 3) / (l : ℝ) ^ 2)) :=
        mul_le_mul (by exact_mod_cast hA) hV hV0 (Nat.cast_nonneg A)
    _ = _ := by ring

theorem natDegreeInProof_12 (hU : RangePrimeCondition) (hR : CastRingHomSeparableCondition_12) : CastRingHomSeparableCondition_20 := by
  intro f η hsep hdegImpl hη hAlgebraMapEqMapPow_2 hUnivGtGood
  obtain ⟨Cb, sizesInProof_6⟩ := hUnivGtGood
  obtain ⟨C₀, hC₀⟩ := hR f 2 hsep hdegImpl (by norm_num)
  set A : ℕ := C₀ * f.natDegree with hA
  refine ⟨3, 24 * A, fun z hz => ⟨2 * Cb / η, fun X => ?_⟩⟩
  have hz1Impl : 1 ≤ z := by omega
  have hLogLeR_2 : (3 : ℝ) ≤ z := by exact_mod_cast hz
  have hContDiffAtIdentity_5 : 1 ≤ Real.log z := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hLogEqLogLeLog : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  have hValueNonneg_21 : η ≠ 0 := hη.ne'
  have hRangeIdentity_22 : (heightOneSpectrumValuation_4 f X : ℝ) * Real.log X ≤ 2 * Cb / η * (X : ℝ) ^ (1 - η / 2) := by
    have h0 : 0 ≤ Cb * (X : ℝ) ^ (1 - η) := (Nat.cast_nonneg _).trans (sizesInProof_6 X)
    have h1 := Real.log_le_rpow_div hX (show 0 < η / 2 by linarith)
    have hNeInProof : 1 - η + η / 2 ≠ 0 := (by linarith : (0 : ℝ) < 1 - η + η / 2).ne'
    calc (heightOneSpectrumValuation_4 f X : ℝ) * Real.log X ≤ Cb * (X : ℝ) ^ (1 - η) * ((X : ℝ) ^ (η / 2) / (η / 2)) :=
          mul_le_mul (sizesInProof_6 X) h1 hLogEqLogLeLog h0
      _ = 2 * Cb / η * ((X : ℝ) ^ (1 - η) * (X : ℝ) ^ (η / 2)) := by field_simp
      _ = 2 * Cb / η * (X : ℝ) ^ (1 - η / 2) := by
          rw [← Real.rpow_add' hX hNeInProof, show 1 - η + η / 2 = 1 - η / 2 by ring]
  have oneLeExpExp : ∀ l : ℕ, l.Prime → rootCountMod f (l ^ 2) ≤ A := by
    intro l hl
    have := hC₀ l hl.prime.squarefree
    rwa [hl.primeFactors, card_singleton, pow_one] at this
  have hg : ∀ l : ℕ, 0 ≤ (4 * Real.log l + 3) / (l : ℝ) ^ 2 := fun l => by
    have := Real.log_natCast_nonneg l
    positivity
  have hc : (0 : ℝ) ≤ (A : ℝ) * (2 * X) := by positivity
  calc _ ≤ _ := rangeLeLog_17 f z X
    _ ≤ 2 * Cb / η * (X : ℝ) ^ (1 - η / 2) + ∑ l ∈ Ioc z X with (l.Prime ∧ l ^ 2 ≤ X),
          (A : ℝ) * (2 * X) * ((4 * Real.log l + 3) / (l : ℝ) ^ 2) := by
        gcongr with l hl
        rw [mem_filter] at hl
        exact rangeLeLog_13 hU f A l X hl.2.1 hl.2.2 (oneLeExpExp l hl.2.1)
    _ ≤ 2 * Cb / η * (X : ℝ) ^ (1 - η / 2) + (A : ℝ) * (2 * X) * ((4 * Real.log z + 8) / z) := by
        gcongr
        rw [← mul_sum]
        gcongr
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun l _ _ => hg l)).trans
          (iocLeLog_3 z X hz1Impl)
    _ ≤ 2 * Cb / η * (X : ℝ) ^ (1 - η / 2) + (A : ℝ) * (2 * X) * (12 * Real.log z / z) := by
        gcongr
        linarith
    _ = _ := by ring

end Arithmetic.PolynomialAbcCorollaries
