module
public import P.GaloisPrimeEstimates.DepthMeasures.ENNRealLeValuationBound
public import P.GaloisPrimeEstimates.DepthMeasures.Depth

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.DepTauCardDepData

open ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory MeasureTheory Set
open scoped ENNReal

def rangeFilter_7 (B₁ : ℕ) (c μ : ℝ) : ℕ := ((Finset.range (memIcc B₁)).filter fun i => c < iccLog_2 B₁ μ i).card

def existsLogCard (B₁ : ℕ) (c μ : ℝ) : ℕ := max 1 (rangeFilter_7 B₁ c μ)

theorem cStrictBound {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (h : i < rangeFilter_7 B₁ c μ) :
    c < iccLog_2 B₁ μ i := by
  by_contra hle
  push_neg at hle
  have hsub : (Finset.range (memIcc B₁)).filter (fun j => c < iccLog_2 B₁ μ j) ⊆
      Finset.range i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range]
    by_contra hji
    push_neg at hji
    exact absurd (lt_of_lt_of_le hj.2 (antitoneIccLog_2 B₁ μ hji)) (not_lt.mpr hle)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have hcountImpl : rangeFilter_7 B₁ c μ ≤ i := hcard
  omega

theorem iLtRangeFilter {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (hi : i < memIcc B₁)
    (h : c < iccLog_2 B₁ μ i) : i < rangeFilter_7 B₁ c μ := by
  have hsub : Finset.range (i + 1) ⊆
      (Finset.range (memIcc B₁)).filter (fun j => c < iccLog_2 B₁ μ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, lt_of_lt_of_le h (antitoneIccLog_2 B₁ μ (by omega))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have hcountImpl : i + 1 ≤ rangeFilter_7 B₁ c μ := hcard
  omega

theorem cBound_39 {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) {j : ℕ}
    (hj : rangeFilter_7 B₁ c μ ≤ j) : iccLog_2 B₁ μ j ≤ c := by
  by_contra hlt
  push_neg at hlt
  rcases lt_or_ge j (memIcc B₁) with hjm | hjm
  · have hcountImpl := iLtRangeFilter hjm hlt
    omega
  · have h4 : 4 ≤ memIcc B₁ := by unfold memIcc; omega
    have hJNeR : (memIcc B₁ : ℝ) / 8 + 2 ≤ j := by
      have a : (4 : ℝ) ≤ memIcc B₁ := by exact_mod_cast h4
      have b : (memIcc B₁ : ℝ) ≤ j := by exact_mod_cast hjm
      linarith
    rw [iccLogEqZero_2 hμ                  hJNeR] at hlt
    linarith

theorem unfoldLt (B₁ : ℕ) : (0 : ℝ) < memIcc B₁ := by
  have h : 0 < memIcc B₁ := by unfold memIcc; omega
  exact_mod_cast h

theorem rangeFilterLeDepth {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * rangeFilter_7 B₁ c μ ≤ depth (memIcc B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (memIcc B₁) c μ := ENNReal.toReal_nonneg
  rcases le_or_gt (rangeFilter_7 B₁ c μ) 6 with hk | hk
  · have h6Impl : (rangeFilter_7 B₁ c μ : ℝ) ≤ 6 := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left h6Impl hμ.le
    linarith
  · have hRangeFilterIdentity : 6 ≤ rangeFilter_7 B₁ c μ - 1 := by omega
    have hW : c < iccLog_2 B₁ μ (rangeFilter_7 B₁ c     μ - 1) := cStrictBound (by omega)
    have hWpos : 0 < iccLog_2 B₁ μ (rangeFilter_7 B₁  c μ - 1) := lt_of_le_of_lt hc hW
    have h1 : ENNReal.ofReal c < ENNReal.ofReal  (iccLog_2 B₁ μ (rangeFilter_7 B₁ c μ - 1)) :=
      (ENNReal.ofReal_lt_ofReal_iff hWpos).2 hW
    have h2 := eNNRealLeValuationBound hB₁ hμ hRangeFilterIdentity
    have hcast : ((rangeFilter_7 B₁ c μ - 1 : ℕ) :     ℝ) = (rangeFilter_7 B₁ c μ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have h6Impl : (6 : ℝ) ≤ ((rangeFilter_7 B₁ c μ - 1 : ℕ) : ℝ) := by exact_mod_cast hRangeFilterIdentity
    have hvImpl : 0 < (((rangeFilter_7 B₁ c μ - 1 : ℕ) : ℝ) - 5) * μ := mul_pos (by linarith) hμ
    have h3 := vLeDepth (unfoldLt                  B₁) hvImpl (lt_of_lt_of_le h1 h2)
    rw [hcast] at h3
    linarith

theorem depthLeMul {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    depth (memIcc B₁) c μ ≤ μ * existsLogCard B₁ c μ := by
  have hL : 1 ≤ existsLogCard B₁ c μ := le_max_left _ _
  have hW : iccLog_2 B₁ μ (existsLogCard B₁ c μ) ≤ c := cBound_39 hc hμ (le_max_right _ _)
  by_contra hlt
  push_neg at hlt
  have hL' : (1 : ℝ) ≤ existsLogCard B₁ c μ := by exact_mod_cast hL
  have hvImpl : 0 < (existsLogCard B₁ c μ : ℝ) * μ := mul_pos (by linarith) hμ
  have h1 := eNNRealLtValuationBound (unfoldLt B₁) hvImpl (by linarith)
  have h2 := valuationBoundLeENNReal_2 hB₁ hμ hL
  have h3 : ENNReal.ofReal (iccLog_2 B₁ μ (existsLogCard B₁ c μ)) ≤ ENNReal.ofReal c :=
    ENNReal.ofReal_le_ofReal hW
  exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans h3))

theorem mulLeDepth {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * existsLogCard B₁ c μ ≤ depth (memIcc B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (memIcc B₁) c μ := ENNReal.toReal_nonneg
  rcases Nat.eq_zero_or_pos (rangeFilter_7 B₁ c μ) with h0 | hpos
  · have hl : existsLogCard B₁ c μ = 1 := by simp [existsLogCard, h0]
    rw [hl]
    push_cast
    linarith
  · have hl : existsLogCard B₁ c μ = rangeFilter_7 B₁ c μ := by
      unfold existsLogCard
      exact max_eq_right hpos
    rw [hl]
    exact rangeFilterLeDepth hB₁ hc hμ

theorem antitoneGt_2 (B₁ : ℕ) (c : ℝ) : Antitone fun μ : ℝ => existsLogCard B₁ c μ := by
  intro μ μ' h
  show max 1 (rangeFilter_7 B₁ c μ') ≤ max 1 (rangeFilter_7 B₁ c μ)
  apply max_le_max le_rfl
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_lt_of_le hi.2 (antitoneGtIccLog B₁ i h)⟩

theorem oneIdentity_106 {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : (memIcc B₁ : ℝ) / 3 ≤ μ) :
    existsLogCard B₁ c μ = 1 := by
  have h0 : rangeFilter_7 B₁ c μ = 0 := by
    unfold rangeFilter_7
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [iccLogEqZero_3 hμ i]
    exact not_lt.mpr hc
  simp [existsLogCard, h0]

theorem factorialBound_2 {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    (existsLogCard B₁ c μ : ℝ) ≤ (memIcc B₁ : ℝ) / 8 + 3 := by
  have hsub : (Finset.range (memIcc B₁)).filter (fun i => c < iccLog_2 B₁ μ i) ⊆
      Finset.range ((B₁ + 6) / 2) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    have hRealEqTrue : (i : ℝ) < (memIcc B₁ : ℝ) / 8 + 2 := by
      by_contra hgeImpl
      push_neg at hgeImpl
      have h0 := iccLogEqZero_2 hμ hgeImpl
      rw [h0] at hi
      linarith [hi.2]
    have hw : (memIcc B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by unfold memIcc; push_cast; ring
    rw [hw] at hRealEqTrue
    have h2 : (2 * (i : ℝ)) < (B₁ : ℝ) + 5 := by linarith
    have h2' : 2 * i < B₁ + 5 := by exact_mod_cast h2
    omega
  have hcnt : rangeFilter_7 B₁ c μ ≤ (B₁ + 6) / 2 := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    exact hcard
  have hlev : existsLogCard B₁ c μ ≤ (B₁ + 6) / 2 := by
    unfold existsLogCard
    exact max_le (by omega) hcnt
  have h1 : (((B₁ + 6) / 2 : ℕ) : ℝ) ≤ ((B₁ + 6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := Nat.cast_div_le
  have h2 : (existsLogCard B₁ c μ : ℝ) ≤ (((B₁ + 6) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hlev
  have hw : (memIcc B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by unfold memIcc; push_cast; ring
  rw [hw]
  have h1Impl : ((B₁ + 6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = ((B₁ : ℝ) + 6) / 2 := by push_cast; ring
  linarith

end ZeroFreeHalfPlane.DepTauCardDepData
