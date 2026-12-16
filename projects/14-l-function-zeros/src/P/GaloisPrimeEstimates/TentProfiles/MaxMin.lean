module
public import P.GaloisPrimeEstimates.TentProfiles.PairIdentityMax
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import P.GaloisPrimeEstimates.TentProfiles.GramEqDet

@[expose] public section

open MeasureTheory
noncomputable section
namespace ZeroFreeHalfPlane.FilterPrimesPrimesCondition

def mvPolynomialInProof_4 (t lam μ : ℝ) : ℝ := 2 * min 1 (μ / t) - 2 * μ / lam - 1

def detEqFromCols (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : ℝ := if i < j ∧ μ ∈ Set.Ioo lo hi then 1 else 0

def maxMin_7 (j : ℕ) (de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL : ℝ) (i : ℕ) (μ : ℝ) : ℝ :=
  max (min (4 * (MaxLeMaxAntitoneTheory.pairIdentity_3 (mvPolynomialInProof_4 logInProof_18 logInProof_23 μ) e ((4 * j + 2) ^ 3) i - MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j)) 1 +
      min (20 / de * MaxLeMaxAntitoneTheory.pairIdentity_3 (mvPolynomialInProof_4 nInProof_4 hUBound μ) e ((4 * j + 2) ^ 3) i) 1 +
      min (20 / de * MaxLeMaxAntitoneTheory.pairIdentity_3 (mvPolynomialInProof_4 hEvalEqBy lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0

theorem mvPolynomialLeOne_51 {t lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 ≤ μ) : mvPolynomialInProof_4 t lam μ ≤ 1 := by
  unfold mvPolynomialInProof_4
  have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) hlam.le
  linarith

theorem measurableMvPolynomial (t lam : ℝ) : Measurable (mvPolynomialInProof_4 t lam) := by
  unfold mvPolynomialInProof_4
  exact (((measurable_const.min (measurable_id.div_const t)).const_mul 2).sub
    ((measurable_id.const_mul 2).div_const lam)).sub measurable_const

theorem mvPolynomialBound_53 {t lam μ : ℝ} (ht : 0 < t) (htlImpl : t ≤ lam) (hμ : μ ≤ 0) : mvPolynomialInProof_4 t lam μ ≤ -1 := by
  unfold mvPolynomialInProof_4
  have hlam : 0 < lam := ht.trans_le htlImpl
  have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
  have h2 : μ / t ≤ μ / lam := by
    rw [div_le_div_iff₀ ht hlam]
    nlinarith
  have h3 : 2 * μ / lam = 2 * (μ / lam) := by ring
  linarith

theorem mvPolynomialLeOne_66 {t lam : ℝ} (ht : 0 < t) (htlImpl : t ≤ lam) (μ : ℝ) : mvPolynomialInProof_4 t lam μ ≤ 1 := by
  rcases le_total 0 μ with hμ | hμ
  · exact mvPolynomialLeOne_51 (ht.trans_le htlImpl) hμ
  · linarith [mvPolynomialBound_53 ht htlImpl hμ]

theorem mulLeMvPolynomial {lo hi t lam : ℝ} {N : ℕ} (hN : 0 < N) (hlo : 0 < lo) (ht : 0 < t) (hTLeLo : t ≤ lo)
    (hlam : 8 * N * hi ≤ lam) {μ : ℝ} (hμ : μ ∈ Set.Icc lo hi) : 1 - 1 / (4 * N) ≤ mvPolynomialInProof_4 t lam μ := by
  obtain ⟨hμ1, coeffFinsupp_4⟩ := hμ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hhi : 0 < hi := by linarith
  have hLamNonneg_2 : 0 < lam := by nlinarith
  have hminImpl : min 1 (μ / t) = 1 := by
    apply min_eq_left
    rw [le_div_iff₀ ht]
    linarith
  unfold mvPolynomialInProof_4
  rw [hminImpl]
  have key : 2 * μ / lam ≤ 1 / (4 * N) := by
    rw [div_le_div_iff₀ hLamNonneg_2 (by positivity)]
    nlinarith
  linarith

theorem mvPolynomialLeIcc_2 {lo hi de t lam : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (ht : 0 < t) (hTLeLo : t ≤ lo)
    (hlam : lam = 2 * hi) :
    (∀ μ, hi ≤ μ → mvPolynomialInProof_4 t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc lo (hi * (1 - de)), de ≤ mvPolynomialInProof_4 t lam μ := by
  have hhi : 0 < hi := hlo.trans hlh
  have hq : ∀ μ, 2 * μ / lam = μ / hi := by
    intro μ
    rw [hlam]
    field_simp
  refine ⟨fun μ hμ => ?_, fun μ hμ => ?_⟩
  · unfold mvPolynomialInProof_4
    have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
    have h2 : 1 ≤ μ / hi := by rw [le_div_iff₀ hhi]; linarith
    rw [hq]
    linarith
  · obtain ⟨hμ1, coeffFinsupp_4⟩ := hμ
    have hminImpl : min 1 (μ / t) = 1 := by
      apply min_eq_left
      rw [le_div_iff₀ ht]
      linarith
    unfold mvPolynomialInProof_4
    rw [hminImpl, hq]
    have h2 : μ / hi ≤ 1 - de := by rw [div_le_iff₀ hhi]; linarith
    linarith

theorem mvPolynomialLeIcc_3 {lo hi de t lam : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (hDeBound : de ≤ 1 / 10)
    (ht : 0 < t) (htlImpl : t < lam) (heq : 2 * lo * (1 / t - 1 / lam) = 1) (hlam : 8 * hi ≤ lam) :
    (∀ μ, 0 ≤ μ → μ ≤ lo → mvPolynomialInProof_4 t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc (lo * (1 + de)) hi, de / 6 ≤ mvPolynomialInProof_4 t lam μ := by
  have hLamNonneg_2 : 0 < lam := ht.trans htlImpl
  have hhi : 0 < hi := hlo.trans hlh
  have key : ∀ μ, 2 * (μ / t) - 2 * μ / lam = μ / lo := by
    intro μ
    have e1 : 2 * (μ / t) - 2 * μ / lam = μ / lo * (2 * lo * (1 / t - 1 / lam)) := by
      field_simp
    rw [e1, heq, mul_one]
  refine ⟨fun μ hμ0 hμ => ?_, fun μ hμ => ?_⟩
  · unfold mvPolynomialInProof_4
    have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
    have h2 := key μ
    have h3 : μ / lo ≤ 1 := by rw [div_le_iff₀ hlo]; linarith
    linarith
  · obtain ⟨hμ1, coeffFinsupp_4⟩ := hμ
    unfold mvPolynomialInProof_4
    rcases le_total 1 (μ / t) with h | h
    · rw [min_eq_left h]
      have h2 : 2 * μ / lam ≤ 1 / 4 := by
        rw [div_le_iff₀ hLamNonneg_2]
        linarith
      linarith
    · rw [min_eq_right h]
      have h2 := key μ
      have h3 : 1 + de ≤ μ / lo := by rw [le_div_iff₀ hlo]; linarith
      linarith

theorem pairIdentityBound_10 {t lam e : ℝ} (ht : 0 < t) (htlImpl : t ≤ lam) (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    MaxLeMaxAntitoneTheory.pairIdentity_3 (mvPolynomialInProof_4 t lam μ) e N i ≤ MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 N i := by
  rcases le_total 0 (mvPolynomialInProof_4 t lam μ) with hγ | hγ
  · have h1 := (MaxLeMaxAntitoneTheory.pairIdentityBound_7 hγ he N i).2
    have h2 := mvPolynomialLeOne_66 ht htlImpl μ
    have h3 := MaxLeMaxAntitoneTheory.pairIdentityNonneg 1 0 N i
    nlinarith
  · rw [MaxLeMaxAntitoneTheory.pairIdentityEqZero_4 hγ he N]
    exact MaxLeMaxAntitoneTheory.pairIdentityNonneg 1 0 N i

theorem pairIdentityEqZero_10 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N i : ℕ) : MaxLeMaxAntitoneTheory.pairIdentity_3 γ e N i = 0 := by
  rw [MaxLeMaxAntitoneTheory.pairIdentityEqZero_4 hγ he N]
  rfl

theorem measurableGtMaxMin_2 (j : ℕ) (de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL : ℝ) (i : ℕ) :
    Measurable fun μ => maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ := by
  have hH := MaxLeMaxAntitoneTheory.measurableGtPairIdentity (measurableMvPolynomial logInProof_18 logInProof_23) e ((4 * j + 2) ^ 3) i
  have hU := MaxLeMaxAntitoneTheory.measurableGtPairIdentity (measurableMvPolynomial nInProof_4 hUBound) e ((4 * j + 2) ^ 3) i
  have hL := MaxLeMaxAntitoneTheory.measurableGtPairIdentity (measurableMvPolynomial hEvalEqBy lL) e ((4 * j + 2) ^ 3) i
  simp only [maxMin_7]
  refine Measurable.max ?_ measurable_const
  refine Measurable.sub ?_ measurable_const
  refine Measurable.add (Measurable.add ?_ ?_) ?_
  · exact Measurable.min ((hH.sub measurable_const).const_mul 4) measurable_const
  · exact Measurable.min (hU.const_mul _) measurable_const
  · exact Measurable.min (hL.const_mul _) measurable_const

theorem measurableGt_19 (j : ℕ) (lo hi : ℝ) (i : ℕ) : Measurable fun μ => detEqFromCols j lo hi i μ := by
  unfold detEqFromCols
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases hij : i < j
  · simp only [hij, true_and]
    exact measurableSet_Ioo
  · simp [hij]

theorem valueNonneg_403 (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : 0 ≤ detEqFromCols j lo hi i μ ∧ detEqFromCols j lo hi i μ ≤ 1 := by
  unfold detEqFromCols
  split_ifs <;> norm_num

theorem maxMinEqPairIdentity (j : ℕ) (de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL : ℝ) (i : ℕ) (μ : ℝ) :
    maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ = gramEqDet (4 * (MaxLeMaxAntitoneTheory.pairIdentity_3 (mvPolynomialInProof_4 logInProof_18 logInProof_23 μ) e ((4 * j + 2) ^ 3) i - MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j))
      (20 / de * MaxLeMaxAntitoneTheory.pairIdentity_3 (mvPolynomialInProof_4 nInProof_4 hUBound μ) e ((4 * j + 2) ^ 3) i) (20 / de * MaxLeMaxAntitoneTheory.pairIdentity_3 (mvPolynomialInProof_4 hEvalEqBy lL μ) e ((4 * j + 2) ^ 3) i) := rfl

theorem maxMinBound_2 {lo hi de e : ℝ} (j : ℕ) (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (hDeBound : de ≤ 1 / 10)
    (he : 0 ≤ e) (heImpl : e ≤ de / (50 * ((4 * j + 2) ^ 3 : ℕ))) {logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL : ℝ}
    (hH : 0 < logInProof_18 ∧ logInProof_18 ≤ lo ∧ 8 * ((4 * j + 2) ^ 3 : ℕ) * hi ≤ logInProof_23) (hU : 0 < nInProof_4 ∧ nInProof_4 ≤ lo ∧ hUBound = 2 * hi)
    (hL : 0 < hEvalEqBy ∧ hEvalEqBy < lL ∧ 2 * lo * (1 / hEvalEqBy - 1 / lL) = 1 ∧ 8 * hi ≤ lL) :
    (∀ i μ, 0 ≤ maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ ∧ maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ ≤ detEqFromCols j lo hi i μ) ∧
      (∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ = 1) ∧
      (∀ i, IntegrableOn (fun μ => (maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ - detEqFromCols j lo hi i μ) ^ 2 / μ) (Set.Ioi 0)) ∧
      ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ - detEqFromCols j lo hi i μ) ^ 2 / μ ≤
        3 * j * de := by
  obtain ⟨hBB, hLam_49, hlH⟩ := hH
  obtain ⟨htU, hLam_51, hLLeU⟩ := hU
  obtain ⟨eNNRealOfReal_9, hLam_54, heqL, hAlgebraMapEqLL⟩ := hL
  have hhi : 0 < hi := hlo.trans hlh
  have hNpos : (0 : ℝ) < ((4 * j + 2) ^ 3 : ℕ) := by positivity
  have hN1 : (1 : ℝ) ≤ ((4 * j + 2) ^ 3 : ℕ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hLogBound_65 : logInProof_18 ≤ logInProof_23 := by nlinarith
  have hAlgebraMapBound_8 : nInProof_4 ≤ hUBound := by rw [hLLeU]; linarith
  have hw0 : ∀ k, 0 ≤ MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) k := fun k => MaxLeMaxAntitoneTheory.pairIdentityNonneg 1 0 _ k
  have hwa : Antitone (MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3)) := MaxLeMaxAntitoneTheory.antitonePairIdentity le_rfl _
  have hwq : ∀ k, MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) k ≤ ((4 * j + 2) ^ 3 : ℕ) / 4 :=
    fun k => MaxLeMaxAntitoneTheory.pairIdentityBound le_rfl le_rfl _ k
  have derivationInProof_133 : ∀ i < j, 1 / 2 ≤ MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i - MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    fun i hi => MaxLeMaxAntitoneTheory.pairIdentityBound_6 j hi
  have heN : e * ((4 * j + 2) ^ 3 : ℕ) ≤ de / 50 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 50 * ((4 * j + 2) ^ 3 : ℕ))).1 heImpl
    nlinarith
  have symNeZero_2 : ∀ i μ, 0 ≤ maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ ∧ maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ ≤ detEqFromCols j lo hi i μ := by
    intro i μ
    rw [maxMinEqPairIdentity]
    refine ⟨valueNonneg_292 _ _ _, ?_⟩
    unfold detEqFromCols
    split_ifs with hc
    · exact oneBound_231 _ _ _
    · by_cases hij : i < j
      · have hn : μ ∉ Set.Ioo lo hi := fun h => hc ⟨hij, h⟩
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hn
        rcases hn with h | h
        · rcases le_total 0 μ with h0 | h0
          · have hg := (mvPolynomialLeIcc_3 hlo hlh hde hDeBound eNNRealOfReal_9 hLam_54 heqL hAlgebraMapEqLL).1 μ h0 h
            refine valueNonpos_25 _ _ ?_
            rw [pairIdentityEqZero_10 hg he, mul_zero]
          · have hg := mvPolynomialBound_53 eNNRealOfReal_9 hLam_54.le h0
            refine valueNonpos_25 _ _ ?_
            rw [pairIdentityEqZero_10 (by linarith) he, mul_zero]
        · have hg := (mvPolynomialLeIcc_2 (de := de) hlo hlh htU hLam_51 hLLeU).1 μ h
          refine valueNonpos_17 _ ?_ _
          rw [pairIdentityEqZero_10 hg he, mul_zero]
      · have h1 := pairIdentityBound_10 hBB hLogBound_65 he ((4 * j + 2) ^ 3) i μ
        have h2 : MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i ≤ MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j := hwa (not_lt.1 hij)
        refine valueNonpos_16 ?_ _ _
        linarith
  have hIccIdentity : ∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ = 1 := by
    intro i hij μ hμ
    obtain ⟨hμ1, coeffFinsupp_4⟩ := hμ
    have hLam_4 : lo ≤ μ := by nlinarith
    have hLam_2 : μ ≤ hi := by nlinarith
    have hwi : 1 / 2 ≤ MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i := by
      have := derivationInProof_133 i hij
      have := hw0 (i + 1)
      linarith
    rw [maxMinEqPairIdentity]
    apply oneIdentity_159
    · have hγ := mulLeMvPolynomial (N := (4 * j + 2) ^ 3) (by positivity) hlo hBB hLam_49 hlH ⟨hLam_4, hLam_2⟩
      have hq : 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hValueNonneg_24 : 0 ≤ mvPolynomialInProof_4 logInProof_18 logInProof_23 μ := by linarith
      have hr := (MaxLeMaxAntitoneTheory.pairIdentityBound_7 hValueNonneg_24 he ((4 * j + 2) ^ 3) i).1
      have hSubEqMapMul : MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) j ≤ MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) (i + 1) := hwa (by omega)
      have hh := derivationInProof_133 i hij
      have e1 : (1 - 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ))) * MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i ≤
          mvPolynomialInProof_4 logInProof_18 logInProof_23 μ * MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i := mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : (1 - 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ))) * MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i =
          MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i - MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) := by ring
      have e3Impl : MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 / 16 := by
        rw [div_le_iff₀ (by positivity)]
        have := hwq i
        nlinarith
      linarith
    · have hγ := (mvPolynomialLeIcc_2 (de := de) hlo hlh htU hLam_51 hLLeU).2 μ ⟨hLam_4, coeffFinsupp_4⟩
      have hValueNonneg_24 : 0 ≤ mvPolynomialInProof_4 nInProof_4 hUBound μ := by linarith
      have hr := (MaxLeMaxAntitoneTheory.pairIdentityBound_7 hValueNonneg_24 he ((4 * j + 2) ^ 3) i).1
      have e1 : de * MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i ≤ mvPolynomialInProof_4 nInProof_4 hUBound μ * MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de * (1 / 2) ≤ de * MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i := mul_le_mul_of_nonneg_left hwi hde.le
      rw [show 20 / de * MaxLeMaxAntitoneTheory.pairIdentity_3 (mvPolynomialInProof_4 nInProof_4 hUBound μ) e ((4 * j + 2) ^ 3) i = 20 * MaxLeMaxAntitoneTheory.pairIdentity_3 (mvPolynomialInProof_4 nInProof_4 hUBound μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
    · have hγ := (mvPolynomialLeIcc_3 hlo hlh hde hDeBound eNNRealOfReal_9 hLam_54 heqL hAlgebraMapEqLL).2 μ ⟨hμ1, hLam_2⟩
      have hValueNonneg_24 : 0 ≤ mvPolynomialInProof_4 hEvalEqBy lL μ := by linarith
      have hr := (MaxLeMaxAntitoneTheory.pairIdentityBound_7 hValueNonneg_24 he ((4 * j + 2) ^ 3) i).1
      have e1 : de / 6 * MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i ≤ mvPolynomialInProof_4 hEvalEqBy lL μ * MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de / 6 * (1 / 2) ≤ de / 6 * MaxLeMaxAntitoneTheory.pairIdentity_3 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_left hwi (by linarith)
      rw [show 20 / de * MaxLeMaxAntitoneTheory.pairIdentity_3 (mvPolynomialInProof_4 hEvalEqBy lL μ) e ((4 * j + 2) ^ 3) i = 20 * MaxLeMaxAntitoneTheory.pairIdentity_3 (mvPolynomialInProof_4 hEvalEqBy lL μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
  have hIntegrableOnGtMaxMin : ∀ i, IntegrableOn (fun μ => (maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ - detEqFromCols j lo hi i μ) ^ 2 / μ) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ - detEqFromCols j lo hi i μ) ^ 2 / μ ≤ 3 * de := by
    intro i
    refine integrableOnLeMul (f := fun μ => (maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ - detEqFromCols j lo hi i μ) ^ 2) hlo hlh hde hDeBound
      (((measurableGtMaxMin_2 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i).sub (measurableGt_19 j lo hi i)).pow_const 2) ?_ ?_ ?_
    · intro μ _
      obtain ⟨h0, h1⟩ := symNeZero_2 i μ
      obtain ⟨b0Impl, b1Impl⟩ := valueNonneg_403 j lo hi i μ
      have hd0Impl : 0 ≤ detEqFromCols j lo hi i μ - maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ := by linarith
      have hd1Impl : detEqFromCols j lo hi i μ - maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ ≤ 1 := by linarith
      refine ⟨sq_nonneg _, ?_⟩
      nlinarith
    · intro μ _ hμ
      have hb0Impl : detEqFromCols j lo hi i μ = 0 := by
        unfold detEqFromCols
        rw [if_neg fun h => hμ h.2]
      obtain ⟨h0, h1⟩ := symNeZero_2 i μ
      rw [hb0Impl] at h1
      show (maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ - detEqFromCols j lo hi i μ) ^ 2 = 0
      rw [hb0Impl, le_antisymm h1 h0]
      norm_num
    · intro μ hμ
      obtain ⟨hμ1, coeffFinsupp_4⟩ := hμ
      show (maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ - detEqFromCols j lo hi i μ) ^ 2 = 0
      by_cases hij : i < j
      · have hIoo : μ ∈ Set.Ioo lo hi := ⟨by nlinarith, by nlinarith⟩
        have hb1 : detEqFromCols j lo hi i μ = 1 := by
          unfold detEqFromCols
          rw [if_pos ⟨hij, hIoo⟩]
        rw [hb1, hIccIdentity i hij μ ⟨hμ1, coeffFinsupp_4⟩]
        norm_num
      · have hb0Impl : detEqFromCols j lo hi i μ = 0 := by
          unfold detEqFromCols
          rw [if_neg fun h => hij h.1]
        obtain ⟨h0, h1⟩ := symNeZero_2 i μ
        rw [hb0Impl] at h1
        rw [hb0Impl, le_antisymm h1 h0]
        norm_num
  refine ⟨symNeZero_2, hIccIdentity, fun i => (hIntegrableOnGtMaxMin i).1, ?_⟩
  calc ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (maxMin_7 j de e logInProof_18 logInProof_23 nInProof_4 hUBound hEvalEqBy lL i μ - detEqFromCols j lo hi i μ) ^ 2 / μ
      ≤ ∑ _i ∈ Finset.range j, 3 * de := Finset.sum_le_sum fun i _ => (hIntegrableOnGtMaxMin i).2
    _ = 3 * j * de := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end ZeroFreeHalfPlane.FilterPrimesPrimesCondition
