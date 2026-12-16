module
public import P.GaloisPrimeEstimates.ProfileRealization.HundredCoeNonneg
public import P.GaloisPrimeEstimates.TowerConstants.NeZeroLogCondition
public import P.GaloisPrimeEstimates.ProfileRealization.Restrict
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

private lemma oneBound_87 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : elimEqMatrix j I m μ ≤ 1 := by
  unfold elimEqMatrix
  split_ifs
  · by_cases h : μ ∈ I <;> simp [h]
  · simp

private lemma emptyEqZero_4 (j : ℕ) : elimEqMatrix j (∅ : Set ℝ) = 0 := by
  funext m μ
  unfold elimEqMatrix
  split_ifs <;> simp

private lemma measurableInProof_12 (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I) (m : ℕ) :
    Measurable (elimEqMatrix j I m) := by
  unfold elimEqMatrix
  split_ifs
  · exact measurable_const.indicator hI
  · exact measurable_const

private lemma addBound_152 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : elimEqMatrix j I (m + 1) μ ≤ elimEqMatrix j I m μ := by
  unfold elimEqMatrix
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · simp
  · exact le_rfl

private lemma measurableConditionMembership_3 {n : ℕ} (s : Finset ℕ) (j : ℕ → ℕ) (I : ℕ → Set ℝ)
    (hj : ∀ d ∈ s, j d ≤ n) (hI : ∀ d ∈ s, MeasurableSet (I d)) :
    MeasurableCondition n (∑ d ∈ s, elimEqMatrix (j d) (I d)) := by
  refine ⟨fun m => ?_, ⟨s.card, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Finset.sum_apply]
    have h := Finset.measurable_sum s (f := fun d μ => elimEqMatrix (j d) (I d) m μ)
      (fun d hd => measurableInProof_12 (j d) (hI d hd) m)
    convert h using 1
    funext μ
    simp [Finset.sum_apply]
  · simp only [Finset.sum_apply]
    calc ∑ d ∈ s, elimEqMatrix (j d) (I d) m μ ≤ ∑ _d ∈ s, (1 : ℝ≥0) :=
          Finset.sum_le_sum fun d _ => oneBound_87 _ _ _ _
      _ = s.card := by simp
  · simp only [Finset.sum_apply]
    exact Finset.sum_le_sum fun d _ => addBound_152 _ _ _ _
  · funext μ
    simp only [Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    have : ¬ m < j d := by have := hj d hd; omega
    simp [elimEqMatrix, this]

private lemma logLeS_4 {ω : TotalDegreeRegularCondition} {S : ℝ} {n q : ℕ} (hS : 1 ≤ S)
    (elimSym_2 : MatrixPosCardBitsData ω S n (fun _ : Unit => q)) : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  obtain ⟨differentiableOnEqExp, hq⟩ := elimSym_2 ()
  have h4 := hq P hP
  have hPosOfMulPosRightIdentity : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.2.pos
  have hSumMemRange : (0 : ℝ) < (P : ℝ) ^ n := pow_pos hPosOfMulPosRightIdentity n
  have hValueNonneg_28 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hle : (P : ℝ) ^ n ≤ q := by nlinarith
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
    _ ≤ Real.log q := Real.log_le_log hSumMemRange hle
    _ ≤ S := differentiableOnEqExp

private lemma monoInProof_5 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.SrcCompatAevalIffTgtData ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem rangeLePrimes (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : NeZeroLogCondition L) :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (β : L ≃ₐ[ℚ] L) (S G T : ℝ) (Y n q : ℕ) [NeZero q] (p : ℕ → ℝ),
    w.UltrafilterFilterAtTopUniformOnData ω S G → w.algebraMapInProof ≤ T → 100 ≤ T → T ^ c ≤ S → w.SubalgebraIdealCondition ω Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T →
    1 ≤ n → (n : ℝ) ≤ S → 1 ≤ p 0 → (∀ d < n, p d ≤ p (d + 1)) →
    (∀ d < n, (S * p (d + 1) / p d) ^ c ≤ p d) → (p n * S) ^ c ≤ Y → (p n * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (p n * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T → w.MatrixPosCardBitsData ω S n (fun _ : Unit => q) →
    ∑ d ∈ Finset.range n, p (d + 1) * T ^ c ≤ G →
    w.SrcCompatAevalIffTgtData ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ d ∈ Finset.range n, elimEqMatrix (d + 1) (Set.Ioc (p d) (p (d + 1))))
      β (fun _ => q) (∑ d ∈ Finset.range n, p (d + 1) * T ^ c + S ^ 30) (n / T + 1 / S) := by
  obtain ⟨c, hc⟩ := hW
  refine ⟨c, ?_⟩
  intro w ω β S G T Y n q hq0Impl p hreg hAlgebraMapLeT hT hTS consValFinOne logInProof_151 hn1 hnS hp0 hmono hstepImpl hSubLeMul hmonoHstep hNatDegreeIdentity_13 hLogLePow_13 elimSym_2 hG
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have key : ∀ k d, d + k ≤ n → p d ≤ p (d + k) := by
    intro k
    induction k with
    | zero => intro d _; simp
    | succ k ih =>
      intro d hd
      calc p d ≤ p (d + k) := ih d (by omega)
        _ ≤ p (d + k + 1) := hmono (d + k) (by omega)
  have hByIdentity_80 : ∀ d ≤ n, p d ≤ p n := by
    intro d hd
    have := key (n - d) d (by omega)
    rwa [Nat.add_sub_cancel' hd] at this
  have hProdEqBy : ∀ d ≤ n, 1 ≤ p d := by
    intro d hd
    have := key d 0 (by omega)
    simp only [zero_add] at this
    linarith
  set s := (Finset.range n).filter (fun d => p d < p (d + 1)) with hs_defImpl
  have hCoeffNeValuation : s ⊆ Finset.range n := Finset.filter_subset _ _
  have hCardEqCardFilterLe_2 : s.card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  set a : ℕ → Nat.Primes → Unit → ℕ → ℝ → ℝ≥0 := fun d _ _ => elimEqMatrix (d + 1) (Set.Ioc (p d) (p (d + 1)))
    with mvPowerSeriesSlice
  have isPreconnectedInProof_12 : (0 : ℝ) < T ^ c := pow_pos hT0Impl c
  have hLogEqLogNonneg_16 : ∀ d ∈ Finset.range n, 0 ≤ p (d + 1) * T ^ c := by
    intro d hd
    have := hProdEqBy (d + 1) (by simp at hd; omega)
    positivity
  have logInProof_155 := logLeS_4 (by linarith) elimSym_2.derivationInProof
  have hPrimesGt_3 : ∀ t ⊆ Finset.range n, MeasurableConditionCardCondition ω S n (∑ d ∈ t, a d) := by
    intro t ht
    refine ⟨fun P _ => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, logInProof_155⟩
    · have : (∑ d ∈ t, a d) P α = ∑ d ∈ t, elimEqMatrix (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
        simp [mvPowerSeriesSlice, Finset.sum_apply]
      rw [this]
      exact measurableConditionMembership_3 t _ _ (fun d hd => by have := ht hd; simp at this; omega)
        (fun d _ => measurableSet_Ioc)
    · have h1 : ((∑ d ∈ t, a d) P α m μ : ℝ) ≤ t.card := by
        have : (∑ d ∈ t, a d) P α m μ ≤ ∑ _d ∈ t, (1 : ℝ≥0) := by
          simp only [Finset.sum_apply, mvPowerSeriesSlice]
          exact Finset.sum_le_sum fun d _ => oneBound_87 _ _ _ _
        have h2 : ((∑ _d ∈ t, (1 : ℝ≥0) : ℝ≥0) : ℝ) = t.card := by simp
        exact (NNReal.coe_le_coe.mpr this).trans h2.le
      have : (t.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_card ht).trans (by simp)
      linarith
  have honeImpl : ∀ d ∈ s, MeasurableConditionCardCondition ω S n (a d) := by
    intro d hd
    have := hPrimesGt_3 {d} (by simpa using hCoeffNeValuation hd)
    simpa using this
  have hpiece : ∀ d ∈ s, w.SrcCompatAevalIffTgtData ω S n (a d) β (fun _ => q) (p (d + 1) * T ^ c) T⁻¹ := by
    intro d hd
    have hdn : d < n := by simpa using hCoeffNeValuation hd
    have hlt : p d < p (d + 1) := (Finset.mem_filter.mp hd).2
    have hhi : p (d + 1) ≤ p n := hByIdentity_80 (d + 1) (by omega)
    have hPowEqPowLePowRight_19 : (p (d + 1) * S) ^ c ≤ (p n * S) ^ c :=
      pow_le_pow_left₀ (by have := hProdEqBy (d + 1) (by omega); positivity)
        (mul_le_mul_of_nonneg_right hhi hS0) c
    have hSqrtBound_2 : (0 : ℝ) ≤ (Y : ℝ) ^ n := by positivity
    exact hc w ω β S G T (p d) (p (d + 1)) Y n (d + 1) q hreg hAlgebraMapLeT hT hTS consValFinOne logInProof_151 (by omega) (by omega)
      (hProdEqBy d (by omega)) (hstepImpl d hdn) hlt (hPowEqPowLePowRight_19.trans hSubLeMul) (hPowEqPowLePowRight_19.trans hmonoHstep)
      ((mul_le_mul_of_nonneg_left hPowEqPowLePowRight_19 hSqrtBound_2).trans hNatDegreeIdentity_13) hLogLePow_13
  have hRangeEqInfinitePlace : ∑ d ∈ s, p (d + 1) * T ^ c ≤ ∑ d ∈ Finset.range n, p (d + 1) * T ^ c :=
    Finset.sum_le_sum_of_subset_of_nonneg hCoeffNeValuation (fun d hd _ => hLogEqLogNonneg_16 d hd)
  have powLePowIffRightOfLtOne : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hsum := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SrcCompatAevalIffTgtData.mprInProof hreg s ((by exact_mod_cast hCardEqCardFilterLe_2 : (s.card : ℝ) ≤ n).trans hnS) honeImpl
    (hPrimesGt_3 s hCoeffNeValuation) elimSym_2 (B := fun d => p (d + 1) * T ^ c) (e := fun _ => T⁻¹)
    (fun d hd => (Finset.single_le_sum hLogEqLogNonneg_16 (hCoeffNeValuation hd)).trans hG) (hRangeEqInfinitePlace.trans hG)
    (fun _ _ => powLePowIffRightOfLtOne) hpiece
  have hfam : (fun (_ : Nat.Primes) (_ : Unit) =>
      ∑ d ∈ Finset.range n, elimEqMatrix (d + 1) (Set.Ioc (p d) (p (d + 1)))) = ∑ d ∈ s, a d := by
    funext P α
    simp only [Finset.sum_apply, mvPowerSeriesSlice, hs_defImpl]
    symm
    refine Finset.sum_filter_of_ne fun d _ hNeInProof => ?_
    by_contra hlt
    apply hNeInProof
    rw [Set.Ioc_eq_empty hlt, emptyEqZero_4]
  rw [hfam]
  refine monoInProof_5 hsum (by linarith) ?_
  have : ∑ _d ∈ s, T⁻¹ ≤ (n : ℝ) / T := by
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCardEqCardFilterLe_2) (inv_nonneg.mpr hT0Impl.le)
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
