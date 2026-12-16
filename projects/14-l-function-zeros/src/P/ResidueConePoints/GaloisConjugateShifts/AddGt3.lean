module

public import P.ResidueConePoints.GaloisConjugateShifts.AddGt
public import P.ResidueConePoints.GaloisConjugateShifts.SurjectiveIffValuation
public import P.ResidueConePoints.GaloisConjugateShifts.ContainsSpecialLinear
import P.ResidueConePoints.GaloisConjugateShifts.MeasurableCondition
import P.ResidueConePoints.GaloisConjugateShifts.MeasurableCondition2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinLSeries.GaloisConjugateShifts.SliceRevTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.GaloisConjugateShifts

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000

open Classical in
theorem addGt_59 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData sc.ω S G) (hST : S ≤ sc.T)
    (hPowBound_106 : sc.e ≤ S⁻¹ ^ 14) (hLe_101 : sc.τ ≤ rankLeMinpoly S) {N k M r : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hr : r = 50 * k) (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ} (hIcoInclusion : AddMonoidAlgebraCondition sc.ω sc.n k f β₀ h η)
    {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (hcard : ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) * 26 ≤ S)
    {q : ℕ} [NeZero q] (hq : Real.log q ≤ S) (hbig : ∀ P ∈ sc.ω.S, 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 ≤ q)
    {c₀ : ℝ≥0} (hc₀ : (c₀ : ℝ) = ((N * k * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
    (sc' : UltrafilterTendstoAtTopRepData) (hScIdentity_4 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hT' : S ≤ sc'.T) (heImpl : sc'.e ≤ S⁻¹ ^ 14)
    (hτ' : sc'.τ ≤ rankLeMinpoly S) {R SubfieldCountableCondition_3 scInProof_12 : ℝ} (hR : R ≤ S ^ 7) (hε : 0 ≤ scInProof_12) (hε₁ : scInProof_12 ≤ 1) (hQMembership_2 : 0 ≤ SubfieldCountableCondition_3)
    (hcompG : SubfieldCountableCondition_3 ≤ G)
    (hB : ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (c₀ * SubfieldCountableCondition_3) + S ^ 30 ≤ G)
    (he : ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (scInProof_12 + 1 / S) ≤ 1)
    (scInProof_7 : ∀ J : ∀ α : Fin N × Fin k × Fin M, w.AtTopMeasureCondition sc' q (matrixOfApply f h η α), w.GenusTailGtCondition J R SubfieldCountableCondition_3 scInProof_12)
    (hNeInProof : Nonempty (∀ α : Fin N × Fin k × Fin M, w.AtTopMeasureCondition sc' q (matrixOfApply f h η α))) :
    w.SrcCompatAevalIffTgtData sc.ω S sc.n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • artinLSeries (n := k) f h η r ν.1 ν.2.1) (fun _ => q)
      (((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (c₀ * SubfieldCountableCondition_3) + S ^ 30)
      (((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (scInProof_12 + 1 / S) + 1 / S) := by
  classical
  have hk0Impl : 0 < k := hk
  have hS1 : (1 : ℝ) ≤ S := by have := hreg.1; linarith
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hComputableGt : 1 ≤ Fintype.card D := Fintype.card_pos
  have hMulEqMulPos_4 : 1 ≤ N * k * M := Nat.mul_pos (Nat.mul_pos hN hk) hM
  have hX : ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) ≤ S := by
    have h0 : (0 : ℝ) ≤ ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hXLeMax : ∀ m : ℕ, m ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) → (m : ℝ) ≤ S := by
    intro m hm
    have := (Nat.cast_le (α := ℝ)).mpr hm
    push_cast at this hcard ⊢
    linarith
  have realInProof_48 : k * (r + 1) ≤ N * k * M * (r + 1) * Fintype.card D := by
    calc k * (r + 1) = 1 * k * 1 * (r + 1) * 1 := by ring
      _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr
  have hValuationGt : (Fintype.card (Fin N × Fin k × Fin M) : ℝ) ≤ S := by
    apply hXLeMax
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc N * (k * M) = N * k * M * 1 * 1 := by ring
      _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr <;> omega
      _ ≤ _ := by omega
  have hσ : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1) × D) : ℝ) ≤ S := by
    apply hXLeMax
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc N * (k * M) * ((r + 1) * Fintype.card D) = N * k * M * (r + 1) * Fintype.card D := by ring
      _ ≤ _ := by omega
  have hrk : ((r + k : ℕ) : ℝ) ≤ S := by
    apply hXLeMax
    have h2 : 2 ≤ r + 1 := by omega
    have : r + k ≤ 26 * (k * (r + 1)) := by nlinarith
    omega
  have naturalInProof_40 : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ S := by
    intro P hP
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
    have hpn : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have hpowImpl : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by
      have h4 := hbig P hP
      have hValueNonneg_28 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      nlinarith
    have hq0Impl : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := by positivity
    calc (sc.n : ℝ) * Real.log P = Real.log (((P : ℕ) : ℝ) ^ sc.n) := by rw [Real.log_pow]
      _ ≤ Real.log q := Real.log_le_log hq0Impl hpowImpl
      _ ≤ S := hq
  have elimSym_2 : MatrixPosCardBitsData sc.ω S sc.n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × D => q) :=
    fun _ => ⟨hq, hbig⟩
  have hScInProof_12 : MatrixPosCardBitsData sc.ω S sc.n (fun _ : Fin N × Fin k × Fin M => q) := fun _ => ⟨hq, hbig⟩
  have subgroupZMod_3 : ∀ (g : ℤ → ℕ) (j : ℕ) (μ : ℝ), MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 g) h η j μ ≤ 1 := by
    intro g j μ
    unfold MatrixInProof.of_applyInProof MatrixInProof.matrixInProof_42
    split_ifs <;> simp
  have hbSImpl : ∀ (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ), matrixOfApply f h η β j μ ≤ 1 :=
    fun β j μ => subgroupZMod_3 _ j μ
  have hByIdentity_350 : ∀ (t : Fin N) (j : ℕ) (μ : ℝ), matrixOfApply_2 (n := k) f h η t j μ ≤ k := by
    intro t j μ
    unfold matrixOfApply_2
    simp only [Finset.sum_apply]
    exact (Finset.sum_le_sum fun c _ => subgroupZMod_3 _ j μ).trans (by simp)
  have hByIdentity_38 : (c₀ : ℝ) ≤ 1 := by
    rw [hc₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hMulEqMulPos_4) (by norm_num)
  have derivationInProof_134 : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ),
      ((c₀ • artinLSeries (n := k) f h η r β i) j μ : ℝ) ≤ S := by
    intro β i j μ
    have e : (c₀ • artinLSeries (n := k) f h η r β i) j μ =
        c₀ * (((r - (i : ℕ) : ℕ) : ℝ≥0) * matrixOfApply f h η β j μ + matrixOfApply_2 (n := k) f h η β.1 j μ) := rfl
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) * matrixOfApply f h η β j μ + matrixOfApply_2 (n := k) f h η β.1 j μ ≤
        ((r + k : ℕ) : ℝ≥0) := by
      have h3 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
      calc _ ≤ (r : ℝ≥0) * 1 + k := add_le_add (mul_le_mul' h3 (hbSImpl β j μ)) (hByIdentity_350 β.1 j μ)
        _ = ((r + k : ℕ) : ℝ≥0) := by push_cast; ring
    rw [e, NNReal.coe_mul]
    have h4 : (((r - (i : ℕ) : ℕ) : ℝ≥0) * matrixOfApply f h η β j μ + matrixOfApply_2 (n := k) f h η β.1 j μ : ℝ≥0) ≤
        ((r + k : ℕ) : ℝ) := by exact_mod_cast h1
    calc (c₀ : ℝ) * _ ≤ 1 * ((r + k : ℕ) : ℝ) :=
          mul_le_mul hByIdentity_38 h4 (NNReal.coe_nonneg _) zero_le_one
      _ ≤ S := by linarith
  have hPrimesEqBy : MeasurableConditionCardCondition sc.ω S sc.n (fun (_ : Nat.Primes) (α : Fin N × Fin k × Fin M) => c₀ • matrixOfApply f h η α) := by
    refine ⟨fun P _ => ⟨fun α => MeasureTheoryBigOperatorsTheory.measurableCondition_11 (MeasureTheoryBigOperatorsTheory.measurableCondition_29 hIcoInclusion α) c₀,
      fun α m μ => ?_⟩, hValuationGt, naturalInProof_40⟩
    have e : ((c₀ • matrixOfApply f h η α) m μ : ℝ) = c₀ * matrixOfApply f h η α m μ := rfl
    have h1 : (matrixOfApply f h η α m μ : ℝ) ≤ 1 := by exact_mod_cast hbSImpl α m μ
    rw [e]
    nlinarith [NNReal.coe_nonneg (matrixOfApply f h η α m μ), NNReal.coe_nonneg c₀]
  have hScInProof_17 : MeasurableConditionCardCondition sc.ω S sc.n
      (fun (_ : Nat.Primes) (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • artinLSeries (n := k) f h η r ν.1 ν.2.1) :=
    ⟨fun P _ => ⟨fun ν => MeasureTheoryBigOperatorsTheory.measurableCondition_11 (MeasureTheoryBigOperatorsTheory.measurableCondition_15
      (MeasureTheoryBigOperatorsTheory.measurableCondition_29 hIcoInclusion ν.1) (MeasureTheoryBigOperatorsTheory.measurableCondition_26 hIcoInclusion ν.1.1) ν.2.1) c₀,
      fun ν m μ => derivationInProof_134 ν.1 ν.2.1 m μ⟩, hσ, naturalInProof_40⟩
  obtain ⟨J⟩ := hNeInProof
  haveI : Nonempty (Fin N × Fin k × Fin M) := ⟨(⟨0, hN⟩, ⟨0, hk⟩, ⟨0, hM⟩)⟩
  have hMulNeZeroDistinct_2 : (c₀ : ℝ) = (Fintype.card (Fin N × Fin k × Fin M) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hc₀, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      mul_assoc]
  have hst' : MeasurableConditionCardCondition sc'.ω S sc'.n
      (fun (_ : Nat.Primes) (α : Fin N × Fin k × Fin M) => matrixOfApply f h η α) := by
    rw [hScIdentity_4, hn']
    refine ⟨fun P _ => ⟨fun α => MeasureTheoryBigOperatorsTheory.measurableCondition_29 hIcoInclusion α, fun α m μ => ?_⟩, hValuationGt, naturalInProof_40⟩
    have : (matrixOfApply f h η α m μ : ℝ) ≤ 1 := by exact_mod_cast hbSImpl α m μ
    linarith
  have hScEqHn : MatrixPosCardBitsData sc'.ω S sc'.n (fun _ : Fin N × Fin k × Fin M => q) := by rw [hScIdentity_4, hn']; exact hScInProof_12
  have hIdealEqBy_3 : UltrafilterFilterAtTopUniformOnData sc'.ω S G := by rw [hScIdentity_4]; exact hreg
  have Hp := addGt_105 (w := w) (sc := sc') hIdealEqBy_3 hT' heImpl hτ' hScEqHn hst' J hR hcompG hε hε₁ (scInProof_7 J) hMulNeZeroDistinct_2
  rw [hScIdentity_4, hn'] at Hp
  set s : Finset (Σ _ : Fin (r + 1) × D, ℕ) :=
    Finset.univ.sigma fun x : Fin (r + 1) × D => Finset.range (r - (x.1 : ℕ) + k) with hs_defImpl
  set emb : (Σ _ : Fin (r + 1) × D, ℕ) → (Fin N × Fin k × Fin M) ↪ (Fin N × Fin k × Fin M) × Fin (r + 1) × D :=
    fun x => ⟨surjectiveIffValuation x.1.1 x.1.2 x.2 hk0Impl, injectiveInProof_44 x.1.1 x.1.2 x.2 hk0Impl⟩ with hembImpl
  have hG : ∑ i ∈ Finset.range (r + 1), (r - i) = r * (r + 1) / 2 := by
    have h1 := Finset.sum_range_reflect (fun j => j) (r + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  have hCardIdentity_173 : s.card = Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) := by
    rw [hs_defImpl, Finset.card_sigma]
    simp only [Finset.card_range]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => r - i + k) (r + 1), Finset.sum_add_distrib, hG]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsN : s.card ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) := by
    rw [hCardIdentity_173]
    have h1 : r * (r + 1) / 2 ≤ 25 * k * (r + 1) :=
      Nat.div_le_of_le_mul (by rw [hr]; nlinarith)
    have h2 : r * (r + 1) / 2 + (r + 1) * k ≤ 26 * (k * (r + 1)) := by nlinarith
    calc Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) ≤ Fintype.card D * (26 * (k * (r + 1))) :=
          Nat.mul_le_mul_left _ h2
      _ = 26 * (k * (r + 1) * Fintype.card D) := by ring
      _ ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) := by
          have h3 : k * (r + 1) * Fintype.card D ≤ N * k * M * (r + 1) * Fintype.card D := by
            calc k * (r + 1) * Fintype.card D = 1 * k * 1 * (r + 1) * Fintype.card D := by ring
              _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr
          omega
  have hs : (s.card : ℝ) ≤ S := hXLeMax _ hsN
  have hcs : (s.card : ℝ) = ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) := by rw [hCardIdentity_173]
  have hc1 : (1 : ℝ) ≤ ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) := by
    have : 0 < (r + 1) * k := Nat.mul_pos (Nat.succ_pos r) hk
    exact_mod_cast Nat.mul_pos hComputableGt (Nat.lt_of_lt_of_le this (Nat.le_add_left _ _))
  have hBs : (s.card : ℝ) * (c₀ * SubfieldCountableCondition_3) ≤ G := by
    rw [hcs]; linarith [pow_nonneg hS0 30]
  have hS' : (0 : ℝ) ≤ 1 / S := by positivity
  have triMapIntCastEq : scInProof_12 + 1 / S ≤ 1 := by
    have h0 : (0 : ℝ) ≤ scInProof_12 + 1 / S := by linarith
    have := mul_le_mul_of_nonneg_right hc1 h0
    linarith
  have key : (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • matrixOfApply f h η α) 0) =
      fun (_ : Nat.Primes) (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • artinLSeries (n := k) f h η r ν.1 ν.2.1 := by
    funext P ν
    have hx : ∀ (y : Fin (r + 1) × D) (c : ℕ),
        Function.extend (surjectiveIffValuation y.1 y.2 c hk0Impl) (fun α => c₀ • matrixOfApply f h η α) 0 ν =
          c₀ • Function.extend (surjectiveIffValuation y.1 y.2 c hk0Impl) (matrixOfApply f h η) 0 ν := by
      intro y c
      simp only [Function.extend_def]
      split_ifs <;> simp
    rw [Finset.sum_apply, hs_defImpl, Finset.sum_sigma]
    simp only [hembImpl, Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => hx y c]
    have hy : ∀ y : Fin (r + 1) × D, ∑ c ∈ Finset.range (r - (y.1 : ℕ) + k),
        c₀ • Function.extend (surjectiveIffValuation y.1 y.2 c hk0Impl) (matrixOfApply f h η) 0 ν =
          c₀ • (if ν.2 = (y.1, y.2) then artinLSeries (n := k) f h η r ν.1 y.1 else 0) := by
      intro y
      rw [← Finset.smul_sum, rangeIdentity_6]
    rw [Finset.sum_congr rfl fun y _ => hy y, ← Finset.smul_sum]
    congr 1
    simp only [Prod.mk.eta]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hsum : MeasurableConditionCardCondition sc.ω S sc.n
      (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • matrixOfApply f h η α) 0) :=
    by rw [key]; exact hScInProof_17
  have HsImpl : w.SrcCompatAevalIffTgtData sc.ω S sc.n
      (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • matrixOfApply f h η α) 0)
      (fun _ => q) (s.card * (c₀ * SubfieldCountableCondition_3) + S ^ 30) (s.card * (scInProof_12 + 1 / S) + 1 / S) :=
    ArtinLSeries.GaloisConjugateShifts.SrcCompatAevalIffTgtData.extendGt_2 (q₀ := fun _ => q) (q := fun _ => q) hreg s hs emb (fun _ _ _ => rfl) elimSym_2 hPrimesEqBy
      hsum hBs triMapIntCastEq Hp
  rw [← hcs]
  rw [key] at HsImpl
  exact HsImpl

end ArtinLSeries.GaloisConjugateShifts.SliceRevTheory
