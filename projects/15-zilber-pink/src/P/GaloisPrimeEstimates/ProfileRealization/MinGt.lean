module
public import P.GaloisPrimeEstimates.ProfileRealization.HundredCoeNonneg
public import P.GaloisPrimeEstimates.ProfileRealization.Restrict
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private lemma measurableCondition_24 {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hb : MeasurableCondition n b)
    (hc : MeasurableCondition n c) : MeasurableCondition n (a + b + c) := by
  obtain ⟨measureInProof_2, ⟨MatrixFrameConeData, hOneLePow⟩, uniformPointsSucc, matrixInProof_62⟩ := ha
  obtain ⟨submoduleInProof_8, ⟨BbImpl, hBBound_6⟩, dbImpl, subringInProof_19⟩ := hb
  obtain ⟨matrixInProof_8, ⟨Bc, hBc⟩, supportEqUpdate, zc⟩ := hc
  refine ⟨fun m => ?_, ⟨MatrixFrameConeData + BbImpl + Bc, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.add_apply]
    exact ((measureInProof_2 m).add (submoduleInProof_8 m)).add (matrixInProof_8 m)
  · simp only [Pi.add_apply]
    exact add_le_add (add_le_add (hOneLePow m μ) (hBBound_6 m μ)) (hBc m μ)
  · simp only [Pi.add_apply]
    exact add_le_add (add_le_add (uniformPointsSucc m μ) (dbImpl m μ)) (supportEqUpdate m μ)
  · simp [matrixInProof_62 m hm, subringInProof_19 m hm, zc m hm]

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.minGt {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a₁ a₂ a₃ : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {B₁ B₂ B₃ e₁ e₂ e₃ : ℝ}
    (elimSym_2 : w.MatrixPosCardBitsData ω S n q) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    (hq : ∀ P ∈ ω.S, ∀ α, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    (hst : ∀ i ∈ [a₁, a₂, a₃], ∀ P ∈ ω.S, ∀ α, MeasurableCondition n (i P α))
    (hle : ∀ P α m μ, ((a₁ + a₂ + a₃) P α m μ : ℝ) ≤ S)
    (hB : B₁ + B₂ + B₃ + 3 * S ^ 30 ≤ G) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hEncardLePow : 0 ≤ B₃)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) (hOneBound_34 : e₃ ≤ 1)
    (he : e₁ + e₂ + e₃ + 3 / S ≤ 1)
    (h₁ : w.SrcCompatAevalIffTgtData ω S n a₁ β q B₁ e₁) (h₂ : w.SrcCompatAevalIffTgtData ω S n a₂ β q B₂ e₂) (h₃ : w.SrcCompatAevalIffTgtData ω S n a₃ β q B₃ e₃) :
    w.SrcCompatAevalIffTgtData ω S n (fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) β q
      (B₁ + B₂ + B₃ + S ^ 31) (e₁ + e₂ + e₃ + 4 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  by_cases hNeInProof : Nonempty σ
  · obtain ⟨α₀⟩ := hNeInProof
    have hd1Impl : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.mpr w.b.index_nonempty
    have hd : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast hd1Impl
    have differentiableOnEqExp : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
      intro P hP
      obtain ⟨hlq, realInProof_31⟩ := elimSym_2 α₀
      have hq1Impl : (1 : ℝ) ≤ (q α₀ : ℝ) := by
        have := NeZero.ne (q α₀)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
      have hAlgebraMapNeZero : 0 ≤ Real.log (q α₀ : ℝ) := Real.log_nonneg hq1Impl
      have hLogIdentity_15 : Real.log (q α₀ : ℝ) ≤ S := by nlinarith
      have naturalInProof_35 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast ω.naturalInProof P hP
      have hPosOfMulPosRightIdentity : (0 : ℝ) < ((P : ℕ) : ℝ) := by linarith
      have h1 : (1 : ℝ) ≤ 4 * S ^ 20 := by
        have : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
        linarith
      have hSumMemRange : ((P : ℕ) : ℝ) ^ n ≤ (q α₀ : ℝ) := by
        have h2 := realInProof_31 P hP
        have hp0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ n := by positivity
        nlinarith
      calc (n : ℝ) * Real.log ((P : ℕ) : ℝ) = Real.log (((P : ℕ) : ℝ) ^ n) := by rw [Real.log_pow]
        _ ≤ Real.log (q α₀ : ℝ) := Real.log_le_log (by positivity) hSumMemRange
        _ ≤ S := hLogIdentity_15
    have hcard : (Fintype.card σ : ℝ) ≤ S := by
      have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
      linarith
    have hHle_3 := hst a₁ (by simp)
    have hHle := hst a₂ (by simp)
    have hHle_2 := hst a₃ (by simp)
    have hle' : ∀ P α m μ, (a₁ P α m μ : ℝ) + a₂ P α m μ + a₃ P α m μ ≤ S := by
      intro P α m μ
      simpa [Pi.add_apply] using hle P α m μ
    have hS₁ : MeasurableConditionCardCondition ω S n a₁ := ⟨fun P hP => ⟨hHle_3 P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₂ P α m μ)
      have := NNReal.coe_nonneg (a₃ P α m μ); linarith⟩, hcard, differentiableOnEqExp⟩
    have hS₂ : MeasurableConditionCardCondition ω S n a₂ := ⟨fun P hP => ⟨hHle P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₁ P α m μ)
      have := NNReal.coe_nonneg (a₃ P α m μ); linarith⟩, hcard, differentiableOnEqExp⟩
    have hMvPolynomialIdentity_13 : MeasurableConditionCardCondition ω S n a₃ := ⟨fun P hP => ⟨hHle_2 P hP, fun α m μ => by
      have := hle' P α m μ; have := NNReal.coe_nonneg (a₁ P α m μ)
      have := NNReal.coe_nonneg (a₂ P α m μ); linarith⟩, hcard, differentiableOnEqExp⟩
    have hSMembership_2 : MeasurableConditionCardCondition ω S n (a₁ + a₂ + a₃) :=
      ⟨fun P hP => ⟨fun α => measurableCondition_24 (hHle_3 P hP α) (hHle P hP α) (hHle_2 P hP α), hle P⟩, hcard, differentiableOnEqExp⟩
    have hPolynomialIdentity_7 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![a₁, a₂, a₃] i = a₁ + a₂ + a₃ := by
      simp [Fin.sum_univ_three]
    have hBEqDep : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![B₁, B₂, B₃] i = B₁ + B₂ + B₃ := by
      simp [Fin.sum_univ_three]
    have hUnivEqAdd : ∑ i ∈ (Finset.univ : Finset (Fin 3)), ![e₁, e₂, e₃] i = e₁ + e₂ + e₃ := by
      simp [Fin.sum_univ_three]
    have hPowLeA : (0 : ℝ) ≤ S ^ 30 := by positivity
    have hsum := PairMemDomUpperData.SrcCompatAevalIffTgtData.mprInProof (w := w) (β := β) hreg (Finset.univ : Finset (Fin 3)) (by simp; linarith)
      (a := ![a₁, a₂, a₃]) (fun i _ => by fin_cases i <;> simpa)
      (by rw [hPolynomialIdentity_7]; exact hSMembership_2) elimSym_2 (B := ![B₁, B₂, B₃]) (e := ![e₁, e₂, e₃])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by rw [hBEqDep]; linarith) (fun i _ => by fin_cases i <;> simpa)
      (fun i _ => by fin_cases i <;> simpa)
    rw [hPolynomialIdentity_7, hBEqDep, hUnivEqAdd] at hsum
    have hinv : 1 / S ≤ 3 / S := div_le_div_of_nonneg_right (by norm_num) hS0.le
    have rangeInProof_117 := PairMemDomUpperData.SrcCompatAevalIffTgtData.cellLeExp hreg hSMembership_2 hσ elimSym_2 (fun α P hP => hq P hP α) (θ := 1) (by simp; linarith)
      (by linarith) (by linarith) hsum
    have hfunImpl : (fun P α i μ => min ((a₁ + a₂ + a₃) P α i μ) (1 : ℝ≥0)) =
        fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ) := by
      funext P α m μ
      simp [Pi.add_apply, min_comm]
    rw [hfunImpl] at rangeInProof_117
    have h31 : 3 * S ^ 30 ≤ S ^ 31 := by
      rw [pow_succ]
      nlinarith
    have h4 : 1 / S + 2 / S ≤ 4 / S := by
      rw [show 1 / S + 2 / S = 3 / S by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hS0.le
    intro X hX
    exact (rangeInProof_117 X hX).mono (by linarith) (by linarith)
  · rw [not_nonempty_iff] at hNeInProof
    intro X hX
    have primrecSuccNonneg_5 : ∀ {b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {B e : ℝ},
        w.FamilyCondition ω S n b (fun α o => lieLeNorm (w.linearIndependentMemSubmodule β) (X α o)) B e → 0 ≤ e := by
      intro b B e hb
      obtain ⟨y, f, -, rEqZero, hfe, -⟩ := hb
      exact le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (rEqZero P)) hfe
    have h2 := primrecSuccNonneg_5 (h₂ X hX)
    have h3 := primrecSuccNonneg_5 (h₃ X hX)
    have hfunImpl : (fun P α m μ => min 1 (a₁ P α m μ + a₂ P α m μ + a₃ P α m μ)) = a₁ := by
      funext P α
      exact isEmptyElim α
    rw [hfunImpl]
    have h31 : (0 : ℝ) ≤ S ^ 31 := by positivity
    have h4 : (0 : ℝ) ≤ 4 / S := by positivity
    exact (h₁ X hX).mono (by linarith) (by linarith)

end ZeroFreeHalfPlane.Field.QuantitativeImpl
