module
public import P.GaloisPrimeEstimates.ProfileRealization.HundredCoeNonneg
public import P.GaloisPrimeEstimates.ProfileRealization.Restrict
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.ProfileRealization.FinitePlaceLeInfinitePlace
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg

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

private def toFunElim_7 {σ : Type} [DecidableEq σ] (α : σ) : Unit ⊕ {γ : σ // γ ≠ α} ≃ σ where
  toFun := Sum.elim (fun _ => α) Subtype.val
  invFun γ := if h : γ = α then Sum.inl () else Sum.inr ⟨γ, h⟩
  left_inv y := by
    rcases y with u | ⟨γ, hγ⟩
    · simp
    · simp [hγ]
  right_inv γ := by
    by_cases h : γ = α
    · subst h
      simp
    · simp [h]

private theorem expIdentityToFunGt {D : Type} [Fintype D] [DecidableEq D] {σ : Type} [Fintype σ] [DecidableEq σ]
    {Q : σ → ℕ} [∀ γ, NeZero (Q γ)] {X : (γ : σ) → MixedSampleSpace → expIdentity D (Q γ)} (hX : IsUniformLocal fun o γ => X γ o) (α : σ) :
    IsUniformLocal fun o (_ : Unit) => X α o := by
  let f : ((γ : σ) → expIdentity D (Q γ)) →+ (Unit → expIdentity D (Q α)) :=
    { toFun := fun g _ => g α, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨Function.update (0 : (γ : σ) → expIdentity D (Q γ)) α (c ()), ?_⟩
    funext u
    simp [f]
  exact IsUniformLocal.comp hX (cardEqFintypeCardCardSubtype f hf)

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.sumGt_4 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ S) {s : σ → Nat.Primes → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : σ → ℝ} (hB : ∀ α, B α ≤ G) (hBs : ∑ α, B α ≤ G)
    (he : ∀ α, e α ≤ 1) (hst : ∀ α, ∀ P ∈ ω.S, MeasurableCondition n (s α P)) (hle : ∀ α P m μ, (s α P m μ : ℝ) ≤ 1)
    (elimSym_2 : w.MatrixPosCardBitsData ω S n q) (h : ∀ α, w.SrcCompatAevalIffTgtData ω S n (fun P (_ : Unit) => s α P) β (fun _ => q α) (B α) (e α)) :
    w.SrcCompatAevalIffTgtData ω S n (fun P α => s α P) β q (∑ α, B α + S ^ 31) (∑ α, e α + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hzeroImpl : MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rcases isEmpty_or_nonempty σ with valuationCondition_93 | ⟨⟨α₀⟩⟩
  · intro X _
    have h0 : (fun P (α : σ) => s α P) = 0 := by
      funext P α
      exact (IsEmpty.false α).elim
    rw [h0]
    refine (w.isRatExt ω hS0 n _).mono ?_ ?_
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
  have hnPImpl : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro P hP
    obtain ⟨differentiableOnEqExp, hq⟩ := PairMemDomUpperData.MatrixPosCardBitsData.derivationInProof w elimSym_2 α₀
    have h4 := hq P hP
    have hpos : (0 : ℝ) < (P : ℝ) ^ n := by
      have : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have memComplSingletonIff : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hle' : (P : ℝ) ^ n ≤ (q α₀ : ℝ) := by nlinarith
    calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log (q α₀ : ℝ) := Real.log_le_log hpos hle'
      _ ≤ S := differentiableOnEqExp
  set t : σ → Nat.Primes → σ → ℕ → ℝ → ℝ≥0 :=
    fun α P γ => if γ = α then s α P else 0 with ht
  have hByIdentity_18 : ∀ α, MeasurableConditionCardCondition ω S n (t α) := by
    intro α
    refine ⟨fun P hP => ⟨fun γ => ?_, fun γ m μ => ?_⟩, hσ, hnPImpl⟩
    · by_cases hγ : γ = α
      · simp only [ht, hγ, if_true]
        exact hst α P hP
      · simp only [ht, hγ, if_false]
        exact hzeroImpl
    · by_cases hγ : γ = α
      · simp only [ht, hγ, if_true]
        exact (hle α P m μ).trans hS1
      · simp only [ht, hγ, if_false, Pi.zero_apply, NNReal.coe_zero]
        exact hS0
  have hsum : ∑ α, t α = fun P (γ : σ) => s γ P := by
    funext P γ
    simp [ht, Finset.sum_apply]
  have hstT : MeasurableConditionCardCondition ω S n (fun P (α : σ) => s α P) :=
    ⟨fun P hP => ⟨fun α => hst α P hP, fun α m μ => (hle α P m μ).trans hS1⟩, hσ, hnPImpl⟩
  have hlev : ∀ α, w.SrcCompatAevalIffTgtData ω S n (t α) β q (B α) (e α) := by
    intro α X hX
    have h1 := h α (fun _ => X α) (expIdentityToFunGt hX α)
    have hsa : MeasurableConditionCardCondition ω S n (fun P (_ : Unit) => s α P) :=
      ⟨fun P hP => ⟨fun _ => hst α P hP, fun _ m μ => (hle α P m μ).trans hS1⟩, by simpa using hS1, hnPImpl⟩
    have h2 := h1.elimGt_5 hsa (fun (y : {γ : σ // γ ≠ α}) o => lieLeNorm (w.linearIndependentMemSubmodule β) (X y.1 o))
    have constantZeroNumberField : MeasurableConditionCardCondition ω S n
        (fun P => Sum.elim (fun _ : Unit => s α P) (0 : {γ : σ // γ ≠ α} → ℕ → ℝ → ℝ≥0)) := by
      refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, hnPImpl⟩
      · rintro (u | y)
        · exact hst α P hP
        · exact hzeroImpl
      · rintro (u | y) m μ
        · exact (hle α P m μ).trans hS1
        · simpa using hS0
      · rw [Fintype.card_congr (toFunElim_7 α)]
        exact hσ
    have h3 := h2.reindexImpl constantZeroNumberField (toFunElim_7 α)
    have e1 : t α = fun P => Sum.elim (fun _ : Unit => s α P) (0 : {γ : σ // γ ≠ α} → ℕ → ℝ → ℝ≥0) ∘
        (toFunElim_7 α).symm := by
      funext P γ
      by_cases hγ : γ = α
      · subst hγ
        simp [ht, toFunElim_7]
      · simp [ht, toFunElim_7, hγ]
    have e2 : (fun (γ : σ) o => lieLeNorm (w.linearIndependentMemSubmodule β) (X γ o)) = Sum.elim (fun (_ : Unit) o => lieLeNorm (w.linearIndependentMemSubmodule β) (X α o))
        (fun (y : {γ : σ // γ ≠ α}) o => lieLeNorm (w.linearIndependentMemSubmodule β) (X y.1 o)) ∘ (toFunElim_7 α).symm := by
      funext γ
      by_cases hγ : γ = α
      · subst hγ
        simp [toFunElim_7]
      · simp [toFunElim_7, hγ]
    rw [e1, e2]
    exact h3
  have hS := PairMemDomUpperData.SrcCompatAevalIffTgtData.mprInProof hreg Finset.univ (by simpa using hσ) (fun α _ => hByIdentity_18 α) (by rw [hsum]; exact hstT)
    elimSym_2 (fun α _ => hB α) hBs (fun α _ => he α) (fun α _ => hlev α)
  rw [hsum] at hS
  intro X hX
  exact (hS X hX).mono (by linarith [pow_le_pow_right₀ hS1 (show 30 ≤ 31 by norm_num)]) le_rfl

end ZeroFreeHalfPlane.Field.QuantitativeImpl
