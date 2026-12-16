module
public import P.GaloisPrimeEstimates.TowerConstants.CoeNonnegPrimes
public import P.GaloisPrimeEstimates.TowerConstants.Restrict
public import P.GaloisPrimeEstimates.TowerConstants.PrimesIsRatConditionMono
public import P.GaloisPrimeEstimates.TowerConstants.FinitePlaceLeInfinitePlace

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def toFunElim_11 {σ : Type} [DecidableEq σ] (α : σ) : Unit ⊕ {β : σ // β ≠ α} ≃ σ where
  toFun := Sum.elim (fun _ => α) Subtype.val
  invFun β := if h : β = α then Sum.inl () else Sum.inr ⟨β, h⟩
  left_inv y := by
    rcases y with u | ⟨β, hβ⟩
    · simp
    · simp [hβ]
  right_inv β := by
    by_cases h : β = α
    · subst h
      simp
    · simp [h]

theorem evalAddMonoidHomZMod_2 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ β, NeZero (Q β)]
    {X : (β : σ) → MixedSampleSpace → ZMod (Q β)} (hX : IsUniformLocal fun o β => X β o) (α : σ) :
    IsUniformLocal fun o (_ : Unit) => X α o := by
  let f : ((β : σ) → ZMod (Q β)) →+ (Unit → ZMod (Q α)) :=
    { toFun := fun g _ => g α, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨Function.update (0 : (β : σ) → ZMod (Q β)) α (c ()), ?_⟩
    funext u
    simp [f]
  exact IsUniformLocal.comp hX (cardEqFintypeCardCardSubtype f hf)

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.sumGt_4 {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ S) {s : σ → Nat.Primes → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : σ → ℝ} (hB : ∀ α, B α ≤ G) (hBs : ∑ α, B α ≤ G)
    (he : ∀ α, e α ≤ 1) (hst : ∀ α, ∀ P ∈ ω.S, MeasurableCondition n (s α P)) (hle : ∀ α P m μ, (s α P m μ : ℝ) ≤ 1)
    (elimSym_2 : MatrixPosCardBitsData ω S n q) (h : ∀ α, w.SrcCompatAevalIffTgtData ω S n (fun P (_ : Unit) => s α P) (fun _ => q α) (B α) (e α)) :
    w.SrcCompatAevalIffTgtData ω S n (fun P α => s α P) q (∑ α, B α + S ^ 31) (∑ α, e α + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hpowImpl : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ hS1 (by norm_num)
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
    obtain ⟨differentiableOnEqExp, hq⟩ := elimSym_2 α₀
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
    fun α P β => if β = α then s α P else 0 with ht
  have hByIdentity_18 : ∀ α, MeasurableConditionCardCondition ω S n (t α) := by
    intro α
    refine ⟨fun P hP => ⟨fun β => ?_, fun β m μ => ?_⟩, hσ, hnPImpl⟩
    · by_cases hβ : β = α
      · simp only [ht, hβ, if_true]
        exact hst α P hP
      · simp only [ht, hβ, if_false]
        exact hzeroImpl
    · by_cases hβ : β = α
      · simp only [ht, hβ, if_true]
        exact (hle α P m μ).trans hS1
      · simp only [ht, hβ, if_false, Pi.zero_apply, NNReal.coe_zero]
        exact hS0
  have hsum : ∑ α, t α = fun P (β : σ) => s β P := by
    funext P β
    simp [ht, Finset.sum_apply]
  have hstT : MeasurableConditionCardCondition ω S n (fun P (α : σ) => s α P) :=
    ⟨fun P hP => ⟨fun α => hst α P hP, fun α m μ => (hle α P m μ).trans hS1⟩, hσ, hnPImpl⟩
  have hlev : ∀ α, w.SrcCompatAevalIffTgtData ω S n (t α) q (B α) (e α) := by
    intro α X hX
    have h1 := h α (fun _ => X α) (evalAddMonoidHomZMod_2 hX α)
    have hsa : MeasurableConditionCardCondition ω S n (fun P (_ : Unit) => s α P) :=
      ⟨fun P hP => ⟨fun _ => hst α P hP, fun _ m μ => (hle α P m μ).trans hS1⟩, by simpa using hS1, hnPImpl⟩
    have h2 := h1.elimGt_5 hsa (fun y : {β : σ // β ≠ α} => lieLeNorm (X y.1))
    have constantZeroNumberField : MeasurableConditionCardCondition ω S n
        (fun P => Sum.elim (fun _ : Unit => s α P) (0 : {β : σ // β ≠ α} → ℕ → ℝ → ℝ≥0)) := by
      refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, hnPImpl⟩
      · rintro (u | y)
        · exact hst α P hP
        · exact hzeroImpl
      · rintro (u | y) m μ
        · exact (hle α P m μ).trans hS1
        · simpa using hS0
      · rw [Fintype.card_congr (toFunElim_11 α)]
        exact hσ
    have h3 := h2.reindexImpl constantZeroNumberField (toFunElim_11 α)
    have e1 : t α = fun P => Sum.elim (fun _ : Unit => s α P) (0 : {β : σ // β ≠ α} → ℕ → ℝ → ℝ≥0) ∘
        (toFunElim_11 α).symm := by
      funext P β
      by_cases hβ : β = α
      · subst hβ
        simp [ht, toFunElim_11]
      · simp [ht, toFunElim_11, hβ]
    have e2 : (fun β : σ => lieLeNorm (X β)) = Sum.elim (fun _ : Unit => lieLeNorm (X α))
        (fun y : {β : σ // β ≠ α} => lieLeNorm (X y.1)) ∘ (toFunElim_11 α).symm := by
      funext β
      by_cases hβ : β = α
      · subst hβ
        simp [toFunElim_11]
      · simp [toFunElim_11, hβ]
    rw [e1, e2]
    exact h3
  have hS := PairMemDomUpperData.SrcCompatAevalIffTgtData.mprInProof hreg Finset.univ (by simpa using hσ) (fun α _ => hByIdentity_18 α) (by rw [hsum]; exact hstT)
    elimSym_2 (fun α _ => hB α) hBs (fun α _ => he α) (fun α _ => hlev α)
  rw [hsum] at hS
  intro X hX
  exact (hS X hX).mono (by linarith) le_rfl

end ZeroFreeHalfPlane
