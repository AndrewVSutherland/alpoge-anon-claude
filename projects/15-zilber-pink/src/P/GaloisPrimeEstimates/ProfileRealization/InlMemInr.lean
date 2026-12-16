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

private def toFunElim (A : ℕ) (a : Fin A) : Fin A ⊕ {x : Fin A × Fin A // x.2 ≠ a} ≃ Fin A × Fin A where
  toFun := Sum.elim (fun α => (α, a)) Subtype.val
  invFun x := if h : x.2 = a then Sum.inl x.1 else Sum.inr ⟨x, h⟩
  left_inv y := by
    rcases y with α | ⟨x, hx⟩
    · simp
    · simp [hx]
  right_inv x := by
    by_cases h : x.2 = a
    · obtain ⟨α, b⟩ := x
      simp only at h
      subst h
      simp
    · simp [h]

private theorem expIdentityToFunGt_2 {A : ℕ} {D : Type} [Fintype D] [DecidableEq D] {Q : Fin A × Fin A → ℕ}
    [∀ x, NeZero (Q x)] {X : (x : Fin A × Fin A) → MixedSampleSpace → expIdentity D (Q x)} (hX : IsUniformLocal fun o x => X x o)
    (a : Fin A) : IsUniformLocal fun o (α : Fin A) => X (α, a) o := by
  let f : ((x : Fin A × Fin A) → expIdentity D (Q x)) →+ ((α : Fin A) → expIdentity D (Q (α, a))) :=
    { toFun := fun g α => g (α, a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨fun x => if h : x.2 = a then cast (congrArg (fun b => expIdentity D (Q (x.1, b))) h.symm) (c x.1) else 0, ?_⟩
    funext α
    simp [f]
  exact IsUniformLocal.comp hX (cardEqFintypeCardCardSubtype f hf)

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.inlMemInr {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n A : ℕ}
    (hA : (A : ℝ) ^ 2 ≤ S) {β : L ≃ₐ[ℚ] L} {s : Fin A → Nat.Primes → Fin A → ℕ → ℝ → ℝ≥0}
    {q : Fin A → Fin A → ℕ} [∀ a α, NeZero (q a α)] {B e : Fin A → ℝ} (hB : ∀ a, B a ≤ G)
    (hBs : ∑ a, B a ≤ G) (he : ∀ a, e a ≤ 1) (hst : ∀ a, ∀ P ∈ ω.S, ∀ α, MeasurableCondition n (s a P α))
    (hle : ∀ a P α m μ, (s a P α m μ : ℝ) ≤ 1) (elimSym_2 : w.MatrixPosCardBitsData ω S n fun x : Fin A × Fin A => q x.2 x.1)
    (h : ∀ a, w.SrcCompatAevalIffTgtData ω S n (s a) β (q a) (B a) (e a)) :
    w.SrcCompatAevalIffTgtData ω S n (fun P (x : Fin A × Fin A) => s x.2 P x.1) β (fun x : Fin A × Fin A => q x.2 x.1)
      (∑ a, B a + S ^ 31) (∑ a, e a + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hpowImpl : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ hS1 (by norm_num)
  have hzeroImpl : MeasurableCondition n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rcases Nat.eq_zero_or_pos A with rfl | hToRealEqENNReal
  · intro X _
    have h0 : (fun P (x : Fin 0 × Fin 0) => s x.2 P x.1) = 0 := by
      funext P x
      exact x.1.elim0
    rw [h0]
    refine (w.isRatExt ω hS0 n _).mono ?_ ?_
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
  have hnPImpl : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro P hP
    obtain ⟨differentiableOnEqExp, hq⟩ := elimSym_2 (⟨0, hToRealEqENNReal⟩, ⟨0, hToRealEqENNReal⟩)
    have h4 := hq P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.2.one_lt.le
    have hpos : (0 : ℝ) < (P : ℝ) ^ n := by positivity
    have memComplSingletonIff : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hle' : (P : ℝ) ^ n ≤ (q ⟨0, hToRealEqENNReal⟩ ⟨0, hToRealEqENNReal⟩ : ℝ) := by nlinarith
    have hq1Impl : (1 : ℝ) ≤ (q ⟨0, hToRealEqENNReal⟩ ⟨0, hToRealEqENNReal⟩ : ℝ) := by
      have := NeZero.pos (q ⟨0, hToRealEqENNReal⟩ ⟨0, hToRealEqENNReal⟩)
      exact_mod_cast this
    have hlq : 0 ≤ Real.log (q ⟨0, hToRealEqENNReal⟩ ⟨0, hToRealEqENNReal⟩ : ℝ) := Real.log_nonneg hq1Impl
    have hd : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.oneLeCard
    calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log (q ⟨0, hToRealEqENNReal⟩ ⟨0, hToRealEqENNReal⟩ : ℝ) := Real.log_le_log hpos hle'
      _ ≤ (Fintype.card w.D : ℝ) * Real.log (q ⟨0, hToRealEqENNReal⟩ ⟨0, hToRealEqENNReal⟩ : ℝ) := by nlinarith
      _ ≤ S := differentiableOnEqExp
  have hASImpl : (A : ℝ) ≤ S := by
    have h1 : (1 : ℝ) ≤ A := by exact_mod_cast hToRealEqENNReal
    nlinarith
  have hcard : ((Fintype.card (Fin A × Fin A) : ℕ) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  set t : Fin A → Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0 :=
    fun a P x => if x.2 = a then s a P x.1 else 0 with ht
  have hByIdentity_18 : ∀ a, MeasurableConditionCardCondition ω S n (t a) := by
    intro a
    refine ⟨fun P hP => ⟨fun x => ?_, fun x m μ => ?_⟩, hcard, hnPImpl⟩
    · by_cases hx : x.2 = a
      · simp only [ht, hx, if_true]
        exact hst a P hP x.1
      · simp only [ht, hx, if_false]
        exact hzeroImpl
    · by_cases hx : x.2 = a
      · simp only [ht, hx, if_true]
        exact (hle a P x.1 m μ).trans hS1
      · simp only [ht, hx, if_false, Pi.zero_apply, NNReal.coe_zero]
        exact hS0
  have hsum : ∑ a, t a = fun P (x : Fin A × Fin A) => s x.2 P x.1 := by
    funext P x
    simp [ht, Finset.sum_apply]
  have hstT : MeasurableConditionCardCondition ω S n (fun P (x : Fin A × Fin A) => s x.2 P x.1) :=
    ⟨fun P hP => ⟨fun x => hst x.2 P hP x.1, fun x m μ => (hle x.2 P x.1 m μ).trans hS1⟩, hcard, hnPImpl⟩
  have hlev : ∀ a, w.SrcCompatAevalIffTgtData ω S n (t a) β (fun x : Fin A × Fin A => q x.2 x.1) (B a) (e a) := by
    intro a X hX
    have h1 := h a (fun α => X (α, a)) (expIdentityToFunGt_2 hX a)
    have hsa : MeasurableConditionCardCondition ω S n (s a) :=
      ⟨fun P hP => ⟨hst a P hP, fun α m μ => (hle a P α m μ).trans hS1⟩, by simpa using hASImpl, hnPImpl⟩
    have h2 := h1.elimGt_5 hsa
      (fun (y : {x : Fin A × Fin A // x.2 ≠ a}) o => lieLeNorm (w.linearIndependentMemSubmodule β) (X y.1 o))
    have constantZeroNumberField : MeasurableConditionCardCondition ω S n (fun P => Sum.elim (s a P) (0 : {x : Fin A × Fin A // x.2 ≠ a} → ℕ → ℝ → ℝ≥0)) := by
      refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, hnPImpl⟩
      · rintro (α | y)
        · exact hst a P hP α
        · exact hzeroImpl
      · rintro (α | y) m μ
        · exact (hle a P α m μ).trans hS1
        · simpa using hS0
      · rw [Fintype.card_congr (toFunElim A a)]
        exact hcard
    have h3 := h2.reindexImpl constantZeroNumberField (toFunElim A a)
    have e1 : t a = fun P => Sum.elim (s a P) (0 : {x : Fin A × Fin A // x.2 ≠ a} → ℕ → ℝ → ℝ≥0) ∘
        (toFunElim A a).symm := by
      funext P x
      by_cases hx : x.2 = a
      · obtain ⟨α, b⟩ := x
        simp only at hx
        subst hx
        simp [ht, toFunElim]
      · simp [ht, toFunElim, hx]
    have e2 : (fun (x : Fin A × Fin A) o => lieLeNorm (w.linearIndependentMemSubmodule β) (X x o)) =
        Sum.elim (fun (α : Fin A) o => lieLeNorm (w.linearIndependentMemSubmodule β) (X (α, a) o))
          (fun (y : {x : Fin A × Fin A // x.2 ≠ a}) o => lieLeNorm (w.linearIndependentMemSubmodule β) (X y.1 o)) ∘
          (toFunElim A a).symm := by
      funext x
      by_cases hx : x.2 = a
      · obtain ⟨α, b⟩ := x
        simp only at hx
        subst hx
        simp [toFunElim]
      · simp [toFunElim, hx]
    show w.FamilyCondition ω S n (t a) (fun (x : Fin A × Fin A) o => lieLeNorm (w.linearIndependentMemSubmodule β) (X x o)) (B a) (e a)
    rw [e1, e2]
    exact h3
  have hS := PairMemDomUpperData.SrcCompatAevalIffTgtData.mprInProof hreg Finset.univ (by simpa using hASImpl) (fun a _ => hByIdentity_18 a) (by rw [hsum]; exact hstT)
    elimSym_2 (fun a _ => hB a) hBs (fun a _ => he a) (fun a _ => hlev a)
  rw [hsum] at hS
  intro X hX
  exact (hS X hX).mono (by linarith) le_rfl

end ZeroFreeHalfPlane.Field.QuantitativeImpl
