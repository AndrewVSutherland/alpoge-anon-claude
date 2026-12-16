module
public import P.GaloisPrimeEstimates.ProfileRealization.Split
public import P.GaloisPrimeEstimates.ProfileRealization.FamilyConditionDrop
public import P.GaloisPrimeEstimates.ProfileRealization.HundredCoeNonneg
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex3
public import P.GaloisPrimeEstimates.ProfileRealization.LamMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]


private theorem propextEqSymmApplyGt_2 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (e : Γ ≃ Δ) :
    IsUniformLocal fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

private theorem measurableConditionGtMin_3 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (θ : ℝ≥0) :
    MeasurableCondition n fun i μ => min (a i μ) θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).min measurable_const, ⟨B, fun m μ => (min_le_left _ _).trans (hB m μ)⟩,
    fun m μ => min_le_min_right _ (hd m μ), fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

private theorem measurableConditionGtSub {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (θ : ℝ≥0) :
    MeasurableCondition n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hd m μ) _, fun m hm' => ?_⟩
  funext μ; simp [hz m hm']

omit [DecidableEq σ] in
private theorem elimGt_22 {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hx : MeasurableConditionCardCondition ω S n x)
    (hy : MeasurableConditionCardCondition ω S n y) (hc : (Fintype.card σ : ℝ) + Fintype.card σ' ≤ S) :
    MeasurableConditionCardCondition ω S n fun P => Sum.elim (x P) (y P) := by
  refine ⟨fun P hP => ⟨fun γ => ?_, fun γ m μ => ?_⟩, ?_, hx.2.2⟩
  · cases γ with
    | inl α => exact (hx.1 P hP).1 α
    | inr α => exact (hy.1 P hP).1 α
  · cases γ with
    | inl α => exact (hx.1 P hP).2 α m μ
    | inr α => exact (hy.1 P hP).2 α m μ
  · rw [Fintype.card_sum]; push_cast; exact hc

omit [DecidableEq σ] in
private theorem minGt_3 {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : MeasurableConditionCardCondition ω S n a) (θ : ℝ≥0) : MeasurableConditionCardCondition ω S n fun P α i μ => min (a P α i μ) θ :=
  ⟨fun P hP => ⟨fun α => measurableConditionGtMin_3 ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [DecidableEq σ] in
private theorem subGt_9 {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : MeasurableConditionCardCondition ω S n a) (θ : ℝ≥0) : MeasurableConditionCardCondition ω S n fun P α i μ => a P α i μ - θ :=
  ⟨fun P hP => ⟨fun α => measurableConditionGtSub ((ha.1 P hP).1 α) θ,
    fun α m μ => (NNReal.coe_le_coe.mpr tsub_le_self).trans ((ha.1 P hP).2 α m μ)⟩, ha.2.1, ha.2.2⟩

omit [Fintype σ] [DecidableEq σ] in
private theorem elimInProof_29 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ' : Type} {q : σ → ℕ} {q' : σ' → ℕ}
    (hq : w.MatrixPosCardBitsData ω S n q) (hq' : w.MatrixPosCardBitsData ω S n q') : w.MatrixPosCardBitsData ω S n (Sum.elim q q') := fun γ => by
  cases γ with
  | inl α => exact hq α
  | inr α => exact hq' α

private theorem elimGt_21 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {σ' : Type} [Fintype σ'] [DecidableEq σ']
    {x : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {y : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hst : MeasurableConditionCardCondition ω S n fun P => Sum.elim (x P) (y P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.SrcCompatAevalIffTgtData ω S n (fun P => Sum.elim (x P) (y P)) β (Sum.elim q q') B e) :
    w.SrcCompatAevalIffTgtData ω S n (fun P => Sum.elim (y P) (x P)) β (Sum.elim q' q) B e := by
  intro X hX
  let equivPerm : ((γ : σ' ⊕ σ) → expIdentity w.D (Sum.elim q' q γ)) ≃ ((γ : σ ⊕ σ') → expIdentity w.D (Sum.elim q q' γ)) :=
    { toFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      invFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      left_inv := fun c => by funext γ; cases γ <;> rfl
      right_inv := fun c => by funext γ; cases γ <;> rfl }
  let Y : (γ : σ ⊕ σ') → MixedSampleSpace → expIdentity w.D (Sum.elim q q' γ) := fun γ o => equivPerm (fun δ => X δ o) γ
  have hY : IsUniformLocal fun o γ => Y γ o := propextEqSymmApplyGt_2 hX equivPerm
  have h1 := (h Y hY).reindexImpl hst (Equiv.sumComm σ σ')
  have e1 : (fun P => Sum.elim (y P) (x P)) = fun P => Sum.elim (x P) (y P) ∘ (Equiv.sumComm σ σ').symm := by
    funext P γ; cases γ <;> rfl
  have e2 : (fun γ o => lieLeNorm (w.linearIndependentMemSubmodule β) (X γ o)) =
      (fun γ o => lieLeNorm (w.linearIndependentMemSubmodule β) (Y γ o)) ∘ (Equiv.sumComm σ σ').symm := by
    funext γ; cases γ <;> rfl
  rw [e1, e2]; exact h1

private theorem hBHe {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a) (hb : MeasurableConditionCardCondition ω S n b) (hab : MeasurableConditionCardCondition ω S n (a + b))
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.MatrixPosCardBitsData ω S n q) {B B' e e' : ℝ} (hB : B ≤ G)
    (hB' : B' ≤ G) (he : e ≤ 1) (heImpl : e' ≤ 1) (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) (h' : w.SrcCompatAevalIffTgtData ω S n b β q B' e') :
    w.SrcCompatAevalIffTgtData ω S n (a + b) β q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact PairMemDomUpperData.FamilyCondition.add hreg (lamMatrix w hS hreg.2.1 ha hq hX) (lamMatrix w hS hreg.2.1 hb hq hX)
    (lamMatrix w hS hreg.2.1 hab hq hX) hB hB' he heImpl (h X hX) (h' X hX)

private theorem oneLePow_11 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) :
    1 ≤ S ∧ S ^ 30 ≤ G ∧ 1 / S ≤ 1 ∧ 0 ≤ G := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hPowBound_74 : S ^ 30 ≤ S ^ 50 := pow_le_pow_right₀ hS (by norm_num)
  have hG := hreg.1.2.1
  refine ⟨hS, hPowBound_74.trans hG, by rw [div_le_one (by linarith)]; exact hS, ?_⟩
  have : (0 : ℝ) ≤ S ^ 50 := by positivity
  linarith

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.cellLeExp {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.MatrixPosCardBitsData ω S n q)
    (realInProof_66 : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) :
    w.SrcCompatAevalIffTgtData ω S n (fun P α i μ => min (a P α i μ) θ) β q (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, hPowBound_74, hS', hG0Impl⟩ := oneLePow_11 hreg
  have hS0 : (0 : ℝ) < S := by linarith
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra hNeInProof
    rw [Finset.not_nonempty_iff_eq_empty] at hNeInProof
    have := ω.expLeAdd
    simp [hNeInProof] at this
  have hValueNonneg_28 : (0 : ℝ) < S ^ 20 := by positivity
  let q' : σ → ℕ := fun α => ⌊(q α : ℝ) / S ^ 20⌋₊
  have hLeCeilIdentity_2 : ∀ α, ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q' α := by
    intro α P hP
    have h8Impl := realInProof_66 α P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have hSumMemRange : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ hP1
    have hPowEqOneLePow_27 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hlt := Nat.lt_floor_add_one ((q α : ℝ) / S ^ 20)
    have hOrderBound : S ^ 40 = S ^ 20 * S ^ 20 := by ring
    have hdivImpl : 8 * (P : ℝ) ^ n * S ^ 20 ≤ (q α : ℝ) / S ^ 20 := by
      rw [le_div_iff₀ hValueNonneg_28]; nlinarith
    have h1 : 1 ≤ (P : ℝ) ^ n * S ^ 20 := by nlinarith
    have : (q' α : ℝ) = (⌊(q α : ℝ) / S ^ 20⌋₊ : ℝ) := rfl
    linarith
  have hPosOfNeZeroIdentity_2 : ∀ α, (0 : ℝ) < q' α := fun α => by
    have h := hLeCeilIdentity_2 α P₀ hP₀
    have : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast P₀.prop.pos
    have : 0 < 4 * (P₀ : ℝ) ^ n * S ^ 20 := by positivity
    linarith
  have : ∀ α, NeZero (q' α) := fun α => ⟨fun h0 => by have := hPosOfNeZeroIdentity_2 α; rw [h0, Nat.cast_zero] at this; linarith⟩
  have hqqImpl : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α := fun α => by
    have := Nat.floor_le (a := (q α : ℝ) / S ^ 20) (by positivity)
    exact (le_div_iff₀ hValueNonneg_28).mp this
  have hq' : w.MatrixPosCardBitsData ω S n q' := fun α => by
    refine ⟨?_, hLeCeilIdentity_2 α⟩
    have hle : (q' α : ℝ) ≤ q α := by
      have := hqqImpl α
      have : (q' α : ℝ) ≤ (q' α : ℝ) * S ^ 20 := le_mul_of_one_le_right (hPosOfNeZeroIdentity_2 α).le (one_le_pow₀ hS1)
      linarith
    have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (hPosOfNeZeroIdentity_2 α) hle) hd).trans (hq α).1
  have hspImpl := PairMemDomUpperData.SrcCompatAevalIffTgtData.split hreg ha hσ hq hq' hqqImpl hθ (by linarith) (by linarith) h
  have hst := elimGt_22 (minGt_3 ha θ) (subGt_9 ha θ) (by linarith)
  have hd := PairMemDomUpperData.SrcCompatAevalIffTgtData.drop hreg (a := fun P α i μ => min (a P α i μ) θ) (a' := fun P α i μ => a P α i μ - θ) hst
    (elimInProof_29 hq hq') (by linarith) (by linarith) hspImpl
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.aevalEqRange {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : w.MatrixPosCardBitsData ω S n q) (hq' : w.MatrixPosCardBitsData ω S n q') (hqqImpl : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S)
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) :
    w.SrcCompatAevalIffTgtData ω S n (fun P α i μ => a P α i μ - θ) β q' (B + 2 * S ^ 30) (e + 2 / S) := by
  obtain ⟨hS1, hPowBound_74, hS', hG0Impl⟩ := oneLePow_11 hreg
  have hspImpl := PairMemDomUpperData.SrcCompatAevalIffTgtData.split hreg ha hσ hq hq' hqqImpl hθ (by linarith) (by linarith) h
  have hMulMemAdjoin := elimGt_21 (elimGt_22 (minGt_3 ha θ) (subGt_9 ha θ) (by linarith)) hspImpl
  have hst := elimGt_22 (subGt_9 ha θ) (minGt_3 ha θ) (by linarith)
  have hd := PairMemDomUpperData.SrcCompatAevalIffTgtData.drop hreg (a := fun P α i μ => a P α i μ - θ) (a' := fun P α i μ => min (a P α i μ) θ) hst
    (elimInProof_29 hq' hq) (by linarith) (by linarith) hMulMemAdjoin
  have e1 : B + 2 * S ^ 30 = B + S ^ 30 + S ^ 30 := by ring
  have e2 : e + 2 / S = e + 1 / S + 1 / S := by ring
  rw [e1, e2]; exact hd

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.restrictImpl_2 {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {β : L ≃ₐ[ℚ] L} {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (hq : w.MatrixPosCardBitsData ω S n q) (hq' : w.MatrixPosCardBitsData ω S n q') (hqqImpl : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {B e : ℝ} (hB : B ≤ G)
    (he : e ≤ 1) (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) : w.SrcCompatAevalIffTgtData ω S n a β q' (B + 2 * S ^ 30) (e + 2 / S) := by
  have hc := PairMemDomUpperData.SrcCompatAevalIffTgtData.aevalEqRange hreg ha hσ hq hq' hqqImpl (θ := 0) (by rw [NNReal.coe_zero]; linarith [hreg.1.1]) hB he h
  simpa only [tsub_zero] using hc

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.algebraicIndependentAlgebraic {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a)
    (hb : MeasurableConditionCardCondition ω S n b) (hab : MeasurableConditionCardCondition ω S n (a + b)) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.MatrixPosCardBitsData ω S n q) (realInProof_66 : ∀ α, ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q α)
    {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (htargetInProof : B + B' + S ^ 30 ≤ G) (he : e ≤ 1) (heImpl : e' ≤ 1)
    (hee : e + e' + 1 / S ≤ 1) (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) (h' : w.SrcCompatAevalIffTgtData ω S n b β q B' e') :
    w.SrcCompatAevalIffTgtData ω S n (fun P α i μ => min (a P α i μ + b P α i μ) 1) β q (B + B' + 3 * S ^ 30) (e + e' + 3 / S) := by
  obtain ⟨hS1, hPowBound_74, hS', hG0Impl⟩ := oneLePow_11 hreg
  have hs := hBHe hreg ha hb hab hq hB hB' he heImpl h h'
  have hm := PairMemDomUpperData.SrcCompatAevalIffTgtData.cellLeExp hreg hab hσ hq realInProof_66 (θ := 1) (by rw [NNReal.coe_one]; exact hS1) htargetInProof hee hs
  have e1 : B + B' + 3 * S ^ 30 = B + B' + S ^ 30 + 2 * S ^ 30 := by ring
  have e2 : e + e' + 3 / S = e + e' + 1 / S + 2 / S := by ring
  rw [e1, e2]; exact hm

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.add {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a)
    (hb : MeasurableConditionCardCondition ω S n b) (hab : MeasurableConditionCardCondition ω S n (a + b)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.MatrixPosCardBitsData ω S n q) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (heImpl : e' ≤ 1)
    (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) (h' : w.SrcCompatAevalIffTgtData ω S n b β q B' e') :
    w.SrcCompatAevalIffTgtData ω S n (a + b) β q (B + B' + S ^ 30) (e + e' + 1 / S) := by
  exact hBHe hreg ha hb hab hq hB hB' he heImpl h h'

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.smul {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a) {c : ℝ≥0}
    (hc : (c : ℝ) ≤ S) (hca : MeasurableConditionCardCondition ω S n (c • a)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hq : w.MatrixPosCardBitsData ω S n q) {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : w.SrcCompatAevalIffTgtData ω S n a β q B e) :
    w.SrcCompatAevalIffTgtData ω S n (c • a) β q (c * B) (c * e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact PairMemDomUpperData.FamilyCondition.smul hreg (lamMatrix w hS hreg.2.1 ha hq hX) hc (lamMatrix w hS hreg.2.1 hca hq hX) hB he hce
    (h X hX)

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.mprInProof {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i ∈ s, MeasurableConditionCardCondition ω S n (a i)) (hsum : MeasurableConditionCardCondition ω S n (∑ i ∈ s, a i)) {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : w.MatrixPosCardBitsData ω S n q) {B e : ι → ℝ} (hB : ∀ i ∈ s, B i ≤ G)
    (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1) (h : ∀ i ∈ s, w.SrcCompatAevalIffTgtData ω S n (a i) β q (B i) (e i)) :
    w.SrcCompatAevalIffTgtData ω S n (∑ i ∈ s, a i) β q (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  intro X hX
  exact PairMemDomUpperData.FamilyCondition.mprInProof hreg s hs (fun i hi => lamMatrix w hS hreg.2.1 (ha i hi) hq hX)
    (lamMatrix w hS hreg.2.1 hsum hq hX) hB hBs he (fun i hi => h i hi X hX)

end ZeroFreeHalfPlane.Field.QuantitativeImpl
