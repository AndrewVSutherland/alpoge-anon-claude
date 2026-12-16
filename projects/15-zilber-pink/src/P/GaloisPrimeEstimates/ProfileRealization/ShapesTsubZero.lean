module
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

section Shapes
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

omit [DecidableEq σ] in
theorem MeasurableConditionCardCondition.split {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : MeasurableConditionCardCondition ω S n a)
    (hσ : 2 * (Fintype.card σ : ℝ) ≤ S) (θ : ℝ≥0) :
    MeasurableConditionCardCondition ω S n fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ) := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_⟩
  · rintro (α | α)
    exacts [((ha.1 P hP).1 α).measurableConditionGtMin θ, ((ha.1 P hP).1 α).subIdentity_16 θ]
  · rintro (α | α) m μ
    · exact (NNReal.coe_le_coe.2 (min_le_left _ _)).trans ((ha.1 P hP).2 α m μ)
    · exact (NNReal.coe_le_coe.2 tsub_le_self).trans ((ha.1 P hP).2 α m μ)
  · refine ⟨?_, ha.2.2⟩
    simp only [Fintype.card_sum, Nat.cast_add]
    linarith

omit [DecidableEq σ] [DecidableEq σ'] in
theorem MeasurableConditionCardCondition.swap {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (h : MeasurableConditionCardCondition ω S n fun P => Sum.elim (a P) (a' P)) :
    MeasurableConditionCardCondition ω S n fun P => Sum.elim (a' P) (a P) := by
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_⟩
  · rintro (α | α)
    exacts [(h.1 P hP).1 (Sum.inr α), (h.1 P hP).1 (Sum.inl α)]
  · rintro (α | α) m μ
    exacts [(h.1 P hP).2 (Sum.inr α) m μ, (h.1 P hP).2 (Sum.inl α) m μ]
  · refine ⟨?_, h.2.2⟩
    have := h.2.1
    simp only [Fintype.card_sum, Nat.cast_add] at this ⊢
    linarith

omit [DecidableEq σ] [DecidableEq σ'] in
theorem MeasurableConditionCardCondition.fromColsGt {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (h : MeasurableConditionCardCondition ω S n fun P => Sum.elim (a P) (a' P)) :
    MeasurableConditionCardCondition ω S n a := by
  refine ⟨fun P hP => ⟨fun α => (h.1 P hP).1 (Sum.inl α), fun α m μ => (h.1 P hP).2 (Sum.inl α) m μ⟩, ?_, h.2.2⟩
  have := h.2.1
  simp only [Fintype.card_sum, Nat.cast_add] at this
  have : (0 : ℝ) ≤ Fintype.card σ' := Nat.cast_nonneg _
  linarith

private theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.swap {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : MeasurableConditionCardCondition ω S n fun P => Sum.elim (a P) (a' P)) {q : σ → ℕ}
    {q' : σ' → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.SrcCompatAevalIffTgtData ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim q q') B e) :
    w.SrcCompatAevalIffTgtData ω S n (fun P => Sum.elim (a' P) (a P)) (Sum.elim q' q) B e := by
  have h1 := (h.primesInProof_4 (q' := fun x => Sum.elim q' q (Equiv.sumComm σ σ' x))
    (by funext x; rcases x with x | x <;> rfl)).reindexImpl hst (Equiv.sumComm σ σ')
  exact h1.primesInProof_3 fun P _ => by funext x; rcases x with x | x <;> rfl

end Shapes

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.powGtCardBound {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) {n r : ℕ}
    {a : Nat.Primes → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, MeasurableCondition n (a P))
    (hnPImpl : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) {t : ℝ≥0} (ht : 2 * (t : ℝ) ≤ S)
    (hr : 2 * (2 : ℝ) ^ (r + 1) ≤ S) {Q₀ Q₁ Q₂ : ℕ} [NeZero Q₀] [NeZero Q₁] [NeZero Q₂]
    (inrInProof_38 : MatrixPosCardBitsData ω S n fun _ : Unit => Q₀) (hQ₁ : MatrixPosCardBitsData ω S n fun _ : Unit => Q₁)
    (hQ₂ : MatrixPosCardBitsData ω S n fun _ : Unit => Q₂) (h01Impl : (Q₁ : ℝ) * S ^ 20 ≤ Q₀) (h12 : (Q₂ : ℝ) * S ^ 20 ≤ Q₁)
    {B e : ℝ} (hB : B + 2 * S ^ 30 ≤ G) (he : e + 2 / S ≤ 1)
    (h : w.SrcCompatAevalIffTgtData ω S n (fun P (β : Fin (2 ^ r)) m μ => cardBound_2 (2 * t) β (a P m μ)) (fun _ => Q₀) B e) :
    w.SrcCompatAevalIffTgtData ω S n (fun P (k : Fin (2 ^ (r + 1))) m μ => cardBound_2 t k (a P m μ)) (fun _ => Q₂)
      (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hValueNonneg_28 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have hG : (0 : ℝ) ≤ G := le_trans (by positivity) hreg.2.1
  have hPowLeA : (0 : ℝ) ≤ S ^ 30 := by positivity
  have hToSubringIdentity : (0 : ℝ) ≤ 1 / S := by positivity
  have hpr : (2 : ℝ) ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
  have hinv2 : 2 / S = 1 / S + 1 / S := by ring
  have hByIdentity_29 : 3 / S = 1 / S + 1 / S + 1 / S := by ring
  have hp0 : (0 : ℝ) < 2 ^ r := by positivity
  have ht0Impl : (0 : ℝ) ≤ t := t.2
  have logHeightBound : ∀ x : ℝ≥0, x ≤ 2 * t → (x : ℝ) ≤ S := fun x hx =>
    (NNReal.coe_le_coe.2 hx).trans (by push_cast; linarith)
  have h2t : t ≤ 2 * t := by
    rw [two_mul]
    exact le_add_self
  have hNotIdentity : (Q₂ : ℝ) * S ^ 20 ≤ Q₀ := by
    have : (Q₁ : ℝ) ≤ Q₁ * S ^ 20 := le_mul_of_one_le_right (Nat.cast_nonneg _) hValueNonneg_28
    linarith
  have hF : MeasurableConditionCardCondition ω S n fun P (β : Fin (2 ^ r)) m μ => cardBound_2 (2 * t) β (a P m μ) := by
    refine ⟨fun P hP => ⟨fun β => (ha P hP).cardBound_2 _ _, fun β m μ => logHeightBound _ (stepBoundInProof_4 _ _ _)⟩, ?_, hnPImpl⟩
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have h1 := h.split hreg hF (by simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (qGt_2 inrInProof_38 _) (qGt_2 hQ₁ _) (fun _ => h01Impl) (θ := t) (by linarith) (by linarith) (by linarith)
  have hF₁ : MeasurableConditionCardCondition ω S n fun P => Sum.elim (fun (β : Fin (2 ^ r)) m μ => min (cardBound_2 (2 * t) β (a P m μ)) t)
      (fun (β : Fin (2 ^ r)) m μ => cardBound_2 (2 * t) β (a P m μ) - t) := by
    refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, hnPImpl⟩
    · rintro (β | β)
      exacts [((ha P hP).cardBound_2 _ _).measurableConditionGtMin t, ((ha P hP).cardBound_2 _ _).subIdentity_16 t]
    · rintro (β | β) m μ
      · exact logHeightBound _ ((min_le_right _ _).trans h2t)
      · exact logHeightBound _ (tsub_le_self.trans (stepBoundInProof_4 _ _ _))
    · simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      linarith
  have h2 := h1.split hreg hF₁
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (elimInProof_32 (qGt_2 inrInProof_38 _) (qGt_2 hQ₁ _)) (qGt_2 hQ₂ _)
    (by rintro (x | x); exacts [hNotIdentity, h12]) (θ := 0) (by simp; linarith) (by linarith) (by linarith)
  have hCardEqBy_10 := hF₁.split
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith) 0
  have h4 := h2.swap hCardEqBy_10
  have h5 := h4.drop hreg hCardEqBy_10.swap (elimInProof_32 (qGt_2 hQ₂ _) (elimInProof_32 (qGt_2 inrInProof_38 _) (qGt_2 hQ₁ _)))
    (by linarith) (by linarith)
  have h6Impl := h5.reindexImpl hCardEqBy_10.swap.fromColsGt (equivOfBijective_3 r) (q' := fun _ => Q₂)
  have key : ∀ P (x : Fin (2 ^ r) ⊕ Fin (2 ^ r)) m μ,
      Sum.elim (fun (β : Fin (2 ^ r)) m μ => min (cardBound_2 (2 * t) β (a P m μ)) t)
        (fun (β : Fin (2 ^ r)) m μ => cardBound_2 (2 * t) β (a P m μ) - t) x m μ - 0 =
        cardBound_2 t (equivOfBijective_3 r x) (a P m μ) := by
    rintro P (β | β) m μ
    · simp only [Sum.elim_inl, tsub_zero]
      rw [inlEqMul, minEqCardBound]
    · simp only [Sum.elim_inr, tsub_zero]
      rw [inrEqAdd, cardBoundIdentity_2]
  have h7 := h6Impl.primesInProof_3 (b := fun P (k : Fin (2 ^ (r + 1))) m μ => cardBound_2 t k (a P m μ)) fun P _ => by
    funext k m μ
    exact (key P ((equivOfBijective_3 r).symm k) m μ).trans (by rw [Equiv.apply_symm_apply])
  exact h7.mono (by linarith) (by linarith)

end ZeroFreeHalfPlane
