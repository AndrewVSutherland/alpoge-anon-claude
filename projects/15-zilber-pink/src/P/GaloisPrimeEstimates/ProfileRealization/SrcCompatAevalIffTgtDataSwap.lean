module
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtDataMono
public import P.GaloisPrimeEstimates.ProfileRealization.Reindex
public import P.GaloisPrimeEstimates.ProfileRealization.ShapesTsubZero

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

section Shapes
variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

private theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.swap {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0}
    (hst : MeasurableConditionCardCondition ω S n fun P => Sum.elim (a P) (a' P)) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} {q' : σ' → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ}
    (h : w.SrcCompatAevalIffTgtData ω S n (fun P => Sum.elim (a P) (a' P)) β (Sum.elim q q') B e) :
    w.SrcCompatAevalIffTgtData ω S n (fun P => Sum.elim (a' P) (a P)) β (Sum.elim q' q) B e := by
  have h1 := (h.primesInProof_4 (q' := fun x => Sum.elim q' q (Equiv.sumComm σ σ' x))
    (by funext x; rcases x with x | x <;> rfl)).reindexImpl hst (Equiv.sumComm σ σ')
  exact h1.primesInProof_3 fun P _ => by funext x; rcases x with x | x <;> rfl

end Shapes

theorem PairMemDomUpperData.SrcCompatAevalIffTgtData.powGtCardBound {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {n r : ℕ}
    {a : Nat.Primes → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, MeasurableCondition n (a P))
    (hnPImpl : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) {t : ℝ≥0} (ht : 2 * (t : ℝ) ≤ S)
    (hr : 2 * (2 : ℝ) ^ (r + 1) ≤ S) {Q₀ Q₁ Q₂ : ℕ} [NeZero Q₀] [NeZero Q₁] [NeZero Q₂]
    (inrInProof_38 : w.MatrixPosCardBitsData ω S n fun _ : Unit => Q₀) (hQ₁ : w.MatrixPosCardBitsData ω S n fun _ : Unit => Q₁)
    (hQ₂ : w.MatrixPosCardBitsData ω S n fun _ : Unit => Q₂) (h01Impl : (Q₁ : ℝ) * S ^ 20 ≤ Q₀) (h12 : (Q₂ : ℝ) * S ^ 20 ≤ Q₁)
    {B e : ℝ} (hB : B + 2 * S ^ 30 ≤ G) (he : e + 2 / S ≤ 1) {β : L ≃ₐ[ℚ] L}
    (h : w.SrcCompatAevalIffTgtData ω S n (fun P (j : Fin (2 ^ r)) m μ => cardBound_2 (2 * t) j (a P m μ)) β (fun _ => Q₀) B e) :
    w.SrcCompatAevalIffTgtData ω S n (fun P (k : Fin (2 ^ (r + 1))) m μ => cardBound_2 t k (a P m μ)) β (fun _ => Q₂)
      (B + 3 * S ^ 30) (e + 3 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hValueNonneg_28 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have hG : (0 : ℝ) ≤ G := le_trans (by positivity) hreg.1.2.1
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
  have hF : MeasurableConditionCardCondition ω S n fun P (j : Fin (2 ^ r)) m μ => cardBound_2 (2 * t) j (a P m μ) := by
    refine ⟨fun P hP => ⟨fun j => (ha P hP).cardBound_2 _ _, fun j m μ => logHeightBound _ (stepBoundInProof_4 _ _ _)⟩, ?_, hnPImpl⟩
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have h1 := h.split hreg hF (by simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (ZeroFreeHalfPlane.Field.QuantitativeImpl.qGt_2 inrInProof_38 _) (ZeroFreeHalfPlane.Field.QuantitativeImpl.qGt_2 hQ₁ _) (fun _ => h01Impl) (θ := t) (by linarith)
    (by linarith) (by linarith)
  have hF₁ : MeasurableConditionCardCondition ω S n fun P => Sum.elim (fun (j : Fin (2 ^ r)) m μ => min (cardBound_2 (2 * t) j (a P m μ)) t)
      (fun (j : Fin (2 ^ r)) m μ => cardBound_2 (2 * t) j (a P m μ) - t) := by
    refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, hnPImpl⟩
    · rintro (j | j)
      exacts [((ha P hP).cardBound_2 _ _).measurableConditionGtMin t, ((ha P hP).cardBound_2 _ _).subIdentity_16 t]
    · rintro (j | j) m μ
      · exact logHeightBound _ ((min_le_right _ _).trans h2t)
      · exact logHeightBound _ (tsub_le_self.trans (stepBoundInProof_4 _ _ _))
    · simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      linarith
  have h2 := h1.split hreg hF₁
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith)
    (ZeroFreeHalfPlane.Field.QuantitativeImpl.elimInProof_32 (ZeroFreeHalfPlane.Field.QuantitativeImpl.qGt_2 inrInProof_38 _) (ZeroFreeHalfPlane.Field.QuantitativeImpl.qGt_2 hQ₁ _))
    (ZeroFreeHalfPlane.Field.QuantitativeImpl.qGt_2 hQ₂ _) (by rintro (x | x); exacts [hNotIdentity, h12]) (θ := 0) (by simp; linarith)
    (by linarith) (by linarith)
  have hCardEqBy_10 := hF₁.split
    (by simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; linarith) 0
  have h4 := h2.swap hCardEqBy_10
  have h5 := h4.drop hreg hCardEqBy_10.swap
    (ZeroFreeHalfPlane.Field.QuantitativeImpl.elimInProof_32 (ZeroFreeHalfPlane.Field.QuantitativeImpl.qGt_2 hQ₂ _)
      (ZeroFreeHalfPlane.Field.QuantitativeImpl.elimInProof_32 (ZeroFreeHalfPlane.Field.QuantitativeImpl.qGt_2 inrInProof_38 _) (ZeroFreeHalfPlane.Field.QuantitativeImpl.qGt_2 hQ₁ _)))
    (by linarith) (by linarith)
  have h6Impl := h5.reindexImpl hCardEqBy_10.swap.fromColsGt (equivOfBijective_3 r) (q' := fun _ => Q₂)
  have key : ∀ P (x : Fin (2 ^ r) ⊕ Fin (2 ^ r)) m μ,
      Sum.elim (fun (j : Fin (2 ^ r)) m μ => min (cardBound_2 (2 * t) j (a P m μ)) t)
        (fun (j : Fin (2 ^ r)) m μ => cardBound_2 (2 * t) j (a P m μ) - t) x m μ - 0 =
        cardBound_2 t (equivOfBijective_3 r x) (a P m μ) := by
    rintro P (j | j) m μ
    · simp only [Sum.elim_inl, tsub_zero]
      rw [inlEqMul, minEqCardBound]
    · simp only [Sum.elim_inr, tsub_zero]
      rw [inrEqAdd, cardBoundIdentity_2]
  have h7 := h6Impl.primesInProof_3 (b := fun P (k : Fin (2 ^ (r + 1))) m μ => cardBound_2 t k (a P m μ)) fun P _ => by
    funext k m μ
    exact (key P ((equivOfBijective_3 r).symm k) m μ).trans (by rw [Equiv.apply_symm_apply])
  exact h7.mono (by linarith) (by linarith)

end ZeroFreeHalfPlane.Field.QuantitativeImpl
