module
public import P.LogMeasureWeights.LatticeResidueCounting.ReprExpectEqSumDivCard
public import P.LogMeasureWeights.LatticeResidueCounting.LocNIdentity
public import P.LogMeasureWeights.LatticeResidueCounting.SubmoduleZModLamOnePointData
public import P.LogMeasureWeights.LatticeResidueCounting.SqrtLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FalseEqTrueOfCompIffTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ}
  (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ)


theorem reprEqAdd (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.linearIndependentMemSubmodule β).repr (w.reprInProof_2 β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  rw [PairMemDomUpperData.reprInProof_2, Module.Basis.repr_sum_self]

theorem numberFieldLeAlgebraMap_2 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.algebraMapInProof) :
    NumberField.house ((w.reprInProof_2 β j : 𝓞 L) : L) ≤ w.algebraMapInProof * (Fintype.card w.D * H') := by
  refine (w.algebraMapInProof_5.house β (w.reprInProof_2 β j)).2.trans ?_
  gcongr
  calc ∑ c, (|((w.linearIndependentMemSubmodule β).repr (w.reprInProof_2 β j) c : ℝ)|) ≤ ∑ _c : w.D, (H' : ℝ) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [reprEqAdd]
        have hj : (j c : ℕ) + 1 ≤ H' := (j c).isLt
        push_cast
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hj
    _ = Fintype.card w.D * H' := by simp

theorem numberFieldLeAlgebraMap_5 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (hc : 0 ≤ w.algebraMapInProof)
    (hd : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof) :
    NumberField.house ((T.m₀ : L) * (w.reprInProof_2 β j : L)) ≤ w.algebraMapInProof ^ 3 * H' := by
  rw [NumberField.house_nat_mul]
  have hu := numberFieldLeAlgebraMap_2 (w := w) β j hc
  have hH : (0 : ℝ) ≤ H' := Nat.cast_nonneg _
  calc (T.m₀ : ℝ) * NumberField.house ((w.reprInProof_2 β j : 𝓞 L) : L)
        ≤ w.algebraMapInProof * (w.algebraMapInProof * (Fintype.card w.D * H')) := mul_le_mul T.hAlgebraMapBound_3 hu (NumberField.house_nonneg _) hc
    _ ≤ w.algebraMapInProof * (w.algebraMapInProof * (w.algebraMapInProof * H')) := by gcongr
    _ = w.algebraMapInProof ^ 3 * H' := by ring

theorem numberFieldLeAlgebraMap_4 : NumberField.house ((T.H : 𝓞 L) : L) ≤ w.algebraMapInProof * w.cardInProof_8 Y := by
  unfold NumberField.house
  exact (NumberField.canonicalEmbedding.norm_le_iff _ _).2 fun φ => (T.emb φ).2

theorem subfieldEqAdd (β : L ≃ₐ[ℚ] L) {H' : ℕ} (b : Bool × (w.D → Fin H')) :
    ((T.existsIdealMvPolynomial (w.subfieldInProof_6 β b) : 𝓞 L) : L) =
      (if b.1 then (T.H : L) else 0) + (T.m₀ : L) * (w.reprInProof_2 β b.2 : L) := by
  obtain ⟨b1Impl, b2Impl⟩ := b
  cases b1Impl <;> simp [PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.existsIdealMvPolynomial, PairMemDomUpperData.subfieldInProof_6]

theorem numberFieldLePow_3 (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.algebraMapInProof) (hd : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S ≤ w.cardInProof_8 Y)
    (h2 : 2 * w.algebraMapInProof * w.cardInProof_8 Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.cardInProof_9 Y S))) :
    NumberField.house ((T.existsIdealMvPolynomial (w.subfieldInProof_6 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  have hc : 0 ≤ w.algebraMapInProof := by linarith
  have hr : 0 ≤ w.cardInProof_8 Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hcrImpl : 0 ≤ w.algebraMapInProof * w.cardInProof_8 Y := mul_nonneg hc hr
  have hm := numberFieldLeAlgebraMap_5 T β b.2 hc hd
  have h3Impl : w.algebraMapInProof * (3 * w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S) ≤ w.algebraMapInProof * w.cardInProof_8 Y := mul_le_mul_of_nonneg_left h3 hc
  have hm' : w.algebraMapInProof ^ 3 * (w.cardInProof_9 Y S : ℝ) ≤ w.algebraMapInProof * w.cardInProof_8 Y / 3 := by nlinarith
  rw [subfieldEqAdd]
  obtain ⟨b1Impl, b2Impl⟩ := b
  cases b1Impl
  · simp only [Bool.false_eq_true, if_false, zero_add]
    linarith
  · simp only [if_true]
    have hH := numberFieldLeAlgebraMap_4 T
    have haddImpl := NumberField.house_add_le ((T.H : 𝓞 L) : L) ((T.m₀ : L) * (w.reprInProof_2 β b2Impl : L))
    linarith

theorem subfieldNeZero_3 (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.algebraMapInProof) (hd : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof)
    (hS : 100 ≤ S) (hc : w.algebraMapInProof ^ 10 ≤ S) (h3 : 3 * w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S ≤ w.cardInProof_8 Y)
    (b : Bool × (w.D → Fin (w.cardInProof_9 Y S))) :
    T.existsIdealMvPolynomial (w.subfieldInProof_6 β b) ≠ 0 := by
  have hc0 : 0 ≤ w.algebraMapInProof := by linarith
  obtain ⟨b1Impl, b2Impl⟩ := b
  obtain ⟨c0⟩ := (w.linearIndependentMemSubmodule β).index_nonempty
  have hn : 1 ≤ w.cardInProof_9 Y S := by
    have := (b2Impl c0).isLt
    omega
  have hu0 : w.reprInProof_2 β b2Impl ≠ 0 := by
    intro h
    have h' := reprEqAdd β b2Impl c0
    rw [h, map_zero, Finsupp.zero_apply] at h'
    omega
  have hm0 : (T.m₀ : 𝓞 L) ≠ 0 := Nat.cast_ne_zero.2 T.hValuePos_17.ne'
  cases b1Impl
  · simpa [PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.existsIdealMvPolynomial, PairMemDomUpperData.subfieldInProof_6] using mul_ne_zero hm0 hu0
  · intro h0
    have hz := congrArg (fun x : 𝓞 L => (x : L)) h0
    rw [subfieldEqAdd] at hz
    have hz0Impl : (T.H : L) + (T.m₀ : L) * (w.reprInProof_2 β b2Impl : L) = 0 := by simpa using hz
    obtain ⟨φ⟩ := (inferInstance : Nonempty (L →+* ℂ))
    have hCoeffEqZero : (T.H : L) = -((T.m₀ : L) * (w.reprInProof_2 β b2Impl : L)) := by linear_combination hz0Impl
    have h1 := (T.emb φ).1
    have h2 : ‖φ (T.H : L)‖ ≤ w.algebraMapInProof ^ 3 * w.cardInProof_9 Y S := by
      rw [hCoeffEqZero, map_neg, norm_neg]
      exact (NumberField.norm_embedding_le_house _ φ).trans (numberFieldLeAlgebraMap_5 T β b2Impl hc0 hd)
    have hr : 0 ≤ w.cardInProof_8 Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hnl : (w.cardInProof_9 Y S : ℝ) ≤ w.cardInProof_8 Y * S⁻¹ ^ 200 :=
      Nat.floor_le (mul_nonneg hr (pow_nonneg (inv_nonneg.2 (by linarith)) _))
    have hn' : (1 : ℝ) ≤ w.cardInProof_9 Y S := by exact_mod_cast hn
    have hCompletionIdentityEqUnfold : 0 < w.cardInProof_8 Y := by nlinarith
    have hSPos : 0 < S := by linarith
    have ht0Impl : 0 ≤ S⁻¹ := inv_nonneg.2 hSPos.le
    have ht : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hp : S⁻¹ ^ 200 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one ht0Impl ht (by norm_num)
    have hc4Impl : w.algebraMapInProof ^ 4 ≤ S := (pow_le_pow_right₀ (by linarith) (by norm_num : 4 ≤ 10)).trans hc
    have hSt : S * S⁻¹ ^ 2 = S⁻¹ := by field_simp
    have hinv : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hq : w.algebraMapInProof ^ 4 * S⁻¹ ^ 200 < 1 := by
      calc w.algebraMapInProof ^ 4 * S⁻¹ ^ 200 ≤ S * S⁻¹ ^ 2 := by gcongr
        _ = S⁻¹ := hSt
        _ < 1 := hinv
    have e1 : w.algebraMapInProof * ‖φ (T.H : L)‖ ≤ w.algebraMapInProof * (w.algebraMapInProof ^ 3 * w.cardInProof_9 Y S) := mul_le_mul_of_nonneg_left h2 hc0
    have e2 : w.algebraMapInProof ^ 4 * (w.cardInProof_9 Y S : ℝ) ≤ w.algebraMapInProof ^ 4 * (w.cardInProof_8 Y * S⁻¹ ^ 200) :=
      mul_le_mul_of_nonneg_left hnl (by positivity)
    have e3Impl : w.algebraMapInProof ^ 4 * S⁻¹ ^ 200 * w.cardInProof_8 Y < 1 * w.cardInProof_8 Y := mul_lt_mul_of_pos_right hq hCompletionIdentityEqUnfold
    have e4 : w.algebraMapInProof * (w.algebraMapInProof ^ 3 * w.cardInProof_9 Y S) = w.algebraMapInProof ^ 4 * (w.cardInProof_9 Y S : ℝ) := by ring
    have e5 : w.algebraMapInProof ^ 4 * (w.cardInProof_8 Y * S⁻¹ ^ 200) = w.algebraMapInProof ^ 4 * S⁻¹ ^ 200 * w.cardInProof_8 Y := by ring
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FalseEqTrueOfCompIffTheory
