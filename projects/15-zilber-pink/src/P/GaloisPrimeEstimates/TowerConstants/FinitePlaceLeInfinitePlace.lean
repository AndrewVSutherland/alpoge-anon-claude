module
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition
public import P.ResidueConePoints.PrimewiseSpans.PolynomialIdentityIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem PairMemDomUpperData.FamilyCondition.elimGt_5 {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : MeasurableConditionCardCondition ω S n a) {V : σ → MixedSampleSpace → ℤ} {B e : ℝ} (h : w.FamilyCondition ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (V' : σ' → MixedSampleSpace → ℤ) :
    w.FamilyCondition ω S n (fun P => Sum.elim (a P) 0) (Sum.elim V V') B e := by
  unfold PairMemDomUpperData.FamilyCondition PairMemDomUpperData.PrimesIsRatCondition at h ⊢
  obtain ⟨y, f, hy, rEqZero, hfsImpl, hf⟩ := h
  refine ⟨y, f, hy, rEqZero, hfsImpl, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
  have hsa : ∀ x, MeasurableCondition n (Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) x) := by
    rintro (α | β)
    · exact (hst.1 P hP).1 α
    · exact measurableCondition_3 n
  have h0 : w.lNeCard P n (fun β => Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) (Sum.inr β)) (fun β => E (Sum.inr β)) = 0 :=
    PairMemDomUpperData.valueEqZero_58 w P h7 (posGt Sum.inr_injective hE.1)
  rw [PairMemDomUpperData.inlIdentity_7 w P h7 hsa hE.1, h0, boxEqTop]
  exact hf P hP (fun α => E (Sum.inl α)) ⟨posGt Sum.inl_injective hE.1, fun α => hE.2 (Sum.inl α)⟩

theorem PairMemDomUpperData.FamilyCondition.unfoldAddNonneg {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : MeasurableConditionCardCondition ω S n a) (hb : MeasurableConditionCardCondition ω S n b) {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ P ∈ ω.S, ∑ α, Cone.finrankZMod (P : ℕ) n (a P α) (b P α) ≤ r ^ 2) {V : σ → MixedSampleSpace → ℤ} {B e : ℝ}
    (h : w.FamilyCondition ω S n a V B e) : w.FamilyCondition ω S n b V B (e + r) := by
  unfold PairMemDomUpperData.FamilyCondition PairMemDomUpperData.PrimesIsRatCondition at h ⊢
  obtain ⟨y, f, hy, rEqZero, hfsImpl, hf⟩ := h
  refine ⟨y, fun P => f P + r, hy, fun P => add_nonneg (rEqZero P) hr, ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.expLeAdd, one_mul]
    linarith
  · have h7 : 7 ≤ (P : ℕ) := ω.naturalInProof P hP
    have hd := PairMemDomUpperData.distEqCone w P h7 (ha.1 P hP).1 (hb.1 P hP).1 hE.1
    have hdr : dist (w.lNeCard P n (a P) E) (w.lNeCard P n (b P) E) ≤ r := by
      have h2 := hab P hP
      rw [← hd] at h2
      nlinarith [dist_nonneg (x := w.lNeCard P n (a P) E) (y := w.lNeCard P n (b P) E)]
    calc dist (w.A.reduceFiltration P y) (w.lNeCard P n (b P) E)
        ≤ dist (w.A.reduceFiltration P y) (w.lNeCard P n (a P) E) + dist (w.lNeCard P n (a P) E) (w.lNeCard P n (b P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + r := add_le_add (hf P hP E hE) hdr

theorem PairMemDomUpperData.FamilyCondition.totalDegreeInProof {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S : ℝ} {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : MeasurableConditionCardCondition ω S j a) {V : σ → MixedSampleSpace → ℤ} {B e : ℝ}
    (h : w.FamilyCondition ω S j a V B e) : w.FamilyCondition ω S n a V B e := by
  unfold PairMemDomUpperData.FamilyCondition PairMemDomUpperData.PrimesIsRatCondition at h ⊢
  obtain ⟨y, f, hy, rEqZero, hfsImpl, hf⟩ := h
  refine ⟨y, f, hy, rEqZero, hfsImpl, fun P hP E hE => ?_⟩
  rw [PairMemDomUpperData.polynomialIdentityIdentity_11 w P hjn (hst.1 P hP).1 hE.1]
  exact hf P hP _ (hE.polynomialIdentity hjn)

theorem PairMemDomUpperData.FamilyCondition.finitePlaceLeInfinitePlace {w : PairMemDomUpperData} {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → MixedSampleSpace → ℤ} (ht : lamInProof ω S n a V) (hst : MeasurableConditionCardCondition ω S j a) {B e : ℝ}
    (h : w.FamilyCondition ω S n a V B e) : w.FamilyCondition ω S j a V B (e + 1 / S) := by
  unfold PairMemDomUpperData.FamilyCondition PairMemDomUpperData.PrimesIsRatCondition at h ⊢
  obtain ⟨y, f, hy, rEqZero, hfsImpl, hf⟩ := h
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : 0 < S := by linarith
  have isIntegralInProof_185 : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hInvNonnegIdentity : 0 ≤ S⁻¹ := inv_nonneg.mpr hS0.le
  have depInProof_133 : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  refine ⟨y, fun P => f P + 1 / S, hy, fun P => add_nonneg (rEqZero P) (by positivity), ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.expLeAdd, one_mul]
    linarith
  · obtain ⟨-, hcard, htP⟩ := ht
    obtain ⟨-, -, hnPImpl, H, hH⟩ := htP P hP
    have hHImpl := hH.polynomialIdentity (j := j) hjn
    have hPrimesGt_2 := hst.1 P hP
    have h1 : dist (w.A.reduceFiltration P y) (w.lNeCard P j (a P) (fun α o => lowDigits (P : ℕ) j (H α o))) ≤ f P := by
      rw [← PairMemDomUpperData.polynomialIdentityIdentity_11 w P hjn hPrimesGt_2.1 hH.1]
      exact hf P hP H hH
    have inlInProof_57 : 0 ≤ rankLeMinpoly S := by unfold rankLeMinpoly; positivity
    have hτ1 : rankLeMinpoly S ≤ S⁻¹ := by unfold rankLeMinpoly; exact pow_le_of_le_one hInvNonnegIdentity isIntegralInProof_185 (by norm_num)
    have hLogLeS : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hValuationEqBy_3 : (j : ℝ) * Real.log P ≤ S :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) hLogLeS) hnPImpl
    have hNeInProof : ∀ α, eventProbability (fun o => lowDigits (P : ℕ) j (H α o) ≠ E α o) ≤ rankLeMinpoly S + rankLeMinpoly S := fun α =>
      ZModCondition_2.integralBoundEqZero ⟨quantitativeInProof_10 hHImpl.1 α, hHImpl.2 α⟩ ⟨quantitativeInProof_10 hE.1 α, hE.2 α⟩
    have h2 := PairMemDomUpperData.distLeCard w P hPrimesGt_2.1 hPrimesGt_2.2 hHImpl.1 hE.1 (by linarith) (by linarith) hNeInProof
    have hValueNonneg_22 : 0 ≤ toFunToLex (rankLeMinpoly S + rankLeMinpoly S) (j * Real.log P) := Real.sqrt_nonneg _
    have h3 := mulLePow_5 hS (by linarith) (by linarith : rankLeMinpoly S + rankLeMinpoly S ≤ 5 * rankLeMinpoly S)
      (mul_nonneg (Nat.cast_nonneg _) hLogLeS) hValuationEqBy_3
    have h4 : 4 * S * (Fintype.card σ : ℝ) * toFunToLex (rankLeMinpoly S + rankLeMinpoly S) (j * Real.log P) ≤
        4 * S * S * toFunToLex (rankLeMinpoly S + rankLeMinpoly S) (j * Real.log P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) hValueNonneg_22
    have h5 : S⁻¹ ^ 4 ≤ 1 / S := by
      rw [one_div]; exact pow_le_of_le_one hInvNonnegIdentity isIntegralInProof_185 (by norm_num)
    calc dist (w.A.reduceFiltration P y) (w.lNeCard P j (a P) E)
        ≤ dist (w.A.reduceFiltration P y) (w.lNeCard P j (a P) (fun α o => lowDigits (P : ℕ) j (H α o))) +
          dist (w.lNeCard P j (a P) (fun α o => lowDigits (P : ℕ) j (H α o))) (w.lNeCard P j (a P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + 1 / S := by linarith

end ZeroFreeHalfPlane
