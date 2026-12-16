module

public import P.ResidueBoxFamilies.OrderReduction.OrderReductionHypotheses
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

namespace TsubTsubTsubLeTsubLeftTheory

variable {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}

theorem matrixLt (α : σ) (j : ℕ) (c : ℤ) :
    matrixInProof_118 A f α j c = if j < f α c then A else 0 := by
  simp only [matrixInProof_118, matrixInProof_119, MatrixInProof.matrixInProof_42]
  split_ifs <;> simp

theorem lamIdentity_82 (π : Pl) (j : ℕ) (c : ℤ) :
    matrixInProof_148 e h η lam A f (e.up π) j c =
      if j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c then A - InjectiveElimCondition.existsMatrixTrace h η lam c
      else if j < f (e.up π) c then A else 0 := by
  simp only [matrixInProof_148, InjectiveElimCondition.matrixInProof_254]
  rw [show e.symm (e.up π) = Sum.inl (π, 0) from e.symm_apply_apply _]
  simp only [matrixLt]
  split_ifs <;> simp_all

theorem lamIdentity_137 (π : Pl) (j : ℕ) (c : ℤ) :
    matrixInProof_148 e h η lam A f (e.lo π) j c =
      if j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c then InjectiveElimCondition.existsMatrixTrace h η lam c
      else if j < f (e.lo π) c then A else 0 := by
  simp only [matrixInProof_148, InjectiveElimCondition.matrixInProof_254]
  rw [show e.symm (e.lo π) = Sum.inl (π, 1) from e.symm_apply_apply _]
  simp only [matrixLt]
  split_ifs <;> simp_all

theorem lamEqInr (ι : rInProof_4) (j : ℕ) (c : ℤ) :
    matrixInProof_148 e h η lam A f (e (Sum.inr ι)) j c = if j < f (e (Sum.inr ι)) c then A else 0 := by
  simp only [matrixInProof_148, InjectiveElimCondition.matrixInProof_254, Equiv.symm_apply_apply]
  exact matrixLt _ _ _

theorem rBoundMatrixLtLe (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {π : Pl} {c : ℤ}
    (hc : f (e.lo π) c < f (e.up π) c) : k₀ ≤ c ∧ c < k₁ := by
  have hA : A ≠ 0 := by
    intro h0
    have := hH.rBound_4
    rw [h0] at this
    norm_num at this
  refine (hH.ok (e.up π)).2.2.2 (f (e.lo π) c) c ?_
  rw [matrixLt, if_pos hc]
  exact hA

theorem lamBound_34 (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    (InjectiveElimCondition.existsMatrixTrace h η lam c : ℝ) ≤ 1.9 * h / lam := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.valuePos_5
  have hh : 0 < h := lt_of_lt_of_le ht hH.wLeV
  have hlam : 0 < lam := by linarith [hH.powBoundInProof_15]
  have hc1 : (c : ℝ) + 1 ≤ k₁ := by
    have := Int.add_one_le_iff.mpr hc
    exact_mod_cast this
  have hexpImpl : Real.exp ((c + 1) * η) ≤ 1.9 :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc1 hH.hValuePos_2.le)) hH.ratio
  unfold InjectiveElimCondition.existsMatrixTrace
  rw [Real.coe_toNNReal _ (by positivity)]
  rw [div_le_div_iff_of_pos_right hlam]
  nlinarith

theorem lamBound_56 (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    (InjectiveElimCondition.existsMatrixTrace h η lam c : ℝ) ≤ 1 / 8 := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.valuePos_5
  have hh : 0 < h := lt_of_lt_of_le ht hH.wLeV
  have hlam : 0 < lam := by linarith [hH.powBoundInProof_15]
  have h1 := lamBound_34 hH hc
  have h2 : 1.9 * h / lam ≤ 1 / 8 := by
    rw [div_le_iff₀ hlam]
    linarith [hH.powBoundInProof_15]
  linarith

theorem lamBound_67 (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) :
    InjectiveElimCondition.existsMatrixTrace h η lam c ≤ A ∧ InjectiveElimCondition.existsMatrixTrace h η lam c ≤ 1 := by
  have h1 := lamBound_56 hH hc
  have h2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.rBound_4
  constructor
  · rw [← NNReal.coe_le_coe]
    linarith
  · rw [← NNReal.coe_le_coe]
    push_cast
    linarith

theorem lamBound_61 (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {c : ℤ} (hc : c < k₁) {θ : ℝ≥0}
    (hθ : 2 * h / lam ≤ θ) : InjectiveElimCondition.existsMatrixTrace h η lam c ≤ θ := by
  have ht : (0 : ℝ) < t := by exact_mod_cast hH.valuePos_5
  have hh : 0 < h := lt_of_lt_of_le ht hH.wLeV
  have hlam : 0 < lam := by linarith [hH.powBoundInProof_15]
  have h1 := lamBound_34 hH hc
  have h2 : 1.9 * h / lam ≤ 2 * h / lam := by
    rw [div_le_div_iff_of_pos_right hlam]
    linarith
  rw [← NNReal.coe_le_coe]
  linarith

end TsubTsubTsubLeTsubLeftTheory

theorem lamInProof_21 {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ}
    {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) (α : σ) :
    (matrixInProof_148 e h η lam A f α).SubringLamCondition m k₀ k₁ := by
  obtain ⟨x, rfl⟩ := e.surjective α
  have hA1 : A ≤ 1 := hH.powBoundInProof_5
  have hADistinct_2 : A ≠ 0 := by
    intro h0
    have := hH.rBound_4
    rw [h0] at this
    norm_num at this
  rcases x with ⟨π, i⟩ | ι
  · fin_cases i
    · show (matrixInProof_148 e h η lam A f (e.up π)).SubringLamCondition m k₀ k₁
      refine ⟨fun c => antitone_nat_of_succ_le fun j => ?_, fun j c => ?_, fun j c hj => ?_, fun j c hNeInProof => ?_⟩
      · rw [TsubTsubTsubLeTsubLeftTheory.lamIdentity_82, TsubTsubTsubLeTsubLeftTheory.lamIdentity_82]
        have := hH.finsuppEqAdd π c
        split_ifs <;> first | exact le_rfl | exact (by positivity) | exact tsub_le_self | (exfalso; omega)
      · rw [TsubTsubTsubLeTsubLeftTheory.lamIdentity_82]
        split_ifs
        · exact tsub_le_self.trans hA1
        · exact hA1
        · exact zero_le_one
      · rw [TsubTsubTsubLeTsubLeftTheory.lamIdentity_82]
        have h1 := hH.valuationLeOne_2 (e.up π) c
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [TsubTsubTsubLeTsubLeftTheory.lamIdentity_82] at hNeInProof
        split_ifs at hNeInProof with h1 h2
        · exact TsubTsubTsubLeTsubLeftTheory.rBoundMatrixLtLe hH h1.2
        · exact (hH.ok (e.up π)).2.2.2 j c (by rw [TsubTsubTsubLeTsubLeftTheory.matrixLt, if_pos h2]; exact hADistinct_2)
        · exact absurd rfl hNeInProof
    · show (matrixInProof_148 e h η lam A f (e.lo π)).SubringLamCondition m k₀ k₁
      refine ⟨fun c => antitone_nat_of_succ_le fun j => ?_, fun j c => ?_, fun j c hj => ?_, fun j c hNeInProof => ?_⟩
      · rw [TsubTsubTsubLeTsubLeftTheory.lamIdentity_137, TsubTsubTsubLeTsubLeftTheory.lamIdentity_137]
        have := hH.finsuppEqAdd π c
        have hφA : f (e.lo π) c < f (e.up π) c → InjectiveElimCondition.existsMatrixTrace h η lam c ≤ A :=
          fun hc => (TsubTsubTsubLeTsubLeftTheory.lamBound_67 hH (TsubTsubTsubLeTsubLeftTheory.rBoundMatrixLtLe hH hc).2).1
        split_ifs <;> first | exact le_rfl | exact (by positivity) | exact hφA (by omega) | (exfalso; omega)
      · rw [TsubTsubTsubLeTsubLeftTheory.lamIdentity_137]
        split_ifs with h1
        · exact (TsubTsubTsubLeTsubLeftTheory.lamBound_67 hH (TsubTsubTsubLeTsubLeftTheory.rBoundMatrixLtLe hH h1.2).2).2
        · exact hA1
        · exact zero_le_one
      · rw [TsubTsubTsubLeTsubLeftTheory.lamIdentity_137]
        have h1 := hH.valuationLeOne_2 (e.up π) c
        have h2 := (hH.finsuppEqAdd π c).1
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [TsubTsubTsubLeTsubLeftTheory.lamIdentity_137] at hNeInProof
        split_ifs at hNeInProof with h1 h2
        · exact TsubTsubTsubLeTsubLeftTheory.rBoundMatrixLtLe hH h1.2
        · exact (hH.ok (e.lo π)).2.2.2 j c (by rw [TsubTsubTsubLeTsubLeftTheory.matrixLt, if_pos h2]; exact hADistinct_2)
        · exact absurd rfl hNeInProof
  · have hidImpl : matrixInProof_148 e h η lam A f (e (Sum.inr ι)) = matrixInProof_118 A f (e (Sum.inr ι)) := by
      funext j c
      rw [TsubTsubTsubLeTsubLeftTheory.lamEqInr, TsubTsubTsubLeTsubLeftTheory.matrixLt]
    rw [hidImpl]
    exact hH.ok _

theorem lamEqMul_3 {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : InjectiveElimCondition Pl rInProof_4 σ}
    {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t) {θ : ℝ≥0} (hθ : 2 * h / lam ≤ θ) (hA : 2 * θ ≤ A) :
    matrixInProof_131 (A - 2 * θ) (matrixInProof_194 θ (matrixInProof_148 e h η lam A f)) = matrixInProof_118 (A - 2 * θ) f := by
  have hIsNonarchimedeanBound : θ ≤ 2 * θ := le_mul_of_one_le_left (by positivity) one_le_two
  have hmid : A - 2 * θ ≤ A - θ := tsub_le_tsub_left hIsNonarchimedeanBound A
  funext α j c
  obtain ⟨x, rfl⟩ := e.surjective α
  simp only [matrixInProof_131, matrixInProof_194]
  rw [TsubTsubTsubLeTsubLeftTheory.matrixLt]
  rcases x with ⟨π, i⟩ | ι
  · fin_cases i
    · show min (matrixInProof_148 e h η lam A f (e.up π) j c - θ) (A - 2 * θ) =
        if j < f (e.up π) c then A - 2 * θ else 0
      rw [TsubTsubTsubLeTsubLeftTheory.lamIdentity_82]
      by_cases hs : j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c
      · rw [if_pos hs, if_pos (by omega)]
        have hφ := TsubTsubTsubLeTsubLeftTheory.lamBound_61 hH (TsubTsubTsubLeTsubLeftTheory.rBoundMatrixLtLe hH hs.2).2 hθ
        refine min_eq_right ?_
        rw [tsub_tsub, two_mul]
        exact tsub_le_tsub_left (by gcongr : InjectiveElimCondition.existsMatrixTrace h η lam c + θ ≤ θ + θ) A
      · rw [if_neg hs]
        by_cases hj : j < f (e.up π) c
        · rw [if_pos hj, if_pos hj]
          exact min_eq_right hmid
        · rw [if_neg hj, if_neg hj, zero_tsub]
          exact min_eq_left (by positivity)
    · show min (matrixInProof_148 e h η lam A f (e.lo π) j c - θ) (A - 2 * θ) =
        if j < f (e.lo π) c then A - 2 * θ else 0
      rw [TsubTsubTsubLeTsubLeftTheory.lamIdentity_137]
      by_cases hs : j = f (e.lo π) c ∧ f (e.lo π) c < f (e.up π) c
      · rw [if_pos hs, if_neg (by omega)]
        have hφ := TsubTsubTsubLeTsubLeftTheory.lamBound_61 hH (TsubTsubTsubLeTsubLeftTheory.rBoundMatrixLtLe hH hs.2).2 hθ
        rw [tsub_eq_zero_of_le hφ]
        exact min_eq_left (by positivity)
      · rw [if_neg hs]
        by_cases hj : j < f (e.lo π) c
        · rw [if_pos hj, if_pos hj]
          exact min_eq_right hmid
        · rw [if_neg hj, if_neg hj, zero_tsub]
          exact min_eq_left (by positivity)
  · rw [TsubTsubTsubLeTsubLeftTheory.lamEqInr]
    by_cases hj : j < f (e (Sum.inr ι)) c
    · rw [if_pos hj, if_pos hj]
      exact min_eq_right hmid
    · rw [if_neg hj, if_neg hj, zero_tsub]
      exact min_eq_left (by positivity)

end ArtinLSeries.BoxShearEstimates

