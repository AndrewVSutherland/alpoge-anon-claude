module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LogCardLeAdd
public import P.GaloisGeometryBaseChange.MatrixProductPolynomials.Matrix
public import P.GaloisGeometryBaseChange.MatrixProductPolynomials.SumLeSubmoduleSystem
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ExistsAlgebraMapMatrix
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.LamLeHeight

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry

namespace SumFiberwiseOfMapsToLogRpowTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem cardEqMatrix_2 {k : ℕ} (R : Fin k → ℕ) : Fintype.card (RedDisjointEmptyLeftTheory.TruncCarrier R) = 2 * ∑ v, R v := by
  simp [RedDisjointEmptyLeftTheory.TruncCarrier, Fintype.card_sigma, Finset.mul_sum]

theorem logBound_9 {algebraMapInProof d H : ℝ} (hAlgebraMapLeT : 1 ≤ algebraMapInProof) (hd : 1 ≤ d) (hH : 1 ≤ H) {n e : ℕ} (he1 : 1 ≤ e)
    (he : e ≤ 2 * n) :
    ((2 * n : ℕ) : ℝ) * Real.log (algebraMapInProof * (2 * H) ^ (e - 1)) + 3 * lamBinEntropy (e + 2 * (2 * n)) +
        3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤
      (80 + 20 * (Real.log algebraMapInProof + Real.log d) / Real.log 2) * (n : ℝ) ^ 2 * Real.log (2 * H * n) := by
  have hn1 : 1 ≤ n := by omega
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Λ := Real.log (2 * H * n) with hΛ
  have hMulIdentity_194 : 2 ≤ 2 * H * n := by nlinarith
  have finrankInProof_24 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) hMulIdentity_194
  have hValueNonneg_23 : 0 ≤ Λ := hl2Impl.le.trans finrankInProof_24
  have hLogEqLogNonneg_48 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hlH : Real.log (2 * H) ≤ Λ := Real.log_le_log (by linarith) (by nlinarith)
  have hLeadingCoeffNeLeadingCoeffNeZero : 0 ≤ Real.log algebraMapInProof := Real.log_nonneg hAlgebraMapLeT
  have hLogEqLogNonneg_31 : 0 ≤ Real.log d := Real.log_nonneg hd
  set a := Real.log algebraMapInProof / Real.log 2 with ha
  set b := Real.log d / Real.log 2 with hb
  have ha0 : 0 ≤ a := div_nonneg hLeadingCoeffNeLeadingCoeffNeZero hl2Impl.le
  have hb0Impl : 0 ≤ b := div_nonneg hLogEqLogNonneg_31 hl2Impl.le
  have hca : Real.log algebraMapInProof = a * Real.log 2 := by rw [ha]; field_simp
  have hdb : Real.log d = b * Real.log 2 := by rw [hb]; field_simp
  have hLatticeIff : Real.log algebraMapInProof ≤ a * Λ := by rw [hca]; exact mul_le_mul_of_nonneg_left finrankInProof_24 ha0
  have hLogEqBy_23 : Real.log d ≤ b * Λ := by rw [hdb]; exact mul_le_mul_of_nonneg_left finrankInProof_24 hb0Impl
  have hsplit : (80 + 20 * (Real.log algebraMapInProof + Real.log d) / Real.log 2) = 80 + 20 * (a + b) := by
    rw [ha, hb]; field_simp
  rw [hsplit]
  have logInProof_152 : Real.log (algebraMapInProof * (2 * H) ^ (e - 1)) = Real.log algebraMapInProof + ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
  have hE1Bound : ((e - 1 : ℕ) : ℝ) ≤ 2 * n := by
    have : e - 1 ≤ 2 * n := by omega
    exact_mod_cast this
  have coefficientNormInProof : Real.log (algebraMapInProof * (2 * H) ^ (e - 1)) ≤ a * Λ + 2 * n * Λ := by
    rw [logInProof_152]
    have : ((e - 1 : ℕ) : ℝ) * Real.log (2 * H) ≤ 2 * n * Λ :=
      mul_le_mul hE1Bound hlH hLogEqLogNonneg_48 (by positivity)
    linarith
  have realInProof_44 : ((e + 2 * (2 * n) : ℕ) : ℝ) ≤ 6 * n := by
    have : e + 2 * (2 * n) ≤ 6 * n := by omega
    exact_mod_cast this
  have hm1 : (1 : ℝ) ≤ ((e + 2 * (2 * n) : ℕ) : ℝ) := by
    have : 1 ≤ e + 2 * (2 * n) := by omega
    exact_mod_cast this
  have hLogLePow_17 : Real.log 6 ≤ 3 * Real.log 2 := by
    rw [← Real.log_rpow (by norm_num)]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlm : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ 4 * Λ := by
    have h12 : Real.log (2 * ((e + 2 * (2 * n) : ℕ) : ℝ)) ≤ Real.log (6 * (2 * H * n)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_mul (x := 6) (by norm_num) (by nlinarith), ← hΛ] at h12
    linarith
  have hT2Impl : lamBinEntropy (e + 2 * (2 * n)) ≤ 6 * n * (4 * Λ) := by
    unfold lamBinEntropy
    exact mul_le_mul realInProof_44 hlm (Real.log_nonneg (by linarith)) (by positivity)
  have coefficientNormMvPolynomial : ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) ≤ 6 * n := by
    have : (e : ℝ) ≤ 2 * n := by exact_mod_cast he
    push_cast; linarith
  have hEquivIdentity_5 : 3 * ((e : ℝ) + 2 * ((2 * n : ℕ) : ℝ)) * Real.log d ≤ 18 * n * (b * Λ) := by
    have := mul_le_mul coefficientNormMvPolynomial hLogEqBy_23 hLogEqLogNonneg_31 (by positivity)
    linarith
  have hMulBound_26 : ((2 * n : ℕ) : ℝ) * Real.log (algebraMapInProof * (2 * H) ^ (e - 1)) ≤ 2 * n * (a * Λ + 2 * n * Λ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left coefficientNormInProof (by positivity)
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hMulEqMulNonneg_46 : 0 ≤ a * Λ := mul_nonneg ha0 hValueNonneg_23
  have hArithmeticFunctionBound : 0 ≤ b * Λ := mul_nonneg hb0Impl hValueNonneg_23
  have k1Impl : (n : ℝ) * (a * Λ) ≤ (n : ℝ) ^ 2 * (a * Λ) := mul_le_mul_of_nonneg_right hnn hMulEqMulNonneg_46
  have k2Impl : (n : ℝ) * (b * Λ) ≤ (n : ℝ) ^ 2 * (b * Λ) := mul_le_mul_of_nonneg_right hnn hArithmeticFunctionBound
  have k3 : (n : ℝ) * Λ ≤ (n : ℝ) ^ 2 * Λ := mul_le_mul_of_nonneg_right hnn hValueNonneg_23
  have k4 : 0 ≤ (n : ℝ) ^ 2 * (a * Λ) := by positivity
  have k5 : 0 ≤ (n : ℝ) ^ 2 * (b * Λ) := by positivity
  have k6 : 0 ≤ (n : ℝ) ^ 2 * Λ := by positivity
  have x1 : 2 * (n : ℝ) * (a * Λ + 2 * n * Λ) = 2 * ((n : ℝ) * (a * Λ)) + 4 * ((n : ℝ) ^ 2 * Λ) := by ring
  have x2Impl : 3 * (6 * (n : ℝ) * (4 * Λ)) = 72 * ((n : ℝ) * Λ) := by ring
  have powBoundInProof_2 : 18 * (n : ℝ) * (b * Λ) = 18 * ((n : ℝ) * (b * Λ)) := by ring
  have powBoundInProof_8 : (80 + 20 * (a + b)) * (n : ℝ) ^ 2 * Λ =
      80 * ((n : ℝ) ^ 2 * Λ) + 20 * ((n : ℝ) ^ 2 * (a * Λ)) + 20 * ((n : ℝ) ^ 2 * (b * Λ)) := by ring
  rw [x1] at hMulBound_26
  rw [powBoundInProof_2] at hEquivIdentity_5
  rw [powBoundInProof_8]
  have hEquivIdentity_4 : 3 * lamBinEntropy (e + 2 * (2 * n)) ≤ 72 * ((n : ℝ) * Λ) := by rw [← x2Impl]; linarith
  linarith

theorem logLeFinrank_4 : ∃ c : ℝ, ∀ {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (s : Finset (valuationSubringInProof L)) (x : valuationSubringInProof L → ℝ),
    (∀ p ∈ s, ∃ E' : BinaryForms.Data (h.A.res p.1.P).M k, E.ResCondition p E' ∧
      x p = ∑ e ∈ Finset.Icc 1 (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e))) →
    ∑ p ∈ s, x p * h.logCard p ≤
      2 * E.sumR * (∑ v, h.heightImpl (E.z v) + c * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := by
  classical
  obtain ⟨algebraMapInProof, hAlgebraMapLeT, hN⟩ := DualBasisDualBasisFlipDualBasisTheory.existsAlgebraMapMatrix h
  have hd1Impl : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have h1 : 0 < Module.finrank ℚ L := Module.finrank_pos
    rw [Module.finrank_eq_card_basis h.b] at h1
    exact_mod_cast h1
  refine ⟨80 + 20 * (Real.log algebraMapInProof + Real.log (Fintype.card h.D)) / Real.log 2, ?_⟩
  intro k E s x hx
  obtain ⟨hW, hlam⟩ := SumSigmaSumUnivEqSumRangeTheory.lamLeHeight h E
  set c := 80 + 20 * (Real.log algebraMapInProof + Real.log (Fintype.card h.D)) / Real.log 2 with hc
  have hH : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have key : ∀ e ∈ Finset.Icc 1 (2 * E.sumR), ∀ g : valuationSubringInProof L → ℝ,
      (∀ p ∈ s, ∃ E' : BinaryForms.Data (h.A.res p.1.P).M k, E.ResCondition p E' ∧
        g p = FiniteMassSubmoduleSystem.rank (E'.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e)) →
      ∑ p ∈ s, g p * h.logCard p ≤ ∑ v, h.heightImpl (E.z v) + c * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
    intro e he g hg
    obtain ⟨he1, he2Impl⟩ := Finset.mem_Icc.1 he
    have hNo := hN (matrixInProof_182 E.existsIsUnitFactorial E.R e) ((2 * (E.H : ℝ)) ^ (e - 1)) (numberFieldLePow E.existsIsUnitFactorial E.bound E.R e)
    have hN1 : (1 : ℝ) ≤ algebraMapInProof * (2 * (E.H : ℝ)) ^ (e - 1) :=
      one_le_mul_of_one_le_of_one_le hAlgebraMapLeT (one_le_pow₀ (by linarith))
    have hm := h.logLeSubmodule_3 (RedDisjointEmptyLeftTheory.lam E.z E.R) hW (matrixInProof_182 E.existsIsUnitFactorial E.R e) hN1 hNo
      (s.image fun p => p.1.P)
    rw [cardEqMatrix_2, Fintype.card_fin] at hm
    have hCastNonnegIdentity := logBound_9 (d := (Fintype.card h.D : ℝ)) hAlgebraMapLeT hd1Impl hH (n := E.sumR) he1 he2Impl
    set T := s.image fun p : valuationSubringInProof L => p.1.P with hT
    have hSLeUniv : ∑ p ∈ s, g p * h.logCard p =
        ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) * ∑ p ∈ s with p.1.P = P, g p := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : valuationSubringInProof L => p.1.P) (t := T)
        (fun p hp => Finset.mem_image_of_mem _ hp)]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpP := (Finset.mem_filter.1 hp).2
      simp only [Ext.logCard, hpP]
      ring
    have hle := Finset.sum_le_sum fun P (hP : P ∈ T) =>
      mul_le_mul_of_nonneg_left
        (ToRealSumSumProdDistribTheory.sumLeSubmoduleSystem h P E hW (s.filter fun p => p.1.P = P)
          (fun p hp => (Finset.mem_filter.1 hp).2) e g (fun p hp => hg p (Finset.mem_filter.1 hp).1))
        (div_nonneg (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)) (by positivity) :
          0 ≤ Real.log (P : ℕ) / (Fintype.card h.D : ℝ))
    have heq : ∑ P ∈ T, Real.log (P : ℕ) / (Fintype.card h.D : ℝ) *
          h.A.localImageDefect P (RedDisjointEmptyLeftTheory.evalDistinctElim (idealMemAdjoin h.ω (matrixInProof_182 E.existsIsUnitFactorial E.R e)))
            (SubmoduleSystem.Sub.directSum ⊤ (h.e (RedDisjointEmptyLeftTheory.TruncCarrier E.R) (RedDisjointEmptyLeftTheory.lam E.z E.R))) =
        (∑ P ∈ T, Real.log (P : ℕ) * h.A.localImageDefect P (RedDisjointEmptyLeftTheory.evalDistinctElim (idealMemAdjoin h.ω (matrixInProof_182 E.existsIsUnitFactorial E.R e)))
            (SubmoduleSystem.Sub.directSum ⊤ (h.e (RedDisjointEmptyLeftTheory.TruncCarrier E.R) (RedDisjointEmptyLeftTheory.lam E.z E.R)))) /
          (Fintype.card h.D : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hCardLeR : E.sumR = ∑ v, E.R v := rfl
    rw [← hCardLeR] at hm
    rw [hSLeUniv]
    linarith
  set g : ℕ → valuationSubringInProof L → ℝ := fun e p =>
    if hp : p ∈ s then FiniteMassSubmoduleSystem.rank ((hx p hp).choose.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) else 0 with finitePlaceLog_9
  have hgs : ∀ e, ∀ p (hp : p ∈ s), g e p = FiniteMassSubmoduleSystem.rank ((hx p hp).choose.sections e) - FiniteMassSubmoduleSystem.rank (E.sections e) := by
    intro e p hp
    simp [finitePlaceLog_9, hp]
  calc ∑ p ∈ s, x p * h.logCard p = ∑ e ∈ Finset.Icc 1 (2 * E.sumR), ∑ p ∈ s, g e p * h.logCard p := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(hx p hp).choose_spec.2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by rw [hgs e p hp]
    _ ≤ ∑ e ∈ Finset.Icc 1 (2 * E.sumR),
          (∑ v, h.heightImpl (E.z v) + c * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) :=
        Finset.sum_le_sum fun e he => key e he (g e)
          (fun p hp => ⟨(hx p hp).choose, (hx p hp).choose_spec.1, hgs e p hp⟩)
    _ = 2 * E.sumR * (∑ v, h.heightImpl (E.z v) + c * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        push_cast
        ring

end SumFiberwiseOfMapsToLogRpowTheory

end ZeroFreeHalfPlane.Field
