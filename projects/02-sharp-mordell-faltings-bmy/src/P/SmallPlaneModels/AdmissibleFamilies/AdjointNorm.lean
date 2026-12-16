module
public import P.SmallPlaneModels.AdmissibleFamilies.MulIdentity
public import P.SmallPlaneModels.SectionLatticeNorms.MatrixEqLam

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

def BasisBranchData.adjointNorm (s : BasisBranchData) (Q : ℝ) : ℝ :=
  Q * (((s.σ.irredInProof * s.β.d : ℕ) : ℝ) ^ 2 * 2 ^ (s.σ.irredInProof * s.β.d) *
    ((((s.σ.irredInProof * s.β.d : ℕ) : ℝ) * ((4 * s.irredInProof_3 : ℕ) : ℝ) + 1) *
      (2 * ((branchInProof s.σ.g 4 : ℕ) + 1) * Q) ^ (s.σ.irredInProof * s.β.d - 1)))

theorem BasisBranchData.adjointNormLeExp (s : BasisBranchData) (c : ℝ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ Q x : ℝ, 0 ≤ Q → 1 ≤ x → Q ≤ Real.exp (c * x) → s.adjointNorm Q ≤ Real.exp (c' * x) := by
  obtain ⟨n, hn⟩ : ∃ n, n = s.σ.irredInProof * s.β.d := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (n : ℝ) ^ 2 * 2 ^ n * (((n : ℝ) * ((4 * s.irredInProof_3 : ℕ) : ℝ) + 1) *
      (2 * ((branchInProof s.σ.g 4 : ℕ) + 1)) ^ (n - 1)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K + |c| * ((n - 1 + 1 : ℕ) : ℝ), add_nonneg hK0 (mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)), fun Q x hQ hx hQx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hQ' : Q ≤ Real.exp (|c| * x) :=
    hQx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) hx0))
  have heq : s.adjointNorm Q = K * Q ^ (n - 1 + 1) := by
    rw [BasisBranchData.adjointNorm, ← hn, hK, mul_pow]
    ring
  have h1 : K ≤ Real.exp (K * x) :=
    (by linarith [Real.add_one_le_exp K] : K ≤ Real.exp K).trans (Real.exp_le_exp.2 (by nlinarith))
  have h2 : Q ^ (n - 1 + 1) ≤ Real.exp (|c| * ((n - 1 + 1 : ℕ) : ℝ) * x) := by
    calc Q ^ (n - 1 + 1) ≤ Real.exp (|c| * x) ^ (n - 1 + 1) := pow_le_pow_left₀ hQ hQ' _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  rw [heq]
  calc K * Q ^ (n - 1 + 1) ≤ Real.exp (K * x) * Real.exp (|c| * ((n - 1 + 1 : ℕ) : ℝ) * x) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp ((K + |c| * ((n - 1 + 1 : ℕ) : ℝ)) * x) := by rw [← Real.exp_add]; ring_nf

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} (C : PairHeightOneSpectrumRangeLaData la X e) {f : BranchCarrier s.σ.g → X.K}

theorem evalIffGtComputableGt (hT : LogConditionLeafData) {Q : ℝ} {lam : BranchCarrier s.σ.g → ℝ}
    (hf : ∀ k : ValuationSubringNeZeroUnitGermData s.σ.g, SubmoduleInfinitePlaceLamNormLeData (X.bijectiveKer k.1) ((C.matrixCard hT).iffLinearIndependentSubmodule (X.bijectiveKer k.1) k.1)
      ((C.matrixCard hT).norm s.logInProof_14 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {v : InfinitePlace X.F} {t : BranchCarrier s.σ.g → X.F} (ht0Impl : ∀ i, t i ≠ 0) (ht : ∀ i, lam i ≤ v (t i))
    (ht' : ∀ i, v (t i) ≤ 2 * lam i) {A : ℕ} {computableGt_4 : X.F} (hq : ∀ i, v (computableGt_4 ^ A) * lam i ≤ 1) {z : X.F} {B : ℝ}
    {pivot : Fin (branchInProof s.σ.g 4)} (hpos : 0 < lam ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩)
    (hB : v z * s.adjointNorm Q ≤ B * lam ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩) :
    ∃ T : InfiniteGoodLinesPivotData s, C.InfinitePlaceInfiniteNormLePivotData f T (T.evalIff A (fun i => (t i)⁻¹) computableGt_4) z pivot v B := by
  classical
  have hSubsetAdjoinIdentity_2 : ∀ i, f i ∈ X.bijectiveKer i.1.1 := fun i => by
    rw [← (hf i.1).span_eq]
    exact Submodule.subset_span ⟨i.2, rfl⟩
  obtain ⟨c, γ, i, M, hc, hM, hMb⟩ := FrameFrameHeightOneSpectrumTrivData.matrixEqLam_2 (C.matrixCardBijectiveKer hT 4)
    (hf (ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le)) (v := v) (t := fun a => t ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩)
    (fun a => ht0Impl _) (fun a => ht' _)
  obtain ⟨T, hTi, hExpIdentity_3, hAddOrderOfEqN, isPreconnectedInProof_12, hProdIdentity_28, hTe⟩ := InfiniteGoodLinesPivotData.prodIdentity_34 (s := s) true false
    (L := inrInProof_6 (C.cardInProof_35 v)) (c := c) (fun l => (hc l).1) (fun l => (hc l).2.1)
    (i := i) (fun l => (hc l).2.2.trans s.mulLeLog_3.1)
  refine ⟨T, ⟨hTi, fun η hη c' => ?_, ?_⟩⟩
  · rw [hAddOrderOfEqN] at hη
    have hr : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(Nat.cast_nonneg s.β.r : (0 : ℝ) ≤ s.β.r)])
    rcases c' with j | b
    · have hscImpl : v (T.evalIff A (fun i => (t i)⁻¹) computableGt_4 (.inl j)) * lam j ≤ 1 := by
        simp only [InfiniteGoodLinesPivotData.evalIff, hTi, ite_true]
        split_ifs
        · rw [map_inv₀, inv_mul_le_iff₀ (v.pos_iff.2 (ht0Impl j)), mul_one]
          exact ht j
        · exact hq j
      have hnorm : (C.fieldIdentity η).univSup v s.logInProof_14 (C.jumpInProof f η (.inl j)) ≤ lam j :=
        ((C.matrixCard hT).frameLeNorm (k := j.1.1) hη (f j)).trans ((hf j.1).norm_le v j.2)
      rw [Frame.univSupIdentity]
      calc _ ≤ v (T.evalIff A (fun i => (t i)⁻¹) computableGt_4 (.inl j)) * lam j :=
            mul_le_mul_of_nonneg_left hnorm (AbsoluteValue.nonneg _ _)
        _ ≤ 1 := hscImpl
        _ ≤ _ := hr
    cases b
    · have h0 : T.evalIff A (fun i => (t i)⁻¹) computableGt_4 (.inr false) = 0 := by simp [InfiniteGoodLinesPivotData.evalIff, hExpIdentity_3]
      rw [h0, Frame.univSupIdentity, map_zero, zero_mul]
      positivity
    · simp only [InfiniteGoodLinesPivotData.evalIff, one_smul]
      exact C.fieldIdentityLePow hη _
  · have hscImpl : ∀ a, T.evalIff A (fun i => (t i)⁻¹) computableGt_4 (s.inlTwoLe a) =
        (t ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩)⁻¹ := fun a => by
      simp [InfiniteGoodLinesPivotData.evalIff, hTi, ValuationSubringNeZeroUnitGermData.castAddEqV]
    have hmat : (Matrix.of fun l a => ((C.fieldIdentity (T.line l)).aevalIdentityTrace
        ((C.fieldIdentity (T.line l)).triv 4 (f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩) *
          ∏ c', (T.evalIff A (fun i => (t i)⁻¹) computableGt_4 c' • C.jumpInProof f (T.line l) c') ^ (T.eeInProof l c' : ℕ))).coeff
            (T.index l)) =
        Matrix.of fun l a => (C.fieldIdentity (c l)).modularFormInProof_2 4
          (fun a => (t ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩)⁻¹ • f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩) (γ l) (i l)
          (f ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩) := by
      ext l a
      simp only [Matrix.of_apply]
      rw [hTe X.K (fun c' => T.evalIff A (fun i => (t i)⁻¹) computableGt_4 c' • C.jumpInProof f (T.line l) c') l, hProdIdentity_28 l, isPreconnectedInProof_12]
      simp only [hscImpl, Frame.modularFormInProof_2, PairHeightOneSpectrumRangeLaData.jumpInProof, map_smul]
      rfl
    obtain ⟨N, hN, hNM⟩ := C.mulIdentity_424 hSubsetAdjoinIdentity_2 T
      (fun a => by rw [hscImpl]; exact inv_ne_zero (ht0Impl _)) (hmat ▸ hM)
    refine ⟨N, hN, fun j => ?_⟩
    rw [mul_assoc, hNM, map_mul]
    have hd : v (M pivot j) * lam ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩ ≤ s.adjointNorm Q := hMb pivot j
    refine le_of_mul_le_mul_right ?_ hpos
    calc v z * v (M pivot j) * lam ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩
        = v z * (v (M pivot j) * lam ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, pivot⟩) := mul_assoc _ _ _
      _ ≤ v z * s.adjointNorm Q := mul_le_mul_of_nonneg_left hd (apply_nonneg v z)
      _ ≤ _ := hB

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
