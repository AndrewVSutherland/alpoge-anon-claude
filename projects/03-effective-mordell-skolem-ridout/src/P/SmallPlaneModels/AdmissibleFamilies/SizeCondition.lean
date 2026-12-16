module
public import P.SmallPlaneModels.AdmissibleFamilies.SizeLeLam
public import P.SmallPlaneModels.AdmissibleFamilies.SizeLeExp
public import P.SmallPlaneModels.AdmissibleFamilies.JumpIdentity2
public import P.SmallPlaneModels.AdmissibleFamilies.ExistsSize2
import P.SmallPlaneModels.SectionLatticeNorms.AsIdealLeLog

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {hT : LogConditionLeafData} {s : BasisBranchData} {d : ℕ} {Ω : Type}

private theorem SubmoduleInfinitePlaceLamNormLeData.lamInProof_44 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : SubmoduleInfinitePlaceLamNormLeData E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v t, 0 ≤ N v t) :
    SubmoduleInfinitePlaceLamNormLeData E Λ N Q' f lam := by
  obtain ⟨N₀, hN₀, inrInProof_38, hc⟩ := h.index
  exact
    { linearIndependent := h.linearIndependent
      span_eq := h.span_eq
      mem := h.mem
      index := ⟨N₀, hN₀, inrInProof_38.trans hQ, hc⟩
      norm_le := h.norm_le
      sumBound_7 := fun v c a => (h.sumBound_7 v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _)) }

theorem LamLogCardBoundAdmissibleData.matrixCardNorm (V : LamLogCardBoundAdmissibleData hT s d Ω) (o : Ω) {B : ℝ} (hB : 0 ≤ B)
    (hQ : V.logInProof * ((discr (V.X o).F).natAbs : ℝ) ^ V.logInProof ≤ Real.exp B)
    (h : ∀ a, V.lam o ⟨ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le, a⟩ ≤ Real.exp B)
    (h' : ∀ a, Real.exp (-B) ≤ V.lam o ⟨ValuationSubringNeZeroUnitGermData.mvPolynomialEqAeval_3 s.σ.g s.σ.two_le, a⟩) : (V.X o).GeneratesIntermediateFieldCondition B := by
  set C := V.C o
  have hN : ∀ k v t, 0 ≤ (C.matrixCard hT).norm s.logInProof_14 k v t := fun _ _ _ => FrameFrameHeightOneSpectrumTrivData.normNonneg _
  have h4 := (V.reduced o (ValuationSubringNeZeroUnitGermData.castAddEqV s.σ.g s.σ.two_le)).lamInProof_44 hQ (hN _)
  have h8Impl := (V.reduced o (ValuationSubringNeZeroUnitGermData.mvPolynomialEqAeval_3 s.σ.g s.σ.two_le)).lamInProof_44 hQ (hN _)
  refine ⟨_, _, _, _, _, _, _, _, _, h4, h8Impl, fun l hl => ?_, fun t ht => ?_, fun v t _ => hN _ v t,
    fun v t ht => ?_, h, h'⟩
  · have hb := PairHeightOneSpectrumRangeLaData.matrixCardIdentity_2 C (V.admissible o) hl hT 4
    refine ⟨fun t ht => hb ▸ FrameFrameHeightOneSpectrumTrivData.tailGtIff.1 ht l, fun t ht => ?_⟩
    rw [← hb] at ht
    exact FrameFrameHeightOneSpectrumTrivData.aNotMemAsIdeal h4.span_eq h4.mem ht
  · exact FrameFrameHeightOneSpectrumTrivData.prodMemMul_3 ht (prodMemMul fun i => FrameFrameHeightOneSpectrumTrivData.sMemE (ht i))
  · calc _ ≤ ∏ i, (C.matrixCard hT).norm s.logInProof_14 4 v (t i) := FrameFrameHeightOneSpectrumTrivData.normBoundInProof_24 t
      _ ≤ _ := le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => hN _ v _) (Real.one_le_exp hB)

theorem SizeLeSizeAdmissibleAdmissibleData.existsSize_4 (overInProof_24 : IdealMvPolynomialCondition_17) (hT : LogConditionLeafData) (hs : s.LinearIndependentCondition)
    (V : SizeLeSizeAdmissibleAdmissibleData s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o → (V.X o).GeneratesIntermediateFieldCondition (δ * V.J o) := by
  obtain ⟨W, rfl⟩ := V.jumpIdentity hT
  obtain ⟨ρ₁, hSizeLePow, h₁⟩ := W.sizeLeLam overInProof_24 hs hδ
  obtain ⟨ρ₂, hSizeLePow_2, h₂⟩ := W.sizeLeExp overInProof_24 hs hδ
  set L : ℝ := (W.logInProof : ℝ)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have differentiableOnEqExp : 0 ≤ Real.log (L + 1) := Real.log_nonneg (by linarith)
  set hKind := δ / (L + Real.log (L + 1) + 1)
  have hDivPosIdentity_9 : 0 < hKind := div_pos hδ (by positivity)
  have hLogEqBy_274 : hKind * (L + Real.log (L + 1)) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨min ρ₁ (min ρ₂ hKind), lt_min hSizeLePow (lt_min hSizeLePow_2 hDivPosIdentity_9), fun o ho => ?_⟩
  have hJImpl := W.logBound_2 o
  have hs₁ := ho.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  have hs₂ := ho.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by linarith))
  have hs₃ := ho.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by linarith))
  have hsize := (W.X o).oneLeMax
  have hD : 1 + Real.log |(discr (W.X o).F : ℝ)| ≤ (W.X o).size := logBound_100 _
  have hpos : (0 : ℝ) < ((discr (W.X o).F).natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero (W.X o).F)
  have hLogEqLogNonneg_3 : Real.log ((discr (W.X o).F).natAbs : ℝ) ≤ hKind * W.J o := by
    rw [Nat.cast_natAbs]
    push_cast
    linarith
  refine W.matrixCardNorm o (by positivity) ?_ (h₁ o hs₁) (h₂ o hs₂)
  calc L * ((discr (W.X o).F).natAbs : ℝ) ^ W.logInProof
      ≤ Real.exp (Real.log (L + 1)) * Real.exp (L * Real.log ((discr (W.X o).F).natAbs : ℝ)) := by
        rw [Real.exp_log (by linarith), ← Real.log_rpow hpos, Real.exp_log (by positivity), Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = Real.exp (Real.log (L + 1) + L * Real.log ((discr (W.X o).F).natAbs : ℝ)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (δ * W.J o) := by
        apply Real.exp_le_exp.2
        have h1 : Real.log (L + 1) ≤ Real.log (L + 1) * (hKind * W.J o) :=
          le_mul_of_one_le_right differentiableOnEqExp (by linarith)
        have h2 : L * Real.log ((discr (W.X o).F).natAbs : ℝ) ≤ L * (hKind * W.J o) :=
          mul_le_mul_of_nonneg_left hLogEqLogNonneg_3 hL
        nlinarith

theorem sizeCondition_2 (overInProof_24 : IdealMvPolynomialCondition_17) (hT : LogConditionLeafData) : SizeCondition := by
  intro g d hg δ hδ
  refine ⟨laInProof g, ?_⟩
  by_contra H
  have H' : ∀ n : ℕ, ∃ X : BaseRedAlgebraMapOnFunData g d, X.AsIdealCondition_2 (laInProof g) ∧ ∃ (J : ℝ) (e : Fin (corollariesLogCotangent g d) → X.K),
      X.SubmoduleReductionData J e ∧ X.size ≤ 1 / ((n : ℝ) + 1) * J ∧ ¬X.GeneratesIntermediateFieldCondition (δ * J) := by
    intro n
    by_contra hn
    push Not at hn
    exact H ⟨1 / ((n : ℝ) + 1), by positivity, fun X hX J e he hs => hn X hX J e he hs⟩
  choose X hX J e he hs hnb using H'
  have hJ₀ : ∀ n, 0 ≤ J n := fun n =>
    (mul_nonneg_iff_of_pos_left (by positivity)).1 (zero_le_one.trans ((X n).oneLeMax.trans (hs n)))
  have hJImpl : ∀ n, (X n).size ≤ J n := fun n =>
    (hs n).trans (mul_le_of_le_one_left (hJ₀ n) (div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
      (by positivity)))
  obtain ⟨ρ, hρ, hb⟩ := existsSize_2 hg
    (fun _ _ hs' _ V => SizeLeSizeAdmissibleAdmissibleData.existsSize_4 overInProof_24 hT hs' V hδ) X J e hX hJImpl he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
  exact hnb n (hb n ((hs n).trans (mul_le_mul_of_nonneg_right hn.le (hJ₀ n))))

end Arithmetic.CurveReduction
