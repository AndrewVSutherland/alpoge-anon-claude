module
public import P.SmallPlaneModels.SectionLatticeNorms.LogLeMax
public import P.SmallPlaneModels.SectionLatticeNorms.ExistsNumberFieldSubmodule2

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain AbcStatement
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

private theorem lamInProof_46 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : SubmoduleInfinitePlaceLamNormLeData E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v x, 0 ≤ N v x) :
    SubmoduleInfinitePlaceLamNormLeData E Λ N Q' f lam where
  linearIndependent := h.linearIndependent
  span_eq := h.span_eq
  mem := h.mem
  index := by
    obtain ⟨N₀, h0, hle, hs⟩ := h.index
    exact ⟨N₀, h0, hle.trans hQ, hs⟩
  norm_le := h.norm_le
  sumBound_7 v c a := (h.sumBound_7 v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _))

theorem FrameFrameHeightOneSpectrumTrivData.matrixLtLam {G : ℕ → ℕ} (hG : ValuationCondition G) {b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {Φ : Type} [Finite Φ] {J : ℝ} {S : FrameFrameHeightOneSpectrumTrivData F K Φ} {E : Submodule F K}
    {k m n D B : ℕ} {u : Fin m → K} (hΦ : Nat.card Φ ≤ b) (hm : m ≤ b) (hn : n ≤ b) (hB : B ≤ b)
    (hd : finrank ℚ F ≤ b) (hnDImpl : n * D ≤ B) (hdisc : Real.log (discr F).natAbs ≤ max 1 J)
    (hE : S.SubmoduleDegreeLeFrameTrivData E k n D) (hu : LinearIndependent F u) (hspanImpl : Submodule.span F (Set.range u) = E)
    (htrImpl : ∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → (sizeMax F J).starRingEndEqPadicAlgCl.size
      ((S.frame c).aevalIdentityTrace (∏ a, (S.frame c).triv k (u a) ^ γ a)) ≤ b) :
    ∃ (f : Fin m → K) (lam : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) F),
      SubmoduleInfinitePlaceLamNormLeData E (S.iffLinearIndependentSubmodule E k) (S.norm B k)
        ((jump^[2] G b : ℕ) * ((discr F).natAbs : ℝ) ^ jump^[2] G b) f lam ∧
      (∀ a, f a = ∑ c, P a c • u c) ∧ (∀ a c, (sizeMax F J).size (P a c) ≤ jump^[2] G b) ∧
      ∀ a, 0 < lam a ∧ |Real.log (lam a)| ≤ (jump^[2] G b : ℕ) * max 1 J := by
  set L := max 1 J with hLdef
  have hL : (1 : ℝ) ≤ L := le_max_left _ _
  have hH := hG.jumpImpl
  set c := jump G b with hCEqAdd
  set q := jump^[2] G b with rangePolynomial_2
  have hc2Impl : 2 ≤ c := by have := hH.addBound_4 b; omega
  have idealInProof_67 : G^[1 + 40] b ≤ c := hG.xLeEffectiveForm (by norm_num) le_rfl
  have hcqImpl : 11 * c ≤ q := by
    have h1 : c ≤ (jump G)^[2] b := hH.up (i := 1) le_rfl (by omega)
    have h2 : 11 ≤ (jump G)^[2] b := hH.subalgebraBound (i := 0) (by norm_num)
    exact hG.xLeEffectiveForm_3 (k := 1) (n := 3) (by norm_num) (hH.mulLeMax h2 h1)
  obtain ⟨M, hM, hMulMemAdjoin⟩ := FrameFrameHeightOneSpectrumTrivData.logLeMax_4 hG (i := 1) (hG.lamInProof_2 1 hΦ) (hG.lamInProof_2 1 hm)
    (hG.lamInProof_2 1 hn) (hG.lamInProof_2 1 hB) (hG.lamInProof_2 1 hd) hnDImpl hE hu hspanImpl
    fun c γ hγ j => (sizeMax F J).aevalIdentityLeMax hG (i := 0) (htrImpl c γ hγ) j
  obtain ⟨f, lam, hf⟩ := hMulMemAdjoin.existsNumberFieldSubmodule hG hd hm (fun v s t => FrameFrameHeightOneSpectrumTrivData.normLeBound s t)
    (fun v a s => FrameFrameHeightOneSpectrumTrivData.normIdentity_16 a s)
  obtain ⟨P, -, hP, -, houseInProof_7, -⟩ := hMulMemAdjoin.pointEqGenus hf
  have hD1 : (1 : ℝ) ≤ ((discr F).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero F)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hAlgebraMapLeT : (c : ℝ) ≤ c * L := le_mul_of_one_le_right hc0.le hL
  have hLogLePow_12 : Real.log ((c : ℝ) * ((discr F).natAbs : ℝ) ^ c) ≤ 2 * (c * L) := by
    rw [Real.log_mul hc0.ne' (pow_ne_zero _ (by positivity)), Real.log_pow]
    have h1 := Real.log_le_self hc0.le
    have h2 := mul_le_mul_of_nonneg_left hdisc hc0.le
    linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMulMemAdjoin.pos
  have hMeasureLeAdd : Real.log M ≤ c * L :=
    hM.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast idealInProof_67) (zero_le_one.trans hL))
  have hLogEqLogNonneg_32 := Real.log_nonneg hM1
  have hqL : 11 * (c * L) ≤ q * L := by
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast hcqImpl : ((11 * c : ℕ) : ℝ) ≤ q) (zero_le_one.trans hL)
    push_cast at this
    linarith
  have hValuationDistinct_30 : c ≤ q := by omega
  refine ⟨f, lam, P, lamInProof_46 hf ?_ fun v x => FrameFrameHeightOneSpectrumTrivData.normNonneg x, hP,
    fun a i => sizeMaxIffMax.mpr ((houseInProof_7 a i).trans (by linarith)), fun a => ?_⟩
  · exact mul_le_mul (by exact_mod_cast hValuationDistinct_30) (pow_le_pow_right₀ hD1 hValuationDistinct_30) (by positivity) (by positivity)
  have hlo := hMulMemAdjoin.powLeLam_9 hf a
  have hhi := hMulMemAdjoin.completionIdentityLeToReal hf a
  have hM0Impl : (0 : ℝ) < M := by exact_mod_cast hMulMemAdjoin.pos
  have hpos : 0 < lam a := lt_of_lt_of_le (by positivity) hlo
  refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
  · have := Real.log_le_log (by positivity) hlo
    rw [Real.log_inv, Real.log_pow] at this
    push_cast at this
    linarith
  · have := Real.log_le_log hpos hhi
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith

end Arithmetic.CurveReduction
