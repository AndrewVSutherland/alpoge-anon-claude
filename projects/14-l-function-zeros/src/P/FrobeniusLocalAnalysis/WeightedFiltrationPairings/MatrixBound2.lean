module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MLeNNeZero
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.CastCharZeroIntegerData
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ZMemRange
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.MatrixBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.FinrankBoundLeSubmodule
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentityLeMatrix
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SpanLeCard
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.SumMapToListFoldrConsTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem valueEqZero_1300 (E : LocalResolutionData L) {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} {X : MixedSampleSpace → expIdentity E.w.D q}
    (hf : E.MatrixPosCardBitsData m a q) (hX : IsUniformLocal X) : (E.ℛ.fractionRingAlgebraMap a q X).firstMoment = 0 := by
  obtain ⟨h1, hn, -, ha, hq⟩ := hf
  exact (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem spanEqSum_11 (E : LocalResolutionData L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (boxSum s u).firstMoment = ∑ i ∈ s, (u i).firstMoment := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).firstMoment = (l.map L2Filtration.firstMoment).sum := by
    intro l
    induction l with
    | nil => simpa using L2Filtration.valueEqZero_6
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, L2Filtration.addIdentity, ih]
  unfold boxSum
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem powEqSpanUniv : ∀ κ : ℕ, ∃ κ' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
    F.p.firstMoment = 0 ∧ F.spanUniv_3.firstMoment = 0 ∧ radius F.p ≤ E.Z ^ κ' ∧ radius F.spanUniv_3 ≤ E.Z ^ κ' := by
  intro κ
  obtain ⟨matrixInProof_11, hR⟩ := powBoundInProof_44 (L := L)
  obtain ⟨cF, hF⟩ := residueIdentityLeTop (L := L)
  refine ⟨κ + 2, matrixInProof_11 + cF, fun E hE F hM => ?_⟩
  obtain ⟨elimSym_2, -, -, -⟩ := hF E (hE.mono (by omega)) F
  obtain ⟨hUX, hElimEqBy_5, -, -⟩ := elimCoeffIdentity F
  have hHX_6 : E.MatrixPosCardBitsData F.m F.polynomialMvPolynomial F.q := elimSym_2 F.polynomialMvPolynomial (by simp) F.q (by simp)
  have hfsImpl : E.MatrixPosCardBitsData F.m F.s F.q₁ := elimSym_2 F.s (by simp) F.q₁ (by simp)
  have hfy : E.MatrixPosCardBitsData F.m F.y F.q₁ := elimSym_2 F.y (by simp) F.q₁ (by simp)
  have hUkImpl : ∀ k, IsUniformLocal (F.elimInProof_4 k) := fun k => SurjectiveEvalDistCommTheory.expIdentityEvalAddMonoidHom_2 E F.elimInProof_4 hElimEqBy_5 k
  have hp0 : F.p.firstMoment = 0 := by
    show (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X ⊞₂ boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 k)).firstMoment = 0
    rw [L2Filtration.addIdentity, valueEqZero_1300 E hHX_6 hUX, spanEqSum_11,
      Finset.sum_eq_zero fun k _ => valueEqZero_1300 E hfsImpl (hUkImpl k), add_zero]
  have hSpanUnivIdentity_4 : F.spanUniv_3.firstMoment = 0 := by
    show (boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 k)).firstMoment = 0
    rw [spanEqSum_11]
    exact Finset.sum_eq_zero fun k _ => valueEqZero_1300 E hfy (hUkImpl k)
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hnr : ∀ {q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} {X : MixedSampleSpace → expIdentity E.w.D q}, E.MatrixPosCardBitsData F.m a q → IsUniformLocal X →
      radius (E.ℛ.fractionRingAlgebraMap a q X) ≤ E.Z := by
    intro q _ a X hf hX
    have h := hR E (hE.mono (by omega)) F.m q a X hf hX
    have h0 := valueNonneg (E.ℛ.fractionRingAlgebraMap a q X)
    nlinarith
  have hsum : ∀ a : MeasurableBddAboveCarrier L, E.MatrixPosCardBitsData F.m a F.q₁ →
      radius (boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap a F.q₁ (F.elimInProof_4 k)) ≤ E.Z ^ (κ + 1) := by
    intro a hf
    have h1 := ArtinLSeries.NEqAdmTheory.AevalIffSymPosSingleDotProductData.spanLeCard_3 (E := E) Finset.univ fun k => E.ℛ.fractionRingAlgebraMap a F.q₁ (F.elimInProof_4 k)
    have h2 : ∑ k : Fin F.M, radius (E.ℛ.fractionRingAlgebraMap a F.q₁ (F.elimInProof_4 k)) ≤ ∑ _k : Fin F.M, E.Z :=
      Finset.sum_le_sum fun k _ => hnr hf (hUkImpl k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (F.M : ℝ) * E.Z ≤ E.Z ^ κ * E.Z := mul_le_mul_of_nonneg_right hM (by linarith)
    rw [pow_succ]
    linarith
  have hPowEqLeTrans_11 : E.Z ≤ E.Z ^ (κ + 1) := by simpa using pow_le_pow_right₀ hZ1 (show 1 ≤ κ + 1 by omega)
  have hZ2 : 2 * E.Z ^ (κ + 1) ≤ E.Z ^ (κ + 2) := by
    rw [show κ + 2 = (κ + 1) + 1 by omega, pow_succ E.Z (κ + 1)]; nlinarith [one_le_pow₀ (n := κ + 1) hZ1, E.hZBound]
  refine ⟨hp0, hSpanUnivIdentity_4, ?_, ?_⟩
  · show radius (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X ⊞₂ boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 k)) ≤ _
    have h1 := ArtinLSeries.SumMapLeLogIffExpLeTheory.spanLeCard (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X) (boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 k))
    have h2 := hnr hHX_6 hUX
    have h3 := hsum F.s hfsImpl
    linarith
  · have h3 := hsum F.y hfy
    have : radius F.spanUniv_3 ≤ E.Z ^ (κ + 1) := h3
    linarith [one_le_pow₀ (n := κ + 1) hZ1]

theorem matrixBound_200 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData,
    (F.M : ℝ) ≤ E.Z ^ κ → (∀ j, -(E.Z ^ k)⁻¹ ≤ conePairing (F.matrixInProof_23 j) F.p) ∧ -(E.Z ^ k)⁻¹ ≤ conePairing F.p F.subgroupEquiv_3 := by
  intro κ k
  obtain ⟨cF, hF⟩ := residueIdentityLeTop (L := L)
  refine ⟨cF + (k + 2 * κ + 3), fun E hE F hM => ?_⟩
  obtain ⟨elimSym_2, -, -, -⟩ := hF E (hE.mono (by omega)) F
  obtain ⟨hUX, hElimEqBy_5, hUc, -⟩ := elimCoeffIdentity F
  have hUkImpl : ∀ k, IsUniformLocal (F.elimInProof_4 k) := fun k => SurjectiveEvalDistCommTheory.expIdentityEvalAddMonoidHom_2 E F.elimInProof_4 hElimEqBy_5 k
  have hHX_6 : E.MatrixPosCardBitsData F.m F.polynomialMvPolynomial F.q := elimSym_2 F.polynomialMvPolynomial (by simp) F.q (by simp)
  have hfsImpl : E.MatrixPosCardBitsData F.m F.s F.q₁ := elimSym_2 F.s (by simp) F.q₁ (by simp)
  have hfc : E.MatrixPosCardBitsData F.m F.c F.q := elimSym_2 F.c (by simp) F.q (by simp)
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have hneg : ∀ {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : MeasurableBddAboveCarrier L} {X : MixedSampleSpace → expIdentity E.w.D q}
      {X' : MixedSampleSpace → expIdentity E.w.D q'}, E.MatrixPosCardBitsData F.m a q → E.MatrixPosCardBitsData F.m a' q' → IsUniformLocal X → IsUniformLocal X' →
      -(E.sc.e * E.sc.T ^ 2) ≤ conePairing (E.ℛ.fractionRingAlgebraMap a q X) (E.ℛ.fractionRingAlgebraMap a' q' X') := by
    intro q q' _ _ a a' X X' hf hf' hX hX'
    obtain ⟨h1, hn, -, ha, hq⟩ := hf
    obtain ⟨h1Impl, hn', -, ha', hq'⟩ := hf'
    exact E.ℛ.powLeMatrix_5 hc1 ⟨h1, hn, E.g, E.logBound, E.hMulLeB, ha⟩ ⟨h1Impl, hn', E.g, E.logBound, E.hMulLeB, ha'⟩ hq hq' hX hX'
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.valuePos.le (by positivity)
  have hPowEqMono_9 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2 * κ + 1))⁻¹ := IsGaloisTopTheory.powBoundInProof_833 E _ (hE.mono (by omega))
  set ε := E.sc.e * E.sc.T ^ 2 with hε
  have hSpanIdentity : F.p = E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X ⊞₂ boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 k) := rfl
  have h1 : ∀ j, -((F.M : ℝ) + 1) * ε ≤ conePairing (F.matrixInProof_23 j) F.p := by
    intro j
    rw [hSpanIdentity]
    have hb := matrixBound (F.matrixInProof_23 j) (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X) (boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 k))
    have ht := LimTendstoAtTopAntiData.matrixBound_30 Finset.univ (fun k => E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 k)) (F.matrixInProof_23 j)
    have h0 : -ε ≤ conePairing (F.matrixInProof_23 j) (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X) := hneg hfc hHX_6 (hUc j) hUX
    have hs : ∑ _k : Fin F.M, (-ε) ≤ ∑ k : Fin F.M, conePairing (F.matrixInProof_23 j) (E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 k)) :=
      Finset.sum_le_sum fun k _ => hneg hfc hfsImpl (hUc j) (hUkImpl k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have h2 : -((F.M : ℝ) * ((F.M : ℝ) + 1)) * ε ≤ conePairing F.p F.C := by
    have ht := LimTendstoAtTopAntiData.matrixBound_30 Finset.univ F.matrixInProof_23 F.p
    have hl : ∀ l, -((F.M : ℝ) + 1) * ε ≤ conePairing F.p (F.matrixInProof_23 l) := fun l => by rw [matrixIdentity]; exact h1 l
    have hs : ∑ _l : Fin F.M, (-((F.M : ℝ) + 1) * ε) ≤ ∑ l : Fin F.M, conePairing F.p (F.matrixInProof_23 l) :=
      Finset.sum_le_sum fun l _ => hl l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hC : boxSum Finset.univ F.matrixInProof_23 = F.C := rfl
    rw [hC] at ht
    linarith
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.addBound_30
  have hK : 0 ≤ (F.M : ℝ) * ((F.M : ℝ) + 1) * ε := by positivity
  have h3 : -((F.M : ℝ) * ((F.M : ℝ) + 1) * ε) ≤ conePairing F.p F.subgroupEquiv_3 := by
    have hcmImpl : conePairing F.p F.subgroupEquiv_3 = (((F.M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * conePairing F.p F.C := by
      show conePairing F.p ((F.M : ℝ≥0)⁻¹ • F.C) = _
      rw [matrixIdentity_2]
    rw [hcmImpl]
    push_cast
    have ht0Impl : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
    have ht1Impl : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    have h4 := mul_le_mul_of_nonneg_left h2 ht0Impl
    have h5 := mul_le_of_le_one_left hK ht1Impl
    linarith
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hcountImpl : (F.M : ℝ) * ((F.M : ℝ) + 1) ≤ 2 * E.Z ^ (2 * κ) := by
    have hPowEqPowAdd : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ hZ1
    have h6Impl : (F.M : ℝ) + 1 ≤ 2 * E.Z ^ κ := by linarith
    calc (F.M : ℝ) * ((F.M : ℝ) + 1) ≤ E.Z ^ κ * (2 * E.Z ^ κ) :=
          mul_le_mul hM h6Impl (by positivity) (by positivity)
      _ = 2 * E.Z ^ (2 * κ) := by rw [two_mul κ, pow_add]; ring
  have hkeyImpl : 2 * E.Z ^ (2 * κ) * (E.Z ^ (k + 2 * κ + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hA : 0 < E.Z ^ (2 * κ) := by positivity
    have hB : 0 < E.Z ^ k := by positivity
    rw [show E.Z ^ (k + 2 * κ + 1) = E.Z ^ (2 * κ) * E.Z ^ k * E.Z by rw [pow_succ, pow_add]; ring]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have he : (E.Z ^ k)⁻¹ * (E.Z ^ (2 * κ) * E.Z ^ k * E.Z) = E.Z ^ (2 * κ) * E.Z := by
      field_simp
    rw [he]
    nlinarith
  have hbig : (F.M : ℝ) * ((F.M : ℝ) + 1) * ε ≤ (E.Z ^ k)⁻¹ := by
    have h7 := mul_le_mul hcountImpl hPowEqMono_9 hε0 (by positivity)
    linarith
  have finsuppSingle_53 : ((F.M : ℝ) + 1) * ε ≤ (F.M : ℝ) * ((F.M : ℝ) + 1) * ε := by
    have h8Impl : 0 ≤ ((F.M : ℝ) + 1) * ε := by positivity
    nlinarith
  refine ⟨fun j => ?_, by linarith⟩
  have := h1 j
  linarith

end ArtinLSeries.LocalResolutionData.SumMapToListFoldrConsTheory_2

end
