module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExistsLocalResolutionDataNeZero
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ToExt
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ToExtSqrt
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.ToExtSuffixConsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem toExtInProof_15 {w : QuantitativeImpl.PairMemDomUpperData L} {ρ ρ' o o' : ℝ} {z : w.W.M.F} (h : subringPadicAlgCl w.toExt ρ o z) (hρ : ρ ≤ ρ')
    (ho : o ≤ o') : subringPadicAlgCl w.toExt ρ' o' z := by
  obtain ⟨z', hz', hd⟩ := h
  exact ⟨z', StepCondition.mono hz' hρ, hd.trans ho⟩

private theorem toExtCard {w : QuantitativeImpl.PairMemDomUpperData L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) {ρ o : ℝ}
    (h : ∀ i ∈ s, subringPadicAlgCl w.toExt ρ o (u i)) : subringPadicAlgCl w.toExt (s.card * ρ) (s.card * o) (boxSum s u) := by
  have key : ∀ l : List σ, (∀ i ∈ l, subringPadicAlgCl w.toExt ρ o (u i)) →
      subringPadicAlgCl w.toExt (l.length * ρ) (l.length * o) ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨0, ExpectSumCommExpectConstTheory.negNonposTransLt (by simp), by simp⟩
    | cons x l ih =>
      intro hl
      have hx := hl x (by simp)
      have hr := ih fun i hi => hl i (by simp [hi])
      have e1 : ((x :: l).length : ℝ) * ρ = ρ + l.length * ρ := by rw [List.length_cons]; push_cast; ring
      have e2 : ((x :: l).length : ℝ) * o = o + l.length * o := by rw [List.length_cons]; push_cast; ring
      rw [List.map_cons, List.foldr_cons, e1, e2]
      exact QuantitativeNeZeroSubmoduleDepthData.toExtInProof_14 hx hr
  unfold boxSum
  rw [← Finset.length_toList s]
  exact key _ fun i hi => h i (Finset.mem_toList.mp hi)

private theorem spanEqZero_2 {w : QuantitativeImpl.PairMemDomUpperData L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i ∈ s, (u i).firstMoment = 0) : (boxSum s u).firstMoment = 0 := by
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).firstMoment = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).firstMoment = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using L2Filtration.valueEqZero_6
    | cons x l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons, L2Filtration.addIdentity, hl x (by simp), ih fun i hi => hl i (by simp [hi]),
        add_zero]
  unfold boxSum
  exact key _ fun i hi => h i (Finset.mem_toList.mp hi)

private theorem distBound_15 {w : QuantitativeImpl.PairMemDomUpperData L} (x y : w.W.M.F) : radius x ≤ radius y + dist x y := by
  have h0 : ∀ z : w.W.M.F, radius z = dist 0 z := fun z => by rw [← distIdentity_4 (0 : w.W.M.F) z, xIdentity]
  rw [h0 x, h0 y, dist_comm x y]
  exact dist_triangle _ _ _

theorem valuationPrimesBound : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (m : ℕ) (a : ν → MeasurableBddAboveCarrier L)
      (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (Γ : μ → Type) [∀ j, Fintype (Γ j)]
      (Y : ∀ j, MixedSampleSpace → Γ j) (s : ν → ℝ≥0) (t : μ → ℝ≥0), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) → (∀ i, IsUniformLocal (X i)) → (∀ j, IsUniformLocal (Y j)) →
      (∀ j, Real.log (Fintype.card (Γ j)) ≤ E.Z ^ κ) → (∀ i, s i ≤ 1) → (∀ j, t j ≤ 1) →
      E.valuationPrimes ((boxSum Finset.univ fun i => s i • E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) ⊞₂
        boxSum Finset.univ fun j => t j • entropyFiltration E.w.W (Y j)) := by
  intro κ
  obtain ⟨c₀, hc₀⟩ := existsLocalResolutionDataNeZero (L := L)
  refine ⟨max c₀ (4 * κ + 4), ?_⟩
  intro E hE ν μ _ _ _ _ m a q _ X Γ _ Y s t hν hμ hF hX hY hΓ hs ht
  have distInProof_12 : E.SubringLamCondition c₀ := hE.mono (le_max_left _ _)
  have hZT : E.Z ^ (max c₀ (4 * κ + 4)) ≤ E.sc.T := hE.2.1
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZ0 : (0 : ℝ) ≤ E.Z := zero_le_one.trans hZ1
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hpowImpl : ∀ k : ℕ, k ≤ 4 * κ + 4 → E.Z ^ k ≤ E.sc.T := fun k hk =>
    (pow_le_pow_right₀ hZ1 (hk.trans (le_max_right _ _))).trans hZT
  have hderivPowAt : (10 : ℝ) ^ 8 ≤ E.sc.T := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ E.Z ^ 4 := pow_le_pow_left₀ (by norm_num) E.hZBound 4
      _ ≤ E.sc.T := hpowImpl 4 (by omega)
  have hPowEqLeTrans_11 : 4 * E.Z ^ κ ≤ Real.sqrt E.sc.T := by
    have hsq : (4 * E.Z ^ κ) ^ 2 ≤ E.sc.T := by
      calc (4 * E.Z ^ κ) ^ 2 = 16 * E.Z ^ (2 * κ) := by ring
        _ ≤ E.Z * E.Z ^ (2 * κ) := mul_le_mul_of_nonneg_right (by linarith [E.hZBound]) (by positivity)
        _ = E.Z ^ (2 * κ + 1) := by ring
        _ ≤ E.sc.T := hpowImpl _ (by omega)
    calc 4 * E.Z ^ κ = Real.sqrt ((4 * E.Z ^ κ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt E.sc.T := Real.sqrt_le_sqrt hsq
  have hAevalIdentity_10 : E.Z ^ κ ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have hSBound_4 : 0 ≤ E.sc.T ^ (1 / 4 : ℝ) := Real.rpow_nonneg hT0Impl.le _
    have h4 : (E.sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = E.sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
      norm_num
    rw [← pow_le_pow_iff_left₀ (pow_nonneg hZ0 κ) hSBound_4 (by norm_num : (4 : ℕ) ≠ 0), h4, ← pow_mul]
    exact hpowImpl _ (by omega)
  have hs1 : (1 : ℝ) ≤ Real.sqrt E.sc.T := by simpa using Real.sqrt_le_sqrt coefficientNormInProof
  have hSqrtEqMulSelfSqrt : Real.sqrt E.sc.T * Real.sqrt E.sc.T = E.sc.T := Real.mul_self_sqrt hT0Impl.le
  have hN : (Fintype.card ν : ℝ) + Fintype.card μ ≤ Real.sqrt E.sc.T / 2 := by linarith
  have hrd : ∀ i ∈ (Finset.univ : Finset ν),
      subringPadicAlgCl E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (s i • E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) :=
    fun i _ => QuantitativeNeZeroSubmoduleDepthData.toExtInProof_12 (hs i) (hc₀ E distInProof_12 m (q i) (a i) (X i) (hF i) (hX i))
  have hptImpl : ∀ j ∈ (Finset.univ : Finset μ),
      subringPadicAlgCl E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (t j • entropyFiltration E.w.W (Y j)) := by
    intro j _
    refine QuantitativeNeZeroSubmoduleDepthData.toExtInProof_12 (ht j) (ToExtSqrtPosTheory.toExtSqrt E.w (hY j).1 hderivPowAt ?_)
    rw [(hY j).H]
    exact (hΓ j).trans hAevalIdentity_10
  have hRLeG := QuantitativeNeZeroSubmoduleDepthData.toExtInProof_14 (toExtCard _ _ hrd) (toExtCard _ _ hptImpl)
  rw [Finset.card_univ, Finset.card_univ] at hRLeG
  have hρ : (Fintype.card ν : ℝ) * Real.sqrt E.sc.T + Fintype.card μ * Real.sqrt E.sc.T ≤ E.sc.T / 2 := by
    have := mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg E.sc.T)
    nlinarith
  have ho : (Fintype.card ν : ℝ) * (E.sc.T ^ 3)⁻¹ + Fintype.card μ * (E.sc.T ^ 3)⁻¹ ≤ (E.sc.T ^ 2)⁻¹ := by
    have cardInProof_125 : (Fintype.card ν : ℝ) + Fintype.card μ ≤ E.sc.T := by nlinarith
    calc (Fintype.card ν : ℝ) * (E.sc.T ^ 3)⁻¹ + Fintype.card μ * (E.sc.T ^ 3)⁻¹
        = ((Fintype.card ν : ℝ) + Fintype.card μ) * (E.sc.T ^ 3)⁻¹ := by ring
      _ ≤ E.sc.T * (E.sc.T ^ 3)⁻¹ := mul_le_mul_of_nonneg_right cardInProof_125 (by positivity)
      _ = (E.sc.T ^ 2)⁻¹ := by field_simp
  have hB : (E.sc.T ^ 2)⁻¹ ≤ E.sc.T / 2 := (inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)).trans (by linarith)
  unfold LocalResolutionData.valuationPrimes MatrixDerivationCondition
  refine ⟨⟨?_, ?_⟩, toExtInProof_15 hRLeG (hρ.trans (by linarith)) ho⟩
  ·
    have hm1 : ∀ i ∈ (Finset.univ : Finset ν), (s i • E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)).firstMoment = 0 := by
      intro i _
      have hmem : (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i), E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)) ∈ neZeroSubmodule E.ℛ E.g :=
        ⟨m, q i, inferInstance, a i, a i, X i, (hF i).1, (hF i).2.1, (hF i).2.2.2.1, (hF i).2.2.2.1,
          (hF i).2.2.2.2, hX i, rfl⟩
      have h0 : (E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)).firstMoment = 0 := (E.indep.size _ _ hmem).1.1
      rw [L2Filtration.mulIdentity_2, h0, mul_zero]
    have hm2Impl : ∀ j ∈ (Finset.univ : Finset μ), (t j • entropyFiltration E.w.W (Y j)).firstMoment = 0 := by
      intro j _
      have h0 : (entropyFiltration E.w.W (Y j)).firstMoment = 0 := (E.w.W.normIdentity (setoidKer (hY j).1)).1
      rw [L2Filtration.mulIdentity_2, h0, mul_zero]
    rw [L2Filtration.addIdentity, spanEqZero_2 _ _ hm1, spanEqZero_2 _ _ hm2Impl, add_zero]
  ·
    obtain ⟨z', hz', hd⟩ := hRLeG
    have hENNRealGt : ArithmeticProofFramework.totalRank (E.w.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact E.w.W.mass
    have hnzImpl := ExpectSumCommExpectConstTheory.rBound_6 hENNRealGt (by positivity) hz'
    refine (distBound_15 _ z').trans ?_
    linarith

end ArtinLSeries.ToExtSuffixConsTheory

end
