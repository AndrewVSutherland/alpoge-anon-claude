module
public import P.GaloisPrimeEstimates.ResidueVariableParts.PartGram
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv2
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SpanEqCone
public import P.GaloisPrimeEstimates.ModulusChanges.ZModGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

private theorem rangeIoiLeLog_3 {sc : UltrafilterTendstoAtTopRepData} {ν : Type} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (inrInProof_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ inrInProof_2, a i = 0)
    (J : ∀ i : inrInProof_2, w.AtTopMeasureCondition sc i.1.2 (AlgebraicNumbersImpl i.1.1) (a i.1)) {P : Nat.Primes} (errInProof_14 : P ∈ sc.ω.S) (γ : ν)
    (τ' : L ≃ₐ[ℚ] L) : rangeIoi sc.n (a (γ, τ')) (a (γ, τ')) ≤ sc.n * Real.log sc.Y := by
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.naturalInProof P errInProof_14
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by linarith [(sc.existsComputableEffectiveCase P errInProof_14).2]
  by_cases h : (γ, τ') ∈ inrInProof_2
  · have Ji := J ⟨(γ, τ'), h⟩
    have hs : ∀ m μ, a (γ, τ') m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
      ⟨(Ji.supp m μ h').1, by linarith [(Ji.supp m μ h').2, (sc.existsComputableEffectiveCase P errInProof_14).1, (sc.existsComputableEffectiveCase P errInProof_14).2]⟩
    exact rangeIoiLeLog Ji.of_applyInProof.1 Ji.le_one hHahnSeriesIdentity hs
  · rw [ha0 _ h]
    have : rangeIoi sc.n (0 : ℕ → ℝ → ℝ≥0) 0 = 0 := by simp [rangeIoi]
    rw [this]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hHahnSeriesIdentity)

theorem inrInProof_11 {sc : UltrafilterTendstoAtTopRepData} {ν : Type} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (inrInProof_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ inrInProof_2, a i = 0)
    (J : ∀ i : inrInProof_2, w.AtTopMeasureCondition sc i.1.2 (AlgebraicNumbersImpl i.1.1) (a i.1)) (hc : w.algebraMapInProof ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} (hX : IsUniformLocal X) :
    |radius (w.spanUniv_11 inrInProof_2 J γ X) ^ 2 - PairMemDomUpperData.rangeIoi_15 sc a γ| ≤ o := by
  classical
  obtain ⟨P, errInProof_14, s, hs, E, hE, hd⟩ := HconeSysTheory.zModGt_24 w inrInProof_2 ha0 J hc γ hX
  have h7 := sc.ω.naturalInProof P errInProof_14
  have hlo : sc.lo ≤ (P : ℝ) := (sc.existsComputableEffectiveCase P errInProof_14).1
  have hJImpl : ∀ τ' ∈ s, (γ, τ') ∈ inrInProof_2 := fun τ' h => (hs τ').1 h
  have hcone := HconeSysTheory.spanEqCone w P h7 s (a := fun τ' => a (γ, τ'))
    (fun τ' h => (J ⟨(γ, τ'), hJImpl τ' h⟩).of_applyInProof) hE
  have hfam : PairMemDomUpperData.rangeIoi_15 sc a γ = ∑ τ' ∈ s, rangeIoi sc.n (a (γ, τ')) (a (γ, τ')) := by
    unfold PairMemDomUpperData.rangeIoi_15
    refine (Finset.sum_subset (Finset.subset_univ s) fun τ' _ h => ?_).symm
    rw [ha0 _ fun h' => h ((hs τ').2 h')]
    simp [rangeIoi]
  have hc2Impl : radius (boxSum s fun τ' => w.derivationInProof.coneImpl P sc.n (a (γ, τ')) (E τ')) ^ 2 = PairMemDomUpperData.rangeIoi_15 sc a γ := by
    rw [hcone, hfam]
    refine Finset.sum_congr rfl fun τ' h => ?_
    have Ji := J ⟨(γ, τ'), hJImpl τ' h⟩
    exact coneIdentity_8 w.fueterPolyaConjectureStatement hlo Ji.supp Ji.supp
  set c := radius (boxSum s fun τ' => w.derivationInProof.coneImpl P sc.n (a (γ, τ')) (E τ')) with hCEqAdd
  set x := radius (w.spanUniv_11 inrInProof_2 J γ X)
  set D : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hD
  have hD1 : 1 ≤ D := by
    rw [hD]; exact_mod_cast Fintype.card_pos
  have hT := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have hEBound : sc.e * sc.T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right sc.addLeLog (by linarith : (0 : ℝ) ≤ sc.T)
    rwa [div_mul_cancel₀ 1 (by linarith : sc.T ≠ 0)] at this
  have hgT : PairMemDomUpperData.rangeIoi_15 sc a γ ≤ D * sc.T := by
    unfold PairMemDomUpperData.rangeIoi_15
    calc ∑ τ', rangeIoi sc.n (a (γ, τ')) (a (γ, τ')) ≤ ∑ rangeIoi_17 : L ≃ₐ[ℚ] L, sc.T :=
          Finset.sum_le_sum fun τ' _ => (rangeIoiLeLog_3 w inrInProof_2 ha0 J errInProof_14 γ τ').trans sc.hLogLeT
      _ = D * sc.T := by simp [hD]
  have hc0 : 0 ≤ c := valueNonneg _
  have hMulEqBy_84 : c ≤ D * sc.T := by
    have h1 : 1 ≤ D * sc.T := by nlinarith
    nlinarith [hc2Impl, hgT]
  have hx0 : 0 ≤ x := valueNonneg _
  set δ := 100 * D * sc.e * sc.T with hδ
  have hValueNonneg : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 100 * D := by
    rw [hδ, mul_assoc (100 * D)]; nlinarith
  have hxc : x ≤ c + δ := by linarith [(abs_le.1 hd).2]
  have hsq : |x ^ 2 - c ^ 2| ≤ δ * (2 * c + δ) := by
    rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + c)]
    exact mul_le_mul hd (by linarith) (by linarith) hValueNonneg
  rw [← hc2Impl]
  refine hsq.trans ?_
  have hk : 0 ≤ D ^ 2 * sc.e * sc.T := by positivity
  calc δ * (2 * c + δ) ≤ δ * (2 * (D * sc.T) + 100 * D) := by gcongr
    _ = 200 * (D ^ 2 * sc.e * sc.T ^ 2) + 10000 * (D ^ 2 * sc.e * sc.T) := by rw [hδ]; ring
    _ ≤ 1000 * D ^ 2 * sc.e * sc.T ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hT hk]
    _ ≤ o := ho

theorem inrLeCard_2 {sc : UltrafilterTendstoAtTopRepData} {ν : Type} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (inrInProof_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ inrInProof_2, a i = 0)
    (J : ∀ i : inrInProof_2, w.AtTopMeasureCondition sc i.1.2 (AlgebraicNumbersImpl i.1.1) (a i.1)) (hc : w.algebraMapInProof ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} (hX : IsUniformLocal X) (hPrimrecSuccIdentity : o ≤ 1) :
    radius (w.spanUniv_11 inrInProof_2 J γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := by
  classical
  obtain ⟨P, errInProof_14, -⟩ := HconeSysTheory.zModGt_24 w inrInProof_2 ha0 J hc γ hX
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.naturalInProof P errInProof_14
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by linarith [(sc.existsComputableEffectiveCase P errInProof_14).2]
  have hg := inrInProof_11 w inrInProof_2 ha0 J hc ho γ hX
  have hk : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, w.cardEqFinrank]
  have hk1Impl : (1 : ℝ) ≤ Fintype.card w.D := by
    rw [← hk]; exact_mod_cast Fintype.card_pos
  have hnl : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hHahnSeriesIdentity)
  have hfam : PairMemDomUpperData.rangeIoi_15 sc a γ ≤ Fintype.card w.D * (sc.n * Real.log sc.Y) := by
    unfold PairMemDomUpperData.rangeIoi_15
    calc ∑ τ', rangeIoi sc.n (a (γ, τ')) (a (γ, τ')) ≤ ∑ rangeIoi_17 : L ≃ₐ[ℚ] L, (sc.n * Real.log sc.Y) :=
          Finset.sum_le_sum fun τ' _ => rangeIoiLeLog_3 w inrInProof_2 ha0 J errInProof_14 γ τ'
      _ = Fintype.card w.D * (sc.n * Real.log sc.Y) := by simp [← hk]
  have hkkImpl : (Fintype.card w.D : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 := by nlinarith
  have := (abs_le.1 hg).2
  calc radius (w.spanUniv_11 inrInProof_2 J γ X) ^ 2 ≤ Fintype.card w.D * (sc.n * Real.log sc.Y) + 1 := by linarith
    _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * (sc.n * Real.log sc.Y) + 1 := by gcongr
    _ = 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := by ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory
