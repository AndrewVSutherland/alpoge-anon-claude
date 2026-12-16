module
public import P.EllipticGaloisImages.FrobeniusAtPrimes.MulVecHshape
public import P.EllipticGaloisImages.FrobeniusAtPrimes.PowLeFinrank
public import P.EllipticGaloisImages.FrobeniusAtPrimes.SubLeLog
public import P.EllipticGaloisImages.FrobeniusAtPrimes.LogLeFinrank
public import P.EllipticGaloisImages.FrobeniusAtPrimes.FinrankLeHeightOneSpectrum
public import P.EllipticGaloisImages.FrobeniusAtPrimes.MatrixZMod
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.FoundationsLemmas
public import P.EllipticGaloisImages.TateParameters.JInvIdentity
public import P.EllipticGaloisImages.FrobeniusAtPrimes.NIdentity
public import P.EllipticGaloisImages.FrobeniusAtPrimes.PeriodPairNeN
public import P.EllipticGaloisImages.FrobeniusAtPrimes.WeierstrassCurveEquiv
public import P.DiophantineApplications.SuperellipticHeights.LogBound

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma asIdealIdentity_3 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
  have := q.isMaximal
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) q.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  refine ⟨⟨Q, hQ.isPrime, fun h => q.ne_bot ?_⟩, hQq⟩
  rw [← hQq, h, Ideal.under, Ideal.comap_bot_of_injective _ hinj]

private lemma jInvDistinct_3 (hT : KroneckerSymmetricSeparationData) {F : Type} [Field F]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (Λ : PeriodPair)
    (hΛ : CorollariesCondition_2 (W.map σ) Λ) (τ : ℍ) (complexInProof_17 : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (hPeriodPairMembership : ∀ α : ℂ, (∀ ω ∈ (periodPair_3 τ).lattice, α * ω ∈ (periodPair_3 τ).lattice) → ∃ n : ℤ, α = n) :
    jInv W ≠ 0 ∧ jInv W ≠ 1728 := by
  have hValueNeZero_15 : (W.map σ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero σ).2 hΔ
  have hJImpl := jInvIdentity hT.periodPair_7 _ hValueNeZero_15 Λ hΛ τ complexInProof_17
  have hmapImpl : jInv (W.map σ) = σ (jInv W) := by
    simp only [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]
  by_contra hcon
  have h01Impl : modularFormDiscriminant τ = 0 ∨ modularFormDiscriminant τ = 1728 := by
    rw [hJImpl, hmapImpl]
    rcases not_and_or.1 hcon with h | h
    · exact Or.inl (by rw [not_not.1 h, map_zero])
    · exact Or.inr (by rw [not_not.1 h]; exact map_ofNat σ 1728)
  obtain ⟨α, hα, hPowBound_88⟩ := periodPairNeN hT.prodEqCard hT.periodPair_7 τ h01Impl
  obtain ⟨n, hn⟩ := hPeriodPairMembership α hα
  exact hPowBound_88 n hn

theorem primeJInv (hT : KroneckerSymmetricSeparationData) (hEvalGtElim : NumberFieldMatrixInfinitePlaceData) (overInProof_24 : NumberFieldHeightOneSpectrum_4)
    (errInProof_16 : NumberFieldPrimeCondition_2) (hD : PrimeSubgroupCondition_2) (hTB : FInProof_2)
    (hL : RealCondition) : NumberFieldWeierstrassCurveCondition_12 := by
  intro F _ _ W σ p hΔ hValueNonneg_31 hp hbig
  have : Fact p.Prime := ⟨hp⟩
  have hh : 0 ≤ ht (jInv W) := valueNonneg_2 _
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hD1 : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)
  have hDiscrIdentity : |(discr F : ℝ)| = (((discr F).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hDiscrIdentity]
  rcases lt_or_ge p 1000 with hp1 | hp1
  · exact powLeMax_3 _ _ _ _ hd hD1 hh hp.two_le hp1
  obtain ⟨L, _, _, _, _, _, ι, -, W', e, τ, hPolynomialGtAlgebraMap, hW1Impl, -, hAlgebraMapIdentity_75, hValuationIff, he, hτ, -, hlift⟩ :=
    hEvalGtElim F W W σ p hΔ hΔ hp1
  obtain ⟨hHW_4, hMulNeZeroIffIdentity⟩ := hValuationIff rfl
  subst hAlgebraMapIdentity_75
  have hW' : ∀ i, W' i = W := by
    intro i
    fin_cases i
    exacts [hPolynomialGtAlgebraMap, hW1Impl]
  have hValueNonneg_71 : ∀ i, (W' i).Δ ≠ 0 := fun i => by rw [hW' i]; exact hΔ
  obtain ⟨Λ, hΛ, complexInProof_17, -⟩ := hτ 0
  rw [hPolynomialGtAlgebraMap] at hΛ
  have hPeriodPairMembership : ∀ α : ℂ, (∀ ω ∈ (periodPair_3 (τ 0)).lattice, α * ω ∈ (periodPair_3 (τ 0)).lattice) →
      ∃ n : ℤ, α = n :=
    fun α hα => nIdentity_12 hValueNonneg_31 Λ hΛ (τ 0) complexInProof_17 α hα
  have hj := jInvDistinct_3 hT hΔ _ Λ hΛ (τ 0) complexInProof_17 hPeriodPairMembership
  have hx : ∀ k, (![jInv W, jInv W - 1728, jInv W, jInv W - 1728] : Fin 4 → F) k ≠ 0 := by
    intro k
    fin_cases k <;> simp [hj.1, sub_ne_zero.2 hj.2]
  have hsum : ∑ k, ht ((![jInv W, jInv W - 1728, jInv W, jInv W - 1728] : Fin 4 → F) k) ≤
      4 * ht (jInv W) + 4 * Real.log 3456 := by
    have h1 := subLeLog_2 (jInv W)
    have h2 : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
    simp only [Fin.sum_univ_four]
    simp
    linarith
  rcases powLeFinrank errInProof_16 _ hx (ht (jInv W)) hh hsum p hp with
    hfin | ⟨-, l, q, hl, hLBound, hlpImpl, hlB, realInProof_36, hq, hq0Impl⟩
  · rwa [hDiscrIdentity] at hfin
  rw [hDiscrIdentity] at hlB
  have hqjImpl : vAdd q (jInv W) = 0 := by simpa using hq0Impl 0
  have hCastNeZeroDistinct_4 : vAdd q (jInv W - 1728) = 0 := by simpa using hq0Impl 1
  have hjW : ∀ i, (jInv (W' i) = 0 ∧ l % 3 = 1) ∨ (jInv (W' i) = 1728 ∧ l % 4 = 1) ∨
      (jInv (W' i) ≠ 0 ∧ jInv (W' i) ≠ 1728 ∧ vAdd q (jInv (W' i)) = 0 ∧
        vAdd q (jInv (W' i) - 1728) = 0) := fun i => by
    rw [hW' i]
    exact Or.inr (Or.inr ⟨hj.1, hj.2, hqjImpl, hCastNeZeroDistinct_4⟩)
  choose mvPolynomialInProof_19 hLogEqS using fun i => weierstrassCurveEquiv (W' i) p (e i) (he i)
  obtain ⟨w₀, hw₀⟩ := asIdealIdentity_3 (L := L) q
  obtain ⟨σ₀, hValuationGt⟩ := existsIsFrobeniusAt q l hl hq w₀ hw₀
  have hr₀ := mulVecZMod hT ι p hp1 (W' 0) (hValueNonneg_71 0) (e 0) (he 0) (τ 0) (hτ 0) l hl
    hLBound hlpImpl realInProof_36 q hq (by rw [hW' 0]; exact ⟨hj.1, hj.2, hqjImpl, hCastNeZeroDistinct_4⟩) w₀ hw₀ σ₀ hValuationGt _ (hLogEqS 0 σ₀)
  have hG := matrixZMod_25 hTB (W' 0) (hValueNonneg_71 0) p (by omega) (e 0) (he 0)
    (mvPolynomialInProof_19 0) (hLogEqS 0) (by rw [hW' 0]; exact hbig)
  obtain ⟨a, J, H, hJ0Impl, hHW_3, ha, hdetImpl, -, hHW_7, hH⟩ :=
    jNeTrace hD (by omega) (mvPolynomialInProof_19 0).range hG (mvPolynomialInProof_19 0 σ₀) ⟨σ₀, rfl⟩ hr₀
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := hL p _ hp1 hdetImpl
  obtain ⟨ρ, hPadicAlgCl_2, hbase, hconj⟩ := hlift _ N A r b β n m R hR (a • 1 + J) rfl
  have ha0 : a ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
      have := Nat.le_of_dvd two_pos h2p
      omega
    rcases ha with rfl | rfl
    · exact one_ne_zero
    · exact h2
  have kInProof : ρ ≠ 0 := by
    intro h0
    apply RedAlgebraMapMapAlgebraMapOnFunData.addNeZero_4 hR (by omega) ha0 hHW_3 hJ0Impl rfl hPeriodPairMembership
    have h := hPadicAlgCl_2
    rw [← hHW_4, h0, map_zero] at h
    exact h.symm
  have hidx : (H.comap (mvPolynomialInProof_19 0)).index ≤ 60 := by
    rw [Subgroup.index_comap]
    exact hHW_7
  let P : (L ≃ₐ[F] L) → Prop := fun σ' => ∃ c : ZMod p,
    ((mvPolynomialInProof_19 0 σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J =
      c • (J * ((mvPolynomialInProof_19 0 σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)))
  have hP : ∀ τ' ∈ H.comap (mvPolynomialInProof_19 0), P (τ' * σ₀ * τ'⁻¹) := by
    intro τ' hτ'
    obtain ⟨c, hc⟩ := hH _ hτ'
    refine ⟨c, ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact hc
  have finrankInProof_23 := finrankLeHeightOneSpectrum q l hl hq w₀ hw₀ σ₀ hValuationGt (H.comap (mvPolynomialInProof_19 0)) 60 hidx P hP
  have hSphereMembership : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = q.asIdeal ∧ ∃ σ', IsFrobeniusAtImpl l w σ' ∧ P σ'},
      NumberFieldMatrixCondition_2 p A N ρ (algebraMap F L (jInv W)) (algebraMap F L (jInv W)) w
        ((⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ / 6 : ℝ) * w.asIdeal.ramificationIdx (𝓞 F)) := by
    rintro w ⟨hw, σ', hσ', c, hc⟩
    have key := mulVecHshape hT ι p hp1 W' hValueNonneg_71 e he τ hτ hR (a • 1 + J) rfl hdetImpl ρ hPadicAlgCl_2
      kInProof l hl hLBound hlpImpl realInProof_36 q hq hjW w hw σ' hσ'
      (fun i => ((mvPolynomialInProof_19 i σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (fun i v => hLogEqS i σ' v)
      (Or.inr ⟨hPolynomialGtAlgebraMap.trans hW1Impl.symm, hHW_4, hMulNeZeroIffIdentity, a, c, J, rfl, hHW_3, hJ0Impl, hc⟩)
    rw [hPolynomialGtAlgebraMap, hW1Impl] at key
    convert key using 1
    ring
  have hsize : ∀ σ' : L →+* ℂ, log ‖σ' ρ‖ ≤ 10 ^ 30 * N * (log⁺ ‖σ' (algebraMap F L (jInv W))‖ +
      log⁺ ‖σ' (algebraMap F L (jInv W))‖ + log p ^ 3) := by
    intro σ'
    obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, hNormBound_2⟩ := hconj σ'
    have key := hR.size ψ' τ₁ τ₂ hψ'
    rwa [hj₁, hj₂, ← hNormBound_2] at key
  have hmainImpl := logLeFinrank_6 overInProof_24 ρ _ _ p N A hp hR.pos.1 hR.pole kInProof hbase hsize q _
    (fun w hw => hw.1) _ (by positivity) hSphereMembership 60 finrankInProof_23
  rw [algebraMapIdentity_10, hq] at hmainImpl
  refine powLeMax_7 _ _ _ p l hd hD1 hh hp.two_le hLBound hlB ?_
  have hL3 : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) 3
  have hDenLeH : 0 ≤ (finrank ℚ F : ℝ) * ht (jInv W) := mul_nonneg (Nat.cast_nonneg _) hh
  have algebraMapInProof_150 : 0 ≤ (finrank ℚ F : ℝ) * log (p : ℝ) ^ 3 := mul_nonneg (Nat.cast_nonneg _) hL3
  generalize (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ : ℝ) = X at hmainImpl ⊢
  push_cast at hmainImpl
  nlinarith

end Corollaries
