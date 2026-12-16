module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ArtinLSeriesLocalResolutionData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.AddIdentity
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.Framework.SubmoduleSystems.CAT0Geometry.HstTendstoCoeAtTop
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : LocalResolutionData L)

theorem rangeIdentity_142 {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → MvPolynomialSubringCondition L} {n m F : ℕ} {Λ : ℝ}
    (h : E.NLeMDepthLeDisjointNLeMData f n m F Λ) (g : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℕ → ℝ) :
    ∑ a, ∑ τ, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, ∑ l ∈ Finset.range (f a τ j), g (E.logInProof_8 (τ, j)) (E.artinLSeriesLocalResolutionData_6 j) l =
      ∑ V ∈ E.kernelInProof, ∑ k ∈ Finset.range (E.artinLSeriesLocalResolutionData_10 V), ∑ l ∈ Finset.range (E.artinLSeriesLocalResolutionData_9 (artinLSeriesLocalResolutionData_3 f) V k), g V k l := by
  classical
  have hCardEqBy_15 : ∀ x : (L ≃ₐ[ℚ] L) × ℕ,
      ∑ a, ∑ l ∈ Finset.range (f a x.1 x.2), g (E.logInProof_8 x) (E.artinLSeriesLocalResolutionData_6 x.2) l =
        ∑ l ∈ Finset.range (artinLSeriesLocalResolutionData_3 f x.1 x.2), g (E.logInProof_8 x) (E.artinLSeriesLocalResolutionData_6 x.2) l := by
    intro x
    by_cases h0 : ∀ a, f a x.1 x.2 = 0
    · simp [artinLSeriesLocalResolutionData_3, h0]
    · push_neg at h0
      obtain ⟨a₀, ha₀⟩ := h0
      have hz : ∀ b, b ≠ a₀ → f b x.1 x.2 = 0 := fun b hb => (h.disjoint b a₀ hb x.1 x.2).resolve_right ha₀
      rw [Finset.sum_eq_single a₀ (fun b _ hb => by rw [hz b hb]; simp) (by simp)]
      have hs : artinLSeriesLocalResolutionData_3 f x.1 x.2 = f a₀ x.1 x.2 :=
        Finset.sum_eq_single a₀ (fun b _ hb => hz b hb) (by simp)
      rw [hs]
  have e1 : ∑ a, ∑ τ, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, ∑ l ∈ Finset.range (f a τ j), g (E.logInProof_8 (τ, j)) (E.artinLSeriesLocalResolutionData_6 j) l =
      ∑ x ∈ Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure,
        ∑ l ∈ Finset.range (artinLSeriesLocalResolutionData_3 f x.1 x.2), g (E.logInProof_8 x) (E.artinLSeriesLocalResolutionData_6 x.2) l := by
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hCardEqBy_15 (τ, j)
  rw [e1]
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x : (L ≃ₐ[ℚ] L) × ℕ => (⟨E.logInProof_8 x, E.artinLSeriesLocalResolutionData_6 x.2⟩ : Σ _ : (L ≃ₐ[ℚ] L) × ℕ, ℕ))
    (fun p : (Σ _ : (L ≃ₐ[ℚ] L) × ℕ, ℕ) => E.iteratedPreimageCoord p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx2 : x.2 < E.intermediateFieldAlgebraicClosure := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
    exact ⟨Finset.mem_image_of_mem _ hx, (E.logIdentity_59 x hx2).2⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
    exact (E.logIdentity_97 hp.1 hp.2).2
  · intro x hx
    have hx2 : x.2 < E.intermediateFieldAlgebraicClosure := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    exact (E.logIdentity_59 x hx2).1
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨V, k⟩ := p
    obtain ⟨hT, hlt⟩ := E.logIdentity_97 hp.1 hp.2
    have h2 := E.logIdentity_59 (E.iteratedPreimageCoord V k) hlt
    rw [hT] at h2
    obtain ⟨h2aImpl, h2b⟩ := h2
    have hk1Impl : k * E.m₁ ≤ V.2 := (Nat.le_div_iff_mul_le (by linarith [E.hOneBound_2])).1
      (Nat.lt_succ_iff.1 hp.2)
    have hk2Impl : E.artinLSeriesLocalResolutionData_6 (E.iteratedPreimageCoord V k).2 * E.m₁ ≤ V.2 :=
      (Nat.le_div_iff_mul_le (by linarith [E.hOneBound_2])).1 (Nat.lt_succ_iff.1 h2b)
    have hsnd := congrArg Prod.snd h2aImpl
    simp only [iteratedPreimageCoord] at hsnd hk2Impl
    have hmul : E.artinLSeriesLocalResolutionData_6 (V.2 - k * E.m₁) * E.m₁ = k * E.m₁ := by omega
    have hk : E.artinLSeriesLocalResolutionData_6 (V.2 - k * E.m₁) = k :=
      Nat.eq_of_mul_eq_mul_right (by linarith [E.hOneBound_2]) hmul
    simp only [iteratedPreimageCoord, Sigma.mk.injEq, heq_eq_eq]
    exact ⟨hT, hk⟩
  · intro x hx
    have hx2 : x.2 < E.intermediateFieldAlgebraicClosure := Finset.mem_range.1 (Finset.mem_product.1 hx).2
    obtain ⟨h1, h2⟩ := E.logIdentity_59 x hx2
    simp only [artinLSeriesLocalResolutionData_9, if_pos h2, h1]

theorem idealInclusion_3 (g : MvPolynomialSubringCondition L) {m q : ℕ} (hg : ∀ τ j, g τ j ≤ m) (h1 : 1 ≤ m) (h2 : m ≤ E.sc.n)
    (h3 : (m : ℝ) ≤ E.Z) (hq : IntegralIdentityLogCondition E.w E.sc m q) : E.MatrixPosCardBitsData m (E.idealInclusion g) q := ⟨h1, h2, h3, IsGaloisNeZeroTheory_2.subringIdealInclusion E hg, hq⟩

theorem oneLeIffNeZeroNeZero {m F q : ℕ} (h : E.TopCondition m (2 * F) q) : E.NumberFieldCloseLogHeightSetupData m F q := by
  obtain ⟨h1, h2, h3⟩ := h
  have hOneBound_29 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hPowEqLocalResolutionData : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hOneBound_29
  have hP : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have hq0Impl : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  refine ⟨?_, ?_, h3⟩
  · have hu : (E.Υ : ℝ) ^ 2 ≤ (E.Υ : ℝ) ^ 4 := pow_le_pow_right₀ hPowEqLocalResolutionData (by norm_num)
    rcases le_or_gt 0 (E.sc.Y ^ m) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left hu hy) h1
    · have : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 < 0 := mul_neg_of_neg_of_pos hy (by positivity)
      linarith
  · calc E.P ^ F * E.Υ ^ 2 ≤ E.P ^ (2 * F) * E.Υ ^ 4 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hP (by omega)) (Nat.pow_le_pow_right hOneBound_29 (by norm_num))
      _ ≤ q := h2

theorem unfoldSumLeSumLe_2 {g g' : MvPolynomialSubringCondition L} (h : ∀ τ j, g τ j ≤ g' τ j) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.univRange g V ≤ E.univRange g' V := by
  unfold univRange
  exact Finset.sum_le_sum fun x _ => h x.1 x.2

theorem idealInclusionEqZero_5 (τ : L ≃ₐ[ℚ] L) (j q : ℕ) [NeZero q] (X : MixedSampleSpace → expIdentity E.w.D q) :
    E.ℛ.fractionRingAlgebraMap (E.idealInclusion (artinLSeriesLocalResolutionData τ j 0)) q X = 0 := by
  have h0 : E.idealInclusion (artinLSeriesLocalResolutionData τ j 0) = 0 := by
    funext τ' k μ
    simp [idealInclusion, artinLSeriesLocalResolutionData]
  rw [h0]
  exact E.ℛ.zero q X

theorem valueEqZero_627 : radius (0 : E.w.W.M.F) = 0 := dist_self _

theorem valueEqZero_596 (x : E.S.X) : E.S.b 0 x = 0 := by
  simp only [LamDenseIsDenseLamData.b, LamDenseIsDenseLamData.surjectiveIffValuation, GeometryPlace.b, RadialMetricAction.valueEqZero_10]
  exact ArithmeticProofFramework.IsCompleteCAT0.valueEqZero_333 _ _

theorem cardBound_146 {ι : Type} [Fintype ι] (κ : ℕ) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ) :
    (Fintype.card ι : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.intermediateFieldAlgebraicClosure ≤ E.Z ^ (κ + 2) ∧
      (E.kernelInProof.card : ℝ) ≤ E.Z ^ 2 ∧ 0 ≤ E.localResolutionData_2 ∧ E.localResolutionData_2 ≤ 1 := by
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hMem_20 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
    have hc : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
      rw [E.w.cardEqFinrank, ← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [hc]
    have hP2 : (2 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (le_trans (by norm_num) E.mBound)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ 2 ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    calc ((Fintype.card E.w.D : ℕ) : ℝ) ≤ 2 ^ Fintype.card E.w.D := h2
      _ ≤ (E.P : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have hKpImpl : (E.intermediateFieldAlgebraicClosure : ℝ) ≤ E.Z := by
    have hK : (E.intermediateFieldAlgebraicClosure : ℝ) ≤ E.g.K := by
      rw [E.valuationIdentityIdentity_5]
      push_cast
      have : (1 : ℝ) ≤ E.N₁ := by exact_mod_cast (le_trans (by norm_num) E.hLe_11)
      nlinarith [(Nat.cast_nonneg E.intermediateFieldAlgebraicClosure : (0 : ℝ) ≤ E.intermediateFieldAlgebraicClosure)]
    exact hK.trans E.monotoneLe_2
  have hη := E.g.hValuePos_2
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hLe_11
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (Fintype.card ι : ℝ) * Fintype.card (L ≃ₐ[ℚ] L) * E.intermediateFieldAlgebraicClosure ≤ E.Z ^ κ * E.Z * E.Z := by
          gcongr
      _ = E.Z ^ (κ + 2) := by ring
  · classical
    calc (E.kernelInProof.card : ℝ) ≤ ((Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure : Finset ((L ≃ₐ[ℚ] L) × ℕ)).card : ℝ) := by
          unfold kernelInProof
          exact_mod_cast Finset.card_image_le
      _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.intermediateFieldAlgebraicClosure := by
          rw [Finset.card_product, Finset.card_univ, Finset.card_range]; push_cast; ring
      _ ≤ E.Z * E.Z := by gcongr
      _ = E.Z ^ 2 := by ring
  · unfold localResolutionData_2
    nlinarith
  · unfold localResolutionData_2
    nlinarith [E.hMulBound_4]

end ArtinLSeries.LocalResolutionData

end
