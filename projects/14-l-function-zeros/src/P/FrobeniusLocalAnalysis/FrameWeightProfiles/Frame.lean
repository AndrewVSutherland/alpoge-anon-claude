module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.ArtinLSeriesLocalResolutionData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : LocalResolutionData L)

namespace SumSigmaAddMulDivRightTheory

open Classical

theorem addStrictBound_20 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) : V.2 < E.intermediateFieldAlgebraicClosure ∧ E.intermediateFieldAlgebraicClosure ≤ V.2 + E.m₁ := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hV
  have hx2 : x.2 < E.intermediateFieldAlgebraicClosure := Finset.mem_range.mp (Finset.mem_product.mp hx).2
  have hm := E.hOneBound_2
  have h1 := Nat.div_add_mod' (E.intermediateFieldAlgebraicClosure - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.intermediateFieldAlgebraicClosure - 1 - x.2) (show E.m₁ > 0 by omega)
  simp only [logInProof_8]
  omega

theorem mulBoundInProof_400 {V : (L ≃ₐ[ℚ] L) × ℕ} {k : ℕ} (hk : k < E.artinLSeriesLocalResolutionData_10 V) : k * E.m₁ ≤ V.2 := by
  have h : k ≤ V.2 / E.m₁ := by unfold artinLSeriesLocalResolutionData_10 at hk; omega
  exact (Nat.mul_le_mul h le_rfl).trans (Nat.div_mul_le_self _ _)

theorem mulEqK_3 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) {k : ℕ} (hk : k < E.artinLSeriesLocalResolutionData_10 V) :
    (E.intermediateFieldAlgebraicClosure - 1 - (V.2 - k * E.m₁)) / E.m₁ = k := by
  obtain ⟨h1, h2⟩ := addStrictBound_20 E hV
  have h3 := mulBoundInProof_400 E hk
  have hm := E.hOneBound_2
  have e : E.intermediateFieldAlgebraicClosure - 1 - (V.2 - k * E.m₁) = (E.intermediateFieldAlgebraicClosure - 1 - V.2) + k * E.m₁ := by omega
  rw [e, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

theorem vIdentity_81 {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) {k : ℕ} (hk : k < E.artinLSeriesLocalResolutionData_10 V) :
    E.logInProof_8 (E.iteratedPreimageCoord V k) = V := by
  have h3 := mulBoundInProof_400 E hk
  have hq := mulEqK_3 E hV hk
  show (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - (V.2 - k * E.m₁)) / E.m₁) * (E.frameInProof ^ k * V.1),
      V.2 - k * E.m₁ + (E.intermediateFieldAlgebraicClosure - 1 - (V.2 - k * E.m₁)) / E.m₁ * E.m₁) = V
  rw [hq]
  refine Prod.ext ?_ ?_
  · simp only [inv_pow, inv_mul_cancel_left]
  · exact Nat.sub_add_cancel h3

theorem localBound {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) (f : MvPolynomialSubringCondition L) :
    LocalImpl.StarCondition.rangeInProof_59 (E.artinLSeriesLocalResolutionData_9 f V) (E.artinLSeriesLocalResolutionData_10 V) ≤ E.univRange f V := by
  have hm := E.hOneBound_2
  have hT := addStrictBound_20 E hV
  have e1 : LocalImpl.StarCondition.rangeInProof_59 (E.artinLSeriesLocalResolutionData_9 f V) (E.artinLSeriesLocalResolutionData_10 V) =
      ∑ k ∈ Finset.range (E.artinLSeriesLocalResolutionData_10 V), f (E.iteratedPreimageCoord V k).1 (E.iteratedPreimageCoord V k).2 := by
    unfold LocalImpl.StarCondition.rangeInProof_59
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold artinLSeriesLocalResolutionData_9
    exact if_pos (Finset.mem_range.mp hk)
  have hinj : ∀ a ∈ Finset.range (E.artinLSeriesLocalResolutionData_10 V), ∀ b ∈ Finset.range (E.artinLSeriesLocalResolutionData_10 V),
      E.iteratedPreimageCoord V a = E.iteratedPreimageCoord V b → a = b := by
    intro a ha b hb hab
    have ha' := mulBoundInProof_400 E (Finset.mem_range.mp ha)
    have hb' := mulBoundInProof_400 E (Finset.mem_range.mp hb)
    have h2 : V.2 - a * E.m₁ = V.2 - b * E.m₁ := congrArg Prod.snd hab
    have h4 : a * E.m₁ = b * E.m₁ := by omega
    exact Nat.eq_of_mul_eq_mul_right (show 0 < E.m₁ by omega) h4
  rw [e1]
  calc ∑ k ∈ Finset.range (E.artinLSeriesLocalResolutionData_10 V), f (E.iteratedPreimageCoord V k).1 (E.iteratedPreimageCoord V k).2
      = ∑ x ∈ (Finset.range (E.artinLSeriesLocalResolutionData_10 V)).image (E.iteratedPreimageCoord V), f x.1 x.2 := (Finset.sum_image (f := fun x => f x.1 x.2) hinj).symm
    _ ≤ E.univRange f V := by
      unfold univRange
      apply Finset.sum_le_sum_of_subset
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      have hk' := Finset.mem_range.mp hk
      have h1 := mulBoundInProof_400 E hk'
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩,
        vIdentity_81 E hV hk'⟩
      show V.2 - k * E.m₁ < E.intermediateFieldAlgebraicClosure
      omega

def univRange_2 : Finset ((L ≃ₐ[ℚ] L) × ℕ × ℕ) :=
  (Finset.univ ×ˢ (Finset.range E.intermediateFieldAlgebraicClosure ×ˢ Finset.Icc 1 E.intermediateFieldAlgebraicClosure)).filter (fun x => x.2.1 + x.2.2 * E.m₁ < E.intermediateFieldAlgebraicClosure)

def frameInProof_91 (f : MvPolynomialSubringCondition L) (x : (L ≃ₐ[ℚ] L) × ℕ × ℕ) : ℝ :=
  E.expInProof_12 x.2.1 * (f (E.frameInProof ^ x.2.2 * x.1) x.2.1 : ℝ) * f x.1 (x.2.1 + x.2.2 * E.m₁)

theorem univRangeIdentity_2 (f : MvPolynomialSubringCondition L) : E.CardZModCondition f = E.localResolutionData_2 * ∑ x ∈ univRange_2 E, frameInProof_91 E f x := by
  unfold CardZModCondition univRange_2 frameInProof_91
  simp only [Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring

theorem addMembership_43 : ∀ x ∈ univRange_2 E, E.logInProof_8 (x.1, x.2.1 + x.2.2 * E.m₁) ∈ E.kernelInProof := by
  intro x hx
  simp only [univRange_2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
    Finset.mem_Icc, true_and] at hx
  exact Finset.mem_image.mpr ⟨(x.1, x.2.1 + x.2.2 * E.m₁),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hx.2⟩, rfl⟩

theorem rangeEqUnivRange {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.kernelInProof) (f : MvPolynomialSubringCondition L) :
    ∑ k ∈ Finset.range (E.artinLSeriesLocalResolutionData_10 V),
        (E.artinLSeriesLocalResolutionData_9 f V k : ℝ) * E.expInProof_68 f V k * (LocalImpl.StarCondition.rangeInProof_59 (E.artinLSeriesLocalResolutionData_9 f V) k : ℝ) =
      ∑ x ∈ (univRange_2 E).filter (fun x => E.logInProof_8 (x.1, x.2.1 + x.2.2 * E.m₁) = V), frameInProof_91 E f x := by
  have hm := E.hOneBound_2
  have hT := addStrictBound_20 E hV
  have step : ∀ k ∈ Finset.range (E.artinLSeriesLocalResolutionData_10 V),
      (E.artinLSeriesLocalResolutionData_9 f V k : ℝ) * E.expInProof_68 f V k * (LocalImpl.StarCondition.rangeInProof_59 (E.artinLSeriesLocalResolutionData_9 f V) k : ℝ) =
        ∑ k' ∈ Finset.range k, (E.artinLSeriesLocalResolutionData_9 f V k : ℝ) * E.expInProof_12 (V.2 - k * E.m₁) * E.artinLSeriesLocalResolutionData_9 f V k' := by
    intro k _
    simp only [LocalImpl.StarCondition.rangeInProof_59, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' hk' => ?_
    by_cases hz : E.artinLSeriesLocalResolutionData_9 f V k' = 0
    · simp [hz]
    · have hslImpl : E.expInProof_68 f V k = E.expInProof_12 (V.2 - k * E.m₁) := by
        unfold expInProof_68
        exact if_neg fun h => hz (h k' (Finset.mem_range.mp hk'))
      rw [hslImpl]
  rw [Finset.sum_congr rfl step, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p : (_ : ℕ) × ℕ => (E.frameInProof ^ p.2 * V.1, V.2 - p.1 * E.m₁, p.1 - p.2))
    (fun x : (L ≃ₐ[ℚ] L) × ℕ × ℕ => (⟨(E.intermediateFieldAlgebraicClosure - 1 - (x.2.1 + x.2.2 * E.m₁)) / E.m₁ + x.2.2,
      (E.intermediateFieldAlgebraicClosure - 1 - (x.2.1 + x.2.2 * E.m₁)) / E.m₁⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := mulBoundInProof_400 E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have h3 : k * 1 ≤ k * E.m₁ := Nat.mul_le_mul le_rfl hm
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have ht := vIdentity_81 E hV (show k' < E.artinLSeriesLocalResolutionData_10 V by omega)
    unfold iteratedPreimageCoord at ht
    rw [← hs] at ht
    simp only [univRange_2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and]
    exact ⟨⟨⟨by omega, by omega, by omega⟩, by omega⟩, ht⟩
  · rintro ⟨τ, j, d⟩ hx
    simp only [univRange_2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and] at hx
    obtain ⟨⟨⟨hj, hd1Impl, hd2Impl⟩, hc⟩, rfl⟩ := hx
    simp only [Finset.mem_sigma, Finset.mem_range, artinLSeriesLocalResolutionData_10, logInProof_8]
    generalize (E.intermediateFieldAlgebraicClosure - 1 - (j + d * E.m₁)) / E.m₁ = q
    have e : j + d * E.m₁ + q * E.m₁ = j + (d + q) * E.m₁ := by ring
    rw [e, Nat.add_mul_div_right _ _ (by omega)]
    generalize j / E.m₁ = r
    omega
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := mulBoundInProof_400 E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have hn := mulEqK_3 E hV (show k' < E.artinLSeriesLocalResolutionData_10 V by omega)
    have e : k' + (k - k') = k := by omega
    dsimp only
    rw [hs, hn, e]
  · rintro ⟨τ, j, d⟩ hx
    simp only [univRange_2, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range,
      Finset.mem_Icc, true_and] at hx
    obtain ⟨⟨⟨hj, hd1Impl, hd2Impl⟩, hc⟩, rfl⟩ := hx
    simp only [logInProof_8]
    generalize (E.intermediateFieldAlgebraicClosure - 1 - (j + d * E.m₁)) / E.m₁ = q
    have e : (q + d) * E.m₁ = q * E.m₁ + d * E.m₁ := add_mul _ _ _
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [inv_pow, mul_inv_cancel_left]
    · dsimp only
      rw [e]
      omega
    · dsimp only
      omega
  · rintro ⟨k, k'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hk, hk'⟩ := hp
    have h1 := mulBoundInProof_400 E hk
    have h2 : k' * E.m₁ ≤ k * E.m₁ := Nat.mul_le_mul hk'.le le_rfl
    have hs : V.2 - k * E.m₁ + (k - k') * E.m₁ = V.2 - k' * E.m₁ := by rw [Nat.sub_mul]; omega
    have hF : E.frameInProof ^ (k - k') * (E.frameInProof ^ k' * V.1) = E.frameInProof ^ k * V.1 := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk'.le]
    have derivationMvPolynomial : E.artinLSeriesLocalResolutionData_9 f V k = f (E.frameInProof ^ k * V.1) (V.2 - k * E.m₁) := by
      unfold artinLSeriesLocalResolutionData_9
      exact if_pos hk
    have hFrameIdentity_13 : E.artinLSeriesLocalResolutionData_9 f V k' = f (E.frameInProof ^ k' * V.1) (V.2 - k' * E.m₁) := by
      unfold artinLSeriesLocalResolutionData_9
      exact if_pos (by omega)
    simp only [frameInProof_91, hs, hF, derivationMvPolynomial, hFrameIdentity_13]
    ring

end SumSigmaAddMulDivRightTheory

open Classical in
theorem rangeIdentity_196 (f : MvPolynomialSubringCondition L) :
    E.localResolutionData_2 * ∑ V ∈ E.kernelInProof, ∑ k ∈ Finset.range (E.artinLSeriesLocalResolutionData_10 V),
      (E.artinLSeriesLocalResolutionData_9 f V k : ℝ) * E.expInProof_68 f V k * (LocalImpl.StarCondition.rangeInProof_59 (E.artinLSeriesLocalResolutionData_9 f V) k : ℝ) = E.CardZModCondition f := by
  rw [SumSigmaAddMulDivRightTheory.univRangeIdentity_2 E f, ← Finset.sum_fiberwise_of_maps_to
    (g := fun x : (L ≃ₐ[ℚ] L) × ℕ × ℕ => E.logInProof_8 (x.1, x.2.1 + x.2.2 * E.m₁)) (SumSigmaAddMulDivRightTheory.addMembership_43 E)]
  congr 1
  exact Finset.sum_congr rfl fun V hV => SumSigmaAddMulDivRightTheory.rangeEqUnivRange E hV f

theorem rangeBound_62 (f : MvPolynomialSubringCondition L) {F : ℕ} (hF : ∀ V, E.univRange f V ≤ F) :
    E.localResolutionData_2 * ∑ V ∈ E.kernelInProof, ∑ j ∈ Finset.range F, E.localStarCondition f V j + E.CardZModCondition f -
        E.localResolutionData_2 * (E.g.β / E.sc.T * ∑ V ∈ E.kernelInProof, (E.univRange f V : ℝ)) ≤
      E.localResolutionData_2 * ∑ V ∈ E.kernelInProof, ∑ k ∈ Finset.range (E.artinLSeriesLocalResolutionData_10 V), ∑ j ∈ Finset.range (E.artinLSeriesLocalResolutionData_9 f V k),
        E.localStarCondition_2 f V k j := by
  have hβ := E.g.hValuePos
  have hP : (0 : ℝ) < (E.P : ℝ) := by
    have h5 : 5 ≤ E.P := E.mBound
    exact_mod_cast (show 0 < E.P by omega)
  have ht : 0 < E.g.β / E.sc.T := div_pos hβ (by linarith [E.sc.tEqLeSelfPowLe])
  have hJImpl : 0 ≤ E.localResolutionData_2 := by
    unfold localResolutionData_2
    have h2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hLe_11
    exact mul_nonneg (by linarith) E.g.hValuePos_2.le
  have hμ : ∀ V k, 0 ≤ E.expInProof_68 f V k := by
    intro V k
    have hl : 0 < E.expInProof_12 (E.iteratedPreimageCoord V k).2 := mul_pos hβ (Real.exp_pos _)
    unfold expInProof_68
    split_ifs
    · exact div_nonneg hl.le hP.le
    · exact hl.le
  have key : ∀ V ∈ E.kernelInProof,
      ∑ j ∈ Finset.range F, E.localStarCondition f V j +
          ∑ k ∈ Finset.range (E.artinLSeriesLocalResolutionData_10 V),
            (E.artinLSeriesLocalResolutionData_9 f V k : ℝ) * E.expInProof_68 f V k * (LocalImpl.StarCondition.rangeInProof_59 (E.artinLSeriesLocalResolutionData_9 f V) k : ℝ) -
          E.g.β / E.sc.T * (E.univRange f V : ℝ) ≤
        ∑ k ∈ Finset.range (E.artinLSeriesLocalResolutionData_10 V), ∑ j ∈ Finset.range (E.artinLSeriesLocalResolutionData_9 f V k), E.localStarCondition_2 f V k j := by
    intro V hV
    simp only [localStarCondition, localStarCondition_2]
    have hSubmoduleSpan : ∀ i < E.artinLSeriesLocalResolutionData_10 V, 0 ≤ E.expInProof_68 f V i := fun i _ => hμ V i
    have hMatrixBound := LocalImpl.StarCondition.rangeIdentity_156 (h := E.artinLSeriesLocalResolutionData_10 V) (f := E.artinLSeriesLocalResolutionData_9 f V) (μ := E.expInProof_68 f V) hSubmoduleSpan
    have hlowImpl : ∀ k ∈ Finset.range (E.artinLSeriesLocalResolutionData_10 V),
        ∑ j ∈ Finset.range (E.artinLSeriesLocalResolutionData_9 f V k),
            LocalImpl.StarCondition.tangentImpl (E.artinLSeriesLocalResolutionData_10 V) (E.artinLSeriesLocalResolutionData_9 f V) (E.expInProof_68 f V) k j -
          (E.artinLSeriesLocalResolutionData_9 f V k : ℝ) * (E.g.β / E.sc.T) ≤
        ∑ j ∈ Finset.range (E.artinLSeriesLocalResolutionData_9 f V k),
          LocalImpl.StarCondition.maxDrop (E.artinLSeriesLocalResolutionData_10 V) (E.artinLSeriesLocalResolutionData_9 f V) (E.expInProof_68 f V) (E.g.β / E.sc.T) k j :=
      fun k _ => LocalImpl.StarCondition.rangeBound_50 ht (hμ V k)
    have hLowIdentity_3 := Finset.sum_le_sum hlowImpl
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hLowIdentity_3
    have hc : (∑ k ∈ Finset.range (E.artinLSeriesLocalResolutionData_10 V), (E.artinLSeriesLocalResolutionData_9 f V k : ℝ)) =
        (LocalImpl.StarCondition.rangeInProof_59 (E.artinLSeriesLocalResolutionData_9 f V) (E.artinLSeriesLocalResolutionData_10 V) : ℝ) := by
      simp [LocalImpl.StarCondition.rangeInProof_59]
    rw [hc] at hLowIdentity_3
    have hcs : (LocalImpl.StarCondition.rangeInProof_59 (E.artinLSeriesLocalResolutionData_9 f V) (E.artinLSeriesLocalResolutionData_10 V) : ℝ) ≤ E.univRange f V := by
      exact_mod_cast SumSigmaAddMulDivRightTheory.localBound E hV f
    have hct := mul_le_mul_of_nonneg_left hcs ht.le
    have hσ : ∑ j ∈ Finset.range F, LocalImpl.StarCondition.matrixGt_2 (E.artinLSeriesLocalResolutionData_10 V) (E.artinLSeriesLocalResolutionData_9 f V) (E.expInProof_68 f V) j ≤
        ∑ j ∈ Finset.range (LocalImpl.StarCondition.rangeInProof_59 (E.artinLSeriesLocalResolutionData_9 f V) (E.artinLSeriesLocalResolutionData_10 V)),
          LocalImpl.StarCondition.matrixGt_2 (E.artinLSeriesLocalResolutionData_10 V) (E.artinLSeriesLocalResolutionData_9 f V) (E.expInProof_68 f V) j := by
      rcases le_total F (LocalImpl.StarCondition.rangeInProof_59 (E.artinLSeriesLocalResolutionData_9 f V) (E.artinLSeriesLocalResolutionData_10 V)) with hle | hle
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
          fun j _ _ => LocalImpl.StarCondition.matrixGtNonneg hSubmoduleSpan j
      · have e := Finset.sum_range_add_sum_Ico
          (fun j => LocalImpl.StarCondition.matrixGt_2 (E.artinLSeriesLocalResolutionData_10 V) (E.artinLSeriesLocalResolutionData_9 f V) (E.expInProof_68 f V) j) hle
        have hz : ∑ j ∈ Finset.Ico (LocalImpl.StarCondition.rangeInProof_59 (E.artinLSeriesLocalResolutionData_9 f V) (E.artinLSeriesLocalResolutionData_10 V)) F,
            LocalImpl.StarCondition.matrixGt_2 (E.artinLSeriesLocalResolutionData_10 V) (E.artinLSeriesLocalResolutionData_9 f V) (E.expInProof_68 f V) j = 0 :=
          Finset.sum_eq_zero fun j hj => LocalImpl.StarCondition.matrixGtEqZero (Finset.mem_Ico.mp hj).1
        linarith
    linarith
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← rangeIdentity_196 E f, ← mul_add, ← mul_sub]
  exact mul_le_mul_of_nonneg_left hsum hJImpl

end ArtinLSeries.LocalResolutionData

end
