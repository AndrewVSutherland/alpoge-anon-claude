module

public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries
public import P.ResidueBoxFamilies.GaloisShiftParameters.NumNumCarrier
public import P.ResidueBoxFamilies.GaloisShiftParameters.ArtinLSeries4

@[expose] public section

namespace ArtinLSeries.SubTranscendentalCondition

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.SubTranscendentalCondition.RhsAddLeftTheory

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def belowHsuppCard (D : InjectiveNumData F) (naturalInProof_56 : ℕ) (η : ℝ) (lab : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) : (L ≃ₐ[ℚ] L) → ℝ → ℝ :=
  belowHsupp η (cardInProof_34 (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ) lab num start

structure SubalgebraBoundGSuppLogPosStartData (D : InjectiveNumData F) (naturalInProof_56 K0 : ℕ) (η β₀ : ℝ) : Prop where
  hValuePos_2 : 0 < η
  subalgebraBound_2 : ∀ n t k, D.g n t k ≤ n
  hNBound_3 : ∀ n t b k, D.g' n t b k ≤ n
  g_supp : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56
  hValueNonneg_19 : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < naturalInProof_56
  logPos : (naturalInProof_56 : ℝ) * η ≤ β₀
  hLogBound_23 : β₀ ≤ Real.log 2
  hOneBound_14 : β₀ ≤ 1

theorem iicRexpEqCard (D : InjectiveNumData F) (e : ι → F) (he : Function.Injective e)
    (lab : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {naturalInProof_56 K0 : ℕ} {η β₀ T : ℝ}
    (hok : SubalgebraBoundGSuppLogPosStartData D naturalInProof_56 K0 η β₀) (sh : (L ≃ₐ[ℚ] L) → ℕ → ℝ) :
    ∑ b, iicRexp sh K0 T (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) b) =
      (Fintype.card F : ℝ) ^ 2 * iicRexp sh K0 T (belowHsuppCard L D naturalInProof_56 η lab num start) := by
  classical
  rw [Fintype.sum_sum_type]
  have hball : ∀ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.Bc (num k))),
      iicRexp sh K0 T (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56)
        (.inr x)) = 0 := by
    rintro ⟨k, a, r, t⟩
    rw [numEqPoly, artinLSeriesEqIicRexp]
    have hz := fun τ : L ≃ₐ[ℚ] L => mulLeAdd_29 hok.hValuePos_2 hok.logPos
      (hok.hValueNonneg_19 (num k) t (decide (τ = lab k))) (hok.hNBound_3 (num k) t (decide (τ = lab k)))
      (start k)
    exact iicRexpEqZero sh T hok.hLogBound_23 (fun τ u hu => (hz τ).2.2.2 u hu)
      (fun τ u hu => (hz τ).2.2.2 u hu)
  rw [Finset.sum_eq_zero (fun x _ => hball x), add_zero]
  have key := cardEqArtinLSeries_2 sh K0 T hok.hValuePos_2 hok.hLogBound_23 (fun n => Fin (D.CutOutInWeightContainsSpecial n))
    (artinLSeries_18 D naturalInProof_56) D.ρ (fun n t j hj => valueEqZero_793 hok.hValuePos_2 hok.logPos (hok.g_supp n t) j hj)
    (fun n t j => by
      show |(evalEqZero_8 naturalInProof_56 (D.g n t) j : ℝ)| ≤ n
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hok.subalgebraBound_2 n t ((naturalInProof_56 : ℤ) - 1 - j)) lab num start e he
  calc ∑ differentiableOnIdentity : F × F, iicRexp sh K0 T
        (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) (.inl differentiableOnIdentity))
      = ∑ differentiableOnIdentity : F × F, iicRexp sh K0 T (artinLSeries_29 e
          (addSubgroupMatrixZMod η (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ lab num start) differentiableOnIdentity) := by
        refine Finset.sum_congr rfl fun differentiableOnIdentity _ => ?_
        obtain ⟨a, b⟩ := differentiableOnIdentity
        rw [numEqLab L D e he lab num start naturalInProof_56 η a b]
    _ = _ := by rw [sumEqCard_6, key]; rfl

theorem cardIdentity_118 (D : InjectiveNumData F) (e : ι → F) (he : Function.Injective e)
    (lab : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {naturalInProof_56 K0 : ℕ} {η β₀ T : ℝ}
    (hok : SubalgebraBoundGSuppLogPosStartData D naturalInProof_56 K0 η β₀) (hT : 0 ≤ T) :
    ∃ E : ℝ, 0 ≤ E ∧
      E ≤ ∑ k, (Fintype.card F * D.Q (num k) * D.Bc (num k) : ℕ) * (num k : ℝ) * β₀ *
        Real.exp (-((start k : ℝ) * η)) * Fintype.card (L ≃ₐ[ℚ] L) ∧
      ∑ b, rexpInProof T (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) b) =
        (Fintype.card F : ℝ) ^ 2 * rexpInProof T (belowHsuppCard L D naturalInProof_56 η lab num start) + E := by
  classical
  have hL := fun i => lamLeNum L D hok.hValuePos_2 hok.logPos hok.subalgebraBound_2 hok.g_supp lab num start T i
  have hB := numNonneg L D e lab num start hok.hValuePos_2 hok.logPos hok.hNBound_3 hok.hValueNonneg_19 T
  refine ⟨∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.Bc (num k))),
      rexpInProof T (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) (.inr x)),
    Finset.sum_nonneg fun x _ => (hB x).1 hT, ?_, ?_⟩
  · calc _ ≤ ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.Bc (num k))),
          (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (num x.1 * β₀ * Real.exp (-((start x.1 : ℝ) * η))) :=
          Finset.sum_le_sum fun x _ => (le_abs_self _).trans (hB x).2.1
      _ = _ := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  · rw [Fintype.sum_sum_type]
    congr 1
    calc ∑ differentiableOnIdentity : F × F, rexpInProof T
          (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) (.inl differentiableOnIdentity))
        = ∑ differentiableOnIdentity : F × F, rexpInProof T (artinLSeries_29 e
            (addSubgroupMatrixZMod η (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ lab num start) differentiableOnIdentity) := by
          refine Finset.sum_congr rfl fun differentiableOnIdentity _ => ?_
          obtain ⟨a, b⟩ := differentiableOnIdentity
          rw [numEqLab L D e he lab num start naturalInProof_56 η a b]
      _ = _ := by
          rw [sumEqCard_8 T e _ fun i u => (hL i).1 u, cardEqBelowHsupp]
          rfl

theorem rexpLeCard (D : InjectiveNumData F) (e : ι → F) (he : Function.Injective e)
    (lab : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {naturalInProof_56 K0 : ℕ} {η β₀ T : ℝ}
    (hok : SubalgebraBoundGSuppLogPosStartData D naturalInProof_56 K0 η β₀) (hT : 0 ≤ T) :
    ∑ b, rexpInProof T (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) b) *
        eNNRealLeMetric T (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) b) ≤
      (Fintype.card F : ℝ) ^ 2 * (rexpInProof T (belowHsuppCard L D naturalInProof_56 η lab num start) *
          eNNRealLeMetric T (belowHsuppCard L D naturalInProof_56 η lab num start)) +
        ∑ k, (Fintype.card F * D.Q (num k) *
            (D.CutOutInWeightContainsSpecial (num k) + Fintype.card (L ≃ₐ[ℚ] L) ^ 2 * D.Bc (num k)) : ℕ) *
          (num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)) := by
  classical
  have hL := fun i => lamLeNum L D hok.hValuePos_2 hok.logPos hok.subalgebraBound_2 hok.g_supp lab num start T i
  have hB := numNonneg L D e lab num start hok.hValuePos_2 hok.logPos hok.hNBound_3 hok.hValueNonneg_19 T
  set cG := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with rangeConst
  set cF := (Fintype.card F : ℝ) with hcF
  have hc : cF ≠ 0 := by rw [hcF]; exact_mod_cast Fintype.card_ne_zero
  have hw : 0 ≤ β₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) hok.hValuePos_2.le) hok.logPos
  rw [Fintype.sum_sum_type]
  have hLogBound_36 : ∑ differentiableOnIdentity : F × F, rexpInProof T
        (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) (.inl differentiableOnIdentity)) *
        eNNRealLeMetric T (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) (.inl differentiableOnIdentity)) ≤
      cF ^ 2 * (rexpInProof T (belowHsuppCard L D naturalInProof_56 η lab num start) * eNNRealLeMetric T (belowHsuppCard L D naturalInProof_56 η lab num start)) +
        ∑ k, cF * ((D.CutOutInWeightContainsSpecial (num k) * D.Q (num k) : ℕ) *
          ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    have hm := cardBound_212 T hT e he
      (addSubgroupMatrixZMod η (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ lab num start)
      (fun i u => (hL i).1 u) (fun i u => (hL i).2.1 u)
    rw [cardEqBelowHsupp] at hm
    calc _ = ∑ differentiableOnIdentity : F × F, rexpInProof T (artinLSeries_29 e
            (addSubgroupMatrixZMod η (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ lab num start) differentiableOnIdentity) *
          eNNRealLeMetric T (artinLSeries_29 e
            (addSubgroupMatrixZMod η (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ lab num start) differentiableOnIdentity) := by
          refine Finset.sum_congr rfl fun differentiableOnIdentity _ => ?_
          obtain ⟨a, b⟩ := differentiableOnIdentity
          rw [numEqLab L D e he lab num start naturalInProof_56 η a b]
      _ = cF ^ 2 * cardInProof_59 (fun differentiableOnIdentity => rexpInProof T (artinLSeries_29 e
            (addSubgroupMatrixZMod η (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ lab num start) differentiableOnIdentity) *
          eNNRealLeMetric T (artinLSeries_29 e
            (addSubgroupMatrixZMod η (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ lab num start) differentiableOnIdentity)) :=
          sumEqCard_6 _
      _ ≤ cF ^ 2 * (rexpInProof T (belowHsuppCard L D naturalInProof_56 η lab num start) *
            eNNRealLeMetric T (belowHsuppCard L D naturalInProof_56 η lab num start) +
          ∑ i, cF⁻¹ * ∑ u, rexpInProof T (addSubgroupMatrixZMod η (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56) D.ρ
              lab num start i u) * eNNRealLeMetric T (addSubgroupMatrixZMod η (fun n => Fin (D.CutOutInWeightContainsSpecial n)) (artinLSeries_18 D naturalInProof_56)
              D.ρ lab num start i u)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
          rw [mul_add, Finset.mul_sum]
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
          rw [sq, mul_assoc, mul_inv_cancel_left₀ hc]
          exact mul_le_mul_of_nonneg_left (hL i).2.2 (by positivity)
  have hball : ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.Bc (num k))),
        rexpInProof T (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) (.inr x)) *
        eNNRealLeMetric T (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) (.inr x)) ≤
      ∑ k, ((Fintype.card F * D.Q (num k) * D.Bc (num k) : ℕ) : ℝ) *
        (cG ^ 2 * ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    calc _ ≤ ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.Bc (num k))),
          cG ^ 2 * ((num x.1 : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start x.1 : ℝ) * η))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          obtain ⟨-, h1, h2⟩ := hB x
          calc _ ≤ |rexpInProof T (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1)
                  (numCarrierNum L D num lab naturalInProof_56) (.inr x)) * eNNRealLeMetric T (univFilter_15 L η (numCarrierNum_2 D e num)
                  (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) (.inr x))| := le_abs_self _
            _ = _ := abs_mul _ _
            _ ≤ (cG * (num x.1 * β₀ * Real.exp (-((start x.1 : ℝ) * η)))) * (cG * (num x.1 * β₀)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hw) (Real.exp_pos _).le))
            _ = _ := by ring
      _ = _ := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  have heq : ∑ k, ((Fintype.card F * D.Q (num k) *
        (D.CutOutInWeightContainsSpecial (num k) + Fintype.card (L ≃ₐ[ℚ] L) ^ 2 * D.Bc (num k)) : ℕ) : ℝ) *
        (num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)) =
      ∑ k, cF * ((D.CutOutInWeightContainsSpecial (num k) * D.Q (num k) : ℕ) *
          ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) +
        ∑ k, ((Fintype.card F * D.Q (num k) * D.Bc (num k) : ℕ) : ℝ) *
          (cG ^ 2 * ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcF, rangeConst]
    push_cast
    ring
  rw [heq]
  linarith

theorem rexpEqNum (D : InjectiveNumData F) (e : ι → F) (lab : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) {naturalInProof_56 K0 : ℕ} {η β₀ T : ℝ} (hok : SubalgebraBoundGSuppLogPosStartData D naturalInProof_56 K0 η β₀) :
    ∑ b, rexpInProof T (univFilter_15 L η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56) b) =
      ∑ k, ∑ a : F, ∑ r : Fin (D.Q (num k)), ∑ ν : Fin (D.CutOutInWeightContainsSpecial (num k)) ⊕ Fin (D.Bc (num k)),
        ∑ τ' : L ≃ₐ[ℚ] L, ∫ u in (0 : ℝ)..T,
          polyInProof η (fun j => (numCarrierNum L D num lab naturalInProof_56 ⟨k, a, r, ν⟩ τ' j : ℝ)) (start k) u *
            Real.exp (-u) := by
  classical
  rw [startEqPoly L T η (numCarrierNum_2 D e num) (fun n => start n.1) (numCarrierNum L D num lab naturalInProof_56)
    (lamGtPoly L D num lab start hok.hValuePos_2 hok.logPos hok.subalgebraBound_2 hok.hNBound_3 hok.g_supp hok.hValueNonneg_19)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem numCarrierEqCard (D : InjectiveNumData F) (num start : ι → ℕ) (η : ℝ) :
    ∑ n : NumCarrier D num, (num n.1 : ℝ) ^ 2 * Real.exp (-((start n.1 : ℝ) * η)) =
      ∑ k, (Fintype.card F * D.Q (num k) * (D.CutOutInWeightContainsSpecial (num k) + D.Bc (num k)) : ℕ) *
        ((num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η))) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

open Classical in
theorem startEqNum (D : InjectiveNumData F) (lab : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {naturalInProof_56 K0 K : ℕ}
    {η β₀ h x : ℝ} (hok : SubalgebraBoundGSuppLogPosStartData D naturalInProof_56 K0 η β₀) (hx : 0 < x) (hK : (K : ℝ) * η = Real.log x)
    (hs : ∀ k, start k + naturalInProof_56 ≤ K) (k : ι) (a : F) (r : Fin (D.Q (num k))) :
    expInProof_57 h η K (start k) naturalInProof_56 * ∑ ν : Fin (D.CutOutInWeightContainsSpecial (num k)) ⊕ Fin (D.Bc (num k)),
        ∑ τ' : L ≃ₐ[ℚ] L, MatrixInProof.wt (MatrixInProof.matrixInProof_42 (inlInr_24 L (D.g (num k)) (D.g' (num k)) (lab k) ν τ'))
          η (num k) 0 naturalInProof_56 =
      h * x * ∑ ν : Fin (D.CutOutInWeightContainsSpecial (num k)) ⊕ Fin (D.Bc (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
        ∫ u in (0 : ℝ)..Real.log x,
          polyInProof η (fun j => (numCarrierNum L D num lab naturalInProof_56 ⟨k, a, r, ν⟩ τ' j : ℝ)) (start k) u *
            Real.exp (-u) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  obtain ⟨hle, hsupp⟩ := valueNonneg_179 L D hok.subalgebraBound_2 hok.hNBound_3 hok.g_supp hok.hValueNonneg_19 (num k)
    (lab k) ν τ'
  rw [numIdentity_2, expInProof_57, mul_assoc, expEqLog_2 hx hok.hValuePos_2 hK (hs k) _ hsupp hle, mul_assoc]

end ArtinLSeries.SubTranscendentalCondition

