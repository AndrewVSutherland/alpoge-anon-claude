import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.LSeriesContinuation.AevalIdentity
import P.ClassFieldTheory.LSeriesContinuation.ExpConjIdentity
import P.ClassFieldTheory.LSeriesContinuation.SumEqAddSubgroupOf
import P.ClassFieldTheory.LSeriesContinuation.SubmoduleEqCard
import P.ClassFieldTheory.LSeriesContinuation.ExpPos
import P.ClassFieldTheory.LSeriesContinuation.NrComplexPlacesIdentity
import P.ClassFieldTheory.LSeriesContinuation.ContinuousConjIdentity
import P.ClassFieldTheory.LSeriesContinuation.SummableEqZLattice

namespace DeductionImpl

namespace LSeriesContinuation

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma normLeExp_44 {E : Type*} [Norm E] (f : E → ℂ) (C c C' c' : ℝ) (hC : C ≤ C')
    (hc : c' ≤ c) (h0 : ∀ z, ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2)) :
    ∀ z, ‖f z‖ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := by
  intro z
  have hC0Impl : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (h0 z))
  calc ‖f z‖ ≤ C * Real.exp (-c * ‖z‖ ^ 2) := h0 z
    _ ≤ C * Real.exp (-c' * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
          nlinarith [mul_nonneg (sub_nonneg.2 hc) (sq_nonneg ‖z‖)])) hC0Impl
    _ ≤ C' * Real.exp (-c' * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le

private lemma summableInProof_11 {ι : Type*} (f u : ι → ℂ) (B : ℝ) (hf : Summable f)
    (hu : ∀ i, ‖u i‖ ≤ B) : Summable fun i ↦ f i * u i := by
  refine Summable.of_norm_bounded ((summable_norm_iff.2 hf).mul_right B) (fun i ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)

open scoped Classical in
private lemma zLatticeEqFractionalIdeal (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (n : ℕ) (hn : n ≠ 0) (hnorm : FractionalIdeal.absNorm M = (n : ℚ) * FractionalIdeal.absNorm Λ)
    (X F : ℂ) :
    ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)⁻¹ *
        ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * X * F) =
      X / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * F * (n : ℂ)⁻¹ := by
  have inlInr : ((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast (mt FractionalIdeal.absNorm_eq_zero_iff.1 hΛ)
  have hc0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hd0Impl : ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (abs_pos.2 ?_))
    exact_mod_cast discr_ne_zero K
  have memComplSingletonIff : (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.2 (pow_ne_zero _ (by norm_num))
  have hcov := mixedEmbedding.covolume_idealLattice (K := K) (Units.mk0 M hM)
  rw [Units.val_mk0, hnorm] at hcov
  rw [hcov]
  push_cast at memComplSingletonIff ⊢
  field_simp

theorem aevalIdentityEqCard_3 (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0) (hMBound_11 : M ≤ Λ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hper : ∀ a ∈ Λ, ∀ m ∈ M, w (a + m) = w a) (hw : ∀ a, ‖w a‖ ≤ B)
    (y : InfinitePlace K → ℝ) (hy : ∀ v, 0 < y v) :
    aevalIdentity_4 (Λ : Set K) w A y =
      (-I) ^ A.card / (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
          ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) *
        ((((∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) *
          ∏ v ∈ A, (y v.1)⁻¹ : ℝ)) : ℂ) *
        aevalIdentity_4 (hspanLinearMap (M : Set K))
          (cardAddSubgroupOf (Λ : Submodule (𝓞 K) K).toAddSubgroup (M : Submodule (𝓞 K) K).toAddSubgroup w)
          A (fun v ↦ (y v)⁻¹) := by
  classical
  have hInrMembership : ∀ (S : Set K) (u : K → ℂ) (y' : InfinitePlace K → ℝ),
      aevalIdentity_4 S u A y' = ∑' a : S, u a * AddSubmonoidIsFormCondition.algebraicIndependentIdentity K A y' (mixedEmbedding K a) := by
    intro S u y'
    unfold aevalIdentity_4
    refine tsum_congr fun a ↦ ?_
    rw [AddSubmonoidIsFormCondition.mixedEmbeddingEqEmbeddingOfIsReal, mul_assoc]
  rw [hInrMembership, hInrMembership]
  set addSubgroupSubmodule_4 : AddSubgroup K := (Λ : Submodule (𝓞 K) K).toAddSubgroup with invAnti
  set IdealInrInlCondition : AddSubgroup K := (M : Submodule (𝓞 K) K).toAddSubgroup with seqInProof
  obtain ⟨hfin, hnorm⟩ := AddSubmonoidIsFormCondition.submoduleEqCard_3 Λ M hΛ hM hMBound_11
  set F : ℝ := (∏ v : InfinitePlace K, y v ^ (-(v.mult : ℝ) / 2)) * ∏ v ∈ A, (y v.1)⁻¹ with hArgIdentity
  set κ : ℂ := (((2 : ℝ)⁻¹ ^ nrComplexPlaces K : ℝ) : ℂ) * (-I) ^ A.card * (F : ℂ) with hκ
  set g := AddSubmonoidIsFormCondition.algebraicIndependentIdentity K A y with hg
  set g' := AddSubmonoidIsFormCondition.algebraicIndependentIdentity K A (fun v ↦ (y v)⁻¹) with hg'
  have hy' : ∀ v, 0 < (y v)⁻¹ := fun v ↦ inv_pos.2 (hy v)
  have hF : ∀ b, AddSubmonoidIsFormCondition.expConjIdentity K g b = κ * g' b := fun b ↦ AddSubmonoidIsFormCondition.nrComplexPlacesIdentity A y hy b
  obtain ⟨C1, c1, hc1, h1⟩ := AddSubmonoidIsFormCondition.expPos_13 A y hy
  obtain ⟨C2Impl, c2, hc2Impl, h2⟩ := AddSubmonoidIsFormCondition.expPos_13 A (fun v ↦ (y v)⁻¹) hy'
  have h2' : ∀ z, ‖AddSubmonoidIsFormCondition.expConjIdentity K g z‖ ≤ (‖κ‖ * C2Impl) * Real.exp (-c2 * ‖z‖ ^ 2) := by
    intro z
    rw [hF, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h2 z) (norm_nonneg _)
  have hc : 0 < min c1 c2 := lt_min hc1 hc2Impl
  have hgd := normLeExp_44 g C1 c1 (max C1 (‖κ‖ * C2Impl)) (min c1 c2) (le_max_left _ _)
    (min_le_left _ _) h1
  have hNormLeExp_2 := normLeExp_44 (AddSubmonoidIsFormCondition.expConjIdentity K g) (‖κ‖ * C2Impl) c2 (max C1 (‖κ‖ * C2Impl)) (min c1 c2)
    (le_max_right _ _) (min_le_right _ _) h2'
  have P := fun (N : FractionalIdeal (𝓞 K)⁰ K) (hN : N ≠ 0) (r : K) ↦
    AddSubmonoidIsFormCondition.summableEqZLattice N hN g (AddSubmonoidIsFormCondition.continuousInProof_48 A y) _ _ hc hgd hNormLeExp_2 r
  let singleIdentityIdentity : addSubgroupSubmodule_4 ≃ (Λ : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  let mulBoundInProof_3 : IdealInrInlCondition ≃ (M : Set K) := Equiv.subtypeEquivRight (fun x ↦ Iff.rfl)
  have hSummableIdentity_2 : Summable fun m : (Λ : Set K) ↦ g (mixedEmbedding K m) * w m :=
    summableInProof_11 _ _ B (by simpa using (P Λ hΛ 0).1) (fun i ↦ hw _)
  have hs : Summable fun a : addSubgroupSubmodule_4 ↦ w a * g (mixedEmbedding K a) := by
    have := (singleIdentityIdentity.summable_iff).2 hSummableIdentity_2
    refine this.congr fun a ↦ ?_
    simp only [Function.comp_apply]
    rw [mul_comm]
    rfl
  have hL : ∑' a : (Λ : Set K), w a * g (mixedEmbedding K a) =
      ∑' a : addSubgroupSubmodule_4, w a * g (mixedEmbedding K a) :=
    (singleIdentityIdentity.tsum_eq (fun a : (Λ : Set K) ↦ w a * g (mixedEmbedding K a))).symm
  have hMixedEmbedding : IdealInrInlCondition ≤ addSubgroupSubmodule_4 := fun x hx ↦ hMBound_11 hx
  have hC := AddSubmonoidIsFormCondition.sumEqAddSubgroupOf addSubgroupSubmodule_4 IdealInrInlCondition hMixedEmbedding hfin (fun a ↦ w a * g (mixedEmbedding K a)) hs
  rw [hL, hC]
  set evalEqFderiv : ℂ := ((ZLattice.covolume (mixedEmbedding.idealLattice K (Units.mk0 M hM)) : ℝ) : ℂ)
    with mixedEmbeddingInProof_3
  have hinner : ∀ r : addSubgroupSubmodule_4 ⧸ IdealInrInlCondition.addSubgroupOf addSubgroupSubmodule_4,
      ∑' m : IdealInrInlCondition, w (((Quotient.out r : addSubgroupSubmodule_4) : K) + m) *
          g (mixedEmbedding K (((Quotient.out r : addSubgroupSubmodule_4) : K) + m)) =
        ∑' b : hspanLinearMap (M : Set K), w ((Quotient.out r : addSubgroupSubmodule_4) : K) * evalEqFderiv⁻¹ *
          (AddSubmonoidIsFormCondition.expConjIdentity K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : addSubgroupSubmodule_4) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r
    have hr : ((Quotient.out r : addSubgroupSubmodule_4) : K) ∈ Λ := (Quotient.out r).2
    calc _ = ∑' m : IdealInrInlCondition, w ((Quotient.out r : addSubgroupSubmodule_4) : K) *
            g (mixedEmbedding K (((Quotient.out r : addSubgroupSubmodule_4) : K) + m)) :=
          tsum_congr fun m ↦ by rw [hper _ hr _ m.2]
      _ = w ((Quotient.out r : addSubgroupSubmodule_4) : K) *
            ∑' m : (M : Set K), g (mixedEmbedding K (((Quotient.out r : addSubgroupSubmodule_4) : K) + m)) := by
          rw [tsum_mul_left]
          congr 1
      _ = _ := by
          rw [(P M hM _).2.2, ← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun b ↦ by ring
  refine (finsum_congr hinner).trans ?_
  let _ : Fintype (addSubgroupSubmodule_4 ⧸ IdealInrInlCondition.addSubgroupOf addSubgroupSubmodule_4) := Fintype.ofFinite _
  have hsbImpl : ∀ r ∈ (Finset.univ : Finset (addSubgroupSubmodule_4 ⧸ IdealInrInlCondition.addSubgroupOf addSubgroupSubmodule_4)),
      Summable fun b : hspanLinearMap (M : Set K) ↦ w ((Quotient.out r : addSubgroupSubmodule_4) : K) * evalEqFderiv⁻¹ *
          (AddSubmonoidIsFormCondition.expConjIdentity K g (mixedEmbedding K b) *
            exp (((2 * Real.pi *
              ((Algebra.trace ℚ K (((Quotient.out r : addSubgroupSubmodule_4) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) := by
    intro r _
    refine (summableInProof_11 (fun b : hspanLinearMap (M : Set K) ↦ AddSubmonoidIsFormCondition.expConjIdentity K g (mixedEmbedding K b))
      (fun b : hspanLinearMap (M : Set K) ↦ exp (((2 * Real.pi *
        ((Algebra.trace ℚ K (((Quotient.out r : addSubgroupSubmodule_4) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) * I)) 1
      (P M hM 0).2.1 (fun b ↦ (Complex.norm_exp_ofReal_mul_I _).le)).mul_left _
  rw [finsum_eq_sum_of_fintype, ← Summable.tsum_finsetSum hsbImpl]
  have key : evalEqFderiv⁻¹ * κ = (-I) ^ A.card /
      (((FractionalIdeal.absNorm (Λ : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℂ) *
        ((Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ)) * (F : ℂ) *
      ((Nat.card (addSubgroupSubmodule_4 ⧸ IdealInrInlCondition.addSubgroupOf addSubgroupSubmodule_4) : ℕ) : ℂ)⁻¹ := by
    rw [mixedEmbeddingInProof_3, hκ]
    exact zLatticeEqFractionalIdeal Λ M hΛ hM _ Nat.card_pos.ne' hnorm _ _
  have hE : ∀ t : ℚ, exp (2 * Real.pi * I * (t : ℂ)) = exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * I) := by
    intro t
    congr 1
    push_cast
    ring
  rw [← tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  unfold cardAddSubgroupOf
  rw [finsum_eq_sum_of_fintype]
  simp only [hF, hE, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  linear_combination (w ((Quotient.out r : addSubgroupSubmodule_4) : K) * g' (mixedEmbedding K b) *
    exp (((2 * Real.pi * ((Algebra.trace ℚ K (((Quotient.out r : addSubgroupSubmodule_4) : K) * b) : ℚ) : ℝ) : ℝ) : ℂ) *
      I)) * key

end LSeriesContinuation

end DeductionImpl
