import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData
import P.AbcPolynomialMethod.ExplicitFieldCounting.BoundAbsLe

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory MvPolynomial
open Arithmetic.V.PadicNormVectorTheory (filterInProof_3 PrimePadicNormCondition)
open Fintype (card)

namespace MvPolynomialAevalConditionCondition

theorem filterIdentity_27 {σ R : Type} [Fintype σ] [CommRing R] (e v v' : σ → R)
    (f : MvPolynomial σ ℤ) :
    filterInProof_3 e (v - v') f = filterInProof_3 e v f - filterInProof_3 e v' f := by
  simp [filterInProof_3, sub_mul, Finset.sum_sub_distrib]

theorem valueEqZero_411 {σ : Type} [Fintype σ] {M : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : PrimePadicNormCondition M e v f) (h0 : aeval e f = 0) : filterInProof_3 e v f = 0 := by
  have := Fact.mk Nat.prime_two
  have h2 := h 2 Nat.prime_two
  rw [h0, padicNorm.zero, zero_mul] at h2
  exact padicNorm.zero_of_padicNorm_eq_zero (le_antisymm h2 (padicNorm.nonneg _))

theorem ncardLeLam {c ρ : ℕ} {η L hLNonneg A A0Impl : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hη : 4 * c * ρ * η ≤ 1)
    (h1 : 4 * c * |hLNonneg| ≤ |A0Impl|) (h2 : |L - hLNonneg| ≤ 2 * ρ * |A - A0Impl|) (h3 : |A - A0Impl| ≤ η * |A|) :
    c * |L| ≤ |A| := by
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have algebraMapInProof_148 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hCBound_4 : (1 : ℝ) ≤ c * ρ := one_le_mul_of_one_le_of_one_le hc1 algebraMapInProof_148
  have hLogIdentity_33 := abs_nonneg A
  have hLe_72 : η ≤ 1 / 4 := by
    by_contra h0
    have h : 1 / 4 < η := lt_of_not_ge h0
    have : (4 : ℝ) * η ≤ 4 * (c * ρ) * η := by nlinarith
    nlinarith
  have algebraMapInProof_165 : η * |A| ≤ |A| / 4 := by nlinarith
  have hAddIdentity_279 : |A0Impl| ≤ |A| + |A - A0Impl| :=
    abs_le.2 ⟨by linarith [neg_abs_le A, le_abs_self (A - A0Impl)], by
        linarith [le_abs_self A, neg_abs_le (A - A0Impl)]⟩
  have hlength : |L| ≤ |hLNonneg| + |L - hLNonneg| :=
    abs_le.2 ⟨by linarith [neg_abs_le hLNonneg, neg_abs_le (L - hLNonneg)], by
        linarith [le_abs_self hLNonneg, le_abs_self (L - hLNonneg)]⟩
  have hOneBound_24 : 4 * (c * |hLNonneg|) ≤ |A| + |A| / 4 := by linarith
  have hOneBound_31 : c * |L - hLNonneg| ≤ |A| / 2 := by
    calc (c : ℝ) * |L - hLNonneg| ≤ c * (2 * ρ * (η * |A|)) := by gcongr; exact h2.trans (by gcongr)
      _ = (4 * c * ρ * η) * |A| / 2 := by ring
      _ ≤ 1 * |A| / 2 := by gcongr
      _ = |A| / 2 := by ring
  have hAlgebraMapLeT := mul_le_mul_of_nonneg_left hlength (by positivity : (0 : ℝ) ≤ c)
  nlinarith

end MvPolynomialAevalConditionCondition

theorem idxMin : MvPolynomialAevalConditionCondition := by
  intro c M k ρ σ Φ _ _ ξ η e hc hρ hη dualNumber_35 valuationAlgebraMap_5
  classical
  set y : Option (Fin k) × σ → ℚ := fun l => e l.1 l.2 with hy
  set K : ℕ := 4 * c * ρ with hK
  have extInProof_15 : 2 * K < 8 * c * ρ + 1 := by rw [hK]; ring_nf; omega
  let idx : ℚ → Fin (8 * c * ρ + 1) := fun t =>
    ⟨min (Int.toNat (⌊(4 * c : ℚ) * t⌋ + K)) (2 * K), lt_of_le_of_lt (min_le_right _ _) extInProof_15⟩
  let ratio : (Option (Fin k) × σ → ℚ) → Φ → ℚ := fun w i =>
    filterInProof_3 y w (rename (Prod.mk (none : Option (Fin k))) (ξ i)) / aeval y
        (rename (Prod.mk (none : Option (Fin k))) (ξ i))
  let eqv : (Φ → Fin (8 * c * ρ + 1)) ≃ Fin ((8 * c * ρ + 1) ^ card Φ) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun w => eqv fun i => idx (ratio w i), ?_⟩
  rintro ⟨v, v', hNeInProof, hcol, hsym⟩
  set d := v - v' with hd
  have hA : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ), aeval y (rename (Prod.mk j) f) =
      aeval (e j) f := by
    intro j f; rw [aeval_rename]; rfl
  have hDifferentiableOnStrictBound : ∀ (j : Option (Fin k)) (f : MvPolynomial σ ℤ),
      filterInProof_3 y d (rename (Prod.mk j) f) = filterInProof_3 (e j) (fun l => d (j, l)) f := by
    intro j f; rw [CountingFieldsBounds.AbsSubLtOneOfFloorEqFloorVarsTheory.filterIdentity_8 (Prod.mk_right_injective j)]; rfl
  have hzeroImpl : ∀ p, aeval y (mvPolynomialInProof_392 k ξ p) = 0 → filterInProof_3 y d (mvPolynomialInProof_392 k ξ p) = 0 :=
    fun p h0 => MvPolynomialAevalConditionCondition.valueEqZero_411 (hsym p).1 h0
  have hdiff : ∀ p, |filterInProof_3 y d (mvPolynomialInProof_392 k ξ p)| ≤
      2 * ρ * |aeval y (mvPolynomialInProof_392 k ξ p)| := by
    intro p
    by_cases h0 : aeval y (mvPolynomialInProof_392 k ξ p) = 0
    · rw [hzeroImpl p h0, h0]; simp
    · obtain ⟨b1Impl, b2Impl⟩ := (hsym p).2 h0
      rw [hd, MvPolynomialAevalConditionCondition.filterIdentity_27]
      calc |filterInProof_3 y v (mvPolynomialInProof_392 k ξ p) - filterInProof_3 y v' (mvPolynomialInProof_392 k ξ p)|
          ≤ |filterInProof_3 y v (mvPolynomialInProof_392 k ξ p)| + |filterInProof_3 y v' (mvPolynomialInProof_392 k ξ p)| := abs_sub _ _
        _ ≤ 2 * ρ * |aeval y (mvPolynomialInProof_392 k ξ p)| := by linarith
  have hRangeInclusion : ∀ i, 4 * c * |filterInProof_3 y d (rename (Prod.mk (none : Option (Fin k))) (ξ i))| ≤
      |aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i))| := by
    intro i
    have hs : mvPolynomialInProof_392 k ξ (Sum.inl (none, i)) =
        rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
    by_cases h0 : aeval y (rename (Prod.mk (none : Option (Fin k))) (ξ i)) = 0
    · rw [← hs] at h0 ⊢; rw [hzeroImpl _ h0, h0]; simp
    · obtain ⟨b1Impl, b2Impl⟩ := (hsym (Sum.inl (none, i))).2 (hs ▸ h0)
      rw [hs] at b1Impl b2Impl
      set f := rename (Prod.mk (none : Option (Fin k))) (ξ i) with hf
      have hpos : 0 < |aeval y f| := abs_pos.2 h0
      have hr : ∀ w, |filterInProof_3 y w f| ≤ ρ * |aeval y f| → |ratio w i| ≤ ρ := by
        intro w hw
        show |filterInProof_3 y w f / aeval y f| ≤ ρ
        rw [abs_div, div_le_iff₀ hpos]; exact hw
      have hidx : idx (ratio v i) = idx (ratio v' i) := congrFun (eqv.injective hcol) i
      have aevalInProof_80 := CountingFieldsBounds.AbsSubLtOneOfFloorEqFloorVarsTheory.boundAbsLe (c := 4 * c) (B := ρ)
          (K := K)
        (by positivity) (le_of_eq (by rw [hK]; push_cast; ring)) (hr v b1Impl) (hr v' b2Impl)
            (congrArg Fin.val hidx)
      have hLr : filterInProof_3 y d f = aeval y f * (ratio v i - ratio v' i) := by
        rw [hd, MvPolynomialAevalConditionCondition.filterIdentity_27, mul_sub]
        show _ = aeval y f * (filterInProof_3 y v f / aeval y f) - aeval y f * (filterInProof_3 y v' f / aeval y f)
        rw [mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h0]
      rw [hLr, abs_mul]
      have h4 : (0 : ℚ) < 4 * c := by positivity
      calc (4 * c : ℚ) * (|aeval y f| * |ratio v i - ratio v' i|) ≤
            4 * c * (|aeval y f| * (1 / (4 * c))) := by
            gcongr
        _ = |aeval y f| := by field_simp
  have hsize : ∀ (j : Option (Fin k)) (i : Φ), (c : ℚ) * |filterInProof_3 (e j) (fun l => d (j, l)) (ξ i)| ≤
      |aeval (e j) (ξ i)| := by
    rintro (_ | j) i
    · have h := hRangeInclusion i
      rw [hDifferentiableOnStrictBound, hA] at h
      have : (c : ℚ) * |filterInProof_3 (e none) (fun l => d (none, l)) (ξ i)| ≤
          4 * c * |filterInProof_3 (e none) (fun l => d (none, l)) (ξ i)| := by
        have := abs_nonneg (filterInProof_3 (e none) (fun l => d (none, l)) (ξ i))
        nlinarith
      linarith
    · have h1 := hRangeInclusion i
      have h2 := hdiff (Sum.inr (j, i))
      have hs : mvPolynomialInProof_392 k ξ (Sum.inr (j, i)) =
          rename (Prod.mk (some j)) (ξ i) - rename (Prod.mk (none : Option (Fin k))) (ξ i) := rfl
      rw [hs, CountingFieldsBounds.AbsSubLtOneOfFloorEqFloorVarsTheory.filterIdentity_15, map_sub, hDifferentiableOnStrictBound, hDifferentiableOnStrictBound, hA, hA] at h2
      rw [hDifferentiableOnStrictBound, hA] at h1
      have h3 := valuationAlgebraMap_5 j i
      generalize filterInProof_3 (e (some j)) (fun l => d (some j, l)) (ξ i) = L at h2 ⊢
      generalize filterInProof_3 (e none) (fun l => d (none, l)) (ξ i) = hLNonneg at h1 h2
      generalize aeval (e (some j)) (ξ i) = A at h2 h3 ⊢
      generalize aeval (e none) (ξ i) = A0Impl at h1 h2 h3
      have h1Impl : 4 * (c : ℝ) * |(hLNonneg : ℝ)| ≤ |(A0Impl : ℝ)| := by exact_mod_cast h1
      have h2' : |(L : ℝ) - hLNonneg| ≤ 2 * ρ * |(A : ℝ) - A0Impl| := by exact_mod_cast h2
      have h3Impl : |(A : ℝ) - A0Impl| ≤ η * |(A : ℝ)| := by exact_mod_cast h3
      have := MvPolynomialAevalConditionCondition.ncardLeLam hc hρ hη h1Impl h2' h3Impl
      exact_mod_cast this
  have hSumEqZero : ∀ j, (fun l => d (j, l)) = 0 := by
    intro j
    apply dualNumber_35 j
    intro i
    refine ⟨hsize j i, fun q hq => ?_⟩
    have h := (hsym (Sum.inl (j, i))).1 q hq
    have hs : mvPolynomialInProof_392 k ξ (Sum.inl (j, i)) = rename (Prod.mk j) (ξ i) := rfl
    rw [hs, hDifferentiableOnStrictBound, hA] at h
    exact h
  exact hNeInProof (sub_eq_zero.1 (funext fun l => congrFun (hSumEqZero l.1) l.2))

end ExplicitBounds.CountingFieldsBounds.TowerConstants
