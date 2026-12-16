import P.CanonicalClassInequality.LatticeChernInequality.Count
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem powerSeriesClosed : CardConditionMatrixCondition := by
  intro hF hX hS L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc μ δ T hμ hδ δ0 powerSeries hlt
  have := hx.closed
  obtain ⟨rangeIdentity_3, -, frameIsForm, -, -⟩ := hF L Ω K t x ht hx B hB
  rcases isEmpty_or_nonempty σ with h | h
  · simp at hlt
  have HH : 0 ≤ B (isAlgClosedIsLocalRing K ({1, x} : Finset K)) (isAlgClosedIsLocalRing K ({1, x} : Finset K)) := valueNonneg_82 hB (oneNeZeroInProof_2 x) (effectiveForm_6 (oneNeZeroInProof_2 x))
  set Z := δ • isAlgClosedIsLocalRing K ({1, x} : Finset K) - T • ringHomBound K t with hZImpl
  obtain ⟨C, hC⟩ := hS L Ω K t x ht hx B hB W σ o G e M hc h (Z - μ)
  have matrixInProof_52 : (fun i => M i + (Z - μ)) = fun i => M i - μ + Z := funext fun i => by abel
  rw [matrixInProof_52] at hC
  have hValuationSubringEqRangeStep : B (ringHomBound K t) Z = δ := by simp [hZImpl, rangeIdentity_3, frameIsForm, Rat.smul_def]
  have addSubgroupInProof_5 : -(2 * δ * T) ≤ B Z Z := by
    have : B Z Z = δ ^ 2 * B (isAlgClosedIsLocalRing K ({1, x} : Finset K)) (isAlgClosedIsLocalRing K ({1, x} : Finset K)) - 2 * δ * T := by
      simp only [hZImpl, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def, rangeIdentity_3, frameIsForm,
        hB.symm _ (ringHomBound K t)]
      ring
    nlinarith [mul_nonneg (sq_nonneg (δ : ℝ)) HH]
  have ContainsSpecialLinearPtsCondition : ∑ i, (M i - μ) = 0 := by simp [hμ, Nat.cast_smul_eq_nsmul]
  have ackBound_4 : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  set ρ := (Fintype.card σ : ℝ) with hρ
  set S := ∑ i, B (M i - μ) (M i - μ) with hS'
  have s1 : ∑ i, B (M i - μ + Z) (M i - μ + Z) = S + ρ * B Z Z := by
    have : ∑ i, B Z (M i - μ) = 0 := by rw [← map_sum, ContainsSpecialLinearPtsCondition, map_zero]
    simp only [map_add, LinearMap.add_apply, hB.symm _ Z, Finset.sum_add_distrib, this, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have s2 : ∑ i, ∑ j, B (M i - μ + Z) (M j - μ + Z) = ρ ^ 2 * B Z Z := by
    have : ∑ i, (M i - μ + Z) = Fintype.card σ • Z := by simp [Finset.sum_add_distrib, ContainsSpecialLinearPtsCondition, -Finset.sum_sub_distrib]
    simp only [← map_sum]
    rw [← LinearMap.map_sum₂, this]
    simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    ring
  have S0 : 0 < S := lt_of_le_of_lt (by positivity) hlt
  have padicAlgCl_21 : 0 < S + ρ * (ρ + 1) * B Z Z := by nlinarith [mul_le_mul_of_nonneg_left addSubgroupInProof_5 (by positivity : 0 ≤ ρ * (ρ + 1))]
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_min_image (fun i => B (ringHomBound K t) (M i - μ) + δ) Finset.univ_nonempty
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (max (C / (B (ringHomBound K t) (M i₀ - μ) + δ))
    (2 * |C| * (ρ * (ρ + 1)) / (S + ρ * (ρ + 1) * B Z Z))))
  simp only [max_lt_iff, div_lt_iff₀ padicAlgCl_21, div_lt_iff₀ (hδ i₀)] at hm
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap⟩ := hm
  have hI : ∀ α : σ →₀ ℕ, α ∈ Finset.univ.finsuppAntidiag m ↔ ∑ i, α i = m := fun α => by
    simp [Finset.mem_finsuppAntidiag]
  refine ⟨m, by exact_mod_cast zero_lt_one.trans m1, hC m _ (fun α hα => ⟨(hI α).1 hα, fun β hβ _ => (hI β).2 hβ⟩)
    (fun α hα => prodEqMul.le.trans ?_) ?_⟩
  · rw [← (hI α).1 hα, Nat.cast_sum, Finset.sum_mul, mono, map_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, map_add, hValuationSubringEqRangeStep, Rat.smul_def, Rat.cast_natCast]
    exact mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i)) (Nat.cast_nonneg _)
  have singleIdentity_8 : ∀ α : σ →₀ ℕ, B (mono (fun i => M i - μ + Z) α) (mono (fun i => M i - μ + Z) α) =
      ∑ i, ∑ j, α i * α j * B (M i - μ + Z) (M j - μ + Z) := fun α => by
    simp only [mono, LinearMap.map_sum₂, map_sum (B _), map_smul, LinearMap.smul_apply, Rat.smul_def, Rat.cast_natCast,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hB.symm]
  have key := hX σ m _ hI (fun i j => B (M i - μ + Z) (M j - μ + Z)) ρ rfl
  have c0 : (0 : ℝ) < (Finset.univ.finsuppAntidiag m : Finset (σ →₀ ℕ)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨Finsupp.single i₀ m, (hI _).2 (by simp)⟩
  rw [Finset.sum_congr rfl fun α _ => singleIdentity_8 α]
  refine lt_of_mul_lt_mul_left ?_ (by positivity : 0 ≤ ρ * (ρ + 1))
  rw [key, s1, s2, ← mul_assoc, mul_comm]
  refine mul_lt_mul_of_pos_left ?_ c0
  have a1 : C * (m + 1) ≤ 2 * |C| * m := by nlinarith [le_abs_self C, abs_nonneg C]
  have a2 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ ρ * (ρ + 1))
  have a3 := mul_lt_mul_of_pos_left maxLeMaxRightMap (zero_lt_one.trans m1)
  have a4Impl : 0 ≤ m * ρ * S := by positivity
  nlinarith

end Arithmetic.Parshin.LatticeChernInequality
