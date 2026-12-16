import P.PointedCurveHeights.FamilyHeightBounds.ArithmeticSmoothCurveCondition
import P.PointedCurveHeights.FamilyHeightBounds.Den

noncomputable section
namespace Arithmetic.SmoothCurve.lamInProof
open MilnorWood NumberField IntermediateField Polynomial HahnSeries
open GenusImpl (CoeffCondition_2 LowStepFtopData)
open scoped LaurentSeries

private lemma normLeSingle_2 (k : ℤ) : LowStepFtopData {a : ℂ | ‖a‖ ≤ 1} (single k 1) := fun n => by
  show ‖(single k (1 : ℂ)).coeff n‖ ≤ 1
  rw [coeff_single]
  split_ifs <;> simp

private lemma singleInProof_34 (k : ℕ) : CoeffConditionCondition_3 k (single (-(k : ℤ)) 1) :=
  ⟨⟨by simp, fun n hn => coeff_single_of_ne hn.ne⟩, normLeSingle_2 _⟩

private lemma orderNonpos_2 {a b : ℕ} {f : ℂ⸨X⸩}
    (hf : f ∈ Algebra.adjoin ℂ {single (-(a : ℤ)) (1 : ℂ), single (-(b : ℤ)) (1 : ℂ)}) : f.order ≤ 0 := by
  have h : f.support ⊆ Set.Iic 0 := by
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl <;> exact support_single_subset.trans (by simp)
    | algebraMap c =>
      rw [LaurentSeries.algebraMap_apply, C_apply]
      exact support_single_subset.trans (by simp)
    | add x y _ _ hx hy => exact (support_add_subset _ _).trans (Set.union_subset hx hy)
    | mul x y _ _ hx hy =>
      refine support_mul_subset.trans ?_
      rintro _ ⟨u, hu, v, hvImpl, rfl⟩
      exact Set.mem_Iic.2 (add_nonpos (Set.mem_Iic.1 (hx hu)) (Set.mem_Iic.1 (hy hvImpl)))
  by_cases h0 : f = 0
  · simp [h0]
  refine h ?_
  rw [mem_support, ← leadingCoeff_eq]
  exact mt leadingCoeff_eq_zero.1 h0

theorem convergentRootIff : ArithmeticSmoothCurveCondition_79 := by
  intro _ convergent rootIff m M N
  obtain ⟨c, hc1, hc⟩ := rootIff 1 m M N one_pos
  refine ⟨c, hc1, ?_⟩
  intro F K _ _ _ _ logHeightInProof_9 σ T s n e β p R hT hg hR hβ hs primeFactorsInProof_6
  obtain ⟨B, ev, hconv⟩ := existsArithmeticSmoothCurve convergent
  let := (aeval T : F[X] →ₐ[F] K).toAlgebra
  have := SmoothCurve.FamilyHeightBounds.IsAlgClosedCharZeroCondition.isFractionRingField hT hg
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r = (R : ℂ)⁻¹ := ⟨_, rfl⟩
  have hrn : ‖r‖ = R⁻¹ := by rw [hr, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have tendstoGtAtTop : r ≠ 0 := hr ▸ inv_ne_zero (Complex.ofReal_ne_zero.2 hR.ne')
  let φ : F[X] →+* PowerSeries ℂ :=
    Polynomial.coeToPowerSeries.ringHom.comp ((compRingHom (Polynomial.C r * .X)).comp (mapRingHom σ))
  have hφ : ∀ q, φ q = (((q.map σ).comp (Polynomial.C r * .X) : ℂ[X]) : PowerSeries ℂ) := fun _ => rfl
  have hConstantCoeffEqZero : ∀ q, PowerSeries.constantCoeff (φ q) = σ (q.coeff 0) := fun q => by
    rw [hφ, Polynomial.constantCoeff_coe, comp_C_mul_X_coeff]; simp
  let θ : F[X] →+* ℂ⸨X⸩ := (ofPowerSeries ℤ ℂ).comp φ
  have inj : Function.Injective θ := by
    refine (injective_iff_map_eq_zero θ).2 fun q hq => ?_
    have h1 : φ q = 0 := ofPowerSeries_injective (hq.trans (map_zero _).symm)
    rw [hφ, Polynomial.coe_eq_zero_iff] at h1
    ext k
    have := congrArg (·.coeff k) h1
    simpa [comp_C_mul_X_coeff, tendstoGtAtTop] using this
  let Θ : K →+* ℂ⸨X⸩ := IsFractionRing.lift inj
  have hΘ (q : F[X]) : Θ (aeval T q) = ofPowerSeries ℤ ℂ (φ q) := IsFractionRing.lift_algebraMap inj q
  have hC (b : ℂ) : ofPowerSeries ℤ ℂ (PowerSeries.C b) = algebraMap ℂ ℂ⸨X⸩ b := by
    rw [ofPowerSeries_C, LaurentSeries.algebraMap_apply]
  have hPowLeT (b : F) : Θ (algebraMap F K b) = algebraMap ℂ _ (σ b) := by
    rw [← aeval_C T b, hΘ, hφ, Polynomial.map_C, C_comp, Polynomial.coe_C, hC]
  have hPowBound_3 : Θ T = algebraMap ℂ _ r * single 1 1 := by
    have := hΘ .X
    rwa [aeval_X, hφ, map_X, X_comp, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, map_mul, hC,
      ofPowerSeries_X] at this
  have hd : LaurentSeries.derivative ℂ (Θ T) = algebraMap ℂ _ r := by
    rw [hPowBound_3, LaurentSeries.algebraMap_apply, C_apply, single_mul_single]
    ext k
    rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [coeff_single_of_ne hk, coeff_single_of_ne (by omega), smul_zero]
  have hS (S : Subalgebra ℂ ℂ⸨X⸩) (hx : single 1 1 ∈ S) (q : F[X]) : Θ (aeval T q) ∈ S := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add]; exact S.add_mem ha hb
    | monomial k a =>
      rw [aeval_monomial, map_mul, map_pow, hPowLeT, hPowBound_3]
      exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem (S.mul_mem (S.algebraMap_mem _) hx) _)
  set y : ℂ⸨X⸩ := single (-((1 : ℕ) : ℤ)) 1 with hy
  set z : ℂ⸨X⸩ := single (-((1 + 1 : ℕ) : ℤ)) 1 with hz
  have hyx : y * single 1 1 = 1 := by rw [hy, single_mul_single]; simp
  have hyz : z = y * y := by rw [hy, hz, single_mul_single]; simp
  have hxy : single 1 1 = y⁻¹ := eq_inv_of_mul_eq_one_right hyx
  let q : F[X] := (∏ j, (1 - Polynomial.C (β j) * .X)) ^ e
  have hq : aeval T q = (∏ j, (1 - algebraMap F K (β j) * T)) ^ e := by simp [q, map_prod]
  have hq0Impl : PowerSeries.constantCoeff (φ q) = 1 := by
    rw [hConstantCoeffEqZero]; simp [q, coeff_zero_eq_eval_zero, eval_prod]
  clear_value q
  have hη : Θ s * LaurentSeries.derivative ℂ (Θ T) ^ m =
      ofPowerSeries ℤ ℂ (φ p * (φ q)⁻¹ * PowerSeries.C r ^ m) := by
    rw [hd, map_mul, map_pow, hC, map_mul, ← hΘ p, ← hs, ← hq, map_mul, hΘ, mul_assoc (Θ s), ← map_mul,
      PowerSeries.mul_inv_cancel _ (hq0Impl ▸ one_ne_zero), map_one, mul_one]
  have key := hc F K logHeightInProof_9 B ev σ Θ y z s T hconv (RingHom.ext hPowLeT) (singleInProof_34 1) (singleInProof_34 (1 + 1))
    (fun f hf => orderNonpos_2 hf) ?_ hT ⟨?_, y, n, e, fun j => σ (β j) * r, singleInProof_34 1, ?_, ?_⟩ primeFactorsInProof_6
  · have h0 : ∀ w : PowerSeries ℂ, (ofPowerSeries ℤ ℂ w).coeff 0 = PowerSeries.constantCoeff w := fun w => by
      simpa using LaurentSeries.coeff_coe_powerSeries w 0
    rw [hη, h0, map_mul, map_mul, PowerSeries.constantCoeff_inv, hq0Impl, hConstantCoeffEqZero, map_pow, PowerSeries.constantCoeff_C,
      inv_one, mul_one, norm_mul, norm_pow, hrn, inv_pow, mul_inv_le_iff₀ (by positivity)] at key
    exact key
  · apply le_antisymm
    · rw [adjoin_le_iff]
      rintro _ ⟨f, rfl⟩
      obtain ⟨a, b, rfl⟩ := (mem_adjoin_simple_iff F f).1 (hg ▸ mem_top)
      have hx : single 1 1 ∈ ℂ⟮y, z⟯ := hxy ▸ inv_mem (subset_adjoin ℂ _ (Or.inl rfl))
      rw [map_div₀]
      exact div_mem (hS (ℂ⟮y, z⟯).toSubalgebra hx a) (hS (ℂ⟮y, z⟯).toSubalgebra hx b)
    · have h1 : y ∈ adjoin ℂ (Set.range Θ) := by
        have h2 : y = algebraMap ℂ _ r / Θ T := by
          rw [hPowBound_3, hxy, div_mul_cancel_left₀ ((_root_.map_ne_zero _).2 tendstoGtAtTop), inv_inv]
        rw [h2]
        exact div_mem (_root_.algebraMap_mem _ _) (subset_adjoin ℂ _ ⟨T, rfl⟩)
      rw [adjoin_le_iff]
      rintro _ (rfl | rfl)
      exacts [h1, hyz ▸ mul_mem h1 h1]
  · intro k hk
    rw [hη]
    have := PowerSeries.coeff_coe (f := φ p * (φ q)⁻¹ * PowerSeries.C r ^ m) k
    rwa [ite_eq_left hk] at this
  · intro j
    rw [norm_mul, hrn, mul_inv_le_iff₀ hR, one_mul]
    exact hβ j
  · have h1 (j) : y - algebraMap ℂ _ (σ (β j) * r) = y * Θ (1 - algebraMap F K (β j) * T) := by
      rw [map_sub, map_one, map_mul Θ, hPowLeT, hPowBound_3, map_mul]
      linear_combination (algebraMap ℂ ℂ⸨X⸩ (σ (β j)) * algebraMap ℂ ℂ⸨X⸩ r) * hyx
    have h2 : (∏ j, (y - algebraMap ℂ _ (σ (β j) * r))) ^ e * (Θ s * LaurentSeries.derivative ℂ (Θ T) ^ m) =
        (y ^ n) ^ e * Θ (aeval T p) * algebraMap ℂ _ r ^ m := by
      rw [hd, ← hs, map_mul, map_pow, map_prod]
      simp only [h1]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
      ring
    rw [h2]
    exact B.mul_mem (B.mul_mem (B.pow_mem (B.pow_mem (hconv.1 _ (normLeSingle_2 _)) _) _)
      (hS B (hconv.1 _ (normLeSingle_2 _)) p)) (B.pow_mem (B.algebraMap_mem _) _)

end Arithmetic.SmoothCurve.lamInProof
