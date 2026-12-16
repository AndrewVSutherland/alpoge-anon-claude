import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def monomialMemFinsupp (t : Fin n → Fin (n + 1)) (p : Space n) : ℂ := ∏ l, (Fin.cons 1 p : Fin (n + 1) → ℂ) (t l)

private lemma detIdentityNonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma normEqDetIdentity (p : Space n) :
    ∑ t : Fin n → Fin (n + 1), ‖monomialMemFinsupp t p‖ ^ 2 = (1 + detIdentity p) ^ n := by
  have h1 : 1 + detIdentity p = ∑ i : Fin (n + 1), ‖(Fin.cons 1 p : Fin (n + 1) → ℂ) i‖ ^ 2 := by
    simp [Fin.sum_univ_succ, detIdentity]
  rw [h1, ← Fin.prod_const n, Fintype.prod_sum]
  simp [monomialMemFinsupp, norm_prod, Finset.prod_pow]

private lemma normLeDetIdentity_16 (t : Fin n → Fin (n + 1)) (p : Space n) :
    ‖monomialMemFinsupp t p‖ ^ 2 ≤ (1 + detIdentity p) ^ n := by
  rw [← normEqDetIdentity p]
  exact Finset.single_le_sum (f := fun t => ‖monomialMemFinsupp t p‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ t)

private lemma hfMulApply {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f g : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) (hg : U.OpensDifferentiableAtToMulData g) :
    U.OpensDifferentiableAtToMulData fun x => f x * g x :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma differentiableInProof_16 (t : Fin n → Fin (n + 1)) : Differentiable ℂ (monomialMemFinsupp t) := by
  have h : monomialMemFinsupp t = ∏ l, fun p : Space n => (Fin.cons 1 p : Fin (n + 1) → ℂ) (t l) := by
    funext p; simp [monomialMemFinsupp, Finset.prod_apply]
  rw [h]
  refine Finset.prod_induction _ (fun f => Differentiable ℂ f) (fun f g hf hg => hf.mul hg)
    (differentiable_const 1) fun l _ => ?_
  generalize t l = i
  induction i using Fin.cases with
  | zero => simp
  | succ j => simpa using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin n => ℂ) j

private lemma differentiableDifferentiableOnGt (U : SpaceMvPolynomialIsCoveringMapOnData X n) (t : Fin n → Fin (n + 1)) : U.OpensDifferentiableAtToMulData fun x => monomialMemFinsupp t (U.p x) :=
  fun _ _ hσ => (differentiableInProof_16 t).differentiableOn.congr fun ξ hξ => by
    simp only [Function.comp_apply, (hσ.2.2 ξ hξ).2]

omit [TopologicalSpace X] in
private lemma expEqDetIdentity_2 (U : SpaceMvPolynomialIsCoveringMapOnData X n) (x : X) (m : ℕ) :
    Real.exp (m * U.α x) = (1 + detIdentity (U.p x)) ^ m := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.α
  rw [Real.exp_nat_mul, Real.exp_log (by linarith [detIdentityNonneg (U.p x)])]

omit [TopologicalSpace X] in
private lemma addEqDetIdentity (U : SpaceMvPolynomialIsCoveringMapOnData X n) {r : ℕ} (V : Fin r → X → ℂ) :
    ∃ (r' : ℕ) (W : Fin r' → X → ℂ), (∀ j, ∃ (t : Fin n → Fin (n + 1)) (i : Fin r),
      W j = fun x => monomialMemFinsupp t (U.p x) * V i x) ∧ ∀ x, sNeMass W x = (1 + detIdentity (U.p x)) ^ n * sNeMass V x := by
  let e := Fintype.equivFin ((Fin n → Fin (n + 1)) × Fin r)
  refine ⟨_, fun j x => monomialMemFinsupp (e.symm j).1 (U.p x) * V (e.symm j).2 x, fun j => ⟨_, _, rfl⟩, fun x => ?_⟩
  simp only [Arithmetic.MilnorWood.sNeMass, detIdentity]
  calc ∑ j, ‖monomialMemFinsupp (e.symm j).1 (U.p x) * V (e.symm j).2 x‖ ^ 2
      = ∑ q : (Fin n → Fin (n + 1)) × Fin r, ‖monomialMemFinsupp q.1 (U.p x) * V q.2 x‖ ^ 2 :=
        e.symm.sum_comp fun q => ‖monomialMemFinsupp q.1 (U.p x) * V q.2 x‖ ^ 2
    _ = ∑ t : Fin n → Fin (n + 1), ∑ i, ‖monomialMemFinsupp t (U.p x)‖ ^ 2 * ‖V i x‖ ^ 2 := by
        rw [Fintype.sum_prod_type]; simp only [norm_mul, mul_pow]
    _ = (1 + detIdentity (U.p x)) ^ n * ∑ i, ‖V i x‖ ^ 2 := by
        rw [← Finset.sum_mul_sum, normEqDetIdentity]

private lemma detIdentityNonneg_9 (hP : TopologicalSpaceCharpolyIdentity) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {φ : X → ℝ} {s k : ℝ}
    (hk : 0 < k) {σ : X → ℂ} (hσ : σ ∈ U.isBoundedAtImInftyGtModularForm (k • s • φ)) {r : ℕ} {W : Fin r → X → ℂ}
    (hW : ∀ f ∈ U.countableLeIntermediateField (s • φ + ((n : ℝ) + 1) • U.α), ∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤
      (U.eNNRealLeMetric fun z => ‖f z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))).toReal *
        sNeMass W x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ U.Ω, ‖σ x‖ ^ (2 / k) ≤ C * ((1 + detIdentity (U.p x)) ^ n * sNeMass W x) := by
  obtain ⟨hENNReal_2, -, matrixSuccEq, hSubmatrixIdentity⟩ := hσ
  obtain ⟨C₀, hC₀⟩ := hP n
  have hk' : 0 < 1 / k := by positivity
  have hC' : 0 < max matrixSuccEq 1 := lt_max_of_lt_right one_pos
  have hK : 0 < max matrixSuccEq 1 ^ (1 / k) := Real.rpow_pos_of_pos hC' _
  have hSqrtIdentity_4 : ∀ x, 0 ≤ sNeMass W x := fun x => detIdentityNonneg _
  have hsq : ∀ x, sNeMass (fun _ : Unit => σ) x = ‖σ x‖ ^ 2 := by
    intro x; simp [Arithmetic.MilnorWood.sNeMass, detIdentity]
  have hptImpl : ∀ x ∈ U.Ω, ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) x)) ≤
      ENNReal.ofReal (max matrixSuccEq 1 ^ (1 / k)) * U.charpolyIdentity (fun _ : Unit => σ) (1 / k) (n + 1) x := by
    intro x hx
    have hq : 0 < 1 + detIdentity (U.p x) := by linarith [detIdentityNonneg (U.p x)]
    unfold SpaceMvPolynomialIsCoveringMapOnData.charpolyIdentity
    rw [hsq]
    by_cases h0 : σ x = 0
    · rw [h0, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith),
        ENNReal.top_mul (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hq _))).ne',
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK).ne']
      exact le_top
    have hb : 0 < ‖σ x‖ ^ 2 := by positivity
    rw [ENNReal.ofReal_rpow_of_pos hb, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have hα : Real.exp (((n : ℝ) + 1) * U.α x) = (1 + detIdentity (U.p x)) ^ (n + 1) := by
      unfold SpaceMvPolynomialIsCoveringMapOnData.α
      rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul, Real.exp_log hq]
    have oneLeExpExp : (‖σ x‖ ^ 2) ^ (1 / k) ≤ max matrixSuccEq 1 ^ (1 / k) * Real.exp (s * φ x) := by
      have h1 : ‖σ x‖ ^ 2 ≤ max matrixSuccEq 1 * Real.exp (k * (s * φ x)) := by
        have := hSubmatrixIdentity x hx
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      calc (‖σ x‖ ^ 2) ^ (1 / k) ≤ (max matrixSuccEq 1 * Real.exp (k * (s * φ x))) ^ (1 / k) :=
            Real.rpow_le_rpow hb.le h1 hk'.le
        _ = max matrixSuccEq 1 ^ (1 / k) * Real.exp (s * φ x) := by
            rw [Real.mul_rpow hC'.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2
            field_simp
    have hsplit : Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) x) =
        (Real.exp (s * φ x))⁻¹ * ((1 + detIdentity (U.p x)) ^ (n + 1))⁻¹ := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hα, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg]
    rw [hsplit, Real.rpow_neg hb.le, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hr : 0 < (‖σ x‖ ^ 2) ^ (1 / k) := Real.rpow_pos_of_pos hb _
    rw [← div_eq_mul_inv, le_div_iff₀ hr]
    calc (Real.exp (s * φ x))⁻¹ * (‖σ x‖ ^ 2) ^ (1 / k) ≤
        (Real.exp (s * φ x))⁻¹ * (max matrixSuccEq 1 ^ (1 / k) * Real.exp (s * φ x)) :=
          mul_le_mul_of_nonneg_left oneLeExpExp (by positivity)
      _ = max matrixSuccEq 1 ^ (1 / k) := by field_simp
  refine ⟨max matrixSuccEq 1 ^ (1 / k) * max C₀ 0, by positivity, fun x₀ hx₀ => ?_⟩
  by_cases h0 : σ x₀ = 0
  · rw [h0, norm_zero, Real.zero_rpow (by positivity)]
    exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg (by linarith [detIdentityNonneg (U.p x₀)]) _) (hSqrtIdentity_4 x₀))
  obtain ⟨F, ⟨hOfReal_4, hF0, -⟩, hF1Impl, -, hHUopen⟩ := hC₀ X U Unit (fun _ => σ) (1 / k) hU (fun _ => hENNReal_2) hk'.le
    x₀ hx₀ (by rw [hsq]; positivity)
  have hcmp : U.eNNRealLeMetric (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))) ≤
      ENNReal.ofReal (max matrixSuccEq 1 ^ (1 / k)) *
        U.eNNRealLeMetric (fun z => ‖F z‖ₑ ^ 2 * U.charpolyIdentity (fun _ : Unit => σ) (1 / k) (n + 1) z) := by
    unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hptImpl x x.2.1) bot_le
  rw [hsq] at hHUopen
  have hb : 0 < ‖σ x₀‖ ^ 2 := by positivity
  have hq0Impl : 0 ≤ 1 + detIdentity (U.p x₀) := by linarith [detIdentityNonneg (U.p x₀)]
  have hbound : U.eNNRealLeMetric (fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(s • φ + ((n : ℝ) + 1) • U.α) z))) ≤
      ENNReal.ofReal (max matrixSuccEq 1 ^ (1 / k) *
        (max C₀ 0 * (1 + detIdentity (U.p x₀)) ^ n * (‖σ x₀‖ ^ 2) ^ (-(1 / k)))) := by
    rw [ENNReal.ofReal_mul hK.le]
    refine hcmp.trans (mul_le_mul_of_nonneg_left (hHUopen.trans (ENNReal.ofReal_le_ofReal ?_)) bot_le)
    gcongr
    exact le_max_left _ _
  have hPullIdentity_5 : F ∈ U.countableLeIntermediateField (s • φ + ((n : ℝ) + 1) • U.α) :=
    ⟨hOfReal_4, hF0, lt_of_le_of_lt hbound ENNReal.ofReal_lt_top⟩
  have h1 := hW F hPullIdentity_5 x₀ hx₀
  rw [hF1Impl, norm_one, one_pow] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right
    (ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hK.le (mul_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hq0Impl _)) (Real.rpow_nonneg hb.le _)))
      hbound) (hSqrtIdentity_4 x₀))
  have hr : 0 < (‖σ x₀‖ ^ 2) ^ (1 / k) := Real.rpow_pos_of_pos hb _
  have hpowImpl : ‖σ x₀‖ ^ (2 / k) = (‖σ x₀‖ ^ 2) ^ (1 / k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  rw [hpowImpl, Real.rpow_neg hb.le] at *
  rw [hpowImpl]
  have h3 : 1 ≤ max matrixSuccEq 1 ^ (1 / k) * max C₀ 0 * ((1 + detIdentity (U.p x₀)) ^ n * sNeMass W x₀) / (‖σ x₀‖ ^ 2) ^ (1 / k) := by
    rw [div_eq_mul_inv]
    calc (1 : ℝ) ≤ _ := h2
      _ = _ := by ring
  exact (one_le_div hr).mp h3

theorem algebraMapImpMap : ModelConditionCondition_83 := by
  intro hL hP hE n X _ U φ hU hφ
  have hDim_2 : U.LinearIndependentCondition U.α := (hL.detIdentityZeroLeOne n X U hU).2.2.2.2.2.2.1
  have hSubmoduleIdentity_44 : U.ContinuousOnClosedBallCondition U.α := Submodule.subset_span hDim_2
  obtain ⟨E, c, hEcImpl⟩ := hL.pointwise n X U (Fin 2) ![φ, U.α] hU (by
    intro i; fin_cases i
    · exact hφ
    · exact hSubmoduleIdentity_44)
  refine ⟨E, c + 2 * n + 1, fun s => ?_⟩
  have hSubmoduleIdentity_58 : s • φ + ((n : ℝ) + 1) • U.α ∈ Submodule.span ℝ (range ![φ, U.α]) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hAddIdentity_72 : U.ContinuousOnClosedBallCondition (s • φ + ((n : ℝ) + 1) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hSubmoduleIdentity_44)
  obtain ⟨⟨r, W', hHW_9, hW'⟩, -⟩ := hE n X U _ hU hAddIdentity_72
  set V : Fin r → X → ℂ := fun i x => MvPolynomial.eval (U.p x) U.Δ ^ E * W' i x with hVdef
  have hV : ∀ i, V i ∈ U.isBoundedAtImInftyGtModularForm (s • φ + ((n : ℝ) + 1) • U.α + (c : ℝ) • U.α) :=
    fun i => hEcImpl _ hSubmoduleIdentity_58 (W' i) (hHW_9 i)
  obtain ⟨r', W, hENNReal_4, hMatrixIdentityIdentity_3⟩ := addEqDetIdentity U V
  refine ⟨r', W, fun j => ?_, fun k hk σ hσ => ?_⟩
  · obtain ⟨t, i, hCoordEqDualNumber⟩ := hENNReal_4 j
    obtain ⟨hHsIdentity, hV0, C, hC⟩ := hV i
    rw [hCoordEqDualNumber]
    refine ⟨hfMulApply (differentiableDifferentiableOnGt U t) hHsIdentity, fun x hx => by simp [hV0 x hx], max C 0, fun x hx => ?_⟩
    have h1 := normLeDetIdentity_16 t (U.p x)
    have h2 := hC x hx
    rw [← expEqDetIdentity_2 U x n] at h1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [norm_mul, mul_pow]
    calc ‖monomialMemFinsupp t (U.p x)‖ ^ 2 * ‖V i x‖ ^ 2
        ≤ Real.exp (n * U.α x) * (max C 0 * Real.exp (s * φ x + ((n : ℝ) + 1) * U.α x + c * U.α x)) :=
          mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
            (sq_nonneg _) (Real.exp_pos _).le
      _ = max C 0 * Real.exp (s * φ x + ((c + 2 * n + 1 : ℕ) : ℝ) * U.α x) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          push_cast
          ring
  · obtain ⟨C, hC0Impl, hC⟩ := detIdentityNonneg_9 hP hU hk hσ hW'
    refine ⟨C, fun x hx => ?_⟩
    have hMvPolynomialIdentity_97 : sNeMass V x = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) * sNeMass W' x := by
      simp only [Arithmetic.MilnorWood.sNeMass, detIdentity, hVdef, Finset.mul_sum, norm_mul, norm_pow, mul_pow, ← pow_mul]
      ring_nf
    calc ‖σ x‖ ^ (2 / k) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E)
        ≤ C * ((1 + detIdentity (U.p x)) ^ n * sNeMass W' x) * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) :=
          mul_le_mul_of_nonneg_right (hC x hx) (by positivity)
      _ = C * sNeMass W x := by rw [hMatrixIdentityIdentity_3, hMvPolynomialIdentity_97]; ring

end Arithmetic.MilnorWood.VolumePositivity
