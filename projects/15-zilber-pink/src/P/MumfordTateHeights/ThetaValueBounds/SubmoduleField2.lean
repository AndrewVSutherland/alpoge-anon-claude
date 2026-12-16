import P.MumfordTateHeights.ThetaFunctions.CenterInvariant
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.NumberFieldFinrankCondition_78
open Matrix Complex OptimalSubvarieties.ThetaGaloisOrbits OptimalSubvarieties.ThetaValueBounds

theorem heightIdentity_16 {k : snocLast} [NumberField k] (x : k) (t : ℤ) :
    Height.logHeight₁ (x ^ t) = |(t : ℝ)| * Height.logHeight₁ x := by
  rcases Int.eq_nat_or_neg t with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, Height.logHeight₁_pow]; simp
  · rw [_root_.zpow_neg, zpow_natCast, Height.logHeight₁_inv, Height.logHeight₁_pow]; simp

theorem heightEqZero_2 {k : snocLast} [NumberField k] {x : k} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n = 1) :
    Height.logHeight₁ x = 0 := by
  have := Height.logHeight₁_pow x n
  rw [h, Height.logHeight₁_one] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 n0)

theorem heightLeFinrank_9 (h0 : submoduleField) {k : snocLast} [NumberField k] (b : k) (X : ℝ) (hb : sInfAlg ![1, (b : ℂ)] ≤ X) :
    Height.logHeight₁ b ≤ 4 * X * Module.finrank ℚ k := by
  let w2Impl : Fin 2 → k := ![1, b]
  let v2 : Fin 2 → ℂ := ![1, (b : ℂ)]
  have hw : ∀ q, ((w2Impl q : k) : ℂ) = v2 q := fun q => by fin_cases q <;> simp [w2Impl, v2]
  let y : Fin 2 × Fin 2 → k := fun p => w2Impl p.1 / w2Impl p.2
  have hv2Impl : v2 ≠ 0 := fun h => by simpa [v2] using congrFun h 0
  have hy : ∀ p, ((y p : k) : ℂ) = rtImpl v2 p := fun p => by
    have := map_div₀ k.val (w2Impl p.1) (w2Impl p.2)
    simp only [IntermediateField.coe_val] at this
    simp only [y, rtImpl, this, hw]
  have h2 := ((h0.1 (Fin 2) v2).2.2.2 k y hv2Impl hy).2
  have hd : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have hs : Height.logHeight₁ b ≤ ∑ p, Height.logHeight₁ (y p) := by
    have e : y (1, 0) = b := by simp [y, w2Impl]
    rw [← e]
    exact Finset.single_le_sum (f := fun p => Height.logHeight₁ (y p))
      (fun p _ => Height.zero_le_logHeight₁ _) (Finset.mem_univ _)
  have h3 : ∑ p, Height.logHeight₁ (y p) ≤ 4 * sInfAlg v2 * Module.finrank ℚ k := by
    have e : ht y * Module.finrank ℚ k = ∑ p, Height.logHeight₁ (y p) := by
      rw [ht, div_mul_cancel₀ _ hd.ne']
    rw [← e]
    have : ht y ≤ 4 * sInfAlg v2 := by
      have h5 := h2
      simp only [Fintype.card_fin] at h5
      norm_num at h5
      linarith
    exact mul_le_mul_of_nonneg_right this hd.le
  have h4 : 4 * sInfAlg v2 * Module.finrank ℚ k ≤ 4 * X * Module.finrank ℚ k :=
    mul_le_mul_of_nonneg_right (by linarith) hd.le
  linarith

theorem submoduleField_8 : submoduleField → MvPolynomialCardCondition → NumberFieldHeightCondition_5 → NumberFieldFinrankCondition_105 := by
  intro h0 modInProof_2 coeVal r
  obtain ⟨matrixInProof_11, hR⟩ := modInProof_2 r
  obtain ⟨continuousGtFderiv, hD⟩ := coeVal
  refine ⟨(5 + continuousGtFderiv) * matrixInProof_11 + continuousGtFderiv, ?_⟩
  intro k _ X z hX hz
  have hd1Impl : (1 : ℝ) ≤ Module.finrank ℚ k := by
    have : 0 < Module.finrank ℚ k := Module.finrank_pos
    exact_mod_cast this
  have hX1 : 1 ≤ X := hd1Impl.trans hX
  have hX2 : (1 : ℝ) ≤ X + 2 := by linarith
  let β : Fin r → k := fun j => ⟨SiegelModularVarieties.ex (z j), (hz j).1⟩
  have filterInProof_54 : ∀ j, β j ≠ 0 := fun j h => by
    have h' : ((β j : k) : ℂ) = 0 := by rw [h]; rfl
    exact Complex.exp_ne_zero _ h'
  let pr : (Fin r → ℤ) → k := fun a => ∏ j, β j ^ a j
  let ν : (Fin r → ℤ) → ℝ := fun a => Height.logHeight₁ (pr a)
  have hPrNePolynomial : ∀ a, pr a ≠ 0 := fun a => Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (filterInProof_54 j)
  have realInProof_32 : ∀ a, 0 ≤ ν a := fun a => Height.zero_le_logHeight₁ _
  have hMatrixIdentity_49 : ∀ a (e : ℕ), (((pr a) ^ e : k) : ℂ) =
      Complex.exp (2 * Real.pi * I * (e * ∑ j, z j * (a j : ℂ))) := by
    intro a e
    have h1 : (((pr a) ^ e : k) : ℂ) = (∏ j, SiegelModularVarieties.ex (z j) ^ a j) ^ e := by
      have h2 := map_pow k.val (pr a) e
      simp only [IntermediateField.coe_val] at h2
      rw [h2]
      congr 1
      have h3 := map_prod k.val (fun j => β j ^ a j) Finset.univ
      simp only [IntermediateField.coe_val, map_zpow₀] at h3
      exact h3
    rw [h1]
    simp only [SiegelModularVarieties.ex, ← Complex.exp_int_mul, ← Complex.exp_sum, ← Complex.exp_nat_mul]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hA : ∀ b (e : ℕ), pr b ^ e = 1 ↔ ∃ a : ℤ, (e : ℂ) * ∑ j, z j * (b j : ℂ) = a := by
    intro b e
    have key : pr b ^ e = 1 ↔ Complex.exp (2 * Real.pi * I * (e * ∑ j, z j * (b j : ℂ))) = 1 := by
      rw [← hMatrixIdentity_49 b e]
      exact ⟨fun h => by simp [h], fun h => Subtype.val_injective (h.trans (show (1 : ℂ) = ((1 : k) : ℂ) from rfl))⟩
    rw [key, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
      rw [mul_comm] at hm
      exact hm
    · rintro ⟨m, hm⟩
      exact ⟨m, by rw [hm]; ring⟩
  set X' : ℝ := (X + 2) ^ (4 + continuousGtFderiv) with hX'
  have hHXIdentity : 1 ≤ X' := one_le_pow₀ hX2
  have hAddEqMul_7 : ∀ a b, pr (a + b) = pr a * pr b := fun a b => by
    simp only [pr, Pi.add_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => zpow_add₀ (filterInProof_54 j) _ _
  have hsub : ∀ a b, ν (a + b) ≤ ν a + ν b := fun a b => by
    show Height.logHeight₁ (pr (a + b)) ≤ Height.logHeight₁ (pr a) + Height.logHeight₁ (pr b)
    rw [hAddEqMul_7]
    exact Height.logHeight₁_mul_le _ _
  have hhom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a := fun t a => by
    show Height.logHeight₁ (pr (t • a)) = |(t : ℝ)| * Height.logHeight₁ (pr a)
    have e : pr (t • a) = pr a ^ t := by
      simp only [pr, Pi.smul_apply, smul_eq_mul, ← Finset.prod_zpow]
      exact Finset.prod_congr rfl fun j _ => by rw [mul_comm, _root_.zpow_mul]
    rw [e, heightIdentity_16]
  have hsingImpl : ∀ i, ν (Pi.single i 1) ≤ X' := fun i => by
    have e : pr (Pi.single i 1) = β i := by
      simp only [pr]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
      simp
    show Height.logHeight₁ (pr (Pi.single i 1)) ≤ X'
    rw [e]
    have h1 := heightLeFinrank_9 h0 (β i) X (hz i).2
    have h2 : 4 * X * Module.finrank ℚ k ≤ 4 * X * X :=
      mul_le_mul_of_nonneg_left hX (by linarith)
    have h3 : 4 * X * X ≤ (X + 2) ^ 2 * (X + 2) ^ 2 := by
      rw [show 4 * X * X = 4 * (X * X) by ring]
      exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    have h4 : (X + 2) ^ 2 * (X + 2) ^ 2 ≤ X' := by
      rw [← pow_add, hX']
      exact pow_le_pow_right₀ hX2 (by omega)
    linarith
  have cardInProof_132 : ((Module.finrank ℚ k : ℝ) + 2) ^ continuousGtFderiv ≤ X' :=
    (pow_le_pow_left₀ (by positivity) (by linarith) continuousGtFderiv).trans (pow_le_pow_right₀ hX2 (by omega))
  have hMatrixBound : ∀ a, ν a * X' < 1 → ν a = 0 := fun a h => by
    obtain ⟨e, he0, -, he⟩ := hD k (pr a) (hPrNePolynomial a) (by
      have := mul_le_mul_of_nonneg_left cardInProof_132 (realInProof_32 a)
      push_cast at this ⊢
      exact lt_of_le_of_lt this h)
    exact heightEqZero_2 he0.ne' he
  have hHahnSeriesIdentity : (X' + 1) ^ matrixInProof_11 ≤ (X + 2) ^ ((5 + continuousGtFderiv) * matrixInProof_11 + continuousGtFderiv) := by
    have a1 : X' + 1 ≤ (X + 2) ^ (5 + continuousGtFderiv) := by
      have : (X + 2) ^ (5 + continuousGtFderiv) = X' * (X + 2) := by
        rw [hX']
        ring
      rw [this]
      nlinarith
    calc (X' + 1) ^ matrixInProof_11 ≤ ((X + 2) ^ (5 + continuousGtFderiv)) ^ matrixInProof_11 := pow_le_pow_left₀ (by linarith) a1 matrixInProof_11
      _ = (X + 2) ^ ((5 + continuousGtFderiv) * matrixInProof_11) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hX2 (Nat.le_add_right _ _)
  intro n hn
  have hn0Impl : ν n = 0 := by
    obtain ⟨e, a, he, hSingleIdentityDivisibility⟩ := hn
    have h1 := congrFun hSingleIdentityDivisibility ()
    simp only [Pi.smul_apply, nsmul_eq_mul] at h1
    exact heightEqZero_2 he.ne' ((hA n e).2 ⟨a (), h1⟩)
  obtain ⟨q, hq, hmem⟩ := hR ν X' hHXIdentity hsub hhom hsingImpl hMatrixBound n hn0Impl
  refine ⟨q, hq, Submodule.span_mono ?_ hmem⟩
  rintro b ⟨hb0Impl, hbbImpl⟩
  refine ⟨fun j => (hbbImpl j).trans hHahnSeriesIdentity, ?_⟩
  obtain ⟨e, he0, getDInProof_2, he⟩ := hD k (pr b) (hPrNePolynomial b) (by
    rw [show Height.logHeight₁ (pr b) = 0 from hb0Impl, zero_mul]
    exact one_pos)
  obtain ⟨m, hm⟩ := (hA b e).1 he
  refine ⟨e, fun _ => m, he0, ?_, ?_⟩
  · have h1 : (e : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + 2) ^ continuousGtFderiv := by exact_mod_cast getDInProof_2
    exact h1.trans ((pow_le_pow_left₀ (by positivity) (by linarith)     continuousGtFderiv).trans
      (pow_le_pow_right₀ hX2 (Nat.le_add_left _ _)))
  · funext u
    simp only [Pi.smul_apply, nsmul_eq_mul]
    exact hm

end OptimalSubvarieties.NumberFieldFinrankCondition_78
