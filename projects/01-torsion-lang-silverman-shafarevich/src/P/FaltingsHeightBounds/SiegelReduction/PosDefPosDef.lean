module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition3
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ENNRealLeSum

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Complex Matrix Real Filter Topology MeasureTheory

variable {g : ℕ}

private lemma prodGt_5 :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have hrestImpl := prodGt_5 g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) hrestImpl (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]
private lemma lamBound_15 (A : Matrix (Fin g) (Fin g) ℝ) (hA : A.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x => by simp⟩
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have hq : Continuous fun x : Fin g → ℝ => x ⬝ᵥ A *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨y, hyS, hminImpl⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn
    ((NormedSpace.sphere_nonempty).2 zero_le_one) hq.continuousOn
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyS
  have hm : 0 < y ⬝ᵥ A *ᵥ y := by simpa using hA.dotProduct_mulVec_pos hy0
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨(y ⬝ᵥ A *ᵥ y) / g, div_pos hm hg', fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set r := ‖x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr hx
  have hxS : r⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, ← hr, hr0.ne', abs_of_pos hr0]
  have hle : y ⬝ᵥ A *ᵥ y ≤ (r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x) := hminImpl hxS
  have evalEqNatDegree : x ⬝ᵥ A *ᵥ x = r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hsum : ∑ j, x j ^ 2 ≤ g * r ^ 2 := by
    calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin g, r ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x j) 2
      _ = g * r ^ 2 := by simp
  calc (y ⬝ᵥ A *ᵥ y) / g * ∑ j, x j ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) / g * (g * r ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (div_pos hm hg').le
    _ = r ^ 2 * (y ⬝ᵥ A *ᵥ y) := by field_simp
    _ ≤ r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
    _ = x ⬝ᵥ A *ᵥ x := evalEqNatDegree.symm

private def arithmeticAbelianHeights_337 (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

private lemma addIdentity_1138 (m n : Fin g → ℤ) :
    arithmeticAbelianHeights_337 (m + n) = arithmeticAbelianHeights_337 m + arithmeticAbelianHeights_337 n := by
  funext j
  simp [arithmeticAbelianHeights_337]

private lemma subIdentity_316 (m n : Fin g → ℤ) :
    arithmeticAbelianHeights_337 (m - n) = arithmeticAbelianHeights_337 m - arithmeticAbelianHeights_337 n := by
  funext j
  simp [arithmeticAbelianHeights_337]

private lemma valueEqZero_1095 : arithmeticAbelianHeights_337 (0 : Fin g → ℤ) = 0 := by
  funext j
  simp [arithmeticAbelianHeights_337]

private def arithmeticAbelianHeights_280 (b : Fin g → Fin 2) : Fin g → ℂ := fun j => ((b j : ℕ) : ℂ) / 2

private lemma valueEqZero_1136 : arithmeticAbelianHeights_280 (0 : Fin g → Fin 2) = 0 := by
  funext j
  simp [arithmeticAbelianHeights_280]

private def expInProof_22 (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  cexp (π * I * (arithmeticAbelianHeights_337 n ⬝ᵥ τ *ᵥ arithmeticAbelianHeights_337 n) + 2 * π * I * (arithmeticAbelianHeights_337 n ⬝ᵥ w))

private def expInProof_114 (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) : ℂ :=
  ∑' n, expInProof_22 τ w n

private lemma expIdentity_191 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (b : Fin g → Fin 2) : expInProof_2 2 τ z (0, b) = expInProof_114 τ (z + arithmeticAbelianHeights_280 b) := by
  simp only [expInProof_2, expInProof_114, expInProof_22]
  refine tsum_congr fun n => ?_
  simp [arithmeticAbelianHeights_337, arithmeticAbelianHeights_280, dotProduct, mul_add, Finset.sum_add_distrib]
  rfl

private lemma normEqExp_10 (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (n : Fin g → ℤ) :
    ‖expInProof_22 τ w n‖ = Real.exp (-π * ((fun j => (n j : ℝ)) ⬝ᵥ τ.map Complex.im *ᵥ
      fun j => (n j : ℝ)) - 2 * π * ∑ j, (n j : ℝ) * (w j).im) := by
  rw [expInProof_22, Complex.norm_exp]
  congr 1
  simp [arithmeticAbelianHeights_337, dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma summableGtExp_22 {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : (τ.map Complex.im).PosDef) (w : Fin g → ℂ) :
    Summable fun n => ‖expInProof_22 τ w n‖ := by
  obtain ⟨lam, hlam, hq⟩ := lamBound_15 _ hτ
  have honeImpl : ∀ j, Summable fun k : ℤ =>
      Real.exp (-π * (k : ℝ) ^ 2 * lam - 2 * π * (k : ℝ) * (w j).im) := by
    intro j
    have h := ((summable_jacobiTheta₂_term_iff (I * (w j).im) (I * lam)).mpr
      (by simpa using hlam)).norm
    refine h.congr fun k => ?_
    rw [norm_jacobiTheta₂_term]
    simp
  refine (prodGt_5 g _ (fun _ _ => (Real.exp_pos _).le) honeImpl).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_
  rw [normEqExp_10, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have h := mul_le_mul_of_nonneg_left (hq fun j => (n j : ℝ)) pi_pos.le
  have e1 : ∑ j, -π * ((n j : ℤ) : ℝ) ^ 2 * lam = -π * lam * ∑ j, ((n j : ℤ) : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ j, 2 * π * ((n j : ℤ) : ℝ) * (w j).im =
      2 * π * ∑ j, ((n j : ℤ) : ℝ) * (w j).im := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_sub_distrib, e1, e2]
  nlinarith

private lemma expIdentity_54 (τ : Matrix (Fin g) (Fin g) ℂ) (w v : Fin g → ℂ) (n : Fin g → ℤ) :
    expInProof_22 τ (w + v) n = expInProof_22 τ w n * cexp (2 * π * I * (arithmeticAbelianHeights_337 n ⬝ᵥ v)) := by
  rw [expInProof_22, expInProof_22, ← Complex.exp_add, dotProduct_add]
  congr 1
  ring

private lemma cexpIdentity_27 (N : ℕ) (hN : 0 < N) (m : ℤ) :
    ∑ t : Fin N, cexp (2 * π * I * (m * ((t : ℕ) : ℂ) / N)) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have honeImpl : ∀ t : Fin N,
        cexp (2 * π * I * ((N : ℂ) * (k : ℂ) * ((t : ℕ) : ℂ) / N)) = 1 := by
      intro t
      rw [Complex.exp_eq_one_iff]
      exact ⟨k * t, by push_cast; field_simp⟩
    simp [honeImpl]
  · set ζ := cexp (2 * π * I * (m / N)) with aevalInProof_102
    have hpowImpl : ∀ t : ℕ, cexp (2 * π * I * (m * (t : ℂ) / N)) = ζ ^ t := by
      intro t
      rw [aevalInProof_102, ← Complex.exp_nat_mul]
      congr 1
      ring
    have hζ : ζ ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have h3 : (m : ℂ) / N = k :=
        mul_right_cancel₀ Complex.two_pi_I_ne_zero (by rw [← hk]; ring)
      rw [div_eq_iff hN'] at h3
      exact h ⟨k, by exact_mod_cast h3.trans (mul_comm _ _)⟩
    have hIsPrimitiveRootIdentity : ζ ^ N = 1 := by
      rw [aevalInProof_102, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨m, by field_simp⟩
    simp only [hpowImpl]
    rw [Fin.sum_univ_eq_sum_range (fun t => ζ ^ t) N, geom_sum_eq hζ, hIsPrimitiveRootIdentity]
    simp

private lemma expEqPow_7 (N : ℕ) (hN : 0 < N) (s : Fin g → ℤ) :
    ∑ r : Fin g → Fin N, cexp (2 * π * I * (arithmeticAbelianHeights_337 s ⬝ᵥ fun j => ((r j : ℕ) : ℂ) / N)) =
      ∏ j, if (N : ℤ) ∣ s j then (N : ℂ) else 0 := by
  rw [Finset.prod_congr rfl fun j _ => (cexpIdentity_27 N hN (s j)).symm, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Complex.exp_sum]
  congr 1
  simp only [arithmeticAbelianHeights_337, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private def arithmeticAbelianHeights_344 (s : Fin g → ℤ) : ℂ := ∏ j, if (2 : ℤ) ∣ s j then (2 : ℂ) else 0

private lemma cexpIdentity_26 (s : Fin g → ℤ) :
    ∑ b : Fin g → Fin 2, cexp (2 * π * I * (arithmeticAbelianHeights_337 s ⬝ᵥ arithmeticAbelianHeights_280 b)) = arithmeticAbelianHeights_344 s := by
  have h := expEqPow_7 2 two_pos s
  simp only [Nat.cast_ofNat] at h
  exact h

private lemma powIdentity_870 {s : Fin g → ℤ} (hs : ∀ j, (2 : ℤ) ∣ s j) :
    arithmeticAbelianHeights_344 s = 2 ^ g := by
  simp [arithmeticAbelianHeights_344, hs]

private def arithmeticAbelianHeights_243 (q : (Fin g → ℤ) × (Fin g → ℤ)) : (Fin g → ℤ) × (Fin g → ℤ) :=
  (q.1 + q.2, q.1 - q.2)

private lemma injectiveInProof_249 : Function.Injective (arithmeticAbelianHeights_243 (g := g)) := by
  intro q q' h
  simp only [arithmeticAbelianHeights_243, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
  · have a := congrFun h1 j
    have b := congrFun h2 j
    simp only [Pi.add_apply, Pi.sub_apply] at a b
    omega

private lemma expIdentity_257 (τ : Matrix (Fin g) (Fin g) ℂ) (x y : Fin g → ℂ)
    (k l : Fin g → ℤ) :
    expInProof_22 τ x (k + l) * expInProof_22 τ y (k - l) =
      expInProof_22 ((2 : ℂ) • τ) (x + y) k * expInProof_22 ((2 : ℂ) • τ) (x - y) l := by
  simp only [expInProof_22, addIdentity_1138, subIdentity_316, ← Complex.exp_add]
  congr 1
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, mulVec_add,
    mulVec_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

private lemma posDefInProof_28 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : (τ.map Complex.im).PosDef) :
    (((2 : ℂ) • τ).map Complex.im).PosDef := by
  have e : ((2 : ℂ) • τ).map Complex.im = (2 : ℝ) • τ.map Complex.im := by
    ext i j
    simp
  rw [e]
  exact hτ.smul two_pos

private lemma expIdentity_178 {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : (τ.map Complex.im).PosDef) (x y : Fin g → ℂ) :
    ∑ b : Fin g → Fin 2, expInProof_2 2 τ x (0, b) * expInProof_2 2 τ y (0, b) =
      2 ^ g * (expInProof_114 ((2 : ℂ) • τ) (x + y) * expInProof_114 ((2 : ℂ) • τ) (x - y)) := by
  have hτ2 := posDefInProof_28 hτ
  have hL : ∑ b : Fin g → Fin 2, expInProof_2 2 τ x (0, b) * expInProof_2 2 τ y (0, b) =
      ∑' p : (Fin g → ℤ) × (Fin g → ℤ),
        expInProof_22 τ x p.1 * expInProof_22 τ y p.2 * arithmeticAbelianHeights_344 (p.1 + p.2) := by
    simp only [expIdentity_191, expInProof_114]
    refine (Finset.sum_congr rfl fun b _ => tsum_mul_tsum_of_summable_norm
      (summableGtExp_22 hτ (x + arithmeticAbelianHeights_280 b))
      (summableGtExp_22 hτ (y + arithmeticAbelianHeights_280 b))).trans ?_
    rw [← Summable.tsum_finsetSum fun b _ => summable_mul_of_summable_norm
      (summableGtExp_22 hτ (x + arithmeticAbelianHeights_280 b))
      (summableGtExp_22 hτ (y + arithmeticAbelianHeights_280 b))]
    refine tsum_congr fun p => ?_
    simp only [expIdentity_54]
    rw [← cexpIdentity_26, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [addIdentity_1138, add_dotProduct, mul_add, Complex.exp_add]
    ring
  have hR : 2 ^ g * (expInProof_114 ((2 : ℂ) • τ) (x + y) * expInProof_114 ((2 : ℂ) • τ) (x - y)) =
      ∑' q : (Fin g → ℤ) × (Fin g → ℤ), 2 ^ g *
        (expInProof_22 ((2 : ℂ) • τ) (x + y) q.1 * expInProof_22 ((2 : ℂ) • τ) (x - y) q.2) := by
    rw [expInProof_114, expInProof_114, tsum_mul_tsum_of_summable_norm
      (summableGtExp_22 hτ2 _) (summableGtExp_22 hτ2 _), tsum_mul_left]
  rw [hL, hR]
  refine (Function.Injective.tsum_eq injectiveInProof_249
    (f := fun p => expInProof_22 τ x p.1 * expInProof_22 τ y p.2 * arithmeticAbelianHeights_344 (p.1 + p.2))
    ?_).symm.trans (tsum_congr fun q => ?_)
  · intro p hp
    have hp' : expInProof_22 τ x p.1 * expInProof_22 τ y p.2 * arithmeticAbelianHeights_344 (p.1 + p.2) ≠ 0 := hp
    have hC := right_ne_zero_of_mul hp'
    have logHeightLeFinrank : ∀ j, (2 : ℤ) ∣ p.1 j + p.2 j := fun j => by
      by_contra h
      exact hC (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h]))
    refine ⟨(fun j => (p.1 j + p.2 j) / 2, fun j => (p.1 j - p.2 j) / 2), ?_⟩
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    · have := logHeightLeFinrank j
      simp only [arithmeticAbelianHeights_243, Pi.add_apply, Pi.sub_apply]
      omega
  · have logHeightLeFinrank : ∀ j, (2 : ℤ) ∣ (q.1 + q.2 + (q.1 - q.2)) j := fun j =>
      ⟨q.1 j, by simp only [Pi.add_apply, Pi.sub_apply]; ring⟩
    simp only [arithmeticAbelianHeights_243]
    rw [powIdentity_870 logHeightLeFinrank, expIdentity_257]
    ring

private lemma expNeZero_6 {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : (τ.map Complex.im).PosDef) : ∃ s, expInProof_114 τ s ≠ 0 := by
  by_contra! h
  let f : ℕ → (Fin g → ℤ) → ℂ := fun N n =>
    if ∀ j, ((N + 1 : ℕ) : ℤ) ∣ n j then expInProof_22 τ 0 n else 0
  have hzeroImpl : ∀ N, ∑' n, f N n = 0 := by
    intro N
    have hN : 0 < N + 1 := N.succ_pos
    have key : ∑ r : Fin g → Fin (N + 1),
        expInProof_114 τ (fun j => ((r j : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) =
          ((N + 1 : ℕ) : ℂ) ^ g * ∑' n, f N n := by
      simp only [expInProof_114]
      rw [← Summable.tsum_finsetSum fun r _ => (summableGtExp_22 hτ _).of_norm,
        ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      have haddImpl : ∀ r : Fin g → Fin (N + 1),
          expInProof_22 τ (fun j => ((r j : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) n =
            expInProof_22 τ 0 n * cexp (2 * π * I *
              (arithmeticAbelianHeights_337 n ⬝ᵥ fun j => ((r j : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ))) := fun r => by
        rw [← expIdentity_54, zero_add]
      rw [Finset.sum_congr rfl fun r _ => haddImpl r, ← Finset.mul_sum, expEqPow_7 (N + 1) hN]
      simp only [f]
      split_ifs with hdivImpl
      · have blowupInProof : ∀ j, (N : ℤ) + 1 ∣ n j := by exact_mod_cast hdivImpl
        simp [blowupInProof, mul_comm]
      · obtain ⟨j, hj⟩ := not_forall.mp hdivImpl
        have hj' : ¬ (N : ℤ) + 1 ∣ n j := by exact_mod_cast hj
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj'])]
        simp
    rw [Finset.sum_eq_zero fun r _ => h _] at key
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hN.ne'))
  have hlim : Tendsto (fun N => ∑' n, f N n) atTop
      (𝓝 (∑' n : Fin g → ℤ, if n = 0 then (1 : ℂ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (summableGtExp_22 hτ 0) (fun n => ?_)
      (Eventually.of_forall fun N n => ?_)
    · by_cases hn : n = 0
      · subst hn
        have hf : ∀ N, f N 0 = 1 := fun N => by simp [f, expInProof_22, valueEqZero_1095]
        simp [hf]
      · obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
          by_contra! h'
          exact hn (funext h')
        simp only [hn, ↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (n j).natAbs] with N hN
        have hnd : ¬ ((N + 1 : ℕ) : ℤ) ∣ n j := fun hd => by
          have := Nat.le_of_dvd (Int.natAbs_pos.mpr hj) (Int.natAbs_dvd_natAbs.mpr hd)
          simp at this
          omega
        have hnot : ¬ ∀ j', ((N + 1 : ℕ) : ℤ) ∣ n j' := fun h' => hnd (h' j)
        simp only [f, hnot, ↓reduceIte]
    · simp only [f]
      split_ifs <;> simp
  rw [tsum_ite_eq] at hlim
  have hconst : Tendsto (fun N => ∑' n, f N n) atTop (𝓝 0) := by
    simp only [hzeroImpl]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hlim hconst)

theorem posDefPosDef : MatrixSiegelCondition_28 := by
  intro g τ hτ z
  by_contra! h
  have hY : (τ.map Complex.im).PosDef := hτ.2
  have hOneIdentity_12 := posDefInProof_28 hY
  have hdiff : Differentiable ℂ fun s => expInProof_114 ((2 : ℂ) • τ) s := by
    have e : (fun s => expInProof_114 ((2 : ℂ) • τ) s) =
        fun s => expInProof_2 2 ((2 : ℂ) • τ) s (0, 0) := by
      funext s
      rw [expIdentity_191, valueEqZero_1136, add_zero]
    rw [e]
    exact ExistsPartitionApproximatesLinearTheory.differentiableGt hOneIdentity_12 (0, 0)
  have hAevalIdentity_16 : ∀ y,
      expInProof_114 ((2 : ℂ) • τ) (z + y) * expInProof_114 ((2 : ℂ) • τ) (z - y) = 0 := by
    intro y
    have hs := expIdentity_178 hY z y
    simp only [h, zero_mul, Finset.sum_const_zero] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left (pow_ne_zero _ two_ne_zero)
  obtain ⟨s, hs⟩ := expNeZero_6 hOneIdentity_12
  have h1 := ExistsPartitionApproximatesLinearTheory.valueNeZero_42
    (hdiff.comp ((differentiable_const z).add differentiable_id)) ⟨s - z, by simpa using hs⟩
  have h2 := ExistsPartitionApproximatesLinearTheory.valueNeZero_42
    (hdiff.comp ((differentiable_const z).sub differentiable_id)) ⟨z - s, by simpa using hs⟩
  obtain ⟨y, hy1, hy2⟩ := (h1.and h2).exists
  exact mul_ne_zero hy1 hy2 (by simpa using hAevalIdentity_16 y)

end Arithmetic.AbelianHeights
