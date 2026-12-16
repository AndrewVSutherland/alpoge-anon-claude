module
public import P.ThetaIntegralModels.SiegelModularForms.FEqZero
public import P.ThetaIntegralModels.ThetaConstants.SiegelConditionLeNorm
public import P.ThetaIntegralModels.ThetaConstants.GSortEquiv
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

def elimInProof_17 (t : arithmeticAbelianHeights g → ℂ) (s : ℂ) : arithmeticAbelianHeights_4 g → ℂ :=
  fun i => i.elim 1 fun p => t p + s * arithmeticAbelianHeights_79 g p

private theorem sumEqLeRfl_3 (f : arithmeticAbelianHeights g → ℝ) :
    ∑ p, arithmeticAbelianHeights_79 g p * f p = ∑ j, f (leRfl_7 j) / 2 := by
  symm
  refine Fintype.sum_of_injective leRfl_7 (fun i j h => ?_) _ _ (fun p hp => ?_) fun j => ?_
  · simpa [leRfl_7] using congrArg (fun p : arithmeticAbelianHeights g => p.1.1) h
  · have hNeInProof : p.1.1 ≠ p.1.2 := fun h => hp ⟨p.1.1, Subtype.ext (Prod.ext rfl h)⟩
    simp [arithmeticAbelianHeights_79, hNeInProof]
  · simp [arithmeticAbelianHeights_79, leRfl_7]
    ring

private theorem sumEqLeRfl_2 (m : arithmeticAbelianHeights g → ℤ) :
    ∑ p, (m p : ℂ) * (arithmeticAbelianHeights_79 g p : ℂ) = (leRfl_4 m : ℂ) / 2 := by
  have h : ∑ p, arithmeticAbelianHeights_79 g p * (m p : ℝ) = (leRfl_4 m : ℝ) / 2 := by
    rw [sumEqLeRfl_3, leRfl_4, Int.cast_sum, Finset.sum_div]
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  push_cast at h'
  rw [← h']
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

private theorem sumBound_197 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelCondition c τ) (u : Fin g → ℝ) : c ^ 2 * ∑ j, u j ^ 2 ≤ u ⬝ᵥ τ.map Complex.im *ᵥ u := by
  refine le_trans ?_ (hτ.2.1 u)
  rw [sq, mul_assoc, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hc.le
  exact mul_le_mul_of_nonneg_right (hτ.2.2.1 j) (sq_nonneg _)

private theorem matrixEqSum_26 (t : arithmeticAbelianHeights g → ℂ) (s : ℂ) (x : Fin g → ℝ) :
    x ⬝ᵥ (matrixInProof_68 (elimInProof_17 t s)).map Complex.im *ᵥ x =
      x ⬝ᵥ (matrixInProof_117 t).map Complex.im *ᵥ x + s.im * ∑ j, x j ^ 2 := by
  have hb : matrixInProof_68 (elimInProof_17 t s) = matrixInProof_117 fun p => t p + s * arithmeticAbelianHeights_79 g p := rfl
  rw [hb, matrixEqSum_14, matrixEqSum_14]
  have h1 : ∀ p, (t p + s * arithmeticAbelianHeights_79 g p).im * (2 * (x p.1.1 * x p.1.2)) =
      (t p).im * (2 * (x p.1.1 * x p.1.2)) + s.im * (arithmeticAbelianHeights_79 g p * (2 * (x p.1.1 * x p.1.2))) := by
    intro p
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    ring
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_add_distrib, ← Finset.mul_sum, sumEqLeRfl_3]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [leRfl_7]
  ring

private theorem elimMemOpens_2 {c : ℝ} (hc : 0 < c) {t : arithmeticAbelianHeights g → ℂ} (ht : SiegelCondition c (matrixInProof_117 t))
    {s : ℂ} (hs : -c ^ 2 < s.im) : elimInProof_17 t s ∈ opensInProof g := by
  change SiegelImpl (matrixInProof_117 fun p => t p + s * arithmeticAbelianHeights_79 g p)
  refine (sumPos _).2 fun x hx => ?_
  have key : 0 < x ⬝ᵥ (matrixInProof_68 (elimInProof_17 t s)).map Complex.im *ᵥ x := by
    rw [matrixEqSum_26]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have hpos : 0 < ∑ j, x j ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _)
        (Ne.symm (pow_ne_zero 2 hj))⟩
    have h2 := sumBound_197 hc ht x
    nlinarith [mul_pos (by linarith : 0 < c ^ 2 + s.im) hpos]
  refine lt_of_lt_of_eq ?_ (matrixEqSum_14 _ x)
  exact key

private theorem expIdentity_233 (M d : ℕ) (m : arithmeticAbelianHeights g → ℤ) (t : arithmeticAbelianHeights g → ℂ) (s : ℂ) :
    expInProof_22 M d m (elimInProof_17 t s) = exp (2 * Real.pi * I * ∑ p, (m p : ℂ) * t p / (M : ℂ) ^ 2) *
      exp ((leRfl_4 m : ℂ) * (Real.pi * I * s / (M : ℂ) ^ 2)) := by
  have hsum : ∑ p, (m p : ℂ) * (t p + s * (arithmeticAbelianHeights_79 g p : ℂ)) / (M : ℂ) ^ 2 =
      ∑ p, (m p : ℂ) * t p / (M : ℂ) ^ 2 + s / (M : ℂ) ^ 2 * ∑ p, (m p : ℂ) * (arithmeticAbelianHeights_79 g p : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  simp only [expInProof_22, elimInProof_17, Option.elim, one_pow, one_mul]
  rw [hsum, sumEqLeRfl_2, ← exp_add]
  congr 1
  ring

private theorem expInProof_55 {M : ℕ} {δ : ℝ} (hδ : 0 < δ) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (hY : ∀ u : Fin g → ℝ, δ * ∑ j, u j ^ 2 ≤ u ⬝ᵥ τ.map Complex.im *ᵥ u)
    (a : CharZeroDerivationRankGermData g M) :
    ‖expInProof M τ a‖ ≤
      ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * δ) * ∑ j, (((a.1 j : ℕ) : ℝ) / M + 1 * n j) ^ 2) := by
  set b : Fin g → ℝ := fun j => ((a.1 j : ℕ) : ℝ) / M with hb
  set z : Fin g → ℂ := fun j => (0 : Fin g → ℂ) j + ((a.2 j : ℕ) : ℂ) / M with hz
  have hG : Summable fun n : Fin g → ℤ => Real.exp (-(Real.pi * δ) * ∑ j, (b j + 1 * n j) ^ 2) := by
    refine (prodGt_8 0 (mul_pos Real.pi_pos hδ) one_ne_zero 0 b).congr fun n => ?_
    simp
  have hs := prodGt_4 0 hτ b z
  have hle : ∀ n : Fin g → ℤ, ‖prodInProof 0 (fun j => n j + b j) * cexpInProof τ z fun j => n j + b j‖ ≤
      Real.exp (-(Real.pi * δ) * ∑ j, (b j + 1 * n j) ^ 2) := by
    intro n
    have hw : prodInProof (0 : Multiset (Fin g)) (fun j => (n j : ℝ) + b j) = 1 := by simp [prodInProof]
    have hzi : (fun j => (z j).im) = 0 := by
      funext j
      simp [hz]
    rw [hw, one_mul, expIdentity_15, hzi, dotProduct_zero, mul_zero, sub_zero, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_left (hY fun j => (n j : ℝ) + b j) Real.pi_pos.le
    have h2 : ∑ j, (b j + 1 * n j) ^ 2 = ∑ j, ((n j : ℝ) + b j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    nlinarith
  rw [expInProof, tsumCongrMultisetEq, prodCexp, prodCexp_2]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hle hG)

private theorem hasSumGtToNat {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℤ => if 0 ≤ n then r ^ n.toNat else r ^ (-n - 1).toNat) (2 * (1 - r)⁻¹) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  rw [two_mul]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert hg using 1
    funext k
    simp
  · convert hg using 1
    funext k
    have hk : ¬(0 : ℤ) ≤ -((k : ℤ) + 1) := by omega
    simp only [hk, ↓reduceIte]
    congr 1
    omega

private theorem expBound_43 {a b : ℝ} (ha : 0 < a) (hb0Impl : 0 ≤ b) (hb1 : b ≤ 1) (n : ℤ) :
    Real.exp (-a * (b + n) ^ 2) ≤
      if 0 ≤ n then Real.exp (-a) ^ n.toNat else Real.exp (-a) ^ (-n - 1).toNat := by
  have key : ∀ k : ℕ, (k : ℝ) ≤ |b + n| → Real.exp (-a * (b + n) ^ 2) ≤ Real.exp (-a) ^ k := by
    intro k hk
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero k
    have h2 : (k : ℝ) ^ 2 ≤ (b + n) ^ 2 := by
      rw [← sq_abs (b + n)]
      exact pow_le_pow_left₀ k.cast_nonneg hk 2
    nlinarith
  split_ifs with hn
  · refine key _ ?_
    have hc : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn
    have hnr : (0 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hc, abs_of_nonneg (by linarith)]
    linarith
  · refine key _ ?_
    have hn' : n ≤ -1 := by omega
    have hc : (((-n - 1).toNat : ℕ) : ℝ) = -n - 1 := by
      have h := Int.toNat_of_nonneg (show 0 ≤ -n - 1 by omega)
      exact_mod_cast h
    have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast hn'
    rw [hc, abs_of_nonpos (by linarith)]
    linarith

private theorem expBound_180 {a : ℝ} (ha : 0 < a) (b : Fin g → ℝ)
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) :
    ∑' n : Fin g → ℤ, Real.exp (-a * ∑ j, (b j + 1 * n j) ^ 2) ≤ (2 * (1 - Real.exp (-a))⁻¹) ^ g := by
  have hr0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hsum := hasSumGtToNat hr0 hr1
  have htermImpl : ∀ n : Fin g → ℤ, Real.exp (-a * ∑ j, (b j + 1 * n j) ^ 2) =
      ∏ j, Real.exp (-a * (b j + n j) ^ 2) := by
    intro n
    rw [← Real.exp_sum, Finset.mul_sum]
    simp only [one_mul]
  simp only [htermImpl]
  refine Real.tsum_le_of_sum_le (fun n => Finset.prod_nonneg fun j _ => (Real.exp_pos _).le) fun s => ?_
  set T : Finset ℤ := s.biUnion fun n => Finset.univ.image n with hT
  have hsub : s ⊆ Fintype.piFinset fun _ : Fin g => T := by
    intro n hn
    rw [Fintype.mem_piFinset]
    exact fun j => Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image_of_mem n (Finset.mem_univ j)⟩
  calc ∑ n ∈ s, ∏ j, Real.exp (-a * (b j + n j) ^ 2)
      ≤ ∑ n ∈ Fintype.piFinset (fun _ : Fin g => T), ∏ j, Real.exp (-a * (b j + n j) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
          Finset.prod_nonneg fun j _ => (Real.exp_pos _).le
    _ = ∏ j, ∑ k ∈ T, Real.exp (-a * (b j + k) ^ 2) :=
        (Finset.prod_univ_sum (fun _ => T) fun j k => Real.exp (-a * (b j + k) ^ 2)).symm
    _ ≤ ∏ _j : Fin g, 2 * (1 - Real.exp (-a))⁻¹ := by
        gcongr with j
        refine (Finset.sum_le_sum fun k _ => expBound_43 ha (hb j).1 (hb j).2 k).trans ?_
        refine sum_le_hasSum T (fun k _ => ?_) hsum
        split_ifs <;> positivity
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem expLeAdd_8 {a : ℝ} (ha : 0 < a) :
    2 * (1 - Real.exp (-a))⁻¹ ≤ 2 + 2 / a := by
  have he : Real.exp (-a) * (1 + a) ≤ 1 := by
    have h := Real.add_one_le_exp a
    have h2 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos (-a)]
  have hpos : 0 < 1 - Real.exp (-a) := by nlinarith [Real.exp_pos (-a)]
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  have h3 : (2 + 2 / a) * (1 - Real.exp (-a)) = 2 + 2 * (1 - Real.exp (-a) * (1 + a)) / a := by
    field_simp
    ring
  have h4 : 0 ≤ 2 * (1 - Real.exp (-a) * (1 + a)) / a := div_nonneg (by linarith) ha.le
  rw [h3]
  linarith

private theorem expLePow_36 {M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (a : CharZeroDerivationRankGermData g M) :
    ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * (c ^ 2 / 2)) * ∑ j, (((a.1 j : ℕ) : ℝ) / M + 1 * n j) ^ 2) ≤
      (2 + 2 / c ^ 2) ^ g := by
  have ha : 0 < Real.pi * (c ^ 2 / 2) := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hb : ∀ j, 0 ≤ ((a.1 j : ℕ) : ℝ) / M ∧ ((a.1 j : ℕ) : ℝ) / M ≤ 1 := by
    intro j
    refine ⟨by positivity, (div_le_one hMr).2 ?_⟩
    exact_mod_cast (a.1 j).isLt.le
  have hr1 : Real.exp (-(Real.pi * (c ^ 2 / 2))) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hr : 0 ≤ 2 * (1 - Real.exp (-(Real.pi * (c ^ 2 / 2))))⁻¹ :=
    mul_nonneg zero_le_two (inv_nonneg.2 (sub_nonneg.2 hr1.le))
  refine (expBound_180 ha _ hb).trans (pow_le_pow_left₀ hr ?_ g)
  refine (expLeAdd_8 ha).trans ?_
  have hc2Impl : 0 < c ^ 2 := by positivity
  have h : c ^ 2 ≤ Real.pi * (c ^ 2 / 2) := by nlinarith [Real.pi_gt_three]
  have := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 2 by norm_num) hc2Impl h
  linarith

private theorem logBound_498 {g M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M) (hA : FactorialCondition_2 g c M)
    (H : subalgebraOpens g) (B e : ℕ) (S : ℝ) (x₀ : opensInProof g) (hH : LeRflOpensCondition ⊤ M H)
    (hB : ∀ d m, leRfl_4 m < B → toFunCard M d m H = 0) (hx₀ : x₀.1 none = 1)
    (hS : SiegelCondition c (matrixInProof_68 x₀.1)) (hNeInProof : H.1 x₀ ≠ 0)
    (hlowImpl : S / 2 * ‖fun a => (expInProof_5 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖)
    (hupImpl : ∀ (s : ℂ) (hs : elimInProof_17 (fun p => x₀.1 (some p)) s ∈ opensInProof g),
      ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (expInProof_5 M a).1 ⟨_, hs⟩‖ ^ e) :
    (B : ℝ) ≤ (Real.log 2 + |Real.log ((2 + 2 / c ^ 2) ^ g / (1 / 2))|) /
      (Real.pi / (M : ℝ) ^ 2 * (c ^ 2 / 2)) * (e + 1) := by
  set c₀ : ℝ := 1 / 2 with expLtExp
  have hc₀ : 0 < c₀ := by rw [expLtExp]; norm_num
  have hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelCondition c τ → ∃ a : CharZeroDerivationRankGermData g M, c₀ ≤ ‖expInProof M τ a‖ :=
    normBoundInProof_28 hM hA
  have naturalInProof_41 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hMC : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hM.ne')
  have hc2Impl : 0 < c ^ 2 := pow_pos hc 2
  have hδ : 0 < c ^ 2 / 2 := by positivity
  set A : ℝ := (2 + 2 / c ^ 2) ^ g with hA
  have hOneLePowIdentity_5 : 1 ≤ A := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 2 / c ^ 2 by positivity])
  set ℓ : ℝ := Real.pi / (M : ℝ) ^ 2 * (c ^ 2 / 2) with hℓ
  have hValueNonneg_25 : 0 < ℓ := by positivity
  set t₀ : arithmeticAbelianHeights g → ℂ := fun p => x₀.1 (some p) with ht₀
  have hS' : SiegelCondition c (matrixInProof_117 t₀) := hS
  have hmem : ∀ s : ℂ, -c ^ 2 < s.im → elimInProof_17 t₀ s ∈ opensInProof g := fun s hs => elimMemOpens_2 hc hS' hs
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, ∀ s, Q s = exp (Real.pi * I * s / (M : ℂ) ^ 2) := ⟨_, fun s => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ × (arithmeticAbelianHeights g → ℤ) → ℕ, ∀ q, k q = (leRfl_4 q.2 - B).toNat :=
    ⟨_, fun q => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ × (arithmeticAbelianHeights g → ℤ) → ℂ, ∀ q, u q =
      toFunCard M q.1 q.2 H * exp (2 * Real.pi * I * ∑ p, (q.2 p : ℂ) * t₀ p / (M : ℂ) ^ 2) :=
    ⟨_, fun q => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun w => ∑' q, u q * w ^ k q := ⟨_, rfl⟩
  have hNormEqExp : ∀ s, ‖Q s‖ = Real.exp (Real.pi / (M : ℝ) ^ 2 * -s.im) := by
    intro s
    rw [hQ, Complex.norm_exp]
    congr 1
    have h : Real.pi * I * s / (M : ℂ) ^ 2 = ((Real.pi / (M : ℝ) ^ 2 : ℝ) : ℂ) * (I * s) := by
      push_cast
      ring
    rw [h, Complex.re_ofReal_mul, Complex.I_mul_re]
  have htermImpl : ∀ s q, toFunCard M q.1 q.2 H * expInProof_22 M q.1 q.2 (elimInProof_17 t₀ s) =
      Q s ^ B * (u q * Q s ^ k q) := by
    intro s q
    rw [expIdentity_233, hu, hQ]
    by_cases hq : toFunCard M q.1 q.2 H = 0
    · simp [hq]
    have htrImpl : (B : ℤ) ≤ leRfl_4 q.2 := by
      by_contra h
      exact hq (hB _ _ (not_le.1 h))
    have hz : leRfl_4 q.2 = (B : ℤ) + (k q : ℤ) := by
      rw [hk]
      omega
    have hc' : (leRfl_4 q.2 : ℂ) = (B : ℂ) + (k q : ℂ) := by
      rw [hz]
      push_cast
      ring
    rw [hc', add_mul, exp_add, exp_nat_mul, exp_nat_mul]
    ring
  have hExpLtExp : ∀ s (hs : -c ^ 2 < s.im),
      HasSum (fun q => Q s ^ B * (u q * Q s ^ k q)) (H.1 ⟨_, hmem s hs⟩) ∧
        Summable fun q => ‖Q s ^ B * (u q * Q s ^ k q)‖ := by
    intro s hs
    have h := hH.normGt_2 hM ⟨elimInProof_17 t₀ s, hmem s hs⟩
    refine ⟨?_, ?_⟩
    · convert h.1 using 1
      funext q
      exact (htermImpl s q).symm
    · convert h.2 using 1
      funext q
      exact congrArg _ (htermImpl s q).symm
  have hvalImpl : ∀ s (hs : -c ^ 2 < s.im), H.1 ⟨_, hmem s hs⟩ = Q s ^ B * f (Q s) := by
    intro s hs
    rw [← (hExpLtExp s hs).1.tsum_eq, tsum_mul_left, hf]
  set s₁ : ℂ := ((-(3 / 4 * c ^ 2) : ℝ) : ℂ) * I with hs₁
  have hPowIdentity_751 : s₁.im = -(3 / 4 * c ^ 2) := by
    simp only [hs₁, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one,
      mul_zero, add_zero]
  have hs₁ : -c ^ 2 < s₁.im := by rw [hPowIdentity_751]; linarith
  have kInProof : 0 < ‖Q s₁‖ := by rw [hNormEqExp]; exact Real.exp_pos _
  have hRStrictBound_2 : Real.exp ℓ < ‖Q s₁‖ := by
    rw [hNormEqExp, hPowIdentity_751, Real.exp_lt_exp, hℓ]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hsuImpl : Summable fun q => ‖u q‖ * ‖Q s₁‖ ^ k q := by
    refine ((hExpLtExp s₁ hs₁).2.mul_left (‖Q s₁‖ ^ B)⁻¹).congr fun q => ?_
    have hB0 : ‖Q s₁‖ ^ B ≠ 0 := (pow_pos kInProof B).ne'
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    field_simp
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 ‖Q s₁‖) := by
    rw [hf]
    refine differentiableOn_tsum_of_summable_norm hsuImpl (fun q => by fun_prop) Metric.isOpen_ball
      fun q w hw => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le _)
      (norm_nonneg _)
  have hm0 : -c ^ 2 < (0 : ℂ).im := by rw [Complex.zero_im]; linarith
  have hSuccIdentity_3 : (⟨elimInProof_17 t₀ 0, hmem 0 hm0⟩ : opensInProof g) = x₀ := by
    apply Subtype.ext
    funext i
    cases i with
    | none => exact hx₀.symm
    | some p => simp [elimInProof_17, ht₀]
  have hAevalGtElim : Q 0 = 1 := by rw [hQ]; simp
  have hDetDistinct : H.1 x₀ = f 1 := by
    have h := hvalImpl 0 hm0
    rwa [hSuccIdentity_3, hAevalGtElim, one_pow, one_mul] at h
  have hCoeffEqBy_3 : ‖H.1 x₀‖ ≤ S * ‖fun a => (expInProof_5 M a).1 x₀‖ ^ e := by
    have h := hupImpl 0 (hmem 0 hm0)
    rwa [hSuccIdentity_3] at h
  have hSPos : 0 < S := by
    have realInProof_46 : 0 < ‖H.1 x₀‖ := norm_pos_iff.2 hNeInProof
    by_contra hS0
    push Not at hS0
    nlinarith [pow_nonneg (norm_nonneg (fun a => (expInProof_5 M a).1 x₀)) e]
  have hExpEqBy_19 : c₀ ≤ ‖fun a => (expInProof_5 M a).1 x₀‖ := by
    obtain ⟨a, ha⟩ := hθ (matrixInProof_68 x₀.1) hS
    calc c₀ ≤ ‖expInProof M (matrixInProof_68 x₀.1) a‖ := ha
      _ = ‖(expInProof_5 M a).1 x₀‖ := by rw [expEqMatrix, hx₀, one_mul]
      _ ≤ _ := norm_le_pi_norm (fun a => (expInProof_5 M a).1 x₀) a
  have hPowBound_144 : ∀ s (hs : -c ^ 2 < s.im), -(c ^ 2 / 2) ≤ s.im →
      ‖fun a => (expInProof_5 M a).1 ⟨elimInProof_17 t₀ s, hmem s hs⟩‖ ≤ A := by
    intro s hs hs2Impl
    have hA0Impl : 0 ≤ A := zero_le_one.trans hOneLePowIdentity_5
    refine (pi_norm_le_iff_of_nonneg hA0Impl).2 fun a => ?_
    rw [expEqMatrix, show (⟨elimInProof_17 t₀ s, hmem s hs⟩ : opensInProof g).1 none = 1 from rfl, one_mul]
    have hY : ∀ v : Fin g → ℝ, c ^ 2 / 2 * ∑ j, v j ^ 2 ≤
        v ⬝ᵥ (matrixInProof_68 (elimInProof_17 t₀ s)).map Complex.im *ᵥ v := by
      intro v
      rw [matrixEqSum_26]
      have h1 := sumBound_197 hc hS' v
      have h2 : 0 ≤ ∑ j, v j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      nlinarith [mul_nonneg (by linarith : 0 ≤ s.im + c ^ 2 / 2) h2]
    refine (expInProof_55 hδ (hmem s hs) hY a).trans ?_
    exact expLePow_36 hc hM a
  have hr0 : 0 < Real.exp ℓ := Real.exp_pos ℓ
  have hr1 : 1 < Real.exp ℓ := by
    have h := Real.exp_lt_exp.2 hValueNonneg_25
    rwa [Real.exp_zero] at h
  have hmax : ‖f 1‖ ≤ S * A ^ e / Real.exp ℓ ^ B := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball ?_ (fun w hw => ?_)
      (subset_closure (mem_ball_zero_iff.2 (by rw [norm_one]; exact hr1) : (1 : ℂ) ∈ Metric.ball 0 (Real.exp ℓ)))
    · refine DifferentiableOn.diffContOnCl (hdiff.mono ?_)
      rw [closure_ball (0 : ℂ) hr0.ne']
      exact Metric.closedBall_subset_ball hRStrictBound_2
    rw [frontier_ball (0 : ℂ) hr0.ne', mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hw
      linarith
    set s : ℂ := -(I * log w) * (((M : ℝ) ^ 2 / Real.pi : ℝ) : ℂ) with hsdef
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hQs : Q s = w := by
      rw [hQ, hsdef]
      have h : Real.pi * I * (-(I * log w) * (((M : ℝ) ^ 2 / Real.pi : ℝ) : ℂ)) / (M : ℂ) ^ 2 = log w := by
        push_cast
        calc (Real.pi : ℂ) * I * (-(I * log w) * ((M : ℂ) ^ 2 / Real.pi)) / (M : ℂ) ^ 2
            = -(I * I) * log w * ((Real.pi : ℂ) / Real.pi) * ((M : ℂ) ^ 2 / (M : ℂ) ^ 2) := by ring
          _ = log w := by rw [I_mul_I, div_self hπ, div_self hMC]; ring
      rw [h, exp_log hw0]
    have mvPolynomialInProof_1025 : s.im = -(c ^ 2 / 2) := by
      rw [hsdef]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.neg_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.log_re, hw, Real.log_exp, hℓ]
      field_simp
    have hs : -c ^ 2 < s.im := by rw [mvPolynomialInProof_1025]; linarith
    have hvImpl := hvalImpl s hs
    rw [hQs] at hvImpl
    rw [le_div_iff₀ (pow_pos hr0 B)]
    calc ‖f w‖ * Real.exp ℓ ^ B = ‖H.1 ⟨elimInProof_17 t₀ s, hmem s hs⟩‖ := by
          rw [hvImpl, norm_mul, norm_pow, hw, mul_comm]
      _ ≤ S * ‖fun a => (expInProof_5 M a).1 ⟨elimInProof_17 t₀ s, hmem s hs⟩‖ ^ e := hupImpl s (hmem s hs)
      _ ≤ S * A ^ e := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hPowBound_144 s hs mvPolynomialInProof_1025.ge) e) hSPos.le
  have key : S / 2 * c₀ ^ e ≤ S * A ^ e / Real.exp ℓ ^ B :=
    calc S / 2 * c₀ ^ e ≤ S / 2 * ‖fun a => (expInProof_5 M a).1 x₀‖ ^ e :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀.le hExpEqBy_19 e) (by positivity)
      _ ≤ ‖H.1 x₀‖ := hlowImpl
      _ = ‖f 1‖ := by rw [hDetDistinct]
      _ ≤ _ := hmax
  rw [le_div_iff₀ (pow_pos hr0 B)] at key
  have key2Impl : c₀ ^ e * Real.exp ℓ ^ B ≤ 2 * A ^ e := by
    have h3 : S / 2 * (c₀ ^ e * Real.exp ℓ ^ B) ≤ S / 2 * (2 * A ^ e) := by linarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hA1 : 0 < A := lt_of_lt_of_le one_pos hOneLePowIdentity_5
  have differentiableOnEqExp := Real.log_le_log (by positivity) key2Impl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_exp] at differentiableOnEqExp
  have hL : Real.log (A / c₀) = Real.log A - Real.log c₀ := Real.log_div hA1.ne' hc₀.ne'
  rw [div_mul_eq_mul_div, le_div_iff₀ hValueNonneg_25]
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have habs := le_abs_self (Real.log (A / c₀))
  have hAbsNonnegIdentity_7 := abs_nonneg (Real.log (A / c₀))
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  nlinarith [mul_le_mul_of_nonneg_left habs he, mul_nonneg h2 he, mul_nonneg hAbsNonnegIdentity_7 he]

theorem expDistinct_3 {g M : ℕ} {c : ℝ} (hc : 0 < c) (hM : 0 < M)
    (hA : FactorialCondition_2 g c M) : ∃ C : ℝ,
    ∀ (H : subalgebraOpens g) (B e : ℕ) (S : ℝ) (x₀ : opensInProof g), LeRflOpensCondition ⊤ M H →
      (∀ d m, leRfl_4 m < B → toFunCard M d m H = 0) → x₀.1 none = 1 →
      SiegelCondition c (matrixInProof_68 x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (expInProof_5 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : elimInProof_17 (fun p => x₀.1 (some p)) s ∈ opensInProof g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (expInProof_5 M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1) :=
  ⟨_, fun H B e S x₀ hH hB hx₀ hS hNeInProof hlowImpl hupImpl =>
    logBound_498 hc hM hA H B e S x₀ hH hB hx₀ hS hNeInProof hlowImpl hupImpl⟩

def arithmeticAbelianHeights_13 (g M : ℕ) : ℕ :=
  (1 + 2 * M ^ (2 * g) * (2 + 2 * arithmeticAbelianHeights_20 g ^ 2) ^ g) * M ^ 2 * arithmeticAbelianHeights_20 g ^ 2 + 1

private theorem logBound_505 (g : ℕ) {M : ℕ} (hM : 0 < M) :
    (Real.log 2 + |Real.log ((2 + 2 / (1 / (arithmeticAbelianHeights_20 g : ℝ)) ^ 2) ^ g / (1 / 2))|) /
      (Real.pi / (M : ℝ) ^ 2 * ((1 / (arithmeticAbelianHeights_20 g : ℝ)) ^ 2 / 2)) ≤ (arithmeticAbelianHeights_13 g M : ℝ) := by
  have hD : (0 : ℝ) < arithmeticAbelianHeights_20 g := Nat.cast_pos.2 (valuePos_89 g)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hc : 2 / (1 / (arithmeticAbelianHeights_20 g : ℝ)) ^ 2 = 2 * (arithmeticAbelianHeights_20 g : ℝ) ^ 2 := by
    field_simp
  have hl : Real.pi / (M : ℝ) ^ 2 * ((1 / (arithmeticAbelianHeights_20 g : ℝ)) ^ 2 / 2) =
      Real.pi / (2 * ((M : ℝ) ^ 2 * (arithmeticAbelianHeights_20 g : ℝ) ^ 2)) := by
    field_simp
  rw [hc, hl, div_div_eq_mul_div, div_le_iff₀ Real.pi_pos]
  set X : ℝ := (M : ℝ) ^ 2 * (arithmeticAbelianHeights_20 g : ℝ) ^ 2 with hX
  set A : ℝ := (2 + 2 * (arithmeticAbelianHeights_20 g : ℝ) ^ 2) ^ g with hA
  have hClosedBallMembership : 0 < X := by positivity
  have hA1 : 1 ≤ A := one_le_pow₀ (by nlinarith [sq_nonneg (arithmeticAbelianHeights_20 g : ℝ)])
  have hP : 1 ≤ (M : ℝ) ^ (2 * g) := one_le_pow₀ (by exact_mod_cast hM)
  have hExpIdentity_9 : A / (1 / 2) = 2 * A := by ring
  have hLogNonneg : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have hLogLeAdd_3 : Real.log (2 * A) ≤ 2 * A - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [hExpIdentity_9, abs_of_nonneg hLogNonneg]
  have hvImpl : (arithmeticAbelianHeights_13 g M : ℝ) = (1 + 2 * (M : ℝ) ^ (2 * g) * A) * X + 1 := by
    simp only [arithmeticAbelianHeights_13, hA, hX]
    push_cast
    ring
  rw [hvImpl]
  have absoluteValueInProof_13 : A ≤ (M : ℝ) ^ (2 * g) * A := le_mul_of_one_le_left (by linarith) hP
  have hR : 0 ≤ (1 + 2 * (M : ℝ) ^ (2 * g) * A) * X + 1 := by positivity
  nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * A - (Real.log 2 + Real.log (2 * A))) hClosedBallMembership.le,
    mul_nonneg (by linarith [Real.pi_gt_three] : 0 ≤ Real.pi - 3) hR, mul_le_mul_of_nonneg_right absoluteValueInProof_13 hClosedBallMembership.le]

theorem expDistinct_4 {g M : ℕ} (hM : 0 < M) (hA : FactorialCondition_2 g (1 / arithmeticAbelianHeights_20 g) M) :
    ∀ (H : subalgebraOpens g) (B e : ℕ) (S : ℝ) (x₀ : opensInProof g), LeRflOpensCondition ⊤ M H →
      (∀ d m, leRfl_4 m < B → toFunCard M d m H = 0) → x₀.1 none = 1 →
      SiegelCondition (1 / arithmeticAbelianHeights_20 g) (matrixInProof_68 x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (expInProof_5 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : elimInProof_17 (fun p => x₀.1 (some p)) s ∈ opensInProof g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (expInProof_5 M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ arithmeticAbelianHeights_13 g M * (e + 1) :=
  fun H B e S x₀ hH hB hx₀ hS hNeInProof hlowImpl hupImpl =>
    (logBound_498 (one_div_pos.2 (Nat.cast_pos.2 (valuePos_89 g))) hM hA H B e S x₀ hH hB hx₀ hS hNeInProof
      hlowImpl hupImpl).trans (mul_le_mul_of_nonneg_right (logBound_505 g hM) (by positivity))

theorem expDistinct_7 (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → ∃ C : ℝ,
    ∀ (H : subalgebraOpens g) (B e : ℕ) (S : ℝ) (x₀ : opensInProof g), LeRflOpensCondition ⊤ M H →
      (∀ d m, leRfl_4 m < B → toFunCard M d m H = 0) → x₀.1 none = 1 →
      SiegelCondition c (matrixInProof_68 x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (expInProof_5 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : elimInProof_17 (fun p => x₀.1 (some p)) s ∈ opensInProof g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (expInProof_5 M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1) := by
  obtain ⟨M₀, hOneBound_23⟩ := existsFactorialCondition g hc
  exact ⟨M₀, fun M hM hM0Impl => expDistinct_3 hc hM0Impl (hOneBound_23 M hM)⟩

end Arithmetic.AbelianHeights
