module
public import P.ThetaIntegralModels.ThetaConstants.ProdGt
public import P.ThetaIntegralModels.ThetaConstants.GSortEquiv
public import P.ThetaIntegralModels.ThetaConstants.ExpLePow

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem sumIdentity_504 (A : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) :
    x ⬝ᵥ A *ᵥ x = ∑ i, ∑ j, A i j * x i * x j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem cexpEqExp_7 (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) :
    ‖cexpInProof τ 0 u‖ = Real.exp (-Real.pi * (u ⬝ᵥ τ.map Complex.im *ᵥ u)) := by
  rw [expIdentity_15]
  congr 1
  simp [dotProduct]

private theorem powBoundInProof_346 (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | h
  · simp
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h
  nlinarith [sq_abs (n : ℝ), mul_nonneg (abs_nonneg (n : ℝ)) (sub_nonneg.mpr h1)]

private theorem sumBound_168 {k : Fin g → ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ ∑ j, (k j : ℝ) ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hi' : k i ≠ 0 := by simpa using hi
  have h1 : (1 : ℝ) ≤ (k i : ℝ) ^ 2 :=
    (powBoundInProof_346 (k i)).trans' (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi')
  exact h1.trans (Finset.single_le_sum (f := fun j => (k j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i))

private theorem normLeMultiset (s : Multiset (Fin g)) (hs : s.card ≤ 2) (u : Fin g → ℝ) {B : ℝ}
    (hB : 1 ≤ B) (hu : ∀ j, |u j| ≤ B) : ‖prodInProof s u‖ ≤ B ^ 2 := by
  have hB0 : 0 ≤ B := by linarith
  rcases (by omega : s.card = 0 ∨ s.card = 1 ∨ s.card = 2) with h | h | h
  · rw [Multiset.card_eq_zero] at h
    subst h
    simp only [prodInProof, Multiset.map_zero, Multiset.prod_zero, norm_one]
    nlinarith
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h
    simp only [prodInProof, Multiset.map_singleton, Multiset.prod_singleton, Complex.norm_real,
      Real.norm_eq_abs]
    nlinarith [hu a]
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp h
    simp only [prodInProof, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [sq]
    exact mul_le_mul (hu a) (hu b) (abs_nonneg _) hB0

private theorem sumLeAdd_12 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelCondition c τ) {M : ℝ} (hM : 4 * g ≤ c ^ 2 * M ^ 2) {w : Fin g → ℝ} (hw : ∀ j, |M * w j| ≤ 1)
    (k : Fin g → ℤ) :
    w ⬝ᵥ τ.map Complex.im *ᵥ w + c ^ 2 * M ^ 2 / 2 * ∑ j, (k j : ℝ) ^ 2 ≤
      (fun j => w j + M * k j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => w j + M * k j := by
  obtain ⟨⟨hsym, -⟩, hlowImpl, hdiag, hoff⟩ := hτ
  set Y := τ.map Complex.im with hY
  have hYLeS : ∀ i j, Y i j = Y j i := fun i j => by simp [hY, hsym.apply i j]
  have hoff' : ∀ i j, c * |Y i j| ≤ Y j j := fun i j => by
    rw [hYLeS i j]
    simpa [hY] using hoff j i
  have hHdiagIdentity : ∀ j, c ≤ Y j j := fun j => by simpa [hY] using hdiag j
  have hValuationEqBy_4 : c * ∑ j, Y j j * (k j : ℝ) ^ 2 ≤ (fun j => (k j : ℝ)) ⬝ᵥ Y *ᵥ fun j => (k j : ℝ) := hlowImpl _
  rw [sumIdentity_504] at hValuationEqBy_4
  rw [sumIdentity_504, sumIdentity_504]
  set D := ∑ j, Y j j * (k j : ℝ) ^ 2 with hD
  have hexpImpl : ∑ i, ∑ j, Y i j * (w i + M * k i) * (w j + M * k j) =
      ∑ i, ∑ j, Y i j * w i * w j + M ^ 2 * ∑ i, ∑ j, Y i j * (k i : ℝ) * k j +
        ∑ i, ∑ j, Y i j * (M * w i * k j + k i * (M * w j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have htermImpl : ∀ i j, -(Y j j * (k j : ℝ) ^ 2 + Y i i * (k i : ℝ) ^ 2) ≤
      c * (Y i j * (M * w i * k j + k i * (M * w j))) := fun i j => by
    have h1 : |c * (Y i j * (M * w i) * k j)| ≤ Y j j * (k j : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc]
      calc c * (|Y i j| * |M * w i| * |(k j : ℝ)|) ≤ c * (|Y i j| * 1 * |(k j : ℝ)|) := by
            gcongr
            exact hw i
        _ = (c * |Y i j|) * |(k j : ℝ)| := by ring
        _ ≤ Y j j * (k j : ℝ) ^ 2 :=
            mul_le_mul (hoff' i j) (powBoundInProof_346 _) (abs_nonneg _) (hc.le.trans (hHdiagIdentity j))
    have h2 : |c * (Y i j * k i * (M * w j))| ≤ Y i i * (k i : ℝ) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc]
      calc c * (|Y i j| * |(k i : ℝ)| * |M * w j|) ≤ c * (|Y i j| * |(k i : ℝ)| * 1) := by
            gcongr
            exact hw j
        _ = (c * |Y i j|) * |(k i : ℝ)| := by ring
        _ ≤ Y i i * (k i : ℝ) ^ 2 :=
            mul_le_mul (hoff i j) (powBoundInProof_346 _) (abs_nonneg _) (hc.le.trans (hHdiagIdentity i))
    have e : c * (Y i j * (M * w i * k j + k i * (M * w j))) =
        c * (Y i j * (M * w i) * k j) + c * (Y i j * k i * (M * w j)) := by ring
    rw [e]
    linarith [neg_abs_le (c * (Y i j * (M * w i) * k j)), neg_abs_le (c * (Y i j * k i * (M * w j)))]
  have hPowIdentity_9 : -(2 * g * D) ≤ c * ∑ i, ∑ j, Y i j * (M * w i * k j + k i * (M * w j)) := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => htermImpl i j
    have hl : ∑ i : Fin g, ∑ j : Fin g, -(Y j j * (k j : ℝ) ^ 2 + Y i i * (k i : ℝ) ^ 2) =
        -(2 * g * D) := by
      simp only [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD, Finset.mul_sum]
      simp only [← Finset.mul_sum]
      ring
    rw [hl] at hsum
    simpa only [Finset.mul_sum] using hsum
  have hExpIdentity_13 : c * ∑ j, (k j : ℝ) ^ 2 ≤ D := by
    rw [hD, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hHdiagIdentity j) (sq_nonneg _)
  have hD0 : 0 ≤ D := (mul_nonneg hc.le (Finset.sum_nonneg fun j _ => sq_nonneg _)).trans hExpIdentity_13
  rw [hexpImpl]
  have key : c * (c ^ 2 * M ^ 2 / 2 * ∑ j, (k j : ℝ) ^ 2) ≤
      c * (M ^ 2 * ∑ i, ∑ j, Y i j * (k i : ℝ) * k j +
        ∑ i, ∑ j, Y i j * (M * w i * k j + k i * (M * w j))) := by
    have hg : 0 ≤ c ^ 2 * M ^ 2 / 2 - 2 * g := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hValuationEqBy_4 (by positivity : (0 : ℝ) ≤ c * M ^ 2), mul_nonneg hD0 hg,
      mul_le_mul_of_nonneg_right hExpIdentity_13 (by positivity : (0 : ℝ) ≤ c ^ 2 * M ^ 2 / 2)]
  have := le_of_mul_le_mul_left key hc
  linarith

private theorem summableExp_8 {c δ A S : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hA : A = Real.pi * c ^ 2 / 2)
    (hS : S = ∑' k : Fin g → ℤ, Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|)) {M : ℕ}
    (hM' : 1 + 4 * g / c ^ 2 + 48 * S / (A ^ 3 * δ) ≤ (M : ℝ)) : MatrixMultisetCondition g c δ M := by
  intro τ hτ v hvImpl s hs
  have hA0Impl : 0 < A := by rw [hA]; positivity
  have hT : Summable fun k : Fin g → ℤ =>
      Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|) :=
    (prodGt_8 (g := g) 0 (half_pos hA0Impl) one_ne_zero 2 0).congr fun k => by simp
  have hS0 : 0 ≤ S := hS ▸ tsum_nonneg fun k => (Real.exp_pos _).le
  have h1 : 0 ≤ 4 * (g : ℝ) / c ^ 2 := by positivity
  have h2 : 0 ≤ 48 * S / (A ^ 3 * δ) := by positivity
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0Impl : (0 : ℝ) < M := by linarith
  have hMulEqOne_2 : (M : ℝ) ≤ M ^ 2 := by nlinarith
  have hg : 4 * (g : ℝ) ≤ c ^ 2 * M ^ 2 := by
    have h : 4 * (g : ℝ) / c ^ 2 ≤ M ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hPowEqBy_295 : 48 * S ≤ A ^ 3 * δ * M ^ 2 := by
    have h : 48 * S / (A ^ 3 * δ) ≤ M ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  set w : Fin g → ℝ := fun j => (v j : ℝ) / M with hw
  have hWMemM : ∀ j, |(M : ℝ) * w j| ≤ 1 := fun j => by
    simp only [hw]
    rw [mul_div_cancel₀ _ hM0Impl.ne']
    exact_mod_cast hvImpl j
  have hw1 : ∀ j, |w j| ≤ 1 := fun j => by
    have h := hWMemM j
    rw [abs_mul, abs_of_pos hM0Impl] at h
    nlinarith [abs_nonneg (w j)]
  have hsplit := (prodGt_17 s (by exact_mod_cast hM0Impl) hτ.1 w 0).of_norm.tsum_eq_add_tsum_ite 0
  have h0 : (prodInProof s (fun j => w j + (M : ℝ) * ((0 : Fin g → ℤ) j : ℝ)) *
      cexpInProof τ 0 fun j => w j + (M : ℝ) * ((0 : Fin g → ℤ) j : ℝ)) =
      prodInProof s w * cexpInProof τ 0 w := by simp
  rw [show prodCexp_3 s M τ w 0 = _ from hsplit, h0, add_sub_cancel_left]
  have hbound : ∀ k : Fin g → ℤ,
      ‖if k = 0 then 0 else prodInProof s (fun j => w j + (M : ℝ) * k j) *
          cexpInProof τ 0 fun j => w j + (M : ℝ) * k j‖ ≤
        ‖cexpInProof τ 0 w‖ * M ^ 2 * Real.exp (-(A * M ^ 2 / 2)) *
          Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|) := by
    intro k
    split_ifs with hk
    · rw [norm_zero]
      positivity
    have hk1Impl := sumBound_168 hk
    have ha0 : 0 ≤ ∑ j, |(k j : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hB : ∀ j, |w j + M * k j| ≤ M * Real.exp (∑ j, |(k j : ℝ)|) := fun j => by
      have hkj : |(k j : ℝ)| ≤ ∑ j, |(k j : ℝ)| :=
        Finset.single_le_sum (f := fun j => |(k j : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      calc |w j + M * k j| ≤ |w j| + |(M : ℝ) * k j| := abs_add_le _ _
        _ = |w j| + M * |(k j : ℝ)| := by rw [abs_mul, abs_of_pos hM0Impl]
        _ ≤ M * (1 + ∑ j, |(k j : ℝ)|) := by
            nlinarith [hw1 j, mul_le_mul_of_nonneg_left hkj hM0Impl.le]
        _ ≤ M * Real.exp (∑ j, |(k j : ℝ)|) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (∑ j, |(k j : ℝ)|)]) hM0Impl.le
    have hB1 : 1 ≤ M * Real.exp (∑ j, |(k j : ℝ)|) := one_le_mul_of_one_le_of_one_le hM1 (Real.one_le_exp ha0)
    have hwt := normLeMultiset s hs _ hB1 hB
    have hgr := sumLeAdd_12 hc hτ hg hWMemM k
    have intermediateFieldAdjoin_53 : ‖cexpInProof τ 0 fun j => w j + M * k j‖ ≤
        ‖cexpInProof τ 0 w‖ * Real.exp (-(A * M ^ 2 * ∑ j, (k j : ℝ) ^ 2)) := by
      rw [cexpEqExp_7, cexpEqExp_7, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [hA]
      nlinarith [mul_le_mul_of_nonneg_left hgr Real.pi_pos.le]
    calc ‖prodInProof s (fun j => w j + (M : ℝ) * k j) * cexpInProof τ 0 fun j => w j + (M : ℝ) * k j‖
        = ‖prodInProof s (fun j => w j + (M : ℝ) * k j)‖ * ‖cexpInProof τ 0 fun j => w j + (M : ℝ) * k j‖ :=
          norm_mul _ _
      _ ≤ (M * Real.exp (∑ j, |(k j : ℝ)|)) ^ 2 *
          (‖cexpInProof τ 0 w‖ * Real.exp (-(A * M ^ 2 * ∑ j, (k j : ℝ) ^ 2))) :=
          mul_le_mul hwt intermediateFieldAdjoin_53 (norm_nonneg _) (by positivity)
      _ = ‖cexpInProof τ 0 w‖ * M ^ 2 *
          Real.exp (2 * ∑ j, |(k j : ℝ)| + -(A * M ^ 2 * ∑ j, (k j : ℝ) ^ 2)) := by
          rw [Real.exp_add, two_mul, Real.exp_add]
          ring
      _ ≤ ‖cexpInProof τ 0 w‖ * M ^ 2 *
          Real.exp (-(A * M ^ 2 / 2) + (-(A / 2) * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [mul_nonneg hA0Impl.le (mul_nonneg (sq_nonneg (M : ℝ)) (sub_nonneg.mpr hk1Impl)),
            mul_nonneg hA0Impl.le (mul_nonneg (by linarith : (0 : ℝ) ≤ ∑ j, (k j : ℝ) ^ 2)
              (by nlinarith : (0 : ℝ) ≤ M ^ 2 - 1))]
      _ = _ := by
          rw [Real.exp_add]
          ring
  have hRangeEqInfinitePlace := hT.mul_left (‖cexpInProof τ 0 w‖ * M ^ 2 * Real.exp (-(A * M ^ 2 / 2)))
  have hsn := hRangeEqInfinitePlace.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  refine (norm_tsum_le_tsum_norm hsn).trans ((Summable.tsum_le_tsum hbound hsn hRangeEqInfinitePlace).trans ?_)
  rw [tsum_mul_left, ← hS]
  have hx : 0 ≤ A * M ^ 2 / 2 := by positivity
  have hexpImpl : (A * M ^ 2 / 2) ^ 3 ≤ 6 * Real.exp (A * M ^ 2 / 2) := by
    have h := Real.pow_div_factorial_le_exp _ hx 3
    norm_num [Nat.factorial] at h
    linarith
  have he : Real.exp (A * M ^ 2 / 2) * Real.exp (-(A * M ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h6Impl : (A * M ^ 2 / 2) ^ 3 * Real.exp (-(A * M ^ 2 / 2)) ≤ 6 := by
    nlinarith [mul_le_mul_of_nonneg_right hexpImpl (Real.exp_pos (-(A * M ^ 2 / 2))).le]
  have key : M ^ 4 * Real.exp (-(A * M ^ 2 / 2)) * S ≤ δ := by
    have h : A ^ 3 * M ^ 2 * (M ^ 4 * Real.exp (-(A * M ^ 2 / 2)) * S) ≤ A ^ 3 * M ^ 2 * δ :=
      calc A ^ 3 * M ^ 2 * (M ^ 4 * Real.exp (-(A * M ^ 2 / 2)) * S)
          = 8 * ((A * M ^ 2 / 2) ^ 3 * Real.exp (-(A * M ^ 2 / 2))) * S := by ring
        _ ≤ 8 * 6 * S := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6Impl (by norm_num)) hS0
        _ ≤ A ^ 3 * M ^ 2 * δ := by linarith
    exact le_of_mul_le_mul_left h (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc ‖cexpInProof τ 0 w‖ * M ^ 2 * Real.exp (-(A * M ^ 2 / 2)) * S * M ^ 2
      = ‖cexpInProof τ 0 w‖ * (M ^ 4 * Real.exp (-(A * M ^ 2 / 2)) * S) := by ring
    _ ≤ ‖cexpInProof τ 0 w‖ * δ := mul_le_mul_of_nonneg_left key (norm_nonneg _)
    _ = δ * ‖cexpInProof τ 0 w‖ := mul_comm _ _


theorem cardLeProdCexp (g : ℕ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelCondition c τ →
      ∀ (v : Fin g → ℤ), (∀ j, |v j| ≤ 1) → ∀ s : Multiset (Fin g), s.card ≤ 2 →
        ‖prodCexp_3 s M τ (fun j => (v j : ℝ) / M) 0 -
            prodInProof s (fun j => (v j : ℝ) / M) * cexpInProof τ 0 fun j => (v j : ℝ) / M‖ ≤
          δ / M ^ 2 * ‖cexpInProof τ 0 fun j => (v j : ℝ) / M‖ := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.pi * c ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      S = ∑' k : Fin g → ℤ, Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|) := ⟨_, rfl⟩
  exact ⟨⌈1 + 4 * g / c ^ 2 + 48 * S / (A ^ 3 * δ)⌉₊, fun M hM =>
    summableExp_8 hc hδ hA hS ((Nat.le_ceil _).trans (by exact_mod_cast hM))⟩

theorem expLeCexp (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), SiegelCondition c τ →
      ∀ (v : Fin g → ℤ), (∀ j, |v j| ≤ 1) →
        Real.exp (-K * hermiteInProof τ / M ^ 2) ≤ ‖cexpInProof τ 0 fun j => (v j : ℝ) / M‖ := by
  refine ⟨Real.pi * g / c, by positivity, fun M τ hτ v hvImpl => ?_⟩
  obtain ⟨-, -, -, hoff⟩ := hτ
  rw [cexpEqExp_7, sumIdentity_504]
  apply Real.exp_le_exp.mpr
  have hu : ∀ i j, |(v i : ℝ) / M * ((v j : ℝ) / M)| ≤ 1 / M ^ 2 := fun i j => by
    have hviImpl : |(v i : ℝ)| ≤ 1 := by exact_mod_cast hvImpl i
    have hvj : |(v j : ℝ)| ≤ 1 := by exact_mod_cast hvImpl j
    rw [abs_mul, abs_div, abs_div, Nat.abs_cast]
    calc |(v i : ℝ)| / M * (|(v j : ℝ)| / M) ≤ 1 / M * (1 / M) := by gcongr
      _ = 1 / M ^ 2 := by ring
  have htermImpl : ∀ i j, (τ.map Complex.im) i j * ((v i : ℝ) / M) * ((v j : ℝ) / M) ≤ (τ i i).im / c / M ^ 2 :=
    fun i j => by
      have h1 : |(τ i j).im| ≤ (τ i i).im / c := by
        rw [le_div_iff₀ hc]
        linarith [hoff i j]
      calc (τ.map Complex.im) i j * ((v i : ℝ) / M) * ((v j : ℝ) / M)
          ≤ |(τ i j).im * ((v i : ℝ) / M * ((v j : ℝ) / M))| := by
            rw [Matrix.map_apply, ← mul_assoc]
            exact le_abs_self _
        _ = |(τ i j).im| * |(v i : ℝ) / M * ((v j : ℝ) / M)| := abs_mul _ _
        _ ≤ (τ i i).im / c * (1 / M ^ 2) :=
            mul_le_mul h1 (hu i j) (abs_nonneg _) ((abs_nonneg _).trans h1)
        _ = (τ i i).im / c / M ^ 2 := by ring
  have hsum : ∑ i, ∑ j, (τ.map Complex.im) i j * ((v i : ℝ) / M) * ((v j : ℝ) / M) ≤
      g / c * hermiteInProof τ / M ^ 2 := by
    calc _ ≤ ∑ i : Fin g, ∑ j : Fin g, (τ i i).im / c / M ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => htermImpl i j
      _ = g / c * hermiteInProof τ / M ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hermiteInProof,
            Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
  have h := mul_le_mul_of_nonneg_left hsum Real.pi_pos.le
  have e1 : -(Real.pi * g / c) * hermiteInProof τ / M ^ 2 = -(Real.pi * (g / c * hermiteInProof τ / M ^ 2)) := by ring
  rw [e1]
  linarith

private theorem cexpEqExp_8 (τ : Matrix (Fin g) (Fin g) ℂ) (b u : Fin g → ℝ) :
    ‖cexpInProof τ (fun j => (b j : ℂ)) u‖ = ‖cexpInProof τ 0 u‖ := by
  rw [expIdentity_15, expIdentity_15]
  simp

private theorem summableExp_6 {c A S : ℝ} (hc : 0 < c) (hA : A = Real.pi * c ^ 2 / 2)
    (hS : S = ∑' k : Fin g → ℤ, Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2)) {M : ℕ}
    (hM' : 1 + 4 * g / c ^ 2 + 4 * S / A ≤ (M : ℝ)) : MatrixCexpCondition g c M := by
  intro τ hτ u b hu
  have hA0Impl : 0 < A := by rw [hA]; positivity
  have hT : Summable fun k : Fin g → ℤ => Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2) :=
    (prodGt_8 (g := g) 0 (half_pos hA0Impl) one_ne_zero 0 0).congr fun k => by simp
  have hS0 : 0 ≤ S := hS ▸ tsum_nonneg fun k => (Real.exp_pos _).le
  have h1 : 0 ≤ 4 * (g : ℝ) / c ^ 2 := by positivity
  have h2 : 0 ≤ 4 * S / A := by positivity
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0Impl : (0 : ℝ) < M := by linarith
  have hMulEqOne_2 : (M : ℝ) ≤ M ^ 2 := by nlinarith
  have hg : 4 * (g : ℝ) ≤ c ^ 2 * M ^ 2 := by
    have h : 4 * (g : ℝ) / c ^ 2 ≤ M ^ 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hSM : 2 * S ≤ A * M ^ 2 / 2 := by
    have h : 4 * S / A ≤ M ^ 2 := by linarith
    rw [div_le_iff₀ hA0Impl] at h
    linarith
  set z : Fin g → ℂ := fun j => (b j : ℂ) with hz
  have hsplit := (prodGt_17 0 (by exact_mod_cast hM0Impl) hτ.1 u z).of_norm.tsum_eq_add_tsum_ite 0
  have h0 : (prodInProof 0 (fun j => u j + (M : ℝ) * ((0 : Fin g → ℤ) j : ℝ)) *
      cexpInProof τ z fun j => u j + (M : ℝ) * ((0 : Fin g → ℤ) j : ℝ)) = cexpInProof τ z u := by
    simp [prodInProof]
  rw [show prodCexp_3 0 M τ u z = _ from hsplit, h0]
  have hbound : ∀ k : Fin g → ℤ,
      ‖if k = 0 then 0 else prodInProof 0 (fun j => u j + (M : ℝ) * k j) *
          cexpInProof τ z fun j => u j + (M : ℝ) * k j‖ ≤
        ‖cexpInProof τ 0 u‖ * Real.exp (-(A * M ^ 2 / 2)) * Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2) := by
    intro k
    split_ifs with hk
    · rw [norm_zero]
      positivity
    have hk1Impl := sumBound_168 hk
    have hgr := sumLeAdd_12 hc hτ hg hu k
    rw [prodInProof, Multiset.map_zero, Multiset.prod_zero, one_mul, hz, cexpEqExp_8,
      cexpEqExp_7, cexpEqExp_7, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hK : 0 ≤ ∑ j, (k j : ℝ) ^ 2 := by linarith
    rw [hA]
    nlinarith [mul_le_mul_of_nonneg_left hgr Real.pi_pos.le,
      mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg c)) (mul_nonneg (sq_nonneg (M : ℝ)) (sub_nonneg.mpr hk1Impl)),
      mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg c)) (mul_nonneg hK (by nlinarith : (0 : ℝ) ≤ M ^ 2 - 1))]
  have hRangeEqInfinitePlace := hT.mul_left (‖cexpInProof τ 0 u‖ * Real.exp (-(A * M ^ 2 / 2)))
  have hsn := hRangeEqInfinitePlace.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  have hrestImpl := (norm_tsum_le_tsum_norm hsn).trans (Summable.tsum_le_tsum hbound hsn hRangeEqInfinitePlace)
  rw [tsum_mul_left, ← hS] at hrestImpl
  have hx : 2 * S ≤ Real.exp (A * M ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (A * M ^ 2 / 2)]
  have he : Real.exp (A * M ^ 2 / 2) * Real.exp (-(A * M ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add]
    simp
  have finsuppSingle_53 : Real.exp (-(A * M ^ 2 / 2)) * S ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx (Real.exp_pos (-(A * M ^ 2 / 2))).le]
  have hr : ‖∑' k : Fin g → ℤ, if k = 0 then 0 else prodInProof 0 (fun j => u j + (M : ℝ) * k j) *
      cexpInProof τ z fun j => u j + (M : ℝ) * k j‖ ≤ ‖cexpInProof τ 0 u‖ / 2 := by
    refine hrestImpl.trans ?_
    have := mul_le_mul_of_nonneg_left finsuppSingle_53 (norm_nonneg (cexpInProof τ 0 u))
    linarith
  have htriImpl := norm_sub_le (cexpInProof τ z u + ∑' k : Fin g → ℤ, if k = 0 then 0 else
    prodInProof 0 (fun j => u j + (M : ℝ) * k j) * cexpInProof τ z fun j => u j + (M : ℝ) * k j)
    (∑' k : Fin g → ℤ, if k = 0 then 0 else
      prodInProof 0 (fun j => u j + (M : ℝ) * k j) * cexpInProof τ z fun j => u j + (M : ℝ) * k j)
  have hzu : ‖cexpInProof τ z u‖ = ‖cexpInProof τ 0 u‖ := by
    rw [hz]
    exact cexpEqExp_8 τ b u
  rw [add_sub_cancel_right, hzu] at htriImpl
  linarith


theorem expInProof_83 {D e M : ℕ} (hD : 0 < D) (he : 0 < e)
    (hM : 1 + 4 * g * D ^ 2 + 48 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 6 * e ≤ M) :
    MatrixMultisetCondition g (1 / D) (1 / e) M := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.pi * (1 / (D : ℝ)) ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      S = ∑' k : Fin g → ℤ, Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|) := ⟨_, rfl⟩
  have hDA : 1 ≤ (D : ℝ) ^ 2 * A := by
    rw [hA, div_pow, one_pow]
    field_simp
    linarith [Real.pi_gt_three]
  have hSLeMul : S ≤ (3 : ℝ) ^ (g + 16 * g * D ^ 2) := by
    rw [hS]
    refine Arithmetic.MatrixConditionSubmonoidSingleData.expLePow_14 g D hD ?_
    rw [hA, div_pow, one_pow]
    field_simp
    linarith [Real.pi_gt_three]
  have hA0Impl : 0 < A := by rw [hA]; positivity
  refine summableExp_8 (by positivity) (by positivity) hA hS ?_
  have hMr : (1 + 4 * g * D ^ 2 + 48 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) * D ^ 6 * e : ℝ) ≤ M := by
    exact_mod_cast hM
  have hDiscrEqOne : 4 * (g : ℝ) / (1 / (D : ℝ)) ^ 2 = 4 * g * D ^ 2 := by
    field_simp
  have h3 : (1 : ℝ) ≤ ((D : ℝ) ^ 2 * A) ^ 3 := one_le_pow₀ hDA
  have numInProof_5 : 48 * S / (A ^ 3 * (1 / (e : ℝ))) ≤ 48 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) * D ^ 6 * e := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : 48 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) * D ^ 6 * e * (A ^ 3 * (1 / (e : ℝ))) =
        48 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) * ((D : ℝ) ^ 2 * A) ^ 3 := by
      field_simp
    rw [e1]
    have hValuationEqMulLeOne : (0 : ℝ) ≤ 48 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 hValuationEqMulLeOne]
  rw [hDiscrEqOne]
  linarith

theorem expInProof_58 {D M : ℕ} (hD : 0 < D)
    (hM : 1 + 4 * g * D ^ 2 + 4 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 2 ≤ M) :
    MatrixCexpCondition g (1 / D) M := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.pi * (1 / (D : ℝ)) ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑' k : Fin g → ℤ, Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2) := ⟨_, rfl⟩
  have hA0Impl : 0 < A := by rw [hA]; positivity
  have hDA : 1 ≤ (D : ℝ) ^ 2 * A := by
    rw [hA, div_pow, one_pow]
    field_simp
    linarith [Real.pi_gt_three]
  have hT : Summable fun k : Fin g → ℤ => Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2) :=
    (prodGt_8 (g := g) 0 (half_pos hA0Impl) one_ne_zero 0 0).congr fun k => by simp
  have hT' : Summable fun k : Fin g → ℤ =>
      Real.exp (-(A / 2) * ∑ j, (k j : ℝ) ^ 2 + 2 * ∑ j, |(k j : ℝ)|) :=
    (prodGt_8 (g := g) 0 (half_pos hA0Impl) one_ne_zero 2 0).congr fun k => by simp
  have hSLeMul : S ≤ (3 : ℝ) ^ (g + 16 * g * D ^ 2) := by
    rw [hS]
    refine (Summable.tsum_le_tsum (fun k => Real.exp_le_exp.mpr ?_) hT hT').trans
      (Arithmetic.MatrixConditionSubmonoidSingleData.expLePow_14 g D hD ?_)
    · have : 0 ≤ ∑ j, |(k j : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    · rw [hA, div_pow, one_pow]
      field_simp
      linarith [Real.pi_gt_three]
  refine summableExp_6 (by positivity) hA hS ?_
  have hMr : (1 + 4 * g * D ^ 2 + 4 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) * D ^ 2 : ℝ) ≤ M := by
    exact_mod_cast hM
  have hDiscrEqOne : 4 * (g : ℝ) / (1 / (D : ℝ)) ^ 2 = 4 * g * D ^ 2 := by
    field_simp
  have numInProof_5 : 4 * S / A ≤ 4 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) * D ^ 2 := by
    rw [div_le_iff₀ hA0Impl]
    have hValuationEqMulLeOne : (0 : ℝ) ≤ 4 * (3 : ℝ) ^ (g + 16 * g * D ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hDA hValuationEqMulLeOne]
  rw [hDiscrEqOne]
  linarith

end Arithmetic.AbelianHeights
