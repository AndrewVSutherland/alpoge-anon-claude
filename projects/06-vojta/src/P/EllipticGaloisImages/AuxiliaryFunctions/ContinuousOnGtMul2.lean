module

public import P.EllipticGaloisImages.AuxiliaryFunctions.ExistsMatrixZModDet2

@[expose] public section

namespace LargeGaloisImage.E
open Corollaries hiding matrixZMod_3 DetModularGroupCondition finsuppSingle iccZMod_3 zModFinsuppSingle zModMatrixZMod iccZMod qParamIccZMod qParamIccZMod_2
  icc modularFormDiscriminant_3 iccZMod_2 iccZModIcc mvPowerSeriesSubring zModStdAddChar_2 mvPolynomialInProof_27 univFilter CoreMatrixZModSubringQParamData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : CardZModCondition p → matrixZMod_2 p → ℍ → ℂ} {ψ : CardZModCondition p}

private noncomputable def zModStdAddChar_7 (x : ℕ × ZMod p × ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ZMod.stdAddChar x.2.1 * qParam p z₁ ^ (x.1 + 1) * qParam p z₂ ^ (x.2.2 + 1)

private noncomputable def finsuppSingleLog (c : matrixZMod_3 p) (ψ : CardZModCondition p) (x : ℕ × ZMod p × ℕ)
    (z₁ z₂ : ℂ) : ℂ :=
  (finsuppSingle c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - zModStdAddChar_7 x z₁ z₂)

private noncomputable def zModStdAddChar_10 (x : ℕ × ZMod p) (z : ℂ) : ℂ :=
  ZMod.stdAddChar x.2 * qParam p z ^ (x.1 + 1)

private noncomputable def logInProof_114 (c : matrixZMod_3 p) (ψ : CardZModCondition p) (x : ℕ × ZMod p) (z : ℂ) : ℂ :=
  (c ψ 0 (matrixZMod_4 (x.1 + 1 : ℕ) x.2 0) : ℂ) * Complex.log (1 - zModStdAddChar_10 x z)

private noncomputable def iccZMod_4 (c : matrixZMod_3 p) (ψ : CardZModCondition p) (m₀ : ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p z₂ ^ d - ZMod.stdAddChar b * qParam p z₁ ^ a) ^ (finsuppSingle c ψ a b d).toNat

private theorem sumIdentity_110 (τ₁ τ₂ : ℍ) :
    zModFinsuppSingle c ψ τ₁ τ₂ = ∑' x, finsuppSingleLog c ψ x τ₁ τ₂ := rfl

private theorem logIdentity_136 (τ : ℍ) : zModMatrixZMod 0 c ψ τ = ∑' x, logInProof_114 c ψ x τ := rfl

private theorem finsuppSingleNonneg (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) {a d : ℕ}
    (ha : 1 ≤ a) (hd : 1 ≤ d) (b : ZMod p) : 0 ≤ finsuppSingle c ψ a b d := by
  obtain ⟨-, -, -, hlowImpl, hcong, -, fMembership, -⟩ := H.2.2 ψ hψ
  unfold finsuppSingle
  have hm : -((a : ℤ) * d) = -((a * d : ℕ) : ℤ) := by push_cast; ring
  rw [hm]
  by_cases hle : a * d ≤ m₀
  · by_cases hc : ((a * d : ℕ) : ZMod p) = (matrixZMod_4 (p := p) a b d).det
    · have h := (fMembership (a * d) (matrixZMod_4 a b d) (Nat.mul_pos ha hd) hle hc).1
      have hw : 0 ≤ wt t.1 t.2 ψ (matrixZMod_4 (p := p) (a : ℤ) b (d : ℤ)) (a * d : ℕ) := by
        unfold wt; positivity
      have h0 : (0 : ℝ) ≤ (c ψ (-((a * d : ℕ) : ℤ)) (matrixZMod_4 a b d) : ℝ) :=
        le_trans (by positivity) h
      exact_mod_cast h0
    · rw [hcong _ _ (by intro h; apply hc; push_cast at h ⊢; exact neg_injective h)]
  · rw [hlowImpl _ _ (neg_lt_neg (by exact_mod_cast not_le.mp hle))]

private theorem iccZModIdentity_6 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) (τ₁ τ₂ : ℍ) :
    iccZMod_3 c ψ m₀ τ₁ τ₂ = iccZMod_4 c ψ m₀ τ₁ τ₂ := by
  unfold iccZMod_3 iccZMod_4
  refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d hd =>
    Finset.prod_congr rfl fun b _ => ?_
  rw [Finset.mem_Icc] at ha hd
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (finsuppSingleNonneg H hψ ha.1 hd.1 b)
  rw [hn, zpow_natCast, Int.toNat_natCast]

private theorem existsDet (H : DetModularGroupCondition t N₀ m₀ c F) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ (m : ℤ) (X : matrixZMod_2 p),
      |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)) := by
  obtain ⟨C, K, h⟩ := H.existsMatrixZModDet
  refine ⟨max C 0, max K 0, le_max_right _ _, le_max_right _ _, fun ψ hψ m X =>
    (h ψ hψ m X).trans ?_⟩
  have hK : K * √(m : ℝ) ≤ max K 0 * √(m : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hK) (exp_pos _).le (le_max_right _ _)

private theorem mulLeAdd_24 {a d s₁ s₂ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (h₁ : 0 ≤ s₁)
    (h₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) : √(a * d) ≤ s₁ * a + s₂ * d := by
  rw [Real.sqrt_le_left (by positivity)]
  have sumBound : 0 ≤ a * d := mul_nonneg ha hd
  nlinarith [sq_nonneg (s₁ * a - s₂ * d), mul_le_mul_of_nonneg_right hs sumBound]

private theorem expLtOne_3 {Y : ℝ} (hY : 0 < Y) : exp (-π * Y / p) < 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr ?_) Real.exp_zero
  have : 0 < π * Y / p := by positivity
  linarith [show -π * Y / p = -(π * Y / p) by ring]

private theorem periodicEqExp {Y : ℝ} (hY : 0 ≤ Y) {z : ℂ} (hz : Y < z.im) :
    ‖qParam p z‖ ≤ exp (-π * Y / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_qParam]
  apply Real.exp_le_exp.mpr
  have h : π * Y / p ≤ 2 * π * z.im / p :=
    div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hp.le
  linarith [show -2 * π * z.im / p = -(2 * π * z.im / p) by ring,
    show -π * Y / p = -(π * Y / p) by ring]

private theorem logLeNorm {y : ℂ} {r : ℝ} (hy : ‖y‖ ≤ r) (hr : r < 1) :
    ‖Complex.log (1 - y)‖ ≤ (1 - r)⁻¹ * ‖y‖ := by
  have hy1 : ‖-y‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_one_add_le hy1
  rw [norm_neg, ← sub_eq_add_neg] at h
  refine h.trans ?_
  have hu0 : 0 ≤ ‖y‖ := norm_nonneg _
  have hu1 : ‖y‖ < 1 := lt_of_le_of_lt hy hr
  have hvImpl : (1 - ‖y‖)⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have hv0Impl : 0 ≤ (1 - ‖y‖)⁻¹ := inv_nonneg.mpr (by linarith)
  have key : ‖y‖ * ((1 - ‖y‖) * (1 - ‖y‖)⁻¹) = ‖y‖ := by
    rw [mul_inv_cancel₀ (by linarith), mul_one]
  calc ‖y‖ ^ 2 * (1 - ‖y‖)⁻¹ / 2 + ‖y‖ ≤ (1 - ‖y‖)⁻¹ * ‖y‖ := by
        nlinarith [mul_nonneg (mul_nonneg hu0 hu0) hv0Impl]
    _ ≤ (1 - r)⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right hvImpl hu0

private theorem summableGtPow_2 {ρ₁ ρ₂ : ℝ} (hValueNonneg_60 : 0 ≤ ρ₁) (h₁ : ρ₁ < 1) (hValueNonneg_76 : 0 ≤ ρ₂)
    (h₂ : ρ₂ < 1) (M : ℝ) :
    Summable fun x : ℕ × ZMod p × ℕ => M * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  have g₁ : Summable fun i : ℕ => ρ₁ ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hValueNonneg_60 h₁)
  have g₂ : Summable fun j : ℕ => ρ₂ ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hValueNonneg_76 h₂)
  have g₃ : Summable fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1) :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) (g := fun j : ℕ => ρ₂ ^ (j + 1))
      Summable.of_finite g₂ (fun _ => zero_le_one) (fun j => by positivity)
  exact (Summable.mul_of_nonneg (f := fun i : ℕ => ρ₁ ^ (i + 1))
    (g := fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1)) g₁ g₃ (fun i => by positivity)
    (fun y => by positivity)).mul_left _

private theorem summableGtPow_9 {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (M : ℝ) :
    Summable fun x : ℕ × ZMod p => M * (ρ ^ (x.1 + 1) * 1) := by
  have g₁ : Summable fun i : ℕ => ρ ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 h1)
  exact (Summable.mul_of_nonneg (f := fun i : ℕ => ρ ^ (i + 1)) (g := fun _ : ZMod p => (1 : ℝ))
    g₁ Summable.of_finite (fun i => by positivity) (fun _ => zero_le_one)).mul_left _

private theorem normBoundInProof_30 {C K s₁ s₂ ρ₁ ρ₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ (m : ℤ) (X : matrixZMod_2 p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)))
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) {z₁ z₂ : ℂ}
    (h₁ : exp (K * s₁) * ‖qParam p z₁‖ ≤ ρ₁) (h₂ : exp (K * s₂) * ‖qParam p z₂‖ ≤ ρ₂)
    (hSizeLePow : ρ₁ ≤ 1) (hSizeLePow_2 : ρ₂ ≤ 1) (hρ : ρ₁ * ρ₂ ≤ 1 / 2) (x : ℕ × ZMod p × ℕ) :
    ‖zModStdAddChar_7 x z₁ z₂‖ ≤ 1 / 2 ∧
      ‖finsuppSingleLog c ψ x z₁ z₂‖ ≤ 3 / 2 * C * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  obtain ⟨i, b, j⟩ := x
  have hq₁ : ‖qParam p z₁‖ ≤ ρ₁ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₁
  have hq₂ : ‖qParam p z₂‖ ≤ ρ₂ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₂
  have hNormNonnegIdentity_2 : 0 ≤ ρ₁ := (norm_nonneg _).trans hq₁
  have hNormNonnegIdentity_3 : 0 ≤ ρ₂ := (norm_nonneg _).trans hq₂
  have hargImpl : ‖zModStdAddChar_7 (i, b, j) z₁ z₂‖ = ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) := by
    simp [zModStdAddChar_7, ZMod.stdAddChar_apply]
  have finsuppSingle_53 : ‖zModStdAddChar_7 (i, b, j) z₁ z₂‖ ≤ 1 / 2 := by
    rw [hargImpl]
    calc ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) ≤ ρ₁ ^ (i + 1) * ρ₂ ^ (j + 1) := by
          gcongr
      _ ≤ ρ₁ * ρ₂ := mul_le_mul (pow_le_of_le_one hNormNonnegIdentity_2 hSizeLePow (by omega))
          (pow_le_of_le_one hNormNonnegIdentity_3 hSizeLePow_2 (by omega)) (by positivity) hNormNonnegIdentity_2
      _ ≤ 1 / 2 := hρ
  refine ⟨finsuppSingle_53, ?_⟩
  have differentiableOnEqExp : ‖Complex.log (1 - zModStdAddChar_7 (i, b, j) z₁ z₂)‖ ≤
      3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1)) := by
    have h := Complex.norm_log_one_add_half_le_self (z := -zModStdAddChar_7 (i, b, j) z₁ z₂)
      (by rwa [norm_neg])
    rwa [norm_neg, ← sub_eq_add_neg, hargImpl] at h
  have hsq : √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ)) ≤
      s₁ * ((i + 1 : ℕ) : ℝ) + s₂ * ((j + 1 : ℕ) : ℝ) := by
    have h := mulLeAdd_24 (a := ((i + 1 : ℕ) : ℝ)) (d := ((j + 1 : ℕ) : ℝ)) (by positivity)
      (by positivity) hs₁ hs₂ hs
    convert h using 2
    push_cast; ring
  have hcoefImpl : ‖(finsuppSingle c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ ≤
      C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) := by
    rw [Complex.norm_intCast]
    refine (hc _ _).trans ?_
    calc C * exp (K * √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ))) ≤
          C * exp (K * (s₁ * ((i + 1 : ℕ) : ℝ) + s₂ * ((j + 1 : ℕ) : ℝ))) := by
          gcongr
      _ = C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 2
          push_cast; ring
  calc ‖finsuppSingleLog c ψ (i, b, j) z₁ z₂‖ =
        ‖(finsuppSingle c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ *
          ‖Complex.log (1 - zModStdAddChar_7 (i, b, j) z₁ z₂)‖ := norm_mul _ _
    _ ≤ C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) *
          (3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1))) :=
        mul_le_mul hcoefImpl differentiableOnEqExp (norm_nonneg _) (by positivity)
    _ = 3 / 2 * C * ((exp (K * s₁) * ‖qParam p z₁‖) ^ (i + 1) *
          (1 * (exp (K * s₂) * ‖qParam p z₂‖) ^ (j + 1))) := by ring
    _ ≤ 3 / 2 * C * (ρ₁ ^ (i + 1) * (1 * ρ₂ ^ (j + 1))) := by gcongr

private theorem normLeExp_30 {C K Y₁ Y₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ (m : ℤ) (X : matrixZMod_2 p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)))
    (hCoeffMemExpBound_2 : 0 < Y₁) (hPowBound_84 : 0 < Y₂) (hY : (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) ≤ Y₁ * Y₂)
    {z₁ z₂ : ℂ} (h₁ : Y₁ < z₁.im) (h₂ : Y₂ < z₂.im) (x : ℕ × ZMod p × ℕ) :
    ‖zModStdAddChar_7 x z₁ z₂‖ ≤ 1 / 2 ∧ ‖finsuppSingleLog c ψ x z₁ z₂‖ ≤
      3 / 2 * C * (exp (-π * Y₁ / p) ^ (x.1 + 1) * (1 * exp (-π * Y₂ / p) ^ (x.2.2 + 1))) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha : 0 < π / p := by positivity
  have hy₁ : 0 < z₁.im := hCoeffMemExpBound_2.trans h₁
  have hy₂ : 0 < z₂.im := hPowBound_84.trans h₂
  set l : ℝ := π / (p * (K + 1)) with hl
  have hKLeL : K * l ≤ π / p := by
    have e : K * l = K / (K + 1) * (π / p) := by rw [hl]; field_simp
    rw [e]
    exact mul_le_of_le_one_left ha.le (div_le_one_of_le₀ (by linarith) (by linarith))
  have hexpImpl : ∀ {Y y : ℝ}, 0 < y → Y < y →
      exp (K * (l * y)) * exp (-2 * π * y / p) ≤ exp (-π * Y / p) := by
    intro Y y hy hSubEqHydef
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e1 : -2 * π * y / p = -2 * (π / p) * y := by ring
    have e2 : -π * Y / p = -(π / p) * Y := by ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_right hKLeL hy.le, mul_lt_mul_of_pos_left hSubEqHydef ha]
  have hs : 1 ≤ 4 * (l * z₁.im) * (l * z₂.im) := by
    have hyyImpl : Y₁ * Y₂ < z₁.im * z₂.im := mul_lt_mul'' h₁ h₂ hCoeffMemExpBound_2.le hPowBound_84.le
    have e : 4 * (l * z₁.im) * (l * z₂.im) =
        z₁.im * z₂.im / ((p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2)) := by
      rw [hl]; field_simp
    rw [e, le_div_iff₀ (by positivity), one_mul]
    linarith
  have hsum : p / π ≤ Y₁ + Y₂ := by
    have h1 : (p / π) ^ 2 / 4 ≤ Y₁ * Y₂ := by
      refine le_trans ?_ hY
      rw [show ((p : ℝ) / π) ^ 2 / 4 = p ^ 2 * 1 / (4 * π ^ 2) by ring]
      gcongr
      exact one_le_pow₀ (by linarith)
    have h2 : (p / π) ^ 2 ≤ (Y₁ + Y₂) ^ 2 := by nlinarith [sq_nonneg (Y₁ - Y₂)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
  have hρ : exp (-π * Y₁ / p) * exp (-π * Y₂ / p) ≤ 1 / 2 := by
    rw [← Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr ?_) Real.exp_neg_one_lt_half.le
    have h3 : 1 ≤ π / p * (Y₁ + Y₂) := by
      calc (1 : ℝ) = π / p * (p / π) := by field_simp
        _ ≤ π / p * (Y₁ + Y₂) := by gcongr
    linarith [show -π * Y₁ / p + -π * Y₂ / p = -(π / p * (Y₁ + Y₂)) by ring]
  exact normBoundInProof_30 hC hK hc (by positivity) (by positivity) hs
    (by rw [norm_qParam]; exact hexpImpl hy₁ h₁) (by rw [norm_qParam]; exact hexpImpl hy₂ h₂)
    (expLtOne_3 hCoeffMemExpBound_2).le (expLtOne_3 hPowBound_84).le hρ x

private theorem normLeLog {C K ρ : ℝ}
    (hc : ∀ (m : ℤ) (X : matrixZMod_2 p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ))) {z : ℂ}
    (hq : ‖qParam p z‖ ≤ ρ) (hρ : ρ < 1) (x : ℕ × ZMod p) :
    ‖zModStdAddChar_10 x z‖ ≤ ρ ∧ ‖logInProof_114 c ψ x z‖ ≤ C * (1 - ρ)⁻¹ * (ρ ^ (x.1 + 1) * 1) := by
  obtain ⟨i, b⟩ := x
  have kInProof : 0 ≤ ρ := (norm_nonneg _).trans hq
  have hargImpl : ‖zModStdAddChar_10 (i, b) z‖ = ‖qParam p z‖ ^ (i + 1) := by
    simp [zModStdAddChar_10, ZMod.stdAddChar_apply]
  have hpowImpl : ‖qParam p z‖ ^ (i + 1) ≤ ρ ^ (i + 1) := by gcongr
  have finsuppSingle_53 : ‖zModStdAddChar_10 (i, b) z‖ ≤ ρ := by
    rw [hargImpl]
    exact hpowImpl.trans (pow_le_of_le_one kInProof hρ.le (by omega))
  refine ⟨finsuppSingle_53, ?_⟩
  have differentiableOnEqExp := logLeNorm finsuppSingle_53 hρ
  rw [hargImpl] at differentiableOnEqExp
  have hcoefImpl : ‖(c ψ 0 (matrixZMod_4 (i + 1 : ℕ) b 0) : ℂ)‖ ≤ C := by
    rw [Complex.norm_intCast]
    simpa using hc 0 (matrixZMod_4 (i + 1 : ℕ) b 0)
  have hC0Impl : 0 ≤ C := (norm_nonneg _).trans hcoefImpl
  have hvImpl : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.mpr (by linarith)
  calc ‖logInProof_114 c ψ (i, b) z‖ = ‖(c ψ 0 (matrixZMod_4 (i + 1 : ℕ) b 0) : ℂ)‖ *
        ‖Complex.log (1 - zModStdAddChar_10 (i, b) z)‖ := norm_mul _ _
    _ ≤ C * ((1 - ρ)⁻¹ * ‖qParam p z‖ ^ (i + 1)) :=
        mul_le_mul hcoefImpl differentiableOnEqExp (norm_nonneg _) hC0Impl
    _ ≤ C * ((1 - ρ)⁻¹ * ρ ^ (i + 1)) := by gcongr
    _ = C * (1 - ρ)⁻¹ * (ρ ^ (i + 1) * 1) := by ring

private theorem subMemSlitPlane {y : ℂ} (h : ‖y‖ < 1) : 1 - y ∈ Complex.slitPlane := by
  have h' := Complex.mem_slitPlane_of_norm_lt_one (z := -y) (by rwa [norm_neg])
  rwa [← sub_eq_add_neg] at h'

private theorem differentiableAtGt_4 (x : ℕ × ZMod p × ℕ) {z w : ℂ}
    (h : ‖zModStdAddChar_7 x z w‖ < 1) : DifferentiableAt ℂ (fun z => finsuppSingleLog c ψ x z w) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => zModStdAddChar_7 x z w) z := by
    unfold zModStdAddChar_7; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (subMemSlitPlane h))

private theorem differentiableAtGt_16 (x : ℕ × ZMod p × ℕ) {z w : ℂ}
    (h : ‖zModStdAddChar_7 x w z‖ < 1) : DifferentiableAt ℂ (fun z => finsuppSingleLog c ψ x w z) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => zModStdAddChar_7 x w z) z := by
    unfold zModStdAddChar_7; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (subMemSlitPlane h))

private theorem differentiableAtGtLog (x : ℕ × ZMod p) {z : ℂ} (h : ‖zModStdAddChar_10 x z‖ < 1) :
    DifferentiableAt ℂ (fun z => logInProof_114 c ψ x z) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => zModStdAddChar_10 x z) z := by
    unfold zModStdAddChar_10; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (subMemSlitPlane h))

private theorem continuousAtGt_6 (x : ℕ × ZMod p × ℕ) {w : ℂ × ℂ}
    (h : ‖zModStdAddChar_7 x w.1 w.2‖ < 1) :
    ContinuousAt (fun w : ℂ × ℂ => finsuppSingleLog c ψ x w.1 w.2) w := by
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  have hd : ContinuousAt (fun w : ℂ × ℂ => zModStdAddChar_7 x w.1 w.2) w := by
    unfold zModStdAddChar_7; fun_prop
  exact continuousAt_const.mul ((continuousAt_const.sub hd).clog (subMemSlitPlane h))

private theorem differentiableGtIccZMod (w : ℂ) :
    Differentiable ℂ fun z => iccZMod_4 c ψ m₀ z w := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  unfold iccZMod_4; fun_prop

private theorem differentiableGtIccZMod_2 (w : ℂ) :
    Differentiable ℂ fun z => iccZMod_4 c ψ m₀ w z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  unfold iccZMod_4; fun_prop

private theorem continuousGtIccZMod : Continuous fun w : ℂ × ℂ => iccZMod_4 c ψ m₀ w.1 w.2 := by
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  unfold iccZMod_4; fun_prop

private theorem ofComplexEqZ {Y : ℝ} (hY : 0 ≤ Y) {z : ℂ} (hz : Y < z.im) :
    ((ofComplex z : ℍ) : ℂ) = z := by
  rw [ofComplex_apply_of_im_pos (hY.trans_lt hz)]

theorem DetModularGroupCondition.differentiableOnGtOfComplex_3 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) :
    ∃ C : ℝ, ∀ τ₂ : ℍ,
      DifferentiableOn ℂ (fun z => qParamIccZMod_2 c ψ m₀ (ofComplex z) τ₂) {z | C < z.im * τ₂.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := existsDet H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₂ => ?_⟩
  have hy := τ₂.im_pos
  set U : Set ℂ := {z | 2 * D < z.im * τ₂.im} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const)
  have hinImpl : ∀ z ∈ U, 2 * D / τ₂.im < z.im := fun z hz => by
    rw [div_lt_iff₀ hy]; exact hz
  have hCoeffMemExpBound_2 : 0 < 2 * D / τ₂.im := by positivity
  have hY : D ≤ 2 * D / τ₂.im * (τ₂.im / 2) := le_of_eq (by field_simp)
  have hZModIdentity_17 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    normLeExp_30 (z₂ := (τ₂ : ℂ)) hC hK (hc ψ hψ) hCoeffMemExpBound_2 (half_pos hy) hY (hinImpl z hz)
      (half_lt_self hy) x
  have hq : ∀ z ∈ U, ‖qParam p z‖ ≤ exp (-π * (2 * D / τ₂.im) / p) := fun z hz =>
    periodicEqExp hCoeffMemExpBound_2.le (hinImpl z hz)
  have hρ := expLtOne_3 (p := p) hCoeffMemExpBound_2
  have hlowImpl : DifferentiableOn ℂ (fun z => ∑' x, finsuppSingleLog c ψ x z τ₂) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (summableGtPow_2 (by positivity) hρ (by positivity) (expLtOne_3 (half_pos hy))
        (3 / 2 * C))
      (fun x z hz => (differentiableAtGt_4 x
        (((hZModIdentity_17 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (hZModIdentity_17 x z hz).2)
  have hunit : DifferentiableOn ℂ (fun z => ∑' x, logInProof_114 c ψ x z) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (summableGtPow_9 (by positivity) hρ (C * (1 - exp (-π * (2 * D / τ₂.im) / p))⁻¹))
      (fun x z hz => (differentiableAtGtLog x
        (((normLeLog (hc ψ hψ) (hq z hz) hρ x).1).trans_lt hρ)).differentiableWithinAt)
      hU (fun x z hz => (normLeLog (hc ψ hψ) (hq z hz) hρ x).2)
  have hmainImpl : DifferentiableOn ℂ (fun z => qParam p τ₂ ^ (-iccZMod 1 c ψ m₀) *
      iccZMod_4 c ψ m₀ z τ₂ * Complex.exp ((∑' x, finsuppSingleLog c ψ x z τ₂) + ∑' x, logInProof_114 c ψ x z))
      U :=
    ((differentiableOn_const _).mul (differentiableGtIccZMod _).differentiableOn).mul
      (hlowImpl.add hunit).cexp
  refine hmainImpl.congr fun z hz => ?_
  simp only [qParamIccZMod_2, iccZModIdentity_6 H hψ, sumIdentity_110, logIdentity_136,
    ofComplexEqZ hCoeffMemExpBound_2.le (hinImpl z hz)]

theorem DetModularGroupCondition.differentiableOnGtOfComplex (H : DetModularGroupCondition t N₀ m₀ c F)
    (hψ : ψ.subalgebraInProof t) : ∃ C : ℝ, ∀ τ₂ : ℍ,
      DifferentiableOn ℂ (fun z => qParamIccZMod c ψ m₀ (ofComplex z) τ₂) {z | C < z.im * τ₂.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := existsDet H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₂ => ?_⟩
  have hy := τ₂.im_pos
  set U : Set ℂ := {z | 2 * D < z.im * τ₂.im} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const)
  have hinImpl : ∀ z ∈ U, 2 * D / τ₂.im < z.im := fun z hz => by
    rw [div_lt_iff₀ hy]; exact hz
  have hCoeffMemExpBound_2 : 0 < 2 * D / τ₂.im := by positivity
  have hY : D ≤ 2 * D / τ₂.im * (τ₂.im / 2) := le_of_eq (by field_simp)
  have hZModIdentity_17 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    normLeExp_30 (z₂ := (τ₂ : ℂ)) hC hK (hc ψ hψ) hCoeffMemExpBound_2 (half_pos hy) hY (hinImpl z hz)
      (half_lt_self hy) x
  have hlowImpl : DifferentiableOn ℂ (fun z => ∑' x, finsuppSingleLog c ψ x z τ₂) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (summableGtPow_2 (by positivity) (expLtOne_3 hCoeffMemExpBound_2) (by positivity)
        (expLtOne_3 (half_pos hy)) (3 / 2 * C))
      (fun x z hz => (differentiableAtGt_4 x
        (((hZModIdentity_17 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (hZModIdentity_17 x z hz).2)
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hmainImpl : DifferentiableOn ℂ (fun z => qParam p z ^ (-iccZMod 0 c ψ m₀) *
      qParam p τ₂ ^ (-iccZMod 1 c ψ m₀) * iccZMod_4 c ψ m₀ z τ₂ *
        Complex.exp (∑' x, finsuppSingleLog c ψ x z τ₂)) U :=
    (((hq.zpow (Or.inl fun z => qParam_ne_zero z)).differentiableOn.mul
      (differentiableOn_const _)).mul (differentiableGtIccZMod _).differentiableOn).mul
      hlowImpl.cexp
  refine hmainImpl.congr fun z hz => ?_
  simp only [qParamIccZMod, iccZModIdentity_6 H hψ, sumIdentity_110, ofComplexEqZ hCoeffMemExpBound_2.le (hinImpl z hz)]

theorem DetModularGroupCondition.differentiableOnGtOfComplex_2 (H : DetModularGroupCondition t N₀ m₀ c F)
    (hψ : ψ.subalgebraInProof t) : ∃ C : ℝ, ∀ τ₁ : ℍ,
      DifferentiableOn ℂ (fun z => qParamIccZMod c ψ m₀ τ₁ (ofComplex z)) {z | C < τ₁.im * z.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := existsDet H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₁ => ?_⟩
  have hy := τ₁.im_pos
  set U : Set ℂ := {z | 2 * D < τ₁.im * z.im} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)
  have hinImpl : ∀ z ∈ U, 2 * D / τ₁.im < z.im := fun z hz => by
    have h : 2 * D < τ₁.im * z.im := hz
    rw [div_lt_iff₀ hy]; linarith [mul_comm τ₁.im z.im]
  have hPowBound_84 : 0 < 2 * D / τ₁.im := by positivity
  have hY : D ≤ τ₁.im / 2 * (2 * D / τ₁.im) := le_of_eq (by field_simp)
  have hZModIdentity_17 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    normLeExp_30 (z₁ := (τ₁ : ℂ)) hC hK (hc ψ hψ) (half_pos hy) hPowBound_84 hY
      (half_lt_self hy) (hinImpl z hz) x
  have hlowImpl : DifferentiableOn ℂ (fun z => ∑' x, finsuppSingleLog c ψ x τ₁ z) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (summableGtPow_2 (by positivity) (expLtOne_3 (half_pos hy)) (by positivity)
        (expLtOne_3 hPowBound_84) (3 / 2 * C))
      (fun x z hz => (differentiableAtGt_16 x
        (((hZModIdentity_17 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (hZModIdentity_17 x z hz).2)
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hmainImpl : DifferentiableOn ℂ (fun z => qParam p τ₁ ^ (-iccZMod 0 c ψ m₀) *
      qParam p z ^ (-iccZMod 1 c ψ m₀) * iccZMod_4 c ψ m₀ τ₁ z *
        Complex.exp (∑' x, finsuppSingleLog c ψ x τ₁ z)) U :=
    (((differentiableOn_const _).mul
      (hq.zpow (Or.inl fun z => qParam_ne_zero z)).differentiableOn).mul
      (differentiableGtIccZMod_2 _).differentiableOn).mul hlowImpl.cexp
  refine hmainImpl.congr fun z hz => ?_
  simp only [qParamIccZMod, iccZModIdentity_6 H hψ, sumIdentity_110, ofComplexEqZ hPowBound_84.le (hinImpl z hz)]

theorem DetModularGroupCondition.continuousOnGtMul (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) :
    ∃ C : ℝ, ContinuousOn (fun x : ℍ × ℍ => qParamIccZMod c ψ m₀ x.1 x.2)
      {x | C < x.1.im * x.2.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := existsDet H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  refine ⟨4 * D, fun x₀ hx₀ => ?_⟩
  have h1 := x₀.1.im_pos
  have h2 := x₀.2.im_pos
  have hx : 4 * D < x₀.1.im * x₀.2.im := hx₀
  have hY : D ≤ x₀.1.im / 2 * (x₀.2.im / 2) := by nlinarith
  set W : Set (ℂ × ℂ) := {w | x₀.1.im / 2 < w.1.im ∧ x₀.2.im / 2 < w.2.im} with hW
  have isOpenInProof_31 : IsOpen W :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))
  have hZModIdentity_17 := fun (x : ℕ × ZMod p × ℕ) (w : ℂ × ℂ) (hw : w ∈ W) =>
    normLeExp_30 hC hK (hc ψ hψ) (half_pos h1) (half_pos h2) hY hw.1 hw.2 x
  have hlowImpl : ContinuousOn (fun w : ℂ × ℂ => ∑' x, finsuppSingleLog c ψ x w.1 w.2) W :=
    continuousOn_tsum (fun x w hw => (continuousAtGt_6 x
        (((hZModIdentity_17 x w hw).1).trans_lt (by norm_num))).continuousWithinAt)
      (summableGtPow_2 (by positivity) (expLtOne_3 (half_pos h1)) (by positivity)
        (expLtOne_3 (half_pos h2)) (3 / 2 * C))
      (fun x w hw => (hZModIdentity_17 x w hw).2)
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  have hmainImpl : ContinuousOn (fun w : ℂ × ℂ => qParam p w.1 ^ (-iccZMod 0 c ψ m₀) *
      qParam p w.2 ^ (-iccZMod 1 c ψ m₀) * iccZMod_4 c ψ m₀ w.1 w.2 *
        Complex.exp (∑' x, finsuppSingleLog c ψ x w.1 w.2)) W :=
    ((((hq.comp continuous_fst).zpow₀ _ fun w => Or.inl (qParam_ne_zero _)).continuousOn.mul
      ((hq.comp continuous_snd).zpow₀ _ fun w => Or.inl (qParam_ne_zero _)).continuousOn).mul
      continuousGtIccZMod.continuousOn).mul (Complex.continuous_exp.comp_continuousOn hlowImpl)
  have hcoe : Continuous fun x : ℍ × ℍ => ((x.1 : ℂ), (x.2 : ℂ)) :=
    (continuous_coe.comp continuous_fst).prodMk (continuous_coe.comp continuous_snd)
  have hmem : ((x₀.1 : ℂ), (x₀.2 : ℂ)) ∈ W := ⟨half_lt_self h1, half_lt_self h2⟩
  have hat := ContinuousAt.comp (f := fun x : ℍ × ℍ => ((x.1 : ℂ), (x.2 : ℂ)))
    (hmainImpl.continuousAt (isOpenInProof_31.mem_nhds hmem)) hcoe.continuousAt
  refine (hat.congr (Filter.Eventually.of_forall fun x => ?_)).continuousWithinAt
  simp only [Function.comp_apply, qParamIccZMod, iccZModIdentity_6 H hψ, sumIdentity_110]

end LargeGaloisImage.E
