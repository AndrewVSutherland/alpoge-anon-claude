module
public import P.EffectiveHeightBounds.FormHeights.NumberFieldLinearIndependent

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

variable {A : ℕ → ℕ → ℕ → ℕ → ℕ}

theorem sumIdentity_692 {F : Type} [Field F] (σ : F →+* ℂ) {n : ℕ} (α : Fin n → F) (x : Fin n → ℤ) :
    σ (∑ i, α i * (x i : F)) = ∑ i, σ (α i) * (x i : ℂ) := by
  simp [map_sum, map_mul, map_intCast]

theorem sumUnivOne (hL : NumberFieldExpCondition_8) (hB : NumberFieldFormHeightCondition) (d t : ℕ) : NumberFieldWeierstrassCurveCondition_17 1 d t d := by
  intro F _ _ hd σ α x hNeInProof
  have hsum : ∑ i, σ (α i) * (x i : ℂ) = σ (α 0) * (x 0 : ℂ) := Fin.sum_univ_one _
  rw [hsum] at hNeInProof ⊢
  have hα : α 0 ≠ 0 := by intro h; apply hNeInProof; simp [h]
  have hx0 : x 0 ≠ 0 := by intro h; apply hNeInProof; simp [h]
  have hx : x ≠ 0 := fun h => hx0 (by simp [h])
  have hs1 : 1 ≤ arithmeticRoth_4 x := hB.2 1 x hx
  obtain ⟨_, logHeightInProof_15⟩ := hB.1 F 1 α
  have basisInProof_18 := hL F σ (α 0) hα
  rw [hd] at basisInProof_18
  have periodPair : (![α 0] : Fin 1 → F) = α := by ext i; fin_cases i; rfl
  rw [periodPair] at basisInProof_18
  have hNormEqBy_24 : (1 : ℝ) ≤ ‖((x 0 : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hx0
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have hpowImpl : arithmeticRoth_4 x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by push_cast; linarith)
  have hD : 0 ≤ formHeight α := (hB.1 F 1 α).1
  have hdm : (d : ℝ) * formHeight α ≤ (d : ℝ) * formHeightLog α :=
    mul_le_mul_of_nonneg_left (show formHeight α ≤ formHeightLog α by linarith) (Nat.cast_nonneg d)
  have hexpImpl : Real.exp (-((d : ℝ) * formHeightLog α)) ≤ Real.exp (-((d : ℝ) * formHeight α)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [norm_mul]
  calc Real.exp (-((d : ℝ) * formHeightLog α)) * arithmeticRoth_4 x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1)))
      ≤ Real.exp (-((d : ℝ) * formHeightLog α)) * 1 := by gcongr
    _ ≤ Real.exp (-((d : ℝ) * formHeight α)) := by rw [mul_one]; exact hexpImpl
    _ ≤ ‖σ (α 0)‖ := basisInProof_18
    _ ≤ ‖σ (α 0)‖ * ‖((x 0 : ℤ) : ℂ)‖ := le_mul_of_one_le_right (norm_nonneg _) hNormEqBy_24

theorem maxHa (hQ : ArithmeticRothCondition_4 A) (hL : NumberFieldExpCondition_8) (hC : NumberFieldFormHeightCondition_8) (hE : NumberFieldFormHeightCondition_9)
    (hF : NumberFieldLinearIndependent_6) (hB : NumberFieldFormHeightCondition) (m d t : ℕ) (ih : NumberFieldWeierstrassCurveCondition_17 (m + 1) d t (maxInProof_31 A (m + 1) d t)) :
    NumberFieldWeierstrassCurveCondition_17 (m + 2) d t (maxInProof_31 A (m + 2) d t) := by
  intro F _ _ hd σ α x hNeInProof
  have hMaxIdentity_60 : maxInProof_31 A (m + 2) d t =
      max (d * (m + 3 + A (m + 2) (m + 3) d t)) (maxInProof_31 A (m + 1) d t * (2 + A (m + 2) (m + 3) d t)) := rfl
  set Q : ℕ := A (m + 2) (m + 3) d t with hQEqAdd
  set a' : ℕ := maxInProof_31 A (m + 1) d t with ha'
  set e : ℝ := 1 / ((t : ℝ) + 1) with he
  have he0 : 0 ≤ e := by positivity
  have hx : x ≠ 0 := by rintro rfl; simp at hNeInProof
  have hs1 : 1 ≤ arithmeticRoth_4 x := hB.2 _ x hx
  obtain ⟨hα0, logHeightInProof_15⟩ := hB.1 F _ α
  set hh := formHeightLog α with permInProof_12
  have hh1Impl : 1 ≤ hh := by linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i, α i ≠ 0 := by
    by_contra h; push_neg at h; apply hNeInProof; simp [h]
  obtain ⟨hind, hHprod_3, hprodImpl⟩ := hF F (m + 2) α i₀ hi₀
  set Lx := ‖∑ i, σ (α i) * (x i : ℂ)‖ with hOneLeLog
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hE0 : 0 ≤ ((m + 2 : ℕ) : ℝ) - 1 + e := by push_cast; linarith
  have hpowle : arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
  have hMaxIdentity_54 : (0 : ℝ) ≤ (maxInProof_31 A (m + 2) d t : ℝ) * hh := by positivity
  by_cases finsuppSingle_53 : arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ Lx
  · have hWithZeroIdentity : Real.exp (-((maxInProof_31 A (m + 2) d t : ℝ) * hh)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-((maxInProof_31 A (m + 2) d t : ℝ) * hh)) * arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ 1 * arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) := by gcongr
      _ ≤ Lx := by rw [one_mul]; exact finsuppSingle_53
  push_neg at finsuppSingle_53
  have hprodle : ∏ i : Fin (m + 2), ‖∑ j : Fin (m + 2), σ (consSingle_2 α (succInProof_6 i₀ i) j) * (x j : ℂ)‖ ≤
      arithmeticRoth_4 x ^ (-e) := by
    calc _ ≤ Lx * arithmeticRoth_4 x ^ (m + 2 - 1) := hprodImpl σ x
      _ ≤ arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) * arithmeticRoth_4 x ^ (m + 2 - 1) :=
          mul_le_mul_of_nonneg_right finsuppSingle_53.le (by positivity)
      _ = arithmeticRoth_4 x ^ (-e) := by
          rw [show m + 2 - 1 = m + 1 from rfl, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
          congr 1; push_cast; ring
  by_cases hbig : (Q : ℝ) * listHeightLog_2 (consSingle_2 α) < Real.log (arithmeticRoth_4 x)
  · obtain ⟨y, hy0, hyx, hHhh⟩ :=
      hQ (m + 2) (m + 3) d t (by omega) F hd σ (consSingle_2 α) (succInProof_6 i₀) hind x hx hprodle hbig
    rw [hHprod_3] at hHhh
    obtain ⟨α', x', hsum', hIteEqLeftIdentity, hα'⟩ := hE F (m + 1) α y x hy0 hyx
    have hvalImpl : ∑ i, σ (α' i) * (x' i : ℂ) = ∑ i, σ (α i) * (x i : ℂ) := by
      rw [← sumIdentity_692, ← sumIdentity_692, hsum']
    have hne' : ∑ i, σ (α' i) * (x' i : ℂ) ≠ 0 := hvalImpl ▸ hNeInProof
    have hx' : x' ≠ 0 := by rintro rfl; simp at hne'
    have hs1' : 1 ≤ arithmeticRoth_4 x' := hB.2 _ x' hx'
    have key := ih F hd σ α' x' hne'
    rw [hvalImpl] at key
    refine le_trans ?_ key
    obtain ⟨_, hHhh_2⟩ := hB.1 F _ α'
    have hy1 : 1 ≤ arithmeticRoth_4 y := hB.2 _ y hy0
    have hLogIdentity_3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have isUnitInProof_124 : Real.log (2 * arithmeticRoth_4 y) = Real.log 2 + Real.log (arithmeticRoth_4 y) :=
      Real.log_mul (by norm_num) (by linarith)
    have hhh' : formHeightLog α' ≤ (2 + (Q : ℝ)) * hh := by
      have hdiff : formHeightLog α' = hh + (formHeight α' - formHeight α) := by simp only [permInProof_12, formHeightLog]; ring
      rw [hdiff]
      have multinomialInProof_2 : (0 : ℝ) ≤ Q * hh := by positivity
      nlinarith
    have hmax : (a' : ℝ) * (2 + Q) ≤ maxInProof_31 A (m + 2) d t := by
      rw [hMaxIdentity_60]; exact_mod_cast le_max_right _ _
    have hexpImpl : Real.exp (-((maxInProof_31 A (m + 2) d t : ℝ) * hh)) ≤ Real.exp (-((a' : ℝ) * formHeightLog α')) := by
      apply Real.exp_le_exp.mpr
      have h1 : (a' : ℝ) * formHeightLog α' ≤ (a' : ℝ) * ((2 + Q) * hh) :=
        mul_le_mul_of_nonneg_left hhh' (by positivity)
      have h2 : (a' : ℝ) * (2 + Q) * hh ≤ (maxInProof_31 A (m + 2) d t : ℝ) * hh :=
        mul_le_mul_of_nonneg_right hmax (by linarith)
      nlinarith
    have hpowImpl : arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ arithmeticRoth_4 x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) := by
      calc arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ arithmeticRoth_4 x ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
        _ ≤ arithmeticRoth_4 x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hIteEqLeftIdentity (by push_cast; linarith)
    exact mul_le_mul hexpImpl hpowImpl (by positivity) (by positivity)
  · push_neg at hbig
    rw [hHprod_3] at hbig
    have hβ : (∑ i, α i * (x i : F)) ≠ 0 := by
      intro h; apply hNeInProof; rw [← sumIdentity_692, h, map_zero]
    have basisInProof_18 := hL F σ _ hβ
    rw [sumIdentity_692, hd] at basisInProof_18
    have hcoverAdm := hC F (m + 2) α x hx
    have hLogLeAdd_2 : Real.log (((m + 2 : ℕ) : ℝ) * arithmeticRoth_4 x) =
        Real.log ((m + 2 : ℕ) : ℝ) + Real.log (arithmeticRoth_4 x) := Real.log_mul (by positivity) (by linarith)
    rw [hLogLeAdd_2] at hcoverAdm
    have logInProof_153 : Real.log ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have houseInProof_8 : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * hh := le_mul_of_one_le_right (by positivity) hh1Impl
    have hmax : ((d * (m + 3 + Q) : ℕ) : ℝ) ≤ maxInProof_31 A (m + 2) d t := by
      rw [hMaxIdentity_60]; exact_mod_cast le_max_left _ _
    push_cast at hmax logInProof_153 houseInProof_8 hcoverAdm
    have h1 : formHeight ![∑ i, α i * (x i : F)] ≤ ((m : ℝ) + 3 + Q) * hh := by nlinarith
    have hb : (d : ℝ) * formHeight ![∑ i, α i * (x i : F)] ≤ (maxInProof_31 A (m + 2) d t : ℝ) * hh := by
      calc (d : ℝ) * formHeight ![∑ i, α i * (x i : F)] ≤ d * (((m : ℝ) + 3 + Q) * hh) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (d * ((m : ℝ) + 3 + Q)) * hh := by ring
        _ ≤ (maxInProof_31 A (m + 2) d t : ℝ) * hh := mul_le_mul_of_nonneg_right hmax (by linarith)
    calc Real.exp (-((maxInProof_31 A (m + 2) d t : ℝ) * hh)) * arithmeticRoth_4 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ Real.exp (-((maxInProof_31 A (m + 2) d t : ℝ) * hh)) * 1 := by gcongr
      _ ≤ Real.exp (-((d : ℝ) * formHeight ![∑ i, α i * (x i : F)])) := by
          rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ Lx := basisInProof_18

theorem succMaxHa (hQ : ArithmeticRothCondition_4 A) (hL : NumberFieldExpCondition_8) (hC : NumberFieldFormHeightCondition_8) (hE : NumberFieldFormHeightCondition_9)
    (hF : NumberFieldLinearIndependent_6) (hB : NumberFieldFormHeightCondition) : ComputableCondition_24 (maxInProof_31 A) := by
  intro n d t
  cases n with
  | zero => intro F _ _ _ σ α x hNeInProof; simp at hNeInProof
  | succ m =>
    induction m with
    | zero => exact sumUnivOne hL hB d t
    | succ m ih => exact maxHa hQ hL hC hE hF hB m d t ih

end Arithmetic.Roth.Subspace
