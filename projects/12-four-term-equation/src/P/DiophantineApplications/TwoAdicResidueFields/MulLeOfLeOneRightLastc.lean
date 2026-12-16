import P.DiophantineApplications.TwoAdicResidueFields.MaxWronskianRatio
import P.DiophantineApplications.TwoAdicResidueFields.TacticOfNat

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.LastcLtIffLtOfLeIffLeTheory
open Arithmetic.FourTermSeventhPowers

variable {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)

def endInProof_3 (f f' : F) (r : Γ) : Prop := w (δ f - f') ≤ r

variable {w δ}

theorem matrixEqZero_19 (ap : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by
  have a := ap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at a
  exact (Valuation.zero_iff w).1 (le_antisymm a zero_le')

theorem subSelfValuation (f : F) (r : Γ) : endInProof_3 w δ f (δ f) r := by
  simp only [endInProof_3, sub_self, Valuation.map_zero]; exact zero_le'

theorem arithmeticInProof_99 {f f' : F} {r r' : Γ} (h : endInProof_3 w δ f f' r) (hr : r ≤ r') : endInProof_3 w δ f f' r' := h.trans hr

theorem toDegLexIdentity (ap : IsHomogeneousSubalgebraCondition 2 w δ) {f g f' g' : F} {r : Γ} (h1 : endInProof_3 w δ f f' r) (h2 : endInProof_3 w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : endInProof_3 w δ (f + g) (f' + g') r := by
  have a := ap.add f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f + g) - (f' + g') = (δ (f + g) - δ f - δ g) + (δ f - f') + (δ g - g') := by ring
  unfold endInProof_3; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans ?_) h1)) h2)
  rcases le_total (w f) (w g) with h | h
  · rw [max_eq_right h]; exact hg
  · rw [max_eq_left h]; exact hf

theorem matrixIdentityEqAeval (ap : IsHomogeneousSubalgebraCondition 2 w δ) {f g f' g' : F} {r1 r2 r : Γ} (h1 : endInProof_3 w δ f f' r1) (h2 : endInProof_3 w δ g g' r2)
    (h : w 2 * (w f * w g) ≤ r) (hf : w f * r2 ≤ r) (hg : w g * r1 ≤ r) :
    endInProof_3 w δ (f * g) (f * g' + g * f') r := by
  have a := ap.mul f g
  rw [Nat.cast_ofNat] at a
  have e : δ (f * g) - (f * g' + g * f') =
      (δ (f * g) - f * δ g - g * δ f) + f * (δ g - g') + g * (δ f - f') := by ring
  unfold endInProof_3; rw [e]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (a.trans h) ?_)) ?_)
  · rw [w.map_mul]; exact (mul_le_mul_right h2 _).trans hf
  · rw [w.map_mul]; exact (mul_le_mul_right h1 _).trans hg

theorem castOfNatAddNegCancel (ap : IsHomogeneousSubalgebraCondition 2 w δ) {f f' : F} {r : Γ} (h1 : endInProof_3 w δ f f' r) (hf : w 2 * w f ≤ r) :
    endInProof_3 w δ (-f) (-f') r := by
  have a := ap.add f (-f)
  rw [Nat.cast_ofNat, add_neg_cancel, matrixEqZero_19 ap, Valuation.map_neg, max_self] at a
  have e : δ (-f) - -f' = -(0 - δ f - δ (-f)) - (δ f - f') := by ring
  unfold endInProof_3; rw [e]
  refine (w.map_sub _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]; exact a.trans hf

theorem matrixIdentityIdentity_12 (ap : IsHomogeneousSubalgebraCondition 2 w δ) {f g f' g' : F} {r : Γ} (h1 : endInProof_3 w δ f f' r) (h2 : endInProof_3 w δ g g' r)
    (hf : w 2 * w f ≤ r) (hg : w 2 * w g ≤ r) : endInProof_3 w δ (f - g) (f' - g') r := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact toDegLexIdentity ap h1 (castOfNatAddNegCancel ap h2 hg) hf (by rwa [Valuation.map_neg])

theorem detIdentity_8 {f g f' g' : F} {r : Γ} (h : endInProof_3 w δ f f' r) (e : f = g) (e' : f' = g') : endInProof_3 w δ g g' r := by
  subst e e'; exact h

section normLeEval
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

theorem powBoundInProof_1912 : μ ^ 2 ≤ μ := by rw [sq]; exact mul_le_of_le_one_right' hμ
theorem powLeOne_18 : μ ^ 2 ≤ 1 := (powBoundInProof_1912 hε hμ).trans hμ
theorem overLtTranscendental : w 2 ≤ μ := hε.trans (powBoundInProof_1912 hε hμ)

theorem powBoundInProof_1048 (ap : IsHomogeneousSubalgebraCondition 2 w δ) {x b : F} (hx : w x ≤ 1) (hb : w b ≤ 1) (hxb : w (x - b) ≤ μ) :
    w (x ^ 4 - b ^ 4) ≤ μ ^ 2 ∧
      endInProof_3 w δ (x ^ 4 - b ^ 4) (4 * x ^ 3 * δ x - 4 * b ^ 3 * δ b) (w 2 * μ ^ 2) := by
  have f1 := overLtTranscendental hε hμ
  have f2 := powBoundInProof_1912 hε hμ
  have e1 : ∀ y : F, w y ≤ 1 → w 2 * w y ≤ w 2 := fun y hy => mul_le_of_le_one_right' hy
  have hAddEqBy_102 : w (x + b) ≤ μ := by
    rw [show x + b = (x - b) + 2 * b by ring]
    refine (w.map_add _ _).trans (max_le hxb ?_)
    rw [w.map_mul]; exact (mul_le_of_le_one_right' hb).trans f1
  have hPowEqBy_591 : w (x * x + b * b) ≤ μ ^ 2 := by
    rw [show x * x + b * b = (x - b) * (x - b) + 2 * (x * b) by ring]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [w.map_mul, sq]; exact mul_le_mul' hxb hxb
    · rw [w.map_mul, w.map_mul]; exact (mul_le_of_le_one_right' (mul_le_one' hx hb)).trans hε
  have bQ : w ((x + b) * (x * x + b * b)) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' hAddEqBy_102 hPowEqBy_591).trans (mul_le_of_le_one_left' hμ)
  have matrixInProof_86 : w ((x - b) * ((x + b) * (x * x + b * b))) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_mul' hxb bQ).trans (mul_le_of_le_one_left' hμ)
  have ex : x ^ 4 - b ^ 4 = (x - b) * ((x + b) * (x * x + b * b)) := by ring
  refine ⟨ex ▸ matrixInProof_86, ?_⟩
  have d1 : endInProof_3 w δ (x - b) (δ x - δ b) (w 2) :=
    matrixIdentityIdentity_12 ap (subSelfValuation _ _) (subSelfValuation _ _) (e1 _ hx) (e1 _ hb)
  have d2 : endInProof_3 w δ (x + b) (δ x + δ b) (w 2) :=
    toDegLexIdentity ap (subSelfValuation _ _) (subSelfValuation _ _) (e1 _ hx) (e1 _ hb)
  have inrIdentity_37 : ∀ y : F, w y ≤ 1 → endInProof_3 w δ (y * y) (y * δ y + y * δ y) (w 2) := fun y hy =>
    matrixIdentityEqAeval ap (subSelfValuation _ 0) (subSelfValuation _ 0) (mul_le_of_le_one_right' (mul_le_one' hy hy))
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have mulLePow : endInProof_3 w δ (x * x + b * b) ((x * δ x + x * δ x) + (b * δ b + b * δ b)) (w 2) :=
    toDegLexIdentity ap (inrIdentity_37 x hx) (inrIdentity_37 b hb) (e1 _ (by rw [w.map_mul]; exact mul_le_one' hx hx))
      (e1 _ (by rw [w.map_mul]; exact mul_le_one' hb hb))
  have valuationIdentity_8 := matrixIdentityEqAeval ap d2 mulLePow (r := w 2 * μ)
    (mul_le_mul_right ((mul_le_mul' hAddEqBy_102 (hPowEqBy_591.trans (powLeOne_18 hε hμ))).trans (mul_one μ).le) _)
    (by rw [mul_comm]; exact mul_le_mul_right hAddEqBy_102 _)
    (by rw [mul_comm]; exact mul_le_mul_right (hPowEqBy_591.trans f2) _)
  have valueEqZero_18 := matrixIdentityEqAeval ap d1 valuationIdentity_8 (r := w 2 * μ ^ 2)
    (mul_le_mul_right (by rw [← w.map_mul]; exact matrixInProof_86) _)
    ((mul_le_mul_left hxb _).trans (by rw [sq, mul_left_comm]))
    (by rw [mul_comm]; exact mul_le_mul_right bQ _)
  exact detIdentity_8 valueEqZero_18 ex.symm (by ring)
end normLeEval

theorem matrixIdentityEqZero_3 (ap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have a := ap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, Valuation.map_one] at a
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at a

section core
variable {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1)
include hε hμ

theorem derivationSubmoduleLePow (ap : IsHomogeneousSubalgebraCondition 2 w δ) (memComplSingletonIff : (2 : F) ≠ 0) {b P P' derivationSubmodule derivationSubmodule_6 : F} (hb : w b ≤ 1)
    (matrixInProof_86 : w P ≤ μ ^ 2) (hPowBound_133 : w P' ≤ μ ^ 2) (hP : endInProof_3 w δ P derivationSubmodule (w 2 * μ ^ 2))
    (hP' : endInProof_3 w δ P' derivationSubmodule_6 (w 2 * μ ^ 2)) (key : (P - P') * (P - P') + 2 * ((P - P' - 1) * P' + P * b ^ 4) = 0) :
    w ((P - P') * (derivationSubmodule - derivationSubmodule_6) + ((P - P' - 1) * derivationSubmodule_6 + P' * ((derivationSubmodule - derivationSubmodule_6) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * derivationSubmodule)) +
      ((P - P' - 1) * P' + P * b ^ 4)) ≤ w 2 * μ ^ 2 := by
  have one := powLeOne_18 hε hμ
  have e1 : ∀ {y : F}, w y ≤ μ ^ 2 → w 2 * w y ≤ w 2 * μ ^ 2 := fun h => mul_le_mul_right h _
  have hPowEqMulLeOfLeOneRight : w 2 * μ ^ 2 ≤ w 2 := mul_le_of_le_one_right' one
  have contDiffAtInProof : endInProof_3 w δ (P - P') (derivationSubmodule - derivationSubmodule_6) (w 2 * μ ^ 2) := matrixIdentityIdentity_12 ap hP hP' (e1 matrixInProof_86) (e1 hPowBound_133)
  have cardFactorial_2 : w (P - P') ≤ μ ^ 2 := (w.map_sub _ _).trans (max_le matrixInProof_86 hPowBound_133)
  have hDerivationSubmoduleIdentity : endInProof_3 w δ (P - P' - 1) ((derivationSubmodule - derivationSubmodule_6) - δ 1) (w 2) :=
    matrixIdentityIdentity_12 ap (arithmeticInProof_99 contDiffAtInProof hPowEqMulLeOfLeOneRight) (subSelfValuation 1 _) (mul_le_of_le_one_right' (cardFactorial_2.trans one))
      (by rw [Valuation.map_one, mul_one])
  have hSubEqMapSub : w (P - P' - 1) ≤ 1 := (w.map_sub _ _).trans (max_le (cardFactorial_2.trans one) w.map_one.le)
  have dA : endInProof_3 w δ ((P - P' - 1) * P') ((P - P' - 1) * derivationSubmodule_6 + P' * ((derivationSubmodule - derivationSubmodule_6) - δ 1)) (w 2 * μ ^ 2) :=
    matrixIdentityEqAeval ap hDerivationSubmoduleIdentity hP' (mul_le_mul_right ((mul_le_of_le_one_left' hSubEqMapSub).trans hPowBound_133) _)
      (mul_le_of_le_one_left' hSubEqMapSub) (by rw [mul_comm]; exact e1 hPowBound_133)
  have inrIdentity_37 : endInProof_3 w δ (b * b) (b * δ b + b * δ b) (w 2) :=
    matrixIdentityEqAeval ap (subSelfValuation _ 0) (subSelfValuation _ 0) (mul_le_of_le_one_right' (mul_le_one' hb hb))
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have bbImpl : w (b * b) ≤ 1 := by rw [w.map_mul]; exact mul_le_one' hb hb
  have s4Impl := matrixIdentityEqAeval ap inrIdentity_37 inrIdentity_37 (mul_le_of_le_one_right' (mul_le_one' bbImpl bbImpl))
    (mul_le_of_le_one_left' bbImpl) (mul_le_of_le_one_left' bbImpl)
  have mulLePow : endInProof_3 w δ (b ^ 4) (4 * b ^ 3 * δ b) (w 2) := detIdentity_8 s4Impl (by ring) (by ring)
  have hPowEqValuation_3 : w (b ^ 4) ≤ 1 := by rw [Valuation.map_pow]; exact pow_le_one' hb 4
  have dBImpl : endInProof_3 w δ (P * b ^ 4) (P * (4 * b ^ 3 * δ b) + b ^ 4 * derivationSubmodule) (w 2 * μ ^ 2) :=
    matrixIdentityEqAeval ap hP mulLePow (mul_le_mul_right ((mul_le_of_le_one_right' hPowEqValuation_3).trans matrixInProof_86) _)
      (by rw [mul_comm]; exact e1 matrixInProof_86) (mul_le_of_le_one_left' hPowEqValuation_3)
  have bAImpl : w ((P - P' - 1) * P') ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_left' hSubEqMapSub).trans hPowBound_133
  have addBound_13 : w (P * b ^ 4) ≤ μ ^ 2 := by
    rw [w.map_mul]; exact (mul_le_of_le_one_right' hPowEqValuation_3).trans matrixInProof_86
  have instLogDetMax := toDegLexIdentity ap dA dBImpl (e1 bAImpl) (e1 addBound_13)
  have bG : w ((P - P' - 1) * P' + P * b ^ 4) ≤ μ ^ 2 := (w.map_add _ _).trans (max_le bAImpl addBound_13)
  have hMulEqLinearCombination_3 : (P - P') * (P - P') = -(2 * ((P - P' - 1) * P' + P * b ^ 4)) := by linear_combination key
  have hMulEqPow_10 : w ((P - P') * (P - P')) = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := by
    rw [hMulEqLinearCombination_3, Valuation.map_neg, w.map_mul]
  have hMulLeOfLeOneRight : endInProof_3 w δ ((P - P') * (P - P')) ((P - P') * δ (P - P') + (P - P') * δ (P - P'))
      (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) :=
    matrixIdentityEqAeval ap (subSelfValuation _ 0) (subSelfValuation _ 0) (by rw [← w.map_mul, hMulEqPow_10])
      (by rw [mul_zero]; exact zero_le') (by rw [mul_zero]; exact zero_le')
  have d2 : endInProof_3 w δ 2 2 (w 2 * w 2) := by have := ap.prime; rw [Nat.cast_ofNat] at this; exact this
  have hPowIdentity_894 := matrixIdentityEqAeval ap d2 (subSelfValuation ((P - P' - 1) * P' + P * b ^ 4) 0)
    (r := w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) le_rfl
    (by rw [mul_zero]; exact zero_le') (le_of_eq (by rw [mul_comm, mul_assoc]))
  have zMod_16 := toDegLexIdentity ap hMulLeOfLeOneRight hPowIdentity_894 (le_of_eq (by rw [hMulEqPow_10])) (le_of_eq (by rw [w.map_mul]))
  unfold endInProof_3 at zMod_16
  rw [key, matrixEqZero_19 ap, zero_sub, Valuation.map_neg] at zMod_16
  have hc : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 memComplSingletonIff
  have hY : w ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) ≤
      w 2 * μ ^ 2 := by
    have e : (P - P') * δ (P - P') + (P - P') * δ (P - P') +
        (2 * δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4) * 2) =
        2 * ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) := by ring
    rw [e, w.map_mul] at zMod_16
    calc _ = (w 2)⁻¹ * (w 2 * _) := (inv_mul_cancel_left₀ hc _).symm
      _ ≤ (w 2)⁻¹ * (w 2 * (w 2 * w ((P - P' - 1) * P' + P * b ^ 4))) := mul_le_mul_right zMod_16 _
      _ = w 2 * w ((P - P' - 1) * P' + P * b ^ 4) := inv_mul_cancel_left₀ hc _
      _ ≤ w 2 * μ ^ 2 := e1 bG
  have e : (P - P') * (derivationSubmodule - derivationSubmodule_6) + ((P - P' - 1) * derivationSubmodule_6 + P' * ((derivationSubmodule - derivationSubmodule_6) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * derivationSubmodule)) +
      ((P - P' - 1) * P' + P * b ^ 4) =
      ((P - P') * δ (P - P') + δ ((P - P' - 1) * P' + P * b ^ 4) + ((P - P' - 1) * P' + P * b ^ 4)) -
      (P - P') * (δ (P - P') - (derivationSubmodule - derivationSubmodule_6)) -
      (δ ((P - P' - 1) * P' + P * b ^ 4) - ((P - P' - 1) * derivationSubmodule_6 + P' * ((derivationSubmodule - derivationSubmodule_6) - δ 1) + (P * (4 * b ^ 3 * δ b) + b ^ 4 * derivationSubmodule))) := by
    ring
  rw [e]
  refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le hY ?_)) instLogDetMax)
  rw [w.map_mul]; exact (mul_le_of_le_one_left' (cardFactorial_2.trans one)).trans contDiffAtInProof
end core

theorem arithmeticEqPow (q : ℝ) (n m : ℕ) (h : q * n = m) : Arithmetic.TwoAdicEighthPowers.mvPolynomialInProof_3 q ^ n = (1 / 2) ^ m := by
  rw [Arithmetic.TwoAdicEighthPowers.mvPolynomialInProof_3, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem arithmeticPos_6 (q : ℝ) : 0 < Arithmetic.TwoAdicEighthPowers.mvPolynomialInProof_3 q := Real.rpow_pos_of_pos two_pos _

section star
open Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.SubgroupMemPtsMulActionEquivMapOf
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F

theorem powBoundInProof_1835 (ap : IsHomogeneousSubalgebraCondition 2 w δ) (memComplSingletonIff : (2 : F) ≠ 0) {μ : Γ} (hε : w 2 ≤ μ ^ 2) (hμ : μ ≤ 1) {a : Fin 4 → F}
    (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (one : a 3 = 1) (ne : ∀ i, a i ≠ 0) (le : ∀ i, w (a i) ≤ 1)
    (h1 : w (siImpl a) ≤ μ) (h1Impl : w (indepConditionFlow a) ≤ μ) : w (eeImpl a ^ 2 / 2 - prodMemF δ a) ≤ w 2 * μ ^ 2 := by
  have e8 : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by rw [one] at eq; simpa using eq
  obtain ⟨matrixInProof_86, derivationSubmodule⟩ := powBoundInProof_1048 hε hμ ap (le 0) (le 1) h1Impl
  obtain ⟨hPowBound_133, derivationSubmodule_6⟩ := powBoundInProof_1048 hε hμ ap (le 2) w.map_one.le h1
  have core := derivationSubmoduleLePow hε hμ ap memComplSingletonIff (le 1) matrixInProof_86 hPowBound_133 derivationSubmodule derivationSubmodule_6 (by linear_combination e8)
  have hh' : prodMemF δ a = 4 * (a 0 ^ 7 * δ (a 0) + 1 ^ 7 * δ 1 - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
    have n0 := ne 0; have n1 := ne 1; have n2Impl := ne 2
    simp only [SubgroupMemPtsMulActionEquivMapOf.prodMemF, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, one]
    field_simp
  have hMulEqMulInvCancel_3 : (2 : F) * 2⁻¹ = 1 := mul_inv_cancel₀ memComplSingletonIff
  set P := a 0 ^ 4 - a 1 ^ 4
  set P' := a 2 ^ 4 - 1 ^ 4
  have e : eeImpl a ^ 2 / 2 - prodMemF δ a = -(((P - P') * ((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) -
      (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) + ((P - P' - 1) * (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1) +
      P' * (((4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)) - (4 * a 2 ^ 3 * δ (a 2) - 4 * 1 ^ 3 * δ 1)) - δ 1) +
      (P * (4 * a 1 ^ 3 * δ (a 1)) + a 1 ^ 4 * (4 * a 0 ^ 3 * δ (a 0) - 4 * a 1 ^ 3 * δ (a 1)))) +
      ((P - P' - 1) * P' + P * a 1 ^ 4)) - 3 * δ 1 * P') := by
    rw [hh', eeImpl]
    simp only [P, P']
    linear_combination (2 : F)⁻¹ * e8 - ((a 0 ^ 4 - a 1 ^ 4 - (a 2 ^ 4 - 1 ^ 4) - 1) * (a 2 ^ 4 - 1 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4) * hMulEqMulInvCancel_3
  rw [e, Valuation.map_neg]
  refine (w.map_sub _ _).trans (max_le core ?_)
  have submoduleExpSym : w (3 : F) ≤ 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num]
    exact (w.map_add _ _).trans (max_le w.map_one.le ((hε.trans (powLeOne_18 hε hμ))))
  rw [w.map_mul, w.map_mul]
  calc w 3 * w (δ 1) * w P' ≤ 1 * w 2 * μ ^ 2 := mul_le_mul' (mul_le_mul' submoduleExpSym (matrixIdentityEqZero_3 ap)) hPowBound_133
    _ = w 2 * μ ^ 2 := by rw [one_mul]

theorem powBoundInProof_1327 {D : Derivation K F F} {a : Fin 4 → F} {la : K} (S : DualNumberInProof 2 K F D) (hw : S.finsuppStrictBound ∈ valuationInProof K (a 1))
    (hs : IndepCondition D a la) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (hμ : mvPolynomialInProof_3 (1 / 4) ≤ μ) (hμ1 : μ ≤ 1) (h1 : Le K (a 1) (siImpl a) μ) (h1Impl : Le K (a 1) (indepConditionFlow a) μ)
    (c : K) (hc : μ ≤ ‖c‖) :
    S.finsuppStrictBound (eeImpl a ^ 2 / 2 - prodMemF S.δ0 a) ≤ S.finsuppStrictBound (ι (2 * c ^ 2)) := by
  have nm := hw.1
  have i2Impl : ι 2 = (2 : F) := map_ofNat ι 2
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    rw [← i2Impl]; exact (map_ne_zero ι).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have le : ∀ i, S.finsuppStrictBound (a i) ≤ 1 := fun i => by
    have := (hs.le i i).1 _ hw 1 (by rw [norm_one])
    rwa [map_one, Valuation.map_one] at this
  have logLeMul : (1 / 2 : ℝ) ≤ μ ^ 4 := by
    have := pow_le_pow_left₀ (arithmeticPos_6 _).le hμ 4
    rwa [arithmeticEqPow _ 4 1 (by norm_num), pow_one] at this
  have m0 : 0 ≤ μ := (arithmeticPos_6 _).le.trans hμ
  rcases le_or_gt ‖c‖ 1 with c1 | c1
  ·
    have hByIdentity_814 : S.finsuppStrictBound (ι c) ≤ 1 := by
      have := (nm c 1).2 (by rw [norm_one]; exact c1); rwa [map_one, Valuation.map_one] at this
    have hPowEqBy_699 : S.finsuppStrictBound 2 ≤ S.finsuppStrictBound (ι c) ^ 2 := by
      rw [← i2Impl, ← Valuation.map_pow, ← map_pow]
      refine (nm 2 (c ^ 2)).2 ?_
      rw [h2, norm_pow]
      have : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) c1 (by norm_num)
      have : μ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ m0 hc 4
      linarith
    have := powBoundInProof_1835 S.subgroupEquivIdentity memComplSingletonIff hPowEqBy_699 hByIdentity_814 hs.bindEqAdd.eq hs.one hs.bindEqAdd.ne le (h1 _ hw c hc) (h1Impl _ hw c hc)
    rwa [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow, i2Impl]
  ·
    have hCardIdentity_87 : S.finsuppStrictBound 2 ≤ 1 ^ 2 := by
      rw [one_pow, ← i2Impl]
      have := (nm 2 1).2 (by rw [h2, norm_one]; norm_num)
      rwa [map_one, Valuation.map_one] at this
    have s1 : S.finsuppStrictBound (siImpl a) ≤ 1 := (S.finsuppStrictBound.map_sub _ _).trans (max_le (le 2) S.finsuppStrictBound.map_one.le)
    have s1' : S.finsuppStrictBound (indepConditionFlow a) ≤ 1 := (S.finsuppStrictBound.map_sub _ _).trans (max_le (le 0) (le 1))
    have := powBoundInProof_1835 S.subgroupEquivIdentity memComplSingletonIff hCardIdentity_87 le_rfl hs.bindEqAdd.eq hs.one hs.bindEqAdd.ne le s1 s1'
    refine this.trans ?_
    rw [one_pow, mul_one, map_mul, Valuation.map_mul, i2Impl]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow, Valuation.map_pow]
    refine one_le_pow_of_one_le' ?_ 2
    have := (nm 1 c).2 (by rw [norm_one]; exact c1.le)
    rwa [map_one, Valuation.map_one] at this
end star

section hidImpl
open Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.SubgroupMemPtsMulActionEquivMapOf
variable {K : Type} [NormedField K] [Algebra K F]

theorem addIdentity_1073 (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 = 4 * a 3 * (-D (a 0) * δ (a 1) * a 2 + D (a 0) * δ (a 2) * a 1 + D (a 1) * δ (a 0) * a 2 -
      D (a 1) * δ (a 2) * a 0 - D (a 2) * δ (a 0) * a 1 + D (a 2) * δ (a 1) * a 0) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2
  show a 0 * a 1 * a 2 * a 3 * (4 * SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5 D δ a 0 2 1 2) = _
  simp only [SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10]
  field_simp
  ring

theorem addIdentity_1221 (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1 = -4 * a 1 * (-D (a 0) * δ (a 2) * a 3 + D (a 0) * δ (a 3) * a 2 + D (a 2) * δ (a 0) * a 3 -
      D (a 2) * δ (a 3) * a 0 - D (a 3) * δ (a 0) * a 2 + D (a 3) * δ (a 2) * a 0) := by
  have h0 := n 0; have h2 := n 2; have h3 := n 3
  show a 0 * a 1 * a 2 * a 3 * (4 * SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5 D δ a 2 3 0 3) = _
  simp only [SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10]
  field_simp
  ring

theorem subgroupEquivIdentity_2 (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) :
    SubgroupMemPtsMulActionEquivMapOf.prodMemF δ a = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  simp only [SubgroupMemPtsMulActionEquivMapOf.prodMemF, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio]
  field_simp

theorem mulEqPow_77 {D : Derivation K F F} {a : Fin 4 → F} (hs : FourTermEighthPowers.SubMatrixRelEqCases D a) (δ : F → F) :
    SubgroupMemPtsMulActionEquivMapOf.prodMemF δ a * coordinateWronskian D a 2 0 = a 1 ^ 7 * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / a 3 - a 3 ^ 7 * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1 / a 1 := by
  have n := hs.ne
  have h1 := n 1; have h3 := n 3
  by_cases c2 : (2 : F) = 0
  · have ofNatCond : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [addIdentity_1073 D δ n, addIdentity_1221 D δ    n, subgroupEquivIdentity_2 δ n, ofNatCond]; simp
  have totalDegreeIdentity := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at totalDegreeIdentity
  have htFinrankBound : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  have S : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ htFinrankBound; linear_combination totalDegreeIdentity
  rw [div_sub_div _ _ h3 h1, eq_div_iff (mul_ne_zero h3 h1), addIdentity_1073 D δ n, addIdentity_1221 D δ n, subgroupEquivIdentity_2 δ n, coordinateWronskian]
  linear_combination (4 * a 1 * a 3 * (D (a 0) * δ (a 2) - D (a 2) * δ (a 0))) * hs.eq +
    (4 * a 1 * a 3 * (δ (a 0) * a 2 - δ (a 2) * a 0)) * S
end hidImpl

section permSign
open Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.SubgroupMemPtsMulActionEquivMapOf
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F

theorem addIdentity_1127 (D : Derivation K F F) (δ : F → F) {a : Fin 4 → F} (n : ∀ i, a i ≠ 0) (i : Fin 4) :
    SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a i = 4 * a i * ![
      δ (a 1) * coordinateWronskian D a 2 3 + δ (a 2) * coordinateWronskian D a 3 1 + δ (a 3) * coordinateWronskian D a 1 2,
      δ (a 0) * coordinateWronskian D a 2 3 + δ (a 2) * coordinateWronskian D a 3 0 + δ (a 3) * coordinateWronskian D a 0 2,
      δ (a 0) * coordinateWronskian D a 3 1 + δ (a 1) * coordinateWronskian D a 0 3 + δ (a 3) * coordinateWronskian D a 1 0,
      δ (a 0) * coordinateWronskian D a 2 1 + δ (a 1) * coordinateWronskian D a 0 2 + δ (a 2) * coordinateWronskian D a 1 0] i := by
  have h0 := n 0; have h1 := n 1; have h2 := n 2; have h3 := n 3
  fin_cases i
  · show a 0 * a 1 * a 2 * a 3 * (4 * SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5 D δ a 2 3 1 3) = _
    simp only [SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10, coordinateWronskian]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5 D δ a 2 3 0 3) = _
    simp only [SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10, coordinateWronskian]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5 D δ a 0 1 1 3) = _
    simp only [SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10, coordinateWronskian]; field_simp; simp; ring
  · show a 0 * a 1 * a 2 * a 3 * (4 * SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5 D δ a 0 2 1 2) = _
    simp only [SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10, coordinateWronskian]; field_simp; simp; ring

theorem addLeMul_20 {x e1 e2 e3Impl p1 p2 p3Impl : F} {r s : Γ} (hx : w x ≤ 1) (h1 : w e1 ≤ r) (h2 : w e2 ≤ r) (h3 : w e3Impl ≤ r)
    (q1Impl : w p1 ≤ s) (q2Impl : w p2 ≤ s) (q3Impl : w p3Impl ≤ s) :
    w (4 * x * (e1 * p1 + e2 * p2 + e3Impl * p3Impl)) ≤ w 4 * (r * s) := by
  have t : ∀ {e p : F}, w e ≤ r → w p ≤ s → w (e * p) ≤ r * s := fun he hp => by
    rw [w.map_mul]; exact mul_le_mul' he hp
  rw [w.map_mul, w.map_mul]
  refine mul_le_mul' (mul_le_of_le_one_right' hx) ?_
  exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (t h1 q1Impl) (t h2 q2Impl))) (t h3 q3Impl))

theorem sumMemSubmodule {D : Derivation K F F} {a : Fin 4 → F} (eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (c2 : (2 : F) ≠ 0) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have totalDegreeIdentity := congrArg D eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one] at totalDegreeIdentity
  have htFinrankBound : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]; exact mul_ne_zero (mul_ne_zero c2 c2) c2
  apply mul_left_cancel₀ htFinrankBound; linear_combination totalDegreeIdentity

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem oneBound_170 (S : DualNumberInProof 2 K F D) (hw : S.finsuppStrictBound ∈ valuationInProof K (a 1)) (hs : IndepCondition D a la) (i : Fin 4) :
    S.finsuppStrictBound (a i) ≤ 1 := by
  have := (hs.le i i).1 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem mulIdentity_99 (hs : IndepCondition D a la) (i j : Fin 4) : coordinateWronskian D a i j = ι la * natDegreeEqEval D a la j i := by
  have : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  rw [natDegreeEqEval]; field_simp

theorem mulIdentityMapMulLe (S : DualNumberInProof 2 K F D) (hw : S.finsuppStrictBound ∈ valuationInProof K (a 1)) (hs : IndepCondition D a la) (i j : Fin 4) :
    S.finsuppStrictBound (coordinateWronskian D a i j) ≤ S.finsuppStrictBound (ι la) := by
  rw [mulIdentity_99 hs, S.finsuppStrictBound.map_mul]
  refine mul_le_of_le_one_right' ?_
  have := (hs.le j i).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this

theorem subBound_73 (S : DualNumberInProof 2 K F D) (hw : S.finsuppStrictBound ∈ valuationInProof K (a 1)) (hs : IndepCondition D a la) (d : S.Dir) :
    S.finsuppStrictBound (SubgroupMemPtsMulActionEquivMapOf.prodMemF (S.δ d) a - SubgroupMemPtsMulActionEquivMapOf.prodMemF S.δ0 a) ≤ S.finsuppStrictBound (ι 8) := by
  have n := hs.bindEqAdd.ne
  rw [subgroupEquivIdentity_2 _ n, subgroupEquivIdentity_2 _ n, map_ofNat]
  by_cases c2 : (2 : F) = 0
  · have ofNatCond : (4 : F) = 0 := by rw [show (4 : F) = 2 * 2 by norm_num, c2, mul_zero]
    rw [ofNatCond]; simp
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have mvPowerSeries_3 := sumMemSubmodule (D := D) hs.bindEqAdd.eq c2
  set E : Fin 4 → F := fun k => S.δ d (a k) - S.δ0 (a k) - φ * D (a k)
  have e : 4 * (a 0 ^ 7 * S.δ d (a 0) + a 3 ^ 7 * S.δ d (a 3) - a 1 ^ 7 * S.δ d (a 1) - a 2 ^ 7 * S.δ d (a 2)) -
      4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) - a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) =
      4 * (a 0 ^ 7 * E 0 + a 3 ^ 7 * E 3 - a 1 ^ 7 * E 1 - a 2 ^ 7 * E 2) := by
    simp only [E]; linear_combination (4 * φ) * mvPowerSeries_3
  rw [e]
  have le := oneBound_170 S hw hs
  have t : ∀ k, S.finsuppStrictBound (a k ^ 7 * E k) ≤ S.finsuppStrictBound 2 := fun k => by
    rw [S.finsuppStrictBound.map_mul, Valuation.map_pow]
    calc S.finsuppStrictBound (a k) ^ 7 * S.finsuppStrictBound (E k) ≤ 1 * S.finsuppStrictBound 2 :=
          mul_le_mul' (pow_le_one' (le k) 7) ((hφ _).trans (mul_le_of_le_one_right' (le k)))
      _ = S.finsuppStrictBound 2 := one_mul _
  rw [show (8 : F) = 4 * 2 by norm_num, S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul]
  refine mul_le_mul_right ?_ _
  exact (S.finsuppStrictBound.map_sub _ _).trans (max_le ((S.finsuppStrictBound.map_sub _ _).trans (max_le ((S.finsuppStrictBound.map_add _ _).trans
    (max_le (t 0) (t 3))) (t 1))) (t 2))

theorem subLeMul_9 (S : DualNumberInProof 2 K F D) (hw : S.finsuppStrictBound ∈ valuationInProof K (a 1)) (hs : IndepCondition D a la) (d : S.Dir) (i : Fin 4) :
    S.finsuppStrictBound (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D (S.δ d) a i - SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a i) ≤ S.finsuppStrictBound (ι (8 * la)) := by
  have n := hs.bindEqAdd.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have le := oneBound_170 S hw hs
  have hE : ∀ k, S.finsuppStrictBound (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.finsuppStrictBound 2 := fun k =>
    (hφ _).trans (mul_le_of_le_one_right' (le k))
  have P := mulIdentityMapMulLe S hw hs
  rw [addIdentity_1127 D _ n, addIdentity_1127 D _ n, map_mul, map_ofNat, show (8 : F) = 4 * 2 by norm_num, S.finsuppStrictBound.map_mul,
    S.finsuppStrictBound.map_mul]
  fin_cases i
  · have e : 4 * a 0 * (S.δ d (a 1) * coordinateWronskian D a 2 3 + S.δ d (a 2) * coordinateWronskian D a 3 1 + S.δ d (a 3) * coordinateWronskian D a 1 2) -
        4 * a 0 * (S.δ0 (a 1) * coordinateWronskian D a 2 3 + S.δ0 (a 2) * coordinateWronskian D a 3 1 + S.δ0 (a 3) * coordinateWronskian D a 1 2) =
        4 * a 0 * ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * coordinateWronskian D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * coordinateWronskian D a 3 1 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * coordinateWronskian D a 1 2) := by
      simp only [coordinateWronskian]; ring
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; rw [e]
    exact (addLeMul_20 (le 0) (hE 1) (hE 2) (hE 3) (P 2 3) (P 3 1) (P 1 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 1 * (S.δ d (a 0) * coordinateWronskian D a 2 3 + S.δ d (a 2) * coordinateWronskian D a 3 0 + S.δ d (a 3) * coordinateWronskian D a 0 2) -
        4 * a 1 * (S.δ0 (a 0) * coordinateWronskian D a 2 3 + S.δ0 (a 2) * coordinateWronskian D a 3 0 + S.δ0 (a 3) * coordinateWronskian D a 0 2) =
        4 * a 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * coordinateWronskian D a 2 3 +
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * coordinateWronskian D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * coordinateWronskian D a 0 2) := by
      simp only [coordinateWronskian]; ring
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]; rw [e]
    exact (addLeMul_20 (le 1) (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 2 * (S.δ d (a 0) * coordinateWronskian D a 3 1 + S.δ d (a 1) * coordinateWronskian D a 0 3 + S.δ d (a 3) * coordinateWronskian D a 1 0) -
        4 * a 2 * (S.δ0 (a 0) * coordinateWronskian D a 3 1 + S.δ0 (a 1) * coordinateWronskian D a 0 3 + S.δ0 (a 3) * coordinateWronskian D a 1 0) =
        4 * a 2 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * coordinateWronskian D a 3 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * coordinateWronskian D a 0 3 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * coordinateWronskian D a 1 0) := by
      simp only [coordinateWronskian]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (addLeMul_20 (le 2) (hE 0) (hE 1) (hE 3) (P 3 1) (P 0 3) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
  · have e : 4 * a 3 * (S.δ d (a 0) * coordinateWronskian D a 2 1 + S.δ d (a 1) * coordinateWronskian D a 0 2 + S.δ d (a 2) * coordinateWronskian D a 1 0) -
        4 * a 3 * (S.δ0 (a 0) * coordinateWronskian D a 2 1 + S.δ0 (a 1) * coordinateWronskian D a 0 2 + S.δ0 (a 2) * coordinateWronskian D a 1 0) =
        4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * coordinateWronskian D a 2 1 +
          (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * coordinateWronskian D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * coordinateWronskian D a 1 0) := by
      simp only [coordinateWronskian]; ring
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]; rw [e]
    exact (addLeMul_20 (le 3) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)).trans (le_of_eq (mul_assoc _ _ _).symm)
end permSign

section ring
open Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.SubgroupMemPtsMulActionEquivMapOf Arithmetic.PadicValuationGraphs
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem divEqMulInvMulMemMem (R : Subalgebra K F) (δ : F → F) (hR : ∀ g ∈ R, D g ∈ R ∧ δ g ∈ R)
    (ha : ∀ i, a i ∈ R ∧ (a i)⁻¹ ∈ R) (i : Fin 4) : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a i ∈ R ∧ SubgroupMemPtsMulActionEquivMapOf.prodMemF δ a ∈ R := by
  have hep : ∀ i, SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio δ a i ∈ R := fun i => by
    rw [SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).2 (ha i).2
  have hdl : ∀ i, SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10 D a i ∈ R := fun i => by
    rw [SubgroupMemPtsMulActionEquivMapOf.matrixIdentity_10, div_eq_mul_inv]; exact R.mul_mem (hR _ (ha i).1).1 (ha i).2
  have hb : ∀ i j k l, SubgroupMemPtsMulActionEquivMapOf.singleIdentity_5 D δ a i j k l ∈ R := fun i j k l =>
    R.sub_mem (R.mul_mem (R.sub_mem (hep i) (hep j)) (R.sub_mem (hdl k) (hdl l)))
      (R.mul_mem (R.sub_mem (hep k) (hep l)) (R.sub_mem (hdl i) (hdl j)))
  have h4 : (4 : F) ∈ R := by have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this
  have hX : a 0 * a 1 * a 2 * a 3 ∈ R :=
    R.mul_mem (R.mul_mem (R.mul_mem (ha 0).1 (ha 1).1) (ha 2).1) (ha 3).1
  refine ⟨R.mul_mem hX (R.mul_mem h4 ?_), ?_⟩
  · fin_cases i
    · exact hb 2 3 1 3
    · exact hb 2 3 0 3
    · exact hb 0 1 1 3
    · exact hb 0 2 1 2
  · have t : ∀ k, a k ^ 8 * SubgroupMemPtsMulActionEquivMapOf.maxWronskianRatio δ a k ∈ R := fun k => R.mul_mem (R.pow_mem (ha k).1 8) (hep k)
    exact R.mul_mem h4 (R.sub_mem (R.sub_mem (R.add_mem (t 0) (t 3)) (t 1)) (t 2))

theorem placeMaxMembership (h : IndepCondition D a la) (i : Fin 4) : a i ∈ placeMax K (a 1) 1 := fun u hu => by
  have := h.filterInProof_10 u hu 3 1 (by decide)
  rw [h.one, Valuation.map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)

theorem maxLeTotalMem (h : IndepCondition D a la) (i j : Fin 4) : natDegreeEqEval D a la i j ∈ placeMax K (a 1) 2 := placeMax.evalLePow (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.bindEqAdd.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using placeMaxMembership h i u hu
  have e : coordinateWronskian D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [coordinateWronskian, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la

theorem maxBound_51 (hs : IndepCondition D a la) (δ : F → F) (u : Valuation F Γ) (hu : PlaceImpl K u) (hδ : ∀ g, u (δ g) ≤ u g) :
    u (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 ∧
      u (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1 / a 1) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 := by
  have n := hs.bindEqAdd.ne
  have arithmeticActionDistBound : ∀ k, u (a k) ≤ max 1 (u (a 1)) := fun k => by simpa using placeMaxMembership hs k u hu
  have isUnitDet : ∀ k, u (δ (a k)) ≤ max 1 (u (a 1)) := fun k => (hδ _).trans (arithmeticActionDistBound k)
  have up : ∀ i j, u (coordinateWronskian D a i j) ≤ u (ι la) * max 1 (u (a 1)) ^ 2 := fun i j => by
    rw [mulIdentity_99 hs, u.map_mul]; exact mul_le_mul_right (maxLeTotalMem hs j i u hu) _
  have u4 : u 4 ≤ 1 := by
    have := placeMax.c (K := K) (t := a 1) (4 : K) u hu; rwa [map_ofNat, pow_zero] at this
  have fin : u 4 * (max 1 (u (a 1)) * (u (ι la) * max 1 (u (a 1)) ^ 2)) ≤ u (ι la) * max 1 (u (a 1)) ^ 3 := by
    refine (mul_le_of_le_one_left' u4).trans (le_of_eq ?_)
    rw [mul_left_comm, ← pow_succ']
  constructor
  · have maxLeMaxRightMap : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 = 4 * a 3 * (δ (a 0) * coordinateWronskian D a 2 1 + δ (a 1) * coordinateWronskian D a 0 2 + δ (a 2) * coordinateWronskian D a 1 0) :=
      addIdentity_1127 D δ n 3
    rw [maxLeMaxRightMap]
    refine (addLeMul_20 (by rw [hs.one, u.map_one]) (isUnitDet 0) (isUnitDet 1) (isUnitDet 2) (up 2 1) (up 0 2) (up 1 0)).trans fin
  · have m1 : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1 = 4 * a 1 * (δ (a 0) * coordinateWronskian D a 2 3 + δ (a 2) * coordinateWronskian D a 3 0 + δ (a 3) * coordinateWronskian D a 0 2) :=
      addIdentity_1127 D δ n 1
    have e : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1 / a 1 = 4 * 1 * (δ (a 0) * coordinateWronskian D a 2 3 + δ (a 2) * coordinateWronskian D a 3 0 + δ (a 3) * coordinateWronskian D a 0 2) := by
      rw [m1, eq_comm, eq_div_iff (n 1)]; ring
    rw [e]
    exact (addLeMul_20 u.map_one.le (isUnitDet 0) (isUnitDet 2) (isUnitDet 3) (up 2 3) (up 3 0) (up 0 2)).trans fin
end ring

section lastc
open Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.SubgroupMemPtsMulActionEquivMapOf
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem ltIffLtOfLeIffLeLt {w : Valuation F Γ} (nm : InfDetFinDimData K w) {c c' : K} (h : ‖c‖ < ‖c'‖) : w (ι c) < w (ι c') :=
  (lt_iff_lt_of_le_iff_le (nm c' c)).2 h

theorem addLePow_5 [IsAlgClosed K] (S : DualNumberInProof 2 K F D) (hw : S.finsuppStrictBound ∈ valuationInProof K (a 1)) (h2 : ‖(2 : K)‖ = 1 / 2)
    {μ : ℝ} (m0 : 0 ≤ μ) {g : F} (hg : Le K (a 1) g μ) : ∃ c : K, S.finsuppStrictBound g ≤ S.finsuppStrictBound (ι c) ∧ ‖c‖ ≤ μ := by
  obtain ⟨c, hc⟩ := S.scale g
  refine ⟨c, hc.le, ?_⟩
  by_contra b
  rw [not_le] at b
  have c0 : 0 < ‖c‖ := m0.trans_lt b
  obtain ⟨u, u1, primrecGtUnpair⟩ := unitMapOne h2 ((div_lt_one c0).2 b)
  have := hg _ hw (u * c) (by rw [norm_mul]; exact (div_le_iff₀ c0).1 u1)
  rw [hc] at this
  have := (hw.1 _ _).1 this
  rw [norm_mul] at this
  nlinarith [norm_nonneg u]

theorem comapEqValuation (c1 c2 : K) : ∃ c : K, ‖c1‖ ≤ ‖c‖ ∧ ‖c2‖ ≤ ‖c‖ ∧ (c = c1 ∨ c = c2) := by
  rcases le_total ‖c1‖ ‖c2‖ with h | h
  · exact ⟨c2, h, le_rfl, Or.inr rfl⟩
  · exact ⟨c1, le_rfl, h, Or.inl rfl⟩

theorem algebraMapMemEval [IsAlgClosed K] (S : DualNumberInProof 2 K F D) (hw : S.finsuppStrictBound ∈ valuationInProof K (a 1)) (hs : IndepCondition D a la)
    (h2 : ‖(2 : K)‖ = 1 / 2) {μ : ℝ} (hμ : mvPolynomialInProof_3 (1 / 4) ≤ μ) (hμ1 : μ ≤ 1) (h1 : Le K (a 1) (siImpl a) μ)
    (h1Impl : Le K (a 1) (indepConditionFlow a) μ) {κ π : K} (hκ : ‖2 * κ‖ * μ ^ 2 < ‖π‖) (hπ : π ≠ 0) (y0Impl y1Impl : F) :
    S.finsuppStrictBound ((ι κ * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y0Impl - y1Impl) / ι π -
      a 1 ^ 7 * ((ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 3 / ι la - y0Impl) / ι π) -
      (-(ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 1) / (a 1 * ι la) - y1Impl) / ι π) < 1 := by
  have nm := hw.1
  have n := hs.bindEqAdd.ne
  have hla : ι la ≠ 0 := (map_ne_zero _).2 hs.ne
  have hpi : ι π ≠ 0 := (map_ne_zero _).2 hπ
  have m0 : 0 ≤ μ := (arithmeticPos_6 _).le.trans hμ
  have hidImpl := mulEqPow_77 hs.bindEqAdd S.δ0
  have hMulIdentity_187 : SubgroupMemPtsMulActionEquivMapOf.prodMemF S.δ0 a * natDegreeEqEval D a la 0 2 =
      a 1 ^ 7 * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 3 / ι la - SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 1 / (a 1 * ι la) := by
    calc SubgroupMemPtsMulActionEquivMapOf.prodMemF S.δ0 a * natDegreeEqEval D a la 0 2 = SubgroupMemPtsMulActionEquivMapOf.prodMemF S.δ0 a * coordinateWronskian D a 2 0 / ι la := by rw [natDegreeEqEval, mul_div_assoc]
      _ = (a 1 ^ 7 * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 3 / a 3 - a 3 ^ 7 * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 1 / a 1)           / ι la := by rw [hidImpl]
      _ = _ := by rw [hs.one]; ring
  have e : (ι κ * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y0Impl - y1Impl) / ι π -
      a 1 ^ 7 * ((ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 3 / ι la - y0Impl) / ι π) -
      (-(ι κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 1) / (a 1 * ι la) - y1Impl) / ι π =
      ι κ * natDegreeEqEval D a la 0 2 * (eeImpl a ^ 2 / 2 - SubgroupMemPtsMulActionEquivMapOf.prodMemF S.δ0 a) / ι π := by
    linear_combination (ι κ / ι π) * hMulIdentity_187
  rw [e]
  obtain ⟨c1, s1, n1⟩ := addLePow_5 S hw h2 m0 h1
  obtain ⟨c2, s2, n2Impl⟩ := addLePow_5 S hw h2 m0 h1Impl
  obtain ⟨c3Impl, hc3⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by norm_num : 0 < 4)
  have toNNRealSubmodule : ‖c3Impl‖ ^ 4 = 1 / 2 := by rw [← norm_pow, hc3, h2]
  obtain ⟨ofNatCond, l1, l2Impl, mulBoundInProof_4⟩ := comapEqValuation c1 c2
  obtain ⟨c, expLeNorm, logLeMul, o⟩ := comapEqValuation ofNatCond c3Impl
  have twoInProof : ‖c‖ ≤ μ := by
    rcases o with rfl | rfl
    · rcases mulBoundInProof_4 with rfl | rfl <;> assumption
    · have : mvPolynomialInProof_3 (1 / 4) = ‖c‖ := by
        refine (pow_left_inj₀ (arithmeticPos_6 _).le (norm_nonneg _) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
        rw [arithmeticEqPow _ 4 1 (by norm_num), toNNRealSubmodule, pow_one]
      exact this ▸ hμ
  have hCardEqGcongr : ‖c‖ ≤ 1 := twoInProof.trans hμ1
  have w1Impl : S.finsuppStrictBound (ι c) ≤ 1 := by
    have := (nm c 1).2 (by rw [norm_one]; exact hCardEqGcongr); rwa [map_one, Valuation.map_one] at this
  have i2Impl : ι 2 = (2 : F) := map_ofNat ι 2
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    rw [← i2Impl]; exact (map_ne_zero ι).2 (fun h => by rw [h, norm_zero] at h2; norm_num at h2)
  have hPowEqBy_699 : S.finsuppStrictBound 2 ≤ S.finsuppStrictBound (ι c) ^ 2 := by
    rw [← i2Impl, ← Valuation.map_pow, ← map_pow]
    refine (nm 2 (c ^ 2)).2 ?_
    rw [h2, norm_pow, ← toNNRealSubmodule]
    have a1 : ‖c3Impl‖ ^ 4 ≤ ‖c‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) logLeMul 4
    have a2 : ‖c‖ ^ 4 ≤ ‖c‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hCardEqGcongr (by norm_num)
    linarith
  have mulBoundInProof : S.finsuppStrictBound (siImpl a) ≤ S.finsuppStrictBound (ι c) := s1.trans ((nm _ _).2 (l1.trans expLeNorm))
  have constantCoeffEqAdd : S.finsuppStrictBound (indepConditionFlow a) ≤ S.finsuppStrictBound (ι c) := s2.trans ((nm _ _).2 (l2Impl.trans expLeNorm))
  have H := powBoundInProof_1835 S.subgroupEquivIdentity memComplSingletonIff hPowEqBy_699 w1Impl hs.bindEqAdd.eq hs.one n (oneBound_170 S hw hs) mulBoundInProof constantCoeffEqAdd
  have q1Impl : S.finsuppStrictBound (natDegreeEqEval D a la 0 2) ≤ 1 := by
    have := (hs.le 0 2).2 _ hw 1 (by rw [norm_one]); rwa [map_one, Valuation.map_one] at this
  have lt : S.finsuppStrictBound (ι (κ * (2 * c ^ 2))) < S.finsuppStrictBound (ι π) := by
    refine ltIffLtOfLeIffLeLt nm (lt_of_le_of_lt ?_ hκ)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, ← mul_assoc, mul_comm ‖κ‖]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) twoInProof 2)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((S.finsuppStrictBound.ne_zero_iff).2 hpi))]
  refine lt_of_le_of_lt ?_ lt
  rw [S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul, map_mul, S.finsuppStrictBound.map_mul, map_mul, map_pow, S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_pow, i2Impl]
  exact mul_le_mul' (mul_le_of_le_one_right' q1Impl) H
end lastc

section mulLeOfLeOneRight
open Arithmetic.TwoAdicEighthPowers Arithmetic.TwoAdicEighthPowers.SubgroupMemPtsMulActionEquivMapOf
variable {K : Type} [NormedField K] [Algebra K F]
local notation "ι" => algebraMap K F
variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}

theorem subLePow_3 (S : DualNumberInProof 2 K F D) (hs : IndepCondition D a la) (W : Γ) (hW : 1 ≤ W) (ha : ∀ i, S.finsuppStrictBound (a i) ≤ W)
    (hp : ∀ i j, S.finsuppStrictBound (natDegreeEqEval D a la i j) ≤ W ^ 2) (d : S.Dir) :
    S.finsuppStrictBound (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D (S.δ d) a 3 - SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 3) ≤ S.finsuppStrictBound (ι (8 * la)) * W ^ 3 ∧
      S.finsuppStrictBound (SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D (S.δ d) a 1 / a 1 - SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 1 / a 1) ≤ S.finsuppStrictBound (ι (8 * la)) * W ^ 3 := by
  have n := hs.bindEqAdd.ne
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hE : ∀ k, S.finsuppStrictBound (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.finsuppStrictBound 2 * W := fun k =>
    (hφ _).trans (mul_le_mul_right (ha k) _)
  have P : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ S.finsuppStrictBound (ι la) * W ^ 2 := fun i j => by
    rw [mulIdentity_99 hs, S.finsuppStrictBound.map_mul]; exact mul_le_mul_right (hp j i) _
  have fin : S.finsuppStrictBound 4 * (S.finsuppStrictBound 2 * W * (S.finsuppStrictBound (ι la) * W ^ 2)) = S.finsuppStrictBound (ι (8 * la)) * W ^ 3 := by
    rw [map_mul ι, map_ofNat ι 8, show (8 : F) = 4 * 2 by norm_num, S.finsuppStrictBound.map_mul, S.finsuppStrictBound.map_mul, pow_succ' W 2]
    ac_rfl
  constructor
  · have hAddIdentity_238 : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D (S.δ d) a 3 = 4 * a 3 * (S.δ d (a 0) * coordinateWronskian D a 2 1 + S.δ d (a 1) * coordinateWronskian D a 0 2 +
        S.δ d (a 2) * coordinateWronskian D a 1 0) := addIdentity_1127 D _ n 3
    have hAddIdentity_266 : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 3 = 4 * a 3 * (S.δ0 (a 0) * coordinateWronskian D a 2 1 + S.δ0 (a 1) * coordinateWronskian D a 0 2 +
        S.δ0 (a 2) * coordinateWronskian D a 1 0) := addIdentity_1127 D _ n 3
    have e : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D (S.δ d) a 3 - SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 3 = 4 * a 3 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * coordinateWronskian D a 2 1 +
        (S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * coordinateWronskian D a 0 2 + (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * coordinateWronskian D a 1 0) := by
      rw [hAddIdentity_238, hAddIdentity_266]; simp only [coordinateWronskian]; ring
    rw [e, ← fin]
    exact addLeMul_20 (by rw [hs.one, Valuation.map_one]) (hE 0) (hE 1) (hE 2) (P 2 1) (P 0 2) (P 1 0)
  · have coreInProof_54 : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D (S.δ d) a 1 = 4 * a 1 * (S.δ d (a 0) * coordinateWronskian D a 2 3 + S.δ d (a 2) * coordinateWronskian D a 3 0 +
        S.δ d (a 3) * coordinateWronskian D a 0 2) := addIdentity_1127 D _ n 1
    have modelInProof_8 : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 1 = 4 * a 1 * (S.δ0 (a 0) * coordinateWronskian D a 2 3 + S.δ0 (a 2) * coordinateWronskian D a 3 0 +
        S.δ0 (a 3) * coordinateWronskian D a 0 2) := addIdentity_1127 D _ n 1
    have e : SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D (S.δ d) a 1 / a 1 - SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D S.δ0 a 1 / a 1 = 4 * 1 * ((S.δ d (a 0) - S.δ0 (a 0) - φ * D (a 0)) * coordinateWronskian D a 2 3 +
        (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * coordinateWronskian D a 3 0 + (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * coordinateWronskian D a 0 2) := by
      rw [coreInProof_54, modelInProof_8, ← sub_div, div_eq_iff (n 1)]; simp only [coordinateWronskian]; ring
    rw [e, ← fin]
    exact addLeMul_20 S.finsuppStrictBound.map_one.le (hE 0) (hE 2) (hE 3) (P 2 3) (P 3 0) (P 0 2)
end mulLeOfLeOneRight

end Arithmetic.TwoAdicEighthPowers.LastcLtIffLtOfLeIffLeTheory
