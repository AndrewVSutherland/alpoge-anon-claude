module
public import P.AbcRelativeForms.PadicValuations.ArithmeticSubmoduleMatrixCondition
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticSubmoduleMatrix3

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core NumberField IsDedekindDomain WithZero

theorem xEqExp_2 {x : ℤᵐ⁰} (hx : x ≠ 0) : ∃ a : ℤ, x = exp a := ⟨log x, (exp_log hx).symm⟩

theorem aLeWithZero {x : ℤᵐ⁰} (h : x < 1) : x ≤ exp (-1) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_le'
  obtain ⟨a, rfl⟩ := xEqExp_2 hx
  have ha : a < 0 := exp_lt_exp.1 (h : exp a < exp 0)
  exact exp_le_exp.2 (by omega)

theorem withZeroLtOne : (exp (-1 : ℤ) : ℤᵐ⁰) < 1 :=
  (exp_lt_exp.2 (by norm_num : (-1 : ℤ) < 0) : exp (-1 : ℤ) < exp 0)

theorem addIdentity_884 {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {x y : K} (h : v y < v x) :
    v (x + y) = v x := by
  have h1 : v (x + y) ≤ v x := (v.map_add x y).trans (max_le le_rfl h.le)
  have h2 : v x ≤ max (v (x + y)) (v y) := by simpa using v.map_sub (x + y) y
  rcases le_max_iff.1 h2 with h3 | h3
  · exact le_antisymm h1 h3
  · exact absurd h3 (not_le.2 h)

theorem valuationLeOne_48 {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) {x p : K} (hp : v p = exp (-1))
    (hx : v x < 1) : v (x / p) ≤ 1 := by
  rcases eq_or_ne (v x) 0 with h0 | h0
  · rw [map_div₀, h0, zero_div]; exact zero_le'
  obtain ⟨a, ha⟩ := xEqExp_2 h0
  have h1 : a < 0 := exp_lt_exp.1 (show exp a < exp 0 by rw [← ha]; exact hx)
  rw [map_div₀, ha, hp, ← exp_sub]
  exact (exp_le_exp.2 (by omega) : exp (a - -1) ≤ exp 0)

section
variable {L : Type} [Field L] [NumberField L] {w : PrImpl L}

private theorem valuationLeOne_39 {g : L ≃ₐ[ℚ] L} (hg : ValuationCondition_2 w g) {y : L}
    (hy : w.valuation L y ≤ 1) : w.valuation L (g y) ≤ 1 := by
  have e : g y = (g y - y) + y := by ring
  rw [e]
  exact ((w.valuation L).map_add _ _).trans (max_le (hg y hy).le hy)

private theorem valuationLtOne_81 {g : L ≃ₐ[ℚ] L} (hg : ValuationCondition_2 w g) {y : L}
    (hy : w.valuation L y < 1) : w.valuation L (g y) < 1 := by
  have e : g y = (g y - y) + y := by ring
  rw [e]
  exact lt_of_le_of_lt ((w.valuation L).map_add _ _) (max_lt (hg y hy.le) hy)

theorem valuationEqOne_144 {g : L ≃ₐ[ℚ] L} (hg : ValuationCondition_2 w g) {y : L}
    (hy : w.valuation L y = 1) : w.valuation L (g y) = 1 := by
  have e : g y = y + (g y - y) := by ring
  rw [e, addIdentity_884 _ (by rw [hy]; exact hg y hy.le), hy]

theorem unfoldEquiv : ValuationCondition_2 w (1 : L ≃ₐ[ℚ] L) := by
  unfold ValuationCondition_2
  intro y _
  simp

theorem unfoldAlgEquiv {g h : L ≃ₐ[ℚ] L} (hg : ValuationCondition_2 w g) (hh : ValuationCondition_2 w h) : ValuationCondition_2 w (g * h) := by
  unfold ValuationCondition_2
  intro y hy
  have e : (g * h) y - y = (g (h y) - h y) + (h y - y) := by rw [AlgEquiv.mul_apply]; ring
  rw [e]
  exact lt_of_le_of_lt ((w.valuation L).map_add _ _)
    (max_lt (hg (h y) (valuationLeOne_39 hh hy)) (hh y hy))

theorem powZeroUnfoldEquiv {g : L ≃ₐ[ℚ] L} (hg : ValuationCondition_2 w g) (n : ℕ) : ValuationCondition_2 w (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact unfoldEquiv
  | succ n ih => rw [pow_succ]; exact unfoldAlgEquiv ih hg

theorem orderOfPowSucc {g : L ≃ₐ[ℚ] L} (hg : ValuationCondition_2 w g) : ValuationCondition_2 w g⁻¹ := by
  have h1 : g ^ (orderOf g - 1) * g = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one]
  rw [← eq_inv_of_mul_eq_one_left h1]
  exact powZeroUnfoldEquiv hg _

variable (w) in
def subgroupInProof_117 : Subgroup (L ≃ₐ[ℚ] L) where
  carrier := {g | ValuationCondition_2 w g}
  one_mem' := unfoldEquiv
  mul_mem' ha hb := unfoldAlgEquiv ha hb
  inv_mem' ha := orderOfPowSucc ha

theorem subgroupIff_6 {g : L ≃ₐ[ℚ] L} : g ∈ subgroupInProof_117 w ↔ ValuationCondition_2 w g := Iff.rfl

theorem valuationEqExp_6 {g : L ≃ₐ[ℚ] L} (hg : ValuationCondition_2 w g) {π : L}
    (hπ : w.valuation L π = exp (-1)) : w.valuation L (g π) = exp (-1) := by
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  have key : ∀ f : L ≃ₐ[ℚ] L, ValuationCondition_2 w f → w.valuation L (f π) ≤ exp (-1) := fun f hf =>
    aLeWithZero (valuationLtOne_81 hf (by rw [hπ]; exact withZeroLtOne))
  obtain ⟨a, ha⟩ := xEqExp_2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero g).2 hValueNeZero))
  obtain ⟨b, hb⟩ := xEqExp_2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero g⁻¹).2 hValueNeZero))
  have h1 : a ≤ -1 := exp_le_exp.1 (ha ▸ key g hg)
  have h2 : b ≤ -1 := exp_le_exp.1 (hb ▸ key g⁻¹ (orderOfPowSucc hg))
  have hs : g (g⁻¹ π / π) = π / g π := by
    rw [map_div₀, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have h3 := valuationLeOne_39 hg (y := g⁻¹ π / π) (by
    rw [map_div₀, hb, hπ, ← exp_sub]
    exact (exp_le_exp.2 (by omega) : exp (b - -1) ≤ exp 0))
  rw [hs, map_div₀, hπ, ha, ← exp_sub] at h3
  have h4 : -1 - a ≤ 0 := exp_le_exp.1 (h3 : exp (-1 - a) ≤ exp 0)
  rw [ha, show a = -1 by omega]

theorem valuationIdentity_236 {g : L ≃ₐ[ℚ] L} (hg : ValuationCondition_2 w g) (y : L) :
    w.valuation L (g y) = w.valuation L y := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hMaxEqIdeal := valuationEqExp_6 hg hπ
  obtain ⟨j, hj⟩ := xEqExp_2 ((Valuation.ne_zero_iff _).2 hy)
  obtain ⟨c, hc⟩ := xEqExp_2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero g).2 hy))
  have hpowImpl : (exp (-1 : ℤ) : ℤᵐ⁰) ^ j = exp (-j) := by
    have hNeInProof : (exp (-1 : ℤ) : ℤᵐ⁰) ^ j ≠ 0 := zpow_ne_zero j exp_ne_zero
    rw [← exp_log hNeInProof, log_zpow, log_exp, smul_eq_mul, mul_neg_one]
  have hu : w.valuation L (y * π ^ j) = 1 := by
    rw [map_mul, map_zpow₀, hj, hπ, hpowImpl, ← exp_add]
    exact (congrArg exp (by ring : j + -j = 0) : exp (j + -j) = exp 0)
  have hgu := valuationEqOne_144 hg hu
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀, hc, hMaxEqIdeal, hpowImpl, ← exp_add] at hgu
  have h5 : c + -j = 0 := exp_injective (hgu : exp (c + -j) = exp 0)
  rw [hc, hj, show c = j by omega]

variable (w) in
def idealValuation_3 : Ideal (w.valuation L).integer where
  carrier := {a | w.valuation L a < 1}
  add_mem' {a b} ha hb := by
    show w.valuation L ((a + b : (w.valuation L).integer) : L) < 1
    rw [AddMemClass.coe_add]
    exact lt_of_le_of_lt ((w.valuation L).map_add _ _) (max_lt ha hb)
  zero_mem' := by
    show w.valuation L ((0 : (w.valuation L).integer) : L) < 1
    simp
  smul_mem' c a ha := by
    show w.valuation L ((c • a : (w.valuation L).integer) : L) < 1
    rw [smul_eq_mul, MulMemClass.coe_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (((w.valuation L).mem_integer_iff _).1 c.2)) ha

theorem idealValuationIffValuation_2 {a : (w.valuation L).integer} : a ∈ idealValuation_3 w ↔ w.valuation L a < 1 := Iff.rfl

instance instIdealValuationIsPrime : (idealValuation_3 w).IsPrime where
  ne_top' h := by
    have h1 : (1 : (w.valuation L).integer) ∈ idealValuation_3 w := by rw [h]; exact Submodule.mem_top
    rw [idealValuationIffValuation_2] at h1
    simp at h1
  mem_or_mem' {a b} hab := by
    rw [idealValuationIffValuation_2, MulMemClass.coe_mul, map_mul] at hab
    rw [idealValuationIffValuation_2, idealValuationIffValuation_2]
    have ha := ((w.valuation L).mem_integer_iff _).1 a.2
    have hb := ((w.valuation L).mem_integer_iff _).1 b.2
    by_contra hc
    push_neg at hc
    rw [le_antisymm ha hc.1, le_antisymm hb hc.2, one_mul] at hab
    exact lt_irrefl _ hab

def valuationInteger_2 (π : L) (hπ : π ≠ 0) (g : subgroupInProof_117 w) : (w.valuation L).integer :=
  ⟨(g : L ≃ₐ[ℚ] L) π / π, ((w.valuation L).mem_integer_iff _).2 (le_of_eq (by
    rw [map_div₀, valuationIdentity_236 (subgroupIff_6.1 g.2),
      div_self ((Valuation.ne_zero_iff _).2 hπ)]))⟩

theorem valuationIntegerIdentity_5 (π : L) (hπ : π ≠ 0) (g : subgroupInProof_117 w) :
    (valuationInteger_2 π hπ g : L) = (g : L ≃ₐ[ℚ] L) π / π := rfl

theorem valuationEqOne_156 (π : L) (hπ : π ≠ 0) (g : subgroupInProof_117 w) :
    w.valuation L ((g : L ≃ₐ[ℚ] L) π / π) = 1 := by
  rw [map_div₀, valuationIdentity_236 (subgroupIff_6.1 g.2), div_self ((Valuation.ne_zero_iff _).2 hπ)]

variable (w) in
def subgroupValuation (π : L) (hπ : π ≠ 0) : subgroupInProof_117 w →* (w.valuation L).integer ⧸ idealValuation_3 w where
  toFun g := Ideal.Quotient.mk _ (valuationInteger_2 π hπ g)
  map_one' := by
    rw [show valuationInteger_2 π hπ 1 = 1 from Subtype.ext (by simp [valuationIntegerIdentity_5, hπ]), map_one]
  map_mul' g h := by
    rw [← map_mul, Ideal.Quotient.eq, idealValuationIffValuation_2, AddSubgroupClass.coe_sub, MulMemClass.coe_mul,
      valuationIntegerIdentity_5, valuationIntegerIdentity_5, valuationIntegerIdentity_5, Subgroup.coe_mul, AlgEquiv.mul_apply]
    have hg := subgroupIff_6.1 g.2
    have hh : (h : L ≃ₐ[ℚ] L) π = ((h : L ≃ₐ[ℚ] L) π / π) * π := (div_mul_cancel₀ _ hπ).symm
    have ha := valuationEqOne_156 π hπ h
    generalize (h : L ≃ₐ[ℚ] L) π / π = a at hh ha
    rw [hh, map_mul, show (g : L ≃ₐ[ℚ] L) a * (g : L ≃ₐ[ℚ] L) π / π - (g : L ≃ₐ[ℚ] L) π / π * a =
      ((g : L ≃ₐ[ℚ] L) π / π) * ((g : L ≃ₐ[ℚ] L) a - a) by ring, map_mul, valuationEqOne_156 π hπ g, one_mul]
    exact hg a ha.le

theorem valuationLtOne_179 (π : L) (hπ : π ≠ 0) {g : subgroupInProof_117 w}
    (hg : subgroupValuation w π hπ g = 1) : w.valuation L ((g : L ≃ₐ[ℚ] L) π / π - 1) < 1 := by
  change Ideal.Quotient.mk _ (valuationInteger_2 π hπ g) = 1 at hg
  rw [← map_one (Ideal.Quotient.mk (idealValuation_3 w)), Ideal.Quotient.eq, idealValuationIffValuation_2,
    AddSubgroupClass.coe_sub, valuationIntegerIdentity_5, OneMemClass.coe_one] at hg
  exact hg

def rangeInProof_111 (h : L ≃ₐ[ℚ] L) (m : ℕ) (y : L) : L := (m : L)⁻¹ * ∑ j ∈ Finset.range m, (h ^ j) y

theorem rangeIdentity_250 {h : L ≃ₐ[ℚ] L} {m : ℕ} (hm : h ^ m = 1) (y : L) :
    h (rangeInProof_111 h m y) = rangeInProof_111 h m y := by
  unfold rangeInProof_111
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  have e1 := Finset.sum_range_succ (fun j => (h ^ j) y) m
  have e2 := Finset.sum_range_succ' (fun j => (h ^ j) y) m
  simp only [hm, pow_zero, AlgEquiv.one_apply] at e1 e2
  have e3Impl : ∀ j : ℕ, h ((h ^ j) y) = (h ^ (j + 1)) y := fun j => by rw [pow_succ', AlgEquiv.mul_apply]
  simp only [e3Impl]
  linear_combination e1 - e2

theorem rangeIdentity_179 {h : L ≃ₐ[ℚ] L} {m : ℕ} (hm : (m : L) ≠ 0) (y : L) :
    y - rangeInProof_111 h m y = (m : L)⁻¹ * ∑ j ∈ Finset.range m, (y - (h ^ j) y) := by
  unfold rangeInProof_111
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ hm, one_mul]

theorem injectiveSubgroupValuation {q : ℕ} (hw : Over w q) (hcard : Nat.card (L ≃ₐ[ℚ] L) < q) {π : L}
    (hπ : w.valuation L π = exp (-1)) (hValueNeZero : π ≠ 0) : Function.Injective (subgroupValuation w π hValueNeZero) := by
  rw [injective_iff_map_eq_one]
  intro h hχ
  have hHIPos : ValuationCondition_2 w (h : L ≃ₐ[ℚ] L) := subgroupIff_6.1 h.2
  have hm0 : 0 < orderOf (h : L ≃ₐ[ℚ] L) := orderOf_pos _
  have hmqImpl : orderOf (h : L ≃ₐ[ℚ] L) < q :=
    lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard _)) hcard
  have algebraMapInProof_147 : w.valuation L ((orderOf (h : L ≃ₐ[ℚ] L) : L)⁻¹) = 1 := by
    rw [map_inv₀, Arithmetic.WittVectorMethod.Loc.valuationEqOne_59 hw
      (Nat.coprime_of_lt_prime hm0.ne' hmqImpl hw.1), inv_one]
  have hLogLeL : (orderOf (h : L ≃ₐ[ℚ] L) : L) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have hpowImpl : (h : L ≃ₐ[ℚ] L) ^ orderOf (h : L ≃ₐ[ℚ] L) = 1 := pow_orderOf_eq_one _
  have aevalInProof_80 : ∀ y, w.valuation L y ≤ 1 →
      w.valuation L (y - rangeInProof_111 (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) y) < 1 := by
    intro y hy
    rw [rangeIdentity_179 hLogLeL, map_mul, algebraMapInProof_147, one_mul]
    refine (w.valuation L).map_sum_lt one_ne_zero fun j _ => ?_
    rw [Valuation.map_sub_swap]
    exact powZeroUnfoldEquiv hHIPos j y hy
  have infinitePlaceInProof_41 : ∀ j : ℕ, w.valuation L (((h : L ≃ₐ[ℚ] L) ^ j) π / π - 1) < 1 := by
    intro j
    have := valuationLtOne_179 π hValueNeZero (g := h ^ j) (by rw [map_pow, hχ, one_pow])
    simpa using this
  set p := rangeInProof_111 (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) π with hp
  have hValuationEqBy_41 : w.valuation L (π - p) ≤ exp (-1) * exp (-1) := by
    rw [hp, rangeIdentity_179 hLogLeL, map_mul, algebraMapInProof_147, one_mul]
    refine (w.valuation L).map_sum_le fun j _ => ?_
    have e : π - ((h : L ≃ₐ[ℚ] L) ^ j) π = π * -(((h : L ≃ₐ[ℚ] L) ^ j) π / π - 1) := by
      field_simp
      ring
    rw [e, map_mul, Valuation.map_neg, hπ]
    exact mul_le_mul' le_rfl (aLeWithZero (infinitePlaceInProof_41 j))
  have hlt : w.valuation L (p - π) < w.valuation L π := by
    rw [Valuation.map_sub_swap, hπ]
    exact lt_of_le_of_lt hValuationEqBy_41 (show exp (-1) * exp (-1) < exp (-1) from
      (exp_lt_exp.2 (by norm_num) : exp (-1 + -1 : ℤ) < exp (-1)))
  have hpvImpl : w.valuation L p = exp (-1) := by
    have e : p = π + (p - π) := by ring
    rw [e, addIdentity_884 _ hlt, hπ]
  have hp0 : p ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hpvImpl
    exact exp_ne_zero hpvImpl.symm
  have hRangeIdentityIdentity_4 : (h : L ≃ₐ[ℚ] L) p = p := rangeIdentity_250 hpowImpl π
  have hstepImpl : ∀ n : ℕ, ∀ y, w.valuation L y ≤ 1 →
      w.valuation L ((h : L ≃ₐ[ℚ] L) y - y) ≤ exp (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => intro y hy; simpa using (hHIPos y hy).le
    | succ n ih =>
      intro y hy
      set a := rangeInProof_111 (h : L ≃ₐ[ℚ] L) (orderOf (h : L ≃ₐ[ℚ] L)) y with ha
      have hRangeIdentityIdentity_6 : (h : L ≃ₐ[ℚ] L) a = a := rangeIdentity_250 hpowImpl y
      have hy1 := valuationLeOne_48 (w.valuation L) hpvImpl (aevalInProof_80 y hy)
      have e : p * ((y - a) / p) = y - a := by field_simp
      calc w.valuation L ((h : L ≃ₐ[ℚ] L) y - y)
          = w.valuation L (p * ((h : L ≃ₐ[ℚ] L) ((y - a) / p) - (y - a) / p)) := by
            congr 1
            conv_lhs => rw [show y = a + p * ((y - a) / p) by rw [e]; ring]
            rw [map_add, map_mul, hRangeIdentityIdentity_6, hRangeIdentityIdentity_4]
            ring
        _ = exp (-1) * w.valuation L ((h : L ≃ₐ[ℚ] L) ((y - a) / p) - (y - a) / p) := by
            rw [map_mul, hpvImpl]
        _ ≤ exp (-1) * exp (-(n : ℤ)) := mul_le_mul' le_rfl (ih _ hy1)
        _ = exp (-((n + 1 : ℕ) : ℤ)) := by
            rw [← exp_add]
            congr 1
            push_cast
            ring
  have hValuation_10 : ∀ y, w.valuation L y ≤ 1 → (h : L ≃ₐ[ℚ] L) y = y := by
    intro y hy
    by_contra hNeInProof
    obtain ⟨c, hc⟩ := xEqExp_2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 hNeInProof))
    have h1 := hstepImpl ((-c).toNat + 1) y hy
    rw [hc] at h1
    have h2 := exp_le_exp.1 h1
    push_cast at h2
    omega
  have hfix : ∀ y, (h : L ≃ₐ[ℚ] L) y = y := by
    intro y
    by_cases hy : w.valuation L y ≤ 1
    · exact hValuation_10 y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    obtain ⟨c, hc⟩ := xEqExp_2 ((Valuation.ne_zero_iff _).2 hy0)
    have hc0 : 0 < c := by
      rw [hc] at hy
      push_neg at hy
      exact exp_lt_exp.1 (hy : exp 0 < exp c)
    have hinv : w.valuation L y⁻¹ ≤ 1 := by
      rw [map_inv₀, hc, inv_exp]
      exact (exp_le_exp.2 (by omega) : exp (-c) ≤ exp 0)
    have h1 := hValuation_10 y⁻¹ hinv
    rw [map_inv₀] at h1
    exact inv_injective h1
  exact Subtype.ext (AlgEquiv.ext fun y => by simpa using hfix y)

end

end Arithmetic.WittVectorMethod.NumberFieldSide

open Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.NumberFieldSide WithZero in
theorem Arithmetic.WittVectorMethod.NumberFieldSide.arithmeticSubmoduleMatrix_53 : Arithmetic.WittVectorMethod.NumberFieldSide.NumberFieldIsGaloisCondition_17 := by
  unfold Arithmetic.WittVectorMethod.NumberFieldSide.NumberFieldIsGaloisCondition_17
  intro L _ _ _ w q hw hcard
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  haveI : IsCyclic (subgroupInProof_117 w) :=
    isCyclic_of_injective_ringHom (subgroupValuation w π hValueNeZero) (injectiveSubgroupValuation hw hcard hπ hValueNeZero)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := subgroupInProof_117 w)
  refine ⟨g, ?_⟩
  unfold SubgroupZpowersCondition
  refine ⟨subgroupIff_6.1 g.2, fun h hh => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨h, subgroupIff_6.2 hh⟩)
  exact Subgroup.mem_zpowers_iff.2 ⟨k, by simpa using congrArg Subtype.val hk⟩
