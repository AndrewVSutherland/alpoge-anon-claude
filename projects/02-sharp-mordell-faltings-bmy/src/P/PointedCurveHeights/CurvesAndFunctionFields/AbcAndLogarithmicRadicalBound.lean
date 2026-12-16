import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace orderIff_3

open Polynomial

section Digits

variable {k R : Type} [Field k] [CommRing R] (ι : k →+* R) (ϖ : R)
  (hd : ∀ x : R, ∃ c : k, ϖ ∣ x - ι c)

def signType (x : R) : k := (hd x).choose

theorem signTypeDivisibility (x : R) : ϖ ∣ x - ι (signType ι ϖ hd x) := (hd x).choose_spec

def polynomialIdentity_2 (x : R) : R := (signTypeDivisibility ι ϖ hd x).choose

theorem evalPolynomialIdentity (x : R) : x - ι (signType ι ϖ hd x) = ϖ * polynomialIdentity_2 ι ϖ hd x :=
  (signTypeDivisibility ι ϖ hd x).choose_spec

def aevalEqZero_4 (n : ℕ) (x : R) : k := signType ι ϖ hd ((polynomialIdentity_2 ι ϖ hd)^[n] x)

theorem signTypeEqA (hϖ : ¬IsUnit ϖ) {x : R} {a : k} (h : ϖ ∣ x - ι a) :
    signType ι ϖ hd x = a := by
  by_contra hNeInProof
  have h2 : ϖ ∣ ι (a - signType ι ϖ hd x) := by
    have := dvd_sub (signTypeDivisibility ι ϖ hd x) h
    rw [map_sub]
    convert this using 1
    ring
  exact hϖ (isUnit_of_dvd_unit h2 ((sub_ne_zero.2 (Ne.symm hNeInProof)).isUnit.map ι))

def rootIff (x : R) : PowerSeries k := PowerSeries.mk fun n => aevalEqZero_4 ι ϖ hd n x

theorem powerSeriesIdentity_18 (x : R) (i : ℕ) :
    PowerSeries.coeff i (rootIff ι ϖ hd x) = aevalEqZero_4 ι ϖ hd i x :=
  PowerSeries.coeff_mk _ _

theorem powerSeriesExpand (n : ℕ) (x : R) :
    x = (PowerSeries.trunc n (rootIff ι ϖ hd x)).eval₂ ι ϖ + ϖ ^ n * (polynomialIdentity_2 ι ϖ hd)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PowerSeries.trunc_succ, eval₂_add, eval₂_monomial, Function.iterate_succ_apply',
      powerSeriesIdentity_18]
    have := evalPolynomialIdentity ι ϖ hd ((polynomialIdentity_2 ι ϖ hd)^[n] x)
    unfold aevalEqZero_4
    linear_combination ih + ϖ ^ n * this

variable [IsDomain R]

theorem coeffIdentity_323 (hϖ : ¬IsUnit ϖ) (hValueNeZero_16 : ϖ ≠ 0) : ∀ (n : ℕ) (x : R) (p : k[X]) (y : R),
    x = p.eval₂ ι ϖ + ϖ ^ n * y → ∀ i < n, aevalEqZero_4 ι ϖ hd i x = p.coeff i := by
  intro n
  induction n with
  | zero => intro x p y _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro x p y hx i hi
    have hp : p.eval₂ ι ϖ = ϖ * p.divX.eval₂ ι ϖ + ι (p.coeff 0) := by
      conv_lhs => rw [← X_mul_divX_add p]
      simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
    have h1 : x - ι (p.coeff 0) = ϖ * (p.divX.eval₂ ι ϖ + ϖ ^ n * y) := by
      rw [hx, hp]; ring
    have hd0Impl : signType ι ϖ hd x = p.coeff 0 := signTypeEqA ι ϖ hd hϖ ⟨_, h1⟩
    have hs : polynomialIdentity_2 ι ϖ hd x = p.divX.eval₂ ι ϖ + ϖ ^ n * y := by
      apply mul_left_cancel₀ hValueNeZero_16
      rw [← evalPolynomialIdentity, hd0Impl, h1]
    rcases i with _ | i
    · exact hd0Impl
    · have := ih (polynomialIdentity_2 ι ϖ hd x) p.divX y hs i (Nat.lt_of_succ_lt_succ hi)
      rw [coeff_divX] at this
      unfold aevalEqZero_4
      rw [Function.iterate_succ_apply]
      exact this

variable (hϖ : ¬IsUnit ϖ) (hValueNeZero_16 : ϖ ≠ 0)
include hϖ hValueNeZero_16

theorem rootIffEqPowerSeries_2 (c : k) : rootIff ι ϖ hd (ι c) = PowerSeries.C c := by
  ext i
  rw [powerSeriesIdentity_18,
    coeffIdentity_323 ι ϖ hd hϖ hValueNeZero_16 (i + 1) (ι c) (Polynomial.C c) 0 (by simp) i (Nat.lt_succ_self i),
    Polynomial.coeff_C, PowerSeries.coeff_C]

theorem rootIffEqPowerSeries : rootIff ι ϖ hd ϖ = PowerSeries.X := by
  ext i
  rw [powerSeriesIdentity_18, coeffIdentity_323 ι ϖ hd hϖ hValueNeZero_16 (i + 1) ϖ Polynomial.X 0 (by simp) i (Nat.lt_succ_self i),
    Polynomial.coeff_X, PowerSeries.coeff_X]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem rootIffIdentity_8 (x y : R) :
    rootIff ι ϖ hd (x + y) = rootIff ι ϖ hd x + rootIff ι ϖ hd y := by
  ext i
  have hx := powerSeriesExpand ι ϖ hd (i + 1) x
  have hy := powerSeriesExpand ι ϖ hd (i + 1) y
  have := coeffIdentity_323 ι ϖ hd hϖ hValueNeZero_16 (i + 1) (x + y)
    (PowerSeries.trunc (i + 1) (rootIff ι ϖ hd x) + PowerSeries.trunc (i + 1) (rootIff ι ϖ hd y))
    ((polynomialIdentity_2 ι ϖ hd)^[i + 1] x + (polynomialIdentity_2 ι ϖ hd)^[i + 1] y)
    (by rw [eval₂_add]; linear_combination hx + hy) i (Nat.lt_succ_self i)
  rw [map_add]
  simp only [powerSeriesIdentity_18] at this ⊢
  rw [this, Polynomial.coeff_add]
  simp only [PowerSeries.coeff_trunc, Nat.lt_succ_self, ↓reduceIte, powerSeriesIdentity_18]

theorem rootIffIdentity_4 (x y : R) :
    rootIff ι ϖ hd (x * y) = rootIff ι ϖ hd x * rootIff ι ϖ hd y := by
  ext i
  have hx := powerSeriesExpand ι ϖ hd (i + 1) x
  have hy := powerSeriesExpand ι ϖ hd (i + 1) y
  set a := PowerSeries.trunc (i + 1) (rootIff ι ϖ hd x)
  set b := PowerSeries.trunc (i + 1) (rootIff ι ϖ hd y)
  set s := (polynomialIdentity_2 ι ϖ hd)^[i + 1] x
  set t := (polynomialIdentity_2 ι ϖ hd)^[i + 1] y
  have := coeffIdentity_323 ι ϖ hd hϖ hValueNeZero_16 (i + 1) (x * y) (a * b)
    (a.eval₂ ι ϖ * t + s * b.eval₂ ι ϖ + ϖ ^ (i + 1) * s * t)
    (by rw [eval₂_mul]; linear_combination y * hx + (a.eval₂ ι ϖ + ϖ ^ (i + 1) * s) * hy)
    i (Nat.lt_succ_self i)
  rw [powerSeriesIdentity_18, this, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ (Nat.lt_succ_self i),
    ← Polynomial.coe_mul, Polynomial.coeff_coe]

def J : R →+* PowerSeries k where
  toFun := rootIff ι ϖ hd
  map_one' := by simpa using rootIffEqPowerSeries_2 ι ϖ hd hϖ hValueNeZero_16 1
  map_mul' := rootIffIdentity_4 ι ϖ hd hϖ hValueNeZero_16
  map_zero' := by simpa using rootIffEqPowerSeries_2 ι ϖ hd hϖ hValueNeZero_16 0
  map_add' := rootIffIdentity_8 ι ϖ hd hϖ hValueNeZero_16

end Digits

end orderIff_3

namespace orderIff_3

open scoped LaurentSeries

section FiniteDimensionalSubalgebraCondition

variable {k : Type} [Field k]

theorem hahnSeriesNonneg (g : PowerSeries k) : 0 ≤ (HahnSeries.ofPowerSeries ℤ k g).order := by
  by_cases hg : g = 0
  · simp [hg]
  · have hNeInProof : HahnSeries.ofPowerSeries ℤ k g ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
    by_contra hlt
    have hlt := not_le.1 hlt
    exact (mt HahnSeries.coeff_order_eq_zero.1 hNeInProof) (by simp [PowerSeries.coeff_coe, hlt])

theorem oneLeHahnSeries (g : PowerSeries k) (hg : g ≠ 0) (h0 : PowerSeries.coeff 0 g = 0) :
    1 ≤ (HahnSeries.ofPowerSeries ℤ k g).order := by
  have hNeInProof : HahnSeries.ofPowerSeries ℤ k g ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  rw [HahnSeries.le_order_iff_forall hNeInProof]
  intro j hj
  rw [PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · have : j = 0 := by omega
    subst this
    simpa using h0

theorem orderEqZero_2 (x : k⸨X⸩) (hx : x ≠ 0) : x.order + x⁻¹.order = 0 := by
  rw [← HahnSeries.order_mul hx (inv_ne_zero hx), mul_inv_cancel₀ hx, HahnSeries.order_one]

def abc_and_logarithmicRadicalBound (k : Type) [Field k] : ValuationSubring k⸨X⸩ where
  carrier := {x | 0 ≤ x.order}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    by_cases h : a = 0
    · simp [h]
    by_cases h' : b = 0
    · simp [h']
    rw [HahnSeries.order_mul h h']
    omega
  one_mem' := by simp [HahnSeries.order_one]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    by_cases h : a + b = 0
    · simp [h]
    exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [HahnSeries.order_neg] using ha
  mem_or_inv_mem' x := by
    simp only [Set.mem_ofPred_eq]
    by_cases h : x = 0
    · simp [h]
    have := orderEqZero_2 x h
    omega

theorem abcAndLogarithmicRadicalBoundIffIs (x : k⸨X⸩) : x ∈ abc_and_logarithmicRadicalBound k ↔ 0 ≤ x.order := Iff.rfl

end FiniteDimensionalSubalgebraCondition

theorem wMembership_13 {K : Type} [Field K] {P : ValuationSubring K} {a : P}
    (h : IsUnit a) : (a : K)⁻¹ ∈ P := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have h1 : (a : K) * b = 1 := by exact_mod_cast congrArg Subtype.val hb
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact b.2

end orderIff_3

namespace orderIff_3

open scoped LaurentSeries

theorem algebraMapEqHahnSeries_3 {k : Type} [Field k] (c : k) : algebraMap k k⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

theorem toRingHomNonneg {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (c : k) :
    0 ≤ (j.toRingHom (algebraMap k K c)).order := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rw [algebraMapEqHahnSeries_3, HahnSeries.order_C]

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem orderIff_11 (j : K →ₐ[k] k⸨X⸩) :
    ∃ P ∈ maximalIdealEqLog k K, ∀ f, 0 ≤ (j f).order ↔ f ∈ P := by
  refine ⟨(abc_and_logarithmicRadicalBound k).comap j.toRingHom, ⟨fun c => ?_, fun y hy => ?_⟩, fun f => Iff.rfl⟩
  · exact toRingHomNonneg j c
  · set c := (j y).coeff 0
    set z := y - algebraMap k K c
    have hz : z ∈ (abc_and_logarithmicRadicalBound k).comap j.toRingHom := sub_mem hy (by
      exact toRingHomNonneg j c)
    refine ⟨c, ?_⟩
    change ((abc_and_logarithmicRadicalBound k).comap j.toRingHom).valuation z < 1
    by_cases hz0Impl : z = 0
    · rw [hz0Impl, map_zero]; exact zero_lt_one
    have h := ((abc_and_logarithmicRadicalBound k).comap j.toRingHom).valuation_lt_one_iff ⟨z, hz⟩
    simp only at h
    refine h.1 ?_
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hinv := wMembership_13 hu
    simp only [ValuationSubring.mem_comap, abcAndLogarithmicRadicalBoundIffIs] at hinv hz
    have iooCarrier_5 : (j.toRingHom z) ≠ 0 := by simpa using hz0Impl
    have hc0 : (j.toRingHom z).coeff 0 = 0 := by
      simp [z, c, HahnSeries.coeff_sub, algebraMapEqHahnSeries_3, HahnSeries.C_apply]
    have h1 : 1 ≤ (j.toRingHom z).order := by
      rw [HahnSeries.le_order_iff_forall iooCarrier_5]
      intro i hi
      rcases lt_or_eq_of_le (show i ≤ 0 by omega) with h2 | h2
      · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le h2 hz)
      · rw [h2]; exact hc0
    have := orderEqZero_2 _ iooCarrier_5
    rw [map_inv₀] at hinv
    omega

end orderIff_3

namespace orderIff_3

open scoped LaurentSeries

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem orderIff_13 (P : ValuationSubring K) (hP : P ∈ maximalIdealEqLog k K)
    [IsDiscreteValuationRing P] :
    ∃ j : K →ₐ[k] k⸨X⸩, (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ P := by
  obtain ⟨hk, hres⟩ := hP
  let ι : k →+* P := (algebraMap k K).codRestrict P hk
  obtain ⟨ϖ, hirr⟩ := IsDiscreteValuationRing.exists_irreducible P
  have hϖ : ¬IsUnit ϖ := hirr.not_isUnit
  have hValueNeZero_16 : ϖ ≠ 0 := hirr.ne_zero
  have hmax : ∀ x : P, x ∈ IsLocalRing.maximalIdeal P ↔ ϖ ∣ x := fun x => by
    rw [hirr.maximalIdeal_eq, Ideal.mem_span_singleton]
  have hd : ∀ x : P, ∃ c : k, ϖ ∣ x - ι c := by
    intro x
    obtain ⟨c, hc⟩ := hres x x.2
    refine ⟨c, (hmax _).1 ((P.valuation_lt_one_iff _).2 ?_)⟩
    simpa [ι] using hc
  let fromBlocksInProof := J ι ϖ hd hϖ hValueNeZero_16
  have hFromBlocksEqPowerSeries : fromBlocksInProof ϖ = PowerSeries.X := rootIffEqPowerSeries ι ϖ hd hϖ hValueNeZero_16
  have hJcImpl : ∀ c, fromBlocksInProof (ι c) = PowerSeries.C c := rootIffEqPowerSeries_2 ι ϖ hd hϖ hValueNeZero_16
  have h0 : ∀ x, PowerSeries.coeff 0 (fromBlocksInProof x) = signType ι ϖ hd x := fun x => by
    show PowerSeries.coeff 0 (rootIff ι ϖ hd x) = _
    rw [powerSeriesIdentity_18]
    rfl
  have hinj : Function.Injective fromBlocksInProof := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hNeInProof
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hNeInProof hirr
    rw [map_mul, map_pow, hFromBlocksEqPowerSeries] at hx
    have hc := PowerSeries.coeff_mul_X_pow (fromBlocksInProof u) n 0
    rw [zero_add, hx, map_zero, h0] at hc
    have hRangeNotMem := signTypeDivisibility ι ϖ hd u
    rw [← hc, map_zero, sub_zero] at hRangeNotMem
    exact hϖ (isUnit_of_dvd_unit hRangeNotMem u.isUnit)
  let g : P →+* k⸨X⸩ := (HahnSeries.ofPowerSeries ℤ k).comp fromBlocksInProof
  have hg : Function.Injective g := HahnSeries.ofPowerSeries_injective.comp hinj
  let mvPolynomialInProof_22 : K →+* k⸨X⸩ := IsFractionRing.lift hg
  have hJNeR : ∀ x : P, mvPolynomialInProof_22 (x : K) = g x := fun x => IsFractionRing.lift_algebraMap hg x
  let j : K →ₐ[k] k⸨X⸩ :=
    { mvPolynomialInProof_22 with
      commutes' := fun c => by
        change mvPolynomialInProof_22 ((ι c : P) : K) = _
        rw [hJNeR, RingHom.comp_apply, hJcImpl, HahnSeries.ofPowerSeries_C, algebraMapEqHahnSeries_3] }
  have hj : ∀ f, j f = mvPolynomialInProof_22 f := fun _ => rfl
  refine ⟨j, ⟨(ϖ : K), ?_⟩, fun f => ⟨fun hf' => ?_, fun hf => ?_⟩⟩
  · rw [hj, hJNeR, RingHom.comp_apply, hFromBlocksEqPowerSeries, HahnSeries.ofPowerSeries_X,
      HahnSeries.order_single one_ne_zero]
  · by_contra hf
    have rEqZero : f ≠ 0 := fun h => hf (h ▸ P.zero_mem)
    have hfi : f⁻¹ ∈ P := (P.mem_or_inv_mem f).resolve_left hf
    let y : P := ⟨f⁻¹, hfi⟩
    have hy0 : y ≠ 0 := fun h => inv_ne_zero rEqZero (congrArg Subtype.val h)
    have hyuImpl : ¬IsUnit y := fun hu => hf (by simpa [y] using wMembership_13 hu)
    have hdy : signType ι ϖ hd y = 0 := signTypeEqA ι ϖ hd hϖ (by
      rw [map_zero, sub_zero]
      exact (hmax y).1 ((IsLocalRing.mem_maximalIdeal _).2 hyuImpl))
    have h1 : 1 ≤ (j f⁻¹).order := by
      change 1 ≤ (mvPolynomialInProof_22 ((y : P) : K)).order
      rw [hJNeR, RingHom.comp_apply]
      exact oneLeHahnSeries _ (fun h => hy0 (hinj (by rw [h, map_zero]))) (by rw [h0, hdy])
    have := orderEqZero_2 (j f) ((map_ne_zero j).2 rEqZero)
    rw [← map_inv₀] at this
    omega
  · change 0 ≤ (mvPolynomialInProof_22 ((⟨f, hf⟩ : P) : K)).order
    rw [hJNeR, RingHom.comp_apply]
    exact hahnSeriesNonneg _

end orderIff_3

theorem orderIff_3 : IsDiscreteValuationRingOrder := by
  intro k K _ _ _
  exact ⟨fun P hP _ => orderIff_3.orderIff_13 P hP,
    fun j => orderIff_3.orderIff_11 j⟩

end Arithmetic.SmoothCurve
