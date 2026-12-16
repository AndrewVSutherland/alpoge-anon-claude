module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial IntermediateField

namespace CharZeroAlgebraicClosureCondition

def evalAevalAeval {B : Type} [CommRing B] [Algebra ℚ B] (t u w : B) (s : BinaryPolynomialImpl[X]) : B :=
  s.eval₂ (aevalAeval t u).toRingHom w

lemma aevalAevalIdentity_39 {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ B] [Algebra ℚ C]
    (φ : B →ₐ[ℚ] C) (x y : B) (p : BinaryPolynomialImpl) : φ (aevalAeval x y p) = aevalAeval (φ x) (φ y) p := by
  have : φ.comp (aevalAeval x y) = aevalAeval (φ x) (φ y) :=
    (aevalAevalEquiv ℚ C).symm.injective (by simp)
  exact congr($this p)

lemma aevalAevalEqEval {B : Type} [CommRing B] [Algebra ℚ B] (x y : B) (p : BinaryPolynomialImpl) :
    aevalAeval x y p = p.eval₂ (aeval x).toRingHom y := by
  have : aevalAeval x y = (eval₂RingHom (aeval x).toRingHom y).toRatAlgHom :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congr($this p)

lemma aevalAevalInProof_10 (p : BinaryPolynomialImpl) : aevalAeval (R := ℚ) (C X : BinaryPolynomialImpl) X p = p := by
  have : aevalAeval (R := ℚ) (C X : BinaryPolynomialImpl) X = AlgHom.id ℚ BinaryPolynomialImpl :=
    (aevalAevalEquiv ℚ BinaryPolynomialImpl).symm.injective (by simp)
  exact congr($this p)

lemma unfoldHomEvalEq {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ B] [Algebra ℚ C]
    (φ : B →+* C) (t u w : B) (s : BinaryPolynomialImpl[X]) : φ (evalAevalAeval t u w s) = evalAevalAeval (φ t) (φ u) (φ w) s := by
  unfold evalAevalAeval
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => aevalAevalIdentity_39 φ.toRatAlgHom t u p

lemma aevalAevalMemSubalgebra {B : Type} [CommRing B] [Algebra ℚ B] (S : Subalgebra ℚ B) {x y : B}
    (hx : x ∈ S) (hy : y ∈ S) (p : BinaryPolynomialImpl) : aevalAeval x y p ∈ S := by
  have := aevalAevalIdentity_39 S.val ⟨x, hx⟩ ⟨y, hy⟩ p
  simp only [Subalgebra.coe_val] at this
  exact this ▸ (aevalAeval (⟨x, hx⟩ : S) ⟨y, hy⟩ p).2

lemma sMembership_45 {B : Type} [CommRing B] [Algebra ℚ B] (S : Subalgebra ℚ B) {t u w : B}
    (ht : t ∈ S) (hu : u ∈ S) (hw : w ∈ S) (s : BinaryPolynomialImpl[X]) : evalAevalAeval t u w s ∈ S := by
  have := unfoldHomEvalEq S.val.toRingHom ⟨t, ht⟩ ⟨u, hu⟩ ⟨w, hw⟩ s
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at this
  exact this ▸ (evalAevalAeval (⟨t, ht⟩ : S) ⟨u, hu⟩ ⟨w, hw⟩ s).2

def polynomialAlgebraicNumbers_2 (c : BinaryPolynomialImpl) (s : BinaryPolynomialImpl[X]) : BinaryPolynomialImpl[X] := C c - C X * X * s

lemma aevalAevalIdentity_40 {B : Type} [CommRing B] [Algebra ℚ B] (t u w : B) (c : BinaryPolynomialImpl) (s : BinaryPolynomialImpl[X]) :
    evalAevalAeval t u w (polynomialAlgebraicNumbers_2 c s) = aevalAeval t u c - u * w * evalAevalAeval t u w s := by
  simp [evalAevalAeval, polynomialAlgebraicNumbers_2]

lemma aevalAevalEqZero_4 (f A : BinaryPolynomialImpl) (δ : BinaryPolynomialImpl[X]) (hA : A ≠ 0)
    (hrel : evalAevalAeval (ι f) (ι A * (ι (C X * A))⁻¹) (ι (derivative f) * (ι (C X * A))⁻¹) δ = 0)
    {Ω : Type} [Field Ω] [CharZero Ω] (x ρ : Ω) (hx : x ≠ 0) (hα : aevalAeval x ρ A ≠ 0) :
    evalAevalAeval (aevalAeval x ρ f) (aevalAeval x ρ A * (x * aevalAeval x ρ A)⁻¹)
      (aevalAeval x ρ (derivative f) * (x * aevalAeval x ρ A)⁻¹) δ = 0 := by
  set m : BinaryPolynomialImpl := C X * A
  have hm0 : m ≠ 0 := mul_ne_zero (by simp) hA
  have hAlgebraMapBound_7 : IsUnit (algebraMap BinaryPolynomialImpl E m) :=
    (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomialImpl E)).mpr hm0 |>.isUnit
  have hIsUnitEqBy_5 : IsUnit ((aevalAeval x ρ).toRingHom m) := by
    refine Ne.isUnit ?_
    change aevalAeval x ρ (C X * A) ≠ 0
    rw [map_mul, aevalAeval_X]
    exact mul_ne_zero hx hα
  let R := Localization.Away m
  let hMap_297 : R →+* E := IsLocalization.Away.lift m hAlgebraMapBound_7
  let isLocalizationAway_8 : R →+* Ω := IsLocalization.Away.lift m hIsUnitEqBy_5
  let κ : R := IsLocalization.Away.invSelf m
  have hκ : κ * algebraMap BinaryPolynomialImpl R m = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := R) m
  have hE : ∀ p, hMap_297 (algebraMap BinaryPolynomialImpl R p) = ι p := fun p => IsLocalization.lift_eq _ p
  have mvPowerSeriesPderiv : ∀ p, isLocalizationAway_8 (algebraMap BinaryPolynomialImpl R p) = aevalAeval x ρ p := fun p => IsLocalization.lift_eq _ p
  have algebraMapK : hMap_297 κ = (ι m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hE, ← map_mul, hκ, map_one]
  have hAevalAevalIdentity_8 : isLocalizationAway_8 κ = (aevalAeval x ρ m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← mvPowerSeriesPderiv, ← map_mul, hκ, map_one]
  set r := evalAevalAeval (algebraMap BinaryPolynomialImpl R f) (algebraMap BinaryPolynomialImpl R A * κ)
    (algebraMap BinaryPolynomialImpl R (derivative f) * κ) δ
  have hAevalIdentity_20 : hMap_297 r = 0 := by
    rw [unfoldHomEvalEq]
    simpa only [map_mul, hE, algebraMapK] using hrel
  have hAevalAeval : isLocalizationAway_8 r = 0 := by
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (S := R) m r
    have h1 := congr(hMap_297 $hp)
    rw [map_mul, hAevalIdentity_20, zero_mul, hE] at h1
    have hp0 : p = 0 := (map_eq_zero_iff _ (IsFractionRing.injective BinaryPolynomialImpl E)).mp h1.symm
    have h2 := congr(isLocalizationAway_8 $hp)
    rw [map_mul, hp0, map_zero, map_zero, map_pow, mvPowerSeriesPderiv] at h2
    exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ hIsUnitEqBy_5.ne_zero)
  rw [unfoldHomEvalEq] at hAevalAeval
  simpa only [map_mul, mvPowerSeriesPderiv, hAevalAevalIdentity_8, m, aevalAeval_X] using hAevalAeval

lemma valuationEqOne_127 {Ω : Type} [Field Ω] [CharZero Ω] (O : ValuationSubring Ω)
    (hQ : ∀ q : ℚ, (q : Ω) ∈ O) {q : ℚ} (hq : q ≠ 0) : O.valuation (q : Ω) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hQ q)
  have h2 := (O.valuation_le_one_iff _).mpr (hQ q⁻¹)
  have hNeInProof : O.valuation (q : Ω) ≠ 0 := by simpa using hq
  rw [Rat.cast_inv, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr hNeInProof)).mp h2)

lemma monicEqNatDegree_3 {f : BinaryPolynomialImpl} (hf : f.Monic) (hd : 1 ≤ f.natDegree) (a : ℚ) :
    (f - C (C a)).Monic ∧ (f - C (C a)).natDegree = f.natDegree := by
  refine ⟨hf.sub_of_left ?_, natDegree_sub_C⟩
  calc degree (C (C a)) ≤ 0 := degree_C_le
    _ < degree f := by
      rw [degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hd

theorem natDegreeModByMonicLtCongrArg (f A c : BinaryPolynomialImpl) (s : BinaryPolynomialImpl[X]) (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (hA : A ≠ 0) (hrel : aevalAeval (ι f) (ι (C X))⁻¹ c = (ι (C X))⁻¹ *
      (ι (derivative f) / (ι (C X) * ι A)) *
        evalAevalAeval (ι f) (ι (C X))⁻¹ (ι (derivative f) / (ι (C X) * ι A)) s)
    (a : ℚ) (ha : (c.coeff 0).eval a ≠ 0) : TopologicalSpaceSpaceCondition_2 (f - C (C a)) (A %ₘ (f - C (C a))) := by
  obtain ⟨hG, differentiableAtInProof_33⟩ := monicEqNatDegree_3 hf hd a
  refine ⟨natDegree_modByMonic_lt _ hG (fun h => by
    have := congr_arg natDegree h
    rw [natDegree_one, differentiableAtInProof_33] at this
    omega), ?_⟩
  intro Ω _ _ O x ρ hQ hxO oneLeExpExp
  have hfaImpl : aevalAeval x ρ f = algebraMap ℚ Ω a := by
    rw [map_sub, aevalAeval_C, aeval_C, sub_eq_zero] at oneLeExpExp
    exact oneLeExpExp
  have hmodImpl : aevalAeval x ρ (A %ₘ (f - C (C a))) = aevalAeval x ρ A := by
    rw [modByMonic_eq_sub_mul_div A (f - C (C a)), map_sub, map_mul, oneLeExpExp, zero_mul, sub_zero]
  have hderImpl : derivative (f - C (C a)) = derivative f := by simp
  rw [hmodImpl, hderImpl]
  set α := aevalAeval x ρ A with hLogIdentity_17
  set d := aevalAeval x ρ (derivative f) with vecMulVecInProof_2
  have hx0 : x ≠ 0 := fun h => hxO (h ▸ O.zero_mem)
  by_cases hd0Impl : d = 0
  · simp [hd0Impl]
  by_cases hα0 : α = 0
  · simp [hα0]
  by_contra hW
  push Not at hW
  have hIsLocalizationIdentity : ι A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomialImpl E)).mpr hA
  have hMvPolynomialEqPointSubmodule : ι (C X) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomialImpl E)).mpr (by simp)
  have hDerivative_2 : evalAevalAeval (ι f) (ι A * (ι (C X * A))⁻¹) (ι (derivative f) * (ι (C X * A))⁻¹)
      (polynomialAlgebraicNumbers_2 c s) = 0 := by
    have e1 : ι A * (ι (C X * A))⁻¹ = (ι (C X))⁻¹ := by
      simp only [ι, map_mul] at hIsLocalizationIdentity hMvPolynomialEqPointSubmodule ⊢
      field_simp
    have e2 : ι (derivative f) * (ι (C X * A))⁻¹ = ι (derivative f) / (ι (C X) * ι A) := by
      simp only [ι, map_mul, div_eq_mul_inv]
    rw [e1, e2, aevalAevalIdentity_40, hrel, sub_self]
  have hptImpl := aevalAevalEqZero_4 f A (polynomialAlgebraicNumbers_2 c s) hA hDerivative_2 x ρ hx0 hα0
  have e3Impl : α * (x * α)⁻¹ = x⁻¹ := by field_simp
  have e4 : d * (x * α)⁻¹ = (x * α / d)⁻¹ := by field_simp
  rw [← hLogIdentity_17, ← vecMulVecInProof_2, e3Impl, e4, hfaImpl, aevalAevalIdentity_40, sub_eq_zero] at hptImpl
  set W := x * α / d
  set v := O.valuation
  let subringMvPowerSeries_6 : Subalgebra ℚ Ω := { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }
  have hvx : 1 < v x := not_le.mp fun h => hxO ((O.valuation_le_one_iff x).mp h)
  have hvu : v x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hvx
  have hvw : v W⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hW
  have hmem : ∀ z : Ω, v z ≤ 1 → z ∈ subringMvPowerSeries_6 := fun z hz => (O.valuation_le_one_iff z).mp hz
  have hs : v (evalAevalAeval (algebraMap ℚ Ω a) x⁻¹ W⁻¹ s) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr
      (sMembership_45 subringMvPowerSeries_6 (subringMvPowerSeries_6.algebraMap_mem a) (hmem _ hvu.le) (hmem _ hvw) s)
  have hR : v (x⁻¹ * W⁻¹ * evalAevalAeval (algebraMap ℚ Ω a) x⁻¹ W⁻¹ s) < 1 := by
    rw [map_mul, map_mul, mul_assoc]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (mul_le_one' hvw hs)) hvu
  have hc : aevalAeval (algebraMap ℚ Ω a) x⁻¹ c = x⁻¹ * aevalAeval (algebraMap ℚ Ω a) x⁻¹ c.divX +
      (((c.coeff 0).eval a : ℚ) : Ω) := by
    conv_lhs => rw [← X_mul_divX_add c]
    rw [map_add, map_mul, aevalAeval_Y, aevalAeval_C, aeval_algebraMap_apply_eq_algebraMap_eval]
    congr 1
  have hL : v (aevalAeval (algebraMap ℚ Ω a) x⁻¹ c) = 1 := by
    rw [hc, Valuation.map_add_eq_of_lt_right, valuationEqOne_127 O hQ ha]
    rw [valuationEqOne_127 O hQ ha, map_mul]
    have := (O.valuation_le_one_iff _).mpr
      (aevalAevalMemSubalgebra subringMvPowerSeries_6 (subringMvPowerSeries_6.algebraMap_mem a) (hmem _ hvu.le) c.divX)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this) hvu
  rw [hptImpl] at hL
  exact (hR.trans_eq hL.symm).false

def subringInProof_234 (t u w : E) : Subring E where
  carrier := {e | ∃ c : BinaryPolynomialImpl, c.coeff 0 ≠ 0 ∧ ∃ s : BinaryPolynomialImpl[X], e * aevalAeval t u c = evalAevalAeval t u w s}
  mul_mem' := by
    rintro e₁ e₂ ⟨c₁, h₁, s₁, hs₁⟩ ⟨c₂, h₂, s₂, hs₂⟩
    refine ⟨c₁ * c₂, by rw [mul_coeff_zero]; exact mul_ne_zero h₁ h₂, s₁ * s₂, ?_⟩
    simp only [map_mul, evalAevalAeval, eval₂_mul] at hs₁ hs₂ ⊢
    linear_combination (e₂ * aevalAeval t u c₂) * hs₁ + eval₂ (aevalAeval t u).toRingHom w s₁ * hs₂
  one_mem' := ⟨1, by simp, 1, by simp [evalAevalAeval]⟩
  add_mem' := by
    rintro e₁ e₂ ⟨c₁, h₁, s₁, hs₁⟩ ⟨c₂, h₂, s₂, hs₂⟩
    refine ⟨c₁ * c₂, by rw [mul_coeff_zero]; exact mul_ne_zero h₁ h₂, s₁ * C c₂ + s₂ * C c₁, ?_⟩
    simp only [map_mul, evalAevalAeval, eval₂_mul, eval₂_add, eval₂_C] at hs₁ hs₂ ⊢
    linear_combination aevalAeval t u c₂ * hs₁ + aevalAeval t u c₁ * hs₂
  zero_mem' := ⟨1, by simp, 0, by simp [evalAevalAeval]⟩
  neg_mem' := by
    rintro e ⟨c, h, s, hs⟩
    exact ⟨c, h, -s, by simp only [evalAevalAeval, eval₂_neg] at hs ⊢; linear_combination -hs⟩

lemma subringMembership_113 (t u w : E) (s : BinaryPolynomialImpl[X]) : evalAevalAeval t u w s ∈ subringInProof_234 t u w :=
  ⟨1, by simp, s, by simp⟩

lemma aevalAevalMemSubring (t u w : E) {c : BinaryPolynomialImpl} (hc : c.coeff 0 ≠ 0) (h : aevalAeval t u c ≠ 0) :
    (aevalAeval t u c)⁻¹ ∈ subringInProof_234 t u w :=
  ⟨c, hc, 1, by rw [evalAevalAeval, eval₂_one]; exact inv_mul_cancel₀ h⟩

lemma eMemSubring (t u w : E) {e : E} (he : e ∈ ℚ⟮t⟯) : e ∈ subringInProof_234 t u w := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_simple_iff ℚ e).mp he
  have hr : aeval t r ∈ subringInProof_234 t u w := by
    simpa [evalAevalAeval] using subringMembership_113 t u w (C (C r))
  by_cases hq : aeval t q = 0
  · simp [hq]
  have hq0Impl : (C q : BinaryPolynomialImpl).coeff 0 ≠ 0 := by
    rw [coeff_C_zero]
    rintro rfl
    simp at hq
  have := aevalAevalMemSubring t u w hq0Impl (by simpa using hq)
  rw [aevalAeval_C] at this
  rw [div_eq_mul_inv]
  exact Subring.mul_mem _ hr this

lemma aevalAevalIdentity_12 (g : BinaryPolynomialImpl) : ι g = aevalAeval (ι (C X)) (ι X) g := by
  have := aevalAevalIdentity_39 (algebraMap BinaryPolynomialImpl E).toRatAlgHom (C X) X g
  rw [aevalAevalInProof_10] at this
  exact this

lemma isAlgebraicAevalAeval (f A : BinaryPolynomialImpl) (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    IsAlgebraic (aevalAeval (R := ℚ) (ι f) (ι (C X))).range
      (ι (C X) * ι A / ι (derivative f)) := by
  set D := (aevalAeval (R := ℚ) (ι f) (ι (C X))).range
  have hxD : ι (C X) ∈ D := ⟨X, aevalAeval_Y _ _⟩
  have hRangeEqBy : ι f ∈ D := ⟨C X, aevalAeval_X _ _⟩
  let κ : ℚ[X] →+* D := (aeval (⟨ι (C X), hxD⟩ : D)).toRingHom
  have hκ : (algebraMap D E).comp κ = (aeval (ι (C X))).toRingHom := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · simp [κ]
    · simp [κ]
  have hy : IsIntegral D (ι X) := by
    refine ⟨f.map κ - C ⟨ι f, hRangeEqBy⟩, (hf.map κ).sub_of_left ?_, ?_⟩
    · rw [hf.degree_map κ, degree_eq_natDegree hf.ne_zero]
      exact degree_C_le.trans_lt (by exact_mod_cast hd)
    · rw [eval₂_sub, eval₂_map, hκ, eval₂_C, ← aevalAevalEqEval, ← aevalAevalIdentity_12]
      exact sub_eq_zero.mpr rfl
  have hint : ∀ g : BinaryPolynomialImpl, IsIntegral D (ι g) := fun g => by
    rw [aevalAevalIdentity_12]
    exact aevalAevalMemSubalgebra ((integralClosure D E).restrictScalars ℚ)
      (isIntegral_algebraMap (x := (⟨ι (C X), hxD⟩ : D))) hy g
  have e : ι (C X) * ι A / ι (derivative f) = ι (C X * A) * (ι (derivative f))⁻¹ := by
    simp only [ι, map_mul, div_eq_mul_inv]
  rw [e]
  exact (hint _).isAlgebraic.mul (IsAlgebraic.inv_iff.mpr (hint _).isAlgebraic)

lemma ratFuncMembership (f A : BinaryPolynomialImpl) (hf : f.Monic) (hd : 1 ≤ f.natDegree) (w : E) (V : ValuationSubring E)
    (hB : ∀ e ∈ subringInProof_234 (ι f) (ι (C X))⁻¹ w, e ∈ V) (hu : V.valuation (ι (C X))⁻¹ = 1) :
    ι (C X) * ι A / ι (derivative f) ∈ V := by
  set x₁ := ι (C X)
  set t := ι f
  set z := x₁ * ι A / ι (derivative f)
  have hx₁ : x₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomialImpl E)).mpr (by simp)
  have hvx : V.valuation x₁ = 1 := by
    rw [map_inv₀, inv_eq_one] at hu
    exact hu
  let sinInProof : Subalgebra ℚ E := { V.toSubring with algebraMap_mem' := fun q => hB _ (by
    simpa [evalAevalAeval] using subringMembership_113 t x₁⁻¹ w (C (C (C q)))) }
  have hxV : x₁ ∈ sinInProof := (V.valuation_le_one_iff _).mp hvx.le
  have htV : t ∈ sinInProof := hB _ (by simpa [evalAevalAeval] using subringMembership_113 t x₁⁻¹ w (C (C X)))
  set D := (aevalAeval (R := ℚ) t x₁).range
  have hDV : ∀ r : D, (r : E) ∈ V := by
    rintro ⟨_, g, rfl⟩
    exact aevalAevalMemSubalgebra sinInProof htV hxV g
  obtain ⟨r, hr0, hint⟩ := (isAlgebraicAevalAeval f A hf hd).exists_integral_multiple
  let φ : D →+* V := (algebraMap D E).codRestrict V.toSubring hDV
  have hint' : IsIntegral V (r • z) :=
    IsIntegral.map_of_comp_eq φ (RingHom.id E) (RingHom.ext fun _ => rfl) hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  have hDistLeE : V.valuation ((r : E) * z) ≤ 1 := by
    have e : (r : E) * z = algebraMap V E y := by rw [hy]; rfl
    rw [e]
    exact V.valuation_le_one y
  obtain ⟨g, hg⟩ := r.2
  replace hg : aevalAeval t x₁ g = r := hg
  have hValueNonneg_54 : (r : E) ≠ 0 := fun h => hr0 (Subtype.ext h)
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hValueNonneg_54 (by rw [← hg, map_zero])
  set N := g.natDegree
  have hc0 : (reflect N g).coeff 0 ≠ 0 := by
    rw [coeff_reflect, revAt_le (Nat.zero_le N), Nat.sub_zero]
    exact leadingCoeff_ne_zero.mpr hg0
  have hcx : aevalAeval t x₁⁻¹ (reflect N g) * x₁ ^ N = r := by
    let _ := invertibleOfNonzero hx₁
    rw [← hg, aevalAevalEqEval, aevalAevalEqEval, ← invOf_eq_inv]
    exact eval₂_reflect_mul_pow _ _ _ _ le_rfl
  have hc : aevalAeval t x₁⁻¹ (reflect N g) ≠ 0 := fun h => hValueNonneg_54 (by rw [← hcx, h, zero_mul])
  have hvc : V.valuation (aevalAeval t x₁⁻¹ (reflect N g)) = 1 := by
    have hm := subringMembership_113 t x₁⁻¹ w (C (reflect N g))
    simp only [evalAevalAeval, eval₂_C] at hm
    have h1 := (V.valuation_le_one_iff _).mpr (hB _ hm)
    have h2 := (V.valuation_le_one_iff _).mpr (hB _ (aevalAevalMemSubring t x₁⁻¹ w hc0 hc))
    have hNeInProof : V.valuation (aevalAeval t x₁⁻¹ (reflect N g)) ≠ 0 := by simpa using hc
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr hNeInProof)).mp h2)
  have hVrEqExp : V.valuation (r : E) = 1 := by
    rw [← hcx, map_mul, map_pow, hvc, hvx, one_pow, one_mul]
  rw [map_mul, hVrEqExp, one_mul] at hDistLeE
  exact (V.valuation_le_one_iff _).mp hDistLeE

theorem coeffNeBinaryPolynomial (f A : BinaryPolynomialImpl) (hf : f.Monic) (hd : 1 ≤ f.natDegree) (hA : A ≠ 0)
    (hG : UpdateConditionValuationCondition_2 f A) : ∃ c : BinaryPolynomialImpl, c.coeff 0 ≠ 0 ∧ ∃ s : BinaryPolynomialImpl[X],
      aevalAeval (ι f) (ι (C X))⁻¹ c = (ι (C X))⁻¹ * (ι (derivative f) / (ι (C X) * ι A)) *
        evalAevalAeval (ι f) (ι (C X))⁻¹ (ι (derivative f) / (ι (C X) * ι A)) s := by
  set x₁ := ι (C X)
  set t := ι f
  set u := x₁⁻¹
  set w := ι (derivative f) / (x₁ * ι A)
  set B := subringInProof_234 t u w
  have hx₁ : x₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomialImpl E)).mpr (by simp)
  have hIsLocalizationIdentity : ι A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomialImpl E)).mpr hA
  have hfy : ι (derivative f) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomialImpl E)).mpr fun h => ?_
    have := derivative_eq_zero.mp h
    omega
  have hzw : x₁ * ι A / ι (derivative f) * w = 1 := by
    simp only [w]
    field_simp
  have huB : u ∈ B := by simpa [evalAevalAeval] using subringMembership_113 t u w (C X)
  have hwB : w ∈ B := by simpa [evalAevalAeval] using subringMembership_113 t u w X
  by_contra hno
  push Not at hno
  let I : Ideal B := Ideal.span {⟨u * w, B.mul_mem huB hwB⟩}
  have hI : I ≠ ⊤ := by
    intro h
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (h ▸ Submodule.mem_top : (1 : B) ∈ I)
    obtain ⟨c, hc0, s, hs⟩ := e.2
    apply hno c hc0 s
    have heImpl : (e : E) * (u * w) = 1 := congr_arg Subtype.val he
    calc aevalAeval t u c = (e * (u * w)) * aevalAeval t u c := by rw [heImpl, one_mul]
      _ = u * w * (e * aevalAeval t u c) := by ring
      _ = u * w * evalAevalAeval t u w s := by rw [hs]
  obtain ⟨V, hbasisInProof, hnuImpl⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hB : ∀ e ∈ B, e ∈ V := fun e he => hbasisInProof he
  have huw : V.valuation (u * w) < 1 :=
    (V.mem_nonunits_iff).mp (hnuImpl ⟨_, Ideal.subset_span rfl, rfl⟩)
  have hvu := (V.valuation_le_one_iff u).mpr (hB _ huB)
  have hvw := (V.valuation_le_one_iff w).mpr (hB _ hwB)
  rcases lt_or_eq_of_le hvu with hlt | heq
  · have hat : UpdateCondition_2 f V := by
      refine ⟨fun c hc => hB c (eMemSubring t u w hc), fun hx => ?_⟩
      have h1 := (V.valuation_le_one_iff x₁).mpr hx
      have : V.valuation (x₁ * u) < 1 := by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hlt
      rw [mul_inv_cancel₀ hx₁, map_one] at this
      exact lt_irrefl _ this
    have hz := hG V hat
    have : V.valuation (x₁ * ι A / ι (derivative f) * w) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hvw) hz
    rw [hzw, map_one] at this
    exact lt_irrefl _ this
  · rw [map_mul, heq, one_mul] at huw
    have hzV := (V.valuation_le_one_iff _).mpr (ratFuncMembership f A hf hd w V hB heq)
    have : V.valuation (x₁ * ι A / ι (derivative f) * w) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hzV) huw
    rw [hzw, map_one] at this
    exact lt_irrefl _ this

end CharZeroAlgebraicClosureCondition

theorem specialiseImpl : CharZeroAlgebraicClosureCondition := by
  intro f A hf hd hG
  by_cases hA : A = 0
  · refine Set.Finite.subset Set.finite_empty fun a ha => ha ?_
    obtain ⟨hG', differentiableAtInProof_33⟩ := CharZeroAlgebraicClosureCondition.monicEqNatDegree_3 hf hd a
    refine ⟨?_, fun Ω _ _ O x ρ _ _ _ => ?_⟩
    · rw [hA, zero_modByMonic, natDegree_zero, differentiableAtInProof_33]
      omega
    · simp [hA]
  obtain ⟨c, hc0, s, hrel⟩ := CharZeroAlgebraicClosureCondition.coeffNeBinaryPolynomial f A hf hd hA hG
  exact (finite_setOfPred_isRoot hc0).subset fun a ha =>
    by_contra fun oneLeExpExp => ha (CharZeroAlgebraicClosureCondition.natDegreeModByMonicLtCongrArg f A c s hf hd hA hrel a oneLeExpExp)

end Arithmetic.Deduction.RationalValues
