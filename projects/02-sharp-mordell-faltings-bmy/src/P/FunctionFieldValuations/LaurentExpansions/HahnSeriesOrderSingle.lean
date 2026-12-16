import P.FunctionFieldValuations.LaurentExpansions.Points
import P.PointedCurveHeights.CurvesAndFunctionFields.AbcAndLogarithmicRadicalBound

noncomputable section
namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V IsLocalRing WithZero
open scoped Classical LaurentSeries
open SmoothCurve.orderIff_3

namespace CoeffMulSingleAddSingleZpowTheory
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : valuationSubringInProof K L} {u : L}

theorem expBound_46 {z : L} (h : x.1 z < 1) : x.1 z ≤ exp (-1) := by
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  · have := (x.valuationIdentityPos z0).2 h
    rw [x.subtypeIdentity z0, exp_le_exp]
    omega

theorem lamNeZero (h : x.valuationIdentity u = 1) : u ≠ 0 := fun e => by simp [e, valuationSubringInProof.valuationIdentity] at h

theorem valuationIdentity_22 (h : x.valuationIdentity u = 1) (n : ℤ) : x.1 (u ^ n) = exp (-n) := by
  rw [x.subtypeIdentity (zpow_ne_zero n (lamNeZero h)), x.valuationIdentityIdentity, h, mul_one]

theorem mvPolynomialIdentity_17 (h : x.valuationIdentity u = 1) {z : L} (z0 : z ≠ 0) : x.1 (z / u ^ x.valuationIdentity z) = 1 := by
  rw [map_div₀, valuationIdentity_22 h, x.subtypeIdentity z0, div_self exp_ne_zero]

theorem powEqHahnSeries {J : L →ₐ[K] K⸨X⸩} (h : J u = HahnSeries.single 1 1) (n : ℤ) :
    J (u ^ n) = HahnSeries.single n 1 := by
  rw [map_zpow₀, h, ← RatFunc.single_zpow]

theorem eqOrNeValuationSubring (h : x.valuationIdentity u = 1) {J : L →ₐ[K] K⸨X⸩} (e : J u = HahnSeries.single 1 1)
    (r : ∀ z, x.1 z ≤ 1 → 0 ≤ (J z).order) : InfinitePlaceFinitePlaceCondition x u J := ⟨e, fun z => by
  rcases eq_or_ne z 0 with rfl | z0
  · simp [valuationSubringInProof.valuationIdentity]
  have p0 := zpow_ne_zero (x.valuationIdentity z) (lamNeZero h)
  have finsuppStrictBound : J (z / u ^ x.valuationIdentity z) ≠ 0 := (map_ne_zero J).2 (div_ne_zero z0 p0)
  have h1 := r _ (mvPolynomialIdentity_17 h z0).le
  have h2 := r (z / u ^ x.valuationIdentity z)⁻¹ (by rw [map_inv₀, mvPolynomialIdentity_17 h z0, inv_one])
  have h3 := orderEqZero_2 _ finsuppStrictBound
  have h4 := HahnSeries.order_mul finsuppStrictBound ((map_ne_zero J).2 p0)
  rw [← map_mul, div_mul_cancel₀ _ p0, powEqHahnSeries e, HahnSeries.order_single one_ne_zero] at h4
  rw [map_inv₀] at h2
  omega⟩

theorem existsExpSubtypeIdentity [IsAlgClosed K] [submoduleInProof_4 K L] (h : x.valuationIdentity u = 1) : ∃ J, InfinitePlaceFinitePlaceCondition x u J := by
  have u0 := lamNeZero h
  have hu : x.1 u = exp (-1) := by rw [x.subtypeIdentity u0, h]
  have hu1 : x.1 u < 1 := (x.valuationIdentityPos u0).1 (by omega)
  obtain ⟨P, hP⟩ : ∃ P : ValuationSubring L, ∀ z, z ∈ P ↔ x.1 z ≤ 1 := ⟨x.1.valuationSubring, fun _ => Iff.rfl⟩
  let ι : K →+* P := (algebraMap K L).codRestrict P fun a => (hP _).2 (algebraMapLeOne x a)
  let ϖ : P := ⟨u, (hP _).2 hu1.le⟩
  have hValueNeZero_16 : ϖ ≠ 0 := fun e => u0 (congrArg Subtype.val e)
  have hϖ : ¬IsUnit ϖ := fun e => by
    have := (hP _).1 (wMembership_13 e)
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 u0))] at this
    exact hu1.not_ge this
  have hd : ∀ z : P, ∃ c : K, ϖ ∣ z - ι c := fun z => by
    refine ⟨x.ev z, ⟨(z - algebraMap K L (x.ev z)) / u, (hP _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [map_div₀, hu]
      exact div_le_one_of_le₀ (expBound_46 (x.specMapIdentity ((hP _).1 z.2))) zero_le
    · exact (mul_div_cancel₀ _ u0).symm
  let fromBlocksInProof := J ι ϖ hd hϖ hValueNeZero_16
  have hFromBlocksEqPowerSeries : fromBlocksInProof ϖ = PowerSeries.X := rootIffEqPowerSeries ι ϖ hd hϖ hValueNeZero_16
  have hJcImpl : ∀ c, fromBlocksInProof (ι c) = PowerSeries.C c := rootIffEqPowerSeries_2 ι ϖ hd hϖ hValueNeZero_16
  have hinj : Function.Injective fromBlocksInProof := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra hNeInProof
    have z0 : (z : L) ≠ 0 := fun e => hNeInProof (Subtype.ext e)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((x.vAddIffValuation z).2 ((hP _).1 z.2))
    have hw := mvPolynomialIdentity_17 h z0
    rw [hn, zpow_natCast] at hw
    have e : ϖ ^ n = z * ⟨(z / u ^ n)⁻¹, (hP _).2 (by rw [map_inv₀, hw, inv_one])⟩ := Subtype.ext (by
      change u ^ n = z * (z / u ^ n)⁻¹
      rw [inv_div, mul_div_cancel₀ _ z0])
    have := congrArg fromBlocksInProof e
    rw [map_mul, hz, zero_mul, map_pow, hFromBlocksEqPowerSeries] at this
    exact pow_ne_zero n PowerSeries.X_ne_zero this
  let g : P →+* K⸨X⸩ := (HahnSeries.ofPowerSeries ℤ K).comp fromBlocksInProof
  have hg : Function.Injective g := HahnSeries.ofPowerSeries_injective.comp hinj
  let mvPolynomialInProof_22 : L →+* K⸨X⸩ := IsFractionRing.lift hg
  have hJNeR : ∀ z : P, mvPolynomialInProof_22 (z : L) = g z := fun z => IsFractionRing.lift_algebraMap hg z
  refine ⟨{ mvPolynomialInProof_22 with commutes' := fun c => ?_ }, eqOrNeValuationSubring h ?_ fun z hz => ?_⟩
  · change mvPolynomialInProof_22 ((ι c : P) : L) = _
    rw [hJNeR, RingHom.comp_apply, hJcImpl, HahnSeries.ofPowerSeries_C, algebraMapEqHahnSeries_3]
  · change mvPolynomialInProof_22 (ϖ : L) = _
    rw [hJNeR, RingHom.comp_apply, hFromBlocksEqPowerSeries, HahnSeries.ofPowerSeries_X]
  · change 0 ≤ (mvPolynomialInProof_22 ((⟨z, (hP _).2 hz⟩ : P) : L)).order
    rw [hJNeR, RingHom.comp_apply]
    exact hahnSeriesNonneg _

variable {J : L →ₐ[K] K⸨X⸩}

theorem valuationIdentityEqToFinset (h : InfinitePlaceFinitePlaceCondition x u J) : x.valuationIdentity u = 1 := by rw [← h.2, h.1, HahnSeries.order_single one_ne_zero]

theorem valuationLeMul_2 (h : InfinitePlaceFinitePlaceCondition x u J) (z : L) (n : ℤ) : x.1 z ≤ exp n ↔ ∀ l < -n, (J z).coeff l = 0 := by
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  rw [← HahnSeries.le_order_iff_forall ((map_ne_zero J).2 z0), h.2, x.subtypeIdentity z0, exp_le_exp, neg_le]

theorem shift (h : InfinitePlaceFinitePlaceCondition x u J) (z : L) (n l : ℤ) : (J (z * u ^ n)).coeff (l + n) = (J z).coeff l := by
  rw [map_mul, powEqHahnSeries h.1, HahnSeries.coeff_mul_single_add, mul_one]

theorem lead [IsAlgClosed K] [submoduleInProof_4 K L] (h : InfinitePlaceFinitePlaceCondition x u J) (z : L) (n : ℤ) (hz : x.1 z ≤ exp n) :
    (J z).coeff (-n) = x.ev (z * u ^ n) := by
  have h1 : x.1 (z * u ^ n) ≤ 1 := by
    rw [map_mul, valuationIdentity_22 (valuationIdentityEqToFinset h), exp_neg]
    exact mul_inv_le_one_of_le₀ hz zero_le
  have h2 := (valuationLeMul_2 h _ _).1 (expBound_46 (x.specMapIdentity h1)) 0 (by omega)
  rw [map_sub, J.commutes, algebraMapEqHahnSeries_3, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, sub_eq_zero] at h2
  rw [← h2, ← shift h z n, neg_add_cancel]

end CoeffMulSingleAddSingleZpowTheory

open CoeffMulSingleAddSingleZpowTheory in
theorem leadShift (_h : ValuationSubringData_16) : LaurentExpansions.ValuationSubringValuationIdentity_2 := fun _ _ _ _ _ _ _ _ _ _ =>
  ⟨⟨existsExpSubtypeIdentity, fun ⟨_, h⟩ => valuationIdentityEqToFinset h⟩, fun _ h z => ⟨valuationLeMul_2 h z, lead h z, shift h z⟩⟩

end Arithmetic.FunctionFieldValuations.LaurentExpansions
