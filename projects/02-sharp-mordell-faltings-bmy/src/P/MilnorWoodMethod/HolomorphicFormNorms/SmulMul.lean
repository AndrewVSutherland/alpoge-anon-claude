import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

namespace Arithmetic.MilnorWood.FormsL2Norm

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)

namespace rangeIdentity_50

lemma hahnSeriesIdentity_15 (c : ℂ) (x : ℂ⸨X⸩) : c • x = HahnSeries.single 0 c * x := by
  ext n; rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_zero_mul, smul_eq_mul]

lemma algebraMapEqHahnSeries_10 (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply]

lemma smul_mul' (c : ℂ) (x y : ℂ⸨X⸩) : (c • x) * y = c • (x * y) := by
  rw [hahnSeriesIdentity_15, hahnSeriesIdentity_15, mul_assoc]

def spanSubmoduleZMod (n : ℤ) (y : ℂ⸨X⸩) : Prop := ∀ m < n, y.coeff m = 0

lemma withTopIff_3 {n : ℤ} {y : ℂ⸨X⸩} : spanSubmoduleZMod n y ↔ (n : WithTop ℤ) ≤ y.orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  exact ⟨fun h j hj => h j (WithTop.coe_lt_coe.1 hj), fun h m hm => h m (WithTop.coe_lt_coe.2 hm)⟩

lemma withTopCoeAdd {a b : ℤ} {x y : ℂ⸨X⸩} (hx : spanSubmoduleZMod a x) (hy : spanSubmoduleZMod b y) : spanSubmoduleZMod (a + b) (x * y) := by
  rw [withTopIff_3] at *
  calc ((a + b : ℤ) : WithTop ℤ) = (a : WithTop ℤ) + b := WithTop.coe_add a b
    _ ≤ x.orderTop + y.orderTop := add_le_add hx hy
    _ ≤ (x * y).orderTop := HahnSeries.orderTop_add_le_mul

lemma hahnSeriesCoeffSub {n : ℤ} {x y : ℂ⸨X⸩} (hx : spanSubmoduleZMod n x) (hy : spanSubmoduleZMod n y) : spanSubmoduleZMod n (x - y) := fun m hm => by
  rw [HahnSeries.coeff_sub, hx m hm, hy m hm, sub_zero]

lemma hahnSeriesSingle_8 (k : ℤ) (c : ℂ) : spanSubmoduleZMod k (HahnSeries.single k c) := fun _ hm =>
  HahnSeries.coeff_single_of_ne hm.ne

lemma coeffIdentity_378 (y : ℂ⸨X⸩) (n : ℤ) : (aevalEqPolynomial y).coeff n = ((n : ℂ) + 1) * y.coeff (n + 1) := by
  simp only [aevalEqPolynomial, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]
  push_cast; ring

lemma coeffIdentityMulZero_2 {n : ℤ} {y : ℂ⸨X⸩} (h : spanSubmoduleZMod n y) : spanSubmoduleZMod (n - 1) (aevalEqPolynomial y) := fun m hm => by
  rw [coeffIdentity_378, h (m + 1) (by omega), mul_zero]

lemma coeffIdentityEqOrLtOfLe {y : ℂ⸨X⸩} (h : spanSubmoduleZMod 0 y) : spanSubmoduleZMod 0 (aevalEqPolynomial y) := fun m hm => by
  rw [coeffIdentity_378]
  rcases eq_or_lt_of_le (show m + 1 ≤ 0 by omega) with h1 | h1
  · rw [show (m : ℂ) + 1 = ((m + 1 : ℤ) : ℂ) by push_cast; ring, h1]; simp
  · rw [h (m + 1) h1, mul_zero]

lemma hahnSeriesIdentity_12 (k : ℤ) (c : ℂ) :
    aevalEqPolynomial (HahnSeries.single k c) = HahnSeries.single (k - 1) ((k : ℂ) * c) := by
  ext n
  rw [coeffIdentity_378, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h; simp
  · rw [if_neg (by omega), if_neg h, mul_zero]

def polynomialMvPolynomial (y : ℂ⸨X⸩) : ℂ⸨X⸩ := HahnSeries.single 1 1 * aevalEqPolynomial y

lemma coeffIdentity_252 (y : ℂ⸨X⸩) (n : ℤ) : (polynomialMvPolynomial y).coeff n = (n : ℂ) * y.coeff n := by
  rw [polynomialMvPolynomial, HahnSeries.coeff_single_mul, coeffIdentity_378, one_mul, sub_add_cancel]; push_cast; ring

lemma supportInclusion_5 (y : ℂ⸨X⸩) : (polynomialMvPolynomial y).support ⊆ y.support := fun n hn => by
  rw [HahnSeries.mem_support] at *; rw [coeffIdentity_252] at hn; exact right_ne_zero_of_mul hn

lemma mulEqAdd_24 (x y : ℂ⸨X⸩) : polynomialMvPolynomial (x * y) = polynomialMvPolynomial x * y + x * polynomialMvPolynomial y := by
  ext m
  rw [HahnSeries.coeff_add, coeffIdentity_252, HahnSeries.coeff_mul (x := x) (y := y),
    HahnSeries.coeff_mul_left' x.isPWO_support (supportInclusion_5 x),
    HahnSeries.coeff_mul_right' y.isPWO_support (supportInclusion_5 y), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ijImpl hij => ?_
  rw [Finset.mem_addAntidiagonal] at hij
  rw [coeffIdentity_252, coeffIdentity_252, ← hij.2.2]; push_cast; ring

lemma hahnSeriesIdentity_8 (y : ℂ⸨X⸩) : aevalEqPolynomial y = HahnSeries.single (-1) 1 * polynomialMvPolynomial y := by
  rw [polynomialMvPolynomial, ← mul_assoc, HahnSeries.single_mul_single]; simp

lemma mulEqAdd_23 (x y : ℂ⸨X⸩) : aevalEqPolynomial (x * y) = aevalEqPolynomial x * y + x * aevalEqPolynomial y := by
  rw [hahnSeriesIdentity_8 (x * y), hahnSeriesIdentity_8 x, hahnSeriesIdentity_8 y, mulEqAdd_24]; ring

lemma hahnSeriesIdentity_5 (k : ℤ) (c : ℂ) :
    HahnSeries.single k c = c • HahnSeries.single k (1 : ℂ) := by
  ext m
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma hahnSeriesEqOne_4 : HahnSeries.single (1 : ℤ) (1 : ℂ) * HahnSeries.single (-1) 1 = 1 := by
  rw [HahnSeries.single_mul_single]; simp

lemma hahnSeriesEqOne_3 : HahnSeries.single (-1 : ℤ) (1 : ℂ) * HahnSeries.single 1 1 = 1 := by
  rw [HahnSeries.single_mul_single]; simp

lemma hahnSeriesEqOne : aevalEqPolynomial (HahnSeries.single (1 : ℤ) (1 : ℂ)) = 1 := by
  rw [hahnSeriesIdentity_12]; simp

lemma valueEqZero_379 : aevalEqPolynomial (1 : ℂ⸨X⸩) = 0 := by
  rw [← HahnSeries.single_zero_one, hahnSeriesIdentity_12]; simp

lemma mvPowerSeriesIdentity (z : ℂ⸨X⸩) (N : ℤ) : ∃ (s : Finset ℤ) (t : ℂ⸨X⸩),
    z = ∑ k ∈ s, HahnSeries.single k (z.coeff k) + t ∧ spanSubmoduleZMod N t := by
  refine ⟨Finset.Ico z.order N, z - ∑ k ∈ Finset.Ico z.order N, HahnSeries.single k (z.coeff k),
    by abel, fun m hm => ?_⟩
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  by_cases h : m ∈ Finset.Ico z.order N
  · rw [Finset.sum_eq_single_of_mem m h
      (fun k _ hk => HahnSeries.coeff_single_of_ne (Ne.symm hk)), HahnSeries.coeff_single_same,
      sub_self]
  · rw [Finset.sum_eq_zero (fun k hk => HahnSeries.coeff_single_of_ne
      (fun e => h (by rw [e]; exact hk)))]
    rw [Finset.mem_Ico] at h
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), sub_zero]

section change
variable {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}

lemma polynomialIdentity_30 (c : ℂ) (y : ℂ⸨X⸩) : Φ (c • y) = c • Φ y := by
  have e := Φ.commutes c
  rw [algebraMapEqHahnSeries_10] at e
  rw [hahnSeriesIdentity_15, hahnSeriesIdentity_15, map_mul Φ, e]

def aevalIdentitySubfield (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) : ℂ⸨X⸩ →ₗ[ℂ] ℂ⸨X⸩ where
  toFun y := aevalEqPolynomial (Φ y) - Φ (aevalEqPolynomial y) * aevalEqPolynomial (Φ (HahnSeries.single 1 1))
  map_add' x y := by simp only [map_add, add_mul]; abel
  map_smul' c y := by simp only [polynomialIdentity_30, map_smul, smul_mul', smul_sub, RingHom.id_apply]

lemma hahnSeriesIdentity_21 (y : ℂ⸨X⸩) :
    aevalIdentitySubfield Φ y = aevalEqPolynomial (Φ y) - Φ (aevalEqPolynomial y) * aevalEqPolynomial (Φ (HahnSeries.single 1 1)) := rfl

lemma mulEqAdd_157 (y z : ℂ⸨X⸩) : aevalIdentitySubfield Φ (y * z) = aevalIdentitySubfield Φ y * Φ z + Φ y * aevalIdentitySubfield Φ z := by
  simp only [hahnSeriesIdentity_21, map_mul, mulEqAdd_23, map_add]; ring

lemma valueEqZero_916 : aevalIdentitySubfield Φ 1 = 0 := by
  rw [hahnSeriesIdentity_21, map_one Φ, valueEqZero_379, map_zero Φ, zero_mul, sub_zero]

lemma hahnSeriesEqZero_6 : aevalIdentitySubfield Φ (HahnSeries.single 1 1) = 0 := by
  rw [hahnSeriesIdentity_21, hahnSeriesEqOne, map_one Φ, one_mul, sub_self]

lemma hahnSeriesSingle_9 (h : CoeffCondition_4 μ Φ) : spanSubmoduleZMod 1 (Φ (HahnSeries.single 1 1)) :=
  (h 1 _ (hahnSeriesSingle_8 1 1)).1

lemma hahnSeriesSingle_6 (h : CoeffCondition_4 μ Φ) : spanSubmoduleZMod 0 (aevalEqPolynomial (Φ (HahnSeries.single 1 1))) := by
  have := coeffIdentityMulZero_2 (hahnSeriesSingle_9 h); rwa [sub_self] at this

lemma hahnSeriesNeZero_2 (h : CoeffCondition_4 μ Φ) : Φ (HahnSeries.single 1 1) ≠ 0 := by
  intro h0
  have h1 := (h 1 (HahnSeries.single 1 1) (hahnSeriesSingle_8 1 1)).2
  rw [h0, HahnSeries.coeff_single_same, mul_one, HahnSeries.coeff_zero] at h1
  exact (μ ^ (1 : ℤ)).ne_zero h1.symm

lemma hahnSeriesEqZero_7 (h : CoeffCondition_4 μ Φ) : aevalIdentitySubfield Φ (HahnSeries.single (-1) 1) = 0 := by
  have e := valueEqZero_916 (Φ := Φ)
  rw [← hahnSeriesEqOne_3, mulEqAdd_157, hahnSeriesEqZero_6, mul_zero, add_zero] at e
  exact (mul_eq_zero.1 e).resolve_right (hahnSeriesNeZero_2 h)

lemma powEqZero_70 {y : ℂ⸨X⸩} (hy : aevalIdentitySubfield Φ y = 0) (n : ℕ) : aevalIdentitySubfield Φ (y ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact valueEqZero_916
  | succ n ih => rw [pow_succ, mulEqAdd_157, ih, hy]; simp

lemma hahnSeriesEqZero_10 (h : CoeffCondition_4 μ Φ) (k : ℤ) (c : ℂ) : aevalIdentitySubfield Φ (HahnSeries.single k c) = 0 := by
  rw [hahnSeriesIdentity_5, map_smul]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have e : HahnSeries.single (n : ℤ) (1 : ℂ) = HahnSeries.single 1 1 ^ n := by
      rw [HahnSeries.single_pow]; simp
    rw [e, powEqZero_70 hahnSeriesEqZero_6, smul_zero]
  · have e : HahnSeries.single (-(n : ℤ)) (1 : ℂ) = HahnSeries.single (-1) 1 ^ n := by
      rw [HahnSeries.single_pow]; simp
    rw [e, powEqZero_70 (hahnSeriesEqZero_7 h), smul_zero]

lemma addZero_3 (h : CoeffCondition_4 μ Φ) {N : ℤ} {t : ℂ⸨X⸩} (ht : spanSubmoduleZMod N t) : spanSubmoduleZMod (N - 1) (aevalIdentitySubfield Φ t) := by
  rw [hahnSeriesIdentity_21]
  have h1 : spanSubmoduleZMod (N - 1) (aevalEqPolynomial (Φ t)) := coeffIdentityMulZero_2 (h N t ht).1
  have h2 : spanSubmoduleZMod (N - 1) (Φ (aevalEqPolynomial t)) := (h (N - 1) _ (coeffIdentityMulZero_2 ht)).1
  have h3 := withTopCoeAdd h2 (hahnSeriesSingle_6 h)
  rw [add_zero] at h3
  exact hahnSeriesCoeffSub h1 h3

lemma differentialEqAevalAeval (h : CoeffCondition_4 μ Φ) (y : ℂ⸨X⸩) :
    aevalEqPolynomial (Φ y) = Φ (aevalEqPolynomial y) * aevalEqPolynomial (Φ (HahnSeries.single 1 1)) := by
  have e : aevalIdentitySubfield Φ y = 0 := by
    refine HahnSeries.ext (funext fun m => ?_)
    obtain ⟨s, t, hz, ht⟩ := mvPowerSeriesIdentity y (m + 2)
    rw [hz, map_add, map_sum]
    simp only [hahnSeriesEqZero_10 h, Finset.sum_const_zero, zero_add]
    exact addZero_3 h ht m (by omega)
  rw [hahnSeriesIdentity_21, sub_eq_zero] at e; exact e

lemma coeffEqOne_21 (σ τ : ℂ⸨X⸩) (h1 : spanSubmoduleZMod 1 σ) (h2 : spanSubmoduleZMod (-1) τ) (h3 : τ * σ = 1) :
    (τ * aevalEqPolynomial σ).coeff (-1) = 1 := by
  have hσ : σ = HahnSeries.single 1 1 * (HahnSeries.single (-1) 1 * σ) := by
    rw [← mul_assoc, hahnSeriesEqOne_4, one_mul]
  have huv : (HahnSeries.single 1 1 * τ) * (HahnSeries.single (-1) 1 * σ) = 1 := by
    calc (HahnSeries.single 1 1 * τ) * (HahnSeries.single (-1) 1 * σ)
        = (HahnSeries.single 1 1 * HahnSeries.single (-1) 1) * (τ * σ) := by ring
      _ = 1 := by rw [hahnSeriesEqOne_4, h3, one_mul]
  have hd : aevalEqPolynomial σ = HahnSeries.single (-1) 1 * σ +
      HahnSeries.single 1 1 * aevalEqPolynomial (HahnSeries.single (-1) 1 * σ) := by
    conv_lhs => rw [hσ]
    rw [mulEqAdd_23, hahnSeriesEqOne, one_mul]
  have hu : spanSubmoduleZMod 0 (HahnSeries.single 1 1 * τ) := by
    have := withTopCoeAdd (hahnSeriesSingle_8 1 1) h2; rwa [add_neg_cancel] at this
  have hvImpl : spanSubmoduleZMod 0 (HahnSeries.single (-1) 1 * σ) := by
    have := withTopCoeAdd (hahnSeriesSingle_8 (-1) 1) h1; rwa [neg_add_cancel] at this
  have hw := withTopCoeAdd hu (coeffIdentityEqOrLtOfLe hvImpl)
  rw [add_zero] at hw
  have key : τ * aevalEqPolynomial σ = HahnSeries.single (-1) 1 +
      (HahnSeries.single 1 1 * τ) * aevalEqPolynomial (HahnSeries.single (-1) 1 * σ) := by
    calc τ * aevalEqPolynomial σ = (HahnSeries.single (-1) 1 * HahnSeries.single 1 1) *
          (τ * (HahnSeries.single (-1) 1 * σ)) + (HahnSeries.single (-1) 1 *
          HahnSeries.single 1 1) * (τ * HahnSeries.single 1 1 *
          aevalEqPolynomial (HahnSeries.single (-1) 1 * σ)) := by rw [hahnSeriesEqOne_3, hd]; ring
      _ = HahnSeries.single (-1) 1 * ((HahnSeries.single 1 1 * τ) *
          (HahnSeries.single (-1) 1 * σ)) + (HahnSeries.single (-1) 1 *
          HahnSeries.single 1 1) * ((HahnSeries.single 1 1 * τ) *
          aevalEqPolynomial (HahnSeries.single (-1) 1 * σ)) := by ring
      _ = _ := by rw [huv, hahnSeriesEqOne_3]; ring
  rw [key, HahnSeries.coeff_add, HahnSeries.coeff_single_same, hw (-1) (by norm_num), add_zero]

lemma hahnSeriesEqOne_5 (h : CoeffCondition_4 μ Φ) :
    (Φ (HahnSeries.single (-1) 1) * aevalEqPolynomial (Φ (HahnSeries.single 1 1))).coeff (-1) = 1 :=
  coeffEqOne_21 _ _ (hahnSeriesSingle_9 h) (h (-1) _ (hahnSeriesSingle_8 (-1) 1)).1
    (by rw [← map_mul Φ, hahnSeriesEqOne_3, map_one Φ])

lemma hahnSeriesEqZero_4 (h : CoeffCondition_4 μ Φ) {k : ℤ} (hk : k ≠ -1) :
    (Φ (HahnSeries.single k 1) * aevalEqPolynomial (Φ (HahnSeries.single 1 1))).coeff (-1) = 0 := by
  have hk' : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
  have e : HahnSeries.single k (1 : ℂ) =
      aevalEqPolynomial (HahnSeries.single (k + 1) (((k : ℂ) + 1)⁻¹)) := by
    rw [hahnSeriesIdentity_12, add_sub_cancel_right]; push_cast; rw [mul_inv_cancel₀ hk']
  rw [e, ← differentialEqAevalAeval h, coeffIdentity_378]; norm_num

lemma hahnSeriesEqCoeff_3 (h : CoeffCondition_4 μ Φ) (z : ℂ⸨X⸩) :
    (Φ z * aevalEqPolynomial (Φ (HahnSeries.single 1 1))).coeff (-1) = z.coeff (-1) := by
  obtain ⟨s, t, hz, ht⟩ := mvPowerSeriesIdentity z 0
  have hst : ∀ k ∈ s, (Φ (HahnSeries.single k (z.coeff k)) *
      aevalEqPolynomial (Φ (HahnSeries.single 1 1))).coeff (-1) =
      (HahnSeries.single k (z.coeff k)).coeff (-1) := by
    intro k _
    rw [hahnSeriesIdentity_5 k (z.coeff k), polynomialIdentity_30, smul_mul', HahnSeries.coeff_smul,
      HahnSeries.coeff_smul]
    by_cases hk : k = -1
    · subst hk; rw [hahnSeriesEqOne_5 h, HahnSeries.coeff_single_same]
    · rw [hahnSeriesEqZero_4 h hk, HahnSeries.coeff_single_of_ne (Ne.symm hk)]
  have htv := withTopCoeAdd (h 0 t ht).1 (hahnSeriesSingle_6 h)
  rw [add_zero] at htv
  rw [hz, map_add, map_sum, add_mul, Finset.sum_mul, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, Finset.sum_congr rfl hst, htv (-1) (by norm_num),
    ht (-1) (by norm_num)]

lemma hahnSeriesMemForms {g : ℕ} {C C' : MvPolynomialPolynomialConstBallData ℂ g} (hI : C.subsemiringDep C' μ Φ) {ω : ℂ⸨X⸩}
    (hω : ω ∈ formsImpl C.ring) : Φ ω * aevalEqPolynomial (Φ (HahnSeries.single 1 1)) ∈ formsImpl C'.ring := by
  refine ⟨?_, fun y hy => ?_⟩
  · have := withTopCoeAdd (hI.1 0 ω hω.1).1 (hahnSeriesSingle_6 hI.1)
    rw [add_zero] at this; exact this
  · rw [← hI.2] at hy
    obtain ⟨y0Impl, hy0, rfl⟩ := Subalgebra.mem_map.1 hy
    have e : ((Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩) y0Impl) = Φ y0Impl := rfl
    rw [e, ← mul_assoc, ← map_mul Φ, hahnSeriesEqCoeff_3 hI.1]
    exact hω.2 y0Impl hy0

end change

section aevalEqAlgebraMap
variable {g : ℕ} {C : MvPolynomialPolynomialConstBallData ℂ g}

lemma ofPredMembership (C : MvPolynomialPolynomialConstBallData ℂ g) : (Set.ofPred (· ∈ C.cardLeDistBound)).Finite := C.cardLeDistBound.finite_toSet

lemma cardEqIdeal (hV : C.IsAdmissibleImpl) : (ofPredMembership C).toFinset.card = g := by
  have e : (ofPredMembership C).toFinset = C.cardLeDistBound := by ext; simp [Set.ofPred]
  rw [e, hV.card]

lemma toFinsetStrictBound (hV : C.IsAdmissibleImpl) (a : Fin g) : a.1 < (ofPredMembership C).toFinset.card := by
  rw [cardEqIdeal hV]; exact a.2

lemma posMemR (hV : C.IsAdmissibleImpl) (a : Fin g) : aIdentity C a ∈ C.cardLeDistBound :=
  Nat.nth_mem_of_lt_card (ofPredMembership C) (toFinsetStrictBound hV a)

lemma strictMonoAIdentity (hV : C.IsAdmissibleImpl) : StrictMono (aIdentity C) := fun _ b hab =>
  Nat.nth_lt_nth_of_lt_card (ofPredMembership C) hab (toFinsetStrictBound hV b)

lemma aEqB_7 (hV : C.IsAdmissibleImpl) {a b : Fin g} (h : aIdentity C a = aIdentity C b) : a = b :=
  (strictMonoAIdentity hV).injective h

lemma rangeIdentity_171 (hV : C.IsAdmissibleImpl) : Set.range (aIdentity C) = C.cardLeDistBound := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩; exact posMemR hV a
  · intro i hi
    have : i ∈ Nat.nth (· ∈ C.cardLeDistBound) '' Set.Iio (ofPredMembership C).toFinset.card := by
      rw [Nat.image_nth_Iio_card]; exact hi
    obtain ⟨n, hn, rfl⟩ := this
    exact ⟨⟨n, by rw [← cardEqIdeal hV]; exact hn⟩, rfl⟩

lemma oneLeAIdentity (hV : C.IsAdmissibleImpl) (a : Fin g) : 1 ≤ aIdentity C a := (hV.range _ (posMemR hV a)).1

lemma aIdentityEqSum (hV : C.IsAdmissibleImpl) : ∑ a, aIdentity C a = ∑ i ∈ C.cardLeDistBound, i := by
  have himgImpl : Finset.univ.image (aIdentity C) = C.cardLeDistBound := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, rangeIdentity_171 hV]
  rw [← himgImpl, Finset.sum_image (fun a _ b _ h => aEqB_7 hV h)]

lemma subringMembershipEqAIdentity_2 (C : MvPolynomialPolynomialConstBallData ℂ g) (a : Fin g) (n : ℕ) : (subringMembership C a).coeff (n : ℤ) =
    (if n + 1 = aIdentity C a then 1 else 0) - (C.f (n + 1)).coeff (-(aIdentity C a : ℤ)) := by
  rw [subringMembership, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]

lemma subringMembership_94 (C : MvPolynomialPolynomialConstBallData ℂ g) (a : Fin g) : spanSubmoduleZMod 0 (subringMembership C a) := fun m hm => by
  rw [subringMembership, PowerSeries.coeff_coe, if_pos hm]

lemma subringMembershipIdentity (hV : C.IsAdmissibleImpl) (a b : Fin g) :
    (subringMembership C a).coeff ((aIdentity C b : ℤ) - 1) = if a = b then 1 else 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, aIdentity C b = n + 1 := ⟨aIdentity C b - 1, by have := oneLeAIdentity hV b; omega⟩
  have hz := hV.zero _ (posMemR hV b)
  rw [hn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, subringMembershipEqAIdentity_2, ← hn, hz,
    HahnSeries.coeff_zero, sub_zero]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg (fun h => hab (aEqB_7 hV h.symm)), if_neg hab]

lemma coeffIdentity_10 (hV : C.IsAdmissibleImpl) {ω : ℂ⸨X⸩} (hω : spanSubmoduleZMod 0 ω) {j : ℕ} (hj : j ∉ C.cardLeDistBound) :
    (C.f j * ω).coeff (-1) = ω.coeff ((j : ℤ) - 1) +
      ∑ a, ω.coeff ((aIdentity C a : ℤ) - 1) * (C.f j).coeff (-(aIdentity C a : ℤ)) := by
  have ht : spanSubmoduleZMod 1 (C.f j - (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(aIdentity C a : ℤ)) ((C.f j).coeff (-(aIdentity C a : ℤ))))) := by
    intro m hm
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = -(i : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_sum]
    by_cases hi : i ∈ C.cardLeDistBound
    · obtain ⟨b, rfl⟩ : ∃ b, aIdentity C b = i := by
        rw [← Set.mem_range, rangeIdentity_171 hV]; exact hi
      have h1 : (HahnSeries.single (-(j : ℤ)) (1 : ℂ)).coeff (-(aIdentity C b : ℤ)) = 0 :=
        HahnSeries.coeff_single_of_ne (by
          intro e; apply hj; have : aIdentity C b = j := by omega
          rw [← this]; exact hi)
      rw [h1, Finset.sum_eq_single b (fun a _ hab => HahnSeries.coeff_single_of_ne (by
          intro e; apply hab; apply aEqB_7 hV; omega)) (by simp),
        HahnSeries.coeff_single_same]
      ring
    · rw [hV.mvPolynomialEqCoeff j hj i hi, Finset.sum_eq_zero (fun a _ => HahnSeries.coeff_single_of_ne (by
          intro e; apply hi; have : i = aIdentity C a := by omega
          rw [this]; exact posMemR hV a))]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, HahnSeries.coeff_single_same]; ring
      · rw [if_neg hij, HahnSeries.coeff_single_of_ne (by omega)]; ring
  have hsplit : C.f j * ω = (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(aIdentity C a : ℤ)) ((C.f j).coeff (-(aIdentity C a : ℤ)))) * ω +
      (C.f j - (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(aIdentity C a : ℤ)) ((C.f j).coeff (-(aIdentity C a : ℤ))))) * ω := by ring
  have htwImpl := withTopCoeAdd ht hω
  rw [hsplit, HahnSeries.coeff_add, htwImpl (-1) (by norm_num), add_zero, add_mul, Finset.sum_mul,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_single_mul, one_mul,
    show (-1 : ℤ) - -(j : ℤ) = (j : ℤ) - 1 by ring]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [HahnSeries.coeff_single_mul, mul_comm,
    show (-1 : ℤ) - -(aIdentity C a : ℤ) = (aIdentity C a : ℤ) - 1 by ring]

lemma mulMemSubmodule_17 (hV : C.IsAdmissibleImpl) {x y : ℂ⸨X⸩} (hx : x ∈ Submodule.span ℂ (Set.range C.f))
    (hy : y ∈ Submodule.span ℂ (Set.range C.f)) : x * y ∈ Submodule.span ℂ (Set.range C.f) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hV.mul i j
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_comm, smul_mul', mul_comm]; exact Submodule.smul_mem _ c hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [smul_mul']; exact Submodule.smul_mem _ c hx

lemma yMemSubmodule_18 (hV : C.IsAdmissibleImpl) {y : ℂ⸨X⸩} (hy : y ∈ C.ring) :
    y ∈ Submodule.span ℂ (Set.range C.f) := by
  have hy' : y ∈ Algebra.adjoin ℂ (Set.range C.f) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have e : HahnSeries.single 0 r = r • C.f 0 := by rw [hV.one, hahnSeriesIdentity_15, mul_one]
    rw [algebraMapEqHahnSeries_10, e]
    exact Submodule.smul_mem (Submodule.span ℂ (Set.range C.f)) r
      (Submodule.subset_span (Set.mem_range_self (f := C.f) 0))
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact mulMemSubmodule_17 hV hx hy

lemma isLocalRingIffValuation_3 (hV : C.IsAdmissibleImpl) {ω : ℂ⸨X⸩} (hω : spanSubmoduleZMod 0 ω) (hc : ∀ j ∉ C.cardLeDistBound, ω.coeff ((j : ℤ) - 1) +
    ∑ a, ω.coeff ((aIdentity C a : ℤ) - 1) * (C.f j).coeff (-(aIdentity C a : ℤ)) = 0) {y : ℂ⸨X⸩}
    (hy : y ∈ C.ring) : (y * ω).coeff (-1) = 0 := by
  have hs := yMemSubmodule_18 hV hy
  clear hy
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_cases hj : j ∈ C.cardLeDistBound
    · rw [hV.zero j hj, zero_mul]; rfl
    · rw [coeffIdentity_10 hV hω hj]; exact hc j hj
  | zero => rw [zero_mul]; rfl
  | add x y _ _ hx hy => rw [add_mul, HahnSeries.coeff_add, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_mul', HahnSeries.coeff_smul, hx, smul_zero]

lemma coeffIdentity_337 (hV : C.IsAdmissibleImpl) (ω : ℂ⸨X⸩) (m : ℕ) :
    (∑ a, ω.coeff ((aIdentity C a : ℤ) - 1) • subringMembership C a).coeff (m : ℤ) =
      if m + 1 ∈ C.cardLeDistBound then ω.coeff (m : ℤ)
      else -∑ a, ω.coeff ((aIdentity C a : ℤ) - 1) * (C.f (m + 1)).coeff (-(aIdentity C a : ℤ)) := by
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, subringMembershipEqAIdentity_2]
  split_ifs with h
  · obtain ⟨b, hb⟩ : ∃ b, aIdentity C b = m + 1 := by
      rw [← Set.mem_range, rangeIdentity_171 hV]; exact h
    rw [hV.zero _ h, Finset.sum_eq_single b]
    · rw [if_pos hb.symm, hb]; simp
    · intro a _ hab
      rw [if_neg (fun h' => hab (aEqB_7 hV (h'.symm.trans hb.symm)))]; simp
    · simp
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [if_neg (fun h' => h (by rw [h']; exact posMemR hV a))]; ring

lemma formsIffCoeff (hV : C.IsAdmissibleImpl) (ω : ℂ⸨X⸩) :
    ω ∈ formsImpl C.ring ↔ ω = ∑ a, ω.coeff ((aIdentity C a : ℤ) - 1) • subringMembership C a := by
  have hvb : spanSubmoduleZMod 0 (∑ a, ω.coeff ((aIdentity C a : ℤ) - 1) • subringMembership C a) := fun m hm => by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [HahnSeries.coeff_smul, subringMembership_94 C a m hm, smul_zero]
  constructor
  · rintro ⟨h0, h1⟩
    refine HahnSeries.ext (funext fun n => ?_)
    rcases lt_or_ge n 0 with hn | hn
    · rw [h0 n hn, hvb n hn]
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [coeffIdentity_337 hV]
      split_ifs with h
      · rfl
      · have e := coeffIdentity_10 hV h0 h
        rw [h1 _ (Algebra.subset_adjoin ⟨m + 1, rfl⟩)] at e
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at e
        linear_combination -e
  · intro h
    have hc : ∀ n, ω.coeff n = (∑ a, ω.coeff ((aIdentity C a : ℤ) - 1) • subringMembership C a).coeff n :=
      fun n => congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h
    have h0 : spanSubmoduleZMod 0 ω := fun m hm => (hc m).trans (hvb m hm)
    refine ⟨h0, fun y hy => isLocalRingIffValuation_3 hV h0 ?_ hy⟩
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hjposImpl
    · have e1 : ∀ a, (C.f 0).coeff (-(aIdentity C a : ℤ)) = 0 := fun a => by
        rw [hV.one, HahnSeries.coeff_one, if_neg]; have := oneLeAIdentity hV a; omega
      simp only [e1, mul_zero, Finset.sum_const_zero, add_zero]
      exact h0 _ (by norm_num)
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have e := hc m
      rw [coeffIdentity_337 hV, if_neg hj] at e
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [e, neg_add_cancel]

end aevalEqAlgebraMap

end rangeIdentity_50


theorem rangeIdentity_50 : ArithmeticHyperbolicCondition_2 := by
  intro _ g C hV
  refine ⟨fun a b => rangeIdentity_50.subringMembershipIdentity hV a b, fun ω => rangeIdentity_50.formsIffCoeff hV ω,
    ⟨rangeIdentity_50.aIdentityEqSum hV, rangeIdentity_50.strictMonoAIdentity hV, rangeIdentity_50.rangeIdentity_171 hV⟩,
    fun C' μ Φ hI => ⟨rangeIdentity_50.differentialEqAevalAeval hI.1, fun ω hω => rangeIdentity_50.hahnSeriesMemForms hI hω⟩⟩

end Arithmetic.MilnorWood.FormsL2Norm
