module

public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial IntermediateField

namespace UniformlyEncardCondition

theorem gEqH_7 {S : Type*} [Semiring S] {g h : MvPolynomial (Fin 3) ℚ →+* S}
    (h₀ : g (.X 0) = h (.X 0)) (h₁ : g (.X 1) = h (.X 1)) (h₂ : g (.X 2) = h (.X 2)) : g = h :=
  MvPolynomial.ringHom_ext (fun q => RingHom.congr_fun (Subsingleton.elim
    (g.comp MvPolynomial.C) (h.comp MvPolynomial.C)) q) (fun i => by fin_cases i <;> assumption)

theorem evalEqRange_4 {K : Type} [Field K] (φ : E →+* K) (s : K) (r : E[X])
    (hr : r.degree < 3) :
    r.eval₂ φ s = ∑ i ∈ Finset.range 3, φ (r.coeff i) * s ^ i := by
  by_cases h0 : r = 0
  · simp [h0]
  exact eval₂_eq_sum_range' φ ((natDegree_lt_iff_degree_lt h0).2 hr) s

theorem hNeBoundedDegree {K : Type} [Field K] [CharZero K] (f : BinaryPolynomialImpl) (a b : ℚ) (hab : a ≠ b) (φ : E →+* K)
    (s : K) (hs : s ^ 3 * φ (ι (f - C (C b))) = φ (ι (f - C (C a))))
    (hind : ∀ r : E[X], r.degree < 3 → r.eval₂ φ s = 0 → r = 0) (F : Type) [Field F] [CharZero F]
    (p : Fin 3 → F) (hp : p 2 ^ 3 * (aevalAeval (p 0) (p 1) f - b) = aevalAeval (p 0) (p 1) f - a)
    (R : MvPolynomial (Fin 3) ℚ) (hR : MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s] R = 0) :
    MvPolynomial.aeval p R = 0 := by
  have hEvalIdentity_30 : ∀ c : ℚ, aevalAeval (p 0) (p 1) (f - C (C c)) = aevalAeval (p 0) (p 1) f - c := by
    intro c
    simp
  set ValuationMvPolynomialCondition : BinaryPolynomialImpl := f - C (C a) with hPolynomialEqZero_2
  set MatrixAevalIffCondition : BinaryPolynomialImpl := f - C (C b) with hBaseMembership
  have hAevalAevalDistinct_3 : aevalAeval (p 0) (p 1) MatrixAevalIffCondition ≠ 0 := by
    intro h
    rw [hBaseMembership, hEvalIdentity_30] at h
    rw [h, mul_zero, eq_comm, sub_eq_zero] at hp
    rw [sub_eq_zero] at h
    exact hab (Rat.cast_injective (hp.symm.trans h))
  have hCastNonnegIdentity_15 : MatrixAevalIffCondition ≠ 0 := by
    rintro h
    exact hAevalAevalDistinct_3 (by rw [h, map_zero])
  let B := Localization.Away MatrixAevalIffCondition
  let evalIdentity_14 : BinaryPolynomialImpl →+* F := (aevalAeval (p 0) (p 1) : BinaryPolynomialImpl →ₐ[ℚ] F).toRingHom
  have hIsUnitIdentity_15 : IsUnit (algebraMap BinaryPolynomialImpl E MatrixAevalIffCondition) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective BinaryPolynomialImpl E)).2 hCastNonnegIdentity_15)
  let hMap_297 : B →+* E := IsLocalization.Away.lift MatrixAevalIffCondition hIsUnitIdentity_15
  let discriminantInProof : B →+* F := IsLocalization.Away.lift (g := evalIdentity_14) MatrixAevalIffCondition (isUnit_iff_ne_zero.2 hAevalAevalDistinct_3)
  have hjE : ∀ m, hMap_297 (algebraMap BinaryPolynomialImpl B m) = algebraMap BinaryPolynomialImpl E m := IsLocalization.Away.lift_eq MatrixAevalIffCondition hIsUnitIdentity_15
  have hRangeNeSubtype : ∀ m, discriminantInProof (algebraMap BinaryPolynomialImpl B m) = aevalAeval (p 0) (p 1) m :=
    IsLocalization.Away.lift_eq (g := evalIdentity_14) MatrixAevalIffCondition _
  have hInjOnEqBy : Function.Injective (algebraMap BinaryPolynomialImpl B) :=
    IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hCastNonnegIdentity_15)
  have hInjectiveEqBy_30 : Function.Injective hMap_297 := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers MatrixAevalIffCondition)]
    intro m n
    rw [hjE, hjE, hInjOnEqBy.eq_iff, (IsFractionRing.injective BinaryPolynomialImpl E).eq_iff]
  have : Nontrivial B := hMap_297.domain_nontrivial
  let mvPolynomialEval_49 : MvPolynomial (Fin 3) ℚ →+* B[X] := MvPolynomial.eval₂Hom
    (C.comp ((algebraMap BinaryPolynomialImpl B).comp (algebraMap ℚ BinaryPolynomialImpl)))
    ![C (algebraMap BinaryPolynomialImpl B (C X)), C (algebraMap BinaryPolynomialImpl B X), X]
  have hK : (eval₂RingHom (φ.comp hMap_297) s).comp mvPolynomialEval_49 =
      (MvPolynomial.aeval ![φ (ι (C X)), φ (ι X), s]).toRingHom :=
    gEqH_7 (by simp [mvPolynomialEval_49, hjE, ι]) (by simp [mvPolynomialEval_49, hjE, ι]) (by simp [mvPolynomialEval_49])
  have hF : (eval₂RingHom discriminantInProof (p 2)).comp mvPolynomialEval_49 = (MvPolynomial.aeval p).toRingHom :=
    gEqH_7 (by simp [mvPolynomialEval_49, hRangeNeSubtype]) (by simp [mvPolynomialEval_49, hRangeNeSubtype]) (by simp [mvPolynomialEval_49])
  let gBImpl : B[X] := X ^ 3 - C (algebraMap BinaryPolynomialImpl B ValuationMvPolynomialCondition * IsLocalization.Away.invSelf MatrixAevalIffCondition)
  have hmonImpl : gBImpl.Monic := monic_X_pow_sub_C _ (by norm_num)
  have hdegImpl : gBImpl.degree = 3 := by
    exact_mod_cast degree_X_pow_sub_C (by norm_num : 0 < 3)
      (algebraMap BinaryPolynomialImpl B ValuationMvPolynomialCondition * IsLocalization.Away.invSelf MatrixAevalIffCondition)
  have hIsLocalizationIdentity_3 : hMap_297 (IsLocalization.Away.invSelf MatrixAevalIffCondition) * algebraMap BinaryPolynomialImpl E MatrixAevalIffCondition = 1 := by
    rw [← hjE, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have hDiscriminantIdentity : discriminantInProof (IsLocalization.Away.invSelf MatrixAevalIffCondition) * aevalAeval (p 0) (p 1) MatrixAevalIffCondition = 1 := by
    rw [← hRangeNeSubtype, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  have hAevalAevalIdentity_7 : aevalAeval (p 0) (p 1) ValuationMvPolynomialCondition = aevalAeval (p 0) (p 1) f - a := hEvalIdentity_30 a
  have hAevalAevalIdentity_9 : aevalAeval (p 0) (p 1) MatrixAevalIffCondition = aevalAeval (p 0) (p 1) f - b := hEvalIdentity_30 b
  have hs' : s ^ 3 * φ (algebraMap BinaryPolynomialImpl E MatrixAevalIffCondition) = φ (algebraMap BinaryPolynomialImpl E ValuationMvPolynomialCondition) := hs
  have hToNatIdentity : gBImpl.eval₂ (φ.comp hMap_297) s = 0 := by
    have h1 : φ (hMap_297 (IsLocalization.Away.invSelf MatrixAevalIffCondition)) * φ (algebraMap BinaryPolynomialImpl E MatrixAevalIffCondition) = 1 := by
      rw [← map_mul, hIsLocalizationIdentity_3, map_one]
    simp only [gBImpl]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, RingHom.comp_apply, map_mul, hjE, map_mul, ← hs']
    linear_combination (-(s ^ 3)) * h1
  have constantHImpl : gBImpl.eval₂ discriminantInProof (p 2) = 0 := by
    simp only [gBImpl]
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, map_mul, hRangeNeSubtype, hAevalAevalIdentity_7]
    rw [hAevalAevalIdentity_9] at hDiscriminantIdentity
    rw [← hp]
    linear_combination (-(p 2 ^ 3)) * hDiscriminantIdentity
  have hdivImpl := modByMonic_add_div (mvPolynomialEval_49 R) gBImpl
  have hRK : (mvPolynomialEval_49 R).eval₂ (φ.comp hMap_297) s = 0 := by
    have := RingHom.congr_fun hK R
    simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] at this
    rw [this, hR]
  have hNormLeK : (mvPolynomialEval_49 R %ₘ gBImpl).eval₂ (φ.comp hMap_297) s = 0 := by
    rw [← hdivImpl, eval₂_add, eval₂_mul, hToNatIdentity, zero_mul, add_zero] at hRK
    exact hRK
  have hr0 : mvPolynomialEval_49 R %ₘ gBImpl = 0 := by
    have hlt : ((mvPolynomialEval_49 R %ₘ gBImpl).map hMap_297).degree < 3 :=
      (degree_map_le).trans_lt (hdegImpl ▸ degree_modByMonic_lt _ hmonImpl)
    have := hind _ hlt (by rw [eval₂_map]; exact hNormLeK)
    exact (Polynomial.map_eq_zero_iff hInjectiveEqBy_30).1 this
  have := RingHom.congr_fun hF R
  simp only [RingHom.comp_apply, coe_eval₂RingHom, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] at this
  rw [← this, ← hdivImpl, hr0, zero_add, eval₂_mul, constantHImpl, zero_mul]

end UniformlyEncardCondition

end Arithmetic.Deduction.RationalValues
