import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleFinrankCondition
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine2
import P.EllipticTranscendence.IsogenyEstimates.Trunc
import P.EllipticTranscendence.IsogenyEstimates.UnfoldIsSeparable
import P.EllipticTranscendence.IsogenyEstimates.MaxSynthPendingDepth
import P.EllipticTranscendence.IsogenyEstimates.PowerSeries

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.L.IsUnitRingInverseCoeIooTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem addSubgroupEqIoo {submoduleInProof : Type} [Field submoduleInProof] [DecidableEq submoduleInProof] {M : Type} [AddCommMonoid M]
    (l : submoduleInProof) (T : (weierstrassCurveSubmodule l).toAffine.Point) (N : ℕ) (hN : addOrderOf T = N) (hN1 : 0 < N)
    (G : (weierstrassCurveSubmodule l).toAffine.Point → M) :
    ∑ᶠ S ∈ toAffinePoint_12 l (AddSubgroup.zmultiples T), G S = ∑ i ∈ Finset.Ioo 0 N, G (i • T) := by
  have hT : IsOfFinAddOrder T := by rw [← addOrderOf_pos_iff]; omega
  rw [← finsum_mem_coe_finset]
  symm
  apply finsum_mem_eq_of_bijOn (fun i : ℕ => i • T)
  · refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi
      refine ⟨AddSubgroup.nsmul_mem_zmultiples T i, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro h0
      have := addOrderOf_le_of_nsmul_eq_zero hi.1 h0
      omega
    · intro i hi j hj hij
      simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi hj
      exact nsmul_injOn_Iio_addOrderOf (by simp only [Set.mem_Iio]; omega)
        (by simp only [Set.mem_Iio]; omega) hij
    · rintro S ⟨hS, hS0⟩
      rw [SetLike.mem_coe, hT.mem_zmultiples_iff_mem_range_addOrderOf] at hS
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hS
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.coe_Ioo, Set.mem_Ioo]
      simp only [Finset.mem_range] at hi
      refine ⟨Nat.pos_of_ne_zero fun h0 => hS0 ?_, by omega⟩
      simp [h0]
  · intro i _; rfl

theorem inverseIdentity_2 {A E : Type} [CommRing A] [Field E] (α : A →+* E) {u : A} (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  obtain ⟨U, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, U.inv_mul, map_one])

theorem derivativeEqPow_6 {R : Type} [CommRing R] (l u : R) :
    (derivative (submoduleZMod_10 l)).eval u = 3 * u ^ 2 - 2 * (1 + l) * u + l := by
  simp only [submoduleZMod_10, derivative_mul, derivative_X, derivative_sub, derivative_C, derivative_one,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_zero]
  ring

theorem evalEqMul_4 {R : Type} [CommRing R] (l u : R) : (submoduleZMod_10 l).eval u = u * (u - 1) * (u - l) := by
  simp [submoduleZMod_10]

section zmultiplesInProof_6

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 y1Impl : L} {hx : x1 ∈ O} {hy : y1Impl ∈ O}

theorem submoduleSubfieldEqElimGt {E : Type} [Field E] [CharZero E] [DecidableEq E]
    (α : submoduleSubfield O x1 y1Impl hx hy →+* E) (N : ℕ) (hN1 : 0 < N)
    (hu2 : IsUnit (2 : submoduleSubfield O x1 y1Impl hx hy)) (hu3 : IsUnit (3 : submoduleSubfield O x1 y1Impl hx hy))
    (isUnitSubmoduleSubfield : IsUnit (N : submoduleSubfield O x1 y1Impl hx hy))
    (hul : IsUnit (submoduleSubfield_3 O x1 y1Impl hx hy)) (isUnitSubmoduleSubfield_2 : IsUnit (submoduleSubfield_3 O x1 y1Impl hx hy - 1))
    (x y : E) (h : (weierstrassCurveSubmodule (α (submoduleSubfield_3 O x1 y1Impl hx hy))).toAffine.Nonsingular x y)
    (hordImpl : addOrderOf (Point.some x y h) = N)
    (hX : ∀ i, 0 < i → i < N → pointSubmodule (i • Point.some x y h) = α (submoduleSubfield_24 O x1 y1Impl hx hy i).1)
    (i : Fin 5) :
    α (submoduleSubfield_30 O x1 y1Impl hx hy N i) =
      elimGt (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) i := by
  have hValuationIdentityIdentity : valuationIdentity (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = N := by rw [valuationIdentity, Nat.card_zmultiples, hordImpl]
  have hsx : mvPolynomialBound_2 (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, α (submoduleSubfield_24 O x1 y1Impl hx hy j).1 := by
    rw [mvPolynomialBound_2, addSubgroupEqIoo _ _ N hordImpl hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2]
  have ht1Impl : linearIndependentIff (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (3 * α (submoduleSubfield_24 O x1 y1Impl hx hy j).1 ^ 2 -
      2 * (1 + α (submoduleSubfield_3 O x1 y1Impl hx hy)) * α (submoduleSubfield_24 O x1 y1Impl hx hy j).1 + α (submoduleSubfield_3 O x1 y1Impl hx hy)) := by
    rw [linearIndependentIff, addSubgroupEqIoo _ _ N hordImpl hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj; rw [hX j hj.1 hj.2, IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory.derivativeEqPow]
  have ht2Impl : spanIff (α (submoduleSubfield_3 O x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some x y h)) = ∑ j ∈ Finset.Ioo 0 N, (2 * (α (submoduleSubfield_24 O x1 y1Impl hx hy j).1 *
      (α (submoduleSubfield_24 O x1 y1Impl hx hy j).1 - 1) * (α (submoduleSubfield_24 O x1 y1Impl hx hy j).1 - α (submoduleSubfield_3 O x1 y1Impl hx hy))) +
      α (submoduleSubfield_24 O x1 y1Impl hx hy j).1 * (3 * α (submoduleSubfield_24 O x1 y1Impl hx hy j).1 ^ 2 -
      2 * (1 + α (submoduleSubfield_3 O x1 y1Impl hx hy)) * α (submoduleSubfield_24 O x1 y1Impl hx hy j).1 + α (submoduleSubfield_3 O x1 y1Impl hx hy))) := by
    rw [spanIff, addSubgroupEqIoo _ _ N hordImpl hN1]
    exact Finset.sum_congr rfl fun j hj => by
      simp only [Finset.mem_Ioo] at hj
      rw [hX j hj.1 hj.2, IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory.derivativeEqPow, IsogenyEstimates.V.LogDerivNcardSdiffSingletonAddOneTheory.evalEqMul_3]
  have memComplSingletonIff_3 : IsUnit (27 : submoduleSubfield O x1 y1Impl hx hy) := by
    have := hu3.pow 3; norm_num at this; exact this
  have h9Impl : IsUnit (9 * (N : submoduleSubfield O x1 y1Impl hx hy) ^ 2) := by
    have := (hu3.pow 2).mul (isUnitSubmoduleSubfield.pow 2)
    rwa [show (3 : submoduleSubfield O x1 y1Impl hx hy) ^ 2 = 9 by norm_num] at this
  have e2 : α 2 = 2 := map_ofNat α 2
  have e3Impl : α 3 = 3 := map_ofNat α 3
  have e4 : α 4 = 4 := map_ofNat α 4
  have e5 : α 5 = 5 := map_ofNat α 5
  have e7Impl : α 7 = 7 := map_ofNat α 7
  have intermediateFieldIndepConditionMap : α 9 = 9 := map_ofNat α 9
  have hMapOfNatIdentity_2 : α 27 = 27 := map_ofNat α 27
  have h2n : IsUnit (2 * (N : submoduleSubfield O x1 y1Impl hx hy) ^ 3) := hu2.mul (isUnitSubmoduleSubfield.pow 3)
  have hll : IsUnit (2 * submoduleSubfield_3 O x1 y1Impl hx hy * (submoduleSubfield_3 O x1 y1Impl hx hy - 1)) := (hu2.mul hul).mul isUnitSubmoduleSubfield_2
  fin_cases i <;>
    simp [submoduleSubfield_30, elimGt, P, p, Q, R, a, arrIdentity, hsx, ht1Impl, ht2Impl, hValuationIdentityIdentity, submoduleSubfield_23, derivativeEqPow_6, evalEqMul_4,
      inverseIdentity_2 α hu3, inverseIdentity_2 α isUnitSubmoduleSubfield, inverseIdentity_2 α memComplSingletonIff_3, inverseIdentity_2 α h9Impl, inverseIdentity_2 α h2n,
      inverseIdentity_2 α hll, div_eq_mul_inv, e2, e3Impl, e4, e5, e7Impl, intermediateFieldIndepConditionMap, hMapOfNatIdentity_2]

end zmultiplesInProof_6


section Val

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

abbrev valuationSubringInProof_14 : ValuationSubring F := (w.valuation F).valuationSubring

theorem coreIffValuation_4 (x : F) : Core.numberFieldHeightOneSpectrum w x = 1 ↔ w.valuation F x = 1 := by
  rw [Core.numberFieldHeightOneSpectrum, NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_eq_one]
  exact WithZeroMulInt.toNNReal_eq_one_iff _ _
    (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w))

theorem coreIffValuation_5 (x : F) : Core.numberFieldHeightOneSpectrum w x < 1 ↔ w.valuation F x < 1 := by
  rw [Core.numberFieldHeightOneSpectrum, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_lt_coe]
  exact WithZeroMulInt.toNNReal_lt_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem coreIffValuation_3 (x : F) : Core.numberFieldHeightOneSpectrum w x ≤ 1 ↔ w.valuation F x ≤ 1 := by
  rw [Core.numberFieldHeightOneSpectrum, NumberField.HeightOneSpectrum.adicAbv_def, ← NNReal.coe_one, NNReal.coe_le_coe]
  exact WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem valuationSubringIffCore (x : F) : (valuationSubringInProof_14 w).valuation x = 1 ↔ Core.numberFieldHeightOneSpectrum w x = 1 := by
  rw [coreIffValuation_4, ((w.valuation F).isEquiv_valuation_valuationSubring).eq_one_iff_eq_one]

theorem isUnitInProof_96 (u : valuationSubringInProof_14 w) (h : Core.numberFieldHeightOneSpectrum w (u : F) = 1) : IsUnit u :=
  (ValuationSubring.valuation_eq_one_iff _ u).2 ((valuationSubringIffCore w _).2 h)

theorem coreEqOne_3 {a b : F} (h : Core.numberFieldHeightOneSpectrum w (a * b) = 1) (ha : Core.numberFieldHeightOneSpectrum w a ≤ 1)
    (hb : Core.numberFieldHeightOneSpectrum w b ≤ 1) : Core.numberFieldHeightOneSpectrum w a = 1 := by
  simp only [Core.numberFieldHeightOneSpectrum, map_mul] at h ha hb ⊢
  have h0 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg a
  have h1 := (NumberField.HeightOneSpectrum.adicAbv F w).nonneg b
  nlinarith

def idealValuationSubring_4 (i : ℕ) : Ideal (valuationSubringInProof_14 w) where
  carrier := {a | w.valuation F (a : F) ≤ WithZero.exp (-(i : ℤ))}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact le_trans (Valuation.map_add _ _ _) (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
    rw [show ((c * a : valuationSubringInProof_14 w) : F) = (c : F) * a from rfl, map_mul]
    exact le_trans (mul_le_of_le_one_left' c.2) ha

theorem aMembership_52 {a : valuationSubringInProof_14 w} (ha : a ∈ IsLocalRing.maximalIdeal (valuationSubringInProof_14 w)) : a ∈ idealValuationSubring_4 w 1 := by
  have h := (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 ha
  show w.valuation F (a : F) ≤ WithZero.exp (-((1 : ℕ) : ℤ))
  refine (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 ?_
  rwa [← WithZero.exp_add, Nat.cast_one, neg_add_cancel, WithZero.exp_zero]

theorem mulMemAdd_25 {i : ℕ} (hi : 1 ≤ i) {a b : valuationSubringInProof_14 w} (ha : a ∈ idealValuationSubring_4 w i) (hb : b ∈ idealValuationSubring_4 w i) :
    a * b ∈ idealValuationSubring_4 w (i + 1) := by
  show w.valuation F ((a * b : valuationSubringInProof_14 w) : F) ≤ _
  rw [show ((a * b : valuationSubringInProof_14 w) : F) = (a : F) * b from rfl, map_mul]
  refine le_trans (mul_le_mul' ha hb) ?_
  rw [← WithZero.exp_add, WithZero.exp_le_exp]
  push_cast; omega

theorem oneLeIdeal_2 (t : valuationSubringInProof_14 w) (ht : (t : F) ≠ 0) (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ a ∈ idealValuationSubring_4 w n, a ∈ Ideal.span {t ^ k} := by
  have hvImpl : w.valuation F (t : F) ≠ 0 := by simpa using ht
  refine ⟨(-((k : ℤ) * WithZero.log (w.valuation F (t : F)))).toNat + 1, by omega, fun a ha => ?_⟩
  have ha' : w.valuation F (a : F) ≤ w.valuation F ((t : F) ^ k) := by
    refine le_trans ha ?_
    rw [map_pow, ← WithZero.exp_log hvImpl, ← WithZero.exp_nsmul, WithZero.exp_log hvImpl,
      WithZero.exp_le_exp, nsmul_eq_mul]
    have := Int.self_le_toNat (-((k : ℤ) * WithZero.log (w.valuation F (t : F))))
    omega
  have mulIdentity_19 : ((t : F) ^ k) ≠ 0 := pow_ne_zero _ ht
  have hmem : (a : F) / (t : F) ^ k ∈ valuationSubringInProof_14 w := by
    show w.valuation F _ ≤ 1
    rw [map_div₀]
    exact (div_le_one₀ (zero_lt_iff.2 (by simpa using mulIdentity_19))).2 ha'
  refine (Ideal.mem_span_singleton').2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  show (a : F) / (t : F) ^ k * ((t ^ k : valuationSubringInProof_14 w) : F) = a
  rw [show ((t ^ k : valuationSubringInProof_14 w) : F) = (t : F) ^ k from rfl]
  field_simp

end Val

section Ring

variable {L : Type} [Field L] {O : ValuationSubring L} {x1 y1Impl : L} {hx : x1 ∈ O} {hy : y1Impl ∈ O}

theorem algebraMapIdentity_129 (p : MvPolynomial (Fin 2) O) :
    isLocalizationLift O x1 y1Impl hx hy (algebraMap _ _ p) = mvPolynomialInProof_124 O x1 y1Impl hx hy p :=
  IsLocalization.lift_eq _ _

theorem algebraMapIdentity_495 (c : O) : algebraMap O (submoduleSubfield O x1 y1Impl hx hy) c =
    algebraMap (MvPolynomial (Fin 2) O) (submoduleSubfield O x1 y1Impl hx hy) (MvPolynomial.C c) := rfl

theorem algebraMapEqC_8 (c : O) : isLocalizationLift O x1 y1Impl hx hy (algebraMap O _ c) = c := by
  rw [algebraMapIdentity_495, algebraMapIdentity_129]; simp [mvPolynomialInProof_124]

theorem isUnitInProof_31 (b : submoduleSubfield O x1 y1Impl hx hy) (hb : IsUnit (isLocalizationLift O x1 y1Impl hx hy b)) : IsUnit b := by
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (idealMvPolynomial_4 O x1 y1Impl hx hy).primeCompl b
  have hs : IsUnit (algebraMap _ (submoduleSubfield O x1 y1Impl hx hy) (s : MvPolynomial (Fin 2) O)) :=
    IsLocalization.map_units _ s
  have hp : p ∈ (idealMvPolynomial_4 O x1 y1Impl hx hy).primeCompl := by
    intro hmem
    have hu : IsUnit (mvPolynomialInProof_124 O x1 y1Impl hx hy p) := by
      rw [← algebraMapIdentity_129, ← hps, map_mul]; exact hb.mul (hs.map _)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu (RingHom.mem_ker.1 hmem)
  have hpu := IsLocalization.map_units (submoduleSubfield O x1 y1Impl hx hy) (⟨p, hp⟩ : (idealMvPolynomial_4 O x1 y1Impl hx hy).primeCompl)
  exact isUnit_of_mul_isUnit_left (show IsUnit (b * _) by rw [hps]; exact hpu)

theorem mvPolynomialAlgebraMap_15 (Q : submoduleSubfield O x1 y1Impl hx hy → Prop) (hC : ∀ c : O, Q (algebraMap O _ c))
    (hX : Q (submoduleSubfield_22 O x1 y1Impl hx hy)) (hY : Q (submoduleSubfield_4 O x1 y1Impl hx hy))
    (haddImpl : ∀ a b, Q a → Q b → Q (a + b)) (hmul : ∀ a b, Q a → Q b → Q (a * b))
    (hdivImpl : ∀ a s, IsUnit s → Q s → Q (a * s) → Q a) (b : submoduleSubfield O x1 y1Impl hx hy) : Q b := by
  have hp : ∀ p : MvPolynomial (Fin 2) O, Q (algebraMap _ (submoduleSubfield O x1 y1Impl hx hy) p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [← algebraMapIdentity_495]; exact hC c
    | add p q hp hq => rw [map_add]; exact haddImpl _ _ hp hq
    | mul_X p n hp =>
      rw [map_mul]; refine hmul _ _ hp ?_
      fin_cases n
      · exact hX
      · exact hY
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (idealMvPolynomial_4 O x1 y1Impl hx hy).primeCompl b
  exact hdivImpl b _ (IsLocalization.map_units _ s) (hp _) (by rw [hps]; exact hp p)

theorem inverseEqZero {A : Type} [CommRing A] (d : Derivation ℤ A A) {u : A} (hu : IsUnit u)
    (hd : d u = 0) : d (Ring.inverse u) = 0 := by
  have h1 : d (u * Ring.inverse u) = 0 := by
    rw [Ring.mul_inverse_cancel u hu, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, hd, smul_zero, add_zero, smul_eq_mul] at h1
  exact hu.mul_right_eq_zero.1 h1

theorem polynomialIdentity_2 {S : Type} [CommRing S] (gcdInProof_2 gcdInProof_3 : submoduleSubfield O x1 y1Impl hx hy →+* S) (J J' : Ideal S)
    (hJJ : ∀ a b, a ∈ J → b ∈ J → a * b ∈ J') (hδ : ∀ b, gcdInProof_2 b - gcdInProof_3 b ∈ J)
    (hO : ∀ c : O, gcdInProof_2 (algebraMap O _ c) = gcdInProof_3 (algebraMap O _ c))
    (d1 d2 : Derivation ℤ (submoduleSubfield O x1 y1Impl hx hy) (submoduleSubfield O x1 y1Impl hx hy))
    (hOIdentity_3 : AlgebraMapCondition_19 (O := O) d1) (hOIdentity_4 : AlgebraMapCondition_19 (O := O) d2)
    (h1x : d1 (submoduleSubfield_22 O x1 y1Impl hx hy) = 2 * submoduleSubfield_4 O x1 y1Impl hx hy)
    (submoduleSubfield_55 : d1 (submoduleSubfield_4 O x1 y1Impl hx hy) = submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy))
    (hMulMemLattice : d2 (submoduleSubfield_22 O x1 y1Impl hx hy) = 0) (isUnitInProof_124 : d2 (submoduleSubfield_4 O x1 y1Impl hx hy) = 1)
    (hy2 : IsUnit (2 * submoduleSubfield_4 O x1 y1Impl hx hy)) (l hh : submoduleSubfield O x1 y1Impl hx hy) (hl : gcdInProof_2 l = gcdInProof_3 l)
    (h1l : d1 l = 0) (isUnitInProof_123 : IsUnit (d2 l)) (permInProof_12 : gcdInProof_2 hh = gcdInProof_3 hh) (isUnitInProof_126 : IsUnit (d1 hh)) :
    ∀ b, gcdInProof_2 b - gcdInProof_3 b ∈ J' := by
  obtain ⟨u, hu⟩ : ∃ u, u = gcdInProof_3 (Ring.inverse (2 * submoduleSubfield_4 O x1 y1Impl hx hy)) *
      (gcdInProof_2 (submoduleSubfield_22 O x1 y1Impl hx hy) - gcdInProof_3 (submoduleSubfield_22 O x1 y1Impl hx hy)) := ⟨_, rfl⟩
  obtain ⟨v, hvImpl⟩ : ∃ v, v = (gcdInProof_2 (submoduleSubfield_4 O x1 y1Impl hx hy) - gcdInProof_3 (submoduleSubfield_4 O x1 y1Impl hx hy)) -
      gcdInProof_3 (submoduleSubfield_23 O x1 y1Impl hx hy (submoduleSubfield_22 O x1 y1Impl hx hy)) * u := ⟨_, rfl⟩
  have hE : ∀ b, gcdInProof_2 b - gcdInProof_3 b - gcdInProof_3 (d1 b) * u - gcdInProof_3 (d2 b) * v ∈ J' := by
    refine mvPolynomialAlgebraMap_15 _ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c; rw [hO c, hOIdentity_3 c, hOIdentity_4 c]; simp
    · have h2 : gcdInProof_3 (2 * submoduleSubfield_4 O x1 y1Impl hx hy) * gcdInProof_3 (Ring.inverse (2 * submoduleSubfield_4 O x1 y1Impl hx hy)) = 1 := by
        rw [← map_mul, Ring.mul_inverse_cancel _ hy2, map_one]
      have e : gcdInProof_2 (submoduleSubfield_22 O x1 y1Impl hx hy) - gcdInProof_3 (submoduleSubfield_22 O x1 y1Impl hx hy) - gcdInProof_3 (d1 (submoduleSubfield_22 O x1 y1Impl hx hy)) * u -
          gcdInProof_3 (d2 (submoduleSubfield_22 O x1 y1Impl hx hy)) * v = 0 := by
        rw [h1x, hMulMemLattice, map_zero, hu]
        linear_combination (-(gcdInProof_2 (submoduleSubfield_22 O x1 y1Impl hx hy) - gcdInProof_3 (submoduleSubfield_22 O x1 y1Impl hx hy))) * h2
      rw [e]; exact J'.zero_mem
    · have e : gcdInProof_2 (submoduleSubfield_4 O x1 y1Impl hx hy) - gcdInProof_3 (submoduleSubfield_4 O x1 y1Impl hx hy) - gcdInProof_3 (d1 (submoduleSubfield_4 O x1 y1Impl hx hy)) * u -
          gcdInProof_3 (d2 (submoduleSubfield_4 O x1 y1Impl hx hy)) * v = 0 := by
        rw [submoduleSubfield_55, isUnitInProof_124, map_one, hvImpl]; ring
      rw [e]; exact J'.zero_mem
    · intro a b ha hb
      have e : gcdInProof_2 (a + b) - gcdInProof_3 (a + b) - gcdInProof_3 (d1 (a + b)) * u - gcdInProof_3 (d2 (a + b)) * v =
          (gcdInProof_2 a - gcdInProof_3 a - gcdInProof_3 (d1 a) * u - gcdInProof_3 (d2 a) * v) +
            (gcdInProof_2 b - gcdInProof_3 b - gcdInProof_3 (d1 b) * u - gcdInProof_3 (d2 b) * v) := by
        simp only [map_add]; ring
      rw [e]; exact J'.add_mem ha hb
    · intro a b ha hb
      have e : gcdInProof_2 (a * b) - gcdInProof_3 (a * b) - gcdInProof_3 (d1 (a * b)) * u - gcdInProof_3 (d2 (a * b)) * v =
          gcdInProof_3 a * (gcdInProof_2 b - gcdInProof_3 b - gcdInProof_3 (d1 b) * u - gcdInProof_3 (d2 b) * v) +
            gcdInProof_3 b * (gcdInProof_2 a - gcdInProof_3 a - gcdInProof_3 (d1 a) * u - gcdInProof_3 (d2 a) * v) +
            (gcdInProof_2 a - gcdInProof_3 a) * (gcdInProof_2 b - gcdInProof_3 b) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [e]
      exact J'.add_mem (J'.add_mem (J'.mul_mem_left _ hb) (J'.mul_mem_left _ ha))
        (hJJ _ _ (hδ a) (hδ b))
    · intro a s hs hSMemQ zmultiplesInProof_8
      have e : gcdInProof_3 s * (gcdInProof_2 a - gcdInProof_3 a - gcdInProof_3 (d1 a) * u - gcdInProof_3 (d2 a) * v) =
          (gcdInProof_2 (a * s) - gcdInProof_3 (a * s) - gcdInProof_3 (d1 (a * s)) * u - gcdInProof_3 (d2 (a * s)) * v) -
            gcdInProof_3 a * (gcdInProof_2 s - gcdInProof_3 s - gcdInProof_3 (d1 s) * u - gcdInProof_3 (d2 s) * v) -
            (gcdInProof_2 a - gcdInProof_3 a) * (gcdInProof_2 s - gcdInProof_3 s) := by
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]; ring
      rw [← Ideal.unit_mul_mem_iff_mem _ (hs.map gcdInProof_3), e]
      exact J'.sub_mem (J'.sub_mem zmultiplesInProof_8 (J'.mul_mem_left _ hSMemQ)) (hJJ _ _ (hδ a) (hδ s))
  have hSubmoduleIdentity_5 : v ∈ J' := by
    have h := hE l
    rw [hl, h1l, map_zero, sub_self, zero_mul, sub_zero, zero_sub, neg_mem_iff] at h
    exact (Ideal.unit_mul_mem_iff_mem _ (isUnitInProof_123.map gcdInProof_3)).1 h
  have huJ : u ∈ J' := by
    have h := hE hh
    rw [permInProof_12, sub_self, zero_sub] at h
    have e : gcdInProof_3 (d1 hh) * u = -(-(gcdInProof_3 (d1 hh) * u) - gcdInProof_3 (d2 hh) * v) - gcdInProof_3 (d2 hh) * v := by ring
    refine (Ideal.unit_mul_mem_iff_mem _ (isUnitInProof_126.map gcdInProof_3)).1 ?_
    rw [e]; exact J'.sub_mem (J'.neg_mem h) (J'.mul_mem_left _ hSubmoduleIdentity_5)
  intro b
  have e : gcdInProof_2 b - gcdInProof_3 b = (gcdInProof_2 b - gcdInProof_3 b - gcdInProof_3 (d1 b) * u - gcdInProof_3 (d2 b) * v) + gcdInProof_3 (d1 b) * u +
      gcdInProof_3 (d2 b) * v := by ring
  rw [e]; exact J'.add_mem (J'.add_mem (hE b) (J'.mul_mem_left _ huJ)) (J'.mul_mem_left _ hSubmoduleIdentity_5)

end Ring

section Sums

theorem rangeIdentity_231 {A O : Type} [CommRing A] [CommRing O] (DA : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : DA b = 0) :
    ∑ j ∈ Finset.range (k + 1), α ((⇑DA)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) = α b := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, hb, IsogenyEstimates.G.MaxSynthPendingDepthMapTheory.pderivEqPolynomial_3, map_zero, zero_mul, zero_mul]]
  simp

theorem rangeEqAdd_32 {A O : Type} [CommRing A] [CommRing O] (DA : Derivation ℤ A A)
    (α : A →+* O) (t : O) (k : ℕ) (b : A) (hb : DA b = 1) :
    ∑ j ∈ Finset.range (k + 2), α ((⇑DA)^[j] b) * t ^ j * Ring.inverse (j.factorial : O) =
      α b + t := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun j _ => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hb,
      Derivation.map_one_eq_zero, IsogenyEstimates.G.MaxSynthPendingDepthMapTheory.pderivEqPolynomial_3, map_zero, zero_mul, zero_mul]]
  simp [hb]
  ring

theorem affineIdentity {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {x y x' y' : E}
    (h : W.Nonsingular x y) (h' : W.Nonsingular x' y') (ex : x = x') (eyImpl : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst ex; subst eyImpl; rfl

end Sums

section CoreCondition

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

theorem valuationSubringSubmoduleSubfield {x1 y1Impl : F} {hx : x1 ∈ valuationSubringInProof_14 w} {hy : y1Impl ∈ valuationSubringInProof_14 w} (N k : ℕ) (hk1Impl : 1 ≤ k)
    (β : submoduleSubfield (valuationSubringInProof_14 w) x1 y1Impl hx hy →+* valuationSubringInProof_14 w)
    (DA d1 valueEqZero_14 : Derivation ℤ (submoduleSubfield (valuationSubringInProof_14 w) x1 y1Impl hx hy) (submoduleSubfield (valuationSubringInProof_14 w) x1 y1Impl hx hy))
    (evalAtomInProof : valuationSubringInProof_14 w) (ht0Impl : (evalAtomInProof : F) ≠ 0) (htm : evalAtomInProof ∈ IsLocalRing.maximalIdeal (valuationSubringInProof_14 w))
    (hOMembership_3 : evalAtomInProof = β (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy) - isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy))
    (ψ : submoduleSubfield (valuationSubringInProof_14 w) x1 y1Impl hx hy →+* valuationSubringInProof_14 w ⧸ Ideal.span {evalAtomInProof ^ k})
    (hψ : ∀ b, ψ b = Ideal.Quotient.mk _ (∑ j ∈ Finset.range k,
      isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy ((⇑DA)^[j] b) * evalAtomInProof ^ j * Ring.inverse (j.factorial : valuationSubringInProof_14 w)))
    (valuationSubringInProof_121 : ∀ b, β b - isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy b ∈ IsLocalRing.maximalIdeal (valuationSubringInProof_14 w))
    (valuationSubringAlgebraMap_9 : ∀ c : valuationSubringInProof_14 w, β (algebraMap (valuationSubringInProof_14 w) _ c) = c) (valuationSubringInProof_123 : β (submoduleSubfield_5 (valuationSubringInProof_14 w) x1 y1Impl hx hy N) = 0)
    (hMem_2 : AlgebraMapCondition_19 (O := valuationSubringInProof_14 w) DA) (hDl : DA (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy) = 1)
    (valuationSubringInProof_124 : DA (submoduleSubfield_5 (valuationSubringInProof_14 w) x1 y1Impl hx hy N) = 0)
    (valuationSubringInProof_119 : isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy (submoduleSubfield_5 (valuationSubringInProof_14 w) x1 y1Impl hx hy N) = 0)
    (hOIdentity_3 : AlgebraMapCondition_19 (O := valuationSubringInProof_14 w) d1) (h1x : d1 (submoduleSubfield_22 (valuationSubringInProof_14 w) x1 y1Impl hx hy) = 2 * submoduleSubfield_4 (valuationSubringInProof_14 w) x1 y1Impl hx hy)
    (submoduleSubfield_55 : d1 (submoduleSubfield_4 (valuationSubringInProof_14 w) x1 y1Impl hx hy) = submoduleSubfield_23 (valuationSubringInProof_14 w) x1 y1Impl hx hy (submoduleSubfield_22 (valuationSubringInProof_14 w) x1 y1Impl hx hy))
    (h1l : d1 (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy) = 0) (isUnitInProof_126 : IsUnit (d1 (submoduleSubfield_5 (valuationSubringInProof_14 w) x1 y1Impl hx hy N)))
    (hValuationSubringIdentity_11 : AlgebraMapCondition_19 (O := valuationSubringInProof_14 w) valueEqZero_14) (submoduleSubfieldValuationSubring_2 : valueEqZero_14 (submoduleSubfield_22 (valuationSubringInProof_14 w) x1 y1Impl hx hy) = 0)
    (submoduleSubfieldValuationSubring : valueEqZero_14 (submoduleSubfield_4 (valuationSubringInProof_14 w) x1 y1Impl hx hy) = 1) (isUnitInProof_123 : IsUnit (valueEqZero_14 (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy)))
    (hy2 : IsUnit (2 * submoduleSubfield_4 (valuationSubringInProof_14 w) x1 y1Impl hx hy)) (b : submoduleSubfield (valuationSubringInProof_14 w) x1 y1Impl hx hy) :
    β b - ∑ j ∈ Finset.range k, isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy ((⇑DA)^[j] b) * evalAtomInProof ^ j *
      Ring.inverse (j.factorial : valuationSubringInProof_14 w) ∈ Ideal.span {evalAtomInProof ^ k} := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hbase : ∀ b, (Ideal.Quotient.mk (Ideal.span {evalAtomInProof ^ (k' + 1)})).comp β b - ψ b ∈ (idealValuationSubring_4 w 1).map (Ideal.Quotient.mk (Ideal.span {evalAtomInProof ^ (k' + 1)})) := by
    intro b
    rw [RingHom.comp_apply, hψ, ← map_sub]
    apply Ideal.mem_map_of_mem
    apply aMembership_52
    rw [Finset.sum_range_succ']
    have hs : ∑ j ∈ Finset.range k', isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy ((⇑DA)^[j + 1] b) * evalAtomInProof ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : valuationSubringInProof_14 w) ∈ IsLocalRing.maximalIdeal (valuationSubringInProof_14 w) :=
      Ideal.sum_mem _ fun j _ => by
        rw [pow_succ]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ htm))
    have e : β b - (∑ j ∈ Finset.range k', isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy ((⇑DA)^[j + 1] b) * evalAtomInProof ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : valuationSubringInProof_14 w) + isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy ((⇑DA)^[0] b) * evalAtomInProof ^ 0 *
        Ring.inverse ((0 : ℕ).factorial : valuationSubringInProof_14 w)) = (β b - isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy b) -
        ∑ j ∈ Finset.range k', isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy ((⇑DA)^[j + 1] b) * evalAtomInProof ^ (j + 1) *
        Ring.inverse ((j + 1).factorial : valuationSubringInProof_14 w) := by
      simp; ring
    rw [e]; exact Ideal.sub_mem _ (valuationSubringInProof_121 b) hs
  have hallImpl : ∀ i, 1 ≤ i → ∀ b, (Ideal.Quotient.mk (Ideal.span {evalAtomInProof ^ (k' + 1)})).comp β b - ψ b ∈
      (idealValuationSubring_4 w i).map (Ideal.Quotient.mk (Ideal.span {evalAtomInProof ^ (k' + 1)})) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hbase
    | succ i hi ih =>
      refine polynomialIdentity_2 ((Ideal.Quotient.mk (Ideal.span {evalAtomInProof ^ (k' + 1)})).comp β) ψ _ _ ?_ ih ?_ d1 valueEqZero_14 hOIdentity_3 hValuationSubringIdentity_11 h1x submoduleSubfield_55 submoduleSubfieldValuationSubring_2 submoduleSubfieldValuationSubring
        hy2 (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy) (submoduleSubfield_5 (valuationSubringInProof_14 w) x1 y1Impl hx hy N) ?_ h1l isUnitInProof_123 ?_ isUnitInProof_126
      · intro a c ha hc
        obtain ⟨a', ha', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 ha
        obtain ⟨c', hc', rfl⟩ :=
          (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hc
        rw [← map_mul]; exact Ideal.mem_map_of_mem _ (mulMemAdd_25 w hi ha' hc')
      · intro c
        rw [RingHom.comp_apply, valuationSubringAlgebraMap_9, hψ, rangeIdentity_231 _ _ _ _ _ (hMem_2 c), algebraMapEqC_8]
      · rw [RingHom.comp_apply, hψ]
        refine Ideal.Quotient.eq.2 ?_
        rcases k' with _ | k''
        · simp only [zero_add, Finset.sum_range_one, Function.iterate_zero, id, pow_zero,
            Nat.factorial_zero, Nat.cast_one, Ring.inverse_one, mul_one, ← hOMembership_3]
          exact Ideal.subset_span (by simp)
        · rw [rangeEqAdd_32 _ _ _ _ _ hDl, show β (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy) - (isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy) + evalAtomInProof) = 0 by rw [hOMembership_3]; ring]
          exact Ideal.zero_mem _
      · rw [RingHom.comp_apply, hψ, valuationSubringInProof_123, rangeIdentity_231 _ _ _ _ _ valuationSubringInProof_124, valuationSubringInProof_119]
  obtain ⟨n, hn1, hn⟩ := oneLeIdeal_2 w evalAtomInProof ht0Impl (k' + 1)
  obtain ⟨a, ha, hae⟩ :=
    (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hallImpl n hn1 b)
  have h0 : (Ideal.Quotient.mk (Ideal.span {evalAtomInProof ^ (k' + 1)})) (β b) - ψ b = 0 := by
    rw [← RingHom.comp_apply (Ideal.Quotient.mk (Ideal.span {evalAtomInProof ^ (k' + 1)})) β, ← hae]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hn a ha)
  rw [hψ, ← map_sub] at h0
  exact Ideal.Quotient.eq_zero_iff_mem.1 h0

end CoreCondition

end

end IsogenyEstimates.L.IsUnitRingInverseCoeIooTheory

namespace IsogenyEstimates.L

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.L.IsUnitRingInverseCoeIooTheory NumberField IsDedekindDomain

theorem analyticAtCore (zmultiplesInProof_3 : CharZeroAnalyticAtCondition) (zmultiplesInProof_4 : CharZeroAnalyticAtCondition_2) (zmultiplesInProof_5 : CharZeroAnalyticAtCondition_3) : TendstoFilterCondition := by
  intro F _ _ _ w N k analyticAtInProof x1 y1Impl l' analyticAtToAffine analyticAtToAffine_2 h h' extInProof_19 hordImpl hValuationIdentityIdentity hValuationIdentityIdentity_17 hPowIdentity_11 hwk hWlPos analyticAtInProof_80 padicAlgClAlgebraMap_3
    zmultiplesInProof_9 hdx hdy hNeInProof
  have hle : ∀ n : ℕ, Core.numberFieldHeightOneSpectrum w (n : F) ≤ 1 := fun n =>
    NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n
  have hEquivEqBy : Core.numberFieldHeightOneSpectrum w 2 ≤ 1 := by
    have := hle 2; rwa [Nat.cast_ofNat] at this
  have h2 : Core.numberFieldHeightOneSpectrum w 2 = 1 := coreEqOne_3 w hValuationIdentityIdentity_17 hEquivEqBy (hle N)
  have hN1 : Core.numberFieldHeightOneSpectrum w (N : F) = 1 := coreEqOne_3 w (by rwa [mul_comm] at hValuationIdentityIdentity_17) (hle N) hEquivEqBy
  have hUO : ValuationAnalyticAtCondition (valuationSubringInProof_14 w) analyticAtInProof N := ⟨(valuationSubringIffCore w _).2 hValuationIdentityIdentity_17, (valuationSubringIffCore w _).2 hPowIdentity_11,
    (valuationSubringIffCore w _).2 hWlPos, (valuationSubringIffCore w _).2 analyticAtInProof_80⟩
  obtain ⟨hx, hy, -, -, hy2, -, hxx, hAlgebraMapNeZero, hmul⟩ := zmultiplesInProof_3 F analyticAtInProof x1 y1Impl h N (valuationSubringInProof_14 w) extInProof_19 hordImpl hUO
  obtain ⟨d1, hOIdentity_3, h1x, submoduleSubfield_55, h1l, -, valuationSubringInProof_119, -, isUnitInProof_126⟩ :=
    zmultiplesInProof_4 F analyticAtInProof x1 y1Impl h N (valuationSubringInProof_14 w) extInProof_19 hordImpl hUO hx hy
  obtain ⟨⟨DA, hMem_2, hDl, valuationSubringInProof_124⟩, hΦ⟩ := zmultiplesInProof_5 F analyticAtInProof x1 y1Impl h N (valuationSubringInProof_14 w) extInProof_19 hordImpl hUO hx hy
  obtain ⟨-, -, -, -, -, hcoefImpl⟩ := hΦ DA hMem_2 hDl valuationSubringInProof_124
  have hc : ∀ (i : Fin 5) (j : ℕ),
      ((isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy ((⇑DA)^[j] (submoduleSubfield_30 (valuationSubringInProof_14 w) x1 y1Impl hx hy N i)) : valuationSubringInProof_14 w) : F) =
        MvPolynomial.aeval (elimGt analyticAtInProof (AddSubgroup.zmultiples (Point.some x1 y1Impl h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) := by
    intro i j
    have e := congrArg (PowerSeries.coeff j) (hcoefImpl i)
    simp only [IsogenyEstimates.G.powerSeries_11, PowerSeries.coeff_mk, RingHom.comp_apply] at e
    exact smul_right_injective F (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j))) e
  have hSubEqValuation : analyticAtToAffine - x1 ∈ valuationSubringInProof_14 w := le_of_lt ((coreIffValuation_5 w _).1 hdx)
  have hValuationSubringEqLeOfLt : analyticAtToAffine_2 - y1Impl ∈ valuationSubringInProof_14 w := le_of_lt ((coreIffValuation_5 w _).1 hdy)
  have hx' : analyticAtToAffine ∈ valuationSubringInProof_14 w := by simpa using (valuationSubringInProof_14 w).add_mem _ _ hx hSubEqValuation
  have hy' : analyticAtToAffine_2 ∈ valuationSubringInProof_14 w := by simpa using (valuationSubringInProof_14 w).add_mem _ _ hy hValuationSubringEqLeOfLt
  have hmxImpl : (⟨analyticAtToAffine, hx'⟩ : valuationSubringInProof_14 w) - ⟨x1, hx⟩ ∈ IsLocalRing.maximalIdeal (valuationSubringInProof_14 w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((coreIffValuation_5 w _).1 hdx)
  have subringIdentity_57 : (⟨analyticAtToAffine_2, hy'⟩ : valuationSubringInProof_14 w) - ⟨y1Impl, hy⟩ ∈ IsLocalRing.maximalIdeal (valuationSubringInProof_14 w) :=
    (Valuation.mem_maximalIdeal_iff (v := w.valuation F)).2 ((coreIffValuation_5 w _).1 hdy)
  have hres : (IsLocalRing.residue (valuationSubringInProof_14 w)).comp (mvPolynomialInProof_124 (valuationSubringInProof_14 w) analyticAtToAffine analyticAtToAffine_2 hx' hy') =
      (IsLocalRing.residue (valuationSubringInProof_14 w)).comp (mvPolynomialInProof_124 (valuationSubringInProof_14 w) x1 y1Impl hx hy) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp [mvPolynomialInProof_124]) (fun i => ?_)
    fin_cases i
    · simp only [RingHom.comp_apply, mvPolynomialInProof_124, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 hmxImpl
    · simp only [RingHom.comp_apply, mvPolynomialInProof_124, MvPolynomial.eval_X]
      exact Ideal.Quotient.eq.2 subringIdentity_57
  obtain ⟨β, hβ⟩ : ∃ β : submoduleSubfield (valuationSubringInProof_14 w) x1 y1Impl hx hy →+* valuationSubringInProof_14 w,
      ∀ p, β (algebraMap _ _ p) = mvPolynomialInProof_124 (valuationSubringInProof_14 w) analyticAtToAffine analyticAtToAffine_2 hx' hy' p :=
    ⟨IsLocalization.lift (M := (idealMvPolynomial_4 (valuationSubringInProof_14 w) x1 y1Impl hx hy).primeCompl)
      (g := mvPolynomialInProof_124 (valuationSubringInProof_14 w) analyticAtToAffine analyticAtToAffine_2 hx' hy') fun u =>
        (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 (by
          exact (RingHom.congr_fun hres u).symm.trans h0)),
     fun p => IsLocalization.lift_eq _ _⟩
  have valuationSubringAlgebraMap_9 : ∀ c : valuationSubringInProof_14 w, β (algebraMap (valuationSubringInProof_14 w) _ c) = c := fun c => by
    rw [algebraMapIdentity_495, hβ]; simp [mvPolynomialInProof_124]
  have hInrIdentity_9 : β (submoduleSubfield_22 (valuationSubringInProof_14 w) x1 y1Impl hx hy) = ⟨analyticAtToAffine, hx'⟩ := by rw [submoduleSubfield_22, hβ]; simp [mvPolynomialInProof_124]
  have houseInProof_10 : β (submoduleSubfield_4 (valuationSubringInProof_14 w) x1 y1Impl hx hy) = ⟨analyticAtToAffine_2, hy'⟩ := by rw [submoduleSubfield_4, hβ]; simp [mvPolynomialInProof_124]
  have valuationSubringInProof_121 : ∀ b, β b - isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy b ∈ IsLocalRing.maximalIdeal (valuationSubringInProof_14 w) := by
    have e : (IsLocalRing.residue (valuationSubringInProof_14 w)).comp β =
        (IsLocalRing.residue (valuationSubringInProof_14 w)).comp (isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy) := by
      refine IsLocalization.ringHom_ext (idealMvPolynomial_4 (valuationSubringInProof_14 w) x1 y1Impl hx hy).primeCompl (RingHom.ext fun p => ?_)
      simp only [RingHom.comp_apply, hβ, algebraMapIdentity_129]
      exact RingHom.congr_fun hres p
    intro b; exact Ideal.Quotient.eq.1 (RingHom.congr_fun e b)
  obtain ⟨α, hα⟩ : ∃ α : submoduleSubfield (valuationSubringInProof_14 w) x1 y1Impl hx hy →+* F, α = (algebraMap (valuationSubringInProof_14 w) F).comp β :=
    ⟨_, rfl⟩
  have hLogEqBy_14 : ∀ b, α b = (β b : F) := fun b => by rw [hα]; rfl
  have hαx : α (submoduleSubfield_22 (valuationSubringInProof_14 w) x1 y1Impl hx hy) = analyticAtToAffine := by rw [hLogEqBy_14, hInrIdentity_9]
  have houseInProof_11 : α (submoduleSubfield_4 (valuationSubringInProof_14 w) x1 y1Impl hx hy) = analyticAtToAffine_2 := by rw [hLogEqBy_14, houseInProof_10]
  have hxx' : analyticAtToAffine * (analyticAtToAffine - 1) ≠ 0 := by
    have := (hxx.map α).ne_zero
    rwa [map_mul, map_sub, map_one, hαx] at this
  have hElimInrGtAdd : α (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy) = l' := by
    have e : α (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy) = analyticAtToAffine - analyticAtToAffine_2 ^ 2 * (analyticAtToAffine * (analyticAtToAffine - 1))⁻¹ := by
      rw [submoduleSubfield_3, map_sub, map_mul, map_pow, inverseIdentity_2 α hxx, map_mul, map_sub, map_one, hαx, houseInProof_11]
    have heq := h'.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [weierstrassCurveSubmodule, arrIdentity] at heq
    have hy2Impl : analyticAtToAffine_2 ^ 2 = analyticAtToAffine * (analyticAtToAffine - 1) * (analyticAtToAffine - l') := by linear_combination heq
    rw [e, hy2Impl, mul_comm (analyticAtToAffine * (analyticAtToAffine - 1)) (analyticAtToAffine - l'), mul_assoc, mul_inv_cancel₀ hxx', mul_one]
    ring
  subst hElimInrGtAdd
  have hSubmoduleSubfieldValuation : ∀ i, 0 < i → i < N → ∃ hi : (weierstrassCurveSubmodule (α (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy))).toAffine.Nonsingular
      (α (submoduleSubfield_24 (valuationSubringInProof_14 w) x1 y1Impl hx hy i).1) (α (submoduleSubfield_24 (valuationSubringInProof_14 w) x1 y1Impl hx hy i).2),
      Point.some _ _ hi = i • Point.some analyticAtToAffine analyticAtToAffine_2 h' := by
    intro i hi0Impl hiN
    obtain ⟨h1, hi, e⟩ := hmul F α i hi0Impl hiN
    exact ⟨hi, by rw [e, affineIdentity h1 h' hαx houseInProof_11]⟩
  have singleInProof_50 : ∀ i, 0 < i → i < N →
      pointSubmodule (i • Point.some analyticAtToAffine analyticAtToAffine_2 h') = α (submoduleSubfield_24 (valuationSubringInProof_14 w) x1 y1Impl hx hy i).1 := by
    intro i hi0Impl hiN; obtain ⟨hi, e⟩ := hSubmoduleSubfieldValuation i hi0Impl hiN; rw [← e]; rfl
  have hSubmoduleSubfieldValuation_2 : ∀ b : submoduleSubfield (valuationSubringInProof_14 w) x1 y1Impl hx hy,
      Core.numberFieldHeightOneSpectrum w (algebraMap (valuationSubringInProof_14 w) F (isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy b)) = 1 → IsUnit b :=
    fun b hb => isUnitInProof_31 b (isUnitInProof_96 w _ hb)
  have hu2 : IsUnit (2 : submoduleSubfield (valuationSubringInProof_14 w) x1 y1Impl hx hy) :=
    hSubmoduleSubfieldValuation_2 _ (by rw [map_ofNat, map_ofNat]; exact h2)
  have hu3 : IsUnit (3 : submoduleSubfield (valuationSubringInProof_14 w) x1 y1Impl hx hy) :=
    hSubmoduleSubfieldValuation_2 _ (by rw [map_ofNat, map_ofNat]; exact hPowIdentity_11)
  have isUnitSubmoduleSubfield : IsUnit (N : submoduleSubfield (valuationSubringInProof_14 w) x1 y1Impl hx hy) :=
    hSubmoduleSubfieldValuation_2 _ (by rw [map_natCast, map_natCast]; exact hN1)
  have hul : IsUnit (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy) :=
    hSubmoduleSubfieldValuation_2 _ (by rw [ValuationSubring.algebraMap_apply, hAlgebraMapNeZero]; exact hWlPos)
  have isUnitSubmoduleSubfield_2 : IsUnit (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy - 1) := hSubmoduleSubfieldValuation_2 _ (by
    rw [map_sub, map_one, map_sub, map_one, ValuationSubring.algebraMap_apply, hAlgebraMapNeZero]
    have e := (NumberField.HeightOneSpectrum.adicAbv F w).map_sub (1 : F) analyticAtInProof
    show NumberField.HeightOneSpectrum.adicAbv F w (analyticAtInProof - 1) = 1
    rw [← e]; exact analyticAtInProof_80)
  have hZmultiples_4 := submoduleSubfieldEqElimGt α N (by omega) hu2 hu3 isUnitSubmoduleSubfield hul isUnitSubmoduleSubfield_2 analyticAtToAffine analyticAtToAffine_2 h' hValuationIdentityIdentity singleInProof_50
  have hSubmoduleSubfieldIdentity_4 : α (submoduleSubfield_5 (valuationSubringInProof_14 w) x1 y1Impl hx hy N) = 0 := by
    obtain ⟨hi, e⟩ := hSubmoduleSubfieldValuation (N - 1) (by omega) (by omega)
    have hneg : (N - 1) • Point.some analyticAtToAffine analyticAtToAffine_2 h' = -Point.some analyticAtToAffine analyticAtToAffine_2 h' := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← succ_nsmul, Nat.sub_add_cancel (by omega), ← hValuationIdentityIdentity, addOrderOf_nsmul_eq_zero]
    rw [hneg, Point.neg_some] at e
    have ex := (Point.some.inj e).1
    rw [submoduleSubfield_5, map_sub, ex, hαx, sub_self]
  have valuationSubringInProof_123 : β (submoduleSubfield_5 (valuationSubringInProof_14 w) x1 y1Impl hx hy N) = 0 := Subtype.ext (by rw [← hLogEqBy_14, hSubmoduleSubfieldIdentity_4]; rfl)
  obtain ⟨evalAtomInProof, hOMembership_3⟩ : ∃ evalAtomInProof : valuationSubringInProof_14 w, evalAtomInProof = β (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy) -
      isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy) := ⟨_, rfl⟩
  have htF : (evalAtomInProof : F) = α (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy) - analyticAtInProof := by rw [hOMembership_3, ← hAlgebraMapNeZero, hLogEqBy_14]; rfl
  have htm : evalAtomInProof ∈ IsLocalRing.maximalIdeal (valuationSubringInProof_14 w) := hOMembership_3 ▸ valuationSubringInProof_121 _
  have ht0Impl : (evalAtomInProof : F) ≠ 0 := by rw [htF]; exact sub_ne_zero.2 hNeInProof
  have hk : IsUnit (k.factorial : valuationSubringInProof_14 w) := isUnitInProof_96 w _ (by
    rw [show ((k.factorial : valuationSubringInProof_14 w) : F) = (k.factorial : F) from
      map_natCast (algebraMap (valuationSubringInProof_14 w) F) _]; exact hwk)
  obtain ⟨ψ, hψ⟩ := IsogenyEstimates.G.idealSpanIdeal (submoduleSubfield (valuationSubringInProof_14 w) x1 y1Impl hx hy) (valuationSubringInProof_14 w) DA (isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy)
    evalAtomInProof k hk
  obtain ⟨valueEqZero_14, hdy, -⟩ := IsogenyEstimates.G.unfoldFormallyEtale ℤ (MvPolynomial (Fin 2) (valuationSubringInProof_14 w)) (submoduleSubfield (valuationSubringInProof_14 w) x1 y1Impl hx hy)
    (idealMvPolynomial_4 (valuationSubringInProof_14 w) x1 y1Impl hx hy).primeCompl ((MvPolynomial.pderiv 1).restrictScalars ℤ)
  have submoduleSubfieldValuationSubring_2 : valueEqZero_14 (submoduleSubfield_22 (valuationSubringInProof_14 w) x1 y1Impl hx hy) = 0 := by rw [submoduleSubfield_22, hdy]; simp
  have submoduleSubfieldValuationSubring : valueEqZero_14 (submoduleSubfield_4 (valuationSubringInProof_14 w) x1 y1Impl hx hy) = 1 := by rw [submoduleSubfield_4, hdy]; simp
  have hValuationSubringIdentity_11 : AlgebraMapCondition_19 (O := valuationSubringInProof_14 w) valueEqZero_14 := fun c => by rw [algebraMapIdentity_495, hdy]; simp
  have isUnitInProof_123 : IsUnit (valueEqZero_14 (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy)) := by
    have hinv : valueEqZero_14 (Ring.inverse (submoduleSubfield_22 (valuationSubringInProof_14 w) x1 y1Impl hx hy * (submoduleSubfield_22 (valuationSubringInProof_14 w) x1 y1Impl hx hy - 1))) = 0 :=
      inverseEqZero valueEqZero_14 hxx (by
        rw [Derivation.leibniz, map_sub, submoduleSubfieldValuationSubring_2, Derivation.map_one_eq_zero]; simp)
    have e : valueEqZero_14 (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy) = -(2 * submoduleSubfield_4 (valuationSubringInProof_14 w) x1 y1Impl hx hy *
        Ring.inverse (submoduleSubfield_22 (valuationSubringInProof_14 w) x1 y1Impl hx hy * (submoduleSubfield_22 (valuationSubringInProof_14 w) x1 y1Impl hx hy - 1))) := by
      rw [submoduleSubfield_3, map_sub, Derivation.leibniz, Derivation.leibniz_pow, hinv, submoduleSubfieldValuationSubring_2, submoduleSubfieldValuationSubring]; simp; ring
    rw [e]; exact (hy2.mul (isUnit_ringInverse.2 hxx)).neg
  have hcong : ∀ b, β b - ∑ j ∈ Finset.range k, isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy ((⇑DA)^[j] b) * evalAtomInProof ^ j *
      Ring.inverse (j.factorial : valuationSubringInProof_14 w) ∈ Ideal.span {evalAtomInProof ^ k} := by
    rcases Nat.eq_zero_or_pos k with hk0Impl | hk1Impl
    · subst hk0Impl; intro b; simp
    exact valuationSubringSubmoduleSubfield w N k hk1Impl β DA d1 valueEqZero_14 evalAtomInProof ht0Impl htm hOMembership_3 ψ hψ valuationSubringInProof_121 valuationSubringAlgebraMap_9 valuationSubringInProof_123 hMem_2 hDl valuationSubringInProof_124 valuationSubringInProof_119
      hOIdentity_3 h1x submoduleSubfield_55 h1l (isUnitInProof_31 _ isUnitInProof_126) hValuationSubringIdentity_11 submoduleSubfieldValuationSubring_2 submoduleSubfieldValuationSubring isUnitInProof_123 hy2
  have hElimGtIdentity_3 : ∀ i, elimGt analyticAtInProof (AddSubgroup.zmultiples (Point.some x1 y1Impl h)) i =
      ((isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy (submoduleSubfield_30 (valuationSubringInProof_14 w) x1 y1Impl hx hy N i) : valuationSubringInProof_14 w) : F) := by
    intro i; have e := hc i 0
    simp only [Function.iterate_zero, id, MvPolynomial.aeval_X] at e; exact e.symm
  have hElimGtIdentity_4 : ∀ i, elimGt (α (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some analyticAtToAffine analyticAtToAffine_2 h')) i =
      ((β (submoduleSubfield_30 (valuationSubringInProof_14 w) x1 y1Impl hx hy N i) : valuationSubringInProof_14 w) : F) := fun i => by rw [← hZmultiples_4, hLogEqBy_14]
  have hq0Impl : elimGt (α (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some analyticAtToAffine analyticAtToAffine_2 h')) 0 -
      elimGt analyticAtInProof (AddSubgroup.zmultiples (Point.some x1 y1Impl h)) 0 = (evalAtomInProof : F) := by
    rw [htF]; simp [elimGt]
  unfold Core.TaylorExpansionImpl
  refine ⟨fun i => ?_, fun i => ?_, ?_, fun i _ => ?_⟩
  · rw [hElimGtIdentity_3]; exact (isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy _).2
  · rw [hElimGtIdentity_4]; exact (β _).2
  · rw [hq0Impl]
    exact (coreIffValuation_5 w _).2 ((Valuation.mem_maximalIdeal_iff (v := w.valuation F)).1 htm)
  · rw [hq0Impl]
    obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.1 (hcong (submoduleSubfield_30 (valuationSubringInProof_14 w) x1 y1Impl hx hy N i))
    have hMvPolynomialEval : algebraMap (valuationSubringInProof_14 w) F (∑ j ∈ Finset.range k, isLocalizationLift (valuationSubringInProof_14 w) x1 y1Impl hx hy
        ((⇑DA)^[j] (submoduleSubfield_30 (valuationSubringInProof_14 w) x1 y1Impl hx hy N i)) * evalAtomInProof ^ j * Ring.inverse (j.factorial : valuationSubringInProof_14 w)) =
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (elimGt analyticAtInProof (AddSubgroup.zmultiples (Point.some x1 y1Impl h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (evalAtomInProof : F) ^ j / (j.factorial : F) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, map_mul, map_pow,
        inverseIdentity_2 _ (IsogenyEstimates.G.MaxSynthPendingDepthMapTheory.isUnitFactorial_5 hk (by simp at hj; omega)), map_natCast,
        div_eq_mul_inv, ValuationSubring.algebraMap_apply, ValuationSubring.algebraMap_apply, hc i j]
    have e : elimGt (α (submoduleSubfield_3 (valuationSubringInProof_14 w) x1 y1Impl hx hy)) (AddSubgroup.zmultiples (Point.some analyticAtToAffine analyticAtToAffine_2 h')) i -
        ∑ j ∈ Finset.range k, MvPolynomial.aeval (elimGt analyticAtInProof (AddSubgroup.zmultiples (Point.some x1 y1Impl h)))
          ((⇑(D ℤ))^[j] (MvPolynomial.X i)) * (evalAtomInProof : F) ^ j / (j.factorial : F) =
        (c : F) * (evalAtomInProof : F) ^ k := by
      rw [hElimGtIdentity_4, ← hMvPolynomialEval]
      have := congrArg (algebraMap (valuationSubringInProof_14 w) F) hc'
      rw [map_mul, map_pow, map_sub] at this
      simp only [ValuationSubring.algebraMap_apply] at this ⊢
      rw [← this]
    rw [e]
    simp only [Core.numberFieldHeightOneSpectrum, map_mul, map_pow]
    have hk1Impl : NumberField.HeightOneSpectrum.adicAbv F w (k.factorial : F) = 1 := hwk
    have hc1 : NumberField.HeightOneSpectrum.adicAbv F w (c : F) ≤ 1 := (coreIffValuation_3 w _).2 c.2
    rw [hk1Impl, one_mul]
    exact mul_le_of_le_one_left (pow_nonneg (AbsoluteValue.nonneg _ _) _) hc1

theorem zmultiplesInProof : IsogenyEstimates.L.TendstoFilterCondition := analyticAtCore maxSynthPendingDepthInProof_8 maxSynthPendingDepthInProof_4 zmultiplesInProof_2

end IsogenyEstimates.L
