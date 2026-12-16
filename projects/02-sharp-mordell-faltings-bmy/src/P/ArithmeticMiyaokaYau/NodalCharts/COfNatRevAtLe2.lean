import P.ArithmeticMiyaokaYau.NodalCharts.ReverseCondition

noncomputable section

namespace Arithmetic.Parshin.ToLinearMapSmulEqZModAddRightData

open SmoothCurve AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace valuationSubringIsUnit

local notation "𝐗" => Polynomial.X

theorem idealSpan_28 : (Ideal.span {(5 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_iff_natAbs_prime.mpr (by norm_num))

theorem idealNeBot : Ideal.span {(5 : ℤ)} ≠ ⊥ := by
  simp

def isDedekindDomainHeightOneSpectrum : IsDedekindDomain.HeightOneSpectrum ℤ :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime (Ideal.prime_of_isPrime idealNeBot idealSpan_28)

def valuationSubringInProof_15 : ValuationSubring ℚ := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime ℚ isDedekindDomainHeightOneSpectrum

theorem asIdealEqIdeal_4 : isDedekindDomainHeightOneSpectrum.asIdeal = Ideal.span {(5 : ℤ)} :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime_asIdeal _

instance instIsLocalizationAtPrime : IsLocalization.AtPrime valuationSubringInProof_15 isDedekindDomainHeightOneSpectrum.asIdeal := by
  open IsDedekindDomain.HeightOneSpectrum in
  exact instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
    (K := ℚ) isDedekindDomainHeightOneSpectrum

instance isDiscreteValuationRingInProof : IsDiscreteValuationRing valuationSubringInProof_15 :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (asIdealEqIdeal_4 ▸ idealNeBot) valuationSubringInProof_15

theorem isUnitAlgebraMap (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : IsUnit (algebraMap ℤ valuationSubringInProof_15 n) :=
  (IsLocalization.AtPrime.isUnit_to_map_iff valuationSubringInProof_15 isDedekindDomainHeightOneSpectrum.asIdeal n).mpr
    (by simpa [Ideal.primeCompl, asIdealEqIdeal_4, Ideal.mem_span_singleton] using h)

theorem notIsUnitValuationSubring : ¬ IsUnit (5 : valuationSubringInProof_15) := by
  have := (IsLocalization.AtPrime.isUnit_to_map_iff valuationSubringInProof_15 isDedekindDomainHeightOneSpectrum.asIdeal 5).not.mpr
    (by simp [Ideal.primeCompl, asIdealEqIdeal_4])
  simpa using this

theorem comapAtTop : valuationSubringInProof_15 ≠ ⊤ := by
  intro h
  apply notIsUnitValuationSubring
  have hm : ((5 : ℚ))⁻¹ ∈ valuationSubringInProof_15 := h ▸ ValuationSubring.mem_top _
  have h5 : ((5 : valuationSubringInProof_15) : ℚ) = 5 := map_ofNat valuationSubringInProof_15.subtype 5
  refine ⟨⟨5, ⟨_, hm⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [h5]

theorem isUnitInProof_5 : IsUnit (2 : valuationSubringInProof_15) := by
  simpa using isUnitAlgebraMap 2 (by norm_num)

theorem isUnitValuationSubring_2 : IsUnit (46128 : valuationSubringInProof_15) := by
  simpa using isUnitAlgebraMap 46128 (by norm_num)

def A : valuationSubringInProof_15[X] := 𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5

def B : valuationSubringInProof_15[X] := 5 * 𝐗 ^ 8 - 𝐗 ^ 6 - 5 * 𝐗 ^ 2 + 1

theorem derivativeEqPow_5 (R : Type) [CommRing R] :
    derivative (𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5 : R[X]) = 8 * 𝐗 ^ 7 - 30 * 𝐗 ^ 5 - 2 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivativeEqPow_4 (R : Type) [CommRing R] :
    derivative (5 * 𝐗 ^ 8 - 𝐗 ^ 6 - 5 * 𝐗 ^ 2 + 1 : R[X]) = 40 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 10 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat,
    derivative_one]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivativeEqPow_2 : derivative A = 8 * 𝐗 ^ 7 - 30 * 𝐗 ^ 5 - 2 * 𝐗 := derivativeEqPow_5 _

theorem derivativeEqPow_3 : derivative B = 40 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 10 * 𝐗 := derivativeEqPow_4 _

theorem natDegreeIdentity_2 : A.natDegree = 8 := by
  simp only [A]
  compute_degree!

theorem monicInProof_8 : A.Monic := by
  simp only [A]
  monicity!

theorem reverseEqB : A.reverse = B := by
  rw [Polynomial.reverse, natDegreeIdentity_2, A, B]
  simp only [← C_ofNat, reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial,
    reflect_C]
  rw [revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  simp
  ring

theorem derivativeEqMul_2 : (-1016 * 𝐗 ^ 5 + 1210 * 𝐗 ^ 3 + 9150 * 𝐗) * A +
    (127 * 𝐗 ^ 6 - 310 * 𝐗 ^ 4 - 1550 * 𝐗 ^ 2 - 189) * derivative A = 46128 * 𝐗 := by
  rw [derivativeEqPow_2, A]
  ring

theorem derivativeIdentity_27 : (-189000 * 𝐗 ^ 6 - 21850 * 𝐗 ^ 4 - 4990 * 𝐗 ^ 2 + 46128) * B +
    (23625 * 𝐗 ^ 7 + 1550 * 𝐗 ^ 5 + 310 * 𝐗 ^ 3 - 23563 * 𝐗) * derivative B = 46128 := by
  rw [derivativeEqPow_3, B]
  ring

theorem isCoprimeInProof_5 {R : Type*} [CommRing R] {f g u v w : R} (hw : IsUnit w)
    (h : u * f + v * g = w) : IsCoprime f g := by
  obtain ⟨w', hw'⟩ := hw.exists_left_inv
  exact ⟨w' * u, w' * v, by rw [← hw', ← h]; ring⟩

theorem isUnitValuationSubring : IsUnit (46128 : valuationSubringInProof_15[X]) := by
  rw [← C_ofNat]
  exact isUnit_C.mpr isUnitValuationSubring_2

theorem isCoprimeDerivative : IsCoprime B (derivative B) := isCoprimeInProof_5 isUnitValuationSubring derivativeIdentity_27

theorem valuationSubringEqPow : A.map valuationSubringInProof_15.subtype = 𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5 := by
  simp [A]

theorem valuationSubringSubtype : (A.map valuationSubringInProof_15.subtype).Separable := by
  rw [Polynomial.Separable, valuationSubringEqPow]
  refine isCoprimeInProof_5 (u := -1512 * 𝐗 ^ 6 + 590 * 𝐗 ^ 4 + 6050 * 𝐗 ^ 2 + 46128)
    (v := 189 * 𝐗 ^ 7 - 310 * 𝐗 ^ 5 - 1550 * 𝐗 ^ 3 - 7939 * 𝐗) (w := 230640)
    (by rw [← C_ofNat]; exact isUnit_C.mpr (by norm_num)) ?_
  rw [derivativeEqPow_5]
  ring

theorem squarefreeInProof (p : valuationSubringInProof_15[X]) (n : ℕ) (hn : IsUnit (p.coeff n))
    (hp : Squarefree (p.map valuationSubringInProof_15.subtype)) : Squarefree p := by
  intro b hb
  have hinj : Function.Injective valuationSubringInProof_15.subtype := Subtype.val_injective
  have h1 : IsUnit (b.map valuationSubringInProof_15.subtype) := by
    apply hp
    simpa [Polynomial.map_mul] using Polynomial.map_dvd valuationSubringInProof_15.subtype hb
  have h2 : b.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hinj]
    exact natDegree_eq_zero_of_isUnit h1
  rw [eq_C_of_natDegree_eq_zero h2] at hb ⊢
  rw [← C_mul, C_dvd_iff_dvd_coeff] at hb
  exact isUnit_C.mpr (isUnit_of_mul_isUnit_left (isUnit_of_dvd_unit (hb n) hn))

theorem coeffEqOne_3 : A.coeff 8 = 1 := by
  have := monicInProof_8
  rw [Monic, leadingCoeff, natDegreeIdentity_2] at this
  exact this

theorem coeffEqOne_4 : B.coeff 0 = 1 := by
  rw [← reverseEqB, coeff_zero_reverse]
  exact monicInProof_8

theorem coeffIdentity_65 : A.coeff 0 = 5 := by
  simp [A, coeff_X_pow]

theorem coeffEqZero_15 : A.coeff 1 = 0 := by
  simp [A, coeff_X_pow]

theorem idealMembership_3 : (𝐗 : valuationSubringInProof_15[X]) ∈ Ideal.span {A, derivative A} := by
  obtain ⟨w, hw⟩ := isUnitValuationSubring.exists_left_inv
  rw [Ideal.mem_span_pair]
  refine ⟨w * (-1016 * 𝐗 ^ 5 + 1210 * 𝐗 ^ 3 + 9150 * 𝐗),
    w * (127 * 𝐗 ^ 6 - 310 * 𝐗 ^ 4 - 1550 * 𝐗 ^ 2 - 189), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, derivativeEqMul_2, ← mul_assoc, hw, one_mul]

theorem formallyUnramifiedLocalization : Algebra.FormallyUnramified valuationSubringInProof_15 (valuationSubringInProof_15[X] ⧸ Ideal.span {A, derivative A}) := by
  refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId valuationSubringInProof_15 _) ?_
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨p.coeff 0, ?_⟩
  rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Ideal.Quotient.eq]
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr (show (C (p.coeff 0) - p).coeff 0 = 0 by simp)
  rw [hr]
  exact Ideal.mul_mem_right _ _ idealMembership_3

theorem aevalIdentity_13 (k : Type) [Field k] [Algebra valuationSubringInProof_15 k] (c : k) (ha : aeval c A = 0)
    (hd : aeval c (derivative A) = 0) : c = 0 := by
  have h := congrArg (aeval c) derivativeEqMul_2
  simp only [map_add, map_mul, ha, hd, mul_zero, add_zero, aeval_X] at h
  have hu : IsUnit (aeval c (46128 : valuationSubringInProof_15[X])) := isUnitValuationSubring.map _
  exact (hu.mul_right_eq_zero).mp h.symm

end valuationSubringIsUnit

theorem valuationSubringIsUnit : IntegralConditionCondition_3 := by
  refine ⟨valuationSubringIsUnit.valuationSubringInProof_15, inferInstance, valuationSubringIsUnit.A, valuationSubringIsUnit.comapAtTop, valuationSubringIsUnit.isUnitInProof_5, valuationSubringIsUnit.monicInProof_8,
    valuationSubringIsUnit.natDegreeIdentity_2, valuationSubringIsUnit.valuationSubringSubtype.squarefree,
    valuationSubringIsUnit.squarefreeInProof _ 8 (by rw [valuationSubringIsUnit.coeffEqOne_3]; exact isUnit_one)
      valuationSubringIsUnit.valuationSubringSubtype.squarefree, ?_, valuationSubringIsUnit.formallyUnramifiedLocalization, ?_, valuationSubringIsUnit.aevalIdentity_13, ?_, ?_⟩
  · rw [valuationSubringIsUnit.reverseEqB]
    exact (Polynomial.Separable.squarefree valuationSubringIsUnit.isCoprimeDerivative)
  · rw [valuationSubringIsUnit.reverseEqB]
    exact valuationSubringIsUnit.isCoprimeDerivative
  · rw [valuationSubringIsUnit.coeffIdentity_65]
    exact valuationSubringIsUnit.notIsUnitValuationSubring
  · rw [valuationSubringIsUnit.coeffEqZero_15]
    exact not_isUnit_zero

end Arithmetic.Parshin.ToLinearMapSmulEqZModAddRightData
