import P.NumberFieldHouses.IntegralPointsAllDegrees.AllDegreesFormRange
import P.NumberFieldHouses.EffectiveCurveHeights.AlgebraMapArithmetic
import P.NumberFieldHouses.EffectiveCurveHeights.LogLePow
import P.NumberFieldHouses.EffectiveCurveHeights.Arithmetic3
import P.NumberFieldHouses.EffectiveCurveHeights.NormIdentityMvPolynomial

namespace Arithmetic.AllDegreesForm
open NumberField Polynomial ArithmeticProofFramework Arithmetic.D modularFormCard
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

private theorem isHomogeneousInProof_73 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial (Fin 2) R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

private theorem subringSubfieldEqMvPolynomial {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    subringSubfield σ G = G.map (MvPolynomial.map (isReducedIdeal.comp σ)) := by
  rw [subringSubfield, Polynomial.map_map]
  congr 1
  ext <;> simp

private theorem polynomialLeA {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : MvPolynomialMonicMonicWittVectorData a N G) (i : ℕ) : ((derivative G).coeff i).totalDegree ≤ a * N := by
  rw [Polynomial.coeff_derivative]
  have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
  rw [hc]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact hG.coeffLeNatDegree_2 (i + 1)

private theorem addLeFactorial_9 {a N e D : ℕ} (he : N * (a * N - 1) = e) (hD : N * (a * (N - 1)) = D) {Λ Q L l x₁ x₂ : ℝ}
    (hΛ : 0 ≤ Λ) (hQ : Q = (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ))
    (hL : L = 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)) (hl : l = N * (N + 2) * (Q + L))
    (hAddBound_38 : x₁ ≤ (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) * (l + Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1)))
    (naturalInProof_80 : x₂ ≤ (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (l + Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1))) :
    x₁ + x₂ ≤ (factorialInProof_8 a N : ℝ) * (1 + Λ) := by
  have hL0Impl : 0 ≤ L := by rw [hL]; positivity
  have hAlgebraMapNeZero : 0 ≤ l := by rw [hl, hQ]; positivity
  set X : ℕ := a + N + 2 with hX
  set Y : ℝ := (X : ℝ) with hY
  set W : ℝ := 1 + Λ with hW
  have hW1Impl : 1 ≤ W := by linarith
  have hOneIdentity_12 : (2 : ℝ) ≤ Y := by rw [hY]; exact_mod_cast (show 2 ≤ X by omega)
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Y := by linarith
  have hN1 : N + 1 ≤ X := by omega
  have hN2 : N + 2 ≤ X := by omega
  have haN : a * N + 1 ≤ X ^ 2 := by nlinarith
  have hQLeX : (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ X ^ 6 := by
    calc (N + 1) * (N + 2) * (a * N + 1) ^ 2 ≤ X * X * (X ^ 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hN1 hN2) (Nat.pow_le_pow_left haN 2)
      _ = X ^ 6 := by ring
  have hNX : N * (N + 2) ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) hN2
  have hcXImpl : a * N + N + a + 4 ≤ X ^ 2 := by nlinarith
  have hLeNatDegreeOfMemSuppIdentity : e + D ≤ 2 * X ^ 3 := by
    rw [← he, ← hD]
    calc N * (a * N - 1) + N * (a * (N - 1)) ≤ X * (X * X) + X * (X * X) :=
          add_le_add (Nat.mul_le_mul (by omega) ((Nat.sub_le _ _).trans (Nat.mul_le_mul (by omega) (by omega))))
            (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
      _ = 2 * X ^ 3 := by ring
  have hMulIdentity_19 : Q ≤ Y ^ 6 := by rw [hQ, hY]; exact_mod_cast hQLeX
  have hNLePow_3 : (N : ℝ) * (N + 2) ≤ Y ^ 2 := by rw [hY]; exact_mod_cast hNX
  have hcY : ((a * N + N + a + 4 : ℕ) : ℝ) ≤ Y ^ 2 := by rw [hY]; exact_mod_cast hcXImpl
  have hsY : ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) ≤ 4 * Y ^ 3 := by
    have : ((e + D : ℕ) : ℝ) ≤ 2 * Y ^ 3 := by rw [hY]; exact_mod_cast hLeNatDegreeOfMemSuppIdentity
    linarith
  have hLamIdentity_3 : 1 ≤ Y ^ 3 := one_le_pow₀ hHahnSeriesIdentity
  have hPowEqOneLePow_61 : 1 ≤ Y ^ 6 := one_le_pow₀ hHahnSeriesIdentity
  have hPowEqPowLePowRight_164 : Y ^ 2 ≤ Y ^ 6 := pow_le_pow_right₀ hHahnSeriesIdentity (by norm_num)
  have hPowEqLeTrans_19 : (4 : ℝ) ≤ Y ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hOneIdentity_12 5)
  have hPowEqPowLePowLeft_16 : 4 * Y ^ 3 ≤ Y ^ 8 := by
    calc 4 * Y ^ 3 ≤ Y ^ 5 * Y ^ 3 := mul_le_mul_of_nonneg_right hPowEqLeTrans_19 (by positivity)
      _ = Y ^ 8 := by ring
  set u : ℝ := Y ^ 8 * W with hu
  have hu0 : 0 ≤ u := by positivity
  have hPowEqLeMulOfOneLeRight_10 : Y ^ 8 ≤ u := le_mul_of_one_le_right (by positivity) hW1Impl
  have hAevalGtElim : 0 ≤ Q := by rw [hQ]; positivity
  have hlu : l ≤ 3 * u := by
    have hMulLeMulOfNonnegRightIdentity_37 := mul_le_mul_of_nonneg_right hPowEqOneLePow_61 hΛ
    have hLogLeJ : Q + L ≤ 3 * Y ^ 6 * W := by rw [hL, hW]; nlinarith
    calc l = N * (N + 2) * (Q + L) := hl
      _ ≤ Y ^ 2 * (3 * Y ^ 6 * W) := mul_le_mul hNLePow_3 hLogLeJ (add_nonneg hAevalGtElim hL0Impl) (by positivity)
      _ = 3 * u := by rw [hu]; ring
  have hs0 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
  have logInProof_152 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤ u :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hLogEqLogLeLog_19 : 0 ≤ Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLogIdentity_3 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ u := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
    push_cast at h ⊢
    linarith
  have hLogEqLogNonneg_9 : 0 ≤ Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) := Real.log_nonneg (by norm_num)
  have h1 : x₁ ≤ 4 * Y ^ 3 * (4 * u) :=
    hAddBound_38.trans (mul_le_mul hsY (by linarith) (add_nonneg hAlgebraMapNeZero hLogEqLogLeLog_19) (by positivity))
  have h2 : x₂ ≤ 2 * (4 * u) :=
    naturalInProof_80.trans (mul_le_mul (by norm_num) (by linarith) (add_nonneg hAlgebraMapNeZero hLogEqLogNonneg_9) (by norm_num))
  have hPowEqLeTrans_61 : (24 : ℝ) ≤ Y ^ 13 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hOneIdentity_12 13)
  have hPowEqMulLeMulOfNonnegRight_8 : 16 * Y ^ 3 + 8 ≤ Y ^ 16 := by
    calc 16 * Y ^ 3 + 8 ≤ 24 * Y ^ 3 := by linarith
      _ ≤ Y ^ 13 * Y ^ 3 := mul_le_mul_of_nonneg_right hPowEqLeTrans_61 (by positivity)
      _ = Y ^ 16 := by ring
  have hc : (factorialInProof_8 a N : ℝ) = Y ^ 24 := by
    rw [hY, hX]
    unfold factorialInProof_8
    exact Nat.cast_pow _ _
  calc x₁ + x₂ ≤ 4 * Y ^ 3 * (4 * u) + 2 * (4 * u) := add_le_add h1 h2
    _ = (16 * Y ^ 3 + 8) * u := by ring
    _ ≤ Y ^ 16 * u := mul_le_mul_of_nonneg_right hPowEqMulLeMulOfNonnegRight_8 hu0
    _ = (factorialInProof_8 a N : ℝ) * W := by
      rw [hc, hu]
      ring

theorem factorialInProof_151 : LamFinrankBoundCondition factorialInProof_8 := by
  intro a N F _ _ matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 Λ hI
  classical
  have hΛ : 0 ≤ Λ := hI.nonneg
  have hSubMemIdeal : MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod := hI.form
  have rangeConst : ∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ := hI.size
  have h01Impl := hI.lead
  have hstrictPullback := hI.data
  have hValueEqZero_28 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ := hI.small.1
  have hSumIdentity_3 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ := hI.small.2.1
  have hclImpl : ∀ m, Real.log (max 1 (house ((mvPolynomialInProof_1024.coeff m : 𝓞 F) : F))) ≤ Λ := hI.small.2.2
  have hInjectiveEqIsFractionRing : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  have hQExpansionEqPowerSeries : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod)) =
      finrankBound (matrixSubmoduleZMod.map (MvPolynomial.map f)) (derivative (matrixSubmoduleZMod.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [normIdentityMvPolynomial (𝓞 F) K f matrixSubmoduleZMod (derivative matrixSubmoduleZMod) hSubMemIdeal.monic, Polynomial.derivative_map]
    rfl
  have hMvPolynomialIdentity_54 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (mvPolynomialInProof_112 matrixSubmoduleZMod (mvPolynomialInProof_540 matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024)) =
      finrankBound (matrixSubmoduleZMod.map (MvPolynomial.map f)) (mvPolynomialLam (matrixSubmoduleZMod.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f mvPolynomialInProof_1024)) := by
    intro K _ f
    rw [normIdentityMvPolynomial (𝓞 F) K f matrixSubmoduleZMod _ hSubMemIdeal.monic, mvPolynomialIdentity_263]
    rfl
  have hAlgebraMapIdentity_24 := hQExpansionEqPowerSeries F (algebraMap (𝓞 F) F)
  have hAlgebraMapIdentity_53 := hMvPolynomialIdentity_54 F (algebraMap (𝓞 F) F)
  have hHstrictPullbackIdentity_2 := finrankBoundDerivative hstrictPullback.form
  have hHstrictPullbackIdentity := finrankBoundLam hstrictPullback.form hstrictPullback.a1 hstrictPullback.hlam (α₁ : F) (β₁ : F)
  rw [hD] at hHstrictPullbackIdentity_2
  rw [he] at hHstrictPullbackIdentity
  have hDerivativeEqIsHomogeneous : (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod)).IsHomogeneous D :=
    isHomogeneousInProof_73 hInjectiveEqIsFractionRing (by rw [hAlgebraMapIdentity_24]; exact hHstrictPullbackIdentity_2)
  have hMvPolynomialIdentity_79 : (mvPolynomialInProof_112 matrixSubmoduleZMod (mvPolynomialInProof_540 matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024)).IsHomogeneous e :=
    isHomogeneousInProof_73 hInjectiveEqIsFractionRing (by rw [hAlgebraMapIdentity_53]; exact hHstrictPullbackIdentity)
  have hIsHomogeneousIdentity_4 : mvPolynomialInProof_1024.IsHomogeneous (a - 1) := isHomogeneousInProof_73 hInjectiveEqIsFractionRing hstrictPullback.hlam
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ) with hL
  have hL0Impl : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have hLogIdentity_119 : ∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ L := fun i m => by
    have := rangeConst i m
    linarith
  have hDerivativeIdentity_10 := logLePow_43 (H := derivative matrixSubmoduleZMod) hL0Impl hSubMemIdeal
    ((Polynomial.natDegree_derivative_le matrixSubmoduleZMod).trans (by rw [hSubMemIdeal.deg]; omega))
    (polynomialLeA hSubMemIdeal) hLogIdentity_119
    (fun i m => by have := logLeAdd_13 hSubMemIdeal hΛ rangeConst i m; linarith)
  have hMapMulDistinct := logLePow_43 (H := mvPolynomialInProof_540 matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024) hL0Impl hSubMemIdeal
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => mvPolynomialEqZero_25 hSubMemIdeal hi.le)
    (fun i => (mvPolynomialLam_2 hSubMemIdeal hstrictPullback.a1 hIsHomogeneousIdentity_4 α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    hLogIdentity_119 (fun i m => by have := logLeAdd_14 hSubMemIdeal hstrictPullback.a1 hIsHomogeneousIdentity_4 hΛ rangeConst hValueEqZero_28 hSumIdentity_3 hclImpl i m; linarith)
  set Q : ℝ := (((N + 1) * (N + 2) * (a * N + 1) ^ 2 : ℕ) : ℝ) with hQ
  set l : ℝ := N * (N + 2) * (Q + L) with hl
  have hAlgebraMapNeZero : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((mvPolynomialPolynomial_5 P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := coeffIdentity_51 hP k
    rw [hm]
    exact hb m
  set A := matrixInProof_245 e D (mvPolynomialPolynomial_5 (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod))) (mvPolynomialPolynomial_5 (mvPolynomialInProof_112 matrixSubmoduleZMod (mvPolynomialInProof_540 matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024)))
    with hA
  have hAb : ∀ i j, varLocalHeight (A i j) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hA, matrixInProof_245, Matrix.of_apply, addCasesInProof, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hDerivativeEqIsHomogeneous hDerivativeIdentity_10 _
      · exact (logEqZero_3 (F := F)).trans_le hAlgebraMapNeZero
    | right j =>
      simp only [hA, matrixInProof_245, Matrix.of_apply, addCasesInProof, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hMvPolynomialIdentity_79 hMapMulDistinct _
      · exact (logEqZero_3 (F := F)).trans_le hAlgebraMapNeZero
  obtain ⟨E₁, hCoeffMemExpBound, hAddBound_38, hHouse_16⟩ := algebraMapArithmetic F (e + D) (e + D) A l hAlgebraMapNeZero hAb
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (mvPolynomialPolynomial_5 (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod))).coeff D
    with hA₀
  obtain ⟨E₂, monicInProof_35, naturalInProof_80, hHentry_2⟩ := algebraMapArithmetic F 1 1 A₀ l hAlgebraMapNeZero (fun _ _ => hentry _ _ hDerivativeEqIsHomogeneous hDerivativeIdentity_10 D)
  refine ⟨E₁ * E₂, mul_ne_zero hCoeffMemExpBound monicInProof_35, ?_, ?_⟩
  · exact (logBound_140 E₁ E₂).trans (addLeFactorial_9 he hD hΛ rfl rfl rfl hAddBound_38 naturalInProof_80)
  ·
    intro p _ σ hFinrankEqBy _ h hh1Impl hh2Impl
    set φp : 𝓞 F →+* PrimeFieldClosure p := isReducedIdeal.comp σ with hAevalIdentity_39
    have hu : IsUnit (φp (E₁ * E₂)) := hFinrankEqBy.map isReducedIdeal
    rw [map_mul, IsUnit.mul_iff] at hu
    have hMulPosIdentity_6 : φp E₁ ≠ 0 := hu.1.ne_zero
    have hNeZeroDistinct_4 : φp E₂ ≠ 0 := hu.2.ne_zero
    have hred := subringSubfieldEqMvPolynomial σ matrixSubmoduleZMod
    have hMvPolynomialIdentity_20 : MvPolynomial.map φp (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod)) =
        finrankBound (subringSubfield σ matrixSubmoduleZMod) (derivative (subringSubfield σ matrixSubmoduleZMod)) := by
      rw [hred]
      exact hQExpansionEqPowerSeries (PrimeFieldClosure p) φp
    have hMvPolynomialEqFinrankBound : MvPolynomial.map φp (mvPolynomialInProof_112 matrixSubmoduleZMod (mvPolynomialInProof_540 matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024)) = finrankBound (subringSubfield σ matrixSubmoduleZMod)
        (mvPolynomialLam (subringSubfield σ matrixSubmoduleZMod) (isReducedIdeal (σ α₁)) (isReducedIdeal (σ β₁)) (mvPolynomialInProof_1024.map (isReducedIdeal.comp σ))) := by
      rw [hred]
      exact hMvPolynomialIdentity_54 (PrimeFieldClosure p) φp
    rw [← hMvPolynomialIdentity_20] at hh1Impl
    rw [← hMvPolynomialEqFinrankBound] at hh2Impl
    have hHouse_6 := hDerivativeEqIsHomogeneous.map φp
    have hHouse_7 := hMvPolynomialIdentity_79.map φp
    have hAlgebraMapDistinct_10 : algebraMap (𝓞 F) F ((mvPolynomialPolynomial_5 (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod))).coeff D) ≠ 0 := by
      rw [← Polynomial.coeff_map, mvPolynomialIdentity_61, hAlgebraMapIdentity_24, ← mvPolynomialEqCoeff_5 hHstrictPullbackIdentity_2]
      exact h01Impl
    have hMvPolynomialDistinct_10 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod))) ≠ 0 := by
      rw [mvPolynomialEqCoeff_5 hHouse_6, ← mvPolynomialIdentity_61, Polynomial.coeff_map]
      intro h0
      have hr := hHentry_2 (PrimeFieldClosure p) φp hNeZeroDistinct_4
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [hA₀, h0]
      rw [hz, Matrix.rank_zero] at hr
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 (by simpa [hA₀] using hAlgebraMapDistinct_10)
      rw [Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have hk1Impl := totalDegreeLeNatDegree hHouse_6 hMvPolynomialDistinct_10 hh1Impl
    have hMvPolynomialDistinct_7 : mvPolynomialPolynomial_5 (MvPolynomial.map φp (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod))) ≠ 0 := by
      intro h0
      apply hMvPolynomialDistinct_10
      rw [mvPolynomialEqCoeff_5 hHouse_6, h0, Polynomial.coeff_zero]
    have hD1 := natDegreeLeAdd_2 (e := e) ((natDegreeLeTotalDegree_2 _).trans hHouse_6.totalDegree_le) hMvPolynomialDistinct_7
      ((natDegreeLeTotalDegree_2 _).trans hHouse_7.totalDegree_le) (map_dvd mvPolynomialPolynomial_5 hh1Impl) (map_dvd mvPolynomialPolynomial_5 hh2Impl)
    have hLamMembership : A.map φp = matrixInProof_245 e D (mvPolynomialPolynomial_5 (MvPolynomial.map φp (mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod))))
        (mvPolynomialPolynomial_5 (MvPolynomial.map φp (mvPolynomialInProof_112 matrixSubmoduleZMod (mvPolynomialInProof_540 matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024)))) := by
      rw [hA, matrixIdentity_222, mvPolynomialIdentity_61, mvPolynomialIdentity_61]
    have hAF : A.map (algebraMap (𝓞 F) F) = matrixInProof_245 e D
        (mvPolynomialPolynomial_5 (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))))
        (mvPolynomialPolynomial_5 (finrankBound (subringInProof_40 matrixSubmoduleZMod) (mvPolynomialLam (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F) (mvPolynomialInProof_1024.map (algebraMap (𝓞 F) F))))) := by
      rw [hA, matrixIdentity_222, mvPolynomialIdentity_61, mvPolynomialIdentity_61, hAlgebraMapIdentity_24, hAlgebraMapIdentity_53]
    have hcF : (mvPolynomialPolynomial_5 (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod)))).coeff D ≠ 0 := by
      rw [← mvPolynomialEqCoeff_5 hHstrictPullbackIdentity_2]
      exact h01Impl
    have hMvPolynomialIdentity_17 : (mvPolynomialPolynomial_5 (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod)))).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((natDegreeLeTotalDegree_2 _).trans hHstrictPullbackIdentity_2.totalDegree_le) hcF
    have hFinrankBoundDistinct : mvPolynomialPolynomial_5 (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcF
      exact hcF rfl
    have hD2Impl := addLeGcd (e := e) hMvPolynomialIdentity_17 hFinrankBoundDistinct ((natDegreeLeTotalDegree_2 _).trans hHstrictPullbackIdentity.totalDegree_le)
    have hC := gcdStrictBound hHstrictPullbackIdentity_2 hHstrictPullbackIdentity hstrictPullback.R hFinrankBoundDistinct
    have hrank := hHouse_16 (PrimeFieldClosure p) φp hMulPosIdentity_6
    rw [hLamMembership, hAF] at hrank
    omega

end Arithmetic.AllDegreesForm
