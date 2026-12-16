import P.AbcPolynomialMethod.CurveHouseBounds.Factorial2
import P.AbcPolynomialMethod.CurveHouseBounds.FinrankEqMatrix
import P.AbcPolynomialMethod.CurveHouseBounds.Matrix
import P.AbcPolynomialMethod.NumberFieldAbcTriples.CanonicalEmbeddingHouse

noncomputable section

namespace ExplicitBounds.CurvesImpl

open NumberField Polynomial Module ArithmeticProofFramework Arithmetic Arithmetic.D ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section

def arithmeticInProof_74 (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def arithmeticInProof_38 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * arithmeticInProof_74 a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * arithmeticInProof_74 a N + 3)

end

section PairFilterLogUpdateCommData
variable {F : Type} [Field F] [NumberField F]

private theorem logLeAdd_13 {a N : ℕ} {matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : MvPolynomialMonicMonicWittVectorData_2 a N matrixSubmoduleZMod) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (rangeConst : ∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative matrixSubmoduleZMod).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  rw [derivativeEqMvPolynomial, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have hi1 := logLeN_4 (F           := F) (i + 1)
    push_cast at hi1 ⊢
    linarith [logBound_139 ((i : F)       + 1) (((matrixSubmoduleZMod.coeff (i + 1)).coeff m : 𝓞 F) : F),
      rangeConst (i + 1) m]
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
        (show matrixSubmoduleZMod.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), houseEqZero]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

private theorem logLeAdd_29 {a N : ℕ}
    {matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvPolynomialMonicMonicWittVectorData_2 a N matrixSubmoduleZMod) (ha : 1 ≤ a) {α β : 𝓞
             F}
    {lam : MvPolynomial (Fin 2) (𝓞 F)} (hlam : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (rangeConst : ∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ)
    (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((mvPolynomialInProof_643 matrixSubmoduleZMod α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have hb0Impl : 0 ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (matrixSubmoduleZMod.coeff i)).coeff m :
        𝓞 F) : F))) ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (matrixSubmoduleZMod.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, logEqZero_3]
      exact hb0Impl
    have hdegImpl := addBound_46 hG i (MvPolynomial.mem_support_iff.2 hc)
    have hmkImpl : ((m k : ℕ) : ℝ) + 1 ≤ a * N := by
      norm_cast
      fin_cases k <;> simp at hdegImpl ⊢ <;> omega
    have hk1Impl := logLeN_4 (F := F) (m k + 1)
    push_cast at hk1Impl ⊢
    linarith [logBound_139 (γ : F)
        ((((matrixSubmoduleZMod.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) * ((m k : F) + 1)),
      logBound_139 (((matrixSubmoduleZMod.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) ((m k : F) + 1),
      rangeConst i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (matrixSubmoduleZMod.coeff (i + 1) *
      ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + ((a : ℝ) * N + N + a) + 2 := by
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := supportLeAdd (hlam.map (algebraMap (𝓞 F) F))
      rw [MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (𝓞 F) F)] at this
      exact_mod_cast (show lam.support.card ≤ a by omega)
    rw [show ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) by simp,
      ← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hs := logLeCard_4 lam.support (fun v => (((MvPolynomial.monomial v (lam.coeff v) *
      (matrixSubmoduleZMod.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m : 𝓞 F) : F))
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · have : (0 : ℝ) ≤ a * N := by positivity
      push_cast at hs ⊢
      linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with hvImpl
    · rw [mul_comm (matrixSubmoduleZMod.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        have hi1 := logLeN_4 (F           := F) (i + 1)
        push_cast at hi1 ⊢
        linarith [logBound_139 ((lam.coeff    v : 𝓞 F) : F)
            (((i : F) + 1) * (((matrixSubmoduleZMod.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F)),
          logBound_139 ((i : F) + 1) (((matrixSubmoduleZMod.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F),
          hl v, rangeConst (i + 1) (m - v)]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
          (show matrixSubmoduleZMod.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), houseEqZero]
        linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · rw [logEqZero_3]
      positivity
  have h0 := hT 0 α hα
  have h1 := hT 1 β hβ
  rw [mvPolynomialIdentity_286]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  push_cast at h0 h1 hL ⊢
  have := logLeAdd_11 (by positivity) (logLeAdd_11 hb0Impl h0 h1) hL
  linarith

end PairFilterLogUpdateCommData

private theorem mvPolynomialEqFinrankBound_2 {F K : Type} [Field F] [NumberField F] [Field K]
    (f : 𝓞 F →+* K) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : G.Monic)
    (H : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    MvPolynomial.map f (mvPolynomialInProof_260 G H) =
      finrankBound (G.map (MvPolynomial.map f)) (H.map (MvPolynomial.map f)) :=
  monicEqMvPolynomial _ _ f G H hG

theorem numberFieldFinrank_2 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (mvPolynomialInProof_1024 : MvPolynomial (Fin 2) (𝓞 F)) (Λ :
      ℝ), 0 ≤ Λ →
      MvPolynomialMonicMonicWittVectorData_2 a N matrixSubmoduleZMod → DataImpl a N (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F) (mvPolynomialInProof_1024.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ
        →
      (∀ m, Real.log (max 1 (house ((mvPolynomialInProof_1024.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ Arithmetic.intLogHeight E ≤ (arithmeticInProof_38 factorialInProof_14) a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
            explicitBoundsCurves_2 a N d < p →
          ∀ h : subringInProof_4 (PrimeFieldClosure p), h ∣ finrankBound (subringSubfield σ matrixSubmoduleZMod) (derivative (subringSubfield σ matrixSubmoduleZMod)) →
            h ∣ finrankBound (subringSubfield σ matrixSubmoduleZMod) (mvPolynomialLam (subringSubfield σ matrixSubmoduleZMod) (wittVector_23 (σ α₁)) (wittVector_23 (σ
                β₁)) (mvPolynomialInProof_1024.map
              (wittVector_23.comp σ))) →
            h.totalDegree + 2 * N < a * N * (N - 1) := by
  intro a N d F _ _ hd matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 Λ hΛ hSubMemIdeal hstrictPullback h01Impl rangeConst hValueEqZero_28 hSumIdentity_3 hclImpl
  classical
  set cr := factorialInProof_14 a N d
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  set Δ := mvPolynomialInProof_260 matrixSubmoduleZMod (derivative matrixSubmoduleZMod)
  set Φ := mvPolynomialInProof_260 matrixSubmoduleZMod (mvPolynomialInProof_643 matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024)
  have hQExpansionEqPowerSeries : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Δ =
      finrankBound (matrixSubmoduleZMod.map (MvPolynomial.map f)) (derivative (matrixSubmoduleZMod.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [mvPolynomialEqFinrankBound_2 f hSubMemIdeal.monic, Polynomial.derivative_map]
  have hMvPolynomialIdentity_54 : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Φ =
      finrankBound (matrixSubmoduleZMod.map (MvPolynomial.map f))
        (mvPolynomialLam (matrixSubmoduleZMod.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f mvPolynomialInProof_1024)) := by
    intro K _ f
    rw [mvPolynomialEqFinrankBound_2 f hSubMemIdeal.monic, mvPolynomialIdentity_218]
    rfl
  have hAlgebraMapIdentity_24 := hQExpansionEqPowerSeries F (algebraMap (𝓞 F) F)
  have hAlgebraMapIdentity_53 := hMvPolynomialIdentity_54 F (algebraMap (𝓞 F) F)
  have hHstrictPullbackIdentity_2 := hD ▸ finrankBoundDerivative hstrictPullback.form
  have hHstrictPullbackIdentity := he ▸ finrankBoundLam hstrictPullback.form hstrictPullback.a1 hstrictPullback.hlam (α₁ : F) (β₁ : F)
  have hMvPolynomialAlgebraMap : Δ.IsHomogeneous D := isHomogeneousInProof_3 hinj (hAlgebraMapIdentity_24 ▸ hHstrictPullbackIdentity_2)
  have hIsHomogeneousIdentity_2 : Φ.IsHomogeneous e := isHomogeneousInProof_3 hinj (hAlgebraMapIdentity_53 ▸ hHstrictPullbackIdentity)
  have hlam : mvPolynomialInProof_1024.IsHomogeneous (a - 1) := isHomogeneousInProof_3 hinj hstrictPullback.hlam
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)
  have hL0Impl : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have hLogIdentity_119 : ∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ L :=
    fun i m => by linarith [rangeConst i m]
  have hDerivativeIdentity_10 := natDegreeLeCoeff a N d F hd matrixSubmoduleZMod (derivative matrixSubmoduleZMod) L hL0Impl hSubMemIdeal
    ((Polynomial.natDegree_derivative_le matrixSubmoduleZMod).trans (by rw [hSubMemIdeal.natDegree_eq]; omega))
    (fun i => (derivativeCoeff hSubMemIdeal i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    hLogIdentity_119 (fun i m => by linarith [logLeAdd_13 hSubMemIdeal hΛ rangeConst i m])
  have hMapMulDistinct := natDegreeLeCoeff a N d F hd matrixSubmoduleZMod (mvPolynomialInProof_643 matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024) L
    hL0Impl hSubMemIdeal
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      mvPolynomialEqZero_26 hSubMemIdeal hi.le)
    (fun i => (mvPolynomialLam_3 hSubMemIdeal hstrictPullback.a1 hlam α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    hLogIdentity_119 (fun i m => logLeAdd_29 hSubMemIdeal hstrictPullback.a1 hlam hΛ rangeConst hValueEqZero_28 hSumIdentity_3 hclImpl i m)
  set l : ℝ := (cr : ℝ) * (1 + L)
  have hAlgebraMapNeZero : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((ExplicitBounds.mvPolynomialPolynomial_5 P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := coeffIdentity_51 hP k
    exact hm ▸ hb m
  set A := matrixInProof_245 e D (ExplicitBounds.mvPolynomialPolynomial_5 Δ) (ExplicitBounds.mvPolynomialPolynomial_5 Φ)
  have hAb : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [A, matrixInProof_245, Matrix.of_apply, addCasesInProof, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hMvPolynomialAlgebraMap hDerivativeIdentity_10 _
      · rw [logEqZero_3]
        exact hAlgebraMapNeZero
    | right j =>
      simp only [A, matrixInProof_245, Matrix.of_apply, addCasesInProof, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hIsHomogeneousIdentity_2 hMapMulDistinct _
      · rw [logEqZero_3]
        exact hAlgebraMapNeZero
  obtain ⟨E₁, hCoeffMemExpBound, hAddBound_38, hHouse_16⟩ := finrankEqMatrix d F hd (e + D) (e + D) A l hAlgebraMapNeZero hAb
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (ExplicitBounds.mvPolynomialPolynomial_5 Δ).coeff D
  obtain ⟨E₂, monicInProof_35, naturalInProof_80, hHentry_2⟩ :=
    finrankEqMatrix d F hd 1 1 A₀ l hAlgebraMapNeZero (fun _ _ => hentry _ _ hMvPolynomialAlgebraMap hDerivativeIdentity_10 D)
  refine ⟨E₁ * E₂, mul_ne_zero hCoeffMemExpBound monicInProof_35, ?_, ?_⟩
  ·
    have hS : arithmeticInProof_74 a N = e + D := by rw [arithmeticInProof_74, he, hD]
    set C : ℝ := (cr : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2)
    have hContDiffAtIdentity : l ≤ C * (1 + Λ) := by
      have : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by nlinarith
      calc l ≤ (cr : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        _ = C * (1 + Λ) := by ring
    have hM0Impl : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have logInProof_152 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have hLogIdentity_3 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by
        positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : Arithmetic.intLogHeight E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      hAddBound_38.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : Arithmetic.intLogHeight E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      naturalInProof_80.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((arithmeticInProof_38 factorialInProof_14 a N d : ℕ) : ℝ) = (d : ℝ) *
        (2 * ((e + D : ℕ) : ℝ) + 2) * (C + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [arithmeticInProof_38, hS, C, cr]
      push_cast
      ring
    calc Arithmetic.intLogHeight (E₁ * E₂) ≤ Arithmetic.intLogHeight E₁ + Arithmetic.intLogHeight E₂ := arithmeticBound_4 _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((arithmeticInProof_38 factorialInProof_14 a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG]
        push_cast
        ring
  ·
    intro p _ σ hFinrankEqBy _ h hh1Impl hh2Impl
    set φp : 𝓞 F →+* PrimeFieldClosure p := wittVector_23.comp σ
    have hMaxEqBy : ∀ E : ℤ, E ∣ E₁ * E₂ → (E : PrimeFieldClosure p) ≠ 0 := fun E hE h0 =>
      hFinrankEqBy (((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p E).1 h0).trans hE)
    have hMvPolynomialIdentity_20 : MvPolynomial.map φp Δ = finrankBound (subringSubfield σ matrixSubmoduleZMod) (derivative (subringSubfield σ matrixSubmoduleZMod)) := by
      rw [mvPolynomialIdentity_42]
      exact hQExpansionEqPowerSeries (PrimeFieldClosure p) φp
    have hMvPolynomialEqFinrankBound : MvPolynomial.map φp Φ = finrankBound (subringSubfield σ matrixSubmoduleZMod)
        (mvPolynomialLam (subringSubfield σ matrixSubmoduleZMod) (wittVector_23 (σ α₁)) (wittVector_23 (σ β₁)) (mvPolynomialInProof_1024.map
                 (wittVector_23.comp σ))) := by
      rw [mvPolynomialIdentity_42]
      exact hMvPolynomialIdentity_54 (PrimeFieldClosure p) φp
    rw [← hMvPolynomialIdentity_20] at hh1Impl
    rw [← hMvPolynomialEqFinrankBound] at hh2Impl
    have hHouse_6 := hMvPolynomialAlgebraMap.map φp
    have hHouse_7 := hIsHomogeneousIdentity_2.map φp
    have hcF : (ExplicitBounds.mvPolynomialPolynomial_5 (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod)))).coeff D ≠
        0 := by
      rwa [← mvPolynomialEqCoeff_5 hHstrictPullbackIdentity_2]
    have hMvPolynomialDistinct_10 : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp Δ) ≠ 0 := by
      rw [mvPolynomialEqCoeff_5 hHouse_6, ← mvPolynomialIdentity_61, Polynomial.coeff_map]
      intro h0
      have hr := hHentry_2 (PrimeFieldClosure p) φp (hMaxEqBy E₂ (dvd_mul_left _ _))
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [A₀, h0]
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        refine isUnit_iff_ne_zero.2 ?_
        simpa [A₀, ← Polynomial.coeff_map, mvPolynomialIdentity_61, hAlgebraMapIdentity_24] using hcF
      rw [hz, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have hMvPolynomialDistinct_7 : ExplicitBounds.mvPolynomialPolynomial_5 (MvPolynomial.map φp Δ) ≠ 0 := by
      intro h0
      apply hMvPolynomialDistinct_10
      rw [mvPolynomialEqCoeff_5 hHouse_6, h0, Polynomial.coeff_zero]
    have hk1Impl := totalDegreeLeNatDegree hHouse_6 hMvPolynomialDistinct_10 hh1Impl
    have hD1 := natDegreeLeAdd_2 (e := e)
      ((natDegreeLeTotalDegree_2 _).trans hHouse_6.totalDegree_le) hMvPolynomialDistinct_7
      ((natDegreeLeTotalDegree_2 _).trans hHouse_7.totalDegree_le) (map_dvd ExplicitBounds.mvPolynomialPolynomial_5 hh1Impl)
      (map_dvd ExplicitBounds.mvPolynomialPolynomial_5 hh2Impl)
    have hLamMembership : A.map φp = matrixInProof_245 e D (ExplicitBounds.mvPolynomialPolynomial_5 (MvPolynomial.map φp Δ))
        (ExplicitBounds.mvPolynomialPolynomial_5 (MvPolynomial.map φp Φ)) := by
      rw [matrixIdentity_222, mvPolynomialIdentity_61, mvPolynomialIdentity_61]
    have hAF : A.map (algebraMap (𝓞 F) F) = matrixInProof_245 e D
        (ExplicitBounds.mvPolynomialPolynomial_5 (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))))
        (ExplicitBounds.mvPolynomialPolynomial_5 (finrankBound (subringInProof_40 matrixSubmoduleZMod) (mvPolynomialLam (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F)
          (mvPolynomialInProof_1024.map (algebraMap (𝓞 F) F))))) := by
      rw [matrixIdentity_222, mvPolynomialIdentity_61, mvPolynomialIdentity_61, hAlgebraMapIdentity_24, hAlgebraMapIdentity_53]
    have hFinrankBoundDistinct : ExplicitBounds.mvPolynomialPolynomial_5 (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 :=
      fun h0 => hcF (by rw [h0, Polynomial.coeff_zero])
    have hD2Impl := addLeGcd (e := e)
      (Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        ((natDegreeLeTotalDegree_2 _).trans hHstrictPullbackIdentity_2.totalDegree_le) hcF) hFinrankBoundDistinct
      ((natDegreeLeTotalDegree_2 _).trans hHstrictPullbackIdentity.totalDegree_le)
    have hC := gcdStrictBound hHstrictPullbackIdentity_2 hHstrictPullbackIdentity hstrictPullback.R hFinrankBoundDistinct
    have hrank := hHouse_16 (PrimeFieldClosure p) φp (hMaxEqBy E₁ (dvd_mul_right _ _))
    rw [hLamMembership, hAF] at hrank
    omega

end ExplicitBounds.CurvesImpl
