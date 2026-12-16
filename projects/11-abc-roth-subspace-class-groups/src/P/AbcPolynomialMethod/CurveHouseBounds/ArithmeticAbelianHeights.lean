import P.AbcPolynomialMethod.CurveHouseBounds.Factorial2
import P.AbcPolynomialMethod.NumberFieldAbcTriples.CanonicalEmbeddingHouse

noncomputable section

namespace ExplicitBounds.CurvesImpl

open NumberField Polynomial Module ArithmeticProofFramework Arithmetic Arithmetic.D ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def arithmeticAbelianHeights_9 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

section

variable {F : Type} [Field F] [NumberField F]

private theorem supportLeAdd {R : Type} [CommSemiring R]
    {P : MvPolynomial (Fin 2) R} {D : ℕ} (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have hdegImpl : ∀ m ∈ P.support, m 0 + m 1 = D := fun m hm => by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hP (MvPolynomial.mem_support_iff.1 hm)
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) (fun m hm => ?_) fun m hm m' hm' h => ?_
        · simp only [Finset.coe_range, Set.mem_Iio]
          have := hdegImpl m hm
          omega
        · have h1 := hdegImpl m hm
          have h2 := hdegImpl m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

private theorem valueNeZero_161 {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (u : 𝓞 F) (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) :
    wittVector_23 (σ u) ≠ 0 := by
  intro h0
  obtain ⟨v, hvImpl⟩ := xDvdNorm u
  have h1 := congrArg (wittVector_23.comp σ) hvImpl
  simp only [RingHom.comp_apply, map_intCast, map_mul, h0, zero_mul] at h1
  exact hp ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p _).1 h1)

private theorem mvPolynomialInProof_682 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvPolynomialMonicMonicWittVectorData_2 a N G) (φ : R →+* S) :
    MvPolynomialMonicMonicWittVectorData_2 a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  natDegree_eq := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  coeffIsHomogeneous i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.coeffIsHomogeneous i hi).map φ

private theorem aevalIdentity_31 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (q : Fin 2) :
    mvPolynomialInProof_122 (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (mvPolynomialInProof_122 G m0
        q) := by
  fin_cases q
  · simp only [mvPolynomialInProof_122, mvPolynomialInProof_184, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    exact RingHom.ext fun u => (MvPolynomial.map_rename φ _ u).symm
  · simp [mvPolynomialInProof_122]

private theorem logBound_290 {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ}
    (hP : P.IsHomogeneous D) (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B)
    (g : Fin 2 → 𝓞 F) (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤
      Real.log (D + 1) + B + D * L := by
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have hL0Impl : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have htermImpl : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have hdegImpl : m 0 + m 1 = D := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
        hP (MvPolynomial.mem_support_iff.1 hm)
    have hGLeSize : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => xLeExp_3 (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← hdegImpl, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (xLeExp_3 (hB m))
      ((house_mul_le _ _).trans ?_) (house_nonneg _) (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hGLeSize 0) _)
      (pow_le_pow_left₀ (house_nonneg _) (hGLeSize 1) _) (pow_nonneg (house_nonneg _) _) (by positivity)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤
      (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    rw [MvPolynomial.eval_eq']
    refine (houseLeCard_2 _ _ htermImpl).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast supportLeAdd hP)
      (by positivity)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp hL0Impl)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) :=
        Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_exp]
      ring

end

theorem mvPolynomialDistinct_15 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ
      → 0 ≤ L → E₃ ≠ 0 →
      MvPolynomialMonicMonicWittVectorData_2 a N matrixSubmoduleZMod → (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) :
          F))) ≤ Λ) →
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
        L →
      m0 ≠ 0 → z 0 ≠ 0 →
      MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 →
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative
        (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 →
      (∀ q, MvPolynomial.eval z (mvPolynomialInProof_122 matrixSubmoduleZMod m0 q) = 0) →
      ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ Arithmetic.intLogHeight E ≤ Arithmetic.intLogHeight E₃ + (arithmeticAbelianHeights_9 factorialInProof_14) a N d * (1
          + Λ) + 2 *
        d * (a * N ^ 2 + 1) * L ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
          MvPolynomialMonicMonicWittVectorData_2 a N (matrixSubmoduleZMod.map (MvPolynomial.map σ)) ∧
          MvPolynomial.eval ![0, 1] (finrankBound (subringSubfield σ matrixSubmoduleZMod) (derivative (subringSubfield σ matrixSubmoduleZMod))) ≠ 0 ∧
          MvPolynomial.eval ![wittVector_23 (σ (z 0)), wittVector_23 (σ (z 2))] (finrankBound (subringSubfield σ matrixSubmoduleZMod)
              (derivative
            (subringSubfield σ matrixSubmoduleZMod))) ≠ 0 ∧
          wittVector_23 (σ (z 0)) ≠ 0 ∧ wittVector_23 (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (mvPolynomialInProof_122 (matrixSubmoduleZMod.map (MvPolynomial.map σ)) (σ m0) q) = 0
            := by
  intro a N d F _ _ hd matrixSubmoduleZMod m0 z E₃ Λ L hΛ hL hMap_3 hSubMemIdeal rangeConst hcmImpl hz0Impl hz2 hm0 hx0 h01Impl hxz hrel
  set D := N * (a * (N - 1)) with hD
  set R := mvPolynomialInProof_260 matrixSubmoduleZMod (derivative matrixSubmoduleZMod)
  have hinj := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have hFinrankBoundEqMvPolynomial : finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (monicEqMvPolynomial _ _ _ matrixSubmoduleZMod _ hSubMemIdeal.monic).symm
  have hRh : R.IsHomogeneous D := .of_map hinj
    (hFinrankBoundEqMvPolynomial ▸ finrankBoundDerivative (subringInProof_74 hSubMemIdeal))
  have hH : ∀ i m, Real.log (max 1 (house ((((derivative matrixSubmoduleZMod).coeff i).coeff m : 𝓞 F) : F))) ≤
      Λ + N := by
    intro i m
    rw [derivativeEqMvPolynomial, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      rw [show ((((i : 𝓞 F) + 1) * (matrixSubmoduleZMod.coeff (i + 1)).coeff m : 𝓞 F) : F) =
        (((i : 𝓞 F) + 1 : 𝓞 F) : F) * (((matrixSubmoduleZMod.coeff (i + 1)).coeff m : 𝓞 F) : F) by norm_cast]
      linarith [logBound_139 (((i : 𝓞            F) + 1 : 𝓞 F) : F)
        (((matrixSubmoduleZMod.coeff (i + 1)).coeff m : 𝓞 F) : F),
        logLeAdd_6                             (F := F) i, rangeConst (i + 1) m]
    · have h0 : matrixSubmoduleZMod.coeff (i + 1) = 0 := coeff_eq_zero_of_natDegree_lt
        (by rw [hSubMemIdeal.natDegree_eq]; omega)
      rw [h0, (by simp : (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff m = 0), mul_zero,
        logEqZero_3]
      positivity
  have hDerivativeEqBy : ∀ i, ((derivative matrixSubmoduleZMod).coeff i).totalDegree ≤ a * N := by
    intro i
    by_cases h0 : (derivative matrixSubmoduleZMod).coeff i = 0
    · simp [h0]
    · rw [(derivativeCoeff hSubMemIdeal i).totalDegree h0]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤
      factorialInProof_14 a N d * (1 + (Λ + N)) :=
    natDegreeLeCoeff a N d F hd matrixSubmoduleZMod (derivative matrixSubmoduleZMod) (Λ + N) (by positivity) hSubMemIdeal
      ((natDegree_derivative_le _).trans (by rw [hSubMemIdeal.natDegree_eq]; omega)) hDerivativeEqBy
      (fun i m => (rangeConst i m).trans (by linarith)) hH
  set r1 := MvPolynomial.eval ![0, 1] R
  set r2 := MvPolynomial.eval ![z 0, z 2] R
  have hAevalEqAlgebraMap_3 : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (algebraMap (𝓞 F) F ∘ g)
      (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) =
      algebraMap (𝓞 F) F (MvPolynomial.eval g R) := fun g => by rw [hFinrankBoundEqMvPolynomial, MvPolynomial.map_eval]
  have hR1Distinct : r1 ≠ 0 := fun h => h01Impl <| by
    rw [show ![(0 : F), 1] = algebraMap (𝓞 F) F ∘ ![0, 1] by ext i; fin_cases i <;> simp, hAevalEqAlgebraMap_3]
    exact (map_eq_zero_iff _ hinj).2 h
  have hR2Distinct : r2 ≠ 0 := fun h => hxz <| by
    rw [show ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] = algebraMap (𝓞 F) F ∘ ![z 0, z 2] by
      ext i; fin_cases i <;> rfl, hAevalEqAlgebraMap_3]
    exact (map_eq_zero_iff _ hinj).2 h
  set E := E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
    (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))) with hE
  refine ⟨E, ?_, dvd_mul_right _ _, ?_, ?_⟩
  · simp only [hE, mul_ne_zero_iff, Algebra.norm_ne_zero_iff]
    exact ⟨hMap_3, hx0, hm0, hR1Distinct, hR2Distinct⟩
  ·
    have hnorm : ∀ u : 𝓞 F, Arithmetic.intLogHeight (Algebra.norm ℤ u) ≤ d * Real.log (max 1 (house (u : F))) :=
      fun u => hd ▸ arithmeticLeFinrank u
    have f3Impl := logBound_290 hRh hB ![0, 1] (L := 0) fun i => by
      fin_cases i <;> simp [houseEqZero, houseEqOne]
    have f4 := logBound_290 hRh hB ![z 0, z 2] fun i => by fin_cases i <;> assumption
    have hLogEqLogNonneg_3 : Real.log ((D : ℝ) + 1) ≤ D := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (D : ℝ) + 1 by positivity)]
    have hDle : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        calc D ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hc0 : (0 : ℝ) ≤ factorialInProof_14 a N d := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hsplit : Arithmetic.intLogHeight E ≤ Arithmetic.intLogHeight E₃ + (Arithmetic.intLogHeight (Algebra.norm ℤ (z 0)) + (Arithmetic.intLogHeight (Algebra.norm
        ℤ m0) +
        (Arithmetic.intLogHeight (Algebra.norm ℤ r1) + Arithmetic.intLogHeight (Algebra.norm ℤ r2)))) := by
      linarith [arithmeticBound_4 E₃ (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 *
        (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))), arithmeticBound_4 (Algebra.norm ℤ (z 0))
        (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)),
        arithmeticBound_4 (Algebra.norm ℤ m0) (Algebra.norm ℤ r1 * Algebra.norm ℤ r2),
        arithmeticBound_4 (Algebra.norm ℤ r1) (Algebra.norm ℤ r2)]
    have complexInProof_9 : ((arithmeticAbelianHeights_9 factorialInProof_14 a N d : ℕ) : ℝ) =
        d * (1 + 4 * D + 2 * (factorialInProof_14 a N d * (N + 1))) := by
      simp only [arithmeticAbelianHeights_9, hD]
      push_cast
      ring
    rw [complexInProof_9]
    have g1 := mul_le_mul_of_nonneg_left hz0Impl hd0Impl
    have g2 := mul_le_mul_of_nonneg_left hcmImpl hd0Impl
    have continuousLinearMapInProof := mul_le_mul_of_nonneg_left f3Impl hd0Impl
    have subgroupInProof_2 := mul_le_mul_of_nonneg_left f4 hd0Impl
    have s1 : (d : ℝ) * (D * L) ≤ d * (a * N ^ 2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDle hL) hd0Impl
    have s2 : (d : ℝ) * (factorialInProof_14 a N d * (1 + (Λ + N))) ≤
        d * (factorialInProof_14 a N d * ((N + 1) * (1 + Λ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) hd0Impl
      nlinarith
    have t1 : 0 ≤ (d : ℝ) * D * Λ := by positivity
    have t2 : (d : ℝ) * Real.log (D + 1) ≤ d * D := mul_le_mul_of_nonneg_left hLogEqLogNonneg_3 hd0Impl
    have t3Impl : 0 ≤ (d : ℝ) * L := by positivity
    have univPiFinset : 0 ≤ (d : ℝ) * (a * N ^ 2 * L) := by positivity
    have ltOfLeOfNeSubAddCancel : 0 ≤ (d : ℝ) * D := by positivity
    linarith [hnorm (z 0), hnorm m0, hnorm r1, hnorm r2]
  · intro p _ σ hFinrankEqBy
    have hnd : ∀ u : 𝓞 F, Algebra.norm ℤ u ∣ E → wittVector_23 (σ u) ≠ 0 :=
      fun u hu => valueNeZero_161 σ u fun h => hFinrankEqBy (h.trans hu)
    have hred : ∀ g : Fin 2 → 𝓞 F, MvPolynomial.eval (wittVector_23.comp σ ∘ g)
        (finrankBound (subringSubfield σ matrixSubmoduleZMod) (derivative (subringSubfield σ matrixSubmoduleZMod))) =
        wittVector_23.comp σ (MvPolynomial.eval g R) := by
      intro g
      rw [mvPolynomialIdentity_42, Polynomial.derivative_map]
      change MvPolynomial.eval _ (mvPolynomialInProof_260 _ _) = _
      rw [← monicEqMvPolynomial _ _ _ matrixSubmoduleZMod _ hSubMemIdeal.monic, MvPolynomial.map_eval]
    have hNormEqDvdMulOfDvdRight_2 : Algebra.norm ℤ r1 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _) _
    have hNormEqDvdMulOfDvdRight : Algebra.norm ℤ r2 ∣ E := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _) _
    refine ⟨mvPolynomialInProof_682 hSubMemIdeal σ, ?_, ?_, hnd _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _),
      hnd _ (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _), fun q => ?_⟩
    · rw [show ![(0 : PrimeFieldClosure p), 1] = wittVector_23.comp σ ∘ ![0, 1]
        by ext i; fin_cases i <;> simp, hred]
      exact hnd r1 hNormEqDvdMulOfDvdRight_2
    · rw [show ![wittVector_23 (σ (z 0)), wittVector_23 (σ (z 2))] = wittVector_23.comp σ ∘ ![z 0, z
        2] by
        ext i; fin_cases i <;> rfl, hred]
      exact hnd r2 hNormEqDvdMulOfDvdRight
    · have h := MvPolynomial.map_eval σ z (mvPolynomialInProof_122 matrixSubmoduleZMod m0 q)
      rw [hrel q, map_zero] at h
      rw [aevalIdentity_31]
      exact h.symm

end ExplicitBounds.CurvesImpl
