import P.NumberFieldHouses.EffectiveCurveHeights.ArithmeticCondition
import P.NumberFieldHouses.EffectiveCurveHeights.PowerBasisAdjoinRoot
import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding

noncomputable section
namespace Arithmetic.D
open NumberField Polynomial ArithmeticProofFramework
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def arithmeticAbelianHeights_9 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (1 + 4 * (N * (a * (N - 1))) + 2 * (cr a N d * (N + 1)))

section Lemmas

variable {F : Type} [Field F] [NumberField F]

private theorem supportLeAdd {R : Type} [CommSemiring R] {P : MvPolynomial (Fin 2) R} {D : ℕ}
    (hP : P.IsHomogeneous D) : P.support.card ≤ D + 1 := by
  have hdegImpl : ∀ m ∈ P.support, m 0 + m 1 = D := by
    intro m hm
    have h := hP (MvPolynomial.mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa [Fin.sum_univ_two] using h
  calc P.support.card ≤ (Finset.range (D + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => m 0) ?_ ?_
        · intro m hm
          have := hdegImpl m hm
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro m hm m' hm' h
          have h1 := hdegImpl m hm
          have h2 := hdegImpl m' hm'
          simp only at h
          ext i
          fin_cases i <;> simp <;> omega
    _ = D + 1 := Finset.card_range _

private theorem valueNeZero_161 {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (u : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) : isReducedIdeal (σ u) ≠ 0 := by
  intro h0
  apply hp
  obtain ⟨v, hvImpl⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {u}))
  have h1 : (((Ideal.absNorm (Ideal.span {u}) : ℕ)) : PrimeFieldClosure p) = 0 := by
    have := congrArg (isReducedIdeal.comp σ) hvImpl
    rw [map_mul, map_natCast] at this
    rw [← this]
    simp [h0]
  rw [Ideal.absNorm_span_singleton, CharP.cast_eq_zero_iff (PrimeFieldClosure p) p] at h1
  exact Int.natCast_dvd.2 h1

private theorem mvPolynomialIdentity_173 {R S σ : Type} [CommRing R] [CommRing S] (φ : R →+* S) (g : σ → R)
    (P : MvPolynomial σ R) : φ (MvPolynomial.eval g P) = MvPolynomial.eval (φ ∘ g) (MvPolynomial.map φ P) := by
  rw [MvPolynomial.eval_map]
  show φ (MvPolynomial.eval₂ (RingHom.id R) g P) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

private theorem mvPolynomialIdentity_381 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (P : MvPolynomial (Fin 2) R)
    (x z : R) : φ (MvPolynomial.eval ![x, z] P) = MvPolynomial.eval ![φ x, φ z] (MvPolynomial.map φ P) := by
  have h : (φ ∘ ![x, z]) = ![φ x, φ z] := by
    funext i
    fin_cases i <;> rfl
  rw [mvPolynomialIdentity_173, h]

private theorem derivativeEqMvPolynomial {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (i : ℕ) :
    (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm]
  congr 1
  rw [map_add (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R), map_natCast, map_one]

private theorem mvPolynomialInProof_682 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : MvPolynomialMonicMonicWittVectorData a N G) (φ : R →+* S) :
    MvPolynomialMonicMonicWittVectorData a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [Polynomial.coeff_map]
    exact (hG.hom i hi).map φ

private theorem aevalIdentity_31 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : (MvPolynomial (Fin 2) R)[X])
    (m0 : R) (q : Fin 2) : matrixZMod (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (matrixZMod G m0 q) := by
  fin_cases q
  · simp only [matrixZMod, mvPolynomialInProof_143, Fin.zero_eta, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    exact RingHom.ext fun u => (MvPolynomial.map_rename φ _ u).symm
  · simp [matrixZMod]

private theorem derivativeCoeff_3 {K : Type} [Field K] {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G)
    (i : ℕ) : ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [derivativeEqMvPolynomial]
  by_cases hi : i + 1 ≤ N
  · have he : a * (N - 1) - a * i = 0 + a * (N - (i + 1)) := by
      rw [← mul_tsub, zero_add]
      congr 1
      omega
    rw [he]
    exact (MvPolynomial.isHomogeneous_C _ _).mul (hG.hom (i + 1) hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem laurentSeriesEqZero_2 {K : Type} [Field K] {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G)
    (i : ℕ) (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have h := Nat.lt_of_mul_lt_mul_left hi
  rw [derivativeEqMvPolynomial, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]

private theorem derivativeIsHomogeneous (hr : MvPolynomialMonicCondition_3) {a N : ℕ} {G : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : MvPolynomialMonicMonicWittVectorData a N G) : (mvPolynomialInProof_112 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) := by
  have hF : SubfieldWittVectorCondition a N (subringInProof_40 G) := by
    have h := mvPolynomialInProof_682 hG (algebraMap (𝓞 F) F)
    exact ⟨h.monic, h.deg, h.hom⟩
  have hres := finrankBoundIsHomogeneous hF (derivativeCoeff_3 hF) (laurentSeriesEqZero_2 hF)
  have hmapImpl : finrankBound (subringInProof_40 G) (derivative (subringInProof_40 G)) =
      MvPolynomial.map (algebraMap (𝓞 F) F) (mvPolynomialInProof_112 G (derivative G)) := by
    rw [hr _ _ _ G _ hG.monic, Polynomial.derivative_map]
    rfl
  rw [hmapImpl] at hres
  intro m hm
  apply hres
  rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)]

private theorem logBound_290 {P : MvPolynomial (Fin 2) (𝓞 F)} {D : ℕ} {B L : ℝ} (hP : P.IsHomogeneous D)
    (hB : ∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ B) (g : Fin 2 → 𝓞 F)
    (hg : ∀ i, Real.log (max 1 (house ((g i : 𝓞 F) : F))) ≤ L) :
    Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F))) ≤ Real.log (D + 1) + B + D * L := by
  have hexpImpl : ∀ {y : 𝓞 F} {c : ℝ}, Real.log (max 1 (house (y : F))) ≤ c → house (y : F) ≤ Real.exp c := fun h =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 h)
  have htermImpl : ∀ m ∈ P.support, house (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) ≤
      Real.exp B * Real.exp L ^ D := by
    intro m hm
    have hdegImpl : m 0 + m 1 = D := by
      have h := hP (MvPolynomial.mem_support_iff.1 hm)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
      simpa [Fin.sum_univ_two] using h
    have hL0Impl : ∀ i, house ((g i : 𝓞 F) : F) ≤ Real.exp L := fun i => hexpImpl (hg i)
    have hcoe : (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) =
        ((P.coeff m : 𝓞 F) : F) * (((g 0 : 𝓞 F) : F) ^ m 0 * ((g 1 : 𝓞 F) : F) ^ m 1) := by
      simp [Fin.prod_univ_two]
    rw [hcoe, ← hdegImpl, pow_add]
    refine (house_mul_le _ _).trans (mul_le_mul (hexpImpl (hB m)) ((house_mul_le _ _).trans ?_) (house_nonneg _)
      (Real.exp_pos _).le)
    rw [house_pow, house_pow]
    exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) (hL0Impl 0) _) (pow_le_pow_left₀ (house_nonneg _) (hL0Impl 1) _)
      (pow_nonneg (house_nonneg _) _) (pow_nonneg (Real.exp_pos _).le _)
  have hsum : house ((MvPolynomial.eval g P : 𝓞 F) : F) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    have hc : ((MvPolynomial.eval g P : 𝓞 F) : F) =
        ∑ m ∈ P.support, (((P.coeff m * ∏ i, g i ^ m i : 𝓞 F)) : F) := by
      rw [MvPolynomial.eval_eq']
      push_cast
      rfl
    rw [hc]
    unfold house
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum htermImpl).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast supportLeAdd hP) (by positivity)
  have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB 0)
  have hL0Impl : 0 ≤ L := (Real.log_nonneg (le_max_left _ _)).trans (hg 0)
  have hpos : (1 : ℝ) ≤ (D + 1) * (Real.exp B * Real.exp L ^ D) := by
    have h1 : (1 : ℝ) ≤ D + 1 := by linarith [(Nat.cast_nonneg D : (0 : ℝ) ≤ D)]
    exact one_le_mul_of_one_le_of_one_le h1
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hB0) (one_le_pow₀ (Real.one_le_exp hL0Impl)))
  calc Real.log (max 1 (house ((MvPolynomial.eval g P : 𝓞 F) : F)))
      ≤ Real.log ((D + 1) * (Real.exp B * Real.exp L ^ D)) := Real.log_le_log (by positivity) (max_le hpos hsum)
    _ = Real.log (D + 1) + B + D * L := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_exp, Real.log_pow, Real.log_exp]
      ring

end Lemmas

theorem rangeConstDerivative {cr : ℕ → ℕ → ℕ → ℕ} (hr : MvPolynomialMonicCondition_3) (hs : NumberFieldFinrankCondition_35 cr) : NumberFieldFinrankCondition_77 (arithmeticAbelianHeights_9 cr) := by
  intro a N d F _ _ hd matrixSubmoduleZMod m0 z E₃ Λ L hΛ hL hMap_3 hSubMemIdeal rangeConst hcmImpl hz0Impl hz2 hm0 hx0 h01Impl hxz hrel
  set D := N * (a * (N - 1)) with hD
  set R := mvPolynomialInProof_112 matrixSubmoduleZMod (derivative matrixSubmoduleZMod) with hR
  have hRh : R.IsHomogeneous D := derivativeIsHomogeneous hr hSubMemIdeal
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hH : ∀ i m, Real.log (max 1 (house ((((derivative matrixSubmoduleZMod).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
    intro i m
    rw [derivativeEqMvPolynomial, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have hc : ((((i : 𝓞 F) + 1) * (matrixSubmoduleZMod.coeff (i + 1)).coeff m : 𝓞 F) : F) =
          (((i + 1 : ℕ) : ℤ) : F) * (((matrixSubmoduleZMod.coeff (i + 1)).coeff m : 𝓞 F) : F) := by
        push_cast
        rfl
      have hk : house ((((i + 1 : ℕ) : ℤ) : F)) = (i : ℝ) + 1 := by
        rw [house_intCast]
        push_cast
        exact abs_of_nonneg (by positivity)
      have h1 := house_mul_le ((((i + 1 : ℕ) : ℤ) : F)) (((matrixSubmoduleZMod.coeff (i + 1)).coeff m : 𝓞 F) : F)
      rw [hk] at h1
      have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have hmax : max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((matrixSubmoduleZMod.coeff (i + 1)).coeff m : 𝓞 F) : F))) ≤
          ((i : ℝ) + 1) * max 1 (house (((matrixSubmoduleZMod.coeff (i + 1)).coeff m : 𝓞 F) : F)) :=
        max_le (one_le_mul_of_one_le_of_one_le hi1 (le_max_left _ _))
          (h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
      have differentiableOnEqExp : Real.log ((i : ℝ) + 1) ≤ N := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (i : ℝ) + 1 by positivity)
        have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        linarith
      rw [hc]
      calc Real.log (max 1 (house ((((i + 1 : ℕ) : ℤ) : F) * (((matrixSubmoduleZMod.coeff (i + 1)).coeff m : 𝓞 F) : F))))
          ≤ Real.log (((i : ℝ) + 1) * max 1 (house (((matrixSubmoduleZMod.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
            Real.log_le_log (by positivity) hmax
        _ = Real.log ((i : ℝ) + 1) + Real.log (max 1 (house (((matrixSubmoduleZMod.coeff (i + 1)).coeff m : 𝓞 F) : F))) :=
            Real.log_mul (by positivity) (by positivity)
        _ ≤ Λ + N := by linarith [rangeConst (i + 1) m]
    · have hz : (matrixSubmoduleZMod.coeff (i + 1)).coeff m = 0 := by
        rw [coeff_eq_zero_of_natDegree_lt (by rw [hSubMemIdeal.deg]; omega)]
        simp
      rw [hz, mul_zero]
      have h0 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) ≤ 0 := by
        have := modularFormCard.logHeightEqLog_2 (F := F) (c := 0) (by norm_num)
        have h2 : house ((0 : 𝓞 F) : F) = 0 := by
          have := house_intCast (K := F) 0
          simpa using this
        rw [h2, max_eq_left zero_le_one, Real.log_one]
      linarith
  have hDerivativeIdentity_13 : (derivative matrixSubmoduleZMod).natDegree ≤ N :=
    (natDegree_derivative_le _).trans (by rw [hSubMemIdeal.deg]; omega)
  have hDerivativeEqBy : ∀ i, ((derivative matrixSubmoduleZMod).coeff i).totalDegree ≤ a * N := by
    intro i
    rw [derivativeEqMvPolynomial]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    by_cases hi : i + 1 ≤ N
    · by_cases h0 : matrixSubmoduleZMod.coeff (i + 1) = 0
      · simp [h0]
      · rw [(hSubMemIdeal.hom (i + 1) hi).totalDegree h0]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hSubMemIdeal.deg]; omega)]
      simp
  have houseCoeff := hs a N d F hd matrixSubmoduleZMod (derivative matrixSubmoduleZMod) (Λ + N) (by positivity) hSubMemIdeal hDerivativeIdentity_13 hDerivativeEqBy
    (fun i m => (rangeConst i m).trans (by linarith)) hH
  have hFinrankBoundEqMvPolynomial : finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod)) = MvPolynomial.map (algebraMap (𝓞 F) F) R := by
    rw [Polynomial.derivative_map]
    exact (hr _ _ _ matrixSubmoduleZMod _ hSubMemIdeal.monic).symm
  set r1 := MvPolynomial.eval ![0, 1] R with hr1
  set r2 := MvPolynomial.eval ![z 0, z 2] R with hr2Impl
  have hR1Distinct : r1 ≠ 0 := by
    intro h
    apply h01Impl
    rw [hFinrankBoundEqMvPolynomial]
    have := mvPolynomialIdentity_381 (algebraMap (𝓞 F) F) R 0 1
    rw [← hr1, h, map_zero, map_one] at this
    exact this.symm
  have hR2Distinct : r2 ≠ 0 := by
    intro h
    apply hxz
    rw [hFinrankBoundEqMvPolynomial]
    have := mvPolynomialIdentity_381 (algebraMap (𝓞 F) F) R (z 0) (z 2)
    rw [← hr2Impl, h, map_zero] at this
    exact this.symm
  have hzneImpl : ∀ u : 𝓞 F, u ≠ 0 → Algebra.norm ℤ u ≠ 0 := fun u hu => Algebra.norm_ne_zero_iff.2 hu
  refine ⟨E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))), ?_,
    dvd_mul_right _ _, ?_, ?_⟩
  · exact mul_ne_zero hMap_3 (mul_ne_zero (hzneImpl _ hx0) (mul_ne_zero (hzneImpl _ hm0)
      (mul_ne_zero (hzneImpl _ hR1Distinct) (hzneImpl _ hR2Distinct))))
  ·
    have hnorm : ∀ u : 𝓞 F, intLogHeight (Algebra.norm ℤ u) ≤ d * Real.log (max 1 (house (u : F))) := by
      intro u
      have := modularFormCard.normLeFinrank u
      rw [hd] at this
      exact this
    have hB : ∀ m, Real.log (max 1 (house ((R.coeff m : 𝓞 F) : F))) ≤ cr a N d * (1 + (Λ + N)) := houseCoeff
    have hByIdentity_494 : ∀ i, Real.log (max 1 (house (((![0, 1] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ 2 := by
      intro i
      fin_cases i
      · have := modularFormCard.logHeightEqLog_2 (F := F) (c := 0) (by norm_num)
        simp only [Int.cast_zero] at this
        exact this
      · have := modularFormCard.logHeightEqLog_2 (F := F) (c := 1) (by norm_num)
        simp only [Int.cast_one] at this
        exact this
    have hByIdentity_642 : ∀ i, Real.log (max 1 (house (((![z 0, z 2] : Fin 2 → 𝓞 F) i : 𝓞 F) : F))) ≤ L := by
      intro i
      fin_cases i
      · exact hz0Impl
      · exact hz2
    have e1 := hnorm (z 0)
    have e2 := hnorm m0
    have e3Impl := hnorm r1
    have e4 := hnorm r2
    have f3Impl := logBound_290 hRh hB ![0, 1] hByIdentity_494
    have f4 := logBound_290 hRh hB ![z 0, z 2] hByIdentity_642
    have hLogEqLogNonneg_3 : Real.log ((D : ℝ) + 1) ≤ D := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (D : ℝ) + 1 by positivity)
      linarith
    have hDle : (D : ℝ) ≤ a * N ^ 2 := by
      have : D ≤ a * N ^ 2 := by
        rw [hD]
        calc N * (a * (N - 1)) ≤ N * (a * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = a * N ^ 2 := by ring
      exact_mod_cast this
    have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hc0 : (0 : ℝ) ≤ cr a N d := Nat.cast_nonneg _
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have g1 : (d : ℝ) * Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ d * L := mul_le_mul_of_nonneg_left hz0Impl hd0Impl
    have g2 : (d : ℝ) * Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ d * Λ := mul_le_mul_of_nonneg_left hcmImpl hd0Impl
    have continuousLinearMapInProof : (d : ℝ) * Real.log (max 1 (house ((r1 : 𝓞 F) : F))) ≤
        d * (D + 2 * cr a N d * (1 + (Λ + N)) / 2 + D * 2) := by
      refine mul_le_mul_of_nonneg_left (f3Impl.trans ?_) hd0Impl
      linarith
    have subgroupInProof_2 : (d : ℝ) * Real.log (max 1 (house ((r2 : 𝓞 F) : F))) ≤
        d * (D + cr a N d * (1 + (Λ + N)) + D * L) := by
      refine mul_le_mul_of_nonneg_left (f4.trans ?_) hd0Impl
      linarith
    have s1 : (d : ℝ) * (D * L) ≤ d * (a * N ^ 2 * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDle hL) hd0Impl
    have s2 : (d : ℝ) * (cr a N d * (1 + (Λ + N))) ≤ d * (cr a N d * ((N + 1) * (1 + Λ))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) hd0Impl
      nlinarith
    have hsplit : intLogHeight (E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)))) ≤
        intLogHeight E₃ + (intLogHeight (Algebra.norm ℤ (z 0)) + (intLogHeight (Algebra.norm ℤ m0) + (intLogHeight (Algebra.norm ℤ r1) +
          intLogHeight (Algebra.norm ℤ r2)))) := by
      have k1Impl := modularFormCard.arithmeticBound E₃ (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)))
      have k2Impl := modularFormCard.arithmeticBound (Algebra.norm ℤ (z 0)) (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))
      have k3 := modularFormCard.arithmeticBound (Algebra.norm ℤ m0) (Algebra.norm ℤ r1 * Algebra.norm ℤ r2)
      have k4 := modularFormCard.arithmeticBound (Algebra.norm ℤ r1) (Algebra.norm ℤ r2)
      linarith
    have complexInProof_9 : ((arithmeticAbelianHeights_9 cr a N d : ℕ) : ℝ) = d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) := by
      have h : arithmeticAbelianHeights_9 cr a N d = d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) := rfl
      rw [h]
      push_cast
      ring
    rw [complexInProof_9]
    have t1 : 0 ≤ (d : ℝ) * D * Λ := mul_nonneg (mul_nonneg hd0Impl hD0) hΛ
    have t2 : 0 ≤ (d : ℝ) * L := mul_nonneg hd0Impl hL
    have hsum := add_le_add (e1.trans g1) (add_le_add (e2.trans g2) (add_le_add (e3Impl.trans continuousLinearMapInProof) (e4.trans subgroupInProof_2)))
    have hfin : (d : ℝ) * L + ((d : ℝ) * Λ + ((d : ℝ) * (D + 2 * cr a N d * (1 + (Λ + N)) / 2 + D * 2) +
        (d : ℝ) * (D + cr a N d * (1 + (Λ + N)) + D * L))) ≤
        d * (1 + 4 * D + 2 * (cr a N d * (N + 1))) * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L := by
      nlinarith [t1, t2, s1, s2, hd0Impl]
    linarith [hsplit, hsum, hfin]
  · intro p _ σ hFinrankEqBy
    haveI : Nontrivial (WittVector p (PrimeFieldClosure p)) := (isReducedIdeal : WittVector p (PrimeFieldClosure p) →+* PrimeFieldClosure p).domain_nontrivial
    have hnd : ∀ u : 𝓞 F, Algebra.norm ℤ u ∣
        E₃ * (Algebra.norm ℤ (z 0) * (Algebra.norm ℤ m0 * (Algebra.norm ℤ r1 * Algebra.norm ℤ r2))) →
        isReducedIdeal (σ u) ≠ 0 :=
      fun u hu => valueNeZero_161 σ u fun h => hFinrankEqBy (h.trans hu)
    have hred : finrankBound (subringSubfield σ matrixSubmoduleZMod) (derivative (subringSubfield σ matrixSubmoduleZMod)) = MvPolynomial.map (isReducedIdeal.comp σ) R := by
      have he : subringSubfield σ matrixSubmoduleZMod = matrixSubmoduleZMod.map (MvPolynomial.map (isReducedIdeal.comp σ)) := by
        rw [subringSubfield, Polynomial.map_map]
        congr 1
        ext <;> simp
      rw [he, Polynomial.derivative_map]
      exact (hr _ _ _ matrixSubmoduleZMod _ hSubMemIdeal.monic).symm
    refine ⟨mvPolynomialInProof_682 hSubMemIdeal σ, ?_, ?_, hnd _ ?_, hnd _ ?_, fun q => ?_⟩
    · rw [hred]
      have := mvPolynomialIdentity_381 (isReducedIdeal.comp σ) R 0 1
      rw [map_zero, map_one] at this
      rw [← this]
      exact hnd r1 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_right _ _) _) _) _)
    · rw [hred]
      intro h
      exact hnd r2 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_left _ _) _) _) _) ((mvPolynomialIdentity_381 (isReducedIdeal.comp σ) R (z 0) (z 2)).trans h)
    · exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
    · rw [aevalIdentity_31]
      have := mvPolynomialIdentity_173 σ z (matrixZMod matrixSubmoduleZMod m0 q)
      rw [hrel q, map_zero] at this
      exact this.symm

end Arithmetic.D
