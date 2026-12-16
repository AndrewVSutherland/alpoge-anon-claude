import P.NumberFieldHouses.IntegralPointsAllDegrees.LogLeAdd
import P.NumberFieldHouses.IntegralPointsAllDegrees.Arithmetic

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Polynomial Arithmetic.D Arithmetic.D.PhaseSurjectiveSurjectivePhaseData Arithmetic.D.PairFilterLogUpdateCommData

variable {F : Type} [Field F] [NumberField F]

theorem polynomialEqCoeff {a N : ℕ} {G : (subringInProof_4 F)[X]} {α β : F} {lam : subringInProof_4 F} (hD : DataImpl a N G α β lam)
    {m : 𝓞 F} (hm0 : m ≠ 0) {B ℓ : ℝ} (hB : 0 ≤ B) (hℓ : 0 ≤ ℓ) (hmBImpl : Arithmetic.modularFormCard.varLocalHeight m ≤ B)
    (polynomialEval_19 : ∀ i e, ∃ y : 𝓞 F, (y : F) = m * (G.coeff i).coeff e ∧ Arithmetic.modularFormCard.varLocalHeight y ≤ B)
    (houseInProof_14 : ∀ e, ∃ y : 𝓞 F, (y : F) = m * lam.coeff e ∧ Arithmetic.modularFormCard.varLocalHeight y ≤ B)
    (houseInProof_11 : ∃ y : 𝓞 F, (y : F) = m * α ∧ Arithmetic.modularFormCard.varLocalHeight y ≤ B)
    (houseInProof_10 : ∃ y : 𝓞 F, (y : F) = m * β ∧ Arithmetic.modularFormCard.varLocalHeight y ≤ B)
    (j : ℕ) (hj : Real.log (1 + j) ≤ ℓ) :
    ∃ (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (mvPolynomialInProof_1024 : MvPolynomial (Fin 2) (𝓞 F)),
      subringInProof_40 matrixSubmoduleZMod = G.map (subringInProof_72 (m : F) (j : F) : subringInProof_4 F →+* subringInProof_4 F) ∧
      MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod ∧ DataImpl a N (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F) (mvPolynomialInProof_1024.map (algebraMap (𝓞 F) F)) ∧
      (∀ i e, Arithmetic.modularFormCard.varLocalHeight ((matrixSubmoduleZMod.coeff i).coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ)) ∧
      (∀ i e, Arithmetic.modularFormCard.varLocalHeight (((derivative matrixSubmoduleZMod).coeff i).coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ) + N) ∧
      Arithmetic.modularFormCard.varLocalHeight α₁ ≤ (a + 1) * (N + 1) * (1 + B + ℓ) ∧ Arithmetic.modularFormCard.varLocalHeight β₁ ≤ (a + 1) * (N + 1) * (1 + B + ℓ) ∧
      ∀ e, Arithmetic.modularFormCard.varLocalHeight (mvPolynomialInProof_1024.coeff e) ≤ (a + 1) * (N + 1) * (1 + B + ℓ) := by
  classical
  set R := (algebraMap (𝓞 F) F).range with hSubmoduleConditionEqMaxSubmodule
  set M : ℝ := (a + 1) * (N + 1) * (1 + B + ℓ) with hMdefImpl
  have ha := hD.a1
  have hN := hD.N2
  have isHomogeneousGt : (m : F) ≠ 0 := by exact_mod_cast hm0
  have hLogIdentity_397 : Real.log (max 1 (house (m : F))) ≤ B := hmBImpl
  have subgroupInProof_125 : ∀ i e, Real.log (max 1 (house ((m : F) * (G.coeff i).coeff e))) ≤ B := fun i e => by
    obtain ⟨y, hy, hl⟩ := polynomialEval_19 i e
    rw [← hy]
    exact hl
  have hLogIdentity_367 : ∀ e, Real.log (max 1 (house ((m : F) * lam.coeff e))) ≤ B := fun e => by
    obtain ⟨y, hy, hl⟩ := houseInProof_14 e
    rw [← hy]
    exact hl
  have hSubringIdentity_3 : ∀ i e, (m : F) * (G.coeff i).coeff e ∈ R := fun i e => by
    obtain ⟨y, hy, -⟩ := polynomialEval_19 i e
    exact ⟨y, hy⟩
  have hLamEqBy_15 : ∀ e, (m : F) * lam.coeff e ∈ R := fun e => by
    obtain ⟨y, hy, -⟩ := houseInProof_14 e
    exact ⟨y, hy⟩
  obtain ⟨houseInProof_15, hMulHeightIdentity, hLogHeightIdentity_7⟩ := houseInProof_11
  obtain ⟨houseInProof_13, hInrIdentity_7, hPowEqMulBound⟩ := houseInProof_10
  have hR1 : (1 : ℝ) ≤ (a + 1) * (N + 1) := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a),
    (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hMBound_8 : 1 + B + ℓ ≤ M := by rw [hMdefImpl]; nlinarith
  have hM0Impl : 0 ≤ M := by linarith
  have hcz : ∀ e, (0 : subringInProof_4 F).coeff e = 0 := fun e => by simp
  have hMvPolynomialIdentity_41 : ∀ e, (0 : MvPolynomial (Fin 2) (𝓞 F)).coeff e = 0 := fun e => by simp
  have encodeInProof_9 : G.coeff N = 1 := by
    have := hD.form.monic.coeff_natDegree
    rwa [hD.form.deg] at this
  have hBallMembership_3 : ∀ i, (G.map (subringInProof_72 (m : F) (j : F) : subringInProof_4 F →+* subringInProof_4 F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    intro i
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | hi | hi
    · have h := mvPolynomialMembership_34 (G.coeff i) m j 0 (fun e _ => hSubringIdentity_3 i e) (fun e he => by
        have hw := hD.form.hom i hi.le (MvPolynomial.mem_support_iff.1 he)
        rw [finsuppEqAdd_2] at hw
        have hk : 1 ≤ e 0 + e 1 := by
          rw [hw]
          exact Nat.mul_pos (by omega) (by omega)
        omega)
      rwa [pow_zero, map_one, one_mul] at h
    · rw [hi, encodeInProof_9, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero]
      exact Subring.zero_mem _
  obtain ⟨matrixSubmoduleZMod, hLe_48⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (hBallMembership_3 i))
  have hSubringIdentity_6 : subringInProof_40 matrixSubmoduleZMod = G.map (subringInProof_72 (m : F) (j : F) : subringInProof_4 F →+* subringInProof_4 F) := hLe_48
  obtain ⟨mvPolynomialInProof_1024, hLogEqLogBound⟩ := RingHom.mem_range.1
    (mvPolynomialMembership_34 lam m j 2 (fun e _ => hLamEqBy_15 e) (fun e _ => by omega))
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem ⟨houseInProof_15, hMulHeightIdentity⟩ (R.mul_mem (natCast_mem R j) ⟨houseInProof_13, hInrIdentity_7⟩))
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have dataLam : DataImpl a N (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (houseInProof_13 : F) (mvPolynomialInProof_1024.map (algebraMap (𝓞 F) F)) := by
    rw [hSubringIdentity_6, hLogEqLogBound, hα₁', hInrIdentity_7]
    exact dataSubring hD isHomogeneousGt (j : F)
  have hSubMemIdeal : MvPolynomialMonicMonicWittVectorData a N matrixSubmoduleZMod := monicMvPolynomial RingOfIntegers.coe_injective (SubfieldWittVectorCondition.monicDeg_2 dataLam.form)
  have hCoeffIdentity_39 : ∀ i e, (((matrixSubmoduleZMod.coeff i).coeff e : 𝓞 F) : F) =
      ((G.map (subringInProof_72 (m : F) (j : F) : subringInProof_4 F →+* subringInProof_4 F)).coeff i).coeff e := by
    intro i e
    rw [← hSubringIdentity_6, Polynomial.coeff_map, MvPolynomial.coeff_map]
  have hBaseMembership : ∀ i e, Arithmetic.modularFormCard.varLocalHeight ((matrixSubmoduleZMod.coeff i).coeff e) ≤ M := by
    intro i e
    unfold Arithmetic.modularFormCard.varLocalHeight
    rw [hCoeffIdentity_39, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have hn1 : 1 ≤ a * (N - i) + 0 := by
        have h1 : 1 ≤ N - i := by omega
        have h2 := Nat.mul_le_mul ha h1
        omega
      have h := logLeAdd_15 (hD.form.hom i hi.le) (m : F) j 0 hn1 hB hℓ hLogIdentity_397
        (subgroupInProof_125 i) hj e
      rw [pow_zero, map_one, one_mul] at h
      refine h.trans ?_
      have hn : ((a * (N - i) : ℕ) : ℝ) ≤ (a + 1) * (N + 1) := by
        have : a * (N - i) ≤ (a + 1) * (N + 1) :=
          Nat.mul_le_mul (Nat.le_succ a) ((Nat.sub_le N i).trans (Nat.le_succ N))
        exact_mod_cast this
      have hn0Impl : (0 : ℝ) ≤ ((a * (N - i) : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at hn hn0Impl ⊢
      rw [hMdefImpl]
      nlinarith
    · have hle : house (((subringInProof_72 (m : F) (j : F)) (G.coeff i)).coeff e) ≤ 1 := by
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hD.form.deg]; exact hi), map_zero, hcz,
            houseEqZero]
          exact zero_le_one
        · rw [← hi, encodeInProof_9, map_one, MvPolynomial.coeff_one]
          split_ifs
          · rw [houseEqOne]
          · rw [houseEqZero]
            exact zero_le_one
      rw [logEqZero_4 hle]
      exact hM0Impl
  have hLogEqBy_24 : ∀ e, Arithmetic.modularFormCard.varLocalHeight (mvPolynomialInProof_1024.coeff e) ≤ M := by
    intro e
    unfold Arithmetic.modularFormCard.varLocalHeight
    have hce : ((mvPolynomialInProof_1024.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * subringInProof_72 (m : F) (j : F) lam).coeff e := by
      rw [← hLogEqLogBound, MvPolynomial.coeff_map]
    rw [hce]
    have h := logLeAdd_15 hD.hlam (m : F) j 2 (by omega) hB hℓ hLogIdentity_397 hLogIdentity_367 hj e
    refine h.trans ?_
    have e1 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub ha]; simp
    rw [e1]
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h2 : (a : ℝ) - 1 + (a - 1 + 2) * B + (a - 1) * ℓ ≤ (a + 1) * (1 + B + ℓ) := by nlinarith
    have h3 : (a + 1 : ℝ) * (1 + B + ℓ) ≤ M := by
      rw [hMdefImpl]
      have : (0 : ℝ) ≤ (a + 1) * N * (1 + B + ℓ) := by positivity
      nlinarith
    push_cast
    linarith
  have hLogEqBy_14 : Arithmetic.modularFormCard.varLocalHeight α₁ ≤ M := by
    unfold Arithmetic.modularFormCard.varLocalHeight
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (ℓ + B) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring, ← hMulHeightIdentity, ← hInrIdentity_7]
      calc house ((houseInProof_15 : F) + (j : F) * (houseInProof_13 : F)) ≤ house (houseInProof_15 : F) + house (j : F) * house (houseInProof_13 : F) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ Real.exp B + j * Real.exp B := by
            rw [houseEqN]
            exact add_le_add (houseLeExp_2 hLogHeightIdentity_7) (mul_le_mul_of_nonneg_left (houseLeExp_2 hPowEqMulBound)
              (Nat.cast_nonneg _))
        _ = (1 + j) * Real.exp B := by ring
        _ ≤ Real.exp ℓ * Real.exp B :=
            mul_le_mul_of_nonneg_right ((Real.log_le_iff_le_exp (by positivity)).1 hj) (Real.exp_pos _).le
        _ = Real.exp (ℓ + B) := (Real.exp_add _ _).symm
    refine (logLeB_2 (by positivity) h).trans ?_
    linarith
  have hLogEqBy_3 : Arithmetic.modularFormCard.varLocalHeight houseInProof_13 ≤ M := by linarith
  have hDb : ∀ i e, Arithmetic.modularFormCard.varLocalHeight (((derivative matrixSubmoduleZMod).coeff i).coeff e) ≤ M + N := by
    intro i e
    unfold Arithmetic.modularFormCard.varLocalHeight
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    rw [derivativeEqMvPolynomial, MvPolynomial.coeff_C_mul]
    by_cases hi : i + 1 ≤ N
    · have h1 : house (((((i : 𝓞 F) + 1) * (matrixSubmoduleZMod.coeff (i + 1)).coeff e : 𝓞 F) : F)) ≤ Real.exp (M + N) := by
        have e1 : ((((i : 𝓞 F) + 1) * (matrixSubmoduleZMod.coeff (i + 1)).coeff e : 𝓞 F) : F) =
            ((i + 1 : ℕ) : F) * (((matrixSubmoduleZMod.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
          push_cast
          ring
        rw [e1]
        refine (house_mul_le _ _).trans ?_
        rw [houseEqN, Real.exp_add, mul_comm (Real.exp M)]
        refine mul_le_mul ?_ (houseLeExp_2 (hBaseMembership (i + 1) e)) (house_nonneg _) (Real.exp_pos _).le
        calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
          _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
      exact logLeB_2 (by positivity) h1
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hSubMemIdeal.deg]; omega), hMvPolynomialIdentity_41, mul_zero]
      have h0 : house (((0 : 𝓞 F) : F)) = 0 := by
        rw [show ((0 : 𝓞 F) : F) = 0 by norm_cast, houseEqZero]
      rw [h0, max_eq_left zero_le_one, Real.log_one]
      positivity
  exact ⟨matrixSubmoduleZMod, α₁, houseInProof_13, mvPolynomialInProof_1024, hSubringIdentity_6, hSubMemIdeal, dataLam, hBaseMembership, hDb, hLogEqBy_14, hLogEqBy_3, hLogEqBy_24⟩

end Arithmetic.AllDegreesForm
