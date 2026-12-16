import P.AbcPolynomialMethod.CurveHouseBounds.AbcStatementLeLog

noncomputable section

namespace ExplicitBounds.CurvesImpl

open NumberField Polynomial Module ArithmeticProofFramework Arithmetic Arithmetic.D ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section
variable {F : Type} [Field F] [NumberField F]

def arithmeticInProof_77 (a N d : ℕ) : ℕ := d + N * (a * (N - 1))

def arithmeticInProof_73 (a N d : ℕ) : ℕ := (a * N + 2) * (arithmeticInProof_77 a N d + d + 2)

def arithmeticInProof_33 (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cr a N d * (1 + N + arithmeticInProof_73 a N d) + 1 + arithmeticInProof_77 a N d + arithmeticInProof_73 a N d

private theorem addLeMul_16 {a N d n c j : ℕ} (hn : n ≤ a * N) (hc : 1 + n + c ≤ a * N + 2)
    (hj : j ≤ arithmeticInProof_77 a N d) {X : ℝ} (hX : 1 ≤ X) :
    (n : ℝ) + (1 + n + c) * (d * X) + n * j ≤ arithmeticInProof_73 a N d * X := by
  have key : n + (1 + n + c) * d + n * arithmeticInProof_77 a N d ≤ arithmeticInProof_73 a N d := by
    have h1 := Nat.mul_le_mul_right d hc
    have h2 := Nat.mul_le_mul_right (arithmeticInProof_77 a N d) hn
    unfold arithmeticInProof_73
    nlinarith
  have keyImpl : (n : ℝ) + (1 + n + c) * d + n * arithmeticInProof_77 a N d ≤ arithmeticInProof_73 a N d := by
    exact_mod_cast key
  have hj' : (j : ℝ) ≤ arithmeticInProof_77 a N d := by exact_mod_cast hj
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have e1 : (n : ℝ) ≤ n * X := le_mul_of_one_le_right hn0Impl hX
  have e2 : (n : ℝ) * j ≤ n * arithmeticInProof_77 a N d * X :=
    (mul_le_mul_of_nonneg_left hj' hn0Impl).trans (le_mul_of_one_le_right (by positivity) hX)
  calc (n : ℝ) + (1 + n + c) * (d * X) + n * j
      ≤ (n + (1 + n + c) * d + n * arithmeticInProof_77 a N d) * X := by nlinarith
    _ ≤ arithmeticInProof_73 a N d * X := mul_le_mul_of_nonneg_right keyImpl (by linarith)

private theorem logLeAdd_25 {a N : ℕ}
    {matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvPolynomialMonicMonicWittVectorData_2 a N matrixSubmoduleZMod) {L : ℝ} (hL : 0 ≤ L)
    (logMax_19 : ∀ i e, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff e : 𝓞 F) : F))) ≤ L) (i e) :
    Real.log (max 1 (house ((((derivative matrixSubmoduleZMod).coeff i).coeff e : 𝓞 F) : F))) ≤ N + L := by
  rw [derivativeEqMvPolynomial, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · refine logLeB_2 (by positivity) ?_
    have e1 : ((((i : 𝓞 F) + 1) * (matrixSubmoduleZMod.coeff (i + 1)).coeff e : 𝓞 F) : F) =
        ((i + 1 : ℕ) : F) * (((matrixSubmoduleZMod.coeff (i + 1)).coeff e : 𝓞 F) : F) := by
      push_cast
      ring
    rw [e1, Real.exp_add]
    refine (house_mul_le _ _).trans (mul_le_mul ?_ (xLeExp_3 (logMax_19 (i + 1) e))
      (house_nonneg _) (Real.exp_pos _).le)
    rw [houseEqN]
    calc ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hi
      _ ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.natDegree_eq]; omega)]
    refine (logEqZero_4 ?_).trans_le (by positivity)
    simp [houseEqZero]

private theorem oneLeLog_10 (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F) :
    ∃ m : ℕ, 1 ≤ m ∧
      Real.log m ≤ finrank ℚ F * (supportCoeff_3 G + hP lam + AbcStatement.ht α + AbcStatement.ht β) ∧
      (∀ i e, (m : F) * (G.coeff i).coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (∀ e, (m : F) * lam.coeff e ∈ (algebraMap (𝓞 F) F).range) ∧
      (m : F) * α ∈ (algebraMap (𝓞 F) F).range ∧ (m : F) * β ∈ (algebraMap (𝓞 F) F).range := by
  classical
  obtain ⟨m₁, hm₁, hy₁, hl₁⟩ := logPos_15
    (G.support.sigma fun i => (G.coeff i).support) fun p => (G.coeff p.1).coeff p.2
  obtain ⟨m₂, hm₂, hy₂, hl₂⟩ := logPos_15 lam.support lam.coeff
  obtain ⟨m₃, hMulIdentity_18, hOneStrictBound_7, wrapInProof⟩ := logPos_15 Finset.univ ![α, β]
  set R := (algebraMap (𝓞 F) F).range
  have hR (k n : ℕ) (x : F) (h : ∃ y : 𝓞 F, (y : F) = n * x) : ((k * n : ℕ) : F) * x ∈ R := by
    rw [Nat.cast_mul, mul_assoc]
    exact R.mul_mem (natCast_mem R k) (RingHom.mem_range.2 h)
  refine ⟨m₂ * m₃ * m₁, Nat.mul_pos (Nat.mul_pos hm₂ hMulIdentity_18) hm₁, ?_, fun i e => ?_, fun e => ?_,
    ?_, ?_⟩
  · have e₁ : ∑ p ∈ G.support.sigma (fun i => (G.coeff i).support),
        (finrank ℚ F : ℝ) * AbcStatement.ht ((G.coeff p.1).coeff p.2) = finrank ℚ F * supportCoeff_3 G := by
      rw [Finset.sum_sigma, supportCoeff_3, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hP, Finset.mul_sum]
    have e₂ : ∑ e ∈ lam.support, (finrank ℚ F : ℝ) * AbcStatement.ht (lam.coeff e) =
        finrank ℚ F * hP lam := by
      rw [hP, Finset.mul_sum]
    have e₃ : ∑ i : Fin 2, (finrank ℚ F : ℝ) * AbcStatement.ht (![α, β] i) =
        finrank ℚ F * (AbcStatement.ht α + AbcStatement.ht β) := by
      simp [Fin.sum_univ_two, mul_add]
    rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    linarith only [e₁ ▸ hl₁, e₂ ▸ hl₂, e₃ ▸ wrapInProof]
  · by_cases he : (G.coeff i).coeff e = 0
    · rw [he, mul_zero]
      exact R.zero_mem
    refine hR _ _ _ (hy₁ ⟨i, e⟩ (Finset.mem_sigma.2 ⟨Polynomial.mem_support_iff.2 fun h =>
      he (by rw [h]; rfl), MvPolynomial.mem_support_iff.2 he⟩))
  · by_cases he : e ∈ lam.support
    · rw [show m₂ * m₃ * m₁ = m₃ * m₁ * m₂ by ring]
      exact hR _ _ _ (hy₂ e he)
    · rw [MvPolynomial.notMem_support_iff.1 he, mul_zero]
      exact R.zero_mem
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 0) (hOneStrictBound_7 0 (Finset.mem_univ _))
  · rw [show m₂ * m₃ * m₁ = m₂ * m₁ * m₃ by ring]
    simpa using hR (m₂ * m₁) m₃ (![α, β] 1) (hOneStrictBound_7 1 (Finset.mem_univ _))

end

theorem polynomialEqCoeff :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F), DataImpl a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      AbcStatement.ht t ≤ (arithmeticInProof_33 factorialInProof_14) a N d * abcStatementLam G α β lam ∨
      ∃ (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (mvPolynomialInProof_1024 : MvPolynomial (Fin 2) (𝓞 F))
        (s' t' : F),
        MvPolynomialMonicMonicWittVectorData_2 a N matrixSubmoduleZMod ∧
        DataImpl a N (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F) (mvPolynomialInProof_1024.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤
          (arithmeticInProof_33 factorialInProof_14) a N d * abcStatementLam G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (arithmeticInProof_33 factorialInProof_14) a N d *
          abcStatementLam G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (arithmeticInProof_33 factorialInProof_14) a N d *
          abcStatementLam G α β lam ∧
        (∀ m, Real.log (max 1 (house ((mvPolynomialInProof_1024.coeff m : 𝓞 F) : F))) ≤
          (arithmeticInProof_33 factorialInProof_14) a N d * abcStatementLam G α β lam) ∧
        MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 ∧
        MvPolynomial.eval ![1, t'] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 ∧
        (subringInProof_40 matrixSubmoduleZMod).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
        AbcStatement.ht t ≤ AbcStatement.ht t' + (arithmeticInProof_33 factorialInProof_14) a N d * abcStatementLam G α β lam ∧
        AbcStatement.ht t' ≤ AbcStatement.ht t + (arithmeticInProof_33 factorialInProof_14) a N d * abcStatementLam G α β lam ∧
        ∀ w : InfinitePlace F, w t' ≤ 2 := by
  intro a N d F _ _ hd G α β lam hD s t hst
  set X := abcStatementLam G α β lam with hAlgebraMapEqEval
  set J := arithmeticInProof_77 a N d with hJdef
  set K0 := arithmeticInProof_73 a N d with spaceDetIdentity
  set cm := (arithmeticInProof_33 factorialInProof_14 a N d : ℝ) with arithmeticFactorial_2
  set cr := (factorialInProof_14 a N d : ℝ) with factorialInProof_192
  have hN := hD.N2
  have ha := hD.a1
  have hsum : supportCoeff_3 G + hP lam + AbcStatement.ht α + AbcStatement.ht β ≤ X := by
    simp only [hAlgebraMapEqEval, abcStatementLam]
    linarith [logNonneg F]
  have hX1 : 1 ≤ X := by
    simp only [hAlgebraMapEqEval, abcStatementLam]
    linarith [supportCoeffNonneg_2 G, valueNonneg_107 lam, valueNonneg_2 α, valueNonneg_2 β, logNonneg F]
  have hClosedBallMembership : 0 ≤ X := by linarith
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hcmImpl : cm = cr * (1 + N + K0) + 1 + J + K0 := by
    simp only [arithmeticFactorial_2, factorialInProof_192, arithmeticInProof_33, hJdef, spaceDetIdentity]
    push_cast
    ring
  have hCastNonnegIdentity_3 : 0 ≤ cr := Nat.cast_nonneg _
  have hCastNonnegIdentity_18 : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have hJ0Impl : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hAddEqMulNonneg_7 : 0 ≤ cr * (1 + N + K0) := by positivity
  have hArithmeticEqBy_2 : (K0 : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ hClosedBallMembership
    linarith
  have hArithmeticEqBy_3 : (J : ℝ) * X ≤ cm * X := by
    refine mul_le_mul_of_nonneg_right ?_ hClosedBallMembership
    linarith
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hLogEqLogNonneg_9 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases ht0Impl : t = 0
  · left
    rw [ht0Impl, valueEqZero_19]
    exact mul_nonneg (by positivity) hClosedBallMembership
  have hMvPolynomialAlgebraMap := finrankBoundDerivative hD.form
  obtain ⟨j, hjle, hqjImpl, hwjImpl⟩ := logBound_8 t⁻¹
    (MvPolynomial.aeval (![Polynomial.X, 1] : Fin 2 → F[X]) (finrankBound G (derivative G)))
    (valueNeZero_80 hMvPolynomialAlgebraMap (finrankBoundNeZero hD))
  have hjJImpl : j ≤ J := hjle.trans (by
    rw [hd, hJdef, arithmeticInProof_77]
    exact Nat.add_le_add_left (natDegreeLeN_3 hMvPolynomialAlgebraMap) _)
  have hMvPolynomialDistinct_5 : MvPolynomial.eval ![-(j : F), 1] (finrankBound G (derivative G)) ≠ 0 := by
    rwa [evalEqMvPolynomial] at hqjImpl
  have hjR : (j : ℝ) ≤ J := by exact_mod_cast hjJImpl
  have hLogIdentity_164 : (j : ℝ) * Real.log 2 ≤ J * X :=
    mul_le_mul hjR (hLogIdentity_3.trans hX1) hLogEqLogNonneg_9 hJ0Impl
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) :=
    Fintype.card_pos_iff.1 (by rw [Embeddings.card]; exact Module.finrank_pos)
  have hu0 : t⁻¹ + (j : F) ≠ 0 := by
    intro h0
    have h := hwjImpl (InfinitePlace.mk φ)
    rw [h0, map_zero] at h
    norm_num at h
  have hjtImpl : 1 + (j : F) * t ≠ 0 := by
    have e : 1 + (j : F) * t = t * (t⁻¹ + j) := by rw [mul_add, mul_inv_cancel₀ ht0Impl]; ring
    rw [e]
    exact mul_ne_zero ht0Impl hu0
  have hAddIdentity_43 : t / (1 + (j : F) * t) = (t⁻¹ + (j : F))⁻¹ := by
    field_simp
  have hw' : ∀ w : InfinitePlace F, w (t / (1 + (j : F) * t)) ≤ 2 := by
    intro w
    rw [hAddIdentity_43, map_inv₀]
    calc (w (t⁻¹ + (j : F)))⁻¹ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (hwjImpl w)
      _ = 2 := by norm_num
  have hArithmeticIdentity_5 := (AbsNormFinrankPosTheory.abcStatementIdentity_5 F (t⁻¹ + (j : F))).2.2.1
  have hTraceIdentity_8 := (AbsNormFinrankPosTheory.abcStatementIdentity_5 F t).2.2.1
  have hAbcStatementEqBy_2 : AbcStatement.ht (t / (1 + (j : F) * t)) ≤ AbcStatement.ht t + j * Real.log 2 := by
    rw [hAddIdentity_43, hArithmeticIdentity_5, ← hTraceIdentity_8]
    exact abcStatementBound t⁻¹ j
  have hAbcStatementEqBy_3 : AbcStatement.ht t ≤ AbcStatement.ht (t / (1 + (j : F) * t)) + j * Real.log 2 := by
    rw [hAddIdentity_43, hArithmeticIdentity_5, ← hTraceIdentity_8]
    simpa using abcStatementBound_4 (t⁻¹ + (j : F)) j
  obtain ⟨m, hm1, logInProof_153, hSubringIdentity_3, hLamEqBy_15, hIsIntegralIdentity_9, hIsIntegralEqOfFinite⟩ := oneLeLog_10 G α β lam
  set R := (algebraMap (𝓞 F) F).range
  have hNatCastMemIdentity (n : ℕ) : (n : F) ∈ R := natCast_mem R n
  replace logInProof_153 : Real.log m ≤ d * X :=
    hdR ▸ logInProof_153.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have finsuppSingle_53 (x : F) (hx : AbcStatement.ht x ≤ X) : Real.log (max 1 (house x)) ≤ d * X := by
    obtain ⟨-, -, -, -, h⟩ := logPos_12 x
    rw [hdR] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx hd0Impl)
  have hCoeffMemSubring (i e) : Real.log (max 1 (house ((G.coeff i).coeff e))) ≤ d * X := by
    refine finsuppSingle_53 _ ?_
    by_cases he : (G.coeff i).coeff e = 0
    · rw [he, valueEqZero_19]
      exact hClosedBallMembership
    have hi : i ∈ G.support := Polynomial.mem_support_iff.2 fun h => he (by rw [h]; rfl)
    calc AbcStatement.ht ((G.coeff i).coeff e) ≤ hP (G.coeff i) :=
          Finset.single_le_sum (f := fun e => AbcStatement.ht ((G.coeff i).coeff e))
            (fun _ _ => valueNonneg_2 _) (MvPolynomial.mem_support_iff.2 he)
      _ ≤ supportCoeff_3 G := Finset.single_le_sum (f := fun i => hP (G.coeff i)) (fun _ _ => valueNonneg_107 _) hi
      _ ≤ X := by linarith [valueNonneg_107 lam, valueNonneg_2 α, valueNonneg_2 β]
  have hLamIdentity_10 (e) : Real.log (max 1 (house (lam.coeff e))) ≤ d * X := by
    refine finsuppSingle_53 _ ?_
    by_cases he : e ∈ lam.support
    · calc AbcStatement.ht (lam.coeff e) ≤ hP lam :=
            Finset.single_le_sum (f := fun e => AbcStatement.ht (lam.coeff e)) (fun _ _ => valueNonneg_2 _) he
        _ ≤ X := by linarith [supportCoeffNonneg_2 G, valueNonneg_2 α, valueNonneg_2 β]
    · rw [MvPolynomial.notMem_support_iff.1 he, valueEqZero_19]
      exact hClosedBallMembership
  have hContinuousOnEqMod : Real.log (max 1 (house α)) ≤ d * X :=
    finsuppSingle_53 α (by linarith [supportCoeffNonneg_2 G, valueNonneg_107 lam, valueNonneg_2 β])
  have hCStrictBound : Real.log (max 1 (house β)) ≤ d * X :=
    finsuppSingle_53 β (by linarith [supportCoeffNonneg_2 G, valueNonneg_107 lam, valueNonneg_2 α])
  have isHomogeneousGt : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hExpEqLogLeIffLeExp_3 : (m : ℝ) ≤ Real.exp (d * X) := (Real.log_le_iff_le_exp (by positivity)).1 logInProof_153
  have emptyInProof_10 : MvPolynomialMonicMonicWittVectorData_2 a N G := ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩
  have hG1Impl : G.coeff N = 1 := by
    simpa [hD.form.deg] using hD.form.monic.coeff_natDegree
  have hBallMembership_3 (i) : (G.map (subringInProof_72 (m : F) (j : F) : subringInProof_4 F →+* subringInProof_4 F)).coeff i ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
    rw [coeff_map, RingHom.coe_coe]
    rcases lt_trichotomy i N with hi | rfl | hi
    · have h := mvPolynomialMembership_16 (G.coeff i) m j 0 fun e he => by
        have hk : 1 ≤ e 0 + e 1 :=
          (addEqMul_25 emptyInProof_10 he).2 ▸ Nat.mul_pos (by omega) (by omega)
        obtain ⟨y, hy⟩ := RingHom.mem_range.1
          (R.mul_mem (R.pow_mem (hNatCastMemIdentity m) (e 0 + e 1 - 1)) (hSubringIdentity_3 i e))
        refine ⟨y, ?_⟩
        rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy,
          show e 0 + e 1 + 0 = (e 0 + e 1 - 1) + 1 by omega, pow_succ]
        ring
      rwa [pow_zero, map_one, one_mul] at h
    · rw [hG1Impl, map_one]
      exact Subring.one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
      exact Subring.zero_mem _
  obtain ⟨matrixSubmoduleZMod, hLe_48⟩ :=
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => RingHom.mem_range.1 (hBallMembership_3 i))
  have hSubringIdentity_6 : subringInProof_40 matrixSubmoduleZMod = G.map (subringInProof_72 (m : F) (j : F) : subringInProof_4 F →+* subringInProof_4 F) := hLe_48
  obtain ⟨mvPolynomialInProof_1024, hLogEqLogBound⟩ := RingHom.mem_range.1 (mvPolynomialMembership_16 lam m j 2 fun e _ => by
    obtain ⟨y, hy⟩ := RingHom.mem_range.1
      (R.mul_mem (R.pow_mem (hNatCastMemIdentity m) (e 0 + e 1 + 1)) (hLamEqBy_15 e))
    refine ⟨y, ?_⟩
    rw [show ((y : 𝓞 F) : F) = algebraMap (𝓞 F) F y from rfl, hy, pow_succ _ (e 0 + e 1 + 1)]
    ring)
  obtain ⟨α₁, hα₁⟩ := RingHom.mem_range.1 (show (m : F) * (α + j * β) ∈ R by
    rw [show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring]
    exact R.add_mem hIsIntegralIdentity_9 (R.mul_mem (hNatCastMemIdentity j) hIsIntegralEqOfFinite))
  obtain ⟨β₁, hβ₁⟩ := RingHom.mem_range.1 hIsIntegralEqOfFinite
  have hα₁' : ((α₁ : 𝓞 F) : F) = (m : F) * (α + j * β) := hα₁
  have hMulIdentity_38 : ((β₁ : 𝓞 F) : F) = (m : F) * β := hβ₁
  have dataLam : DataImpl a N (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F) (mvPolynomialInProof_1024.map (algebraMap (𝓞 F) F)) := by
    rw [hSubringIdentity_6, hLogEqLogBound, hα₁', hMulIdentity_38]
    exact dataSubring hD isHomogeneousGt (j : F)
  have hSubMemIdeal : MvPolynomialMonicMonicWittVectorData_2 a N matrixSubmoduleZMod := monicMvPolynomial RingOfIntegers.coe_injective
    ⟨dataLam.form.monic, dataLam.form.deg, dataLam.form.hom⟩
  have hValueNeZero_15 : finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod)) =
      subringInProof_72 (m : F) (j : F) (finrankBound G (derivative G)) := by
    rw [hSubringIdentity_6]
    exact finrankBoundEqSubring hD.form.monic _ _
  have h01Impl :
      MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 := by
    rw [hValueNeZero_15, mvPolynomialIdentity_58, show (m : F) * (0 - (j : F) * 1) = (m : F) * -(j : F) by ring,
      mvPolynomialIdentity_21 hMvPolynomialAlgebraMap]
    exact mul_ne_zero (pow_ne_zero _ isHomogeneousGt) hMvPolynomialDistinct_5
  set t' := t / (1 + (j : F) * t) with ht'
  have hMvPolynomialIdentity_38 : MvPolynomial.eval ![1, t'] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) =
      ((m : F) / (1 + (j : F) * t)) ^ (N * (a * (N - 1))) *
        MvPolynomial.eval ![1, t] (finrankBound G (derivative G)) := by
    rw [hValueNeZero_15, mvPolynomialIdentity_58, ← mvPolynomialIdentity_21 hMvPolynomialAlgebraMap]
    congr 2
    ext i
    fin_cases i <;> simp [ht'] <;> field_simp; ring
  have hptImpl : (subringInProof_40 matrixSubmoduleZMod).eval₂ (MvPolynomial.eval ![1, t'])
      (((m : F) / (1 + (j : F) * t)) ^ a * s) = 0 := by
    rw [hSubringIdentity_6, subringEqEval hD.form (m : F) (j : F) s t hjtImpl, hst, mul_zero]
  have hBaseMembership (i e) : Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hc : (((matrixSubmoduleZMod.coeff i).coeff e : 𝓞 F) : F) =
        ((G.map (subringInProof_72 (m : F) (j : F) : subringInProof_4 F →+* subringInProof_4 F)).coeff i).coeff e := by
      rw [← hSubringIdentity_6, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rw [hc, coeff_map, RingHom.coe_coe]
    rcases lt_or_ge i N with hi | hi
    · have h := logLeAdd_4 (hD.form.hom i hi.le) m j 0 hm1 (by positivity)
        (hCoeffMemSubring i) logInProof_153 e
      rw [pow_zero, map_one, one_mul] at h
      have hn : a * (N - i) ≤ a * N := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact h.trans (addLeMul_16 hn (by omega) hjJImpl hX1)
    · refine (logEqZero_4 ?_).trans_le (by positivity)
      rcases hi.lt_or_eq with hi | rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by rwa [hD.form.deg]), map_zero]
        exact houseEqZero.trans_le zero_le_one
      · rw [hG1Impl, map_one, MvPolynomial.coeff_one]
        split_ifs
        · exact houseEqOne.le
        · exact houseEqZero.trans_le zero_le_one
  have hLogEqBy_24 (e) : Real.log (max 1 (house ((mvPolynomialInProof_1024.coeff e : 𝓞 F) : F))) ≤ K0 * X := by
    have hce : ((mvPolynomialInProof_1024.coeff e : 𝓞 F) : F) =
        (MvPolynomial.C ((m : F) ^ 2) * subringInProof_72 (m : F) (j : F) lam).coeff e := by
      rw [← hLogEqLogBound, MvPolynomial.coeff_map]
    rw [hce]
    have haN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
    exact (logLeAdd_4 hD.hlam m j 2 hm1 (by positivity) hLamIdentity_10 logInProof_153
      e).trans (addLeMul_16 (by omega) (by omega) hjJImpl hX1)
  have hHouseEqBy_2 (x : F) (hx : Real.log (max 1 (house x)) ≤ d * X) :
      house ((m : F) * x) ≤ Real.exp (2 * (d * X)) :=
    calc house ((m : F) * x) ≤ house (m : F) * house x := house_mul_le _ _
      _ ≤ Real.exp (d * X) * Real.exp (d * X) := by
          rw [houseEqN]
          exact mul_le_mul hExpEqLogLeIffLeExp_3 (xLeExp_3 hx) (house_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * (d * X)) := by rw [← Real.exp_add, two_mul]
  have hOneLeSz := addLeMul_16 (a := a) (N := N) (d := d) (n := 1) (c := 0) (j := j)
    (Nat.mul_pos (by omega) (by omega)) (by omega) hjJImpl hX1
  push_cast at hOneLeSz
  have hLogEqBy_14 : Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ K0 * X := by
    have h : house ((α₁ : 𝓞 F) : F) ≤ Real.exp (j + 2 * (d * X)) := by
      rw [hα₁', show (m : F) * (α + j * β) = (m : F) * α + (j : F) * ((m : F) * β) by ring,
        Real.exp_add]
      calc house ((m : F) * α + (j : F) * ((m : F) * β))
          ≤ house ((m : F) * α) + house (j : F) * house ((m : F) * β) :=
            (house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _))
        _ ≤ (1 + j) * Real.exp (2 * (d * X)) := by
            rw [houseEqN, add_mul, one_mul]
            gcongr
            exacts [hHouseEqBy_2 α hContinuousOnEqMod, hHouseEqBy_2 β hCStrictBound]
        _ ≤ Real.exp j * Real.exp (2 * (d * X)) := by
            gcongr
            linarith [Real.add_one_le_exp (j : ℝ)]
    refine (logLeB_2 (by positivity) h).trans ?_
    linarith only [hOneLeSz]
  have hLogEqBy_3 : Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ K0 * X := by
    rw [hMulIdentity_38]
    refine (logLeB_2 (by positivity) (hHouseEqBy_2 β hCStrictBound)).trans ?_
    linarith only [hOneLeSz, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  by_cases hz : MvPolynomial.eval ![1, t] (finrankBound G (derivative G)) = 0
  · left
    have hz' :
        MvPolynomial.eval ![1, t'] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) = 0 := by
      rw [hMvPolynomialIdentity_38, hz, mul_zero]
    have hMulEqMulNonneg_52 : (0 : ℝ) ≤ K0 * X := by positivity
    have oneLeExpExp := abcStatementLeLog_4 hd hSubMemIdeal (L := N + K0 * X) (by positivity)
      (fun i e => (hBaseMembership i e).trans (by linarith only [inlInr])) (logLeAdd_25 hSubMemIdeal
        hMulEqMulNonneg_52 hBaseMembership) h01Impl hz' hw'
    have hMulEqLeMulOfOneLeRight_14 : cr ≤ cr * X := le_mul_of_one_le_right hCastNonnegIdentity_3 hX1
    have e1 : cr * (1 + (N + K0 * X)) = cr + cr * N + cr * K0 * X := by ring
    have e2 : cm * X = cr * X + cr * N * X + cr * K0 * X + X + J * X + K0 * X := by
      rw [hcmImpl]
      ring
    have hMulEqLeMulOfOneLeRight_17 : cr * N ≤ cr * N * X := le_mul_of_one_le_right (by positivity) hX1
    linarith only [hAbcStatementEqBy_3, oneLeExpExp, hLogIdentity_164, hMulEqLeMulOfOneLeRight_14, hLogIdentity_3, hX1, e1, e2, hMulEqMulNonneg_52, hMulEqLeMulOfOneLeRight_17]
  · right
    refine ⟨matrixSubmoduleZMod, α₁, β₁, mvPolynomialInProof_1024, ((m : F) / (1 + (j : F) * t)) ^ a * s, t', hSubMemIdeal, dataLam,
      fun i e => (hBaseMembership i e).trans hArithmeticEqBy_2, hLogEqBy_14.trans hArithmeticEqBy_2, hLogEqBy_3.trans hArithmeticEqBy_2,
      fun e => (hLogEqBy_24 e).trans hArithmeticEqBy_2, h01Impl, ?_, hptImpl, by linarith only [hAbcStatementEqBy_3, hLogIdentity_164, hArithmeticEqBy_3],
      by linarith only [hAbcStatementEqBy_2, hLogIdentity_164, hArithmeticEqBy_3], hw'⟩
    rw [hMvPolynomialIdentity_38]
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero isHomogeneousGt hjtImpl)) hz

end ExplicitBounds.CurvesImpl
