module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.WithoutComplexMultiplication
public import P.EllipticGaloisImages.ModularPolynomials.CastRingHomEqPow
public import P.EllipticGaloisImages.ModularPolynomials.NatDegreeEqPolynomial

@[expose] public section

open UpperHalfPlane Polynomial ModularForm UpperHalfPlaneMatrixGroupsTheory_2 Corollaries
open scoped MatrixGroups

namespace LargeGaloisImage.G
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {l : ℕ}

def kroneckerMapEqTrace (l : ℕ) (x y z : R) (w : ℕ → R) : R[X] :=
  (C (x ^ (l * l - 1)) * X - C z) * ∏ b ∈ Finset.range l, (X - C (w b)) -
    (C (x ^ (l * l - 1)) * X - C (y ^ l)) * (X ^ l - C y)

theorem coeffIdentity_268 (φ : R →+* S) (x y z : R) (w : ℕ → R) (k : ℕ) :
    φ ((kroneckerMapEqTrace l x y z w).coeff k) = (kroneckerMapEqTrace l (φ x) (φ y) (φ z) fun b ↦ φ (w b)).coeff k := by
  rw [← coeff_map]
  simp [kroneckerMapEqTrace, Polynomial.map_prod]

theorem powerSeriesEqZero_2 (hl : l.Prime) (Y : PowerSeries (ZMod l)) :
    kroneckerMapEqTrace l PowerSeries.X (PowerSeries.expand l hl.ne_zero Y)
      (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero Y)) (fun _ ↦ Y) = 0 := by
  have := Fact.mk hl
  have : ExpChar (ZMod l) l := ExpChar.prime hl
  have frob (f : PowerSeries (ZMod l)) : PowerSeries.expand l hl.ne_zero f = f ^ l := by
    simpa [ZMod.frobenius_zmod] using PowerSeries.map_frobenius_expand l hl.ne_zero (f := f)
  have : CharP (PowerSeries (ZMod l)) l :=
    charP_of_injective_algebraMap (algebraMap (ZMod l) (PowerSeries (ZMod l))).injective l
  unfold kroneckerMapEqTrace
  rw [Finset.prod_const, Finset.card_range, sub_pow_char, ← C_pow, frob, frob, sub_self]

def powerSeries_49 (hl : l.Prime) (c : ℕ → ℤ) (ζ : R) (k : ℕ) : PowerSeries R :=
  (kroneckerMapEqTrace l PowerSeries.X (PowerSeries.expand l hl.ne_zero (powerSeries_17 R c))
    (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (powerSeries_17 R c)))
    (fun b ↦ powerSeries_34 c ζ l b)).coeff k

theorem powerSeriesIdentity_64 (hl : l.Prime) (c : ℕ → ℤ) (ζ : R) (k : ℕ) (φ : R →+* S) :
    PowerSeries.map φ (powerSeries_49 hl c ζ k) = powerSeries_49 hl c (φ ζ) k := by
  simp only [powerSeries_49, coeffIdentity_268, PowerSeries.map_expand, PowerSeries.map_X, powerSeriesIdentity_42, powerSeriesIdentity_37]

theorem powerSeriesMemIdeal (hl : l.Prime) (c : ℕ → ℤ) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) (k n : ℕ) :
    PowerSeries.coeff n (powerSeries_49 hl c ζ k) ∈ Ideal.span {1 - ζ} := by
  set I := Ideal.span {1 - ζ}
  set π := Ideal.Quotient.mk I
  have hPowerSeries_2 : π ζ = 1 := by
    rw [← map_one π]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).symm
  have logInProof_159 : (l : integralClosure ℤ ℂ ⧸ I) = 0 := by
    have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := Subtype.ext <| by
      push_cast [hζ]
      exact (Complex.isPrimitiveRoot_exp l hl.ne_zero).geom_sum_eq_zero hl.one_lt
    simpa [π, hPowerSeries_2] using congrArg π hsum
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
  rcases subsingleton_or_nontrivial (integralClosure ℤ ℂ ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  have := Fact.mk hl
  have : CharP (integralClosure ℤ ℂ ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).mpr logInProof_159
  let ι : ZMod l →+* integralClosure ℤ ℂ ⧸ I := ZMod.castHom (dvd_refl l) _
  have h0 : powerSeries_49 hl c (1 : ZMod l) k = 0 := by
    simp only [powerSeries_49, powerSeriesIdentity_26, powerSeriesEqZero_2 hl, coeff_zero]
  rw [powerSeriesIdentity_64, hPowerSeries_2, ← map_one ι, ← powerSeriesIdentity_64, h0, map_zero, map_zero]

theorem powerSeriesEqZero (hl : l.Prime) {c : ℕ → ℤ} (h0 : c 0 = 1) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ l) (k : ℕ) :
    PowerSeries.coeff 0 (powerSeries_49 hl c ζ k) = 0 := by
  have h1 : IsPrimitiveRoot (ζ ^ (l - 1)) l := by
    refine hζ.pow_of_coprime _ ?_
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
    simp
  have h2 := X_pow_sub_C_eq_prod h1 hl.pos (one_pow l)
  have e (f : PowerSeries ℂ) : PowerSeries.constantCoeff (PowerSeries.expand l hl.ne_zero f) =
      PowerSeries.constantCoeff f := by
    simp
  have hJImpl : PowerSeries.constantCoeff (powerSeries_17 ℂ c) = 1 := by
    simp [powerSeries_17, h0]
  have hW (b : ℕ) : PowerSeries.constantCoeff (powerSeries_34 c ζ l b) = (ζ ^ (l - 1)) ^ b * 1 := by
    simp [powerSeries_34, h0, ← pow_mul, mul_comm]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, powerSeries_49, coeffIdentity_268]
  simp only [e, hJImpl, hW, kroneckerMapEqTrace, ← h2, one_pow, sub_self, coeff_zero]

def aevalIdentitySubfield (l : ℕ) (τ : ℍ) : ℂ[X] :=
  discriminantInProof_3 l τ - (X - C (discriminantInProof_2 τ ^ l)) * (X ^ l - C (discriminantInProof_2 τ))

theorem hasSumEqPeriodic (hl : l.Prime) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ * discriminantInProof_2 τ)) (τ : ℍ) (k : ℕ) :
    ∃ h, HasSum (fun n ↦ PowerSeries.coeff n (powerSeries_49 hl c (Complex.exp (2 * Real.pi * Complex.I / l)) k) *
          Function.Periodic.qParam l τ ^ n) h ∧ h * Function.Periodic.qParam l τ ^ k =
      Function.Periodic.qParam l τ ^ (l * l + l) * (aevalIdentitySubfield l τ).coeff k := by
  have hAlgebraMapNeZero := hl.ne_zero
  have hprim := Complex.isPrimitiveRoot_exp l hAlgebraMapNeZero
  set ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  set T := Function.Periodic.qParam l τ with hTdef
  have hContDiffAtIdentity : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hAlgebraMapNeZero
  have hT : ‖T‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hl.pos) τ.im_pos
  have hJImpl : powerSeries_17 ℂ c ∈ subringPowerSeries_3 := powerSeriesMembership_5 fun τ ↦ (hc τ).summable
  have hE := powerSeriesMembership_6 hAlgebraMapNeZero hJImpl
  have hEE := powerSeriesMembership_6 hAlgebraMapNeZero hE
  have hW (b : ℕ) : powerSeries_34 c ζ l b ∈ subringPowerSeries_3 :=
    gMembership_22 hJImpl fun n ↦ by
      simp [powerSeries_34, powerSeries_17, hprim.norm'_eq_one hAlgebraMapNeZero]
  let artinLSeries : subringPowerSeries_3 := (kroneckerMapEqTrace l ⟨_, powerSeriesMembership_3⟩ ⟨_, hE⟩ ⟨_, hEE⟩
    fun b ↦ ⟨_, hW b⟩).coeff k
  have derivationInProof_134 := coeffIdentity_268 (l := l) subringPowerSeries_3.subtype ⟨_, powerSeriesMembership_3⟩
    ⟨_, hE⟩ ⟨_, hEE⟩ (fun b ↦ ⟨_, hW b⟩) k
  simp only [Subring.subtype_apply] at derivationInProof_134
  refine ⟨subalgebraInProof_103 T hT artinLSeries, by rw [powerSeries_49, ← derivationInProof_134]; exact hasSumPowerSeries_3 hT artinLSeries, ?_⟩
  have hmemL : ((l, 0, 1) : ℕ × ℕ × ℕ) ∈ divisorsAntidiagonalBiUnion l :=
    mulIff_5.mpr ⟨mul_one l, hAlgebraMapNeZero, zero_lt_one⟩
  have hmemB {b : ℕ} (hb : b < l) : ((1, b, l) : ℕ × ℕ × ℕ) ∈ divisorsAntidiagonalBiUnion l :=
    mulIff_5.mpr ⟨one_mul l, hAlgebraMapNeZero, hb⟩
  have hq1Impl : Function.Periodic.qParam 1 τ = T ^ l := by
    simp only [hTdef, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hqL : Function.Periodic.qParam 1 (ofComplexInProof_2 (l, 0, 1) τ) = (T ^ l) ^ l := by
    simp only [hTdef, Function.Periodic.qParam, ofComplexEqAdd hmemL, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    simp
  have coeffInProof_55 (b : ℕ) (hb : b < l) :
      Function.Periodic.qParam 1 (ofComplexInProof_2 (1, b, l) τ) = ζ ^ b * T := by
    simp only [hTdef, ζ, Function.Periodic.qParam, ofComplexEqAdd (hmemB hb),
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have elimInr_10 : subalgebraInProof_103 T hT ⟨_, powerSeriesMembership_3⟩ = T :=
    (hasSumPowerSeries_3 hT _).unique hasSumPowerSeries
  have submoduleZMod_6 : subalgebraInProof_103 T hT ⟨_, hE⟩ = T ^ l * discriminantInProof_2 τ :=
    (hasSumPowerSeries_3 hT _).unique <| hasSumPowerSeries_2 hAlgebraMapNeZero <| by
      simpa [powerSeries_17, hq1Impl] using hc τ
  have hSubalgebraEqDiscriminant : subalgebraInProof_103 T hT ⟨_, hEE⟩ = (T ^ l) ^ l * discriminantInProof_2 (ofComplexInProof_2 (l, 0, 1) τ) :=
    (hasSumPowerSeries_3 hT _).unique <| hasSumPowerSeries_2 hAlgebraMapNeZero <| hasSumPowerSeries_2 hAlgebraMapNeZero <| by
      simpa [powerSeries_17, hqL] using hc (ofComplexInProof_2 (l, 0, 1) τ)
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
  have elimInr_29 (b : ℕ) (hb : b < m + 1) :
      subalgebraInProof_103 T hT ⟨_, hW b⟩ = T * discriminantInProof_2 (ofComplexInProof_2 (1, b, m + 1) τ) := by
    refine (hasSumPowerSeries_3 hT _).unique ?_
    have := (hc (ofComplexInProof_2 (1, b, m + 1) τ)).mul_left (ζ ^ (b * m))
    rw [coeffInProof_55 b hb] at this
    convert this using 1
    · funext n
      have e : n + (m + 1) - 1 = n + m := by omega
      simp only [powerSeries_34, PowerSeries.coeff_mk, e]
      ring
    · rw [show ζ ^ (b * m) * (ζ ^ b * T * discriminantInProof_2 (ofComplexInProof_2 (1, b, m + 1) τ)) =
          (ζ ^ (m + 1)) ^ b * (T * discriminantInProof_2 (ofComplexInProof_2 (1, b, m + 1) τ)) by ring,
        hprim.pow_eq_one, one_pow, one_mul]
  rw [coeffIdentity_268, elimInr_10, submoduleZMod_6, hSubalgebraEqDiscriminant, ← comp_C_mul_X_coeff, ← coeff_C_mul]
  refine congrArg (fun P : ℂ[X] ↦ P.coeff k) (Polynomial.funext fun z ↦ ?_)
  have e : (m + 1) * (m + 1) - 1 = m * (m + 2) := by
    rw [show (m + 1) * (m + 1) = m * (m + 2) + 1 by ring, Nat.add_sub_cancel]
  simp only [kroneckerMapEqTrace, aevalIdentitySubfield, discriminantInProof_3, eval_comp, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_prod, e]
  rw [prodEqRange_2 hl]
  have hprodImpl : ∏ b ∈ Finset.range (m + 1), (T * z - subalgebraInProof_103 T hT ⟨_, hW b⟩) =
      T ^ (m + 1) * ∏ b ∈ Finset.range (m + 1), (z - discriminantInProof_2 (ofComplexInProof_2 (1, b, m + 1) τ)) := by
    calc _ = ∏ b ∈ Finset.range (m + 1), T * (z - discriminantInProof_2 (ofComplexInProof_2 (1, b, m + 1) τ)) :=
          Finset.prod_congr rfl fun b hb ↦ by rw [elimInr_29 b (Finset.mem_range.mp hb)]; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprodImpl]
  ring

theorem derivationEqAlgebraMap (hl : l.Prime) {k : ℕ} (hk : k ≤ l) : ∃ e : ℕ → ℤ, (k = l → e l = 0) ∧
    ∀ τ, (aevalIdentitySubfield l τ).coeff k = l * ∑ i ∈ Finset.range (l + 1), (e i : ℂ) * discriminantInProof_2 τ ^ i := by
  obtain ⟨c, c0, -, hc⟩ := hasSumIdentity
  have hprim := Complex.isPrimitiveRoot_exp l hl.ne_zero
  let ζ : integralClosure ℤ ℂ := ⟨_, hprim.isIntegral hl.pos⟩
  let D : ℤ[X] := isSquareInProof l k - ((X - C (X ^ l)) * (X ^ l - C X) : ℤ[X][X]).coeff k
  have hD (τ : ℍ) : (aevalIdentitySubfield l τ).coeff k = (D.map (Int.castRingHom ℂ)).eval (discriminantInProof_2 τ) := by
    simp only [aevalIdentitySubfield, D, coeff_sub, Polynomial.map_sub, eval_sub, coeffEqCastRingHom]
    congr 1
    rw [eval_map, ← coe_eval₂RingHom, ← coeff_map]
    simp
  have l2Impl := hl.two_le
  have expLeNorm : 0 < l * l := by positivity
  obtain ⟨a, ha⟩ : ∃ a, l * l + l = a + 1 + k := ⟨l * l + l - 1 - k, by omega⟩
  have hE : HasSumAlgebraMapCondition l a (fun n ↦ PowerSeries.coeff (n + 1) (powerSeries_49 hl c ζ k))
      fun τ ↦ (aevalIdentitySubfield l τ).coeff k := by
    intro τ
    obtain ⟨h, h1, h2⟩ := hasSumEqPeriodic hl hc τ k
    have hT : Function.Periodic.qParam l τ ≠ 0 := Complex.exp_ne_zero _
    set T := Function.Periodic.qParam l τ
    have h3 := ((hasSum_nat_add_iff' 1).2 h1).div_const T
    rw [Finset.sum_range_one, powerSeriesEqZero hl c0 hprim] at h3
    convert h3 using 1
    · funext n
      rw [← PowerSeries.coeff_map, powerSeriesIdentity_64, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hT]
      rfl
    · rw [ha, pow_add, mul_right_comm] at h2
      rw [mul_right_cancel₀ (pow_ne_zero k hT) h2]
      field_simp
      ring
  obtain ⟨P, colIdentityMemValuationSubring, BinaryPolynomialImpl, subIff⟩ := natDegreeEqPolynomial_2 (Ideal.span {1 - ζ}) hl.pos
    (fun γ τ ↦ by simp only [hD, discriminantIdentity]) (fun n ↦ powerSeriesMemIdeal hl c rfl k _) hE
  have hP : D.map (Int.castRingHom ℂ) = P.map (algebraMap _ ℂ) :=
    pEqQ_4 fun τ ↦ by rw [← hD, subIff, eval_map_algebraMap]
  have hc' (i : ℕ) : ((D.coeff i : ℤ) : integralClosure ℤ ℂ) = P.coeff i := Subtype.ext <| by
    simpa using congrArg (coeff · i) hP
  have hdvd (i : ℕ) : (l : ℤ) ∣ D.coeff i := nDivisibility_2 hl (ζ := ζ) rfl (hc' i ▸ BinaryPolynomialImpl i)
  choose e he using hdvd
  refine ⟨e, fun h ↦ ?_, fun τ ↦ ?_⟩
  · have : P.natDegree < l := colIdentityMemValuationSubring.trans_lt (Nat.div_lt_of_lt_mul (by omega))
    have h1 := hc' l
    rw [coeff_eq_zero_of_natDegree_lt this, he, Int.cast_eq_zero] at h1
    simpa [hl.ne_zero] using h1
  · have : P.natDegree < l + 1 := colIdentityMemValuationSubring.trans_lt (Nat.div_lt_of_lt_mul (by rw [mul_add]; omega))
    rw [subIff, aeval_eq_sum_range' this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hc', he, Algebra.smul_def]
    simp [mul_assoc]

theorem ofComplexIdentity_6 (hl : l.Prime) (g : ℍ → ℂ) (τ : ℍ) :
    ∏ B, g (ofComplexInProof l B τ) = ∏ x ∈ divisorsAntidiagonalBiUnion l, g (ofComplexInProof_2 x τ) := by
  rw [prodEqRange_2 hl, Fintype.prod_option, Finset.prod_range]
  simp [ofComplexInProof, ofComplexInProof_2]

theorem natDegreeLtAdd_3 (hl : l.Prime) (τ : ℍ) : (aevalIdentitySubfield l τ).natDegree < l + 1 := by
  have hc : (divisorsAntidiagonalBiUnion l).card = l + 1 := by
    have := prodEqRange_2 hl fun _ ↦ 2
    rw [Finset.prod_const, Finset.prod_const, Finset.card_range, ← pow_succ'] at this
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this)
  have m1 := monicInProof_21 l τ
  have prodEqMul := (monic_X_sub_C (discriminantInProof_2 τ ^ l)).mul (monic_X_pow_sub_C (discriminantInProof_2 τ) hl.ne_zero)
  have d1 : (discriminantInProof_3 l τ).degree = (l + 1 : ℕ) := by
    rw [degree_eq_natDegree m1.ne_zero, natDegreeEqCard, hc]
  have := degree_sub_lt_left (q := (X - C (discriminantInProof_2 τ ^ l)) * (X ^ l - C (discriminantInProof_2 τ)))
    (by rw [d1, degree_mul, degree_X_sub_C, degree_X_pow_sub_C hl.pos]; push_cast; rw [add_comm]) m1.ne_zero
    (by rw [m1, prodEqMul])
  rw [d1] at this
  by_cases h : aevalIdentitySubfield l τ = 0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).2 this

theorem existsMatrixTrace : polynomialInProof_2 := by
  intro l hl
  choose! e e1 e2 using fun k (hk : k ≤ l) ↦ derivationEqAlgebraMap hl hk
  let Ψ : MvPolynomial (Fin 2) ℤ := ∑ k ∈ Finset.range (l + 1), ∑ i ∈ Finset.range (l + 1),
    MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 k) (e k i)
  have hs : ∀ m ∈ Ψ.support, m 0 ≤ l ∧ m 1 ≤ l ∧ m 0 + m 1 < 2 * l := by
    intro m hm
    obtain ⟨k, hk, hm⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    rw [MvPolynomial.support_monomial] at hm
    split_ifs at hm with h
    · simp at hm
    rw [Finset.mem_singleton] at hm
    rw [Finset.mem_range] at hk hi
    have : ¬(k = l ∧ i = l) := by
      rintro ⟨rfl, rfl⟩
      exact h (e1 _ le_rfl rfl)
    subst hm
    simp
    omega
  refine ⟨Ψ, fun k ↦ MvPolynomial.degreeOf_le_iff.2 fun m hm ↦ ?_, ?_, fun τ z ↦ ?_⟩
  · fin_cases k
    exacts [(hs m hm).1, (hs m hm).2.1]
  · rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by simpa using hl.pos)]
    intro m hm
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two]
    exact (hs m hm).2.2
  · have h := eval_eq_sum_range' (natDegreeLtAdd_3 hl τ) z
    rw [ofComplexIdentity_6 hl fun t ↦ z - modularFormDiscriminant t]
    simp only [aevalIdentitySubfield, discriminantInProof_3, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_prod] at h
    rw [sub_eq_iff_eq_add'] at h
    refine h.trans ?_
    congr 1
    simp only [Ψ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := e2 k (by simpa [Nat.lt_succ_iff] using hk) τ
    simp only [aevalIdentitySubfield, discriminantInProof_3] at this
    rw [this, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [mul_assoc, modularFormDiscriminant, discriminantInProof_2]

end
end LargeGaloisImage.G
