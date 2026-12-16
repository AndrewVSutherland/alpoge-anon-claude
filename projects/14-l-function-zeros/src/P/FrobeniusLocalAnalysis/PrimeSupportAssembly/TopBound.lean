module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.NEqNumLeTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem logLeX_5 (C : ℝ) (hC : 0 < C) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C * Real.log x ^ 3 ≤ x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (inv_pos.2 hC)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max x₀ 0, fun x hx => ?_⟩
  have h1 := hx₀ x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  simp only [Real.norm_eq_abs, id] at h1
  rw [abs_of_nonneg hx0] at h1
  have h3 : Real.log x ^ 3 ≤ C⁻¹ * x := le_trans (le_abs_self _) h1
  calc C * Real.log x ^ 3 ≤ C * (C⁻¹ * x) := mul_le_mul_of_nonneg_left h3 hC.le
    _ = x := by field_simp

theorem nonemptyIffNeEmptySumEmptyLe (sc : UltrafilterTendstoAtTopRepData) : sc.lo ≤ sc.Y := by
  have hNeInProof : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := hNeInProof
  exact le_trans (sc.existsComputableEffectiveCase P hP).1 (sc.existsComputableEffectiveCase P hP).2

theorem powEqExp_4 {r : ℝ} (hr : 0 < r) (k : ℕ) : r ^ k = Real.exp (k * Real.log r) := by
  rw [Real.exp_nat_mul, Real.exp_log hr]

theorem addLePow_221 {x ℓ D m n : ℝ} (hℓ : 1 ≤ ℓ) (hx : 1 ≤ x) (hD : 0 ≤ D)
    (hm : m ≤ x * ℓ ^ 2 + 1) (hn : n ≤ x + 1) (hbig : 100 * D * ℓ ^ 3 ≤ x) :
    20 * (m * (D * ℓ)) + 20 * (n * (D * ℓ)) + 20 * (D * ℓ) ≤ x ^ 2 := by
  have hxl : x ≤ x * ℓ ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hℓ)
  have h1 : m + n + 1 ≤ 5 * (x * ℓ ^ 2) := by linarith
  have h2 : 0 ≤ D * ℓ := mul_nonneg hD (by linarith)
  calc 20 * (m * (D * ℓ)) + 20 * (n * (D * ℓ)) + 20 * (D * ℓ) = 20 * ((m + n + 1) * (D * ℓ)) := by ring
    _ ≤ 20 * (5 * (x * ℓ ^ 2) * (D * ℓ)) := by
      have := mul_le_mul_of_nonneg_right h1 h2
      linarith
    _ = x * (100 * D * ℓ ^ 3) := by ring
    _ ≤ x * x := mul_le_mul_of_nonneg_left hbig (by linarith)
    _ = x ^ 2 := by ring

theorem topBound_3 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
      (∀ p : R.supp, (R.L' p).TopCondition subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q ∧ (R.L' p).NumberFieldCloseLogHeightSetupData subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.mvPolynomialInProof_5 / 2) R.q' ∧
        R.q' * (R.L' p).Υ ≤ (R.L' p).top ∧ ((subalgebraInProof.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2))) ∧
      (∀ p ∈ R.suppInProof_2, (R.L' p).TopCondition subalgebraInProof.sc.n R.r' subalgebraInProof.q) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → (R.L' p).NumberFieldCloseLogHeightSetupData subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.sc.n R.q') := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun gamPrimitiveElementConstant_8 _ gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |B| + 2 + 2 * |E| := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨x₁, hx₁⟩ := logLeX_5 (100 * D + 1) (by positivity)
  refine ⟨max (max x₁ (Real.exp 1)) (5 + 5 * D), fun subalgebraInProof R hx => ?_⟩
  have hx1 : x₁ ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hSubalgebraEqLeTrans_2 : 5 + 5 * D ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < subalgebraInProof.x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hl1Impl : 1 ≤ Real.log subalgebraInProof.x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have hAlgebraMapNeZero : 0 ≤ Real.log subalgebraInProof.x := by linarith
  have hbig : 100 * D * Real.log subalgebraInProof.x ^ 3 ≤ subalgebraInProof.x := by
    have h := hx₁ subalgebraInProof.x hx1
    have : 0 ≤ Real.log subalgebraInProof.x ^ 3 := by positivity
    linarith
  have ha : 0 ≤ a := R.hANonneg
  have hCLeH : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
  have hE1 : 1 ≤ E := by
    have : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
    rw [hE]; linarith
  have hAbsOfNonnegIdentity_2 : |E| = E := abs_of_nonneg (by linarith)
  have hPosOfNeZeroIdentity_3 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.primeInProof_2.pos
  have hxE : 0 < subalgebraInProof.x ^ E := Real.rpow_pos_of_pos hx0 E
  have hNBound_13 : Real.log R.q₀ ≤ Real.log 2 + E * Real.log subalgebraInProof.x := by
    have h := Real.log_le_log hPosOfNeZeroIdentity_3 (show (R.q₀ : ℝ) ≤ 2 * subalgebraInProof.x ^ E by rw [hE]; exact R.hSubalgebraBound)
    rwa [Real.log_mul (by norm_num) hxE.ne', Real.log_rpow hx0] at h
  have hLogEqBy_245 : E * Real.log subalgebraInProof.x ≤ Real.log R.q₀ := by
    have h := Real.log_le_log hxE (show subalgebraInProof.x ^ E ≤ (R.q₀ : ℝ) by rw [hE]; exact R.hSubalgebraBound_2)
    rwa [Real.log_rpow hx0] at h
  have hLogIdentity_3 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hbasisInl : 0 ≤ |B| * Real.log subalgebraInProof.x := mul_nonneg (abs_nonneg B) hAlgebraMapNeZero
  have hEvalEqZero : 2 * Real.log R.q₀ ≤ D * Real.log subalgebraInProof.x := by
    rw [hD, hAbsOfNonnegIdentity_2]; linarith
  have hNormLeMul : Real.log subalgebraInProof.x ≤ E * Real.log subalgebraInProof.x := le_mul_of_one_le_left hAlgebraMapNeZero hE1
  have hlg : Real.log subalgebraInProof.x ≤ Real.log R.q₀ := le_trans hNormLeMul hLogEqBy_245
  have hg0 : 0 ≤ Real.log R.q₀ := by linarith
  have hsetImpl := subalgebraInProof.isDedekindDomainNeIsIntegral
  have hZ1 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.hZBound
  have hh1Impl : 1 ≤ subalgebraInProof.h := le_trans (one_le_pow₀ hZ1) R.hGamLeSubalgebra
  have hT : (100 : ℝ) ≤ subalgebraInProof.sc.T := subalgebraInProof.sc.tEqLeSelfPowLe
  have hOneLeLo : 1 ≤ subalgebraInProof.sc.lo := by
    have h1 : (1 : ℝ) ≤ subalgebraInProof.h * subalgebraInProof.sc.T := one_le_mul_of_one_le_of_one_le hh1Impl (by linarith)
    exact le_trans (one_le_pow₀ h1) hsetImpl.mulBoundInProof_2
  have hLtOfMulLtMulLeft := nonemptyIffNeEmptySumEmptyLe subalgebraInProof.sc
  have hY0Impl : 0 < subalgebraInProof.sc.Y := by linarith
  have hLoNonneg_2 : 0 < subalgebraInProof.sc.lo := by linarith
  have hLogEqLogNonneg_110 : 0 ≤ Real.log subalgebraInProof.sc.lo := Real.log_nonneg hOneLeLo
  have hLogBound_51 : Real.log subalgebraInProof.sc.lo ≤ Real.log subalgebraInProof.sc.Y := Real.log_le_log hLoNonneg_2 hLtOfMulLtMulLeft
  have hyw : Real.log subalgebraInProof.sc.Y ≤ D * Real.log subalgebraInProof.x := by
    have h := hsetImpl.hLogBound_5
    have : B * Real.log subalgebraInProof.x ≤ |B| * Real.log subalgebraInProof.x := mul_le_mul_of_nonneg_right (le_abs_self B) hAlgebraMapNeZero
    have : 0 ≤ |E| * Real.log subalgebraInProof.x := mul_nonneg (abs_nonneg E) hAlgebraMapNeZero
    rw [hD]; linarith
  have valuationInProof_86 : Real.log subalgebraInProof.sc.lo ≤ D * Real.log subalgebraInProof.x := le_trans hLogBound_51 hyw
  have hw0 : 0 ≤ D * Real.log subalgebraInProof.x := mul_nonneg hD0 hAlgebraMapNeZero
  have hq0Impl : (0 : ℝ) < subalgebraInProof.q := by
    have := subalgebraInProof.neZeroInProof.out
    exact_mod_cast Nat.pos_of_ne_zero this
  have hSubalgebraIdentity_13 := subalgebraInProof.hPowLeLog
  have hLogIdentity_36 := subalgebraInProof.logBound_14
  have hTensorProductEqAlgebraMap : subalgebraInProof.x ^ 3 ≤ R.Z := by
    have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.primeInProof_2.one_lt.le)
    have h2 : subalgebraInProof.x ^ (3 : ℕ) ≤ subalgebraInProof.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have h3 : 0 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    exact le_trans h2 (le_trans (le_mul_of_one_le_left h3 h1) R.hCardLeZ)
  have hx3 : 3 * subalgebraInProof.x ^ 2 + 1 ≤ subalgebraInProof.x ^ 3 := by
    have h1 : 5 * subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x * subalgebraInProof.x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : 1 ≤ subalgebraInProof.x ^ 2 := one_le_pow₀ (by linarith)
    calc 3 * subalgebraInProof.x ^ 2 + 1 ≤ 5 * subalgebraInProof.x ^ 2 := by linarith
      _ ≤ subalgebraInProof.x * subalgebraInProof.x ^ 2 := h1
      _ = subalgebraInProof.x ^ 3 := by ring
  have hPowEqPowLePowRight_6 : R.Z ≤ R.Z ^ 5 := le_self_pow₀ hZ1 (by norm_num)
  have hZ2 : R.Z ≤ R.Z ^ 2 := le_self_pow₀ hZ1 (by norm_num)
  have hIdentity_8 : subalgebraInProof.sc.n = ⌈subalgebraInProof.x⌉₊ := hsetImpl.n_eq
  have appLeStep : (subalgebraInProof.sc.n : ℝ) ≤ subalgebraInProof.x + 1 := by rw [hIdentity_8]; exact (Nat.ceil_lt_add_one hx0.le).le
  have hn_ge : subalgebraInProof.x ≤ (subalgebraInProof.sc.n : ℝ) := by rw [hIdentity_8]; exact Nat.le_ceil _
  have hLogIdentity_57 : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2)).le
  have polynomialPadicAlgCl_2 := addLePow_221 hl1Impl (by linarith : (1 : ℝ) ≤ subalgebraInProof.x) hD0 hLogIdentity_57 appLeStep hbig
  have hmw : 0 ≤ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) * (D * Real.log subalgebraInProof.x) := mul_nonneg (Nat.cast_nonneg _) hw0
  have hLe_49 : 0 ≤ (subalgebraInProof.sc.n : ℝ) * (D * Real.log subalgebraInProof.x) := mul_nonneg (Nat.cast_nonneg _) hw0
  have subringIdentity_57 : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) * Real.log subalgebraInProof.sc.Y ≤ subalgebraInProof.mvPolynomialInProof_5 * (D * Real.log subalgebraInProof.x) :=
    mul_le_mul_of_nonneg_left hyw (Nat.cast_nonneg _)
  have hny : (subalgebraInProof.sc.n : ℝ) * Real.log subalgebraInProof.sc.Y ≤ subalgebraInProof.sc.n * (D * Real.log subalgebraInProof.x) :=
    mul_le_mul_of_nonneg_left hyw (Nat.cast_nonneg _)
  have hng : (subalgebraInProof.sc.n : ℝ) * Real.log R.q₀ ≤ subalgebraInProof.sc.n * (D * Real.log subalgebraInProof.x) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hLtOfLeOfLtIdentity_11 : Q < R.q₀ := lt_of_le_of_lt R.hQBound R.hLtInProof_5
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast R.primeInProof_3.pos
  have logInProof_156 : Real.log Q ≤ Real.log R.q₀ := Real.log_le_log hQPos (by exact_mod_cast hLtOfLeOfLtIdentity_11.le)
  have hSubalgebraIdentity_55 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n := by
    simp only [SubalgebraGamPrimitiveElementData.q']; push_cast; ring
  have hLeTransIdentity_42 : (R.q' : ℝ) ≤ subalgebraInProof.q := by
    rw [hSubalgebraIdentity_55]
    have h := R.hSubalgebraBound_3
    have h1 : 1 ≤ subalgebraInProof.sc.lo ^ 3 := one_le_pow₀ hOneLeLo
    have h2 : 0 ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n := by positivity
    calc (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n * 1 := by ring
      _ ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ subalgebraInProof.q := h
  have hSubalgebraIdentity_37 : R.q' ≤ subalgebraInProof.q := by exact_mod_cast hLeTransIdentity_42
  have hPosOfNeZeroIdentity : 0 < (Q : ℝ) * subalgebraInProof.sc.lo ^ 3 := mul_pos hQPos (pow_pos hLoNonneg_2 3)
  have hByIdentity_359 : ∀ X : ℝ, X * ((Q : ℝ) * subalgebraInProof.sc.lo ^ 3) ≤ subalgebraInProof.q → X < R.q' := by
    intro X hX
    have h := R.hSubalgebraStrictBound
    have e : (Q : ℝ) ^ (R.r' + 1) * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3 =
        ((Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n) * ((Q : ℝ) * subalgebraInProof.sc.lo ^ 3) := by ring
    rw [e] at h
    rw [hSubalgebraIdentity_55]
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hX h) hPosOfNeZeroIdentity.le
  have hSubalgebraEqExp : (Q : ℝ) * subalgebraInProof.sc.lo ^ 3 = Real.exp (Real.log Q + 3 * Real.log subalgebraInProof.sc.lo) := by
    rw [Real.exp_add, Real.exp_log hQPos, powEqExp_4 hLoNonneg_2]
    norm_num
  have eq : (subalgebraInProof.q : ℝ) = Real.exp (Real.log subalgebraInProof.q) := (Real.exp_log hq0Impl).symm
  have pf : ∀ p : R.supp, (5 : ℝ) ≤ ((R.L' p).P : ℝ) ∧ ((R.L' p).P : ℝ) ≤ (R.q₀ : ℝ) ^ 2 ∧
      ((R.L' p).Υ : ℝ) ≤ ((R.L' p).P : ℝ) * subalgebraInProof.sc.lo ^ 2 ∧ (R.L' p).sc.Y = subalgebraInProof.sc.Y ∧
      ((R.L' p).top : ℝ) = ((R.L' p).P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
    intro p
    have h5 : 5 ≤ (R.L' p).P := (R.pl p.1 p.2).mBound
    have hmem := (R.mem_supp p.1).1 p.2
    have hPle : (R.L' p).P ≤ R.q₀ ^ 2 := by
      show (p.1.1.P : ℕ) ≤ R.q₀ ^ 2
      rcases hmem with h | h
      · exact h.2
      · rw [h]; exact le_trans hLtOfLeOfLtIdentity_11.le (Nat.le_self_pow two_ne_zero _)
    refine ⟨by exact_mod_cast h5, by exact_mod_cast hPle, ?_, R.Y'_eq, Nat.cast_pow _ _⟩
    calc ((R.L' p).Υ : ℝ) = (((p.1.1.P : ℕ) : ℝ)) ^ (R.pl p.1 p.2).υ := Nat.cast_pow _ _
      _ ≤ _ := by rw [← R.hScEqSubalgebra]; exact (R.pl p.1 p.2).hPowBound_21
  have natDegreeEqQ : ∀ p : R.supp, 0 < ((R.L' p).P : ℝ) ∧ 1 ≤ Real.log ((R.L' p).P : ℝ) ∧
      Real.log ((R.L' p).P : ℝ) ≤ D * Real.log subalgebraInProof.x ∧
      (∀ k : ℕ, ((R.L' p).Υ : ℝ) ^ k ≤
        Real.exp (k * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log subalgebraInProof.sc.lo))) := by
    intro p
    obtain ⟨ncardInProof_6, realInProof_31, hOneBound_29, -, -⟩ := pf p
    have hPosOfMulPosRightIdentity : (0 : ℝ) < (R.L' p).P := by linarith
    refine ⟨hPosOfMulPosRightIdentity, ?_, ?_, ?_⟩
    · have he : Real.exp 1 ≤ 5 := by
        have := Real.exp_one_lt_d9
        norm_num at this
        linarith
      have := Real.log_le_log (Real.exp_pos 1) (le_trans he ncardInProof_6)
      rwa [Real.log_exp] at this
    · have h := Real.log_le_log hPosOfMulPosRightIdentity realInProof_31
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    · intro k
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      calc ((R.L' p).Υ : ℝ) ≤ ((R.L' p).P : ℝ) * subalgebraInProof.sc.lo ^ 2 := hOneBound_29
        _ = Real.exp (Real.log ((R.L' p).P : ℝ) + 2 * Real.log subalgebraInProof.sc.lo) := by
          rw [Real.exp_add, Real.exp_log hPosOfMulPosRightIdentity, powEqExp_4 hLoNonneg_2 2]; norm_num
  have hSubalgebraBound_10 : ∀ p : R.supp, (subalgebraInProof.q : ℝ) * (R.L' p).Υ ≤
      Real.exp (Real.log subalgebraInProof.q + (Real.log ((R.L' p).P : ℝ) + 2 * Real.log subalgebraInProof.sc.lo)) := by
    intro p
    obtain ⟨-, -, -, hSupp_15⟩ := natDegreeEqQ p
    have h := hSupp_15 1
    rw [pow_one, Nat.cast_one, one_mul] at h
    rw [Real.exp_add, Real.exp_log hq0Impl]
    exact mul_le_mul_of_nonneg_left h hq0Impl.le
  have hTopEqLeTrans : ∀ p : R.supp, subalgebraInProof.q * (R.L' p).Υ ≤ (R.L' p).top := by
    intro p
    obtain ⟨hPosOfMulPosRightIdentity, hHcpos, hQQ_2, -⟩ := natDegreeEqQ p
    obtain ⟨-, -, -, -, htop⟩ := pf p
    have hc : R.Z ^ 5 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : (R.Z ^ 5 - 1) * 1 ≤ (R.Z ^ 5 - 1) * Real.log ((R.L' p).P : ℝ) :=
      mul_le_mul_of_nonneg_left hHcpos (by linarith)
    have h2 : R.Z ^ 5 * Real.log ((R.L' p).P : ℝ) ≤ (⌈R.Z ^ 5⌉₊ : ℝ) * Real.log ((R.L' p).P : ℝ) :=
      mul_le_mul_of_nonneg_right hc (by linarith)
    have : (subalgebraInProof.q : ℝ) * (R.L' p).Υ ≤ (R.L' p).top := by
      rw [htop, powEqExp_4 hPosOfMulPosRightIdentity]
      refine le_trans (hSubalgebraBound_10 p) (Real.exp_le_exp.2 ?_)
      linarith
    exact_mod_cast this
  have hSubalgebraEqBy_40 : ∀ p : R.supp, (subalgebraInProof.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2) := by
    intro p
    obtain ⟨-, -, hQQ_2, -⟩ := natDegreeEqQ p
    refine le_trans (hSubalgebraBound_10 p) (Real.exp_le_exp.2 ?_)
    linarith
  have hTopEqLeTrans_2 : ∀ p : R.supp, R.q' * (R.L' p).Υ ≤ (R.L' p).top :=
    fun p => le_trans (Nat.mul_le_mul_right _ hSubalgebraIdentity_37) (hTopEqLeTrans p)
  have hSubalgebraEqBy_5 : ∀ p : R.supp, (R.L' p).sc.Y ^ subalgebraInProof.mvPolynomialInProof_5 * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
    intro p
    obtain ⟨-, -, hQQ_2, hSupp_15⟩ := natDegreeEqQ p
    obtain ⟨-, -, -, hY, -⟩ := pf p
    rw [hY]
    apply hByIdentity_359
    rw [hSubalgebraEqExp, powEqExp_4 hY0Impl]
    calc Real.exp (subalgebraInProof.mvPolynomialInProof_5 * Real.log subalgebraInProof.sc.Y) * ((R.L' p).Υ : ℝ) ^ 2 *
          Real.exp (Real.log Q + 3 * Real.log subalgebraInProof.sc.lo)
        ≤ Real.exp (subalgebraInProof.mvPolynomialInProof_5 * Real.log subalgebraInProof.sc.Y) *
          Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log subalgebraInProof.sc.lo)) *
          Real.exp (Real.log Q + 3 * Real.log subalgebraInProof.sc.lo) := by
          gcongr; exact_mod_cast hSupp_15 2
      _ ≤ Real.exp (Real.log subalgebraInProof.q) := by
          rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
      _ = subalgebraInProof.q := Real.exp_log hq0Impl
  have hDepthIdentity : ∀ p : R.supp, (R.L' p).P ^ (subalgebraInProof.mvPolynomialInProof_5 / 2) * (R.L' p).Υ ^ 2 ≤ R.q' := by
    intro p
    obtain ⟨hPosOfMulPosRightIdentity, hHcpos, hQQ_2, hSupp_15⟩ := natDegreeEqQ p
    have hd : ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 := by exact_mod_cast Nat.div_le_self _ _
    have hdpImpl : ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 * (D * Real.log subalgebraInProof.x) :=
      le_trans (mul_le_mul_of_nonneg_right hd (by linarith))
        (mul_le_mul_of_nonneg_left hQQ_2 (Nat.cast_nonneg _))
    have : ((R.L' p).P : ℝ) ^ (subalgebraInProof.mvPolynomialInProof_5 / 2) * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
      apply hByIdentity_359
      rw [hSubalgebraEqExp, powEqExp_4 hPosOfMulPosRightIdentity]
      calc Real.exp (((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)) * ((R.L' p).Υ : ℝ) ^ 2 *
            Real.exp (Real.log Q + 3 * Real.log subalgebraInProof.sc.lo)
          ≤ Real.exp (((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)) *
            Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log subalgebraInProof.sc.lo)) *
            Real.exp (Real.log Q + 3 * Real.log subalgebraInProof.sc.lo) := by
            gcongr; exact_mod_cast hSupp_15 2
        _ ≤ Real.exp (Real.log subalgebraInProof.q) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = subalgebraInProof.q := Real.exp_log hq0Impl
    exact_mod_cast this.le
  refine ⟨fun p => ⟨?_, ?_, hTopEqLeTrans_2 p, hSubalgebraEqBy_40 p⟩, fun p hp => ?_, fun p hp => ?_⟩
  ·
    obtain ⟨hPosOfMulPosRightIdentity, hHcpos, hQQ_2, hSupp_15⟩ := natDegreeEqQ p
    obtain ⟨-, -, -, hY, -⟩ := pf p
    unfold LocalResolutionData.TopCondition
    refine ⟨?_, ?_, Or.inl (hTopEqLeTrans p)⟩
    · rw [hY, powEqExp_4 hY0Impl]
      calc Real.exp (subalgebraInProof.mvPolynomialInProof_5 * Real.log subalgebraInProof.sc.Y) * ((R.L' p).Υ : ℝ) ^ 4
          ≤ Real.exp (subalgebraInProof.mvPolynomialInProof_5 * Real.log subalgebraInProof.sc.Y) *
            Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log subalgebraInProof.sc.lo)) := by
            gcongr; exact_mod_cast hSupp_15 4
        _ ≤ Real.exp (Real.log subalgebraInProof.q) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = subalgebraInProof.q := Real.exp_log hq0Impl
    · have hmp : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) * Real.log ((R.L' p).P : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 * (D * Real.log subalgebraInProof.x) :=
        mul_le_mul_of_nonneg_left hQQ_2 (Nat.cast_nonneg _)
      have : ((R.L' p).P : ℝ) ^ subalgebraInProof.mvPolynomialInProof_5 * ((R.L' p).Υ : ℝ) ^ 4 ≤ subalgebraInProof.q := by
        rw [powEqExp_4 hPosOfMulPosRightIdentity]
        calc Real.exp (subalgebraInProof.mvPolynomialInProof_5 * Real.log ((R.L' p).P : ℝ)) * ((R.L' p).Υ : ℝ) ^ 4
            ≤ Real.exp (subalgebraInProof.mvPolynomialInProof_5 * Real.log ((R.L' p).P : ℝ)) *
              Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log subalgebraInProof.sc.lo)) := by
              gcongr; exact_mod_cast hSupp_15 4
          _ ≤ Real.exp (Real.log subalgebraInProof.q) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
          _ = subalgebraInProof.q := Real.exp_log hq0Impl
      exact_mod_cast this
  ·
    unfold LocalResolutionData.NumberFieldCloseLogHeightSetupData
    exact ⟨(hSubalgebraEqBy_5 p).le, hDepthIdentity p, Or.inl (hTopEqLeTrans_2 p)⟩
  ·
    have hPQ : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2
    obtain ⟨hPosOfMulPosRightIdentity, hHcpos, hQQ_2, hSupp_15⟩ := natDegreeEqQ p
    obtain ⟨-, -, hOneBound_29, hY, -⟩ := pf p
    have hQP : ((R.L' p).P : ℝ) = Q := by
      show ((p.1.1.P : ℕ) : ℝ) = Q
      exact_mod_cast hPQ
    unfold LocalResolutionData.TopCondition
    refine ⟨?_, ?_, Or.inl (hTopEqLeTrans p)⟩
    · rw [hY, powEqExp_4 hY0Impl]
      calc Real.exp (subalgebraInProof.sc.n * Real.log subalgebraInProof.sc.Y) * ((R.L' p).Υ : ℝ) ^ 4
          ≤ Real.exp (subalgebraInProof.sc.n * Real.log subalgebraInProof.sc.Y) *
            Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log subalgebraInProof.sc.lo)) := by
            gcongr; exact_mod_cast hSupp_15 4
        _ ≤ Real.exp (Real.log subalgebraInProof.q) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = subalgebraInProof.q := Real.exp_log hq0Impl
    · have finsuppSingle_53 : (Q : ℝ) ^ 4 * subalgebraInProof.sc.lo ^ 5 ≤ (R.q₀ : ℝ) ^ subalgebraInProof.sc.n := by
        rw [powEqExp_4 hQPos, powEqExp_4 hLoNonneg_2, powEqExp_4 hPosOfNeZeroIdentity_3, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have h1 : subalgebraInProof.x * Real.log R.q₀ ≤ subalgebraInProof.sc.n * Real.log R.q₀ := mul_le_mul_of_nonneg_right hn_ge hg0
        have h2 : (subalgebraInProof.x - 4) * Real.log subalgebraInProof.x ≤ (subalgebraInProof.x - 4) * Real.log R.q₀ :=
          mul_le_mul_of_nonneg_left hlg (by linarith)
        have h3 : 5 * D * Real.log subalgebraInProof.x ≤ (subalgebraInProof.x - 4) * Real.log subalgebraInProof.x :=
          mul_le_mul_of_nonneg_right (by linarith) hAlgebraMapNeZero
        push_cast
        linarith
      have hSubalgebraIdentity_54 : ((R.L' p).Υ : ℝ) ≤ Q * subalgebraInProof.sc.lo ^ 2 := by rw [← hQP]; exact hOneBound_29
      have hn3 : 0 ≤ (Q : ℝ) ^ R.r' * subalgebraInProof.sc.lo ^ 3 := mul_nonneg (by positivity) (pow_nonneg hLoNonneg_2.le 3)
      have : ((R.L' p).P : ℝ) ^ R.r' * ((R.L' p).Υ : ℝ) ^ 4 ≤ subalgebraInProof.q := by
        rw [hQP]
        calc (Q : ℝ) ^ R.r' * ((R.L' p).Υ : ℝ) ^ 4 ≤ (Q : ℝ) ^ R.r' * ((Q : ℝ) * subalgebraInProof.sc.lo ^ 2) ^ 4 := by
              gcongr
          _ = ((Q : ℝ) ^ R.r' * subalgebraInProof.sc.lo ^ 3) * ((Q : ℝ) ^ 4 * subalgebraInProof.sc.lo ^ 5) := by ring
          _ ≤ ((Q : ℝ) ^ R.r' * subalgebraInProof.sc.lo ^ 3) * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n := mul_le_mul_of_nonneg_left finsuppSingle_53 hn3
          _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3 := by ring
          _ ≤ subalgebraInProof.q := R.hSubalgebraBound_3
      exact_mod_cast this
  ·
    obtain ⟨hPosOfMulPosRightIdentity, hHcpos, hQQ_2, hSupp_15⟩ := natDegreeEqQ p
    have hSupp_6 : ((R.L' p).P : ℝ) = R.q₀ := by
      show ((p.1.1.P : ℕ) : ℝ) = R.q₀
      exact_mod_cast hp
    unfold LocalResolutionData.NumberFieldCloseLogHeightSetupData
    refine ⟨(hSubalgebraEqBy_5 p).le, ?_, Or.inl (hTopEqLeTrans_2 p)⟩
    have : ((R.L' p).P : ℝ) ^ subalgebraInProof.sc.n * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
      apply hByIdentity_359
      rw [hSupp_6, hSubalgebraEqExp, powEqExp_4 hPosOfNeZeroIdentity_3]
      calc Real.exp (subalgebraInProof.sc.n * Real.log R.q₀) * ((R.L' p).Υ : ℝ) ^ 2 *
            Real.exp (Real.log Q + 3 * Real.log subalgebraInProof.sc.lo)
          ≤ Real.exp (subalgebraInProof.sc.n * Real.log R.q₀) *
            Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log subalgebraInProof.sc.lo)) *
            Real.exp (Real.log Q + 3 * Real.log subalgebraInProof.sc.lo) := by
            gcongr; exact_mod_cast hSupp_15 2
        _ ≤ Real.exp (Real.log subalgebraInProof.q) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = subalgebraInProof.q := Real.exp_log hq0Impl
    exact_mod_cast this.le

end ArtinLSeries.NEqNumLeTheory
