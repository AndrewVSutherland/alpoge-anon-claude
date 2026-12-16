module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.UnivEqSum

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.ExistsPropLtCeilTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem oneLeLog_7 {x : ℝ} (hx : 3 ≤ x) :
    1 ≤ ⌈x * Real.log x ^ 2⌉₊ / 2 ∧ (⌈x * Real.log x ^ 2⌉₊ : ℝ) ≤ x ^ 4 := by
  have hx0 : 0 < x := by linarith
  have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
  have logInProof_152 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hLogIdentity_8 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hl2Impl : 1 ≤ Real.log x ^ 2 := one_le_pow₀ logInProof_152
  have hy : (1 : ℝ) < x * Real.log x ^ 2 := by nlinarith
  have h2 : 1 < ⌈x * Real.log x ^ 2⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hy)
  refine ⟨by omega, ?_⟩
  have hc := Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg (Real.log x)))
  have hsq : Real.log x ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hLogIdentity_8 2
  have h3 : x * Real.log x ^ 2 ≤ x ^ 3 := by
    calc x * Real.log x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left hsq hx0.le
      _ = x ^ 3 := by ring
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ (by linarith)
  have h4 : x ^ 4 = x * x ^ 3 := by ring
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx3)]

theorem powLeExp_8 {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ^ 4 ≤ x ^ (4 * (a + 30)) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (4 : ℝ) ≤ 4 * (a + 30) by linarith)
  have e : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast]
    norm_num
  rwa [e] at h

theorem xLePow_39 {x a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) : x ≤ x ^ (a + 30) := by
  have h := Real.rpow_le_rpow_of_exponent_le hx (show (1 : ℝ) ≤ a + 30 by linarith)
  rwa [Real.rpow_one] at h

variable (E : LocalResolutionData L)

theorem valuePos_274 (j : ℕ) : 0 < E.expInProof_12 j :=
  mul_pos E.g.hValuePos (Real.exp_pos _)

theorem mulLeMulOfNonnegLeftExpLeExpLe {i j : ℕ} (h : i ≤ j) : E.expInProof_12 i ≤ E.expInProof_12 j := by
  unfold LocalResolutionData.expInProof_12
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) E.g.hValuePos.le
  have hN : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hij : (i : ℝ) ≤ j := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hij hN) E.g.hValuePos_2.le

theorem localResolutionDataMemIUnionLt {j : ℕ} {μ : ℝ} (h : μ ∈ E.framePre_2 j) : E.expInProof_12 j < μ := by
  simp only [LocalResolutionData.framePre_2, Set.mem_iUnion, exists_prop] at h
  obtain ⟨t, ht, hμ⟩ := h
  simp only [LocalResolutionData.framePre, Finset.mem_Ico] at ht
  have hη := E.g.hValuePos_2
  have hβ := E.g.hValuePos
  obtain ⟨h1, -⟩ := hμ
  refine lt_of_le_of_lt ?_ h1
  unfold LocalResolutionData.expInProof_12
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
  have hjtImpl : ((j : ℝ) * E.N₁) ≤ t := by exact_mod_cast ht.1
  exact mul_le_mul_of_nonneg_right hjtImpl hη.le

end ArtinLSeries.ExistsPropLtCeilTheory

namespace ArtinLSeries.IsGaloisSqrtTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArtinLSeries.ExistsPropLtCeilTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem subalgebraDistinct_2 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x → ∀ p : R.supp,
      1 ≤ subalgebraInProof.mvPolynomialInProof_5 / 2 ∧ (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ (R.L' p).Z ∧ 0 < ((R.L' p).A : ℝ) ∧
      ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * (2 * subalgebraInProof.a₀) / (R.L' p).P ≤ (R.L' p).A ∧
      ∀ (k : R.cardCharZero) (τ : L ≃ₐ[ℚ] L) (j : ℕ), (R.L' p).flat subalgebraInProof.a₀ (R.S k) τ j ≠ 0 →
        j + (R.L' p).m₁ < (R.L' p).intermediateFieldAlgebraicClosure ∧ (R.L' p).expInProof_12 (j + 1) ≤ 2 * subalgebraInProof.a₀ := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B
  refine ⟨max x₁ 3, fun subalgebraInProof R hx p => ?_⟩
  have hx3 : (3 : ℝ) ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  have hF := (hx₁ subalgebraInProof R (le_trans (le_max_left _ _) hx)).1
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have ha := R.hANonneg
  obtain ⟨hLogBound_124, hmqImpl⟩ := oneLeLog_7 hx3
  have hPowEqBy_2 : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ subalgebraInProof.x ^ 4 := hmqImpl
  have hq1Impl : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.one_lt.le
  have hcard : 3 ≤ 10 * Fintype.card (L ≃ₐ[ℚ] L) := by
    have := Fintype.card_pos_iff.2 ⟨(1 : L ≃ₐ[ℚ] L)⟩
    omega
  have hq3 : (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ hq1Impl hcard
  have hPowLeX_3 := powLeExp_8 (by linarith : (1 : ℝ) ≤ subalgebraInProof.x) ha
  have hPowEqOneLePow_58 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ hq1Impl
  have hSubalgebraEqRpowNonneg : 0 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have hAevalIdentity_10 : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    calc (subalgebraInProof.mvPolynomialInProof_5 : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ subalgebraInProof.x ^ (4 * (a + 30)) * (R.q₀ : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (hPowEqBy_2.trans hPowLeX_3) (by positivity)
      _ = (R.q₀ : ℝ) ^ 3 * subalgebraInProof.x ^ (4 * (a + 30)) := mul_comm _ _
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * subalgebraInProof.x ^ (4 * (a + 30)) :=
          mul_le_mul_of_nonneg_right hq3 hSubalgebraEqRpowNonneg
      _ ≤ R.Z := R.hCardLeZ
  have hSubalgebraEqBy : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ R.Z := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) subalgebraInProof.mvPolynomialInProof_5) (sub_nonneg.2 hPowEqOneLePow_58)]
  have hZ0 : 0 < R.Z := by linarith [R.hZBound]
  have hh : 0 < subalgebraInProof.h := lt_of_lt_of_le (pow_pos hZ0 _) R.hGamLeSubalgebra
  have hSubalgebraIdentity_62 : subalgebraInProof.a₀ = subalgebraInProof.h * subalgebraInProof.x := rfl
  have ha₀ : 0 < subalgebraInProof.a₀ := by rw [hSubalgebraIdentity_62]; exact mul_pos hh hx0
  have hq0Impl : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := pow_pos (by linarith) 3
  have hExpPosIdentity : 0 < R.β := by rw [R.β_eq]; exact div_pos (mul_pos hh hx0) hq0Impl
  have hEZ : (R.L' p).Z = R.Z := rfl
  have hByIdentity_119 : (R.L' p).g.β = R.β := R.hEqInProof_5 p.1 p.2
  have hA : ((R.L' p).A : ℝ) = R.β * R.Z := by
    show (((R.L' p).g.β * (R.L' p).Z).toNNReal : ℝ) = _
    rw [hByIdentity_119, hEZ, Real.coe_toNNReal _ (mul_pos hExpPosIdentity hZ0).le]
  refine ⟨hLogBound_124, hSubalgebraEqBy, by rw [hA]; exact mul_pos hExpPosIdentity hZ0, ?_, ?_⟩
  · rw [hA]
    have hP : (1 : ℝ) ≤ ((R.L' p).P : ℝ) := by
      have h5 : 1 ≤ (R.L' p).P := le_trans (by norm_num) (R.L' p).mBound
      exact_mod_cast h5
    have hd : ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * 2 ≤ subalgebraInProof.mvPolynomialInProof_5 := by exact_mod_cast Nat.div_mul_le_self subalgebraInProof.mvPolynomialInProof_5 2
    have hnum : 0 ≤ ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * (2 * subalgebraInProof.a₀) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    calc ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * (2 * subalgebraInProof.a₀) / (R.L' p).P ≤ ((subalgebraInProof.mvPolynomialInProof_5 / 2 : ℕ) : ℝ) * (2 * subalgebraInProof.a₀) :=
          div_le_self hnum hP
      _ ≤ subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.a₀ := by nlinarith
      _ ≤ R.β * R.Z := by
          rw [R.β_eq, hSubalgebraIdentity_62, div_mul_eq_mul_div, le_div_iff₀ hq0Impl]
          nlinarith [mul_le_mul_of_nonneg_left hAevalIdentity_10 (mul_pos hh hx0).le]
  · intro k τ j hflatImpl
    have iteratedDerivInProof_2 := hF p (R.subalgebraInProof_18 k)
    rcases ((R.L' p).framePre_2 j).eq_empty_or_nonempty with hj | ⟨μ, hμ⟩
    · exact absurd (ArtinLSeries.SInfNonnegSumSubtypeTheory.flatEqZero_2 (E := R.L' p) (a₀ := subalgebraInProof.a₀) (S := R.S) k τ j hj)
        hflatImpl
    have hvImpl : ((R.L' p).flat subalgebraInProof.a₀ (R.S k) τ j : ℝ) ≤ R.S k τ (Real.log (subalgebraInProof.a₀ / μ)) :=
      ArtinLSeries.SInfNonnegSumSubtypeTheory.flatLeLog iteratedDerivInProof_2 ⟨k, rfl⟩ τ j hμ
    have h1 : (1 : ℝ) ≤ ((R.L' p).flat subalgebraInProof.a₀ (R.S k) τ j : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hflatImpl
    have hS : R.S k τ (Real.log (subalgebraInProof.a₀ / μ)) ≠ 0 := by
      intro h0
      rw [h0] at hvImpl
      linarith
    have hsupp := (iteratedDerivInProof_2.supp ⟨k, rfl⟩ τ (Real.log (subalgebraInProof.a₀ / μ)) hS).2
    have hlowImpl := localResolutionDataMemIUnionLt (R.L' p) hμ
    have hμ0 : 0 < μ := lt_trans (valuePos_274 (R.L' p) j) hlowImpl
    have hmuImpl : subalgebraInProof.a₀ * Real.exp (-Real.log (subalgebraInProof.a₀ / μ)) = μ := by
      rw [Real.exp_neg, Real.exp_log (div_pos ha₀ hμ0)]
      field_simp
    rw [hmuImpl] at hsupp
    have hExpBound_11 : (R.L' p).m₁ ≤ (R.L' p).intermediateFieldAlgebraicClosure := (R.L' p).hLe_27
    have hjltImpl : j + (R.L' p).m₁ < (R.L' p).intermediateFieldAlgebraicClosure := by
      by_contra hc
      push_neg at hc
      have := mulLeMulOfNonnegLeftExpLeExpLe (R.L' p) (show (R.L' p).intermediateFieldAlgebraicClosure - (R.L' p).m₁ ≤ j by omega)
      linarith
    refine ⟨hjltImpl, (mulLeMulOfNonnegLeftExpLeExpLe (R.L' p) (show j + 1 ≤ (R.L' p).intermediateFieldAlgebraicClosure - (R.L' p).m₁ by omega)).trans ?_⟩
    have htop : R.β * Real.exp ((((R.L' p).intermediateFieldAlgebraicClosure : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) <
        subalgebraInProof.a₀ := R.hExpStrictBound p.1 p.2
    have realInProof_63 : ((R.L' p).N₁ : ℝ) * (R.L' p).m₁ * (R.L' p).g.η = Real.log ((R.L' p).P : ℝ) :=
      (R.L' p).cellInProof
    have hm1 : (R.L' p).m₁ = ⌈Real.log ((R.L' p).P : ℝ) * subalgebraInProof.x ^ (a + 30)⌉₊ := R.hLogIdentity_2 p.1 p.2
    have hLogEqBy_177 : Real.log ((R.L' p).P : ℝ) * subalgebraInProof.x ^ (a + 30) ≤ (R.L' p).m₁ := by
      rw [hm1]
      exact Nat.le_ceil _
    have hValueNonneg_30 : 0 < Real.log ((R.L' p).P : ℝ) := by
      have h5 : 1 < (R.L' p).P := lt_of_lt_of_le (by norm_num) (R.L' p).mBound
      exact Real.log_pos (by exact_mod_cast h5)
    have hc0 : 0 ≤ ((R.L' p).N₁ : ℝ) * (R.L' p).g.η :=
      mul_nonneg (Nat.cast_nonneg _) (R.L' p).g.hValuePos_2.le
    have hX : 3 ≤ subalgebraInProof.x ^ (a + 30) := hx3.trans (xLePow_39 (by linarith) ha)
    have hcmImpl : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (R.L' p).m₁ = Real.log ((R.L' p).P : ℝ) := by
      rw [← realInProof_63]
      ring
    have e1 : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((R.L' p).P : ℝ) * subalgebraInProof.x ^ (a + 30)) ≤
        Real.log ((R.L' p).P : ℝ) :=
      (mul_le_mul_of_nonneg_left hLogEqBy_177 hc0).trans hcmImpl.le
    have hcXImpl : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * subalgebraInProof.x ^ (a + 30) ≤ 1 := by
      by_contra hcon
      push_neg at hcon
      have h3 := mul_lt_mul_of_pos_left hcon hValueNonneg_30
      have h4 : Real.log ((R.L' p).P : ℝ) * (((R.L' p).N₁ : ℝ) * (R.L' p).g.η * subalgebraInProof.x ^ (a + 30)) =
          ((R.L' p).N₁ : ℝ) * (R.L' p).g.η * (Real.log ((R.L' p).P : ℝ) * subalgebraInProof.x ^ (a + 30)) := by ring
      linarith
    have hc2Impl : ((R.L' p).N₁ : ℝ) * (R.L' p).g.η ≤ Real.log 2 := by
      nlinarith [Real.log_two_gt_d9, mul_nonneg hc0 (sub_nonneg.2 hX)]
    have hWithZeroIdentity_2 : Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) ≤ 2 :=
      (Real.exp_le_exp.2 hc2Impl).trans (Real.exp_log (by norm_num)).le
    have hsplit : (R.L' p).expInProof_12 ((R.L' p).intermediateFieldAlgebraicClosure - (R.L' p).m₁) =
        R.β * Real.exp ((((R.L' p).intermediateFieldAlgebraicClosure : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) *
          Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) := by
      have e : (((R.L' p).intermediateFieldAlgebraicClosure : ℝ) - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η =
          (((R.L' p).intermediateFieldAlgebraicClosure : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η +
            (R.L' p).N₁ * (R.L' p).g.η := by ring
      unfold LocalResolutionData.expInProof_12
      rw [hByIdentity_119, Nat.cast_sub hExpBound_11, e, Real.exp_add]
      ring
    rw [hsplit]
    calc R.β * Real.exp ((((R.L' p).intermediateFieldAlgebraicClosure : ℝ) - 1 - (R.L' p).m₁) * (R.L' p).N₁ * (R.L' p).g.η) *
          Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) ≤
          subalgebraInProof.a₀ * Real.exp (((R.L' p).N₁ : ℝ) * (R.L' p).g.η) :=
          mul_le_mul_of_nonneg_right htop.le (Real.exp_pos _).le
      _ ≤ subalgebraInProof.a₀ * 2 := mul_le_mul_of_nonneg_left hWithZeroIdentity_2 ha₀.le
      _ = 2 * subalgebraInProof.a₀ := mul_comm _ _

end ArtinLSeries.IsGaloisSqrtTheory

end
