module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraEqIic

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.RpowPosOfPosNEqTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B} {K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl : ℕ}

omit [IsGalois ℚ L] in
theorem valueNonneg_317 (c' : L ≃ₐ[ℚ] L) (P : ℕ) : 0 ≤ frobeniusWeight L c' P := by
  unfold frobeniusWeight
  split_ifs
  · positivity
  · exact le_rfl

omit [IsGalois ℚ L] in
theorem oneBound_311 (c' : L ≃ₐ[ℚ] L) (P : ℕ) : frobeniusWeight L c' P ≤ 1 := by
  unfold frobeniusWeight
  split_ifs
  · by_cases hb : Nat.card {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)} = 0
    · rw [hb, Nat.cast_zero, div_zero]
      exact zero_le_one
    · have := Nat.finite_of_card_ne_zero hb
      apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      have hinj := Nat.card_le_card_of_injective
        (fun (y : {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L) ∧ IsArithFrobAt ℤ c' P'}) =>
          (⟨y.1, y.2.1⟩ : {P' : Ideal (𝓞 L) // P' ∈ (Ideal.span {(P : ℤ)}).primesOver (𝓞 L)}))
        (fun y z h => Subtype.ext (by simpa using congrArg Subtype.val h))
      exact_mod_cast hinj
  · exact zero_le_one

theorem subalgebraLeCard_3 (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) :
    ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * (1 / ((R.L' p).P : ℝ)) ≤
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) *
        (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) := by
  have h := R.subalgebraEqIic (fun P _ => 1 / (P : ℝ))
  have h' : ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * (1 / ((R.L' p).P : ℝ)) =
      ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
        Real.log P * ∑ c', frobeniusWeight L c' P * (1 / (P : ℝ)) := h
  rw [h']
  have hM : 1 ≤ R.q₀ ^ 2 := Nat.one_le_pow _ _ R.primeInProof_2.pos
  have hMeasureLeAdd : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hG : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hH : ∑ i ∈ Finset.Icc 1 (R.q₀ ^ 2), (1 / (i : ℝ)) ≤ 1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) := by
    have := harmonic_le_one_add_log (R.q₀ ^ 2)
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  calc ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
        Real.log P * ∑ c', frobeniusWeight L c' P * (1 / (P : ℝ))
      ≤ ∑ P ∈ Finset.Iic (R.q₀ ^ 2) with P.Prime ∧ K₀ < P,
          Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ))) := by
        apply Finset.sum_le_sum
        intro P hP
        simp only [Finset.mem_filter, Finset.mem_Iic] at hP
        have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP.2.1.one_lt.le
        have hLogLeS : Real.log P ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hP.1)
        have hinv : 0 ≤ 1 / (P : ℝ) := by positivity
        have hsum : ∑ c', frobeniusWeight L c' P * (1 / (P : ℝ)) ≤
            (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ)) := by
          calc ∑ c', frobeniusWeight L c' P * (1 / (P : ℝ)) ≤ ∑ _c' : L ≃ₐ[ℚ] L, 1 * (1 / (P : ℝ)) :=
                Finset.sum_le_sum fun c' _ => mul_le_mul_of_nonneg_right (oneBound_311 c' P) hinv
            _ = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul]
        have hRangeEqSumNonneg : 0 ≤ ∑ c', frobeniusWeight L c' P * (1 / (P : ℝ)) :=
          Finset.sum_nonneg fun c' _ => mul_nonneg (valueNonneg_317 c' P) hinv
        exact mul_le_mul hLogLeS hsum hRangeEqSumNonneg hMeasureLeAdd
    _ ≤ ∑ P ∈ Finset.Icc 1 (R.q₀ ^ 2),
          Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (1 / (P : ℝ))) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro P hP
          simp only [Finset.mem_filter, Finset.mem_Iic] at hP
          exact Finset.mem_Icc.mpr ⟨hP.2.1.one_lt.le, hP.1⟩
        · intro P _ _
          exact mul_nonneg hMeasureLeAdd (mul_nonneg hG (by positivity))
    _ = Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          ∑ P ∈ Finset.Icc 1 (R.q₀ ^ 2), (1 / (P : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hH (mul_nonneg hMeasureLeAdd hG)
    _ = _ := by ring

theorem powLeSqrt_9 (G e x n a₀ valueEqZero_22 : ℝ) (hG : 0 ≤ G) (he : 0 ≤ e) (hx : 2 ≤ x)
    (hxC : 6912 * G ^ 2 * (1 + e) ^ 2 ≤ x) (hn0Impl : 0 ≤ n) (hn : n ≤ 2 * x) (hAlgebraMapNeZero : 0 ≤ valueEqZero_22)
    (hl : valueEqZero_22 ≤ 2 * (1 + e) * x) (ha : 0 ≤ a₀) :
    G * valueEqZero_22 * (1 + valueEqZero_22) * (96 * G * n ^ 2 * a₀ * (x ^ 27)⁻¹) ≤ a₀ / (3 * Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have hSqrtEqSqrtPos_2 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx : Real.sqrt x ≤ x := by
    calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = x := Real.sqrt_sq hx0.le
  rw [le_div_iff₀ (by positivity)]
  have hl1Impl : 1 + valueEqZero_22 ≤ 3 * (1 + e) * x := by nlinarith
  have hA : G * valueEqZero_22 * (1 + valueEqZero_22) ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 := by
    have : valueEqZero_22 * (1 + valueEqZero_22) ≤ (2 * (1 + e) * x) * (3 * (1 + e) * x) :=
      mul_le_mul hl hl1Impl (by linarith) (by positivity)
    calc G * valueEqZero_22 * (1 + valueEqZero_22) = G * (valueEqZero_22 * (1 + valueEqZero_22)) := by ring
      _ ≤ G * ((2 * (1 + e) * x) * (3 * (1 + e) * x)) :=                    mul_le_mul_of_nonneg_left this hG
      _ = 6 * G * (1 + e) ^ 2 * x ^ 2 := by ring
  have hA0Impl : 0 ≤ G * valueEqZero_22 * (1 + valueEqZero_22) := mul_nonneg (mul_nonneg hG hAlgebraMapNeZero) (by linarith)
  have hB : n ^ 2 ≤ 4 * x ^ 2 := by nlinarith
  have hR0Impl : 0 ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) (sq_nonneg _)) (sq_nonneg _)
  have hAB : G * valueEqZero_22 * (1 + valueEqZero_22) * n ^ 2 ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) :=
    mul_le_mul hA hB (sq_nonneg n) hR0Impl
  have hMulEqGcdA : G * valueEqZero_22 * (1 + valueEqZero_22) * n ^ 2 * Real.sqrt x ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) * x :=
    mul_le_mul hAB hsx hSqrtEqSqrtPos_2.le (mul_nonneg hR0Impl (by positivity))
  have hD : 0 ≤ 288 * G * a₀ * (x ^ 27)⁻¹ := by
    have : 0 ≤ (x ^ 27)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hG) ha) this
  have hLogHeightEqBy : x ^ 6 ≤ x ^ 27 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hend : a₀ * (x ^ 6 * (x ^ 27)⁻¹) ≤ a₀ := by
    apply mul_le_of_le_one_right ha
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ hLogHeightEqBy (by positivity)
  have hSubalgebraEqLeTrans_2 : 0 ≤ x ^ 5 * a₀ * (x ^ 27)⁻¹ := by
    have : 0 ≤ (x ^ 27)⁻¹ := by positivity
    exact mul_nonneg (mul_nonneg (by positivity) ha) this
  calc G * valueEqZero_22 * (1 + valueEqZero_22) * (96 * G * n ^ 2 * a₀ * (x ^ 27)⁻¹) * (3 * Real.sqrt x)
      = G * valueEqZero_22 * (1 + valueEqZero_22) * n ^ 2 * Real.sqrt x * (288 * G * a₀ * (x ^ 27)⁻¹) := by ring
    _ ≤ 6 * G * (1 + e) ^ 2 * x ^ 2 * (4 * x ^ 2) * x * (288 * G * a₀ * (x ^ 27)⁻¹) :=
        mul_le_mul_of_nonneg_right hMulEqGcdA hD
    _ = (6912 * G ^ 2 * (1 + e) ^ 2) * (x ^ 5 * a₀ * (x ^ 27)⁻¹) := by ring
    _ ≤ x * (x ^ 5 * a₀ * (x ^ 27)⁻¹) := mul_le_mul_of_nonneg_right hxC hSubalgebraEqLeTrans_2
    _ = a₀ * (x ^ 6 * (x ^ 27)⁻¹) := by ring
    _ ≤ a₀ := hend

theorem cardBound_260 (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl) (hx : 2 ≤ subalgebraInProof.x) (p : R.supp) :
    8 * Fintype.card (L ≃ₐ[ℚ] L) * (subalgebraInProof.sc.n : ℝ) ^ 2 * (R.L' p).expInProof_12 ((R.L' p).intermediateFieldAlgebraicClosure - (R.L' p).m₁) /
        (R.L' p).P *
      ((((⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).localResolutionData_2 + 1 / (((R.L' p).N₁ : ℝ) - 1)) ≤
    1 / ((R.L' p).P : ℝ) *
      (96 * Fintype.card (L ≃ₐ[ℚ] L) * (subalgebraInProof.sc.n : ℝ) ^ 2 * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-27 : ℝ)) := by
  set E := R.L' p with hE
  have hx1 : 1 ≤ subalgebraInProof.x := by linarith
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have ha := R.hANonneg
  have hh : 0 < subalgebraInProof.h := lt_of_lt_of_le (pow_pos (by linarith [R.hZBound]) _) R.hGamLeSubalgebra
  have ha₀ : 0 < subalgebraInProof.a₀ := mul_pos hh hx0
  have ncardInProof_6 : 5 ≤ E.P := E.mBound
  have hPosOfMulPosRightIdentity : (0 : ℝ) < E.P := by exact_mod_cast (show 0 < E.P by omega)
  have hLogLeS : 0 < Real.log (E.P : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < E.P by omega))
  have realInProof_63 : (E.N₁ : ℝ) * E.m₁ * E.g.η = Real.log (E.P : ℝ) := E.cellInProof
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hLe_11
  have hPrimesOver : (0 : ℝ) < E.m₁ := by exact_mod_cast (show 0 < E.m₁ by have := E.hOneBound_2; omega)
  have hη : 0 < E.g.η := by
    rcases lt_or_ge 0 E.g.η with h | h
    · exact h
    · nlinarith [mul_pos (show (0 : ℝ) < E.N₁ by linarith) hPrimesOver]
  have hLogIdentity_326 : E.m₁ = ⌈Real.log (E.P : ℝ) * subalgebraInProof.x ^ (a + 30)⌉₊ := R.hLogIdentity_2 p.1 p.2
  have hLogEqBy_177 : Real.log (E.P : ℝ) * subalgebraInProof.x ^ (a + 30) ≤ E.m₁ := by
    rw [hLogIdentity_326]; exact Nat.le_ceil _
  have hxa : 0 < subalgebraInProof.x ^ (a + 30) := Real.rpow_pos_of_pos hx0 _
  have hSubalgebraEqBy_49 : (E.N₁ : ℝ) * E.g.η ≤ subalgebraInProof.x ^ (-(a + 30)) := by
    have h1 : (E.N₁ : ℝ) * E.g.η = Real.log (E.P : ℝ) / E.m₁ := by
      rw [eq_div_iff hPrimesOver.ne', ← realInProof_63]; ring
    rw [h1, Real.rpow_neg hx0.le, div_le_iff₀ hPrimesOver]
    calc Real.log (E.P : ℝ) = (subalgebraInProof.x ^ (a + 30))⁻¹ * (Real.log (E.P : ℝ) * subalgebraInProof.x ^ (a + 30)) := by
          field_simp
      _ ≤ (subalgebraInProof.x ^ (a + 30))⁻¹ * E.m₁ := mul_le_mul_of_nonneg_left hLogEqBy_177 (inv_nonneg.mpr hxa.le)
  have hlen : E.localResolutionData_2 ≤ E.N₁ * E.g.η := by
    show ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η
    nlinarith
  have hlen0 : 0 ≤ E.localResolutionData_2 := by
    show 0 ≤ ((E.N₁ : ℝ) - 1) * E.g.η
    exact mul_nonneg (by linarith) hη.le
  have hy1 : 1 ≤ subalgebraInProof.x ^ (a + 3) := Real.one_le_rpow hx1 (by linarith)
  have hceil : (((⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) ≤ 3 * subalgebraInProof.x ^ (a + 3) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ subalgebraInProof.x ^ (a + 3) by linarith)
    linarith
  have hprodImpl : (((⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.localResolutionData_2 ≤ 3 * subalgebraInProof.x ^ (-27 : ℝ) := by
    calc (((⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.localResolutionData_2 ≤ (3 * subalgebraInProof.x ^ (a + 3)) * subalgebraInProof.x ^ (-(a + 30)) :=
          mul_le_mul hceil (hlen.trans hSubalgebraEqBy_49) hlen0 (by positivity)
      _ = 3 * subalgebraInProof.x ^ (-27 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hx0]
          congr 2
          ring
  have hSubalgebraIdentity_60 : E.N₁ = ⌈subalgebraInProof.x ^ (2 * (a + 30))⌉₊ := R.hSubalgebraIdentity p.1 p.2
  have hSubalgebraEqLeCeil_3 : subalgebraInProof.x ^ (2 * (a + 30)) ≤ E.N₁ := by rw [hSubalgebraIdentity_60]; exact Nat.le_ceil _
  have pointsInProof_14 : subalgebraInProof.x ^ (28 : ℝ) ≤ subalgebraInProof.x ^ (2 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hSubalgebraIdentity_63 : subalgebraInProof.x ^ (28 : ℝ) = subalgebraInProof.x * subalgebraInProof.x ^ (27 : ℝ) := by
    rw [show (28 : ℝ) = 1 + 27 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have ht1Impl : 1 ≤ subalgebraInProof.x ^ (27 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have h2t : 2 * subalgebraInProof.x ^ (27 : ℝ) ≤ subalgebraInProof.x * subalgebraInProof.x ^ (27 : ℝ) := mul_le_mul_of_nonneg_right hx (by linarith)
  have hSubalgebraEqBy_43 : subalgebraInProof.x ^ (27 : ℝ) ≤ (E.N₁ : ℝ) - 1 := by
    have h3 : 2 * subalgebraInProof.x ^ (27 : ℝ) ≤ (E.N₁ : ℝ) := by
      calc 2 * subalgebraInProof.x ^ (27 : ℝ) ≤ subalgebraInProof.x * subalgebraInProof.x ^ (27 : ℝ) := h2t
        _ = subalgebraInProof.x ^ (28 : ℝ) := hSubalgebraIdentity_63.symm
        _ ≤ subalgebraInProof.x ^ (2 * (a + 30)) := pointsInProof_14
        _ ≤ E.N₁ := hSubalgebraEqLeCeil_3
    generalize subalgebraInProof.x ^ (27 : ℝ) = t at h3 ht1Impl ⊢
    generalize ((E.N₁ : ℕ) : ℝ) = N at h3 ⊢
    linarith
  have hlast : 1 / ((E.N₁ : ℝ) - 1) ≤ subalgebraInProof.x ^ (-27 : ℝ) := by
    rw [Real.rpow_neg hx0.le, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) hSubalgebraEqBy_43
  have hF : (((⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.localResolutionData_2 + 1 / ((E.N₁ : ℝ) - 1) ≤ 4 * subalgebraInProof.x ^ (-27 : ℝ) := by
    linarith
  have hF0 : 0 ≤ (((⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.localResolutionData_2 + 1 / ((E.N₁ : ℝ) - 1) := by
    have : 0 ≤ 1 / ((E.N₁ : ℝ) - 1) := one_div_nonneg.mpr (by linarith)
    have : 0 ≤ (((⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.localResolutionData_2 := mul_nonneg (by positivity) hlen0
    linarith
  have hlowImpl : E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁) ≤ 3 * subalgebraInProof.a₀ := by
    have h1 : R.β * Real.exp ((((E.intermediateFieldAlgebraicClosure : ℝ) - 1 - E.m₁)) * E.N₁ * E.g.η) < subalgebraInProof.h * subalgebraInProof.x :=
      R.hExpStrictBound p.1 p.2
    have h2 : E.g.β = R.β := R.hEqInProof_5 p.1 p.2
    have hdefImpl : E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁) = E.g.β * Real.exp (((E.intermediateFieldAlgebraicClosure - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) := rfl
    have hexpImpl : Real.exp (((E.intermediateFieldAlgebraicClosure - E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η) =
        Real.exp ((((E.intermediateFieldAlgebraicClosure : ℝ) - 1 - E.m₁)) * E.N₁ * E.g.η) * Real.exp (E.N₁ * E.g.η) := by
      rw [← Real.exp_add, Nat.cast_sub E.hLe_27]
      congr 1
      ring
    have hB : Real.exp (E.N₁ * E.g.η) ≤ 3 := by
      have hLamEqZeroLe : (E.N₁ : ℝ) * E.g.η ≤ 1 := le_trans E.hMulBound_4 (by norm_num)
      calc Real.exp (E.N₁ * E.g.η) ≤ Real.exp 1 := Real.exp_le_exp.mpr hLamEqZeroLe
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hB0 := Real.exp_pos ((E.N₁ : ℝ) * E.g.η)
    have hIdealEqHa : subalgebraInProof.a₀ = subalgebraInProof.h * subalgebraInProof.x := rfl
    rw [hdefImpl, hexpImpl, h2, hIdealEqHa, ← mul_assoc]
    nlinarith [mul_pos hh hx0]
  have hK : (0 : ℝ) ≤ 8 * Fintype.card (L ≃ₐ[ℚ] L) * (subalgebraInProof.sc.n : ℝ) ^ 2 := by positivity
  calc 8 * Fintype.card (L ≃ₐ[ℚ] L) * (subalgebraInProof.sc.n : ℝ) ^ 2 * E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁) / E.P *
        ((((⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * E.localResolutionData_2 + 1 / ((E.N₁ : ℝ) - 1))
      ≤ 8 * Fintype.card (L ≃ₐ[ℚ] L) * (subalgebraInProof.sc.n : ℝ) ^ 2 * (3 * subalgebraInProof.a₀) / E.P * (4 * subalgebraInProof.x ^ (-27 : ℝ)) := by
        apply mul_le_mul _ hF hF0 (div_nonneg (mul_nonneg hK (by linarith)) hPosOfMulPosRightIdentity.le)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlowImpl hK) hPosOfMulPosRightIdentity.le
    _ = 1 / (E.P : ℝ) * (96 * Fintype.card (L ≃ₐ[ℚ] L) * (subalgebraInProof.sc.n : ℝ) ^ 2 * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-27 : ℝ)) := by
        ring

theorem subalgebraBound_19 (β₀ A a : ℝ) (K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl c : ℕ) (B : ℝ) : ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
      ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 *
          (8 * Fintype.card (L ≃ₐ[ℚ] L) * (subalgebraInProof.sc.n : ℝ) ^ 2 * (R.L' p).expInProof_12 ((R.L' p).intermediateFieldAlgebraicClosure - (R.L' p).m₁) /
              (R.L' p).P *
            ((((⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).localResolutionData_2 + 1 / (((R.L' p).N₁ : ℝ) - 1))) ≤
        subalgebraInProof.a₀ / (3 * Real.sqrt subalgebraInProof.x) := by
  refine ⟨max 2 (6912 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (1 + ((a + 12) * c + 10 * (a + 8))) ^ 2), ?_⟩
  intro subalgebraInProof R hx
  set e : ℝ := (a + 12) * c + 10 * (a + 8) with measurableEquivPiFinSuccAbove
  have hx2 : 2 ≤ subalgebraInProof.x := le_trans (le_max_left _ _) hx
  have hxC : 6912 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (1 + e) ^ 2 ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hx1 : 1 ≤ subalgebraInProof.x := by linarith
  have ha := R.hANonneg
  have he : 0 ≤ e := add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg c)) (by linarith)
  have hh : 0 < subalgebraInProof.h := lt_of_lt_of_le (pow_pos (by linarith [R.hZBound]) _) R.hGamLeSubalgebra
  have ha₀ : 0 ≤ subalgebraInProof.a₀ := (mul_pos hh hx0).le
  have hG : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
  have hn : (subalgebraInProof.sc.n : ℝ) ≤ 2 * subalgebraInProof.x := by
    have h1 : subalgebraInProof.sc.n = ⌈subalgebraInProof.x⌉₊ := subalgebraInProof.isDedekindDomainNeIsIntegral.n_eq
    rw [h1]
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have hqleImpl : (R.q₀ : ℝ) ≤ 2 * subalgebraInProof.x ^ e := by
    refine R.hSubalgebraBound.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 ?_) (by norm_num))
    have : (cH : ℝ) ≤ c := by exact_mod_cast R.hCHLeC
    rw [measurableEquivPiFinSuccAbove]
    nlinarith
  have hq0Impl : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.two_le
  have logInProof_150 : Real.log R.q₀ ≤ (1 + e) * subalgebraInProof.x := by
    have h1 : Real.log R.q₀ ≤ Real.log (2 * subalgebraInProof.x ^ e) := Real.log_le_log (by linarith) hqleImpl
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
    have h2 := Real.log_two_lt_d9
    have h3 : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have h4 : e * Real.log subalgebraInProof.x ≤ e * subalgebraInProof.x := mul_le_mul_of_nonneg_left h3 he
    nlinarith
  have hMDivisibility_2 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) = 2 * Real.log R.q₀ := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have hLogEqLogNonneg_100 : 0 ≤ Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ R.primeInProof_2.pos)
  have hLogEqBy_342 : Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) ≤ 2 * (1 + e) * subalgebraInProof.x := by
    rw [hMDivisibility_2]
    nlinarith
  have memComplSingletonIff_3 : subalgebraInProof.x ^ (-27 : ℝ) = (subalgebraInProof.x ^ 27)⁻¹ := by
    rw [Real.rpow_neg hx0.le]
    norm_cast
  have hC0Impl : 0 ≤ 96 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (subalgebraInProof.sc.n : ℝ) ^ 2 * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-27 : ℝ) := by
    have : 0 ≤ subalgebraInProof.x ^ (-27 : ℝ) := (Real.rpow_pos_of_pos hx0 _).le
    exact mul_nonneg (mul_nonneg (by positivity) ha₀) this
  calc ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 *
          (8 * Fintype.card (L ≃ₐ[ℚ] L) * (subalgebraInProof.sc.n : ℝ) ^ 2 * (R.L' p).expInProof_12 ((R.L' p).intermediateFieldAlgebraicClosure - (R.L' p).m₁) /
              (R.L' p).P *
            ((((⌈subalgebraInProof.x ^ (a + 3)⌉₊ : ℕ) : ℝ) + 1) * (R.L' p).localResolutionData_2 + 1 / (((R.L' p).N₁ : ℝ) - 1)))
      ≤ ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * (1 / ((R.L' p).P : ℝ) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (subalgebraInProof.sc.n : ℝ) ^ 2 * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-27 : ℝ))) :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (cardBound_260 R hx2 p) (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    _ = (∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * (1 / ((R.L' p).P : ℝ))) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (subalgebraInProof.sc.n : ℝ) ^ 2 * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-27 : ℝ)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Real.log ((R.q₀ ^ 2 : ℕ) : ℝ) *
          (1 + Real.log ((R.q₀ ^ 2 : ℕ) : ℝ))) *
          (96 * Fintype.card (L ≃ₐ[ℚ] L) * (subalgebraInProof.sc.n : ℝ) ^ 2 * subalgebraInProof.a₀ * subalgebraInProof.x ^ (-27 : ℝ)) :=
        mul_le_mul_of_nonneg_right (subalgebraLeCard_3 R) hC0Impl
    _ ≤ subalgebraInProof.a₀ / (3 * Real.sqrt subalgebraInProof.x) := by
        rw [memComplSingletonIff_3]
        exact powLeSqrt_9 _ _ _ _ _ _ hG he hx2 hxC (Nat.cast_nonneg _) hn hLogEqLogNonneg_100 hLogEqBy_342 ha₀

end ArtinLSeries.RpowPosOfPosNEqTheory
