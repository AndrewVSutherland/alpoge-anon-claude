import P.AbcPolynomialMethod.CurveHouseBounds.Arithmetic
import P.AbcPolynomialMethod.CurveHouseBounds.ArithmeticAbelianHeights
import P.AbcPolynomialMethod.CurveHouseBounds.Arithmetic4
import P.AbcPolynomialMethod.CurveHouseBounds.Arithmetic2

noncomputable section

namespace ExplicitBounds.CurvesImpl

open NumberField Polynomial Module ArithmeticProofFramework Arithmetic Arithmetic.D ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def arithmeticInProof_44 (cm isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cm a N d + isAdicCompleteIdeal a N d * (cm a N d + 1)

private theorem logLeLam_4 {F : Type} [Field F] [NumberField F]
    (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F) :
    1 + Real.log |(discr F : ℝ)| ≤ abcStatementLam G α β lam := by
  unfold abcStatementLam
  linarith [supportCoeffNonneg_2 G, valueNonneg_2 α, valueNonneg_2 β, valueNonneg_107 lam]

theorem numberFieldFinrank :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (subringInProof_4 F)[X]) (α β : F) (lam : subringInProof_4 F), DataImpl a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      1 ≤ d ∧ 1 ≤ abcStatementLam G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ abcStatementLam G α β lam ∧
      (AbcStatement.ht t ≤ (arithmeticInProof_44 (arithmeticInProof_33 factorialInProof_14) arithmeticInProof_37) a N d *
        abcStatementLam G α β lam ∨
       ∃ (matrixSubmoduleZMod : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (mvPolynomialInProof_1024 : MvPolynomial (Fin 2) (𝓞 F))
         (m0 : 𝓞 F)
         (z : Fin 5 → 𝓞 F),
        MvPolynomialMonicMonicWittVectorData_2 a N matrixSubmoduleZMod ∧
        DataImpl a N (subringInProof_40 matrixSubmoduleZMod) (α₁ : F) (β₁ : F) (mvPolynomialInProof_1024.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((matrixSubmoduleZMod.coeff i).coeff m : 𝓞 F) : F))) ≤ (arithmeticInProof_44
          (arithmeticInProof_33 factorialInProof_14) arithmeticInProof_37) a N d * abcStatementLam G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (arithmeticInProof_44 (arithmeticInProof_33
          factorialInProof_14) arithmeticInProof_37) a N d * abcStatementLam G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (arithmeticInProof_44 (arithmeticInProof_33
          factorialInProof_14) arithmeticInProof_37) a N d * abcStatementLam G α β lam ∧
        (∀ m, Real.log (max 1 (house ((mvPolynomialInProof_1024.coeff m : 𝓞 F) : F))) ≤ (arithmeticInProof_44 (arithmeticInProof_33
          factorialInProof_14) arithmeticInProof_37) a N d * abcStatementLam G α β lam) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ (arithmeticInProof_44 (arithmeticInProof_33
          factorialInProof_14) arithmeticInProof_37) a N d * abcStatementLam G α β lam ∧
        (∀ i, (mvPolynomialInProof_122 matrixSubmoduleZMod m0 i).totalDegree ≤ explicitBoundsCurves_2 a N d ∧
          (∀ m, Real.log (max 1 (house (((mvPolynomialInProof_122 matrixSubmoduleZMod m0 i).coeff m : 𝓞 F) : F))) ≤
            (arithmeticInProof_44 (arithmeticInProof_33 factorialInProof_14) arithmeticInProof_37) a N d *
              abcStatementLam G α β lam) ∧
          MvPolynomial.eval z (mvPolynomialInProof_122 matrixSubmoduleZMod m0 i) = 0) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ explicitBoundsCurves_3 a l * (AbcStatement.ht t +
          (arithmeticInProof_44 (arithmeticInProof_33 factorialInProof_14) arithmeticInProof_37) a N d * abcStatementLam
            G α β lam)) ∧
        (d : ℝ) * (AbcStatement.ht t - (arithmeticInProof_44 (arithmeticInProof_33 factorialInProof_14)
          arithmeticInProof_37) a N d * abcStatementLam G α β lam) ≤ intLogHeight (Algebra.norm ℤ (z 0)) ∧
        intLogHeight (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (AbcStatement.ht t + (arithmeticInProof_44 (arithmeticInProof_33
          factorialInProof_14) arithmeticInProof_37) a N d * abcStatementLam G α β lam) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![0, 1] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative (subringInProof_40 matrixSubmoduleZMod))) ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (finrankBound (subringInProof_40 matrixSubmoduleZMod) (derivative
          (subringInProof_40 matrixSubmoduleZMod))) ≠ 0) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hX := logLeLam_4 G α β lam
  have hL := logNonneg F
  refine ⟨hd ▸ Module.finrank_pos, by linarith, hX, ?_⟩
  have hcmImpl : (0 : ℝ) ≤ arithmeticInProof_33 factorialInProof_14 a N d := Nat.cast_nonneg _
  have hcqImpl : (0 : ℝ) ≤ arithmeticInProof_37 a N d := Nat.cast_nonneg _
  have hc : (arithmeticInProof_44 (arithmeticInProof_33 factorialInProof_14) arithmeticInProof_37 a N d : ℝ) =
      arithmeticInProof_33 factorialInProof_14 a N d +
        arithmeticInProof_37 a N d * (arithmeticInProof_33 factorialInProof_14 a N d + 1) := by
    push_cast [arithmeticInProof_44]
    ring
  rw [hc]
  rcases polynomialEqCoeff a N d F hd G α β lam hD s t hst with finsuppSingle_53 |
    ⟨matrixSubmoduleZMod, α₁, β₁, mvPolynomialInProof_1024, s', t', hSubMemIdeal, hstrictPullback, rangeConst, hValueEqZero_28, hSumIdentity_3, hclImpl, h01Impl, h1t, oneLeExpExp, hlo, hupImpl, hw⟩
  · left
    have h1 : (0 : ℝ) ≤ arithmeticInProof_33 factorialInProof_14 a N d + 1 := by linarith
    nlinarith [mul_nonneg (mul_nonneg hcqImpl h1) (by linarith : (0 : ℝ) ≤ abcStatementLam G α β lam)]
  right
  obtain ⟨m0, z, hInrIdentity_3, hm0, hz, hScIdentity_5, hNormIdentity, hAlgebraMapDistinct_4, hz0Impl, hxz⟩ :=
    logNeMvPolynomial a N d F hd matrixSubmoduleZMod s' t' _ (mul_nonneg hcmImpl (by linarith)) hD.a1 hD.N2
      hSubMemIdeal rangeConst h01Impl h1t oneLeExpExp hw
  generalize abcStatementLam G α β lam = X at *
  generalize (arithmeticInProof_33 factorialInProof_14 a N d : ℝ) = cm at *
  generalize (arithmeticInProof_37 a N d : ℝ) = isAdicCompleteIdeal at *
  have hClosedBallMembership : 0 ≤ X := by linarith
  have hMinpolyIdentity : cm * X ≤ (cm + isAdicCompleteIdeal * (cm + 1)) * X := by
    nlinarith [mul_nonneg (mul_nonneg hcqImpl (by linarith : 0 ≤ cm + 1)) hClosedBallMembership]
  have hIrreducibleIdentity : isAdicCompleteIdeal * (1 + cm * X + Real.log |(discr F : ℝ)|) ≤ (cm + isAdicCompleteIdeal * (cm + 1)) * X := by
    nlinarith [mul_nonneg hcqImpl (sub_nonneg.2 hX), mul_nonneg hcmImpl hClosedBallMembership]
  have hqm : isAdicCompleteIdeal * (1 + cm * X + Real.log |(discr F : ℝ)|) + cm * X ≤ (cm + isAdicCompleteIdeal * (cm + 1)) * X := by
    nlinarith [mul_nonneg hcqImpl (sub_nonneg.2 hX)]
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨matrixSubmoduleZMod, α₁, β₁, mvPolynomialInProof_1024, m0, z, hSubMemIdeal, hstrictPullback, fun i m => (rangeConst i m).trans hMinpolyIdentity, hValueEqZero_28.trans hMinpolyIdentity,
    hSumIdentity_3.trans hMinpolyIdentity, fun m => (hclImpl m).trans hMinpolyIdentity, hm0.trans hIrreducibleIdentity,
    fun i => ⟨(hInrIdentity_3 i).1, fun m => ((hInrIdentity_3 i).2.1 m).trans hIrreducibleIdentity, (hInrIdentity_3 i).2.2⟩, fun l => ?_, ?_, ?_,
    hAlgebraMapDistinct_4, hz0Impl, h01Impl, hxz⟩
  · have hwt : 0 ≤ explicitBoundsCurves_3 a l := by fin_cases l <;> simp [explicitBoundsCurves_3]
    exact (hz l).trans (mul_le_mul_of_nonneg_left (by linarith) hwt)
  · exact (mul_le_mul_of_nonneg_left (by linarith) hd0Impl).trans hScIdentity_5
  · exact hNormIdentity.trans (mul_le_mul_of_nonneg_left (by linarith) hd0Impl)

def arithmeticInProof_8 (c1 c3Impl ofNatCond_2 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  (c1 a N d + 1) * (c3Impl a N d + ofNatCond_2 a N d + 1) * (4 * explicitBoundsCurves a N + 4)

theorem addBound_208 (c1 c3Impl ofNatCond_2 : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) ∧
    Q ≤ arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) ∧
    (c3Impl a N d + ofNatCond_2 a N d) * (c1 a N d + 1) ≤ arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) ∧
    2 * (2 * explicitBoundsCurves a N + 1) * c1 a N d ≤ arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) := by
  unfold arithmeticInProof_8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by
          rw [mul_one, mul_one]
          exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (c3Impl a N d + ofNatCond_2 a N d) * (c1 a N d + 1)
        ≤ (c1 a N d + 1) * (c3Impl a N d + ofNatCond_2 a N d + 1) * 1 * 1 := by
          rw [mul_one, mul_one, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * explicitBoundsCurves a N + 1) * c1 a N d ≤
          (c1 a N d + 1) * 1 * (4 * explicitBoundsCurves a N + 4) * 1 := by
          nlinarith
      _ ≤ _ := by gcongr <;> omega

private theorem maxBound_88 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * explicitBoundsCurves_2 a N d ∧
      1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * explicitBoundsCurves_2 a N d := by
  unfold explicitBoundsCurves_2 explicitBoundsCurves_4
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have hMaxEqLeTrans_2 : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (explicitBoundsCurves a N + 100 * a ^ 2 * N ^         4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ d * (2 * (d + 1) * (explicitBoundsCurves a N + 100 * a ^ 2 *        N ^ 4 + 5)) :=
        Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (explicitBoundsCurves a N + 100 * a ^ 2 * N ^ 4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ 10 * max a d * (2 * (d + 1) * (explicitBoundsCurves a N + 100 * a ^ 2 * N ^ 4 +        5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem lxLeMax (c1 c3Impl ofNatCond_2 : ℕ → ℕ → ℕ → ℕ) :
    ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
      ((arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
      (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
      lE ≤ (c3Impl a N d : ℝ) * (1 + c1 a N d * X) + ofNatCond_2 a N d * (1 + c1 a N d * X) +
        2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
      0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d :
        ℕ) * h ∧
      (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
      0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
      lx ≤ (10 * max a d : ℕ) * h / 5 ∧
      (d * explicitBoundsCurves a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) +
          1 / explicitBoundsCurves_2 a N d ≤
        (explicitBoundsCurves a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
      lE ≤ explicitBoundsCurves_2 a N d * ((10 * max a d : ℕ) * h) := by
  intro a N d J₀ Q ha hN hd X h lx lE hX hbig hlo hupImpl hLENeZero
  obtain ⟨k1Impl, k2Impl, k3, k4, k5, k6⟩ := addBound_208 c1 c3Impl ofNatCond_2 a N d J₀ Q
  obtain ⟨s1, s2⟩ := maxBound_88 ha hN hd
  have hClosedBallMembership : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ arithmeticInProof_8 c1 c3Impl ofNatCond_2 a N d * (J₀ + Q + 1) → (u : ℝ) * X < h :=
    fun u hu => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hClosedBallMembership) hbig
  have e1 := below _ k1Impl
  have e2 := below _ k2Impl
  have e3Impl := below _ k3
  have e4 := below _ k4
  have e5 := below _ k5
  have e6 := below _ k6
  push_cast at e1 e2 e3Impl e4 e5 e6
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ d * explicitBoundsCurves_2 a N d := by
    exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤
      ((10 * max a d : ℕ) : ℝ) * explicitBoundsCurves_2 a N d := by
    exact_mod_cast s2
  have hMaxIdentity_34 : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    exact_mod_cast (by omega : 10 * a ≤ 10 * max a d)
  have hMaxIdentity_27 : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_right a d
    exact_mod_cast (by omega : 10 * d ≤ 10 * max a d)
  have aevalMemSubmodule : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have fractionRingAlgebraMap : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk0Impl : (0 : ℝ) < explicitBoundsCurves_2 a N d := by
    have : 0 < explicitBoundsCurves_2 a N d := by
      unfold explicitBoundsCurves_2 explicitBoundsCurves_4; positivity
    exact_mod_cast this
  rw [Nat.cast_add_one]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (explicitBoundsCurves_2 a N d : ℝ)
  set n : ℝ := (explicitBoundsCurves a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hn0Impl : 0 ≤ n := Nat.cast_nonneg _
  have hMulEqMulNonneg_32 : 0 ≤ c * X := mul_nonneg hc0 hClosedBallMembership
  have listHeightLog : 0 < h := by linarith
  have hJImpl : 0 < m * h := mul_pos (by linarith) listHeightLog
  have houseInProof_8 : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right (by linarith) listHeightLog.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨hJImpl, ?_, by linarith, by linarith, div_nonneg (by linarith) hJImpl.le,
    div_mul_cancel₀ _ hJImpl.ne', ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  · rw [div_le_iff₀ hJImpl]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hJImpl]
    linarith [mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a),
      mul_le_mul_of_nonneg_right hMaxIdentity_34 listHeightLog.le]
  · linarith [mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d),
      mul_le_mul_of_nonneg_right hMaxIdentity_27 listHeightLog.le]
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h :=
      mul_le_mul_of_nonneg_left e6.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have key2Impl : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ hk0Impl hJImpl]
      linarith [mul_le_mul_of_nonneg_right key hk0Impl.le, mul_le_mul_of_nonneg_right r1 listHeightLog.le]
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
          linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((c3Impl a N d : ℝ) + ofNatCond_2 a N d) * (1 + c * X) ≤
        ((c3Impl a N d : ℝ) + ofNatCond_2 a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤
        (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    linarith [mul_le_mul_of_nonneg_right r2 listHeightLog.le]

def factorialInProof_104 (isAdicCompleteIdeal : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  arithmeticInProof_8 (arithmeticInProof_44 (arithmeticInProof_33 factorialInProof_14) isAdicCompleteIdeal)
    (arithmeticInProof_26 (arithmeticInProof_38 factorialInProof_14) arithmeticInProof_31) (arithmeticAbelianHeights_9 factorialInProof_14)

theorem factorialInProof_152 : NumberFieldFinrankCondition_117 (factorialInProof_104 arithmeticInProof_37) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst hbig
  obtain ⟨hd1Impl, hX1, hXD, hsmImpl⟩ := numberFieldFinrank a N d F hd G α β lam hD s t hst
  have hc1 := (addBound_208 (arithmeticInProof_44 (arithmeticInProof_33 factorialInProof_14)
    arithmeticInProof_37) (arithmeticInProof_26 (arithmeticInProof_38 factorialInProof_14) arithmeticInProof_31)
    (arithmeticAbelianHeights_9 factorialInProof_14) a N d J₀ Q).2.2.2.1
  have hcR : (arithmeticInProof_44 (arithmeticInProof_33 factorialInProof_14) arithmeticInProof_37 a N d : ℝ) *
      abcStatementLam G α β lam < AbcStatement.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans hbig
  rcases hsmImpl with finsuppSingle_53 | ⟨matrixSubmoduleZMod, α₁, β₁, mvPolynomialInProof_1024, m0, z, hSubMemIdeal, hstrictPullback, rangeConst, hValueEqZero_28, hSumIdentity_3, hclImpl, hcmImpl, hInrIdentity_3, hz,
    hlo, hupImpl, hm0, hz0Impl, h01Impl, hxz⟩
  · linarith
  obtain ⟨E₃, hMap_3, hHstrictPullbackRangeConst, hHstrictPullbackRangeConst_2⟩ := dataNeLog a N d F hd matrixSubmoduleZMod α₁ β₁ mvPolynomialInProof_1024 _
    (by positivity) hSubMemIdeal hstrictPullback h01Impl rangeConst hValueEqZero_28 hSumIdentity_3 hclImpl
  set c1 := arithmeticInProof_44 (arithmeticInProof_33 factorialInProof_14) arithmeticInProof_37
  have hΛ : 0 ≤ (c1 a N d : ℝ) * abcStatementLam G α β lam := by positivity
  have hLogEqBy_6 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      AbcStatement.ht t + c1 a N d * abcStatementLam G α β lam := by simpa [explicitBoundsCurves_3] using hz 0
  have hLogEqBy_12 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      AbcStatement.ht t + c1 a N d * abcStatementLam G α β lam := by simpa [explicitBoundsCurves_3] using hz 2
  obtain ⟨E, hE0, hRangeConst_3, hLENeZero, hMaxEqBy⟩ := mvPolynomialDistinct_15 a N d F hd matrixSubmoduleZMod m0 z E₃ _ _ hΛ
    (by linarith) hMap_3 hSubMemIdeal rangeConst hcmImpl hLogEqBy_6 hLogEqBy_12 hm0 hz0Impl h01Impl hxz fun q => (hInrIdentity_3 q).2.2
  obtain ⟨hIdealEqBy, hJ0Impl, hQLeX, hQc, inlInProof_57, hMulEqDivMulCancel, hLogIdentity_50, valuationInProof_89, hLogLeLx, hCastNonnegIdentity, hHouse_13⟩ :=
    lxLeMax c1 (arithmeticInProof_26 (arithmeticInProof_38 factorialInProof_14) arithmeticInProof_31)
      (arithmeticAbelianHeights_9 factorialInProof_14) a N d J₀ Q hD.a1 hD.N2 hd1Impl _ _ _ (intLogHeight E) hX1 hbig hlo hupImpl
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * AbcStatement.ht t = J at *
  generalize (AbcStatement.ht t + c1 a N d * abcStatementLam G α β lam) / J = τ at *
  refine ⟨J, matrixSubmoduleZMod, m0, z, τ, E, hJ0Impl, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans hQLeX,
    inlInProof_57, fun l => ⟨?_, ?_⟩, fun i => ⟨(hInrIdentity_3 i).1, fun m => ?_, (hInrIdentity_3 i).2.2⟩, hLogLeLx, hCastNonnegIdentity, hE0, hHouse_13,
    fun p _ σ hFinrankEqBy hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(explicitBoundsCurves_3 a l)) * hMulEqDivMulCancel)
  · fin_cases l <;> simp [explicitBoundsCurves_3] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((hInrIdentity_3 i).2.1 m) (Nat.cast_nonneg Q)).trans hQc
  · obtain ⟨hFinrankBoundEqNormIdentity, hMapDivIdentity, hSubNeSubNeZero_5, hx', hm', hEvalIdentity_2⟩ := hMaxEqBy p σ hFinrankEqBy
    exact ⟨_, _, _, hFinrankBoundEqNormIdentity, hHstrictPullbackRangeConst_2 p σ (fun h => hFinrankEqBy (h.trans hRangeConst_3)) hkp, hMapDivIdentity, hSubNeSubNeZero_5, hx', hm', hEvalIdentity_2⟩

end ExplicitBounds.CurvesImpl
