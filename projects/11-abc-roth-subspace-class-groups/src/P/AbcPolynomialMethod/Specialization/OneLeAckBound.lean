import P.AbcPolynomialMethod.Specialization.ArithmeticCondition
import P.AbcPolynomialMethod.Specialization.Arithmetic

namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module _root_.AbcStatement
  Height Arithmetic.V.EffectiveForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

theorem boundedDegree {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded g P)
    (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem boundedDegree_7 {ι : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (h : NatDegreeBoundedDegreeCondition g P) (hg : g ≤ g') : NatDegreeBoundedDegreeCondition g' P :=
  ⟨h.1.trans hg, fun j => boundedDegree (h.2 j) hg⟩

theorem boundedDegree_12 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : MvPolynomialPolynomialMonicRootData γ ι ζ φ} (h :
    EffectiveFormSteps.ArithmeticEffectiveFormCondition_5 g 𝒜)
    (hg : g ≤ g') : EffectiveFormSteps.ArithmeticEffectiveFormCondition_5 g' 𝒜 :=
  ⟨boundedDegree h.1 hg, boundedDegree_7 h.2.1 hg, fun f i => boundedDegree_7 (h.2.2.1 f i) hg,
    fun f => boundedDegree_7 (h.2.2.2 f) hg⟩

section ContainsSpecialLinearTopCondition
variable {M x y i j : ℕ}
private theorem lamBound_8 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem mulLePow_83 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

end ContainsSpecialLinearTopCondition

section CoeffCondition
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem addBound_9 (hG : MonotoneCondition a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have hmarkedImpl : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans hmarkedImpl)
    _ ≤ G b := hG.2 b

private theorem xLePow_8 (hG : MonotoneCondition a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact addBound_9 hG hE hx

private theorem monotoneGtPow_3 (hG : MonotoneCondition a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => xLePow_8 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem powBoundInProof_277 (hG : MonotoneCondition a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem lastBound {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem xLePow_17 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

end CoeffCondition

theorem logBound_6 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatrixTranslateIsSymmPhaseCases a G G')
    {s n k d hCommuteEqUnits mulBoundInProof univIdentityMemSpan Hc g1 matrixInProof_2 infinitePlaceInProof_43 km continuousLinearMapInProof : ℕ} (hn : n ≤ a) (hd : d ≤ a) (hk : k ≤ s) (hSBound_12 : hCommuteEqUnits ≤ s)
    (hsa : mulBoundInProof = s + a) (hgSImpl : univIdentityMemSpan = s + n * k)
    (hHc : Hc = NumberFieldAbc.NumberFieldAbelianVarietyCondition.ArithmeticCondition_3.arithmeticInProof_111 G mulBoundInProof) (hg1 : g1 = Hc + mulBoundInProof + n * k)
    (hMatrixBound_9 : matrixInProof_2 ≤ G g1) (hgIImpl : infinitePlaceInProof_43 = G univIdentityMemSpan + mulBoundInProof)
    (injRingHom : km = G infinitePlaceInProof_43 + matrixInProof_2 + 2 * d * mulBoundInProof * mulBoundInProof + d * mulBoundInProof + 2 * mulBoundInProof + k + 1)
    (hg3 : continuousLinearMapInProof = km + G univIdentityMemSpan + 8 * (mulBoundInProof * mulBoundInProof) + 8 * mulBoundInProof + 8) :
    G continuousLinearMapInProof + (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * matrixInProof_2 + 1) * s) ≤ G' s := by
  have hG : MonotoneCondition a G := hS.1
  have mono := monotoneGtPow_3 (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have hk0Impl : k ≤ G^[0] s := hk
  have hValuationIdentity_19 : mulBoundInProof ≤ G^[1] s := by
    rw [hsa]
    exact xLePow_8 hG 0 (by norm_num)
      (lamBound_8 (by omega) (lastBound hs0) (xLePow_17 le_rfl))
  have hPowIdentity_83 : univIdentityMemSpan ≤ G^[1] s := by
    rw [hgSImpl]
    exact xLePow_8 hG 0 (by norm_num) (lamBound_8 (by omega) (lastBound hs0)
      (mulLePow_83 (xLePow_17 hn) (lastBound hk0Impl)))
  have hPowEqPowBound_9 : G univIdentityMemSpan ≤ G^[2] s := powBoundInProof_277 hG hPowIdentity_83
  have hPowEqPowBound_10 : G mulBoundInProof ≤ G^[2] s := powBoundInProof_277 hG hValuationIdentity_19
  have hPowEqMono_5 : mulBoundInProof ≤ G^[2] s := hValuationIdentity_19.trans (mono (by norm_num))
  have hk2Impl : k ≤ G^[2] s := hk0Impl.trans (mono (by norm_num))
  have B2Impl : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := lastBound (a := a) hPowEqMono_5
  have morMvPolynomialGt := lastBound (a := a) hPowEqPowBound_10
  have q2Impl := lamBound_8 B2Impl (lamBound_8 B2Impl p1 pS) (mulLePow_83 pS pS)
  have q3Impl := mulLePow_83 morMvPolynomialGt q2Impl
  have q4Impl := lamBound_8 B2Impl (lamBound_8 B2Impl p1 q3Impl) (mulLePow_83 pS pS)
  have q5 := lamBound_8 B2Impl (mulLePow_83 (lamBound_8 B2Impl pS p1) q4Impl) q3Impl
  have hStarRingEndIdentity_3 : Hc = (mulBoundInProof + 1) * (1 + G mulBoundInProof * (1 + mulBoundInProof + mulBoundInProof * mulBoundInProof) + mulBoundInProof * mulBoundInProof) +
      G mulBoundInProof * (1 + mulBoundInProof + mulBoundInProof * mulBoundInProof) := by rw [hHc]; rfl
  have hPowEqBy_208 : g1 ≤ G^[3] s := by
    rw [hg1, hStarRingEndIdentity_3]
    exact xLePow_8 hG 2 (by norm_num) (lamBound_8 B2Impl (lamBound_8 B2Impl q5 pS)
      (mulLePow_83 (xLePow_17 hn) (lastBound hk2Impl)))
  have hPowIdentity_112 : infinitePlaceInProof_43 ≤ G^[3] s := by
    rw [hgIImpl]
    exact xLePow_8 hG 2 (by norm_num) (lamBound_8 B2Impl (lastBound hPowEqPowBound_9) pS)
  have hMatrixEqPowBound : matrixInProof_2 ≤ G^[4] s := hMatrixBound_9.trans (powBoundInProof_277 hG hPowEqBy_208)
  have hPowEqPowBound_11 : G infinitePlaceInProof_43 ≤ G^[4] s := powBoundInProof_277 hG hPowIdentity_112
  have hPowEqMono_2 : mulBoundInProof ≤ G^[4] s := hValuationIdentity_19.trans (mono (by norm_num))
  have hPowLeT_2 : k ≤ G^[4] s := hk0Impl.trans (mono (by norm_num))
  have hSBound_4 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have hPowEqMono_10 : hCommuteEqUnits ≤ G^[4] s := hSBound_12.trans (hs0.trans (mono (by norm_num)))
  have MvPowerSeriesMonomialCondition : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have r2 : 2 ≤ (a + G^[4] s + 2) ^ 1 := by rw [pow_one]; omega
  have fractionRingAlgebraMap := xLePow_17 (G := G) (s := s) (i := 4) hd
  have dualInProof_5 := lastBound (a := a) hPowEqMono_2
  have hPowEqBy_228 : km ≤ G^[5] s := by
    rw [injRingHom]
    have t1 := lamBound_8 MvPowerSeriesMonomialCondition (lastBound hPowEqPowBound_11) (lastBound hMatrixEqPowBound)
    have t2 := lamBound_8 MvPowerSeriesMonomialCondition t1 (mulLePow_83 (mulLePow_83 (mulLePow_83 r2 fractionRingAlgebraMap) dualInProof_5) dualInProof_5)
    have t3Impl := lamBound_8 MvPowerSeriesMonomialCondition (lamBound_8 MvPowerSeriesMonomialCondition t2 (mulLePow_83 fractionRingAlgebraMap dualInProof_5)) (mulLePow_83 r2 dualInProof_5)
    exact xLePow_8 hG 4 (by norm_num) (lamBound_8 MvPowerSeriesMonomialCondition (lamBound_8 MvPowerSeriesMonomialCondition t3Impl (lastBound hPowLeT_2)) r1)
  have x1 := lamBound_8 MvPowerSeriesMonomialCondition (mulLePow_83 (mulLePow_83 r2 fractionRingAlgebraMap) (lastBound hPowEqMono_10)) r1
  have x2Impl := lamBound_8 MvPowerSeriesMonomialCondition (mulLePow_83 (mulLePow_83 r2 (lamBound_8 MvPowerSeriesMonomialCondition fractionRingAlgebraMap r1)) (lastBound hMatrixEqPowBound)) r1
  have hMvPolynomialEqTotalDegreeX : (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * matrixInProof_2 + 1) * s) ≤ G^[5] s :=
    xLePow_8 hG 4 (by norm_num) (mulLePow_83 x1 (mulLePow_83 x2Impl (lastBound hSBound_4)))
  have hPowEqMono_14 : G univIdentityMemSpan ≤ G^[5] s := hPowEqPowBound_9.trans (mono (by norm_num))
  have hMulBoundEqMono : mulBoundInProof ≤ G^[5] s := hValuationIdentity_19.trans (mono (by norm_num))
  have IntermediateFieldFiniteDimensional_3 : 2 ≤ a + G^[5] s + 2 := by omega
  have baseInProof_4 : 8 ≤ (a + G^[5] s + 2) ^ 3 := by
    have := Nat.pow_le_pow_left IntermediateFieldFiniteDimensional_3 3
    norm_num at this
    exact this
  have mvPowerSeries_4 := lastBound (a := a) hMulBoundEqMono
  have hPowEqBy_191 : continuousLinearMapInProof ≤ G^[6] s := by
    rw [hg3]
    exact xLePow_8 hG 5 (by norm_num) (lamBound_8 IntermediateFieldFiniteDimensional_3 (lamBound_8 IntermediateFieldFiniteDimensional_3 (lamBound_8 IntermediateFieldFiniteDimensional_3 (lamBound_8 IntermediateFieldFiniteDimensional_3
      (lastBound hPowEqBy_228) (lastBound hPowEqMono_14)) (mulLePow_83 baseInProof_4 (mulLePow_83 mvPowerSeries_4 mvPowerSeries_4))) (mulLePow_83 baseInProof_4 mvPowerSeries_4)) baseInProof_4)
  have hPowEqPowBound_28 : G continuousLinearMapInProof ≤ G^[7] s := powBoundInProof_277 hG hPowEqBy_191
  have hPowEqPowLtOne_2 : (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * matrixInProof_2 + 1) * s) ≤ G^[7] s :=
    hMvPolynomialEqTotalDegreeX.trans (mono (by norm_num))
  have h8Impl : G continuousLinearMapInProof + (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * matrixInProof_2 + 1) * s) ≤ G^[8] s :=
    xLePow_8 hG 7 (by norm_num) (lamBound_8 (by omega) (lastBound hPowEqPowBound_28) (lastBound hPowEqPowLtOne_2))
  exact (h8Impl.trans (mono (by norm_num : 8 ≤ 9))).trans (hS.2 s)

theorem powBoundInProof_492 {Q E X T : ℕ} (h : E + X ≤ T) : (Q + 2) ^ E * X ≤ (Q + 2) ^ T := by
  calc (Q + 2) ^ E * X ≤ (Q + 2) ^ E * (Q + 2) ^ X := by
        gcongr
        exact X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) X)
    _ = (Q + 2) ^ (E + X) := (pow_add _ _ _).symm
    _ ≤ (Q + 2) ^ T := Nat.pow_le_pow_right (by omega) h

theorem oneLeAckBound {P P' sz d hCommuteEqUnits matrixInProof_2 : ℕ} {δ hZeroGe_6 : ℝ} (hP : 1 ≤ P)
    (hOneLeSz : 1 ≤ sz) (hMulBound_32 : 1 ≤ (sz : ℝ) * δ) (hOneBound_58 : 1 ≤ (P : ℝ) * hZeroGe_6)
    (hbasisApply : P * (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * matrixInProof_2 + 1) * sz) ≤ P') :
    ∃ ackBound_4 : ℝ, 1 ≤ P' * ackBound_4 ∧ 0 < ackBound_4 ∧ ackBound_4 ≤ 1 ∧ ackBound_4 ≤ hZeroGe_6 ∧ 2 * d * hCommuteEqUnits * ackBound_4 ≤ hZeroGe_6 ∧
      ((d : ℝ) + 1) * matrixInProof_2 * ackBound_4 ≤ δ / 2 := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = P * (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * matrixInProof_2 + 1) * sz) := ⟨_, rfl⟩
  have hToRealEqENNReal_2 : 0 < B := by
    rw [hB]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  have integerInProof_17 : (0 : ℝ) < B := by exact_mod_cast hToRealEqENNReal_2
  have hBeq : (B : ℝ) = P * (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * matrixInProof_2 + 1) * sz) := by
    rw [hB]; push_cast; ring
  have primesInProof_24 : 0 < hZeroGe_6 := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg P)
  have hHcover : (1 : ℝ) ≤ sz := by exact_mod_cast hOneLeSz
  have hG1Impl : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hX1 : (1 : ℝ) ≤ (2 * (d + 1) * matrixInProof_2 + 1) * sz :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) hHcover
  have hHahnSeriesIdentity : (1 : ℝ) ≤ P * (2 * d * hCommuteEqUnits + 1) :=
    one_le_mul_of_one_le_of_one_le hG1Impl (le_add_of_nonneg_left (by positivity))
  have hm : 1 / (B : ℝ) ≤ hZeroGe_6 / (2 * d * hCommuteEqUnits + 1) := by
    rw [div_le_div_iff₀ integerInProof_17 (by positivity), one_mul, hBeq]
    have h1 : (1 : ℝ) * (2 * d * hCommuteEqUnits + 1) * 1 ≤
        (P * hZeroGe_6) * (2 * d * hCommuteEqUnits + 1) * ((2 * (d + 1) * matrixInProof_2 + 1) * sz) := by
      gcongr
    linarith
  refine ⟨1 / B, ?_, by positivity, ?_,
    hm.trans (div_le_self primesInProof_24.le (le_add_of_nonneg_left (by positivity))), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ integerInProof_17, one_mul]
    exact_mod_cast hB ▸ hbasisApply
  · rw [div_le_one integerInProof_17]; exact_mod_cast hToRealEqENNReal_2
  · have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this + h0
  · have hm : 1 / (B : ℝ) ≤ δ / (2 * (d + 1) * matrixInProof_2 + 1) := by
      rw [div_le_div_iff₀ integerInProof_17 (by positivity), one_mul, hBeq]
      have h1 : (1 : ℝ) * (2 * (d + 1) * matrixInProof_2 + 1) * 1 ≤
          (P * (2 * d * hCommuteEqUnits + 1)) * (2 * (d + 1) * matrixInProof_2 + 1) * (sz * δ) := by
        gcongr
      linarith
    have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this / 2 + h0 / 2
end ExplicitBounds.NumberFieldAbc.GrowthSteps
