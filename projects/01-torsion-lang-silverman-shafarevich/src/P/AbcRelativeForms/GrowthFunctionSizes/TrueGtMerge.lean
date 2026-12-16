import P.AbcRelativeForms.GrowthFunctionSizes.ArithmeticCondition
import P.EffectiveVojtaInequality.DegreeOneTransfer.Arithmetic2

noncomputable section
namespace Arithmetic.V.GrowthSteps
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module AbcStatement Arithmetic.WittVectorMethod.RationalPointInProof Height
open Arithmetic.V Arithmetic.V.DegreeOneTransfer
open Arithmetic.V.DegreeOneTransfer.DenCofCondition Arithmetic.V.DegreeOneTransfer.MvPowerSeriesCondition
open Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

private theorem boundedDegree {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded g P)
    (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem boundedDegree_7 {ι : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (h : NatDegreeBoundedDegreeCondition g P) (hg : g ≤ g') : NatDegreeBoundedDegreeCondition g' P :=
  ⟨h.1.trans hg, fun j => boundedDegree (h.2 j) hg⟩

private theorem boundedDegree_12 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : UniformlyEncardCondition γ ι ζ φ} (h : BoundedDegreeCondition_2 g 𝒜)
    (hg : g ≤ g') : BoundedDegreeCondition_2 g' 𝒜 :=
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

private theorem logBound_6 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatrixTranslateIsSymmPhaseCases a G G')
    {s n k d hCommuteEqUnits mulBoundInProof univIdentityMemSpan Hc g1 matrixInProof_2 infinitePlaceInProof_43 km continuousLinearMapInProof : ℕ} (hn : n ≤ a) (hd : d ≤ a) (hk : k ≤ s) (hSBound_12 : hCommuteEqUnits ≤ s)
    (hsa : mulBoundInProof = s + a) (hgSImpl : univIdentityMemSpan = s + n * k)
    (hHc : Hc = Arithmetic.LeadInlCarrier.ArithmeticCondition_3.arithmeticInProof_111 G mulBoundInProof) (hg1 : g1 = Hc + mulBoundInProof + n * k)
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

private theorem powBoundInProof_492 {Q E X T : ℕ} (h : E + X ≤ T) : (Q + 2) ^ E * X ≤ (Q + 2) ^ T := by
  calc (Q + 2) ^ E * X ≤ (Q + 2) ^ E * (Q + 2) ^ X := by
        gcongr
        exact X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) X)
    _ = (Q + 2) ^ (E + X) := (pow_add _ _ _).symm
    _ ≤ (Q + 2) ^ T := Nat.pow_le_pow_right (by omega) h

private theorem oneLeAckBound {P P' sz d hCommuteEqUnits matrixInProof_2 : ℕ} {δ hZeroGe_6 : ℝ} (hP : 1 ≤ P)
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

theorem trueGtMerge : ExplicitInequalitiesEffectiveForm := by
  intro a G G' hS trueGt merge matrixCard input trueGtMerge_2 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d sz Q δ C0 r
    hW hn hsizeHcover hpostInProof idealSpan_48 hsize hcover hMulBound_32 hExpSymNonneg hLeTransIdentity_23
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have bGt : NumberFieldMaxCondition := finrankFinrankPos
  obtain ⟨-, -, denominator⟩ := bGtMvPolynomial finrankFinrankPos
  have hOneLeSz : 1 ≤ sz := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hMulBound_32; linarith
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hCardIdentity_82 : card γ ≤ sz := by omega
  obtain ⟨mulBoundInProof, hsa⟩ : ∃ mulBoundInProof : ℕ, mulBoundInProof = sz + a := ⟨_, rfl⟩
  have hMulBoundIdentity_11 : sz ≤ mulBoundInProof := by omega
  have hCardIdentity_65 : card γ ≤ mulBoundInProof := by omega
  have hCardEqCardSum : card (σ ⊕ ν) ≤ mulBoundInProof := by rw [Fintype.card_sum]; omega
  obtain ⟨univIdentityMemSpan, hgSImpl⟩ : ∃ univIdentityMemSpan : ℕ, univIdentityMemSpan = sz + n * k := ⟨_, rfl⟩
  obtain ⟨den, cof, num, hDenCof, hValuedStrictBound, hnum, hpres⟩ :=
    matrixCard γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e univIdentityMemSpan hW (by omega) (boundedDegree_12 hcover (by omega))
  obtain ⟨infinitePlaceInProof_43, hgIImpl⟩ : ∃ infinitePlaceInProof_43 : ℕ, infinitePlaceInProof_43 = G univIdentityMemSpan + mulBoundInProof := ⟨_, rfl⟩
  obtain ⟨Hc, hHc⟩ : ∃ Hc : ℕ, Hc = Arithmetic.LeadInlCarrier.ArithmeticCondition_3.arithmeticInProof_111 G mulBoundInProof := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℕ, g1 = Hc + mulBoundInProof + n * k := ⟨_, rfl⟩
  obtain ⟨matrixInProof_2, hMatrixMerge, hMatrixBound_9⟩ :=
    merge ζ φ d (n * k) g1 (Hc : ℝ) (by omega) (by exact_mod_cast (by omega : Hc ≤ g1))
  obtain ⟨km, injRingHom⟩ : ∃ km : ℕ, km = G infinitePlaceInProof_43 + matrixInProof_2 + 2 * d * mulBoundInProof * mulBoundInProof + d * mulBoundInProof + 2 * mulBoundInProof + k + 1 :=
    ⟨_, rfl⟩
  have hKMembership_2 : G infinitePlaceInProof_43 ≤ km := by omega
  have hkkImpl : k + 1 ≤ km := by omega
  have hHpost_2 : 0 < km := by omega
  have hkN : (matrixInProof_2 : ℝ) ≤ km := by exact_mod_cast (show matrixInProof_2 ≤ km by omega)
  have hDetNeZero : 2 * d * Fintype.card (σ ⊕ ν) * (sz : ℝ) ≤ km := by
    have h1 : 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ 2 * d * mulBoundInProof * mulBoundInProof :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hCardEqCardSum) hMulBoundIdentity_11
    exact_mod_cast (show 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ km by omega)
  have hCardIdentity_21 : (d : ℝ) * Fintype.card γ ≤ km := by
    have h1 : d * Fintype.card γ ≤ d * mulBoundInProof := Nat.mul_le_mul_left _ hCardIdentity_65
    exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have hHpost : (0 : ℝ) < km := by exact_mod_cast hHpost_2
  have hByIdentity_19 : 1 / (km : ℝ) ≤ δ / 2 := by
    have h1 : (2 * sz : ℝ) ≤ km := by exact_mod_cast (show 2 * sz ≤ km by omega)
    rw [div_le_div_iff₀ hHpost two_pos]
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le]
  obtain ⟨continuousLinearMapInProof, hg3⟩ : ∃ continuousLinearMapInProof : ℕ, continuousLinearMapInProof = km + G univIdentityMemSpan + 8 * (mulBoundInProof * mulBoundInProof) + 8 * mulBoundInProof + 8 := ⟨_, rfl⟩
  have hcard3 : n + km + d + e + card (Option γ) + card (LeadInlCarrier (σ ⊕ ν) φ) + card (InrInlCarrier ζ φ) +
      card (Option σ) ≤ continuousLinearMapInProof := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    have h2 : card φ * (2 * card ζ) ≤ 2 * (mulBoundInProof * mulBoundInProof) := by
      have := Nat.mul_le_mul (show card φ ≤ mulBoundInProof by omega) (show card ζ ≤ mulBoundInProof by omega)
      calc card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
        _ ≤ 2 * (mulBoundInProof * mulBoundInProof) := by omega
    omega
  have hSqrtIdentity : card (Option σ) + d ≤ a := by rw [Fintype.card_option]; omega
  obtain ⟨hZeroGe_6, hOneBound_58, hTrueGtDen⟩ := trueGt (Option γ) (LeadInlCarrier (σ ⊕ ν) φ) (InrInlCarrier ζ φ) (Option σ) den
    num LeadInlCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) n km d e continuousLinearMapInProof Q r hSqrtIdentity hn hHpost_2 hcard3
    (boundedDegree hDenCof (by omega)) (fun l => boundedDegree (hnum l) (by omega)) hLeTransIdentity_23
  have hE := logBound_6 hS (hCommuteEqUnits := card γ) (show n ≤ a by omega) (show d ≤ a by omega)
    (show k ≤ sz by omega) hCardIdentity_82 hsa hgSImpl hHc hg1 hMatrixMerge hgIImpl injRingHom hg3
  have hbasisApply : (Q + 2) ^ G continuousLinearMapInProof * (2 * d * card γ + 1) * ((2 * (d + 1) * matrixInProof_2 + 1) * sz) ≤
      (Q + 2) ^ G' sz := by
    rw [mul_assoc]; exact powBoundInProof_492 hE
  have hPowIdentity_318 : 1 ≤ (((Q + 2) ^ G continuousLinearMapInProof : ℕ) : ℝ) * hZeroGe_6 := by push_cast; exact hOneBound_58
  obtain ⟨ackBound_4, hAckBound_8, hAckBoundIdentity, hMinLeLeftIdentity_2, hCardEqBy_23, hCardEqBy_24, hMulEqLeMulOfOneLeLeft⟩ :=
    oneLeAckBound (Nat.one_le_pow _ _ (by omega)) hOneLeSz hMulBound_32 hPowIdentity_318 hbasisApply
  refine ⟨ackBound_4, by push_cast at hAckBound_8; exact hAckBound_8, ?_⟩
  intro F _ _ hd J c t ϑ pa pb hdisc hI hc httImpl hValuePos_4 hD oneLeExpExp hβ hfin hinf horder
  have hModularFormIdentity : logDiscr F ≤ ackBound_4 * J := hdisc
  have hBGtIdentity_2 : 1 ≤ logDiscr F := (bGt F).1
  have hJ0Impl : 0 < J := pos_of_mul_pos_right (by linarith) hAckBoundIdentity.le
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2
    linarith
  have hMulLeOfLeOneLeftIdentity_2 : logDiscr F ≤ J := hModularFormIdentity.trans (mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2)
  have hHouseIdentity : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => ((bGt F).2 x 0).2.2.2.1
  have hBGtIdentity_3 : ∀ m : ℤ, varLocalHeight (m : 𝓞 F) = intLogHeight m := fun m => ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have hMulEqMulLeMulOfNonnegRight : C0 * J ≤ sz * J := mul_le_mul_of_nonneg_right hExpSymNonneg hJ0Impl.le
  have hMulBoundIdentity_8 : (sz : ℝ) * J ≤ mulBoundInProof * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hMulBoundIdentity_11) hJ0Impl.le
  have hcJ : ∀ j, ht (c j) ≤ J := fun j => (hc j).trans (mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2)
  have htJ : ∀ l, ht (t l) ≤ sz * J := fun l => (httImpl l).trans hMulEqMulLeMulOfNonnegRight
  have hMulIdentity_182 : ht ϑ ≤ sz * J := hValuePos_4.trans hMulEqMulLeMulOfNonnegRight
  have hquot : ∀ P, NatDegreeBoundedDegreeCondition sz P → ht (evalDerivation c t ϑ P / derivationInProof_2 c t 𝒜.D) ≤ Hc * J :=
    fun P hP => hHc ▸ Arithmetic.LeadInlCarrier.ArithmeticCondition_3.derivationLeMul quot (boundedDegree hcover.1 hMulBoundIdentity_11)
      (boundedDegree_7 hP hMulBoundIdentity_11) hCardIdentity_65 hCardEqCardSum c t ϑ J hJ1 hcJ (fun l => (htJ l).trans hMulBoundIdentity_8)
      (hMulIdentity_182.trans hMulBoundIdentity_8)
  have hz : ∀ f i, ht (evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D) ≤ Hc * J :=
    fun f i => hquot _ (hcover.2.2.1 f i)
  have hLiftLeIdentity : ∀ f, evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D ≠ 0 ∧
      ht (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) ≤ Hc * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, hquot _ (hcover.2.2.2 f)⟩
  obtain ⟨SubfieldExplicitInequalities, pointSubmodule_2, hPointSubmoduleDenominator_2, hPointSubmoduleDenominator, hyc⟩ := denominator F γ c
  obtain ⟨PrimrecPredEncCondition, isSymmOneUnivIdentity, hDenominator_2, hDenominator, hytImpl⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (ackBound_4 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, ackBound_4 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (sz : ℝ) * J :=
        Finset.sum_le_sum fun l _ => (httImpl l).trans hMulEqMulLeMulOfNonnegRight
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hLogEqBy_39 : Real.log SubfieldExplicitInequalities ≤ d * (Fintype.card γ * (ackBound_4 * J)) := by
    rw [← hdR]; exact hPointSubmoduleDenominator.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have hSubfieldIdentity_2 : ∀ g, varLocalHeight (pointSubmodule_2 g) ≤ 2 * d * (Fintype.card γ * (ackBound_4 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have hLogEqBy_46 : Real.log PrimrecPredEncCondition ≤ d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by
    rw [← hdR]; exact hDenominator.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have hCardIdentity_34 : ∀ l, varLocalHeight (isSymmOneUnivIdentity l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (hytImpl l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have hLogIdentity_51 : varLocalHeight (SubfieldExplicitInequalities : 𝓞 F) = Real.log SubfieldExplicitInequalities := by
    rw [← logIdentity_3 SubfieldExplicitInequalities hPointSubmoduleDenominator_2, ← hBGtIdentity_3]; norm_cast
  have hLogIdentity_58 : varLocalHeight (PrimrecPredEncCondition : 𝓞 F) = Real.log PrimrecPredEncCondition := by
    rw [← logIdentity_3 PrimrecPredEncCondition hDenominator_2, ← hBGtIdentity_3]; norm_cast
  have hCardEqBy_35 : 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hDetNeZero hJ0Impl.le
    linarith
  obtain ⟨nn, ww, matrixInProof_43, gg, U, M, μ, hSubPos, hMatrixHnorm_2, hLe_49, hyg, hNormEqLtOfLeOfLt_4, hMatrixHnorm, hU0Impl, hMem_28, hM0Impl, hValuePos_36, formHeightInProof_9, hS0, hidImpl,
    hnorm⟩ :=
    hMatrixBound_9 F hd J (fun f i => evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D)
      (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) pa pb hMulLeOfLeOneLeftIdentity_2 hz hLiftLeIdentity hfin hinf
  obtain ⟨pairIdentity, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have realInProof_32 : 0 ≤ hSubPos := (hHouseIdentity _).trans (hLe_49 pairIdentity true).2.1
  have hPairIdentityIdentity : 0 ≤ hMatrixHnorm_2 := (hHouseIdentity _).trans (hyg pairIdentity).1
  let x : LeadInlCarrier (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (PrimrecPredEncCondition : 𝓞 F) isSymmOneUnivIdentity)
    (Sum.elim
      (fun q => if q.2 = 2 then matrixInProof_43 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : InrInlCarrier ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let zzImpl : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (SubfieldExplicitInequalities : 𝓞 F) pointSubmodule_2
  let τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then hMatrixHnorm_2 / J else if q.2 = 3 then (km : ℝ) else hSubPos / J)
        (fun j => if j = 0 then (km : ℝ) else varLocalHeight M / J)))
    (fun o => o.elim (km : ℝ) fun _ => hSubPos / J)
  have hxd : ∀ f s, x (LeadInlCarrier.polynomialMvPolynomial_5 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = matrixInProof_43 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (pointSubmodule_2 g) = algebraMap (𝓞 F) F (SubfieldExplicitInequalities : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (isSymmOneUnivIdentity l) = algebraMap (𝓞 F) F (PrimrecPredEncCondition : 𝓞 F) * t l
      rw [map_natCast]; exact (hytImpl l).1) oneLeExpExp
  dsimp only at hP
  obtain ⟨hHpost_3, -, hHpost_4⟩ := hP
  have hBallMembership_2 := fun j s => inrInlEqInr (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (derivationInProof_2 c t 𝒜.D)
    (fun f => evalDerivation c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ^ (n * k) /
        (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) =
      ∑ f, (matrixInProof_43 f : F) * nn f true ^ (n * k) / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have frameInProof_2 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPolynomial_5 f false)) ^ (n * k) /
        (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalDerivation c t ϑ (𝒜.β f) / derivationInProof_2 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hprodImpl : ∏ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hNeInProof : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (derivationInProof_2 (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine hHpost_3.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hNeInProof (Nat.cast_ne_zero.mpr hPointSubmoduleDenominator_2.ne'))
    · exact isUnit_iff_ne_zero.mpr (hNeInProof (Nat.cast_ne_zero.mpr hDenominator_2.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hNeInProof (hLe_49 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hNeInProof hU0Impl)
      · exact isUnit_iff_ne_zero.mpr (hNeInProof hM0Impl)
    · rw [hBallMembership_2, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hprodImpl hS0)
  have hden : algebraMap (𝓞 F) F (derivationInProof_2 c' x den) =
      derivationInProof_2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    algebraMapEqDerivation _ _ _
  have hrel := (hHpost_4 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change derivationInProof_2 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalDerivation c t ϑ (𝒜.z f i) / derivationInProof_2 c t 𝒜.D) := ((hLe_49 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hBallMembership_2, hBallMembership_2, hS, frameInProof_2]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalDerivation c t ϑ (𝒜.β f)) * hidImpl⟩
  have hMatrixEqMulLeMulOfNonnegRight : (matrixInProof_2 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right hkN hJ0Impl.le
  have hcJ : 2 * ((d : ℝ) * (Fintype.card γ * (ackBound_4 * J))) ≤ hZeroGe_6 * J := by
    have := mul_le_mul_of_nonneg_right hCardEqBy_24 hJ0Impl.le
    linear_combination this
  have hCardIdentity_33 : 0 ≤ (d : ℝ) * (Fintype.card γ * (ackBound_4 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by positivity
  have hptImpl : NumberFieldDenMvPolynomialCofData den num km hZeroGe_6 J c' zzImpl τ (SubfieldExplicitInequalities : ℤ) := by
    refine ⟨hModularFormIdentity.trans (mul_le_mul_of_nonneg_right ?_ hJ0Impl.le), ?_, ?_, ?_, ?_, ?_⟩
    · exact hCardEqBy_23
    · intro o
      cases o with
      | none =>
        change varLocalHeight (SubfieldExplicitInequalities : 𝓞 F) ≤ hZeroGe_6 * J
        rw [hLogIdentity_51]
        linear_combination hLogEqBy_39 + hCardIdentity_33 + hcJ
      | some g =>
        change varLocalHeight (pointSubmodule_2 g) ≤ hZeroGe_6 * J
        linear_combination hSubfieldIdentity_2 g + hcJ
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change varLocalHeight (PrimrecPredEncCondition : 𝓞 F) ≤ km * J
          rw [hLogIdentity_58]
          linear_combination hLogEqBy_46 + hpost + hCardEqBy_35
        | some l =>
          exact ⟨(hCardIdentity_34 l).trans hCardEqBy_35, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn f false) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hLe_49 f false).2.1
          · change hSubPos / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn f true) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hLe_49 f true).2.1
          · change hSubPos / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (matrixInProof_43 f) ≤ hMatrixHnorm_2 / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact (hyg f).1
          · change hMatrixHnorm_2 / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hMatrixHnorm.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight (gg f) ≤ km * J
          exact (hyg f).2.trans hMatrixEqMulLeMulOfNonnegRight
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight U ≤ km * J
          exact hMem_28.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change varLocalHeight M ≤ varLocalHeight M / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']
          · change varLocalHeight M / J ≤ km
            rw [div_le_iff₀ hJ0Impl]
            exact (hValuePos_36.trans (mul_le_mul_of_nonneg_left hMulLeOfLeOneLeftIdentity_2 (Nat.cast_nonneg matrixInProof_2))).trans hMatrixEqMulLeMulOfNonnegRight
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change varLocalHeight μ ≤ km * J
          exact formHeightInProof_9.trans hMatrixEqMulLeMulOfNonnegRight
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change varLocalHeight (ww f s i) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Impl.ne']; exact ((hLe_49 f s).2.2 i).2
          · change hSubPos / J ≤ km
            rw [div_le_iff₀ hJ0Impl]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
    · intro h0
      have h0Impl : derivationInProof_2 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h0Impl, map_zero])
    · intro l
      change derivationInProof_2 c' x den * w' l = derivationInProof_2 c' x (num l)
      apply inj
      rw [map_mul, hden, algebraMapEqDerivation]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr hPointSubmoduleDenominator_2.ne', ?_⟩
      rw [logIdentity_3 SubfieldExplicitInequalities hPointSubmoduleDenominator_2]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hJ0Impl.le hMinLeLeftIdentity_2)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right hCardIdentity_21 hJ0Impl.le
      linear_combination hLogEqBy_39 + h1 + h2
  have hAddEqBy_3 : 0 ≤ varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) := by
    have := hHouseIdentity M
    positivity
  have hNormEqInfinitePlace : ((d : ℝ) * (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) + 1 / km) * J ≤
      intLogHeight (Algebra.norm ℤ (zzImpl (.inl (.inr (.inr 0))))) := by
    change _ ≤ intLogHeight (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) + 1 / km) * J =
        d * varLocalHeight M + d * (hMatrixHnorm_2 + ((n * k : ℕ) : ℝ) * hSubPos) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * varLocalHeight M ≤ d * (matrixInProof_2 * logDiscr F) := mul_le_mul_of_nonneg_left hValuePos_36 (Nat.cast_nonneg d)
    have hMulLeMulOfNonnegLeftIdentity_11 : ((d : ℝ) + 1) * matrixInProof_2 * logDiscr F ≤ ((d : ℝ) + 1) * matrixInProof_2 * (ackBound_4 * J) :=
      mul_le_mul_of_nonneg_left hModularFormIdentity (by positivity)
    have h_c : ((d : ℝ) + 1) * matrixInProof_2 * ackBound_4 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hMulEqLeMulOfOneLeLeft hJ0Impl.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hByIdentity_19 hJ0Impl.le
    linear_combination hnorm + horder + h_a + hMulLeMulOfNonnegLeftIdentity_11 + h_c + h_e
  have hfam : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (SubfieldExplicitInequalities : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p), MvPolynomialDenCondition p _ n (specialize (s ∘ c') den)
        (fun l => specialize (s ∘ c') (num l)) LeadInlCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) τ
        (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) e km := by
    intro p _ hp coprimeCard s
    have hNatCastDvdNatCastIdentity : ¬ p ∣ SubfieldExplicitInequalities := fun h => coprimeCard (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (SubfieldExplicitInequalities : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (SubfieldExplicitInequalities : WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)).coeff 0 =
          WittVector.constantCoeff (SubfieldExplicitInequalities : WittVector p (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => hNatCastDvdNatCastIdentity ((CharP.cast_eq_zero_iff (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) p SubfieldExplicitInequalities).mp h0)
    have hu : s (SubfieldExplicitInequalities : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hsatImpl := mulGt_11 hI SubfieldExplicitInequalities pointSubmodule_2 (fun g => (hyc g).1) s _ hu
    have himp := idealSpan_48 p (by omega) _ hsatImpl
    have hcWImpl : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g)) := fun g => by
      change s (pointSubmodule_2 g) = s (SubfieldExplicitInequalities : 𝓞 F) * (↑hsN.unit⁻¹ * s (pointSubmodule_2 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (LeadInlCarrier.polynomialMvPolynomial_5 f true)) ≤ hSubPos / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ hMatrixHnorm_2 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ hSubPos / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    have : Nonempty φ := ⟨pairIdentity⟩
    exact input γ σ ν ζ φ 𝒜 n k e infinitePlaceInProof_43 den cof num hn hW hpres (by omega)
      (boundedDegree_12 hcover (by omega)) (boundedDegree hDenCof (by omega))
      (boundedDegree hValuedStrictBound (by omega)) (fun l => boundedDegree (hnum l) (by omega)) p (s ∘ c') _
      hcWImpl himp τ (hSubPos / J) (hMatrixHnorm_2 / J) (div_nonneg realInProof_32 hJ0Impl.le) hτ km hKMembership_2
  have hform := hTrueGtDen F hd J _ c' zzImpl τ (SubfieldExplicitInequalities : ℤ) hptImpl hAddEqBy_3 hNormEqInfinitePlace hfam
  exact supportDegree bGt _ (PrimrecPredEncCondition : 𝓞 F) (Nat.cast_ne_zero.mpr hDenominator_2.ne')
    (fun l => isSymmOneUnivIdentity (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (hytImpl (.inl l)).1) hform

end Arithmetic.V.GrowthSteps

