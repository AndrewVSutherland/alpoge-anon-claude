module
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLabSubmoduleSomeData
import P.ResidueConePoints.ProjectiveLinePoints.AttachOnePoint
import P.ResidueConePoints.ProjectiveLinePoints.Isomorphic
import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
import P.ResidueConePoints.ProjectiveLinePoints.RangeEqRangeIoi
import P.ResidueConePoints.PrimewiseSpans.InlIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IntCastEqIntCastIffMapEqImageTheory

private theorem matrixEqNatAbs (c : ℤ) (i l : Fin 2) :
    ∃ x : ℤ, matrixInProof_31 ((c : ℤ) : 𝓞 L) i l = (x : 𝓞 L) ∧ x.natAbs ≤ c.natAbs + 1 := by
  fin_cases i <;> fin_cases l
  · exact ⟨1, by simp [matrixInProof_31], by omega⟩
  · exact ⟨-c, by simp [matrixInProof_31], by simp⟩
  · exact ⟨0, by simp [matrixInProof_31], by omega⟩
  · exact ⟨1, by simp [matrixInProof_31], by omega⟩

private theorem numberFieldEqNatAbs (x : ℤ) : NumberField.house (((x : 𝓞 L) : L)) = ((x.natAbs : ℕ) : ℝ) := by
  rw [Nat.cast_natAbs, ← NumberField.house_intCast (K := L) x]
  congr 1

private def matrixCast_11 (w : PairMemDomUpperData L) {k : ℕ} (cN : Fin k → ℤ) (D : BinaryForms.Data w.W.M k)
    (hg : ∀ v, D.g v = toF (matrixInProof_31 ((cN v : ℤ) : 𝓞 L))) (hfin : ∀ v, w.RangeStepCondition (D.z v)) (hk : 1 ≤ k) :
    w.SupportMonomialDataMatrixExtData k where
  toData := D
  existsIsUnitFactorial v := matrixInProof_31 ((cN v : ℤ) : 𝓞 L)
  cast := hg
  one v := by simp [matrixInProof_31, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((cN v).natAbs + 1)
  one_le := le_trans (by omega) (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
  bound v i l := by
    obtain ⟨x, hx, hxc⟩ := matrixEqNatAbs (L := L) (cN v) i l
    rw [hx, numberFieldEqNatAbs]
    have h1 : x.natAbs ≤ ∑ v, ((cN v).natAbs + 1) := hxc.trans
      (Finset.single_le_sum (f := fun v => (cN v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    exact_mod_cast h1

private theorem evalLeRange (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {k : ℕ} (E : w.SupportMonomialDataMatrixExtData k) {T R B : ℝ} (hT : 100 ≤ T) (hk : 3 ≤ k)
    (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (E.R v : ℝ) ≤ R) (hD : ∀ v, w.heightImpl (E.z v) ≤ B)
    (hAlgebraMapLeT : w.algebraMapInProof ≤ T) (hComputableGt : (Fintype.card w.D : ℝ) ≤ T) (realInProof_55 : (E.H : ℝ) ≤ k * Real.exp (T ^ 2))
    (hΛ : ((k + 2) * (R + B + T + 100)) ^ 90 ≤ ω.Λ) :
    2 * (Fintype.card w.D : ℝ) * logInProof_19 w E / ω.Λ ≤ 1 / 4 := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((k : ℝ) + 2) * (R + B + T + 100) := ⟨_, rfl⟩
  rw [← hX] at hΛ
  have hk0Impl : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hS : (100 : ℝ) ≤ R + B + T + 100 := by linarith only [hR1, hB0, hT]
  have hXBound_3 : 500 ≤ X := by rw [hX]; nlinarith only [hk0Impl, hS]
  have hExpEqLeCeil : ∀ y : ℝ, 0 ≤ y → y ≤ R + B + T + 100 → (k : ℝ) * y ≤ X := fun y hy0 hy => by
    rw [hX]
    exact mul_le_mul (by linarith only) hy hy0 (by linarith only [hS])
  have isometryInProof_8 : T ≤ X := by
    have := hExpEqLeCeil T (by linarith only [hT]) (by linarith only [hR1, hB0]); nlinarith only [this, hk0Impl, hT]
  have realInProof_48 : (k : ℝ) ≤ X := by
    have := hExpEqLeCeil 1 zero_le_one (by linarith only [hS]); linarith only [this]
  have dirInProof_9 : (0 : ℝ) ≤ (E.sumR : ℝ) := Nat.cast_nonneg _
  have hCardLeR : (E.sumR : ℝ) ≤ X := by
    have h1 : (E.sumR : ℝ) ≤ k * R := by
      unfold BinaryForms.Data.sumR
      push_cast
      calc ∑ v, (E.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    exact h1.trans (hExpEqLeCeil R (by linarith only [hR1]) (by linarith only [hB0, hT]))
  have numInProof_5 : ∑ v, w.heightImpl (E.z v) ≤ X := by
    have h1 : ∑ v, w.heightImpl (E.z v) ≤ k * B := by
      calc ∑ v, w.heightImpl (E.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    exact h1.trans (hExpEqLeCeil B hB0 (by linarith only [hR1, hT]))
  have expInProof_149 : (1 : ℝ) ≤ (E.H : ℝ) := by exact_mod_cast E.one_le
  have logInProof_157 : Real.log (E.H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [expInProof_149]) realInProof_55
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) isometryInProof_8 2
    linarith only [h1, h2, h3, realInProof_48]
  have hSubmoduleEqLogNonneg : 0 ≤ Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) := by
    rcases eq_or_lt_of_le dirInProof_9 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
    · have h1 : (1 : ℝ) ≤ (E.sumR : ℝ) := by
        have : 0 < E.sumR := by exact_mod_cast h0
        exact_mod_cast this
      exact Real.log_nonneg (by nlinarith only [h1, expInProof_149])
  have hAddLeL : Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le dirInProof_9 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [expInProof_149])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, logInProof_157, hCardLeR, hXBound_3]
  have hClosedBallMembership : 0 ≤ X := by linarith only [hXBound_3]
  have hA0Impl : 0 ≤ (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) := by positivity
  have hA : (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) ≤ X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left hAddLeL (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dirInProof_9 hCardLeR 2) (by positivity))
  have hCNotMemAdjoin : w.algebraMapInProof * (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) ≤ X * (2 * X ^ 4) := by
    rw [mul_assoc]
    have h1 := mul_le_mul_of_nonneg_right hAlgebraMapLeT hA0Impl
    have h2 := mul_le_mul isometryInProof_8 (show (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) ≤ 2 * X ^ 4 by
      nlinarith only [hA]) hA0Impl hClosedBallMembership
    linarith only [h1, h2]
  have hI : ∑ v, w.heightImpl (E.z v) + w.algebraMapInProof * (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ)) ≤
      X + 2 * X ^ 5 := by nlinarith only [hCNotMemAdjoin, numInProof_5]
  have hE : logInProof_19 w E = 2 * (E.sumR : ℝ) * (∑ v, w.heightImpl (E.z v) +
      w.algebraMapInProof * (E.sumR : ℝ) ^ 2 * Real.log (2 * (E.H : ℝ) * (E.sumR : ℝ))) := rfl
  have hB1 : logInProof_19 w E ≤ 2 * X * (X + 2 * X ^ 5) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (E.sumR : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (E.sumR : ℝ) ≤ 2 * X by linarith only [hCardLeR])
      (show 0 ≤ X + 2 * X ^ 5 by positivity)
    linarith only [h1, h2]
  have hDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hB2 : (Fintype.card w.D : ℝ) * logInProof_19 w E ≤ X * (2 * X * (X + 2 * X ^ 5)) :=
    (mul_le_mul_of_nonneg_left hB1 hDNonneg).trans
      (mul_le_mul_of_nonneg_right (hComputableGt.trans isometryInProof_8) (by positivity))
  have hPowEqOneLePow_3 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) ≤ X ^ 8 := by
    have h7 : 0 ≤ X ^ 7 := by positivity
    have pointsInProof_16 : X ^ 3 ≤ X ^ 7 := pow_le_pow_right₀ (by linarith only [hXBound_3]) (by norm_num)
    have e1 : 8 * (X * (2 * X * (X + 2 * X ^ 5))) = 16 * X ^ 3 + 32 * X ^ 7 := by ring
    have e2 : X ^ 8 = X * X ^ 7 := by ring
    rw [e1, e2]
    nlinarith only [h7, pointsInProof_16, hXBound_3]
  have hPowEqPowLePowRight_39 : X ^ 8 ≤ X ^ 90 := pow_le_pow_right₀ (by linarith only [hXBound_3]) (by norm_num)
  rw [div_le_iff₀ ω.hValuePos_5]
  linarith only [hB2, hPowEqOneLePow_3, hPowEqPowLePowRight_39, hΛ]

end IntCastEqIntCastIffMapEqImageTheory

variable {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {lab : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → 𝓞 L}
  {cN : Fin k → ℤ} {D : BinaryForms.Data w.W.M k}

open Classical in
theorem labLePow (hI : MatrixLabSubmoduleSomeData w ω n T matrixInProof_20 isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B j lab b k V cN D) :
    (k : ℝ) ^ 2 * rangeIoi_9 n b - 2 * k * rangeIoi_7 n (b (none, lab)) (b (some (.inr j), lab)) -
        matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 := by
  have hk := hI.hk
  have hT := hI.hT
  have hk0Impl : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hB0 : 0 ≤ B := le_trans (w.heightNonneg (hI.hfin ⟨0, by omega⟩)) (hI.hD _)
  have hOneBound_27 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have hDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hComputableGt : (Fintype.card w.D : ℝ) ≤ T := by
    have := hI.hcard
    nlinarith only [this, hOneBound_27, hDNonneg]
  have hCardIdentity_27 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [h1, Module.finrank_eq_card_basis w.b]
  have hCIdentity_3 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod]
    push_cast
    rw [hCardIdentity_27, mul_comm]
    exact hI.hcard
  set E := IntCastEqIntCastIffMapEqImageTheory.matrixCast_11 w cN D hI.hg hI.hfin (by omega) with hBallIdentity_2
  have realInProof_55 : (E.H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((cN v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((cN v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(cN v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (hI.differentiableOnEqExp v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have hexc : 2 * (Fintype.card w.D : ℝ) * logInProof_19 w E / ω.Λ ≤ 1 / 4 :=
    IntCastEqIntCastIffMapEqImageTheory.evalLeRange w E hT hk (by nlinarith only [hI.hMatrixLeR]) hB0 hI.hR hI.hD hI.hAlgebraMapLeT hComputableGt realInProof_55 hI.hΛ
  have hUnivIdentity_9 := ω.inductionOnEmptyMem (Finset.univ : Finset (Fin k)) (fun _ => ε) _ fun v _ => hI.hlab v
  have hSmoothHypersurfacesEqIdx : ε + ∑ _v : Fin k, ε + 2 * (Fintype.card w.D : ℝ) * logInProof_19 w E / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    have hε := hI.hε
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · nlinarith only [hε, hexc, h0]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, hexc, h0]
  obtain ⟨P, errInProof_14, ⟨hinj, distPolynomialIdentity⟩, hCore_32⟩ :=
    TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hI.hInjectiveGt hUnivIdentity_9)
      (ZeroFreeHalfPlane.Field.QuantitativeImpl.primesOnePoint w ω hI.hω E).2) hSmoothHypersurfacesEqIdx
  have hPrimesEqMemCoe : P ∈ w.submoduleAddSubmonoid := hI.hω (Finset.mem_coe.2 errInProof_14)
  have naturalInProof_35 : 7 ≤ (P : ℕ) := ω.naturalInProof P errInProof_14
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨optionInProof_2, idealSpan_49⟩ := hI.submoduleZMod_7 P errInProof_14
  have hLeTransIdentity_2 : 0 ≤ e₁ :=
    le_trans dist_nonneg (distPolynomialIdentity ⟨0, by omega⟩ (Finset.mem_univ _) optionInProof_2 idealSpan_49)
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hAddIdentity_18
  have hinjImpl : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have hCardIdentity_28 : N'.card = k := by
    rw [hAddIdentity_18, Finset.card_image_of_injective _ hinjImpl]
    simp
  have hPosLog : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.realInProof_4 P errInProof_14)⟩
  have supportCoeff_38 := zMODCard (w.sys P naturalInProof_35) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), lab))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab)) w.fueterPolyaConjectureStatement (by linarith only [hT]) (hI.hn P errInProof_14)
    (by simp) hCIdentity_3 hI.hb hI.hMatrixBound_2 hPosLog hI.hint (by simp [hAddIdentity_18]) (by rw [hCardIdentity_28]; exact hk)
    (by rw [hCardIdentity_28]; exact hI.hMatrixBound) (by linarith only [hI.hMatrixBound_4]) optionInProof_2 (by convert idealSpan_49.1)
  obtain ⟨hcong, hnorm, hPolynomialMembership, -⟩ := supportCoeff_38
  set x := coneSubmoduleZMod (w.sys P naturalInProof_35) n b optionInProof_2 ((none : Option (σ₀ ⊕ σ₁)), lab)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab) with hxdef
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (AlgebraicClosureZMod P) := ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)
  let nd : Fin k → OnePoint (AlgebraicClosureZMod P) := fun v => ρ ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  have hnd : Function.Injective nd := ρ.injective.comp hinjImpl
  have mulLeAdd : ∀ v, quantitativeInProof_3 (w.ι P hPrimesEqMemCoe) (E.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0 := by
    intro v
    simp [nd, ρ, ArithmeticProofFramework.ResidueGeometry.onePointEmbedding, quantitativeInProof_3, BinaryForms.homogeneousCoords, hBallIdentity_2, IntCastEqIntCastIffMapEqImageTheory.matrixCast_11, matrixInProof_31]
  let z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := Function.extend nd (fun v => w.polynomialIdentity P (D.z v)) 0
  have hz : ∀ v, z (nd v) = w.polynomialIdentity P (E.z v) := fun v => hnd.extend_apply _ _ _
  have hN : Finset.univ.image nd = N'.map ρ := by
    rw [hAddIdentity_18, Finset.map_eq_image, Finset.image_image]
    rfl
  have hTraceIntermediateField := hCore_32 hPrimesEqMemCoe nd hnd mulLeAdd z hz (ρ OnePoint.infty) (0, 1) (by simp)
  rw [hN] at hTraceIntermediateField
  let zc : OnePoint (AlgebraicClosureZMod P) → (w.core P).W'.M.F := fun t => onePoint_5 x (Function.invFun ρ t)
  let z' : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun t => (w.core P).evalEqZero_2 (zc t)
  have hCoreIdentity : ∀ v, z' (nd v) = (w.core P).evalEqZero_2 (x (cN v)) := by
    intro v
    simp only [z', zc, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).evalEqZero_2 (x (((cN v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (cN v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have hlabel : ∀ v, z' (nd v) = w.derivationInProof.lNeCard P n b (submoduleZMod_3 optionInProof_2 ((none : Option (σ₀ ⊕ σ₁)), lab)
      ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [hCoreIdentity, ZeroFreeHalfPlane.PairMemDomUpperData.coreIdentity w.derivationInProof P naturalInProof_35]
    rfl
  set s0 := ρ OnePoint.infty with hs0
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := by linarith only [hI.hMatrixBound_4]
  have hT0Impl : 0 ≤ T := by linarith only [hT]
  have hx0 : radius (x 0) ≤ matrixInProof_20 * T := by
    have hF : (fun o α => submoduleZMod_3 optionInProof_2 ((none : Option (σ₀ ⊕ σ₁)), lab)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => optionInProof_2 α o := by
      funext o α
      simp [submoduleZMod_3]
    have h1 := Cone.sqrtBound_2 (w.sys P naturalInProof_35) hI.hb (ϱ := matrixInProof_20.toNNReal) (F := fun o α => optionInProof_2 α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le hMatrixNonneg_2).2 (hI.hMatrixBound_2 α 0 μ)) (by convert idealSpan_49.1)
    have hValueNonneg_37 : x 0 = Cone.lNeCard (w.sys P naturalInProof_35) n b fun o α => optionInProof_2 α o := by
      rw [hxdef, coneSubmoduleZMod, hF]
    rw [hValueNonneg_37]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ hMatrixNonneg_2]
    refine mul_le_mul_of_nonneg_left ?_ hMatrixNonneg_2
    have hLogLeS : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul hCIdentity_3 (hI.hn P errInProof_14) hLogLeS hT0Impl
      _ = T := Real.sqrt_mul_self hT0Impl
  have hxs : ∀ s, radius (x s) ≤ matrixInProof_20 * T := by
    intro s
    have e : radius (x s) = radius (x 0) :=
      (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have mulBoundInProof_34 : radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) ≤ k * (matrixInProof_20 * T) := by
    have h1 := distBound_8 (P : ℕ) (N'.map ρ) z' (fun _ => 0) s0
    rw [valueEqZero_45] at h1
    calc radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) = dist (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
      _ ≤ ∑ t ∈ N'.map ρ, dist (z' t) 0 := h1
      _ = ∑ v, dist (z' (nd v)) 0 := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, matrixInProof_20 * T := Finset.sum_le_sum fun v _ => by
          rw [hCoreIdentity]
          show radius _ ≤ _
          rw [((w.core P).isometryDistEqEq_2 (x (cN v)) 0).2]
          exact hxs _
      _ = k * (matrixInProof_20 * T) := by simp
  have hdist : dist (frobeniusLimit (P : ℕ) (N'.map ρ) z s0) (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) ≤ k * e₁ := by
    calc _ ≤ ∑ t ∈ N'.map ρ, dist (z t) (z' t) := distBound_8 _ _ _ _ _
      _ = ∑ v, dist (z (nd v)) (z' (nd v)) := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, e₁ := Finset.sum_le_sum fun v _ => by
          rw [hz v, hlabel v]
          exact distPolynomialIdentity v (Finset.mem_univ _) optionInProof_2 idealSpan_49
      _ = k * e₁ := by simp
  have computableGtIdentity : radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) =
      radius (ArithmeticProofFramework.ResidueGeometry.fibZMod (P : ℕ) N' (onePoint_5 x) OnePoint.infty) := by
    have hhom : frobeniusLimit (P : ℕ) (N'.map ρ) z' s0 = (w.core P).evalEqZero_2 (frobeniusLimit (P : ℕ) (N'.map ρ) zc s0) :=
      appRangeCondition (P : ℕ) (N'.map ρ) zc s0 (w.core P).φ ((w.core P).logLeNatAbs Unit)
    rw [hhom, ((w.core P).isometryDistEqEq_2 _ 0).2]
    rfl
  have hNS := (rangeIoiIdentity (p := (P : ℕ)) w.fueterPolyaConjectureStatement b hI.hb hPosLog).1
  have hBallMembership_3 := rangeEqRangeIoi (p := (P : ℕ)) w.fueterPolyaConjectureStatement (b ((none : Option (σ₀ ⊕ σ₁)), lab))
    (b ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab)) (hI.hb _) (hI.hb _) (hPosLog _) (hPosLog _)
  have hErrBound : 0 ≤ matrixCard_3 matrixInProof_20 T matrixInProof_981 (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k := by
    unfold matrixCard_3 binEntropyBound
    positivity
  have hL : (k : ℝ) ^ 2 * rangeIoi_9 n b - 2 * k * rangeIoi_7 n (b ((none : Option (σ₀ ⊕ σ₁)), lab))
      (b ((some (.inr j) : Option (σ₀ ⊕ σ₁)), lab)) ≤ radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) ^ 2 := by
    have h := hPolynomialMembership OnePoint.infty
    rw [hCardIdentity_28, hNS, hBallMembership_3, ← computableGtIdentity] at h
    exact h
  have hTrdegIdentity : radius (frobeniusLimit (P : ℕ) (N'.map ρ) z s0) ^ 2 ≤ radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 + 1 := hTraceIntermediateField
  have ha0 : 0 ≤ radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) := valueNonneg _
  have hfaImpl : radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) ≤ radius (frobeniusLimit (P : ℕ) (N'.map ρ) z s0) + k * e₁ := by
    have h := dist_triangle (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) (frobeniusLimit (P : ℕ) (N'.map ρ) z s0) 0
    have e1 : radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) = dist (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) 0 := rfl
    have e2 : radius (frobeniusLimit (P : ℕ) (N'.map ρ) z s0) = dist (frobeniusLimit (P : ℕ) (N'.map ρ) z s0) 0 := rfl
    rw [dist_comm (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) (frobeniusLimit (P : ℕ) (N'.map ρ) z s0)] at h
    rw [e1, e2]
    linarith only [h, hdist]
  have castHomIdentity : 0 ≤ (k : ℝ) * e₁ := mul_nonneg (Nat.cast_nonneg _) hLeTransIdentity_2
  have hsq : radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) ^ 2 - 2 * radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤
      radius (frobeniusLimit (P : ℕ) (N'.map ρ) z s0) ^ 2 := by
    rcases le_or_gt ((k : ℝ) * e₁) (radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0)) with h | h
    · have h2 : (radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) - k * e₁) ^ 2 ≤ radius (frobeniusLimit (P : ℕ) (N'.map ρ) z s0) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [h]) (by linarith only [hfaImpl]) 2
      linarith only [h2, sq_nonneg ((k : ℝ) * e₁)]
    · have h3 : radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) * (radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) - 2 * (k * e₁)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith only [h, ha0])
      linarith only [h3, sq_nonneg (radius (frobeniusLimit (P : ℕ) (N'.map ρ) z s0))]
  have hMatrixIdentity_44 : radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) * (k * e₁) ≤ (k * (matrixInProof_20 * T)) * (k * e₁) :=
    mul_le_mul_of_nonneg_right mulBoundInProof_34 castHomIdentity
  have hpos : 0 ≤ (k : ℝ) ^ 2 * matrixInProof_20 * T * (98 * e₁ + 300) := by positivity
  have hExpIdentity_7 : 0 ≤ matrixInProof_20 ^ 2 * T := by positivity
  unfold matrixCard_2
  linarith only [hL, hsq, hMatrixIdentity_44, hTrdegIdentity, hErrBound, hpos, hExpIdentity_7]

end ZeroFreeHalfPlane.Field.QuantitativeImpl

