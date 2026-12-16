module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.ResidueConePoints.CoordinateUpdates.MatrixCard
public import P.RationalPointApproximation.FamilyOperations.NNRealMatrix
import P.ResidueConePoints.ProjectiveLinePoints.OnePointInfty
import P.ResidueConePoints.ProjectiveLinePoints.InrZMOD
import P.ResidueConePoints.ProjectiveLinePoints.RangeEqRangeIoi
import P.ResidueConePoints.PrimewiseSpans.InlIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.SysCoreTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 lo hi isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ℤ) (c : Fin k → ℤ) (D : BinaryForms.Data w.A.M k)

private theorem matrixIdentity_733 {K : Type} [Field K] (t : Matrix (Fin 2) (Fin 2) ℤ) (i l : Fin 2) :
    intMatrixCast K t i l = (t i l : K) := by
  simp [intMatrixCast]

private def matrixInProof_524 (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -u; 0, 1]

private def matrixCast_13 (w : PairMemDomUpperData) {k : ℕ} (c : Fin k → ℤ) (D : BinaryForms.Data w.A.M k)
    (hg : ∀ v, D.g v = zMod_9 (c v)) (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v)) : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData w.A k where
  toData := D
  existsIsUnitFactorial v := matrixInProof_524 (c v)
  cast v := by
    rw [hg v]
    ext i l
    rw [matrixIdentity_733]
    fin_cases i <;> fin_cases l <;> simp [matrixInProof_524, zMod_9]
  one v := by simp [matrixInProof_524, Matrix.det_fin_two]
  fin := hfin
  H := ∑ v, ((c v).natAbs + 1)
  bound v := by
    refine le_trans (Finset.sup_le fun q _ => ?_)
      (Finset.single_le_sum (f := fun v => (c v).natAbs + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    rcases q with ⟨i, l⟩
    fin_cases i <;> fin_cases l <;> simp [matrixInProof_524]

private theorem logBound_334 (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {k : ℕ} (c : Fin k → ℤ) (D : BinaryForms.Data w.A.M k)
    (hg : ∀ v, D.g v = zMod_9 (c v)) (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v)) {T R B : ℝ} (hT : 100 ≤ T)
    (hk : 3 ≤ k) (hR1 : 1 ≤ R) (hB0 : 0 ≤ B) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (differentiableOnEqExp : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    2 * logInProof_19 w.d (matrixCast_13 w c D hg hfin) / ω.Λ ≤ 1 / 4 := by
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
  have dirInProof_9 : (0 : ℝ) ≤ (D.sumR : ℝ) := Nat.cast_nonneg _
  have hCardLeR : (D.sumR : ℝ) ≤ X := by
    have h1 : (D.sumR : ℝ) ≤ k * R := by
      unfold BinaryForms.Data.sumR
      push_cast
      calc ∑ v, (D.R v : ℝ) ≤ ∑ _v : Fin k, R := Finset.sum_le_sum fun v _ => hR v
        _ = k * R := by simp
    exact h1.trans (hExpEqLeCeil R (by linarith only [hR1]) (by linarith only [hB0, hT]))
  have hDivisorsImageNonneg : 0 ≤ ∑ v, w.d.D (D.z v) := Finset.sum_nonneg fun v _ => w.d.valueNonneg_4 (hfin v)
  have numInProof_5 : ∑ v, w.d.D (D.z v) ≤ X := by
    have h1 : ∑ v, w.d.D (D.z v) ≤ k * B := by
      calc ∑ v, w.d.D (D.z v) ≤ ∑ _v : Fin k, B := Finset.sum_le_sum fun v _ => hD v
        _ = k * B := by simp
    exact h1.trans (hExpEqLeCeil B hB0 (by linarith only [hR1, hT]))
  have expInProof_149 : (1 : ℝ) ≤ ((matrixCast_13 w c D hg hfin).H : ℝ) := by
    have : 1 ≤ (matrixCast_13 w c D hg hfin).H :=
      le_trans (by omega) (Finset.single_le_sum (f := fun v => (c v).natAbs + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin k)))
    exact_mod_cast this
  have realInProof_55 : ((matrixCast_13 w c D hg hfin).H : ℝ) ≤ k * Real.exp (T ^ 2) := by
    show (((∑ v, ((c v).natAbs + 1) : ℕ)) : ℝ) ≤ _
    push_cast
    calc ∑ v, (((c v).natAbs : ℝ) + 1) ≤ ∑ _v : Fin k, Real.exp (T ^ 2) := Finset.sum_le_sum fun v _ => by
          have h1 : (0 : ℝ) < 1 + |(c v : ℝ)| := by positivity
          have h2 := (Real.log_le_iff_le_exp h1).1 (differentiableOnEqExp v)
          rw [Nat.cast_natAbs, Int.cast_abs]
          linarith only [h2]
      _ = k * Real.exp (T ^ 2) := by simp
  have logInProof_157 : Real.log ((matrixCast_13 w c D hg hfin).H : ℝ) ≤ X + X ^ 2 := by
    have h1 := Real.log_le_log (by linarith only [expInProof_149]) realInProof_55
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k by positivity)
    have h3 : T ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by linarith only [hT]) isometryInProof_8 2
    linarith only [h1, h2, h3, realInProof_48]
  have hAddLeL : Real.log (2 * ((matrixCast_13 w c D hg hfin).H : ℝ) * (D.sumR : ℝ)) ≤ 2 * X ^ 2 := by
    rcases eq_or_lt_of_le dirInProof_9 with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      positivity
    · rw [Real.log_mul (by positivity) h0.ne', Real.log_mul (by norm_num) (by linarith only [expInProof_149])]
      have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      have h3 := Real.log_le_sub_one_of_pos h0
      nlinarith only [h2, h3, logInProof_157, hCardLeR, hXBound_3]
  have hE : logInProof_19 w.d (matrixCast_13 w c D hg hfin) = 2 * (D.sumR : ℝ) * (∑ v, w.d.D (D.z v) +
      2000 * (D.sumR : ℝ) ^ 2 * Real.log (2 * ((matrixCast_13 w c D hg hfin).H : ℝ) * (D.sumR : ℝ))) := rfl
  have hClosedBallMembership : 0 ≤ X := by linarith only [hXBound_3]
  have hA : (D.sumR : ℝ) ^ 2 * Real.log (2 * ((matrixCast_13 w c D hg hfin).H : ℝ) * (D.sumR : ℝ)) ≤
      X ^ 2 * (2 * X ^ 2) :=
    (mul_le_mul_of_nonneg_left hAddLeL (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dirInProof_9 hCardLeR 2) (by positivity))
  have hI : ∑ v, w.d.D (D.z v) + 2000 * (D.sumR : ℝ) ^ 2 *
      Real.log (2 * ((matrixCast_13 w c D hg hfin).H : ℝ) * (D.sumR : ℝ)) ≤ X + 4000 * X ^ 4 := by
    nlinarith only [hA, numInProof_5]
  have hB1 : logInProof_19 w.d (matrixCast_13 w c D hg hfin) ≤ 2 * X * (X + 4000 * X ^ 4) := by
    rw [hE]
    have h1 := mul_le_mul_of_nonneg_left hI (show 0 ≤ 2 * (D.sumR : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_right (show 2 * (D.sumR : ℝ) ≤ 2 * X by linarith only [hCardLeR])
      (show 0 ≤ X + 4000 * X ^ 4 by positivity)
    linarith only [h1, h2]
  have hPowEqPowLtOne_2 : 16 * X ^ 2 + 64000 * X ^ 5 ≤ X ^ 7 := by
    have h5 : 0 ≤ X ^ 5 := by positivity
    have h2 : 64016 ≤ X ^ 2 := by nlinarith only [hXBound_3]
    have memComplSingletonIff_5 : X ^ 2 ≤ X ^ 5 := pow_le_pow_right₀ (by linarith only [hXBound_3]) (by norm_num)
    have e : X ^ 7 = X ^ 2 * X ^ 5 := by ring
    have h3 := mul_le_mul_of_nonneg_right h2 h5
    rw [e]
    linarith only [h3, memComplSingletonIff_5, h5]
  have hPowEqPowLePowRight_100 : X ^ 7 ≤ X ^ 80 := pow_le_pow_right₀ (by linarith only [hXBound_3]) (by norm_num)
  rw [div_le_iff₀ ω.hValuePos_5]
  linarith only [hB1, hPowEqPowLtOne_2, hPowEqPowLePowRight_100, hΛ]

theorem rangeIoiLePow (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, MeasurableCondition n (b α))
    (hMatrixBound_4 : 100 ≤ matrixInProof_20) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20) (he₁ : e₁ ≤ matrixInProof_20)
    (hMatrixLeR : matrixInProof_20 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < isLocalHomInProof_8)
    (realInProof_4 : ∀ P ∈ ω.S, isLocalHomInProof_8 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (hMatrixBound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ matrixInProof_20) (hV : ∀ α, Loc (V α))
    (submoduleZMod_7 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V)
    (hτ : 0 ≤ τ) (hLe_10 : τ ≤ matrixInProof_981) (hCardBound_5 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * matrixInProof_981 ≤ 1 / 2)
    (hc : Function.Injective c) (differentiableOnEqExp : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hInjectiveGt : ω.EvalGtNcardCondition ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = zMod_9 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hlab : ∀ v, ω.EvalGtNcardCondition ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V →
      dist (w.A.reduceFiltration P (D.z v)) (w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ) :
    (k : ℝ) ^ 2 * rangeIoi_9 n b - 2 * k * rangeIoi_7 n (b none) (b (some (.inr j))) -
        (matrixCard_3 matrixInProof_20 T matrixInProof_981 (Fintype.card (Option (σ₀ ⊕ σ₁))) k +
          100 * k ^ 2 * (e₁ + 3) * matrixInProof_20 * T + 10 * matrixInProof_20 ^ 2 * T + 1) ≤ radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 := by
  classical
  have hk0Impl : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hLtOfLtOfLeIdentity_4 := ω.hValuePos_5
  have hB0 : 0 ≤ B := le_trans (w.d.valueNonneg_4 (hfin ⟨0, by omega⟩)) (hD _)
  set E := matrixCast_13 w c D hg hfin with hBallIdentity_2
  have hexc : 2 * logInProof_19 w.d E / ω.Λ ≤ 1 / 4 :=
    logBound_334 w c D hg hfin hT hk (by nlinarith only [hMatrixLeR]) hB0 hR hD differentiableOnEqExp hΛ
  have hUnivIdentity_9 : ω.EvalGtNcardCondition (∑ _v : Fin k, ε) fun P => ∀ v ∈ (Finset.univ : Finset (Fin k)),
      ∀ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V →
        dist (w.A.reduceFiltration P (D.z v)) (w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁ :=
    ω.inductionOnEmptyMem _ _ _ fun v _ => hlab v
  have hSmoothHypersurfacesEqIdx : ε + ∑ _v : Fin k, ε + 2 * logInProof_19 w.d E / ω.Λ < 1 := by
    have hs : ∑ _v : Fin k, ε = (k : ℝ) * ε := by simp
    rw [hs]
    rcases le_or_gt 0 ε with h0 | h0
    · linarith only [hε, hexc, h0]
    · have : (k : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
      linarith only [this, hexc, h0]
  obtain ⟨P, errInProof_14, ⟨hinj, distPolynomialIdentity⟩, hCore_32⟩ :=
    TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω hInjectiveGt hUnivIdentity_9)
      (primesOnePoint w.bGt ω E).2) hSmoothHypersurfacesEqIdx
  have naturalInProof_35 : 7 ≤ (P : ℕ) := ω.naturalInProof P errInProof_14
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨optionInProof_2, idealSpan_49⟩ := submoduleZMod_7 P errInProof_14
  have hLeTransIdentity_2 : 0 ≤ e₁ :=
    le_trans dist_nonneg (distPolynomialIdentity ⟨0, by omega⟩ (Finset.mem_univ _) optionInProof_2 idealSpan_49)
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hAddIdentity_18
  have hinjImpl : Function.Injective fun v => ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have hCardIdentity_28 : N'.card = k := by
    rw [hAddIdentity_18, Finset.card_image_of_injective _ hinjImpl]
    simp
  have supportCoeff_38 := inrZMOD (w.sys P naturalInProof_35) j b N' w.fueterPolyaConjectureStatement (by linarith only [hT]) (hn P errInProof_14) hcard hb hMatrixBound_2
    (fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (realInProof_4 P errInProof_14)⟩) hint
    (by simp [hAddIdentity_18]) (by rw [hCardIdentity_28]; exact hk) (by rw [hCardIdentity_28]; exact hMatrixBound) hlo hlh hhi optionInProof_2 idealSpan_49.1
  obtain ⟨hcong, hnorm, hPolynomialMembership, -⟩ := supportCoeff_38
  set x := coneSubmoduleZMod (w.sys P naturalInProof_35) n b optionInProof_2 none (some (.inr j)) with hxdef
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (AlgebraicClosureZMod P) := ArithmeticProofFramework.ResidueGeometry.onePointEmbedding (P : ℕ)
  let nd : Fin k → OnePoint (AlgebraicClosureZMod P) := fun v => ρ ((c v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  have hnd : Function.Injective nd := ρ.injective.comp hinjImpl
  have mulLeAdd : ∀ v, mvPolynomialInProof_32 (E.existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (nd v)) = 0 := by
    intro v
    simp [nd, ρ, ArithmeticProofFramework.ResidueGeometry.onePointEmbedding, mvPolynomialInProof_32, BinaryForms.homogeneousCoords, hBallIdentity_2, matrixCast_13, matrixInProof_524]
  let z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := Function.extend nd (fun v => w.A.reduceFiltration P (D.z v)) 0
  have hz : ∀ v, z (nd v) = w.A.reduceFiltration P (E.z v) := fun v => hnd.extend_apply _ _ _
  have hN : Finset.univ.image nd = N'.map ρ := by
    rw [hAddIdentity_18, Finset.map_eq_image, Finset.image_image]
    rfl
  have hTraceIntermediateField := hCore_32 nd hnd mulLeAdd z hz (ρ OnePoint.infty) (0, 1) (by simp)
  rw [hN] at hTraceIntermediateField
  let zc : OnePoint (AlgebraicClosureZMod P) → (w.core P).W'.M.F := fun t => onePoint_5 x (Function.invFun ρ t)
  let z' : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F := fun t => (w.core P).evalEqZero_2 (zc t)
  have hCoreIdentity : ∀ v, z' (nd v) = (w.core P).evalEqZero_2 (x (c v)) := by
    intro v
    simp only [z', zc, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).evalEqZero_2 (x (((c v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (c v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have hlabel : ∀ v, z' (nd v) =
      w.lNeCard P n b (submoduleZMod_3 optionInProof_2 none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [hCoreIdentity, PairMemDomUpperData.coreIdentity w P naturalInProof_35]
    rfl
  set s0 := ρ OnePoint.infty with hs0
  have hMatrixNonneg_2 : 0 ≤ matrixInProof_20 := by linarith only [hMatrixBound_4]
  have hT0Impl : 0 ≤ T := by linarith only [hT]
  have hx0 : radius (x 0) ≤ matrixInProof_20 * T := by
    have hF : (fun o α => submoduleZMod_3 optionInProof_2 none (some (.inr j)) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => optionInProof_2 α o := by
      funext o α
      simp [submoduleZMod_3]
    have h1 := Cone.sqrtBound_2 (w.sys P naturalInProof_35) hb (ϱ := matrixInProof_20.toNNReal)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le hMatrixNonneg_2).2 (hMatrixBound_2 α 0 μ)) idealSpan_49.1
    have hValueNonneg_37 : x 0 = Cone.lNeCard (w.sys P naturalInProof_35) n b fun o α => optionInProof_2 α o := by
      rw [hxdef, coneSubmoduleZMod, hF]
    rw [hValueNonneg_37]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ hMatrixNonneg_2]
    refine mul_le_mul_of_nonneg_left ?_ hMatrixNonneg_2
    have hLogLeS : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul hcard (hn P errInProof_14) hLogLeS hT0Impl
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
          rw [((w.core P).isometryDistEqEq_2 (x (c v)) 0).2]
          exact hxs _
      _ = k * (matrixInProof_20 * T) := by simp
  have hdist : dist (frobeniusLimit (P : ℕ) (N'.map ρ) z s0) (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) ≤ k * e₁ := by
    calc _ ≤ ∑ t ∈ N'.map ρ, dist (z t) (z' t) := distBound_8 _ _ _ _ _
      _ = ∑ v, dist (z (nd v)) (z' (nd v)) := by rw [← hN, Finset.sum_image fun a _ b _ h => hnd h]
      _ ≤ ∑ _v : Fin k, e₁ := Finset.sum_le_sum fun v _ => by
          rw [hz v, hlabel v]
          exact distPolynomialIdentity v (Finset.mem_univ _) optionInProof_2 idealSpan_49
      _ = k * e₁ := by simp
  have computableGtIdentity : radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) = radius (ArithmeticProofFramework.ResidueGeometry.fibZMod (P : ℕ) N' (onePoint_5 x) OnePoint.infty) := by
    have hhom : frobeniusLimit (P : ℕ) (N'.map ρ) z' s0 = (w.core P).evalEqZero_2 (frobeniusLimit (P : ℕ) (N'.map ρ) zc s0) :=
      appRangeCondition (P : ℕ) (N'.map ρ) zc s0 (w.core P).φ ((w.core P).logLeNatAbs Unit)
    rw [hhom, ((w.core P).isometryDistEqEq_2 _ 0).2]
    rfl
  have hPosLog : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hsupp α m μ h).1, lt_of_lt_of_le (hsupp α m μ h).2 (realInProof_4 P errInProof_14)⟩
  have hNS := (rangeIoiIdentity (p := (P : ℕ)) w.fueterPolyaConjectureStatement b hb hPosLog).1
  have hBallMembership_3 := rangeEqRangeIoi (p := (P : ℕ)) w.fueterPolyaConjectureStatement (b none) (b (some (.inr j))) (hb _) (hb _)
    (hPosLog none) (hPosLog _)
  have hErrBound : 0 ≤ matrixCard_3 matrixInProof_20 T matrixInProof_981 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold matrixCard_3 binEntropyBound
    positivity
  have hL : (k : ℝ) ^ 2 * rangeIoi_9 n b - 2 * k * rangeIoi_7 n (b none) (b (some (.inr j))) ≤
      radius (frobeniusLimit (P : ℕ) (N'.map ρ) z' s0) ^ 2 := by
    have h := hPolynomialMembership OnePoint.infty
    rw [hCardIdentity_28, hNS, hBallMembership_3, ← computableGtIdentity] at h
    exact h
  have hTrdegIdentity : radius (frobeniusLimit (P : ℕ) (N'.map ρ) z s0) ^ 2 ≤ radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 + 1 := hTraceIntermediateField
  have rEqZero : 0 ≤ radius (frobeniusLimit (P : ℕ) (N'.map ρ) z s0) := valueNonneg _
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
  linarith only [hL, hsq, hMatrixIdentity_44, hTrdegIdentity, hErrBound, hpos, hExpIdentity_7]

end ZeroFreeHalfPlane.SysCoreTheory_2
