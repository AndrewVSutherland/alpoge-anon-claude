module

public import P.ResidueConePoints.ProjectiveLinePoints.Matrix
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLeDist
public import P.ResidueConePoints.ProjectiveLinePoints.OnePoint
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.RationalPointApproximation.FamilyOperations.CastFin
public import P.RationalPointApproximation.RationalPointSteps.SnocMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 lo hi isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ℤ) (c : Fin k → ℤ) (D : BinaryForms.Data w.A.M k)

theorem lastIdentity_4 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, MeasurableCondition n (b α))
    (hMatrixBound_4 : 100 ≤ matrixInProof_20) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20) (he₁ : e₁ ≤ matrixInProof_20)
    (hMatrixLeR : matrixInProof_20 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < isLocalHomInProof_8)
    (realInProof_4 : ∀ P ∈ ω.S, isLocalHomInProof_8 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (hMatrixBound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ matrixInProof_20) (hV : ∀ α, Loc (V α))
    (submoduleZMod_7 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V)
    (hτ : 0 ≤ τ) (hLe_10 : τ ≤ matrixInProof_981) (hCardBound_5 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * matrixInProof_981 ≤ 1 / 2)
    (hc : Function.Injective c) (differentiableOnEqExp : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hInjectiveGt : ω.EvalGtNcardCondition ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = zMod_9 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hlab : ∀ v, ω.EvalGtNcardCondition ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n), SubmoduleCondition_2 τ E V →
      dist (w.A.reduceFiltration P (D.z v)) (w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [Fintype carrierInProof_14] (X : MixedSampleSpace → ZMod N) (T₀ : MixedSampleSpace → carrierInProof_13) (T₁ : MixedSampleSpace → carrierInProof_14)
    (hNormLeT : IsUniformLocal fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (cardInProof_129 : (Fintype.card carrierInProof_13 : ℝ) ≤ Real.exp T) (cardInProof_131 : (Fintype.card carrierInProof_14 : ℝ) ≤ Real.exp T) (hEqInProof_39 : V none = lieLeNorm X)
    (locInl : ∀ a, IsDeterminedBy (V (some (.inl a))) T₀) (hV₁ : ∀ b', IsDeterminedBy (V (some (.inr b'))) T₁) :
    ∃ y : w.A.M.F, w.A.IsFiniteStepGenerated y ∧ IsIntegerStepWithin y (matrixInProof_105 matrixInProof_20 T) ∧
      dist y (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry T₁) ≤ 3 ∧
      radius y ^ 2 ≤ matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ∧
      ∀ supportMonomialData_12 : BinaryForms.Data w.A.M (k + 1), (∀ v : Fin k, supportMonomialData_12.g v.castSucc = D.g v) →
        (∀ v : Fin k, supportMonomialData_12.z v.castSucc = D.z v) → (∀ v : Fin k, supportMonomialData_12.R v.castSucc = D.R v) →
        supportMonomialData_12.g (Fin.last k) = toZeroMatrix OnePoint.infty → supportMonomialData_12.z (Fin.last k) = y →
        supportMonomialData_12.R (Fin.last k) = matrixInProof_105 matrixInProof_20 T →
        2 * k * (hi * rangeIoi_3 n (fun b' : σ₁ => b (some (.inr b'))) +
            rangeIoi_7 n (b none) (b (some (.inr j)))) - matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
          radius (supportMonomialData_12.saturatedFiltration.fiber (0, 1)) ^ 2 - radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 := by
  classical
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hk1Impl : 1 ≤ k := by omega
  have hgi : intMatrixCast ℚ !![(0 : ℤ), 1; -1, 0] = toZeroMatrix (OnePoint.infty : OnePoint ℚ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [intMatrixCast, toZeroMatrix, Matrix.map_apply]
  have hdi : (!![(0 : ℤ), 1; -1, 0]).det = 1 := by simp [Matrix.det_fin_two]
  have hsi : (maxEntryNatAbs !![(0 : ℤ), 1; -1, 0] : ℝ) ≤ Real.exp (T ^ 2) := by
    have h1 : maxEntryNatAbs !![(0 : ℤ), 1; -1, 0] ≤ 1 := by
      unfold maxEntryNatAbs
      refine Finset.sup_le fun q _ => ?_
      obtain ⟨a, b⟩ := q
      fin_cases a <;> fin_cases b <;> simp
    exact (by exact_mod_cast h1 : (maxEntryNatAbs !![(0 : ℤ), 1; -1, 0] : ℝ) ≤ 1).trans (Real.one_le_exp (sq_nonneg T))
  have hri : ∀ P : Nat.Primes, mvPolynomialInProof_32 !![(0 : ℤ), 1; -1, 0] (BinaryForms.homogeneousCoords (OnePoint.infty : OnePoint (AlgebraicClosureZMod P))) = 0 := by
    intro P; simp [mvPolynomialInProof_32, BinaryForms.homogeneousCoords]
  have hInjectiveGt_2 : ω.EvalGtNcardCondition ε fun P => Function.Injective
      (Fin.snoc (α := fun _ => OnePoint (AlgebraicClosureZMod P)) (WiExistsFinSuccTheory.onePoint_8 P c) OnePoint.infty) := by
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hInjectiveGt le_rfl fun P _ hP => ?_
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    intro u v huv
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => rfl
      | cast v => simp [WiExistsFinSuccTheory.onePoint_8] at huv
    | cast u =>
      induction v using Fin.lastCases with
      | last => simp [WiExistsFinSuccTheory.onePoint_8] at huv
      | cast v =>
        simp only [Fin.snoc_castSucc, WiExistsFinSuccTheory.onePoint_8] at huv
        have h1 : (c u : AlgebraicClosureZMod P) = (c v : AlgebraicClosureZMod P) := OnePoint.coe_injective huv
        congr 1
        apply hP
        have hu : (c u : AlgebraicClosureZMod P) = algebraMap (ZMod P) (AlgebraicClosureZMod P) (c u : ZMod P) := by simp
        have hvImpl : (c v : AlgebraicClosureZMod P) = algebraMap (ZMod P) (AlgebraicClosureZMod P) (c v : ZMod P) := by simp
        rw [hu, hvImpl] at h1
        exact (algebraMap (ZMod P) (AlgebraicClosureZMod P)).injective h1
  have hMaxDistinctIdentity := maxDistinct w b V none (some (.inr j)) c D coefficientNormInProof hk1Impl differentiableOnEqExp hg hR hfin hD submoduleZMod_7 hlab _ hdi hsi
    (fun _ => OnePoint.infty) hri hInjectiveGt_2 hε hΛ
  clear hΛ
  have hValueEqZero_15 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0Impl : 0 < k := by omega
  have hSubMemPow : ε < 1 := by
    by_contra h
    push_neg at h
    have : (5 : ℝ) ≤ k + 2 := by linarith
    nlinarith
  have hLeTransIdentity_2 : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω (hlab ⟨0, hk0Impl⟩) hSubMemPow
    obtain ⟨E, hE⟩ := submoduleZMod_7 P hP
    exact dist_nonneg.trans (hQ E hE)
  have hB0 : 0 ≤ B := (w.d.valueNonneg_4 (hfin ⟨0, hk0Impl⟩)).trans (hD ⟨0, hk0Impl⟩)
  have h3 := hNormLeT.1
  have hT₁ : Loc T₁ := Loc.rootSharpMordellConjecture h3 fun ω ω' h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hMulEqBy_59 : H T₁ ≤ 3 * T := by
    have h1 : H T₁ ≤ H (fun ω => (X ω, T₀ ω, T₁ ω)) :=
      logIdentityCardBoundLe h3 fun ω ω' h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
    rw [IsUniformLocal.H hNormLeT] at h1
    refine h1.trans ?_
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card carrierInProof_13 * Fintype.card carrierInProof_14)).eq_or_lt with h0 | h0
    · have : ((N : ℝ) * ((Fintype.card carrierInProof_13 : ℝ) * Fintype.card carrierInProof_14)) = 0 := by
        push_cast at h0; rw [← h0]; ring
      rw [this, Real.log_zero]; linarith
    · push_cast at h0
      have hpos : (0 : ℝ) < N * ((Fintype.card carrierInProof_13 : ℝ) * Fintype.card carrierInProof_14) := mul_pos hNpos h0
      rw [Real.log_le_iff_le_exp hpos]
      have e3Impl : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [e3Impl]
      have h0Impl : (0 : ℝ) ≤ Fintype.card carrierInProof_13 := Nat.cast_nonneg _
      have h1Impl : (0 : ℝ) ≤ Fintype.card carrierInProof_14 := Nat.cast_nonneg _
      exact mul_le_mul hN (mul_le_mul cardInProof_129 cardInProof_131 h1Impl (Real.exp_pos T).le) (mul_nonneg h0Impl h1Impl) (Real.exp_pos T).le
  obtain ⟨y, hfy, hOneDivPosIdentity, hDy, hdy, hAlgebraicNumbersDivisibility, hny⟩ :=
    matrixLeDist_6 w hT hMatrixBound_4 (hlo.trans hlh) hhi hT₁ (by linarith)
  have hMatrixCardEqBy : 0 ≤ matrixCard_3 matrixInProof_20 T matrixInProof_981 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold matrixCard_3 binEntropyBound; positivity
  refine ⟨y, hfy, hOneDivPosIdentity, hdy, ?_, ?_⟩
  · unfold matrixCard_2
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * matrixInProof_20 * T := by positivity
    linarith
  intro supportMonomialData_12 hDiscrEqOne hzDImpl hRD hgl hzlImpl lastInProof_6
  have hMaximalIdealIdentity_4 : (supportMonomialData_12.R (Fin.last k) : ℝ) ≤ R := by
    rw [lastInProof_6]; unfold matrixInProof_105
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ matrixInProof_20 ^ 2 * T ^ 2 by positivity)
    linarith only [h1, hMatrixLeR]
  have hDl : w.d.D (supportMonomialData_12.z (Fin.last k)) ≤ B + R := by
    rw [hzlImpl]
    have hMulLeT_2 : 10000 ≤ matrixInProof_20 * T := by nlinarith only [hMatrixBound_4, hT]
    have h1 : hi * T ≤ matrixInProof_20 * T := mul_le_mul_of_nonneg_right hhi (by linarith only [hT])
    have h2 : matrixInProof_20 ≤ matrixInProof_20 * T := by nlinarith only [hMatrixBound_4, hT]
    have h3 : 10000 * (matrixInProof_20 * T) ≤ (matrixInProof_20 * T) * (matrixInProof_20 * T) :=
      mul_le_mul_of_nonneg_right hMulLeT_2 (by linarith only [hMulLeT_2])
    have h4 : (matrixInProof_20 * T) * (matrixInProof_20 * T) = matrixInProof_20 ^ 2 * T ^ 2 := by ring
    linarith only [hDy, h1, h2, h3, h4, hMulLeT_2, hhi, hMatrixLeR, hB0]
  obtain ⟨P, errInProof_14, hInjectiveEqAlgebraMap, hSnoc_2, distPolynomialIdentity, hupImpl, hlowImpl⟩ :=
    hMaxDistinctIdentity supportMonomialData_12 hDiscrEqOne hzDImpl hRD (hgl.trans hgi.symm) hMaximalIdealIdentity_4 (by rw [hzlImpl]; exact hfy) hDl
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hinj : Function.Injective fun v => (c v : ZMod P) := by
    intro u v huv
    have h1 : (c u : AlgebraicClosureZMod P) = (c v : AlgebraicClosureZMod P) := by
      have hu : (c u : AlgebraicClosureZMod P) = algebraMap (ZMod P) (AlgebraicClosureZMod P) (c u : ZMod P) := by simp
      have hvImpl : (c v : AlgebraicClosureZMod P) = algebraMap (ZMod P) (AlgebraicClosureZMod P) (c v : ZMod P) := by simp
      rw [hu, hvImpl]; exact congrArg _ huv
    have h2 := hInjectiveEqAlgebraMap (a₁ := u.castSucc) (a₂ := v.castSucc) (by simp [WiExistsFinSuccTheory.onePoint_8, onePoint_23, h1])
    exact Fin.castSucc_injective _ h2
  have hnd : WiExistsFinSuccTheory.onePoint_16 P c =
      Fin.snoc (α := fun _ => OnePoint (AlgebraicClosureZMod P)) (WiExistsFinSuccTheory.onePoint_8 P c) OnePoint.infty := by
    funext v
    induction v using Fin.lastCases with
    | last => simp [WiExistsFinSuccTheory.onePoint_16]
    | cast v => simp [WiExistsFinSuccTheory.onePoint_16]
  exact WiExistsFinSuccTheory.inrBound_3 w j b V c D P errInProof_14 hT (hn P errInProof_14) hcard hb hMatrixBound_4 hMatrixBound_2 he₁ hsupp realInProof_4 hint hk
    hMatrixBound hlo hlh hhi hV hSnoc_2 hτ hLe_10 hCardBound_5 hLeTransIdentity_2 hinj distPolynomialIdentity X T₀ T₁ hNormLeT hN cardInProof_129 cardInProof_131 hEqInProof_39 locInl hV₁ y (hAlgebraicNumbersDivisibility P) supportMonomialData_12 hzDImpl hzlImpl
    (fun z hz => by rw [hnd] at hz ⊢; exact hlowImpl z hz _) (fun z hz => hupImpl z hz _)

end ZeroFreeHalfPlane
