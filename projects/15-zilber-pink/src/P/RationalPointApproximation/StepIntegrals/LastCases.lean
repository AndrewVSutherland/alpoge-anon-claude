module

public import P.RationalPointApproximation.RationalPointSteps.LastIdentity
public import P.ResidueConePoints.ProjectiveLinePoints.MatrixLeMatrixCard
public import P.RationalPointApproximation.FamilyResidueBounds.ErrBound
public import P.ResidueGeometry.UnipotentAveraging.ExpMemC
public import P.ResidueGeometry.ResidueFamilies.CompletionIdentity
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

private def supportMonomialData_7 {A : ArithmeticGaussianGeometry} {k : ℕ} (D : BinaryForms.Data A.M k) (g : Matrix (Fin 2) (Fin 2) ℚ) (hdetImpl : g.det ≠ 0)
    (hap : ∀ v, D.g v 0 0 * g 0 1 ≠ D.g v 0 1 * g 0 0) (z : A.M.F) (R : ℕ) (hz : IsIntegerStepWithin z R) :
    BinaryForms.Data A.M (k + 1) where
  g := Fin.lastCases g D.g
  det v := by
    induction v using Fin.lastCases with
    | last => simpa using hdetImpl
    | cast v => simpa using D.det v
  pairwise_point_ne := by
    intro v v' hvv'
    induction v using Fin.lastCases with
    | last =>
      induction v' using Fin.lastCases with
      | last => exact absurd rfl hvv'
      | cast v' =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        intro h
        exact hap v' (by linear_combination -h)
    | cast v =>
      induction v' using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        exact hap v
      | cast v' =>
        simp only [Fin.lastCases_castSucc]
        exact D.pairwise_point_ne fun h => hvv' (by rw [h])
  z := Fin.lastCases z D.z
  R := Fin.lastCases R D.R
  int v := by
    induction v using Fin.lastCases with
    | last => simpa using hz
    | cast v => simpa using D.int v

private theorem sumBound_72 {A : ArithmeticGaussianGeometry} {k : ℕ} (D : BinaryForms.Data A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    radius (D.saturatedFiltration.fiber p) ≤ ∑ v, radius (D.z v) := by
  let D' : BinaryForms.Data A.M k :=
    { g := D.g, det := D.det, pairwise_point_ne := D.pairwise_point_ne, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => ResidueGeometry.ExpectSumCommExpectConstTheory.ceilNonpos }
  have hCardLeR : D'.sumR = 0 := by simp [BinaryForms.Data.sumR, D']
  have hm : totalRank (A.M.Sub Unit) = 1 := ResidueGeometry.subEqOne A
  have hctr : radius (D'.saturatedFiltration.fiber p).shiftByNegFirstMoment ≤ 0 := by
    have h := IsCoprimePadicValIntTheory.rBound_2 (D'.onePointInfty hp)
    rwa [hCardLeR, Nat.cast_zero] at h
  have spanUniv_33 : (D'.saturatedFiltration.fiber p).firstMoment = 0 := by
    rw [D'.sumIdentity_3 hp]
    simp [D', L2Filtration.valueEqZero_6]
  have hsq := L2Filtration.powIdentity_3 hm (D'.saturatedFiltration.fiber p)
  have h0 : radius (D'.saturatedFiltration.fiber p) = 0 := by
    have hc0 : radius (D'.saturatedFiltration.fiber p).shiftByNegFirstMoment = 0 := le_antisymm hctr (valueNonneg _)
    rw [hc0, spanUniv_33] at hsq
    have h2 : radius (D'.saturatedFiltration.fiber p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := BinaryForms.distBound_11 D D' rfl p hp
  calc radius (D.saturatedFiltration.fiber p) ≤ dist (D.saturatedFiltration.fiber p) (D'.saturatedFiltration.fiber p) + radius (D'.saturatedFiltration.fiber p) := ResidueGeometry.InjInjectivePadicValNatData.distBound_65 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, radius (D.z v) := rfl

private theorem topEqRes_2 {A : ArithmeticGaussianGeometry} {T : ℝ} {N : ℕ} [NeZero N] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [Fintype carrierInProof_14]
    (X : MixedSampleSpace → ZMod N) (T₀ : MixedSampleSpace → carrierInProof_13) (T₁ : MixedSampleSpace → carrierInProof_14) (hNormLeT : IsUniformLocal fun ω => (X ω, T₀ ω, T₁ ω))
    (hN : (N : ℝ) ≤ Real.exp T) (cardInProof_129 : (Fintype.card carrierInProof_13 : ℝ) ≤ Real.exp T)
    (cardInProof_131 : (Fintype.card carrierInProof_14 : ℝ) ≤ Real.exp T) (U : MixedSampleSpace → ℤ) (hU : IsDeterminedBy U T₁) (P : Nat.Primes) :
    ∃ evalFinrankIdentity : FamElimInrDepNilData, radius (evalFinrankIdentity.top A.toGaussianGeometry) ^ 2 ≤ 3 * T ∧
      A.reduceFiltration P (evalFinrankIdentity.top A.toGaussianGeometry) ⊞₂ A.reduceFiltration P (evalFinrankIdentity.existsCharZeroIsAlgClosed A.toGaussianGeometry) = 0 ∧
      ∀ u : ℤ, A.reduceFiltration P (entropyFiltration A.toGaussianGeometry T₁) ⊞₂
        A.reduceFiltration P (entropyFiltration A.toGaussianGeometry fun ω => (mvPolynomialPolynomial_2 X (fun ω => u * U ω) ω, T₀ ω)) = A.reduceFiltration P (evalFinrankIdentity.top A.toGaussianGeometry) := by
  classical
  obtain ⟨evalFinrankIdentity, topInProof_63, -⟩ := IsUniformLocal.rangeIdentity hNormLeT (AbsSubLeExpectEqSumDivCardTheory.indepGt hNormLeT.1)
  have hT0Impl : 0 ≤ T := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
    have h2 := h1.trans hN
    by_contra h'
    have := Real.exp_lt_exp.2 (lt_of_not_ge h')
    rw [Real.exp_zero] at this
    linarith only [h2, this]
  refine ⟨evalFinrankIdentity, ?_, ?_, ?_⟩
  · rw [FamElimInrDepNilData.Is.top topInProof_63, radius_sq_entropyFiltration_eq_entropy hNormLeT.1]
    refine (logBound_3 hNormLeT.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (ZMod N × carrierInProof_13 × carrierInProof_14)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [hT0Impl]
    · have hc : (Fintype.card (ZMod N × carrierInProof_13 × carrierInProof_14) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, ZMod.card]
        push_cast
        have e3Impl : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [e3Impl]
        have h0Impl : (0 : ℝ) ≤ (Fintype.card carrierInProof_13 : ℝ) := by positivity
        have h1Impl : (0 : ℝ) ≤ (Fintype.card carrierInProof_14 : ℝ) := by positivity
        have inlInr : (0 : ℝ) ≤ (N : ℝ) := by positivity
        exact mul_le_mul hN (mul_le_mul cardInProof_129 cardInProof_131 h1Impl (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (ZMod N × carrierInProof_13 × carrierInProof_14)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · have htop : A.reduceFiltration P (evalFinrankIdentity.top A.toGaussianGeometry) = evalFinrankIdentity.top (A.res P) := by
      rw [FamElimInrDepNilData.Is.top topInProof_63, FamElimInrDepNilData.Is.top topInProof_63, resIdentity_4 P hNormLeT.1]
    have hneg : A.reduceFiltration P (evalFinrankIdentity.existsCharZeroIsAlgClosed A.toGaussianGeometry) = evalFinrankIdentity.existsCharZeroIsAlgClosed (A.res P) := by
      unfold FamElimInrDepNilData.existsCharZeroIsAlgClosed negCoordinateFiltration
      rw [resIdentity_7]
      congr 1
      exact ArithmeticGaussianGeometry.resIdentity_8 A P (submoduleCondition _)
    rw [htop, hneg, RadialMetricAction.boxMidIdentityEq]
    exact LevelLift.topEqZero evalFinrankIdentity
  · intro u
    have hE : IsUniformLocal (pairVariables (fun ω => (X ω, T₀ ω)) T₁) := by
      have h := ExportDependsOnTheory.submoduleIndep hNormLeT (Equiv.prodAssoc (ZMod N) carrierInProof_13 carrierInProof_14).symm
      exact h
    obtain ⟨hE0, coefficientNormInProof, hind⟩ := indepIff.1 hE
    let f : carrierInProof_14 → ℤ := fun t => if h : ∃ ω, T₁ ω = t then U h.choose else 0
    have hf : ∀ ω, U ω = f (T₁ ω) := by
      intro ω
      have h : ∃ ω', T₁ ω' = T₁ ω := ⟨ω, rfl⟩
      simp only [f, h, dite_true]
      exact hU ω h.choose h.choose_spec.symm
    let e : carrierInProof_14 → (ZMod N × carrierInProof_13) ≃ (ZMod N × carrierInProof_13) := fun t =>
      (Equiv.addRight (((u * f t : ℤ)) : ZMod N)).prodCongr (Equiv.refl carrierInProof_13)
    obtain ⟨hYLePow, hBallMembership_6⟩ := Indep.mvPolynomialDvdAeval hE0 hind e
    have hY : (fun ω => (e (T₁ ω)) (X ω, T₀ ω)) = fun ω => (mvPolynomialPolynomial_2 X (fun ω => u * U ω) ω, T₀ ω) := by
      funext ω
      simp [e, mvPolynomialPolynomial_2, hf ω]
    rw [hY] at hYLePow hBallMembership_6
    rw [resIdentity_4 P coefficientNormInProof.1, resIdentity_4 P hYLePow.1, FamElimInrDepNilData.Is.top topInProof_63, resIdentity_4 P hNormLeT.1,
      ← (entropyFiltration_pair_and_orthogonal_of_indep (W := A.res P) hBallMembership_6.symm).1]
    apply leAntisymmSetoidBoundEq
    · intro ω ω' h
      simp only [pairVariables, Prod.mk.injEq] at h ⊢
      obtain ⟨hX, h0, h1⟩ := h
      refine ⟨h1, ?_, h0⟩
      simp only [mvPolynomialPolynomial_2, hf ω, hf ω', hX, h1]
    · intro ω ω' h
      simp only [pairVariables, Prod.mk.injEq] at h ⊢
      obtain ⟨h1, hX, h0⟩ := h
      refine ⟨?_, h0, h1⟩
      simp only [mvPolynomialPolynomial_2, hf ω, hf ω', h1] at hX
      exact add_right_cancel hX

variable (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {n : ℕ} {T matrixInProof_20 lo hi isLocalHomInProof_8 τ matrixInProof_981 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ℤ) (c : Fin k → ℤ) (D : BinaryForms.Data w.A.M k)

theorem lastCasesInProof (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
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
    (locInl : ∀ a, IsDeterminedBy (V (some (.inl a))) T₀) (hV₁ : ∀ b', IsDeterminedBy (V (some (.inr b'))) T₁)
    (P : Nat.Primes) (ul : ZMod P → ℤ) (hul : ∀ v, ((ul v : ℤ) : ZMod P) = v)
    (logInProof_173 : ∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ T ^ 2) (hNeInProof_13 : ∀ v w', c w' ≠ ul v)
    (hv' : ∀ v, ω.EvalGtNcardCondition ε fun P' => ∀ w', (c w' : ZMod P') ≠ (ul v : ZMod P'))
    (hInrGt_2 : ∀ v, eventProbability (fun ω => lieLeNorm (mvPolynomialPolynomial_2 X (fun ω => ul v * V (some (.inr j)) ω)) ω ≠
      lieLeNorm X ω + ul v * V (some (.inr j)) ω) ≤ matrixInProof_981)
    {θ : ℝ} (hθ : 0 < θ) (hOneLeExp : θ ≤ 1) (infinitePlaceInProof_41 : hi / lo ≤ ((P : ℕ) : ℝ) * (1 - θ))
    {q : ℕ} (hq : 2 * matrixInProof_105 matrixInProof_20 T ≤ q) (v : ZMod P) :
    ValuationLamCondition P D.saturatedFiltration v q ≤ (1 + 1 / θ) * (5 * (1 + hi / lo) * matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k) := by
  classical
  have hk1Impl : 1 ≤ k := le_trans (by norm_num) hk
  have hk0Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk1Impl
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hT0Impl : (0 : ℝ) ≤ T := by linarith only [hT]
  have hMatrixNonneg_2 : (0 : ℝ) ≤ matrixInProof_20 := by linarith only [hMatrixBound_4]
  have hLoNonneg_2 : (0 : ℝ) ≤ lo := by linarith only [hlo]
  have hHiNonneg : (0 : ℝ) ≤ hi := by linarith only [hlo, hlh]
  have hLeTransIdentity_2 : 0 ≤ e₁ := by
    have hSubMemPow : ε < 1 := by
      by_contra h'
      have h := not_lt.mp h'
      have hk2Impl : (0 : ℝ) ≤ k + 2 := by positivity
      linarith only [mul_le_mul_of_nonneg_left h hk2Impl, hε, hk0Impl]
    obtain ⟨P', hP', hQ⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists ω (hlab ⟨0, lt_of_lt_of_le (by norm_num) hk⟩) hSubMemPow
    obtain ⟨E, hE⟩ := submoduleZMod_7 P' hP'
    exact dist_nonneg.trans (hQ E hE)
  obtain ⟨hNormIdentity_7, hHcardHsupp, hznImpl, hNatDegreeEqNatDegreeComp, hneg⟩ := inrLeMatrix_2 w j b V c D hT hn hcard hb hMatrixBound_4 hMatrixBound_2 he₁ hMatrixLeR hsupp realInProof_4
    hint hk hMatrixBound (by linarith only [hlo]) hlh hhi hV submoduleZMod_7 hτ hLe_10 hCardBound_5 hc differentiableOnEqExp hInjectiveGt hg hR hfin hD hlab hε hΛ
  obtain ⟨y, -, hIsIntegralIdentity_2, distInProof_13, hynImpl, hLastIdentityHcard⟩ := lastIdentity_4 w j b V c D hT hn hcard hb hMatrixBound_4 hMatrixBound_2 he₁ hMatrixLeR hsupp realInProof_4
    hint hk hMatrixBound hlo hlh hhi hV submoduleZMod_7 hτ hLe_10 hCardBound_5 hc differentiableOnEqExp hInjectiveGt hg hR hfin hD hlab hε hΛ X T₀ T₁ hNormLeT hN cardInProof_129 cardInProof_131
    hEqInProof_39 locInl hV₁
  have hptImpl := fun v : ZMod P => matrixLeMatrixCard w j b V c D hT hn hcard hb hMatrixBound_4 hMatrixBound_2 he₁ hMatrixLeR hsupp realInProof_4
    hint hk hMatrixBound hlo hlh hhi hV submoduleZMod_7 hτ hLe_10 hCardBound_5 hc differentiableOnEqExp hInjectiveGt hg hR hfin hD hlab hε hΛ X T₀ T₁ hNormLeT hN cardInProof_129 cardInProof_131
    hEqInProof_39 locInl hV₁ (ul v) (logInProof_173 v) (hv' v) (hInrGt_2 v)
  choose x _ isIntegralInProof_186 hxd hxn lastCasesInProof_5 using hptImpl
  obtain ⟨evalFinrankIdentity, topInProof_63, hMulLeT_2, uniformPoints_4⟩ := topEqRes_2 (A := w.A) X T₀ T₁ hNormLeT hN cardInProof_129 cardInProof_131 (V (some (.inr j))) (hV₁ j) P
  have hMatrixEqBy_4 : 0 ≤ matrixCard_3 matrixInProof_20 T matrixInProof_981 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold matrixCard_3 binEntropyBound
    positivity
  have hErrBound : 100 * (k : ℝ) ^ 2 * (e₁ + 3) * matrixInProof_20 * T + 10 * matrixInProof_20 ^ 2 * T + 1 ≤
      matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold matrixCard_2
    linarith only [hMatrixEqBy_4]
  have hMulEqLeTrans_5 : (1 : ℝ) ≤ matrixInProof_20 * T := by nlinarith only [hMatrixBound_4, hT]
  have hkkImpl : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [hk0Impl]
  have hMatrixDistinct_5 : (toZeroMatrix (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by
    simp [toZeroMatrix, Matrix.det_fin_two_of]
  have hMatrixDistinct_9 : ∀ v, D.g v 0 0 * toZeroMatrix (OnePoint.infty : OnePoint ℚ) 0 1 ≠
      D.g v 0 1 * toZeroMatrix (OnePoint.infty : OnePoint ℚ) 0 0 := by
    intro v
    rw [hg v]
    simp [toZeroMatrix, zMod_9]
  have hRangeNotMem : ∀ v : ZMod P, (zMod_9 (ul v)).det ≠ 0 := by
    intro v
    simp [zMod_9, Matrix.det_fin_two_of]
  have hZModDistinct_6 : ∀ (v : ZMod P) w', D.g w' 0 0 * zMod_9 (ul v) 0 1 ≠ D.g w' 0 1 * zMod_9 (ul v) 0 0 := by
    intro v w'
    rw [hg w']
    have h1 : ((c w' : ℤ) : ℚ) ≠ ((ul v : ℤ) : ℚ) := by exact_mod_cast hNeInProof_13 v w'
    simp only [zMod_9, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, one_mul, mul_one]
    intro h
    exact h1 (by linarith only [h])
  let supportMonomialData_12 := supportMonomialData_7 D (toZeroMatrix OnePoint.infty) hMatrixDistinct_5 hMatrixDistinct_9 y (matrixInProof_105 matrixInProof_20 T) hIsIntegralIdentity_2
  let Dv : ZMod P → BinaryForms.Data w.A.M (k + 1) := fun v =>
    supportMonomialData_7 D (zMod_9 (ul v)) (hRangeNotMem v) (hZModDistinct_6 v) (x v) (matrixInProof_105 matrixInProof_20 T) (isIntegralInProof_186 v)
  have hgi : ∀ w' : Fin k, supportMonomialData_12.g w'.castSucc = D.g w' := fun w' => by simp [supportMonomialData_12, supportMonomialData_7]
  have hzi : ∀ w' : Fin k, supportMonomialData_12.z w'.castSucc = D.z w' := fun w' => by simp [supportMonomialData_12, supportMonomialData_7]
  have hCastSuccIdentity_2 : ∀ w' : Fin k, supportMonomialData_12.R w'.castSucc = D.R w' := fun w' => by simp [supportMonomialData_12, supportMonomialData_7]
  have hgvImpl : ∀ v (w' : Fin k), (Dv v).g w'.castSucc = D.g w' := fun v w' => by simp [Dv, supportMonomialData_7]
  have hzvImpl : ∀ v (w' : Fin k), (Dv v).z w'.castSucc = D.z w' := fun v w' => by simp [Dv, supportMonomialData_7]
  have hValueEqZero_16 : ∀ v (w' : Fin k), (Dv v).R w'.castSucc = D.R w' := fun v w' => by simp [Dv, supportMonomialData_7]
  have lastInProof_9 : supportMonomialData_12.g (Fin.last k) = toZeroMatrix OnePoint.infty := by simp [supportMonomialData_12, supportMonomialData_7]
  have lastInProof_7 : supportMonomialData_12.z (Fin.last k) = y := by simp [supportMonomialData_12, supportMonomialData_7]
  have lastInProof_8 : supportMonomialData_12.R (Fin.last k) = matrixInProof_105 matrixInProof_20 T := by simp [supportMonomialData_12, supportMonomialData_7]
  have hgl : ∀ v, (Dv v).g (Fin.last k) = zMod_9 (ul v) := fun v => by simp [Dv, supportMonomialData_7]
  have hzlImpl : ∀ v, (Dv v).z (Fin.last k) = x v := fun v => by simp [Dv, supportMonomialData_7]
  have lastInProof_6 : ∀ v, (Dv v).R (Fin.last k) = matrixInProof_105 matrixInProof_20 T := fun v => by simp [Dv, supportMonomialData_7]
  have hToNNRealEqCoeToNNReal_10 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hHiNonneg
  have hToNNRealEqCoeToNNReal_11 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hLoNonneg_2
  have hScIdentity_5 : (0 : ℝ≥0) < lo.toNNReal := Real.toNNReal_pos.mpr (by linarith only [hlo])
  have hToNNRealEqToNNRealLeToNNReal : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hToNNRealEqBy : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ ((P : ℕ) : ℝ) * (1 - θ) := by
    rw [hToNNRealEqCoeToNNReal_10, hToNNRealEqCoeToNNReal_11]; exact infinitePlaceInProof_41
  have hsq := Real.sq_sqrt hNormIdentity_7
  have hs0 := Real.sqrt_nonneg (rangeIoi_9 n b)
  have hMatrixIdentity_39 : 0 ≤ (k : ℝ) ^ 2 * matrixInProof_20 * T := by positivity
  have hz2 : ∀ w', radius (D.z w') ^ 2 ≤ rangeIoi_9 n b + 3 * matrixInProof_20 * T * e₁ := by
    intro w'
    have h2 : radius (D.z w') ^ 2 ≤ (√(rangeIoi_9 n b) + e₁) ^ 2 := pow_le_pow_left₀ (valueNonneg _) (hznImpl w') 2
    have h3 := mul_le_mul_of_nonneg_right hHcardHsupp hLeTransIdentity_2
    have h4 := mul_le_mul_of_nonneg_right he₁ hLeTransIdentity_2
    have h5 : matrixInProof_20 * e₁ * 1 ≤ matrixInProof_20 * e₁ * T :=
      mul_le_mul_of_nonneg_left (by linarith only [hT]) (mul_nonneg hMatrixNonneg_2 hLeTransIdentity_2)
    nlinarith only [h2, hsq, h3, h4, h5]
  have hzzImpl : ∀ w', (k : ℝ) ^ 2 * radius (D.z w') ^ 2 ≤ (k : ℝ) ^ 2 * rangeIoi_9 n b +
      matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    intro w'
    have h1 := mul_le_mul_of_nonneg_left (hz2 w') (sq_nonneg (k : ℝ))
    have h2 : 3 * (k : ℝ) ^ 2 * matrixInProof_20 * T * e₁ ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * matrixInProof_20 * T := by
      nlinarith only [hMatrixIdentity_39, hLeTransIdentity_2]
    nlinarith only [h1, h2, hErrBound, hMatrixNonneg_2, hT0Impl]
  have hUnfoldIdentity_2 : 0 ≤ matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * matrixInProof_20 * T := by
      have : 0 ≤ e₁ + 3 := by linarith only [hLeTransIdentity_2]
      positivity
    nlinarith only [this, hErrBound, hMatrixNonneg_2, hT0Impl]
  have hSLeUniv : radius (D.saturatedFiltration.fiber (0, 1)) ≤ k * (matrixInProof_20 * T + e₁) := by
    refine (sumBound_72 D (by simp)).trans ?_
    calc ∑ w', radius (D.z w') ≤ ∑ matrixInProof_993 : Fin k, (matrixInProof_20 * T + e₁) :=
          Finset.sum_le_sum fun w' _ => (hznImpl w').trans (by linarith only [hHcardHsupp])
      _ = k * (matrixInProof_20 * T + e₁) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hδ : 3 * radius (D.saturatedFiltration.fiber (0, 1)) ≤ matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    have h1 : 3 * ((k : ℝ) * (matrixInProof_20 * T)) ≤ 300 * ((k : ℝ) ^ 2 * matrixInProof_20 * T) := by
      nlinarith only [mul_le_mul_of_nonneg_right hkkImpl (by positivity : (0 : ℝ) ≤ matrixInProof_20 * T), hMatrixIdentity_39]
    have h2 : 3 * ((k : ℝ) * e₁) ≤ 100 * ((k : ℝ) ^ 2 * matrixInProof_20 * T) * e₁ := by
      have h3 : (k : ℝ) * e₁ ≤ (k : ℝ) ^ 2 * e₁ := mul_le_mul_of_nonneg_right hkkImpl hLeTransIdentity_2
      have h4 : (k : ℝ) ^ 2 * e₁ ≤ (k : ℝ) ^ 2 * (matrixInProof_20 * T) * e₁ := by
        have h5 : 0 ≤ (k : ℝ) ^ 2 * e₁ := by positivity
        nlinarith only [h5, hMulEqLeTrans_5]
      nlinarith only [h3, h4, hLeTransIdentity_2, hMatrixIdentity_39]
    have h6Impl : 100 * ((k : ℝ) ^ 2 * matrixInProof_20 * T) * e₁ + 300 * ((k : ℝ) ^ 2 * matrixInProof_20 * T) =
        100 * (k : ℝ) ^ 2 * (e₁ + 3) * matrixInProof_20 * T := by ring
    nlinarith only [hSLeUniv, h1, h2, h6Impl, hErrBound, hMatrixNonneg_2, hT0Impl]
  have permInProof_12 := hNatDegreeEqNatDegreeComp
  have hLogEqBy_8 := hLastIdentityHcard supportMonomialData_12 hgi hzi hCastSuccIdentity_2 lastInProof_9 lastInProof_7 lastInProof_8
  rw [← hToNNRealEqCoeToNNReal_10] at hLogEqBy_8
  have hvv : ∀ v, 2 * k * (lo.toNNReal : ℝ) * (rangeIoi_2 n (b none) +
      rangeIoi_3 n (fun a : σ₀ => b (some (.inl a)))) - matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      radius ((Dv v).saturatedFiltration.fiber (0, 1)) ^ 2 - radius (D.saturatedFiltration.fiber (0, 1)) ^ 2 := by
    intro v
    rw [hToNNRealEqCoeToNNReal_11]
    exact lastCasesInProof_5 v (Dv v) (hgvImpl v) (hzvImpl v) (hValueEqZero_16 v) (hgl v) (hzlImpl v) (lastInProof_6 v)
  have hbbImpl : -(k * (hi.toNNReal : ℝ) * (rangeIoi_3 n (fun b' : σ₁ => b (some (.inr b'))) +
      (rangeIoi_2 n (b none) + rangeIoi_3 n (fun a : σ₀ => b (some (.inl a)))))) -
      matrixCard_2 matrixInProof_20 T matrixInProof_981 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      (hi.toNNReal : ℝ) * ∑ w', conePairing (D.z w') (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
    rw [hToNNRealEqCoeToNNReal_10]
    set M := rangeIoi_3 n (fun b' : σ₁ => b (some (.inr b'))) +
      (rangeIoi_2 n (b none) + rangeIoi_3 n (fun a : σ₀ => b (some (.inl a))))
    have hsum : (k : ℝ) * (-M - 10 * (e₁ + 3) * T) ≤ ∑ w', conePairing (D.z w') (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
      calc (k : ℝ) * (-M - 10 * (e₁ + 3) * T) = ∑ matrixInProof_993 : Fin k, (-M - 10 * (e₁ + 3) * T) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun w' _ => hneg evalFinrankIdentity topInProof_63 w'
    have h1 := mul_le_mul_of_nonneg_left hsum hHiNonneg
    have h2 : hi * ((k : ℝ) * (10 * (e₁ + 3) * T)) ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * matrixInProof_20 * T := by
      have hExpIdentity_2 : 0 ≤ (e₁ + 3) * T := by
        have : 0 ≤ e₁ + 3 := by linarith only [hLeTransIdentity_2]
        positivity
      have h3 : hi * (k : ℝ) ≤ matrixInProof_20 * (k : ℝ) ^ 2 :=
        mul_le_mul hhi hkkImpl (by positivity) hMatrixNonneg_2
      have hpos : 0 ≤ matrixInProof_20 * (k : ℝ) ^ 2 * ((e₁ + 3) * T) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right h3 hExpIdentity_2, hpos]
    nlinarith only [h1, h2, hErrBound, hMatrixNonneg_2, hT0Impl]
  have key := errBound_2 (A := w.A) P hk1Impl D supportMonomialData_12 Dv hgi hzi hCastSuccIdentity_2 hgvImpl hzvImpl hValueEqZero_16 hScIdentity_5 hToNNRealEqToNNRealLeToNNReal hθ hOneLeExp hToNNRealEqBy
    (fun v => entropyFiltration w.A.toGaussianGeometry fun ω => (mvPolynomialPolynomial_2 X (fun ω => ul v * V (some (.inr j)) ω) ω, T₀ ω))
    ul hul hMulLeT_2 (fun v => uniformPoints_4 (ul v)) hq x hIsIntegralIdentity_2 isIntegralInProof_186 lastInProof_9 lastInProof_7 lastInProof_8 hgl hzlImpl lastInProof_6 distInProof_13 hxd hUnfoldIdentity_2 hzzImpl permInProof_12 hLogEqBy_8
    hvv hbbImpl hynImpl hxn hδ v
  rw [hToNNRealEqCoeToNNReal_10, hToNNRealEqCoeToNNReal_11] at key
  exact key

end ZeroFreeHalfPlane
