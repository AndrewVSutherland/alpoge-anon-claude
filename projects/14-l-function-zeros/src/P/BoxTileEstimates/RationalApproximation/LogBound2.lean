module
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.BoxTileEstimates.RationalApproximation.HgLoc
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.DistBound
public import P.ResidueConePoints.PrimewiseSpans.SubmoduleZMod
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.PointHyperplaneModels.ModelAxioms.Isomorphic
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.DistIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.SetoidSizeCarrier
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction IsCompleteCAT0 ArtinLSeries.FullImpl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem zModGtSpan {K : Type} [Field K] {W : GaussianGeometry K} {m : ℕ} [NeZero m] (θ : ℝ≥0)
    {yp : (MixedSampleSpace → σ → ZMod m) → W.M.F} (hy : Eqv yp) :
    Eqv fun E : MixedSampleSpace → σ → ZMod m => boxSum Finset.univ (fun α => θ • entropyFiltration W fun o => E o α) ⊞₂ yp E := by
  intro g E hE
  simp only
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivNatAbsEq_2, ← GaussianGeometry.arithmeticActionLeftMulMatrix, ← GaussianGeometry.arithmeticActionLeftMulMatrix, spanIdentity_2,
    hy g E hE]
  congr 1
  refine spanIdentity fun α _ => ?_
  rw [smul_comm, locIdentity g (Loc.rootSharpMordellConjecture hE.1 fun o o' h => by rw [h])]
  rfl

private theorem matrixEqZero_139 {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {Γ Δ : Type} {Z : MixedSampleSpace → Γ}
    {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {N u : W.M.F} (hN : IsPolarToInvariants N) (hEvalEqNorm : IsFixedByStabilizer Z N) (hu : IsFixedByStabilizer Z' u) : conePairing N u = 0 := by
  have e := IndepIsDenseTheory.matrixIdentity_51 h hN hEvalEqNorm (MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z') hu
  rwa [boxEqTop, matrixEqZero_2] at e

private theorem submoduleMatrixMatrixEq {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {Γ Δ : Type} {Z : MixedSampleSpace → Γ}
    {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {N a M y : W.M.F} (hN : IsPolarToInvariants N) (hEvalEqNorm : IsFixedByStabilizer Z N) (ha : IsFixedByStabilizer Z' a)
    (hM : IsFixedByStabilizer Z' M) (hy : IsFixedByStabilizer Z' y) : a ⊞₂ ((M ⊞₂ N) ⊞₂ y) = N ⊞₂ (a ⊞₂ (M ⊞₂ y)) := by
  have hz : IsFixedByStabilizer Z' (M ⊞₂ y) := ENNRealIsDenseTheory.submoduleMatrixGt hM hy
  have s1 : (M ⊞₂ N) ⊞₂ y = N ⊞₂ (M ⊞₂ y) := by
    have c1 : conePairing y (N ⊞₂ M) ≤ conePairing y N + conePairing y M := by
      rw [matrixIdentity y (N ⊞₂ M), IndepIsDenseTheory.matrixIdentity_51 h hN hEvalEqNorm hM hy, matrixIdentity y N,
        matrixEqZero_139 h hN hEvalEqNorm hy, matrixIdentity M y]
      linarith
    have c2 : conePairing N (y ⊞₂ M) ≤ conePairing N y + conePairing N M := by
      rw [matrixEqZero_139 h hN hEvalEqNorm (ENNRealIsDenseTheory.submoduleMatrixGt hy hM), matrixEqZero_139 h hN hEvalEqNorm hy,
        matrixEqZero_139 h hN hEvalEqNorm hM]
      norm_num
    calc (M ⊞₂ N) ⊞₂ y = y ⊞₂ (N ⊞₂ M) := by rw [boxMidIdentityEq, boxMidIdentityEq M N]
      _ = N ⊞₂ (y ⊞₂ M) := Top.expandEq c1     c2
      _ = N ⊞₂ (M ⊞₂ y) := by rw [boxMidIdentityEq y M]
  rw [s1]
  have c1 : conePairing a (N ⊞₂ (M ⊞₂ y)) ≤ conePairing a N + conePairing a (M ⊞₂ y) := by
    rw [matrixIdentity a (N ⊞₂ _), IndepIsDenseTheory.matrixIdentity_51 h hN hEvalEqNorm hz ha, matrixIdentity a N,
      matrixEqZero_139 h hN hEvalEqNorm ha, matrixIdentity (M ⊞₂ y) a]
    linarith
  have c2 : conePairing N (a ⊞₂ (M ⊞₂ y)) ≤ conePairing N a + conePairing N (M ⊞₂ y) := by
    rw [matrixEqZero_139 h hN hEvalEqNorm (ENNRealIsDenseTheory.submoduleMatrixGt ha hz), matrixEqZero_139 h hN hEvalEqNorm ha, matrixEqZero_139 h hN hEvalEqNorm hz]
    norm_num
  exact Top.expandEq c1 c2

private theorem distIdentity_173 {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense] {Γ Δ : Type} {Z : MixedSampleSpace → Γ}
    {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {N u v : W.M.F} (hN : IsPolarToInvariants N) (hEvalEqNorm : IsFixedByStabilizer Z N) (hu : IsFixedByStabilizer Z' u)
    (hvImpl : IsFixedByStabilizer Z' v) : dist (N ⊞₂ u) (N ⊞₂ v) = dist u v := by
  rw [boxMidIdentityEq N u, boxMidIdentityEq N v]
  refine distIdentity_54 ?_
  rw [matrixEqZero_139 h hN hEvalEqNorm (ENNRealIsDenseTheory.submoduleMatrixGt hu hvImpl), matrixEqZero_139 h hN hEvalEqNorm hu, matrixEqZero_139 h hN hEvalEqNorm hvImpl]
  norm_num

private theorem yIdentityGt {K : Type} [Field K] (W : GaussianGeometry K) {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {Z : MixedSampleSpace → ∀ α, Γ α} (hZImpl : IsUniformLocal Z) (θ : ℝ≥0) :
    normLeBoundedContinuousFunction W (fun α o => Z o α) (fun _ => θ) = θ • entropyFiltration W Z := by
  have hI := (iffCardSubmoduleIndep (E := fun α o => Z o α)).1 hZImpl
  have e1 : (fun _ : σ => θ) = θ • (1 : σ → ℝ≥0) := by funext; simp
  rw [e1, spanIdentitySmulApplyEq, yIdentity W hI.2 fun α => (hI.1 α).1]

theorem distIdentity_110 {K : Type} [Field K] {W : GaussianGeometry K} (hADistinct_4 : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (c : Core W)
    {m : ℕ} [NeZero m] {ContainsSpecialLinearCharZero SubmonoidSubmoduleCondition : MixedSampleSpace → σ → ZMod m} {T : MixedSampleSpace → ∀ α, Fin (q α / m)}
    (hE : IsUniformLocal (fun o => (ContainsSpecialLinearCharZero o, SubmonoidSubmoduleCondition o))) (hIndepGt_2 : Indep (fun o => (ContainsSpecialLinearCharZero o, SubmonoidSubmoduleCondition o)) T) (funUniqueInProof : IsUniformLocal (pairVariables SubmonoidSubmoduleCondition T))
    {x y : (MixedSampleSpace → σ → ZMod m) → c.W'.M.F} (hx : Eqv x) (hy : Eqv y) (θ : ℝ≥0) :
    dist (x (fun o => ContainsSpecialLinearCharZero o + SubmonoidSubmoduleCondition o) ⊞₂ (boxSum Finset.univ (fun α => θ • entropyFiltration c.W' fun o => SubmonoidSubmoduleCondition o α) ⊞₂ y SubmonoidSubmoduleCondition))
        (x ContainsSpecialLinearCharZero ⊞₂ (boxSum Finset.univ (fun α => θ • entropyFiltration c.W' fun o => SubmonoidSubmoduleCondition o α) ⊞₂ y SubmonoidSubmoduleCondition)) =
      dist (c.evalEqZero_2 (x (fun o => ContainsSpecialLinearCharZero o + SubmonoidSubmoduleCondition o)) ⊞₂
          (normLeBoundedContinuousFunction W (fun α => pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α)) (fun _ => θ) ⊞₂ c.evalEqZero_2 (y SubmonoidSubmoduleCondition)))
        (c.evalEqZero_2 (x ContainsSpecialLinearCharZero) ⊞₂ (normLeBoundedContinuousFunction W (fun α => pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α)) (fun _ => θ) ⊞₂ c.evalEqZero_2 (y SubmonoidSubmoduleCondition))) := by
  classical
  obtain ⟨hIndepIff_81, hCore_4, -⟩ := indepIff.1 hE
  obtain ⟨-, hTuImpl, hNormLeT⟩ := indepIff.1 funUniqueInProof
  set Z' : MixedSampleSpace → (σ → ZMod m) × (σ → ZMod m) := fun o => (ContainsSpecialLinearCharZero o, SubmonoidSubmoduleCondition o) with hZ'
  have hind : Indep T Z' := hIndepGt_2.symm
  let e : (σ → ZMod m) × (∀ α, Fin (q α / m)) ≃ ∀ α, ZMod m × Fin (q α / m) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : IsUniformLocal fun ω α => pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α) ω := ExportDependsOnTheory.submoduleIndep funUniqueInProof e
  have qParamInProof_5 := (iffCardSubmoduleIndep (E := fun α => pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α))).1 hP
  have hM : boxSum Finset.univ (fun α => θ • entropyFiltration c.W' fun o => SubmonoidSubmoduleCondition o α) = θ • entropyFiltration c.W' SubmonoidSubmoduleCondition :=
    yIdentityGt c.W' hCore_4 θ
  have pairInProof_27 : normLeBoundedContinuousFunction c.W' (fun α => pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α)) (fun _ => θ) =
      θ • entropyFiltration c.W' SubmonoidSubmoduleCondition ⊞₂ θ • entropyFiltration c.W' T := by
    have e1 : (fun _ : σ => θ) = θ • (1 : σ → ℝ≥0) := by funext; simp
    rw [e1, spanIdentitySmulApplyEq, yIdentity c.W' qParamInProof_5.2 fun α => (qParamInProof_5.1 α).1]
    have e2 : entropyFiltration c.W' (fun ω α => pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α) ω) = entropyFiltration c.W' (pairVariables SubmonoidSubmoduleCondition T) :=
      leAntisymmSetoidBoundEq (dependsOnGt (pairVariables SubmonoidSubmoduleCondition T) fun p α => (p.1 α, p.2 α))
        (dependsOnGt (fun ω α => pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α) ω) fun f => (fun α => (f α).1, fun α => (f α).2))
    rw [e2, (entropyFiltration_pair_and_orthogonal_of_indep hNormLeT).1, boxIdentity]
  have hCardIdentity_79 : IsPolarToInvariants (θ • entropyFiltration c.W' T) := IsPolarToInvariants.smul (matrixCondition hTuImpl.1) θ
  have hEvalEqNorm : IsFixedByStabilizer T (θ • entropyFiltration c.W' T) := ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 hTuImpl.1) θ
  have hMf : IsFixedByStabilizer Z' (θ • entropyFiltration c.W' SubmonoidSubmoduleCondition) :=
    IsFixedByStabilizer.mono (ENNRealIsDenseTheory.submoduleMatrix_7 (submoduleMatrix_3 hCore_4.1) θ) (dependsOnGt Z' Prod.snd)
  have hyf : IsFixedByStabilizer Z' (y SubmonoidSubmoduleCondition) := IsFixedByStabilizer.mono (Eqv.aevalEqU hy hCore_4) (dependsOnGt Z' Prod.snd)
  have hx0 : IsFixedByStabilizer Z' (x ContainsSpecialLinearCharZero) := IsFixedByStabilizer.mono (Eqv.aevalEqU hx hIndepIff_81) (dependsOnGt Z' Prod.fst)
  have hx1 : IsFixedByStabilizer Z' (x fun o => ContainsSpecialLinearCharZero o + SubmonoidSubmoduleCondition o) :=
    IsFixedByStabilizer.mono (Eqv.aevalEqU hx (PiSplitAtProdAssocTheory.addGt_2 hE)) (dependsOnGt Z' fun p => p.1 + p.2)
  have hLP : ∀ α, Loc (pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α)) := fun α => (qParamInProof_5.1 α).1
  rw [← unfoldSpanIdentityEq W c hLP, ← c.coneIdentityMatrixEq, ← c.coneIdentityMatrixEq, ← c.coneIdentityMatrixEq, c.isometryInProof.dist_eq, pairInProof_27, hM,
    submoduleMatrixMatrixEq hind hCardIdentity_79 hEvalEqNorm hx1 hMf hyf, submoduleMatrixMatrixEq hind hCardIdentity_79 hEvalEqNorm hx0 hMf hyf,
    distIdentity_173 hind hCardIdentity_79 hEvalEqNorm (ENNRealIsDenseTheory.submoduleMatrixGt hx1 (ENNRealIsDenseTheory.submoduleMatrixGt hMf hyf))
      (ENNRealIsDenseTheory.submoduleMatrixGt hx0 (ENNRealIsDenseTheory.submoduleMatrixGt hMf hyf))]

theorem distLeLog_13 {K : Type} [Field K] (W : GaussianGeometry K) (hADistinct_4 : ∃ a : K, a ≠ 0 ∧ a ≠ 1) {m : ℕ} [NeZero m]
    {X : MixedSampleSpace → ∀ α, ZMod (q α)} {SubmonoidSubmoduleCondition : MixedSampleSpace → σ → ZMod m} {T : MixedSampleSpace → ∀ α, Fin (q α / m)} (hX : IsUniformLocal X)
    (funUniqueInProof : IsUniformLocal (pairVariables SubmonoidSubmoduleCondition T))
    (hGt_60 : MutuallyIndependent (fun α => pairVariables (fun o => X o α) (pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α))))
    (hc : ∀ α, eventProbability (fun o => lieLeNorm (fun o => X o α) o ≠ lieLeNorm (fun o => SubmonoidSubmoduleCondition o α) o + (m : ℤ) * ((T o α : ℕ) : ℤ)) ≤
      (m : ℝ) / q α) (hmqImpl : ∀ α, m ≤ q α) (θ : ℝ≥0) :
    dist (normLeBoundedContinuousFunction W (fun α o => X o α) (fun _ => θ)) (normLeBoundedContinuousFunction W (fun α => pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α)) (fun _ => θ)) ≤
      θ * ∑ α, 2 * toFunToLex ((m : ℝ) / q α) (Real.log (q α)) := by
  classical
  have hHyx_2 : ∀ α, IsUniformLocal fun o => X o α := ((iffCardSubmoduleIndep (E := fun α o => X o α)).1 hX).1
  let e : (σ → ZMod m) × (∀ α, Fin (q α / m)) ≃ ∀ α, ZMod m × Fin (q α / m) :=
    { toFun := fun p α => (p.1 α, p.2 α)
      invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : IsUniformLocal fun ω α => pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α) ω := ExportDependsOnTheory.submoduleIndep funUniqueInProof e
  have hPα := ((iffCardSubmoduleIndep (E := fun α => pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α))).1 hP).1
  have hd : ∀ α, dist (entropyFiltration W fun o => X o α) (entropyFiltration W (pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α))) ≤
      2 * toFunToLex ((m : ℝ) / q α) (Real.log (q α)) := by
    intro α
    have hZ1 : IsUniformLocal (fun o (_ : Unit) => X o α) :=
      ExportDependsOnTheory.submoduleIndep (hHyx_2 α) (Equiv.funUnique Unit (ZMod (q α))).symm
    have hAevalEqDerivation : IsUniformLocal (pairVariables (fun o (_ : Unit) => SubmonoidSubmoduleCondition o α) (fun o (_ : Unit) => T o α)) :=
      ExportDependsOnTheory.submoduleIndep (hPα α)
        ((Equiv.funUnique Unit (ZMod m)).symm.prodCongr (Equiv.funUnique Unit (Fin (q α / m))).symm)
    have h1 : ∑ _a : Unit, (m : ℝ) / q α ≤ 1 := by
      rw [Finset.univ_unique, Finset.sum_singleton]
      exact div_le_one_of_le₀ (by exact_mod_cast hmqImpl α) (by positivity)
    have h := ZeroFreeHalfPlane.ArithmeticCondition.distLog (σ := Unit) (q := fun _ => q α) W hZ1 (m := m) hAevalEqDerivation (fun _ => hc α) h1
    have e1 : entropyFiltration W (fun o (_ : Unit) => X o α) = entropyFiltration W fun o => X o α :=
      leAntisymmSetoidBoundEq (dependsOnGt (fun o => X o α) fun a (_ : Unit) => a) (dependsOnGt (fun o (_ : Unit) => X o α) fun f => f ())
    have e2 : entropyFiltration W (pairVariables (fun o (_ : Unit) => SubmonoidSubmoduleCondition o α) (fun o (_ : Unit) => T o α)) =
        entropyFiltration W (pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α)) :=
      leAntisymmSetoidBoundEq (dependsOnGt (pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α)) fun p => (fun _ : Unit => p.1, fun _ : Unit => p.2))
        (dependsOnGt (pairVariables (fun o (_ : Unit) => SubmonoidSubmoduleCondition o α) (fun o (_ : Unit) => T o α)) fun p => (p.1 (), p.2 ()))
    rw [e1, e2] at h
    simpa [Finset.univ_unique, Fintype.card_fun, ZMod.card] using h
  calc dist (normLeBoundedContinuousFunction W (fun α o => X o α) (fun _ => θ)) (normLeBoundedContinuousFunction W (fun α => pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α)) (fun _ => θ))
      ≤ ∑ α, dist (θ • entropyFiltration W fun o => X o α) (θ • entropyFiltration W (pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α))) := distBound_7 _ _ _
    _ = ∑ α, (θ : ℝ) * dist (entropyFiltration W fun o => X o α) (entropyFiltration W (pairVariables (fun o => SubmonoidSubmoduleCondition o α) (fun o => T o α))) :=
        Finset.sum_congr rfl fun α _ => dist_smul_eq_mul _ _ _
    _ ≤ ∑ α, (θ : ℝ) * (2 * toFunToLex ((m : ℝ) / q α) (Real.log (q α))) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hd α) θ.2
    _ = θ * ∑ α, 2 * toFunToLex ((m : ℝ) / q α) (Real.log (q α)) := by rw [Finset.mul_sum]

theorem logBound_380 {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {m : ℕ}
    (cardInProof_127 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hm : ∀ α, (m : ℝ) / q α ≤ sc.τ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    θ * ∑ α, 2 * toFunToLex ((m : ℝ) / q α) (Real.log (q α)) ≤ 1 / sc.T := by
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  set u := 1 / sc.T with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hTBound_2
  have hTuImpl : sc.T = 1 / u := by rw [hu, one_div_one_div]
  have he : sc.e ≤ u ^ 20 := by
    have h := hT.2.2
    have e : sc.T ^ (-20 : ℝ) = u ^ 20 := by
      rw [Real.rpow_neg hT0Impl.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hu, div_pow,
        one_pow, one_div]
    linarith
  have hτ : sc.τ ≤ u ^ 84 := by
    have h2 : sc.e / sc.T ≤ u ^ 21 := by
      rw [div_eq_mul_one_div, ← hu, pow_succ]
      exact mul_le_mul_of_nonneg_right he hu0.le
    have h3 : (sc.e / sc.T) ^ 4 ≤ (u ^ 21) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.valuePos.le hT0Impl.le) h2 4
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.hPowBound_2
      _ ≤ (u ^ 21) ^ 4 := h3
      _ = u ^ 84 := by ring
  have coefficientNormInProof : sc.T ^ (1 / 1000 : ℝ) ≤ 1 / u := by
    rw [← hTuImpl]
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hk : ∀ α, toFunToLex ((m : ℝ) / q α) (Real.log (q α)) ≤ u ^ 31 := by
    intro α
    have ht0Impl : 0 ≤ (m : ℝ) / q α := by positivity
    have ht : (m : ℝ) / q α ≤ u ^ 84 := (hm α).trans hτ
    have hq1Impl : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    have listHeightLog : 0 ≤ Real.log (q α) := Real.log_nonneg hq1Impl
    have hh : Real.log (q α) ≤ 1 / u := (hlq α).trans coefficientNormInProof
    have ltTransPolynomialIdentityLt : ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) ≤ u ^ 63 := by
      calc ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) ≤ (u ^ 84) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow ht0Impl ht (by norm_num)
        _ = u ^ 63 := by
          rw [← Real.rpow_natCast u 84, ← Real.rpow_mul hu0.le,
            show ((84 : ℕ) : ℝ) * (3 / 4) = ((63 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hprodImpl : (m : ℝ) / q α * Real.log (q α) ≤ u ^ 84 * (1 / u) := mul_le_mul ht hh listHeightLog (by positivity)
    have hPowEqFieldSimp_6 : u ^ 84 * (1 / u) = u ^ 83 := by field_simp
    have hLogIdentity_84 : u ^ 83 ≤ u ^ 63 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have h4 : 4 * u ^ 63 ≤ u ^ 62 := by
      have e : u ^ 63 = u * u ^ 62 := by ring
      rw [e]
      nlinarith [pow_pos hu0 62]
    have hinImpl : 3 * ((m : ℝ) / q α) ^ ((3 : ℝ) / 4) + (m : ℝ) / q α * Real.log (q α) ≤ (u ^ 31) ^ 2 := by
      have e : (u ^ 31) ^ 2 = u ^ 62 := by ring
      rw [e]
      linarith
    unfold toFunToLex
    calc Real.sqrt _ ≤ Real.sqrt ((u ^ 31) ^ 2) := Real.sqrt_le_sqrt hinImpl
      _ = u ^ 31 := Real.sqrt_sq (by positivity)
  have hsum : ∑ α, 2 * toFunToLex ((m : ℝ) / q α) (Real.log (q α)) ≤ (Fintype.card σ : ℝ) * (2 * u ^ 31) := by
    calc ∑ α, 2 * toFunToLex ((m : ℝ) / q α) (Real.log (q α)) ≤ ∑ _α : σ, 2 * u ^ 31 :=
          Finset.sum_le_sum fun α _ => by linarith [hk α]
      _ = (Fintype.card σ : ℝ) * (2 * u ^ 31) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card σ : ℝ) ≤ 1 / u := cardInProof_127.trans coefficientNormInProof
  have hIcoMembership : (θ : ℝ) ≤ 1 / u := hθ.trans coefficientNormInProof
  have hs0 : 0 ≤ ∑ α, 2 * toFunToLex ((m : ℝ) / q α) (Real.log (q α)) :=
    Finset.sum_nonneg fun α _ => by unfold toFunToLex; positivity
  have pointsInProof_14 : u ^ 28 ≤ u := by
    calc u ^ 28 ≤ u ^ 1 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
      _ = u := pow_one u
  calc (θ : ℝ) * ∑ α, 2 * toFunToLex ((m : ℝ) / q α) (Real.log (q α))
      ≤ (1 / u) * ((1 / u) * (2 * u ^ 31)) :=
        mul_le_mul hIcoMembership (hsum.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) hs0 (by positivity)
    _ = 2 * u ^ 29 := by field_simp
    _ ≤ u := by
        have e : 2 * u ^ 29 = u * (2 * u ^ 28) := by ring
        rw [e]
        nlinarith

end ArtinLSeries.SetoidSizeCarrier
