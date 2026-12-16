module
public import P.GaloisPrimeEstimates.ScaleParameters.Quantitative
public import P.GaloisReductionEstimates.EquivariantFamilies.XBound2
public import P.GaloisReductionEstimates.EquivariantFamilies.DistLeLog
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod
public import P.BoxTileEstimates.TiledBoxFamilies.DistIdentity

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry SubLeftInjLtOfLtOfEqTheory

variable {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → DepTauCardDepData g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AtTopMeasureCondition sc (q α) (S α).of_applyInProof} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

private theorem mBound_38 {C : MixedSampleSpace → ℕ} (h : Loc C) : ∃ M : ℕ, ∀ ω, C ω ≤ M := by
  obtain ⟨M, hM⟩ := h.finiteDimensionalFieldRange.bddAbove
  exact ⟨M, fun ω => hM ⟨ω, rfl⟩⟩

private theorem unfoldSqrtLeSqrtLe_2 {τ τ' L L' : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ τ') (h' : τ' ≤ 1 / 2) (hL : 0 ≤ L)
    (hlength : L ≤ L') : binEntropyBound τ L ≤ binEntropyBound τ' L' := by
  unfold binEntropyBound
  apply Real.sqrt_le_sqrt
  have h1 : Real.binEntropy τ ≤ Real.binEntropy τ' :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ h
  nlinarith [mul_le_mul h hlength hL (by linarith)]

private theorem logLeFinrank_14 {T P D q Ω h : ℝ} (hT : 100 ≤ T) (hP : 1 ≤ P) (hPdimT : P ≤ T) (hh : 1 ≤ h)
    (hq : 0 < q) (mvPowerSeriesPderiv : T ^ 41 ≤ Ω) (hPowLeD : Ω * T ^ 41 ≤ D) (hD : P * h * D * T ^ 41 ≤ q) :
    10 * (P * D / q + Ω / D + P / Ω) ≤ 30 * (T ^ 40)⁻¹ := by
  have hT0Impl : 0 < T := by linarith
  have hOrderBound : 0 < T ^ 40 := pow_pos hT0Impl 40
  have idealInProof_67 : T ^ 41 = T * T ^ 40 := by ring
  have hValuePos_34 : 0 < Ω := lt_of_lt_of_le (pow_pos hT0Impl 41) mvPowerSeriesPderiv
  have hD0 : 0 < D := by nlinarith [pow_pos hT0Impl 41]
  have e1 : P * D / q ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hq, inv_mul_eq_div, le_div_iff₀ hOrderBound]
    have : P * D * T ^ 40 ≤ P * h * D * T ^ 41 := by
      rw [idealInProof_67]
      have hdInProof : 0 ≤ P * D * T ^ 40 := by positivity
      nlinarith [mul_le_mul hh (by linarith : (1 : ℝ) ≤ T) zero_le_one (by linarith : (0 : ℝ) ≤ h)]
    linarith
  have e2 : Ω / D ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ hOrderBound]
    have : Ω * T ^ 40 ≤ Ω * T ^ 41 := by
      rw [idealInProof_67]; nlinarith [mul_pos hValuePos_34 hOrderBound]
    linarith
  have e3Impl : P / Ω ≤ (T ^ 40)⁻¹ := by
    rw [div_le_iff₀ hValuePos_34, inv_mul_eq_div, le_div_iff₀ hOrderBound]
    rw [idealInProof_67] at mvPowerSeriesPderiv
    nlinarith
  linarith

theorem spanUnivBound (ST : LabNeZeroOfApplyScData w sc g S hi q J P s cS)
    (xInProof_13 : ∀ α, (S α).BelowInProof (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (realInProof_68 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T)
    (Ω : σ → ℕ) (hOneBound_33 : ∀ α, 1 ≤ Ω α) (mvPowerSeriesPderiv : ∀ α, sc.T ^ 41 ≤ Ω α) (hPowLeD : ∀ α, (Ω α : ℝ) * sc.T ^ 41 ≤ ST.D α)
    {v : σ → ℕ} [∀ α, NeZero (v α)] (hvImpl : ∀ α, Real.log (v α) ≤ z)
    (X : MixedSampleSpace → ∀ α, ZMod (q α)) (Rx : MixedSampleSpace → ∀ α, Fin (v α)) (G : MixedSampleSpace → ST.RedData)
    (Y₀ : MixedSampleSpace → ∀ α, ZMod (ST.D α)) (X'' : MixedSampleSpace → ∀ α, ZMod (q α))
    (hU : IsUniformLocal (pairVariables (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G))
    (hX : ∀ ω α, X ω α = X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) :
    (w.A.pl P).b (w.spanUniv_2 J fun α ω => X ω α)
        ((w.A.pl P).isUnitIffEval (normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
          spanUnivLab ST s₀ G)) -
        Fintype.card σ * s₀ * (200 * Fintype.card σ * ST.scInProof.e * sc.T) -
        3 * sc.T * (Fintype.card σ * s₀ * (2 * binEntropyBound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T))) ≤
      (w.A.pl P).b (w.spanUniv_2 J fun α ω => X ω α)
        ((w.A.pl P).isUnitIffEval ((boxSum Finset.univ fun α => (s α).toNNReal • entropyFiltration w.A.toGaussianGeometry
          (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) ⊞₂ spanUnivLab ST s₀ G)) := by
  classical
  have : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have extInProof : IsUniformLocal fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α) := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA hU
  have hG : IsUniformLocal G := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleHASubmodule hU
  have hXIdentity_5 : ∀ α, IsUniformLocal (pairVariables (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α =>
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA
      (((iffCardSubmoduleIndep (E := fun α ω => ((X'' ω α, Y₀ ω α), Rx ω α))).mp extInProof).1 α)
  let e : (∀ α, (ZMod (q α) × ZMod (ST.D α)) × Fin (v α)) ≃
      (∀ α, ZMod (q α)) × (∀ α, ZMod (ST.D α) × Fin (v α)) :=
    { toFun := fun f => (fun α => (f α).1.1 - ((P * ((f α).1.2).val : ℕ) : ZMod (q α)),
        fun α => ((f α).1.2, (f α).2))
      invFun := fun g => fun α => ((g.1 α + ((P * ((g.2 α).1).val : ℕ) : ZMod (q α)), (g.2 α).1), (g.2 α).2)
      left_inv := fun f => by funext α; simp
      right_inv := fun g => by ext <;> simp }
  have evalInProof_31 : IsUniformLocal fun ω α => X ω α := by
    have h2 := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep extInProof e
    have h3 : (fun ω => e (fun α => ((X'' ω α, Y₀ ω α), Rx ω α))) =
        pairVariables (fun ω α => X ω α) (fun ω α => (Y₀ ω α, Rx ω α)) := by
      funext ω; simp [e, pairVariables, hX]
    rw [h3] at h2
    exact ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA h2
  have hHyx_2 : ∀ α, IsUniformLocal fun ω => X ω α := fun α => ((iffCardSubmoduleIndep (E := fun α ω => X ω α)).mp evalInProof_31).1 α
  have hcvImpl := fun α => submoduleZMod_96 (q := q α) (D := ST.D α) (Ω := Ω α) (P := (P : ℕ)) P.prop.one_lt.le
    (hOneBound_33 α) (hXIdentity_5 α)
  choose C Y' hCf indepInProof_40 hXInProof_6 xInProof_15 hIndepEqIndepIff cf cg hcf hcg using hcvImpl
  have hLocIdentity_50 : ∀ α, Loc (pairVariables (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := fun α => (hXIdentity_5 α).1
  have hM : ∀ α, ∃ M : ℕ, ∀ ω, C α ω ≤ M := fun α => mBound_38 ((hLocIdentity_50 α).rootSharpMordellConjecture (hCf α))
  choose M hM using hM
  let subringMvPolynomial_2 : ∀ α, MixedSampleSpace → Fin (M α + 1) := fun α ω => ⟨C α ω, Nat.lt_succ_of_le (hM α ω)⟩
  have hIntegrableGtMul : ∀ α, IsDeterminedBy (subringMvPolynomial_2 α) (C α) := fun α ω ω' h => Fin.ext h
  have hCle : ∀ α, IsDeterminedBy (C α) (subringMvPolynomial_2 α) := fun α ω ω' h => congrArg Fin.val h
  have hXIdentity_17 : ∀ α, IsDeterminedBy (subringMvPolynomial_2 α) (pairVariables (fun ω => X'' ω α) (fun ω => Y₀ ω α)) :=
    fun α ω ω' h => hIntegrableGtMul α ω ω' (hCf α ω ω' h)
  let MvPolynomialCardCondition_5 : ∀ α, MixedSampleSpace → ZMod (P : ℕ) × Fin (q α) := fun α ω =>
    (((X ω α).val : ZMod (P : ℕ)), ⟨(X ω α).val / Ω α, lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)⟩)
  have hEncardEqLtOfLeOfLt : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
  have hτ : ∀ α, 10 * (((P : ℕ) : ℝ) * (ST.D α : ℝ) / (q α : ℝ) + (Ω α : ℝ) / (ST.D α : ℝ) +
      ((P : ℕ) : ℝ) / (Ω α : ℝ)) ≤ 30 * (sc.T ^ 40)⁻¹ := fun α =>
    logLeFinrank_14 hT (by exact_mod_cast P.prop.one_lt.le) hP (hEncardEqLtOfLeOfLt.trans ST.hPowLeH)
      (Nat.cast_pos.mpr (NeZero.pos _)) (mvPowerSeriesPderiv α) (hPowLeD α) (ST.hPowBound_13 α)
  have hτ2 : 30 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have hCastPosIdentity : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have hNNRealIdentity : ∀ α, (0 : ℝ) < ST.D α := fun α => Nat.cast_pos.mpr (NeZero.pos _)
  have hAdjoinMembership_3 : ∀ α, (ST.D α : ℝ) ≤ q α := by
    intro α
    have h1 := ST.hPowBound_13 α
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
    have hh1Impl : (1 : ℝ) ≤ ST.h := hEncardEqLtOfLeOfLt.trans ST.hPowLeH
    have idealInProof_67 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have : (ST.D α : ℝ) ≤ (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by
      have a1 : (1 : ℝ) ≤ (P : ℝ) * ST.h := one_le_mul_of_one_le_of_one_le hP1 hh1Impl
      have a2 : (1 : ℝ) ≤ (P : ℝ) * ST.h * sc.T ^ 41 := one_le_mul_of_one_le_of_one_le a1 idealInProof_67
      nlinarith [hNNRealIdentity α]
    linarith
  have hLogNonneg : ∀ α, 0 ≤ Real.log (q α) + Real.log (ST.D α) := fun α =>
    add_nonneg (Real.log_nonneg (by exact_mod_cast NeZero.one_le)) (Real.log_nonneg (by exact_mod_cast NeZero.one_le))
  have differentiableOnEqExp : ∀ α, Real.log (q α) + Real.log (ST.D α) ≤ 2 * sc.T := fun α => by
    have a := Real.log_le_log (hNNRealIdentity α) (hAdjoinMembership_3 α)
    linarith [hq α]
  have hφ : ∀ α, dist (entropyFiltration w.A.toGaussianGeometry (pairVariables (fun ω => X'' ω α) (subringMvPolynomial_2 α)))
      (entropyFiltration w.A.toGaussianGeometry (pairVariables (MvPolynomialCardCondition_5 α) (Y' α))) ≤ 2 * binEntropyBound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := by
    intro α
    have e1 : entropyFiltration w.A.toGaussianGeometry (pairVariables (fun ω => X'' ω α) (subringMvPolynomial_2 α)) =
        entropyFiltration w.A.toGaussianGeometry (pairVariables (fun ω => X'' ω α) (C α)) :=
      leAntisymmSetoidBoundEq (fun ω ω' h => by
          simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨h.1, hIntegrableGtMul α ω ω' h.2⟩)
        (fun ω ω' h => by
          simp only [pairVariables, Prod.mk.injEq] at h ⊢; exact ⟨h.1, hCle α ω ω' h.2⟩)
    have e2 : entropyFiltration w.A.toGaussianGeometry (pairVariables (MvPolynomialCardCondition_5 α) (Y' α)) =
        entropyFiltration w.A.toGaussianGeometry (pairVariables (fun ω => ((((X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))).val :
          ZMod (P : ℕ))), (X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))).val / Ω α)) (Y' α)) :=
      leAntisymmSetoidBoundEq (fun ω ω' h => by
          simp only [pairVariables, MvPolynomialCardCondition_5, Prod.mk.injEq, Fin.mk.injEq, ← hX] at h ⊢; exact h)
        (fun ω ω' h => by
          simp only [pairVariables, MvPolynomialCardCondition_5, Prod.mk.injEq, Fin.mk.injEq, ← hX] at h ⊢; exact h)
    rw [e1, e2]
    have hcd := distLeLog_11 w.A.toGaussianGeometry (hXIdentity_5 α) (C α) (Y' α) (hCf α) (hXInProof_6 α) ((hτ α).trans hτ2)
      (cf α) (cg α) (hcf α) (hcg α)
    refine hcd.trans (mul_le_mul_of_nonneg_left
      (unfoldSqrtLeSqrtLe_2 (by positivity) (hτ α) hτ2 (hLogNonneg α) (differentiableOnEqExp α)) (by norm_num))
  have hSpanUnivIdentity_3 : w.spanUniv_2 ST.labOfApply (fun α ω => X ω α) = w.spanUniv_2 J (fun α ω => X ω α) := by
    simp only [PairMemDomUpperData.spanUniv_2, ST.sumIdentity_23]
  have hSpanUnivIdentity_5 : w.spanUniv_6 J (fun _ => 1) (fun α ω => X ω α) = w.spanUniv_2 J (fun α ω => X ω α) := by
    simp only [PairMemDomUpperData.spanUniv_6, PairMemDomUpperData.spanUniv_2, one_smul]
  have hy0 : (w.spanUniv_2 J (fun α ω => X ω α)).firstMoment = 0 := hSpanUnivIdentity_5 ▸ w.spanUnivEqZero J (fun _ => 1) evalInProof_31
  have hy : IsFixedByStabilizer (fun ω α => X ω α) (w.spanUniv_2 J (fun α ω => X ω α)) := hSpanUnivIdentity_5 ▸ w.submoduleMatrixGtSpanUniv J (fun _ => 1) evalInProof_31
  have sqrtLog_7 : radius (w.spanUniv_2 J (fun α ω => X ω α)) ≤ 3 * sc.T :=
    spanUnivLeMul ST xInProof_13 hf hP hσ hs hs₀ realInProof_68 hq hz (fun α ω => X ω α) evalInProof_31
  have hONonneg_2 : 0 ≤ 200 * (Fintype.card σ : ℝ) * ST.scInProof.e * sc.T := by
    rw [ST.e'']; positivity
  have ho : ∀ α, -(200 * (Fintype.card σ : ℝ) * ST.scInProof.e * sc.T) ≤
      conePairing (w.spanUniv_2 J (fun α ω => X ω α)) (entropyFiltration w.A.toGaussianGeometry (subringMvPolynomial_2 α)) := by
    intro α
    have hLoc : Loc (subringMvPolynomial_2 α) := (hLocIdentity_50 α).rootSharpMordellConjecture (hXIdentity_17 α)
    have hH : H (subringMvPolynomial_2 α) ≤ ST.scInProof.T := by
      have a1 := logIdentityCardBoundLe (hLocIdentity_50 α) (hXIdentity_17 α)
      have a2 := (hXIdentity_5 α).H
      rw [a2] at a1
      rw [ST.hMulIdentity.2.2.2.2]
      simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul] at a1
      rw [Real.log_mul (hCastPosIdentity α).ne' (hNNRealIdentity α).ne'] at a1
      linarith [differentiableOnEqExp α]
    have := w.cardLeMatrix_3 ST.labOfApply (fun α ω => X ω α) hHyx_2 (subringMvPolynomial_2 α) hLoc hH
    rw [hSpanUnivIdentity_3, ST.hMulIdentity.2.2.2.2] at this
    linarith
  obtain ⟨hr0, hr⟩ := (eqvSubmodule_2 ST s₀).2 G hG
  have hI : ValuationSubringDistCondition w.A := fun ℓ x x' hx hx' => distIdentity_22 w.exact ℓ hx hx'
  have hXe : ∀ α, (fun ω => X ω α) = fun ω => X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) :=
    fun α => funext fun ω => hX ω α
  have hIndepIdentity_134 : ∀ α, Indep (subringMvPolynomial_2 α) (fun ω => X'' ω α) := fun α =>
    (indepInProof_40 α).mono (hIntegrableGtMul α) (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule _)
  have hXY : ∀ α, IsUniformLocal (pairVariables (fun ω => X ω α) (Y' α)) := fun α => by rw [hXe α]; exact hIndepEqIndepIff α
  have hPowIdentity_30 : ∀ α, IsDeterminedBy (pairVariables (fun ω => X ω α) (Y' α)) (pairVariables (fun ω => X'' ω α) (fun ω => Y₀ ω α)) := by
    intro α ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h ⊢
    refine ⟨by rw [hX, hX, h.1, h.2], hXInProof_6 α ω ω' ?_⟩
    simp only [pairVariables, Prod.mk.injEq]
    exact ⟨by rw [h.1, h.2], h.2⟩
  have xInProof_14 : ∀ α, IsDeterminedBy (pairVariables (fun ω => X'' ω α) (fun ω => Y₀ ω α)) (pairVariables (fun ω => X ω α) (Y' α)) := by
    intro α ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h ⊢
    have hy₀ : Y₀ ω α = Y₀ ω' α := xInProof_15 α ω ω' (by
      simp only [pairVariables, Prod.mk.injEq]
      exact ⟨by rw [← hX, ← hX, h.1], h.2⟩)
    refine ⟨?_, hy₀⟩
    calc X'' ω α = X ω α + ((P * (Y₀ ω α).val : ℕ) : ZMod (q α)) := by rw [hX]; ring
      _ = X ω' α + ((P * (Y₀ ω' α).val : ℕ) : ZMod (q α)) := by rw [h.1, hy₀]
      _ = X'' ω' α := by rw [hX]; ring
  have hEV : ∀ α, IsDeterminedBy (MvPolynomialCardCondition_5 α) (fun ω => X ω α) := fun α ω ω' h => by
    simp only [MvPolynomialCardCondition_5] at h ⊢
    simp only [h]
  have key := xBound_6 hI P (fun α ω => X'' ω α) (fun α ω => Y₀ ω α) (fun α ω => X ω α) Y'
    (fun α ω => Rx ω α) subringMvPolynomial_2 MvPolynomialCardCondition_5 G hU hXIdentity_17 hIndepIdentity_134 hXY hPowIdentity_30 xInProof_14 hEV hφ hy0 hy hONonneg_2 ho hr0 hr
    (fun α => (s α).toNNReal) (fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α))
  have hMatrixGt_2 : normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α => pairVariables (MvPolynomialCardCondition_5 α) (fun ω => Rx ω α)) (fun α => (s α).toNNReal) =
      boxSum Finset.univ fun α => (s α).toNNReal • entropyFiltration w.A.toGaussianGeometry
        (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α)) := by
    unfold normLeBoundedContinuousFunction
    congr 1; funext α; congr 1
    exact leAntisymmSetoidBoundEq (fun ω ω' h => by simp only [pairVariables, MvPolynomialCardCondition_5, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; tauto)
      (fun ω ω' h => by simp only [pairVariables, MvPolynomialCardCondition_5, Prod.mk.injEq, Fin.mk.injEq] at h ⊢; tauto)
  rw [hMatrixGt_2] at key
  have hK : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (2 * binEntropyBound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T)) := by
    have : 0 ≤ binEntropyBound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
    positivity
  have hmul := mul_le_mul_of_nonneg_right sqrtLog_7 hK
  linarith

end ZeroFreeHalfPlane
