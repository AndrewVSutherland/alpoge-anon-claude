module
public import P.BoxTileEstimates.TiledBoxFamilies.TilesLeOne
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleMatrixLeFinrankBound
public import P.ResidueConePoints.DigitShiftInvariance.AHC
public import P.GaloisPrimeEstimates.PrimeFamilies.ValueEqZero
public import P.ResidueBoxFamilies.FamilyOperations.Restrict

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.BoxDepthTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates
open ArtinLSeries.HCATheory ZeroFreeHalfPlane.Cone

private theorem measurableCondition_13 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : MeasurableCondition m a) (hmn : m ≤ n) : MeasurableCondition n a :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (hmn.trans hj)⟩

theorem injectiveLePow_5 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Unit Empty σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, FamilyOperations.GcdCondition ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
      sc.ω.EvalGtNcardCondition (1 / 4) fun P =>
        ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun ω α => E α ω) →
          (∀ α, eventProbability (fun ω => E α ω ≠ submoduleInProof_2 _ (lieLeNorm fun o => zMod_2 (B' o) (Z o) α) ω) ≤ sc.τ) →
          conePairing (w.A.reduceFiltration P ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
          (fun o => zMod_2 (B' o) (Z o)))) (entropyFiltration (w.A.res P) B') ≤
            conePairing (boxSum Finset.univ fun α => w.coneImpl P sc.n (icoInProof_6 g m l L) (E α)) (entropyFiltration (w.A.res P) B') +
              ((sc.T ^ c₁)⁻¹ + 40 / σ') * √(∑ α, Real.log (Q α)) := by
  obtain ⟨cS, hS0⟩ := ArtinLSeries.BoxTileEstimates.submoduleMatrixLeFinrankBound c₁
  refine ⟨max cS 1, fun c hc w sc g isLtInProof_6 hG σ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hsupp hhi hLoLeHi_2 J k ν hν hk hkT
    realInProof_57 σ' hσ realInProof_65 hMulLeCard hΛ R hR1 hR2Impl s hs realInProof_43 B' Z hBZ => ?_⟩
  have hcSImpl : cS ≤ c := le_of_max_le_left hc
  have hc1 : 1 ≤ c := le_of_max_le_right hc
  have hB : IsUniformLocal (fun o => zMod_2 (B' o) (Z o)) :=
    ArtinLSeries.FamilyOperations.comapGt ArtinLSeries.BoxTileEstimates.boxGtZMod _ hBZ
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hβ : 1 ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := isLtInProof_6.2.2.2.1
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    linarith
  have hMatrixBound : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h1 := hCS.tilesInProof ()
    have hH0 : 0 ≤ H := by linarith [hCS.oneBound_4]
    have h2 : sc.T ^ c ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ (by linarith) (by nlinarith) c
    have h3 : H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hH0) (Nat.cast_nonneg _)
    exact h3.trans h1
  have hsh := hS0 c hcSImpl e J hν hk hkT hCS.oneBound_4 realInProof_57 hCS.hLogLePow_5 hMatrixBound σ' hσ hΛ R hR1 hR2Impl s hs realInProof_43 isLtInProof_6.1.1 _ hB
  have hgood := injectiveNeZMod_2 c hc1 sc g isLtInProof_6 ν hν hkT hCS.oneBound_4 hCS.hLogLePow_5 realInProof_57 s hs realInProof_43
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt _ hsh hgood) (by norm_num) fun P _ hP E squarefreeInProof_10 hValuePos_60 => ?_
  obtain ⟨hP1, h7, hinj, hsne⟩ := hP
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hZModIdentity_10 : SubmoduleCondition_2 sc.τ E (fun α => lieLeNorm fun o => zMod_2 (B' o) (Z o) α) := ⟨squarefreeInProof_10, hValuePos_60⟩
  have hInjectiveEqAlgebraMap : Function.Injective fun v => ((ν v : ℤ) : AlgebraicClosureZMod P) := by
    intro a b h
    apply hinj
    apply (algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)).injective
    simpa using h
  have hsK : ∀ v, (((s - ν v : ℤ)) : AlgebraicClosureZMod P) ≠ 0 := by
    intro v h
    apply hsne v
    apply (algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)).injective
    rw [Int.cast_sub, sub_eq_zero] at h
    simpa using h
  have hMeasurableConditionIdentity_3 : ∀ α, MeasurableCondition sc.n (st α) := fun α => measurableCondition_13 (hCS.of_applyInProof α) hCS.depth
  obtain ⟨elimNode, hElimNodePlaceDistinct⟩ := placeDistinct w P h7 e hMeasurableConditionIdentity_3 hCS.finsuppEqAdd ν σ' s squarefreeInProof_10
  have hd := hP1 E hZModIdentity_10 hInjectiveEqAlgebraMap hsK _ elimNode
  rw [hElimNodePlaceDistinct] at hd
  have hLoc : Loc B' := (IsUniformLocal.computableGt hBZ).1
  set X := w.A.reduceFiltration P ((FamilyOperations.aevalEqAlgebraMap hν (s, 1) σ' R fun v => famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v)).Y
    (fun o => zMod_2 (B' o) (Z o))) with hX
  set y := coreInProof_14 w P h7 sc.n e st σ' E with hy
  set Y := (((k : ℝ≥0) * σ')⁻¹ • (w.core P).evalEqZero_2 (fibZMod (P : ℕ) (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.rangeBound P ν) y
    (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial P s))) with hAlgebraMapEqAeval
  have hMatrixEqBy : conePairing X (entropyFiltration (w.A.res P) B') ≤ conePairing Y (entropyFiltration (w.A.res P) B') + dist X Y * radius (entropyFiltration (w.A.res P) B') := by
    have h4 := matrixLeDist_2 (entropyFiltration (w.A.res P) B') X Y
    rw [matrixIdentity (entropyFiltration (w.A.res P) B') X, matrixIdentity (entropyFiltration (w.A.res P) B') Y] at h4
    have h5 := (abs_le.1 h4).2
    nlinarith [valueNonneg (entropyFiltration (w.A.res P) B'), dist_nonneg (x := X) (y := Y)]
  have hMatrixIdentity_137 : conePairing Y (entropyFiltration (w.A.res P) B') = conePairing (((k : ℝ≥0) * σ')⁻¹ • fibZMod (P : ℕ) (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.rangeBound P ν) y
      (ArithmeticProofFramework.ResidueGeometry.SrcSubMembershipConstSrcData.existsIdealMvPolynomial P s)) (entropyFiltration (w.core P).W' B') := by
    rw [hAlgebraMapEqAeval, ← (w.core P).isometryDistEqEq, ← (w.core P).rangeStepEq hLoc, ((w.core P).isometryDistEqEq_2 _ _).1]
  have hMeasurableSetIdentity_9 : MeasurableSet (⋃ i ∈ Finset.Ico l (l + L), g.tendstoGtElimDistinct i) :=
    Finset.measurableSet_biUnion _ fun i _ => measurableSet_Ioc
  have hIcoInclusion : MeasurableCondition sc.n (icoInProof_6 g m l L) := measurableConditionCone hCS.depth hMeasurableSetIdentity_9
  have hle : ∀ α j μ, st α j μ ≤ icoInProof_6 g m l L j μ := by
    intro α j μ
    by_cases h0 : st α j μ = 0
    · rw [h0]; exact zero_le
    have hjm : j < m := by
      by_contra hj
      exact h0 (by rw [(hCS.of_applyInProof α).2.2.2 j (not_lt.1 hj)]; rfl)
    obtain ⟨i, hi, hμ⟩ := hCS.supp α j μ h0
    have hmem : μ ∈ ⋃ i ∈ Finset.Ico l (l + L), g.tendstoGtElimDistinct i := Set.mem_biUnion hi hμ
    have hind : (⋃ i ∈ Finset.Ico l (l + L), g.tendstoGtElimDistinct i).indicator (1 : ℝ → ℝ≥0) μ = 1 :=
      Set.indicator_of_mem hmem _
    simp only [icoInProof_6, elimEqMatrix, hjm, ↓reduceIte, hind]
    exact hCS.le_one α j μ
  have hfr := matrixBound_193 (w.sys P h7) w.fueterPolyaConjectureStatement e hMeasurableConditionIdentity_3 hCS.finsuppEqAdd hIcoInclusion hle hsupp ν hk hinj σ' hσ realInProof_65 hMulLeCard s
    (E := fun ω α => E α ω) squarefreeInProof_10 hLoc
  have mkRep : (w.core P).evalEqZero_2 (lNeCard (w.sys P h7) sc.n (fun _ => icoInProof_6 g m l L) fun ω α => E α ω) =
      boxSum Finset.univ fun α => w.coneImpl P sc.n (icoInProof_6 g m l L) (E α) := by
    rw [lNeCard, ZeroFreeHalfPlane.spanIdentity_10]
    simp [PairMemDomUpperData.coneImpl, h7]
  have prodMulDistribHprod : conePairing Y (entropyFiltration (w.A.res P) B') ≤ conePairing (boxSum Finset.univ fun α => w.coneImpl P sc.n (icoInProof_6 g m l L) (E α))
      (entropyFiltration (w.A.res P) B') := by
    rw [hMatrixIdentity_137, ← mkRep, ← (w.core P).rangeStepEq hLoc, ((w.core P).isometryDistEqEq_2 _ _).1]
    exact hfr
  have sqrtLog_7 : radius (entropyFiltration (w.A.res P) B') ≤ √(∑ α, Real.log (Q α)) := by
    have h2 : radius (entropyFiltration (w.A.res P) B') ^ 2 = ∑ α, Real.log (Q α) := by
      rw [radius_sq_entropyFiltration_eq_entropy hLoc, (IsUniformLocal.computableGt hBZ).H, Fintype.card_pi, Nat.cast_prod,
        Real.log_prod (fun α _ => by rw [ZMod.card]; exact_mod_cast NeZero.ne (Q α))]
      simp [ZMod.card]
    rw [← h2, Real.sqrt_sq (valueNonneg _)]
  have algebraMapInProof_146 : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have hdn : dist X Y * radius (entropyFiltration (w.A.res P) B') ≤
      ((sc.T ^ c₁)⁻¹ + 40 / σ') * √(∑ α, Real.log (Q α)) := by
    have memComplSingletonIff : (sc.T ^ c₁)⁻¹ + 20 / (σ' : ℝ) ≤ (sc.T ^ c₁)⁻¹ + 40 / σ' := by
      gcongr
      norm_num
    calc dist X Y * radius (entropyFiltration (w.A.res P) B') ≤ ((sc.T ^ c₁)⁻¹ + 20 / (σ' : ℝ)) * √(∑ α, Real.log (Q α)) :=
          mul_le_mul hd sqrtLog_7 (valueNonneg _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right memComplSingletonIff (Real.sqrt_nonneg _)
  linarith

end ArtinLSeries.BoxTileEstimates.BoxDepthTheory
