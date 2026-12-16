module

public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.BoxTileEstimates.TiledBoxFamilies.PowBound
public import P.BoxTileEstimates.TiledBoxFamilies.NcardCard
public import P.ResidueConePoints.ProjectiveLinePoints.MvPolynomialDvdAeval
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity
public import P.BoxTileEstimates.TiledBoxFamilies.DistIdentity
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.GaloisReductionEstimates.RationalBoxSums.MoveHx
public import P.GaloisReductionEstimates.CoordinateRenamings.LocUnfold2
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeanDisjointFilterTheory.PrimeTwoSuppTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def toFunInvFun_20 {σ : Type} (Γ Δ : σ → Type) : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ (∀ α, Γ α × Δ α) where
  toFun p α := (p.1 α, p.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

def zMod_227 {σ : Type} {q v : σ → ℕ} (Ω : σ → ℕ) (P : ℕ) (α : σ)
    (p : (∀ α, ZMod (q α)) × (∀ α, Fin (v α))) : ZMod P × ℕ × Fin (v α) :=
  (((p.1 α).val : ZMod P), (p.1 α).val / Ω α, p.2 α)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q v : σ → ℕ} [∀ α, NeZero (q α)]

theorem zModGt_108 (Ω : σ → ℕ) (P : ℕ) {E : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))}
    (hE : IsUniformLocal E) : MutuallyIndependent fun α ω => zMod_227 Ω P α (E ω) := by
  have h1 : IsUniformLocal fun ω α => ((E ω).1 α, (E ω).2 α) := ExportDependsOnTheory.submoduleIndep hE (toFunInvFun_20 _ _)
  have h2 : MutuallyIndependent fun α ω => ((E ω).1 α, (E ω).2 α) :=
    ((iffCardSubmoduleIndep (E := fun α ω => ((E ω).1 α, (E ω).2 α))).mp h1).2
  exact locLocGt h2 fun α (p : ZMod (q α) × Fin (v α)) => (((p.1).val : ZMod P), p.1.val / Ω α, p.2)

theorem zModGt_81 (A : ArithmeticGaussianGeometry) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0) :
    IsCenteredEquivariant (fun E : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, Fin (v α)) =>
      ZeroFreeHalfPlane.normLeBoundedContinuousFunction A.toGaussianGeometry (fun α ω => zMod_227 Ω P α (E ω)) s) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · have hL : ∀ α, Loc fun ω => zMod_227 Ω P α (E ω) := fun α => hE.1.comp (zMod_227 Ω P α)
    unfold ZeroFreeHalfPlane.normLeBoundedContinuousFunction
    rw [spanIdentity_2]
    congr 1
    funext α
    rw [smul_comm g (s α), locIdentity g (hL α)]
    rfl
  · exact matrixCondition_4 A.prod (valueEqZero_96 (fun α => hE.1.comp (zMod_227 Ω P α)) s)

theorem zModGt_82 (A : ArithmeticGaussianGeometry) (Ω : σ → ℕ) (P : ℕ) (s : σ → ℝ≥0)
    {E : MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ α, Fin (v α))} (hE : IsUniformLocal E) :
    QuantitativeCondition A (ZeroFreeHalfPlane.normLeBoundedContinuousFunction A.toGaussianGeometry (fun α ω => zMod_227 Ω P α (E ω)) s) :=
  DisjointEmptyLeftDisjointUnionLeftTheory.locUnfold _ (zModGt_108 Ω P hE) s

theorem spanIdentity_160 (w : PairMemDomUpperData) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : σ × ι → Type}
    {Z : ∀ k, MixedSampleSpace → Γ k} (hZImpl : MutuallyIndependent Z) (u : σ × ι → w.A.M.F)
    (hu : ∀ k, (u k).firstMoment = 0 ∧ IsFixedByStabilizer (Z k) (u k)) :
    boxSum Finset.univ u = boxSum Finset.univ fun i => boxSum Finset.univ fun α => u (α, i) := by
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hZImpl (x := u) fun k => ⟨matrixCondition_4 w.A.prod (hu k).1, (hu k).2⟩
  exact spanIdentity_35 hK u hmem


theorem zModGtIsRat (hH : NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → DepTauCardDepData g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).BelowInProof (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (S α).of_applyInProof) (R D ε' ζ : ℝ), 1 ≤ R →
      (∀ X : ∀ α, MixedSampleSpace → ZMod (q α), IsUniformLocal (fun ω α => X α ω) →
        ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (w.spanUniv_2 J X) ≤ ε') →
      (∀ X : ∀ α, MixedSampleSpace → ZMod (q α), IsUniformLocal (fun ω α => X α ω) → radius (w.spanUniv_2 J X) ≤ ζ) →
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (valuationSubringInProof_6 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ valuationSubringInProof_6 P) →
      (∀ P, 0 ≤ valuationSubringInProof_6 P) → (∀ P, valuationSubringInProof_6 P ≤ g.β * sc.T) →
    ∀ (N : ℕ), 1 ≤ N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1), IsUniformLocal (fun ω k => X k ω) →
    ∀ ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A, ν.supp = Ps →
      (∀ P ∈ Ps, ν.n P = (w.A.pl P).isUnitIffEval (boxSum Finset.univ fun k : σ × Fin N =>
        (s k.1 P).toNNReal • entropyFiltration w.A.toGaussianGeometry
          (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)))) →
    ∃ y : w.A.M.F, IsRat w.d y (2 * (N * (R + 2)))
        (N * D + N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ)) ∧
      dist y (w.spanUniv_2 (fun k : σ × Fin N => J k.1) X) ≤ √N * ε' + 4 * N * δ ∧
      w.d.suppLog ν y ≤ N * D - ∑ P ∈ Ps, Real.log P *
        (N * (∑ α, ((S α).mvPolynomialInProof_4 (hi α) (s α P) P - g.β / (2 * sc.T)) -
            ε' * (10 * valuationSubringInProof_6 P * √(Fintype.card σ * z))) -
          (√N * (ζ + ε') + 16 * N ^ 2 * δ) * (10 * valuationSubringInProof_6 P * √(Fintype.card σ * z))) +
        N * 2000 * (N * (R + 2)) * Real.log (2 * (N * (R + 2)) / δ) := by
  obtain ⟨c₀, scaleInProof_5⟩ := powBoundInProof_128 hH (mvPolynomialDvdAeval hH)
  refine ⟨c₀, ?_⟩
  intro w hI sc g hAddLeFoldl σ _ _ cardInProof_130 S hSfLeMul hi xInProof_13 q _ z hq hqz hzT J R D ε' ζ hR1 scInProof_7 hζ Ω hOneBound_33 hScIdentity_9 hAevalIdentity_12
    Ps valuationSubringInProof_126 s valuationSubringInProof_6 hs hOneLeSM hSqrtEqSqrtNonneg_2 hMulEqMinLeRight N hN1 δ hδ hδ1 X hU ν hνs hMem_29
  have hValuationEqOne_3 : ∀ α, Real.log (((fun _ : σ => (1 : ℕ)) α : ℕ) : ℝ) ≤ z := by
    intro α
    have hq1Impl : (1 : ℝ) ≤ q α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    simp only [Nat.cast_one, Real.log_one]
    exact le_trans (Real.log_nonneg hq1Impl) (hqz α)
  let castAddInProof : (MixedSampleSpace → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.spanUniv_2 J fun α ω => E ω α
  let tt : Nat.Primes → (MixedSampleSpace → (∀ α, ZMod (q α)) × (∀ _ : σ, Fin 1)) → w.A.M.F := fun P E =>
    ZeroFreeHalfPlane.normLeBoundedContinuousFunction w.A.toGaussianGeometry (fun α ω => zMod_227 (v := fun _ => 1) Ω (P : ℕ) α (E ω))
      fun α => (s α P).toNNReal
  let γ : Nat.Primes → ℝ := fun P => ∑ α, ((S α).mvPolynomialInProof_4 (hi α) (s α P) P - g.β / (2 * sc.T))
  let ϱ : Nat.Primes → ℝ := fun P => 10 * valuationSubringInProof_6 P * Real.sqrt (Fintype.card σ * z)
  have hkeyImpl : ∀ P : Nat.Primes, ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (MixedSampleSpace → Θ) → w.A.M.F),
      Eqv r ∧ (∀ G, IsUniformLocal G → (r G).firstMoment = 0) ∧ (P ∈ Ps → ∀ (E : MixedSampleSpace → ∀ α, ZMod (q α))
        (E' : MixedSampleSpace → ∀ _ : σ, Fin 1) (G : MixedSampleSpace → Θ), IsUniformLocal (pairVariables (pairVariables E E') G) →
        γ P ≤ (w.A.pl P).b (castAddInProof E) ((w.A.pl P).isUnitIffEval (tt P (pairVariables E E') ⊞₂ r G)) ∧
        radius (tt P (pairVariables E E') ⊞₂ r G) ≤ ϱ P ∧ radius (r G) ≤ ϱ P) := by
    intro P
    by_cases hP : P ∈ Ps
    · obtain ⟨Θ, i1Impl, i2Impl, r, hr, hr0, hm⟩ := scaleInProof_5 w sc g hAddLeFoldl σ cardInProof_130 S hSfLeMul hi xInProof_13 q z hq hqz hzT J Ω hOneBound_33
        hScIdentity_9 hAevalIdentity_12 P (valuationSubringInProof_126 P hP) (fun α => s α P) (valuationSubringInProof_6 P) (fun α => hs α P) (fun α => hOneLeSM α P) (hSqrtEqSqrtNonneg_2 P)
        (hMulEqMinLeRight P) (fun _ => 1) hValuationEqOne_3
      exact ⟨Θ, i1Impl, i2Impl, r, hr, hr0, fun _ E E' G hG => hm (fun α ω => E ω α) (fun α ω => E' ω α) G hG⟩
    · have hP2 : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℝ) ≤ sc.T := by
        show ((2 : ℕ) : ℝ) ≤ sc.T
        norm_num
        linarith [sc.tEqLeSelfPowLe]
      obtain ⟨Θ, i1Impl, i2Impl, r, hr, hr0, -⟩ := scaleInProof_5 w sc g hAddLeFoldl σ cardInProof_130 S hSfLeMul hi xInProof_13 q z hq hqz hzT J Ω hOneBound_33
        hScIdentity_9 hAevalIdentity_12 ⟨2, Nat.prime_two⟩ hP2 (fun α => s α P) (valuationSubringInProof_6 P) (fun α => hs α P) (fun α => hOneLeSM α P)
        (hSqrtEqSqrtNonneg_2 P) (hMulEqMinLeRight P) (fun _ => 1) hValuationEqOne_3
      exact ⟨Θ, i1Impl, i2Impl, r, hr, hr0, fun h => absurd h hP⟩
  choose Θ fractionRingMvPolynomial_13 iN r hr hr0 hm using hkeyImpl
  let _ : ∀ P, Fintype (Θ P) := fractionRingMvPolynomial_13
  have _ : ∀ P, Nonempty (Θ P) := iN
  let elimInProof_4 : Fin N → MixedSampleSpace → ∀ α, ZMod (q α) := fun i ω α => X (α, i) ω
  let submoduleInProof_680 : Fin N → MixedSampleSpace → ∀ _ : σ, Fin 1 := fun _ _ _ => 0
  let matrixInProof_52 : (∀ k : σ × Fin N, ZMod (q k.1)) ≃ (Fin N → (∀ α, ZMod (q α)) × (∀ _ : σ, Fin 1)) :=
    { toFun := fun f i => (fun α => f (α, i), fun _ => 0)
      invFun := fun F k => (F k.2).1 k.1
      left_inv := fun _ => rfl
      right_inv := fun F => funext fun i => Prod.ext rfl (funext fun _ => Subsingleton.elim _ _) }
  have hUs : IsUniformLocal fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω) := ExportDependsOnTheory.submoduleIndep hU matrixInProof_52
  have hUkImpl := (iffCardSubmoduleIndep (E := fun k ω => X k ω)).mp hU
  have hBoundedDegreeIdentity : ∀ k, IsUniformLocal (X k) := hUkImpl.1
  have hnuImpl : ∀ P ∈ Ps, ν.n P = (w.A.pl P).isUnitIffEval (boxSum Finset.univ fun i => tt P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i))) := by
    intro P hP
    have hreg := spanIdentity_160 w hUkImpl.2 (fun k : σ × Fin N => (s k.1 P).toNNReal •
      entropyFiltration w.A.toGaussianGeometry (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) fun k =>
        ⟨((setoidKer_2 (A := w.A) ((hUkImpl.1 k).1.comp
          fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1))).smul _).valueEqZero_6,
        (submoduleMatrixIsClosed _).1.smul _ _ ((submoduleMatrix_3 ((hUkImpl.1 k).1.comp
          fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1))).mono fun ω ω' e =>
            congrArg (fun x : ZMod (q k.1) => ((x.val : ZMod (P : ℕ)), x.val / Ω k.1)) e)⟩
    have hinImpl : ∀ i, (boxSum Finset.univ fun α => (s α P).toNNReal • entropyFiltration w.A.toGaussianGeometry
        (fun ω => (((X (α, i) ω).val : ZMod (P : ℕ)), (X (α, i) ω).val / Ω α))) =
        tt P (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)) := by
      intro i
      show _ = boxSum Finset.univ fun α => (s α P).toNNReal • entropyFiltration w.A.toGaussianGeometry
        (fun ω => zMod_227 (v := fun _ => 1) Ω (P : ℕ) α (elimInProof_4 i ω, submoduleInProof_680 i ω))
      congr 1
      funext α
      congr 1
      apply leAntisymmSetoidBoundEq
      all_goals intro ω ω' e
      all_goals first
        | (have e1 : ((X (α, i) ω).val : ZMod (P : ℕ)) = ((X (α, i) ω').val : ZMod (P : ℕ)) :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ × Fin 1 => t.1) e
           have e2 : (X (α, i) ω).val / Ω α = (X (α, i) ω').val / Ω α :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ × Fin 1 => t.2.1) e
           exact Prod.ext e1 e2)
        | (have e1 : ((X (α, i) ω).val : ZMod (P : ℕ)) = ((X (α, i) ω').val : ZMod (P : ℕ)) :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ => t.1) e
           have e2 : (X (α, i) ω).val / Ω α = (X (α, i) ω').val / Ω α :=
              congrArg (fun t : ZMod (P : ℕ) × ℕ => t.2) e
           exact Prod.ext e1 (Prod.ext e2 (Subsingleton.elim _ _)))
    rw [hMem_29 P hP, hreg]
    congr 1
    exact congrArg (boxSum Finset.univ) (funext hinImpl)
  have hArtinLSeriesIdentity_3 : w.spanUniv_2 (fun k : σ × Fin N => J k.1) X = boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i) :=
    spanIdentity_160 w hUkImpl.2 _ fun k => ⟨(J k.1).mean (X k) (hBoundedDegreeIdentity k), (J k.1).fix (X k) (hBoundedDegreeIdentity k)⟩
  have hBj : Eqv castAddInProof := by
    intro g' E hE
    show g' • boxSum Finset.univ _ = boxSum Finset.univ _
    rw [spanIdentity_2]
    congr 1
    funext α
    rw [(J α).eqv g' (fun ω => E ω α) ((iffCardSubmoduleIndep (E := fun α ω => E ω α)).mp hE |>.1 α)]
    rfl
  have castAddInProof_8 : ∀ E, IsUniformLocal E → (castAddInProof E).firstMoment = 0 := fun E hE =>
    w.spanEqZero_5 Finset.univ _ fun α _ => (J α).mean _ ((iffCardSubmoduleIndep (E := fun α ω => E ω α)).mp hE |>.1 α)
  obtain ⟨y, hy1, hy2, hy3Impl⟩ := ncardCard w hI Θ Ps castAddInProof hBj castAddInProof_8 (R := R) (D := D) (ε' := ε') (ζ := ζ) (δ := δ)
    hR1 hδ hδ1 (fun E hE => scInProof_7 (fun α ω => E ω α) hE) (fun E hE => hζ (fun α ω => E ω α) hE) tt
    (fun P => zModGt_81 w.A Ω P _) (fun P E hE => zModGt_82 w.A Ω P _ hE) r hr hr0 γ ϱ
    (fun P hP E E' G hG => (hm P hP E E' G hG).1) (fun P hP E E' G hG => (hm P hP E E' G hG).2) hN1 elimInProof_4 submoduleInProof_680
    hUs ν hνs hnuImpl
  refine ⟨y, hy1, ?_, hy3Impl⟩
  rw [hArtinLSeriesIdentity_3]
  exact hy2

end ArtinLSeries.MeanDisjointFilterTheory.PrimeTwoSuppTheory
