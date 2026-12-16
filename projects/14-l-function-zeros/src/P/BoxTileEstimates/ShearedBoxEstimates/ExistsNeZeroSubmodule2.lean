module

public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MemFlat
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxGtPow
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxGt
public import P.BoxTileEstimates.ShearedBoxEstimates.ExistsNeZeroSubmodule

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.MulInvLeIffDenseTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Cone ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory

private theorem zModEqSpanRange_3 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hc : MeasurableCondition n c)
    (h : ∀ m, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal (pairVariables E₁ E₂))
    (v : ℤ) :
    labSpanRange S n a c E₁ E₂ (((v : ZMod p)) : OnePoint (ZMod p)) =
      spanRange S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ spanRange S n c E₂ := by
  rw [spanRangeIdentity_14 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

open Classical in
theorem existsNeZeroSubmodule_2 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ s : ℤ, (|s| : ℝ) ≤ H →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
      sc.ω.EvalGtNcardCondition (sc.T ^ c₁)⁻¹ fun P => ∀ (naturalInProof_35 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), SubmoduleCondition_2 sc.τ E (fun α => lieLeNorm fun o => zMod_2 (B' o) (Z o) α) →
          (∀ v : Fin k, ∃ euImpl : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize euImpl ∧
            dist (w.A.reduceFiltration P ((famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) N).Y (pairVariables B' Z)))
              ((w.core P).evalEqZero_2 (boxSum Finset.univ (Sum.elim
                (fun π => labSpanRange (w.sys P naturalInProof_35) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
                  ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
                (fun i => spanRange (w.sys P naturalInProof_35) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ euImpl)) ≤
              (sc.T ^ c₁)⁻¹) ∧
          (∃ condInr : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize condInr ∧
            dist (w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂ entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B')))
              ((w.core P).evalEqZero_2 (boxSum Finset.univ (Sum.elim
                (fun π => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => 1) (E (e.lo π)))
                (fun i => spanRange (w.sys P naturalInProof_35) sc.n (coneInProof_2 sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ condInr)) ≤
              (sc.T ^ c₁)⁻¹) ∧
          (dist (w.A.reduceFiltration P ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s).Y (fun o => zMod_2 (B' o) (Z o))))
              ((w.core P).evalEqZero_2 (boxSum Finset.univ (Sum.elim
                (fun π => labSpanRange (w.sys P naturalInProof_35) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
                  (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
                (fun i => spanRange (w.sys P naturalInProof_35) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤
              (sc.T ^ c₁)⁻¹) := by
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := ArtinLSeries.BoxTileEstimates.LeDivSelfInvLeCommTheory.boxGtPow (c₁ + 2)
  obtain ⟨countablePolynomial, hP⟩ := ArtinLSeries.BoxTileEstimates.DivMulCancelLeftLeInvCommTheory.boxGt_7 (c₁ + 2)
  obtain ⟨spanBoundSubmodule, hI⟩ := ArtinLSeries.BoxTileEstimates.NcardLeCardMeasureRealBiUnionTheory_2.existsNeZeroSubmodule_3 (c₁ + 2)
  refine ⟨max isAdicCompleteIdeal_2 (max countablePolynomial spanBoundSubmodule), ?_⟩
  intro c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS J k ν hk hν s hs B' Z hU
  have hCNotMemAdjoin : isAdicCompleteIdeal_2 ≤ c := le_trans (le_max_left _ _) hc
  have hcP : countablePolynomial ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hCIdentity_3 : spanBoundSubmodule ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hPolynomialIdentity_2 : IsUniformLocal fun o => zMod_2 (B' o) (Z o) :=
    FamilyOperations.comapGt (boxGtZMod (Q := Q) (N := N)) _ hU
  have hlowerEq : Loc B' := hU.1.comp Prod.fst
  have h1 := fun v (_ : v ∈ (Finset.univ : Finset (Fin k))) =>
    hP c hcP w sc g hR hG e st m l L q₀ N Q H hCS J (ν v) (hν v) B' Z hU
  have h2 := hI c hCIdentity_3 w sc g hR hG e st m l L q₀ N Q H hCS B' Z hU
  have h3 := (hA c hCNotMemAdjoin w sc g hR hG e st m l L q₀ N Q H hCS J s hs _ hPolynomialIdentity_2).2
  have hallImpl := TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω
    (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.inductionOnEmptyMem (ω := sc.ω) Finset.univ (fun _ => (sc.T ^ (c₁ + 2))⁻¹) _ h1) h2) h3
  have hsmImpl : (sc.T ^ (c₁ + 2))⁻¹ ≤ (sc.T ^ c₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have hkT : (k : ℝ) ≤ sc.T := by
    refine hk.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hk2Impl : ((k : ℝ) + 2) * (sc.T ^ 2)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith
  have hy : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
  have hsplit : (sc.T ^ (c₁ + 2))⁻¹ = (sc.T ^ c₁)⁻¹ * (sc.T ^ 2)⁻¹ := by rw [pow_add, mul_inv]
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hallImpl ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsplit]
    have := mul_le_mul_of_nonneg_right hk2Impl hy
    nlinarith
  rintro P - ⟨⟨hvImpl, hi⟩, hh⟩ naturalInProof_35 _ E hE
  have := (w.core P).dense
  have hlab : ∀ (π : Pl) (t : ℤ),
      labSpanRange (w.sys P naturalInProof_35) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
        (((t : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) =
      spanRange (w.sys P naturalInProof_35) sc.n (st (e.up π)) (fun ω => E (e.up π) ω + ((t : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
          E (e.lo π) ω) ⊞₂ spanRange (w.sys P naturalInProof_35) sc.n (st (e.lo π)) (E (e.lo π)) := by
    intro π t
    have hNeInProof : e.up π ≠ e.lo π := fun h => by
      have := e.injective h
      simp at this
    have hst : ∀ α, MeasurableCondition sc.n (st α) := fun α =>
      ⟨(hCS.of_applyInProof α).1, (hCS.of_applyInProof α).2.1, (hCS.of_applyInProof α).2.2.1,
        fun j hj => (hCS.of_applyInProof α).2.2.2 j (le_trans hCS.depth hj)⟩
    exact zModEqSpanRange_3 (w.sys P naturalInProof_35) (hst _) (hst _) (fun j μ _ => (hCS.finsuppEqAdd π j μ).2.1)
      (ArithmeticProofFramework.ResidueGeometry.RenamingSupportSingleSubsetTheory.coordGt_2 (E := E) hE.1 hNeInProof) t
  refine ⟨fun v => ?_, ?_, ?_⟩
  · refine ⟨entropyFiltration (w.core P).W' B', IsFixedByStabilizer.impMono (submoduleMatrix_3 hlowerEq) hlowerEq, ?_⟩
    simp only [hlab]
    exact (hvImpl v (Finset.mem_univ v) naturalInProof_35 E hE).trans hsmImpl
  · obtain ⟨condInr, heiImpl, hd⟩ := hi naturalInProof_35 E hE
    exact ⟨condInr, heiImpl, hd.trans hsmImpl⟩
  · simp only [hlab]
    exact (hh naturalInProof_35 E hE).trans hsmImpl

end ArtinLSeries.BoxTileEstimates.MulInvLeIffDenseTheory
