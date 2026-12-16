module

public import P.BoxTileEstimates.ModulusFrames.ZModNeZero
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.BoxTileEstimates.ModulusFrames.HexDifNeg
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.BoxTileEstimates.ModulusFrames.OneLeLog
public import P.BoxTileEstimates.ModulusFrames.SubmoduleIdentity
public import P.BoxTileEstimates.ModulusFrames.ParWidthFactorialBoundTestData
public import P.BoxTileEstimates.ModulusFrames.PowLeSubmodule
import P.BoxTileEstimates.ModulusFrames.InjEqPropext
import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero
import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtFrameTheory.TilesCoeFnMkTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

namespace NegLeTEqTheory

theorem submoduleMatrix_91 {A : ArithmeticGaussianGeometry} {Γ Δ : Type} {Y : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h : IsDeterminedBy Y Z) {y : A.M.F}
    (hy : IsFixedByStabilizer Y y) : IsFixedByStabilizer Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

end NegLeTEqTheory

open NegLeTEqTheory in
theorem neZeroMemPow_3 (hH : NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ), SubmoduleSubmoduleConditionCondition c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (M : σ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.AtTopMeasureCondition sc Q (a α))) →
    ∀ (ch : Finset σ) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
      (∀ α ∈ ch, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' α) → (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (ζ' : ∀ α, α ∈ ch → NeZeroFamZModCellData w sc (q' α) (a α)),
      (∀ α (h : α ∈ ch) (X : MixedSampleSpace → ZMod (q' α)), IsUniformLocal X →
        |radius ((ζ' α h).Y X) ^ 2 - rangeIoi sc.n (a α) (a α)| ≤ 1 / sc.T) →
    ∀ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z → Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → ∑ j, Real.log (Q j) ≤ 2 * z → (∀ j, A j ⊆ ch) →
    ∀ (submoduleInProof_35 : σ → ℕ) [∀ α, NeZero (submoduleInProof_35 α)], (∀ α ∈ ch, submoduleInProof_35 α = univFilter_6 Q A α) →
      (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (submoduleInProof_35 α) P) →
      (∀ α ∈ ch, (submoduleInProof_35 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : MixedSampleSpace → MatrixDimDimData N ch q submoduleInProof_35) (Z : MixedSampleSpace → finrankIdentityLowRange N ch q q'), IsUniformLocal (pairVariables C Z) →
      conePairing (w.spanUniv_7 N J fun k ω => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k) (entropyFiltration w.A.toGaussianGeometry C) ≤
        100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T := by
  classical
  obtain ⟨c₁, h₁⟩ := ArtinLSeries.PrimeFiveProdAssocTheory.powLeSubmodule_3 hH
  refine ⟨c₁, ?_⟩
  intro c hc w hw sc g S z separableInProof_20 σ _ _ N a q Ω _ hF J M hM cardInProof_128 logInProof_165 ch q' _ hOneLeIffNeZeroIdentity_2 hLogBound_66 ζ' hζ' m Q A _ _ _ _ _ submoduleInProof_35 _
    _ hcop hSubmoduleEqBy_3 C Z hAddLeZ_2
  obtain ⟨X₁, E, X', hU, hvar, hcell, -, -⟩ := zModIdentity_25 N ch q q' submoduleInProof_35 w C Z hAddLeZ_2
  have hvImpl : (fun k ω => onePointSubfield_5 N ch q q' submoduleInProof_35 (C ω, Z ω) k) = submoduleZMod_41 ch X₁ E X' :=
    funext fun k => funext fun ω => hvar k ω
  rw [hvImpl, hcell]
  set V : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) :=
    fun k ω => (X₁ k ω, E k ω, X' k ω) with hVdef
  have hUV : IsUniformLocal fun ω k => V k ω := hU
  have overIndep_2 : MutuallyIndependent V := (iffCardSubmoduleIndep.1 hUV).2
  have hVLeK : ∀ k, IsUniformLocal (V k) := (iffCardSubmoduleIndep.1 hUV).1
  have aevalCoeff_5 : ∀ k, IsUniformLocal (submoduleZMod_41 ch X₁ E X' k) := by
    intro k
    let hk : ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) → ZMod (q k.1) := fun b =>
      if k.1 ∈ ch then (b.1.val : ZMod (q k.1)) + ((submoduleInProof_35 k.1 * b.2.val : ℕ) : ZMod (q k.1)) else 0
    let e : ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) ≃ ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) :=
      { toFun := fun p => (p.1 + hk p.2, p.2)
        invFun := fun p => (p.1 - hk p.2, p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h1 := ExportDependsOnTheory.submoduleIndep (hVLeK k) e
    have h2 : (fun ω => e (V k ω)) = pairVariables (submoduleZMod_41 ch X₁ E X' k) (fun ω => (E k ω, X' k ω)) := by
      funext ω
      simp only [e, hk, Equiv.coe_fn_mk, submoduleZMod_41, pairVariables, hVdef]
      by_cases hk' : k.1 ∈ ch <;> simp [hk', add_assoc]
    rw [h2] at h1
    exact IsUniformLocal.computableGt h1
  have hfunImpl : ∀ k, IsDeterminedBy (submoduleZMod_41 ch X₁ E X' k) (V k) := by
    intro k ω ω' h
    simp only [hVdef, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [submoduleZMod_41, h1, h2, h3]
  let matrixValuationSubring : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) × ZMod (q' k.1) → ZMod (q k.1) × ZMod (submoduleInProof_35 k.1) :=
    fun _ x => (x.1, x.2.1)
  have hV2 : MutuallyIndependent fun k => matrixValuationSubring k ∘ V k := ZeroFreeHalfPlane.locLocGt overIndep_2 matrixValuationSubring
  have hL2 : ∀ k, Loc (matrixValuationSubring k ∘ V k) := hV2.1
  have pairInProof_27 : ∀ k, pairVariables (X₁ k) (E k) = matrixValuationSubring k ∘ V k := fun k => funext fun ω => rfl
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) hV2
    (x := fun k => entropyFiltration w.A.toGaussianGeometry (matrixValuationSubring k ∘ V k)) fun k => ⟨matrixCondition (hL2 k), submoduleMatrix_3 (hL2 k)⟩
  set y : σ × Fin N → w.A.M.F := fun k => if k.1 ∈ ch then entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k)) else 0
    with hydef
  have hcp : w.spanUniv_15 ch X₁ E = boxSum Finset.univ y := by
    unfold PairMemDomUpperData.spanUniv_15
    exact AddLeftCancelDivLtDivOfLtOfDvdTheory.spanIdentity_63 spanInProof_19 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => by rw [pairInProof_27 k]; exact hmem k
  set x : σ × Fin N → w.A.M.F := fun k => (J k.1).Y (submoduleZMod_41 ch X₁ E X' k) with hxdef
  have hx : ∀ k, (x k).firstMoment = 0 ∧ IsFixedByStabilizer (V k) (x k) := fun k =>
    ⟨(J k.1).mean _ (aevalCoeff_5 k), submoduleMatrix_91 (hfunImpl k) ((J k.1).fix _ (aevalCoeff_5 k))⟩
  have hy : ∀ k, (y k).firstMoment = 0 ∧ IsFixedByStabilizer (V k) (y k) := by
    intro k
    by_cases hk : k.1 ∈ ch
    · simp only [hydef, if_pos hk]
      rw [pairInProof_27 k]
      refine ⟨ZeroFreeHalfPlane.valueEqZero_44 _ (hL2 k), submoduleMatrix_91 (fun ω ω' h => by simp only [Function.comp, h]) (submoduleMatrix_3 (hL2 k))⟩
    · simp only [hydef, if_neg hk]
      exact ⟨L2Filtration.valueEqZero_6, (submoduleMatrixIsClosed _).1.zero⟩
  have hArtinLSeriesIdentity_3 : w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X') = boxSum Finset.univ x := by
    unfold PairMemDomUpperData.spanUniv_7 PairMemDomUpperData.spanUniv_2
    rfl
  rw [hArtinLSeriesIdentity_3, hcp, (ZeroFreeHalfPlane.zMod_8 overIndep_2 hx hy).2.2]
  have hT0Impl : 0 ≤ 100 / Real.sqrt sc.T := by positivity
  have htermImpl : ∀ k : σ × Fin N, conePairing (x k) (y k) ≤ 100 / Real.sqrt sc.T := by
    intro k
    by_cases hk : k.1 ∈ ch
    · have submoduleZMod_127 := (h₁ c hc w hw sc g S z separableInProof_20 (a k.1) (hF.tiles k.1) (q k.1) (hF.hCardBound k.1) (J k.1) (M k.1)
        (hM k.1) (cardInProof_128 k.1) (logInProof_165 k.1) (q' k.1) (hOneLeIffNeZeroIdentity_2 k.1 hk) (ζ' k.1 hk) (hζ' k.1 hk) (submoduleInProof_35 k.1) (hcop k.1 hk)
        (hSubmoduleEqBy_3 k.1 hk) (X₁ k) (E k) (X' k) (hVLeK k)).1
      have hxk : x k = (J k.1).Y fun o => X₁ k o + ((E k o).val : ZMod (q k.1)) +
          ((submoduleInProof_35 k.1 * (X' k o).val : ℕ) : ZMod (q k.1)) := by
        show (J k.1).Y (submoduleZMod_41 ch X₁ E X' k) = _
        congr 1
        funext o
        simp [submoduleZMod_41, hk]
      rw [hxk]
      simp only [hydef, if_pos hk]
      exact (le_abs_self _).trans submoduleZMod_127
    · simp only [hydef, if_neg hk, matrixEqZero]
      exact hT0Impl
  calc ∑ k, conePairing (x k) (y k) ≤ ∑ _k : σ × Fin N, 100 / Real.sqrt sc.T := Finset.sum_le_sum fun k _ => htermImpl k
    _ = 100 * ((Fintype.card σ * N : ℕ) : ℝ) / Real.sqrt sc.T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      ring

end ArtinLSeries.SqrtFrameTheory.TilesCoeFnMkTheory

end
