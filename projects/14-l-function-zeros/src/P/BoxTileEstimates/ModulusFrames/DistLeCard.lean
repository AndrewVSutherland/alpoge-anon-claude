module

public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.BoxTileEstimates.ModulusFrames.SpanIdentity
public import P.BoxTileEstimates.ModulusFrames.ZModSubmoduleGt
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.EqvEqv
import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
import P.GaloisPrimeEstimates.ScaleParameters.SpanIdentity
import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.NeZeroMeanTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

variable {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' submoduleInProof_35 : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (submoduleInProof_35 α)]

theorem distLeCard_26 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α))
    (ζ' : ∀ α, α ∈ ch → NeZeroFamZModCellData w sc (q' α) (a α))
    (X₁ : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (E : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (submoduleInProof_35 k.1))
    (X' : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q' k.1)) (hU : IsUniformLocal (fun ω k => (X₁ k ω, E k ω, X' k ω)))
    (ρ : ℝ≥0) {δ : ℝ} (hValueNonneg : 0 ≤ δ)
    (hδ : ∀ (k : σ × Fin N) (hk : k.1 ∈ ch),
      dist ((J k.1).Y (submoduleZMod_41 ch X₁ E X' k) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k)))
        ((ζ' k.1 hk).Y (X' k) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k))) ^ 2 ≤ δ) :
    dist (w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X') ⊞₂ ρ • w.spanUniv_15 ch X₁ E)
        ((boxSum Finset.univ fun k : σ × Fin N =>
      if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.spanUniv_15 ch X₁ E) ^ 2 ≤
      ((Fintype.card σ * N : ℕ) : ℝ) * δ := by
  obtain ⟨hOneIdentity_15, ratFunc_84⟩ := iffCardSubmoduleIndep.mp hU
  have hSubmoduleConditionIdentity_5 : ∀ k, IsUniformLocal (X₁ k) := fun k => (LevelLift.indepGt_5 (hOneIdentity_15 k)).1
  have hIndepIffIdentity : ∀ k, IsUniformLocal (X' k) := fun k => (LevelLift.indepGt_5 (LevelLift.indepGt_5 (hOneIdentity_15 k)).2.1).2.1
  have hAsIdealIff : ∀ k, IsUniformLocal (pairVariables (X₁ k) (E k)) := fun k =>
    FamilyOperations.comapGt FamilyOperations.toFunInvFunMap_2 _
      (FamilyOperations.comapGt (FamilyOperations.uniqueApplySymmApply (Equiv.prodAssoc _ _ _).symm) _ (hOneIdentity_15 k))
  have hPU : IsUniformLocal (fun ω k => (X₁ k ω, E k ω)) :=
    FamilyOperations.comapGt (equivSubtypeEquivRightGt fun _ => FamilyOperations.toFunInvFunMap_2) _
      (FamilyOperations.comapGt (equivSubtypeEquivRightGt fun _ => FamilyOperations.uniqueApplySymmApply (Equiv.prodAssoc _ _ _).symm) _ hU)
  have aevalInProof_82 : ∀ k, IsUniformLocal (submoduleZMod_41 ch X₁ E X' k) :=
    (iffCardSubmoduleIndep.mp (zModSubmoduleGt (ch := ch) X₁ E X' hU)).1
  have hA : ∀ k, IsFixedByStabilizer (fun ω => (X₁ k ω, E k ω, X' k ω)) ((J k.1).Y (submoduleZMod_41 ch X₁ E X' k)) ∧
      ((J k.1).Y (submoduleZMod_41 ch X₁ E X' k)).firstMoment = 0 := fun k =>
    ⟨IsFixedByStabilizer.mono ((J k.1).fix _ (aevalInProof_82 k)) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [submoduleZMod_41, h.1, h.2.1, h.2.2],
      (J k.1).mean _ (aevalInProof_82 k)⟩
  have hB : ∀ k, IsFixedByStabilizer (fun ω => (X₁ k ω, E k ω, X' k ω))
      (if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ∧
      (if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)).firstMoment = 0 := by
    intro k
    split_ifs with h
    · exact ⟨IsFixedByStabilizer.mono ((ζ' k.1 h).fix _ (hIndepIffIdentity k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          exact e.2.2,
        (ζ' k.1 h).mean _ (hIndepIffIdentity k)⟩
    · exact ⟨IsFixedByStabilizer.mono ((J k.1).fix _ (hSubmoduleConditionIdentity_5 k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          exact e.1,
        (J k.1).mean _ (hSubmoduleConditionIdentity_5 k)⟩
  have hC : ∀ k, IsFixedByStabilizer (fun ω => (X₁ k ω, E k ω, X' k ω))
      (if k.1 ∈ ch then ρ • entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k)) else (0 : w.A.M.F)) ∧
      (if k.1 ∈ ch then ρ • entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k)) else (0 : w.A.M.F)).firstMoment = 0 := by
    intro k
    split_ifs with h
    · exact ⟨IsFixedByStabilizer.mono ((FamImpl.filterLocal (w := w) ρ).fix _ (hAsIdealIff k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          simp only [pairVariables, e.1, e.2.1],
        (FamImpl.filterLocal (w := w) ρ).mean _ (hAsIdealIff k)⟩
    · exact ⟨FamilyOperations.submoduleMatrix_41 _, FamilyOperations.valueEqZero_85⟩
  have hAC : ∀ k, IsFixedByStabilizer (fun ω => (X₁ k ω, E k ω, X' k ω))
      ((J k.1).Y (submoduleZMod_41 ch X₁ E X' k) ⊞₂
        (if k.1 ∈ ch then ρ • entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k)) else (0 : w.A.M.F))) ∧
      ((J k.1).Y (submoduleZMod_41 ch X₁ E X' k) ⊞₂
        (if k.1 ∈ ch then ρ • entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k)) else (0 : w.A.M.F))).firstMoment = 0 :=
    fun k => ⟨ShareDistSmulTheory.submoduleMatrixGt (hA k).1 (hC k).1, by rw [L2Filtration.addIdentity, (hA k).2, (hC k).2, add_zero]⟩
  have hBC : ∀ k, IsFixedByStabilizer (fun ω => (X₁ k ω, E k ω, X' k ω))
      ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
        (if k.1 ∈ ch then ρ • entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k)) else (0 : w.A.M.F))) ∧
      ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
        (if k.1 ∈ ch then ρ • entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k)) else (0 : w.A.M.F))).firstMoment = 0 :=
    fun k => ⟨ShareDistSmulTheory.submoduleMatrixGt (hB k).1 (hC k).1, by rw [L2Filtration.addIdentity, (hB k).2, (hC k).2, add_zero]⟩
  have hcell := spanIdentity_107 (w := w) (ch := ch) X₁ E hPU ρ
  have hArtinLSeriesIdentity_3 : w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X') =
      boxSum Finset.univ fun k : σ × Fin N => (J k.1).Y (submoduleZMod_41 ch X₁ E X' k) := rfl
  have submoduleValuationSubring := (zMod_8 ratFunc_84 (fun k => ⟨(hA k).2, (hA k).1⟩) (fun k => ⟨(hC k).2, (hC k).1⟩)).1
  have arithmeticConstantTuple := (zMod_8 ratFunc_84 (fun k => ⟨(hB k).2, (hB k).1⟩) (fun k => ⟨(hC k).2, (hC k).1⟩)).1
  rw [hcell, hArtinLSeriesIdentity_3, submoduleValuationSubring, arithmeticConstantTuple, distIdentity_25 w.A ratFunc_84 _ _ hAC hBC]
  calc ∑ k : σ × Fin N, dist ((J k.1).Y (submoduleZMod_41 ch X₁ E X' k) ⊞₂
          (if k.1 ∈ ch then ρ • entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k)) else (0 : w.A.M.F)))
        ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
          (if k.1 ∈ ch then ρ • entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k)) else (0 : w.A.M.F))) ^ 2
        ≤ ∑ _k : σ × Fin N, δ := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : k.1 ∈ ch
          · simp only [hk, ↓reduceIte, ↓reduceDIte]
            exact hδ k hk
          · have hr : submoduleZMod_41 ch X₁ E X' k = X₁ k := by
              funext ω
              simp only [submoduleZMod_41, hk, ↓reduceIte]
            simp only [hk, ↓reduceIte, ↓reduceDIte, hr, dist_self]
            norm_num
            exact hValueNonneg
      _ = ((Fintype.card σ * N : ℕ) : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]

end ArtinLSeries.NeZeroMeanTheory
