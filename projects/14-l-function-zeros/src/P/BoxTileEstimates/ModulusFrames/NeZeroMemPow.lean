module
public import P.BoxTileEstimates.ModulusFrames.ZModNeZero
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.BoxTileEstimates.ModulusFrames.HexDifNeg
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.BoxTileEstimates.ModulusFrames.PowLeSubmodule
public import P.ResidueBoxFamilies.FamilyOperations.FamEqSpan
public import P.BoxTileEstimates.ModulusFrames.DistLeCard
public import P.BoxTileEstimates.ModulusFrames.IndepIffRationalPointEq
public import P.BoxTileEstimates.ModulusFrames.ZModSubmoduleGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.SqrtFrameTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

theorem neZeroMemPow (hH : NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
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
    ∀ (y : FamImpl w (∀ k : σ × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : MixedSampleSpace → ∀ k : σ × Fin N, ZMod (q k.1), IsUniformLocal X → w.IsHomogeneousSubalgebraCondition (y.Y X) R D o ∧
        dist (y.Y X) (w.spanUniv_7 N J fun k ω => X ω k) ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (submoduleInProof_35 : σ → ℕ) [∀ α, NeZero (submoduleInProof_35 α)], (∀ α ∈ ch, ∀ P ∈ sc.ω.S, Nat.Coprime (submoduleInProof_35 α) P) →
      (∀ α ∈ ch, (submoduleInProof_35 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c) ≤ q α) →
    ∀ (C : MixedSampleSpace → MatrixDimDimData N ch q submoduleInProof_35) (Z : MixedSampleSpace → finrankIdentityLowRange N ch q q'), IsUniformLocal (pairVariables C Z) →
      dist (projFixedByStabilizer Z (pre N ch q q' submoduleInProof_35 y (S ^ 10).toNNReal C Z))
          ((FamImpl.box (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toFamImpl)
            (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toFamImpl)).Y Z) ≤
        (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
  obtain ⟨c₀, hc₀⟩ := PrimeFiveProdAssocTheory.powLeSubmodule_3 hH
  refine ⟨c₀, ?_⟩
  intro c hc w hw sc g S z separableInProof_20 σ _ _ N a q Ω _ hLinearIndependentGt J M hM hLogEqBy_33 helpersInProof_2 ch q' _ h5 realInProof_54 ζ' hζ' y R D o ε hy
    hR1 hRT hD0 hbalanced hONonneg_2 ho hε0 hSubMemPow submoduleInProof_35 _ hcop hSubmoduleEqBy_3 C Z hAddLeZ_2
  obtain ⟨X₁, E, X', hU, hrm, logHeightInProof_10, hch, hoff⟩ := SqrtFrameTheory.zModIdentity_25 N ch q q' submoduleInProof_35 w C Z hAddLeZ_2
  set ρ : ℝ≥0 := (S ^ 10).toNNReal with hρ
  have hSBound_3 : (100 : ℝ) ≤ S := separableInProof_20.hOneLeZ.trans separableInProof_20.mulLeDim
  have hT : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have algebraMapInProof_148 : 1 ≤ ρ := by
    rw [hρ, ← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal (one_le_pow₀ (by linarith))
  have hδ : ∀ (k : σ × Fin N) (hk : k.1 ∈ ch),
      dist ((J k.1).Y (submoduleZMod_41 ch X₁ E X' k) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k)))
        ((ζ' k.1 hk).Y (X' k) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry (pairVariables (X₁ k) (E k))) ^ 2 ≤ 100 / Real.sqrt sc.T := by
    intro k hk
    have hUkImpl : IsUniformLocal (fun o => (X₁ k o, E k o, X' k o)) :=
      ((iffCardSubmoduleIndep (E := fun k o => (X₁ k o, E k o, X' k o))).1 hU).1 k
    have h1 := (hc₀ c hc w hw sc g S z separableInProof_20 (a k.1) (hLinearIndependentGt.tiles k.1) (q k.1) (hLinearIndependentGt.hCardBound k.1) (J k.1) (M k.1)
      (hM k.1) (hLogEqBy_33 k.1) (helpersInProof_2 k.1) (q' k.1) (h5 k.1 hk) (ζ' k.1 hk) (hζ' k.1 hk) (submoduleInProof_35 k.1) (hcop k.1 hk)
      (hSubmoduleEqBy_3 k.1 hk) (X₁ k) (E k) (X' k) hUkImpl).2 ρ algebraMapInProof_148
    have hrv : submoduleZMod_41 ch X₁ E X' k = fun o => X₁ k o + ((E k o).val : ZMod (q k.1)) +
        ((submoduleInProof_35 k.1 * (X' k o).val : ℕ) : ZMod (q k.1)) := by
      funext o
      simp only [submoduleZMod_41, if_pos hk]
    rw [hrv]
    exact h1
  have hprodImpl := NeZeroMeanTheory.distLeCard_26 J ζ' X₁ E X' hU ρ (by positivity) hδ
  have hidImpl := NeZeroMeanTheory.famEqSpan J ζ' Z X₁ E X' hU (fun k hk ω => (hch k hk ω).2.2) hoff
  have unitInProof_4 : IsUniformLocal (fun ω k => submoduleZMod_41 ch X₁ E X' k ω) := NeZeroMeanTheory.zModSubmoduleGt X₁ E X' hU
  have distInProof_13 := (hy (fun ω k => submoduleZMod_41 ch X₁ E X' k ω) unitInProof_4).2
  have hSubmoduleIdentity_148 : (fun o => SqrtFrameTheory.onePointSubfield_5 N ch q q' submoduleInProof_35 (C o, Z o)) = fun o k => submoduleZMod_41 ch X₁ E X' k o := by
    funext o k
    exact hrm k o
  have hpre : SqrtFrameTheory.pre N ch q q' submoduleInProof_35 y ρ C Z =
      y.Y (fun o k => submoduleZMod_41 ch X₁ E X' k o) ⊞₂ ρ • w.spanUniv_15 ch X₁ E := by
    unfold SqrtFrameTheory.pre
    rw [hSubmoduleIdentity_148, logHeightInProof_10]
  have hcan := NeZeroMeanTheory.indepIffRationalPointEq (w := w)
    (FamImpl.box (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toFamImpl)
      (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toFamImpl)) C Z hAddLeZ_2 ρ
  have hn0Impl : (0 : ℝ) ≤ ((Fintype.card σ * N : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq : (sc.T ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt sc.T)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le, Real.sqrt_eq_rpow, ← Real.rpow_neg hT.le]
    norm_num
  have hValueNonneg_28 : (100 : ℝ) ≤ S ^ 20 := hSBound_3.trans (le_self_pow₀ (by linarith) (by norm_num))
  have key : 100 / Real.sqrt sc.T ≤ (S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [mul_pow, hsq, ← pow_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hValueNonneg_28 (inv_nonneg.2 (Real.sqrt_nonneg _))
  have hB : 0 ≤ S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hT.le _)) (Real.sqrt_nonneg _)
  have h2 : dist (w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X') ⊞₂ ρ • w.spanUniv_15 ch X₁ E)
      ((boxSum Finset.univ fun k : σ × Fin N =>
        if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.spanUniv_15 ch X₁ E) ≤
      S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    refine (pow_le_pow_iff_left₀ dist_nonneg hB two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt hn0Impl]
    calc _ ≤ ((Fintype.card σ * N : ℕ) : ℝ) * (100 / Real.sqrt sc.T) := hprodImpl
      _ ≤ ((Fintype.card σ * N : ℕ) : ℝ) * (S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left key hn0Impl
      _ = _ := mul_comm _ _
  have h1 : dist (y.Y (fun o k => submoduleZMod_41 ch X₁ E X' k o) ⊞₂ ρ • w.spanUniv_15 ch X₁ E)
      (w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X') ⊞₂ ρ • w.spanUniv_15 ch X₁ E) ≤
      ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) :=
    (ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.distBound_18 _ _ _).trans distInProof_13
  calc dist (projFixedByStabilizer Z (SqrtFrameTheory.pre N ch q q' submoduleInProof_35 y ρ C Z))
        ((FamImpl.box (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toFamImpl)
          (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toFamImpl)).Y Z)
      = dist (projFixedByStabilizer Z (SqrtFrameTheory.pre N ch q q' submoduleInProof_35 y ρ C Z))
        (projFixedByStabilizer Z ((FamImpl.box (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toFamImpl)
          (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toFamImpl)).Y Z ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry C)) := by
        rw [hcan]
    _ ≤ dist (SqrtFrameTheory.pre N ch q q' submoduleInProof_35 y ρ C Z)
        ((FamImpl.box (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∈ ch} => (ζ' k.1.1 k.2).toFamImpl)
          (FamImpl.productSubmodules fun k : {k : σ × Fin N // k.1 ∉ ch} => (J k.1.1).toFamImpl)).Y Z ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry C) :=
        ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.distBound_12 Z _ _
    _ ≤ dist (y.Y (fun o k => submoduleZMod_41 ch X₁ E X' k o) ⊞₂ ρ • w.spanUniv_15 ch X₁ E)
          (w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X') ⊞₂ ρ • w.spanUniv_15 ch X₁ E) +
        dist (w.spanUniv_7 N J (submoduleZMod_41 ch X₁ E X') ⊞₂ ρ • w.spanUniv_15 ch X₁ E)
          ((boxSum Finset.univ fun k : σ × Fin N =>
            if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.spanUniv_15 ch X₁ E) := by
        rw [hpre, logHeightInProof_10, hidImpl]
        exact dist_triangle _ _ _
    _ ≤ ε * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) +
        S ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := add_le_add h1 h2
    _ = (ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by ring

end ArtinLSeries.SqrtFrameTheory
