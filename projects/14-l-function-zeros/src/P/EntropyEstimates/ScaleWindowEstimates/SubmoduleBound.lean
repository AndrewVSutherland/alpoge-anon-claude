module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.RationalPointApproximation.FamilyOperations.PointsHy
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.ResidueGeometry.ResidueFamilies.ExistsSubIffIsRat
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

section Helpers

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private lemma distIdentity_108 (p : w.A.M.F) : radius p = dist p 0 := by
  rw [← distIdentity_4 (0 : w.A.M.F) p, xIdentity, dist_comm]

private lemma submoduleSizeEqZero : H (submoduleSize (∅ : Finset MixedAlphabetIndex)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset MixedAlphabetIndex)) → Fin (CoordinateAlphabet.size (n : MixedAlphabetIndex))),
      (eventProbability fun ω => submoduleSize (∅ : Finset MixedAlphabetIndex) ω = c) = 1 := by
    intro c
    have : (fun ω => submoduleSize (∅ : Finset MixedAlphabetIndex) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [eventProbability]
  simp [hs]

private lemma submoduleMatrix_52 {Γ : Type} (Z : MixedSampleSpace → Γ) : IsFixedByStabilizer Z (0 : w.A.M.F) := ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 Z

private lemma valueEqZero_738 (θ : ℝ≥0) : radius (aevalEqRange w.A.toGaussianGeometry θ (0 : w.A.M.F)) = 0 := by
  have hB : (FamElimInrDepNilData.cardLeMul (∅ : Finset MixedAlphabetIndex)).Is (submoduleSize (∅ : Finset MixedAlphabetIndex)) := by
    rw [ExportDependsOnTheory.setoidIff]
    ext a b
    unfold ArithmeticProofFramework.coordinatePartition
    exact Iff.rfl
  rw [iocIdentity hB (submoduleMatrix_52 _) θ]
  have hneg : radius (negCoordinateFiltration w.A.toGaussianGeometry (∅ : Finset MixedAlphabetIndex)) = 0 := by
    have h2 := (powEqSubmoduleSize (W := w.A.toGaussianGeometry) (∅ : Finset MixedAlphabetIndex)).2
    rw [submoduleSizeEqZero] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry (FamElimInrDepNilData.cardLeMul (∅ : Finset MixedAlphabetIndex)) = negCoordinateFiltration w.A.toGaussianGeometry ∅ := by
    simp [FamElimInrDepNilData.existsCharZeroIsAlgClosed, FamElimInrDepNilData.cardLeMul]
  refine le_antisymm ?_ (valueNonneg _)
  calc radius (projFixedByStabilizer (submoduleSize ∅) (0 ⊞₂ θ • FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry (FamElimInrDepNilData.cardLeMul ∅)))
      ≤ radius (0 ⊞₂ θ • FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry (FamElimInrDepNilData.cardLeMul (∅ : Finset MixedAlphabetIndex))) := Lift.distLeMulNNRealLe _ _
    _ ≤ radius (0 : w.A.M.F) + radius (θ • FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry (FamElimInrDepNilData.cardLeMul (∅ : Finset MixedAlphabetIndex))) :=
        ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.spanLeCard _ _
    _ = 0 := by rw [valueEqZero_8, valuationIdentity_3, hB', hneg]; simp

private lemma distBoundImpMonoLe (θ : ℝ≥0) {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {u : w.A.M.F} (hu : IsFixedByStabilizer Z u) :
    radius (aevalEqRange w.A.toGaussianGeometry θ u) ≤ radius u := by
  have h1 := distBound_25 (W := w.A.toGaussianGeometry) (hu.impMono hZImpl) ((submoduleMatrix_52 (w := w) Z).impMono hZImpl) θ
  have h2 := dist_triangle (aevalEqRange w.A.toGaussianGeometry θ u) (aevalEqRange w.A.toGaussianGeometry θ 0) 0
  rw [distIdentity_108, distIdentity_108]
  rw [← distIdentity_108 (aevalEqRange w.A.toGaussianGeometry θ 0), valueEqZero_738] at h2
  rw [← distIdentity_108 u] at h1 ⊢
  linarith

private lemma stepCondition_16 (R : ℝ) (hR : 0 ≤ R) : StepCondition (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [L2Filtration.stepEqBot, show -R ≤ 0 by linarith]
  · intro a ha
    simp [L2Filtration.stepEqBot, show ¬ a ≤ 0 by intro h; linarith]

private lemma finCasesMap : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

private lemma spanEqZero_17 {σ : Type} (s : Finset σ) : boxSum s (fun _ => (0 : w.A.M.F)) = 0 := by
  unfold boxSum
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, xIdentity]

private lemma spanLeSum {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    radius (boxSum s u) ≤ ∑ i ∈ s, radius (u i) := by
  have h := distBound_7 s u (fun _ => (0 : w.A.M.F))
  rw [spanEqZero_17] at h
  rw [distIdentity_108]
  simpa [← distIdentity_108] using h

private lemma addBound_202 {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ) (z : SpecAlgebraicClosureCarrier → FamImpl w Γ)
    {F : ℝ} (hz : ∀ v (X : MixedSampleSpace → Γ), IsUniformLocal X → radius ((z v).Y X) ≤ F) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    radius ((famInProof_3 ϖ R z).Y X) ≤ 3 * ((4 * F + 2 / ϖ) + 22 / ϖ) := by
  have h1 : FamilyOperations.CondSuccCondition (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (z (artinLSeriesFilter_2 i)))
      (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R fun _ => FamilyOperations.aevalIff) (4 * F + 2 / ϖ) := by
    refine FamilyOperations.CondSuccCondition.aevalEqAlgebraMap injectiveInProof_2 finCasesMap (by norm_num) hϖ R (fun i Y hY => ?_)
    show dist (padicIntDistinct (artinLSeriesFilter_2 i) • (z (artinLSeriesFilter_2 i)).Y Y) 0 ≤ 4 * F
    rw [← distIdentity_108, valuationIdentity_3]
    have hc : (padicIntDistinct (artinLSeriesFilter_2 i) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [padicIntDistinct, artinLSeriesFilter_2] <;> norm_num
    have hF := hz (artinLSeriesFilter_2 i) Y hY
    have h0 := valueNonneg ((z (artinLSeriesFilter_2 i)).Y Y)
    nlinarith [NNReal.coe_nonneg (padicIntDistinct (artinLSeriesFilter_2 i))]
  have h2 : FamilyOperations.CondSuccCondition (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R fun _ => (FamilyOperations.aevalIff : FamImpl w Γ)) FamilyOperations.aevalIff
      (2 * 0 + 22 / ϖ) := by
    refine FamilyOperations.addGt_10 injectiveInProof_2 finCasesMap (by norm_num) hϖ FamilyOperations.aevalIff (fun Y hY => ?_)
    exact ⟨0, stepCondition_16 _ (by positivity), by simp [FamilyOperations.aevalIff]⟩
  have e1 := h1 X hX
  have e2 := h2 X hX
  show radius ((3 : ℝ≥0) • (FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R _).Y X) ≤ _
  rw [valuationIdentity_3, distIdentity_108]
  have e3Impl := dist_triangle ((FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R fun i => FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (z (artinLSeriesFilter_2 i))).Y X)
    ((FamilyOperations.aevalEqAlgebraMap injectiveInProof_2 (1, 0) ϖ R fun _ => (FamilyOperations.aevalIff : FamImpl w Γ)).Y X) 0
  have : (FamilyOperations.aevalIff : FamImpl w Γ).Y X = 0 := rfl
  rw [this] at e2
  push_cast
  linarith

private lemma locGt_7 {Γ Δ : Type} {X : MixedSampleSpace → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (fun o => f (X o)) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun a b h => congrArg f (hI h)⟩

private lemma logCard_9 {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : SpecAlgebraicClosureCarrier) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) :
    radius ((famInProof (w := w) m v T).Y X) ≤ m * √(Real.log (Fintype.card Γ)) := by
  show radius (boxSum (Finset.range m) fun i => entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X o))) ≤ _
  refine (spanLeSum _ _).trans ?_
  have hi : ∀ i, radius (entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X o))) ≤ √(Real.log (Fintype.card Γ)) := by
    intro i
    have hl := locGt_7 hX.1 (fun x => artinLSeriesFilter_3 v i (T x))
    rw [← Real.sqrt_sq (valueNonneg _), radius_sq_entropyFiltration_eq_entropy hl]
    apply Real.sqrt_le_sqrt
    rw [← IsUniformLocal.H hX]
    exact logIdentityCardBoundLe hX.1 (fun a b h => by simp [h])
  calc ∑ i ∈ Finset.range m, radius (entropyFiltration w.A.toGaussianGeometry fun o => artinLSeriesFilter_3 v i (T (X o)))
      ≤ ∑ _i ∈ Finset.range m, √(Real.log (Fintype.card Γ)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * √(Real.log (Fintype.card Γ)) := by simp

private lemma cardLeIcc {κ m N : ℕ} [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (hinj : Function.Injective (matrixInProof_47 𝓔 N))
    {qInProof : ℝ} (matrixInProof_955 : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) (h0 : 0 ≤ qInProof) :
    (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) ≤ (2 * qInProof + 1) ^ (κ * (m + 1)) := by
  set M : ℤ := ⌊qInProof⌋ with hM
  have hmem : ∀ x α, matrixInProof_47 𝓔 N x α ∈ Finset.Icc (-M) M := by
    intro x α
    have h := abs_le.mp (matrixInProof_955 x α)
    rw [Finset.mem_Icc]
    constructor
    · have : -(matrixInProof_47 𝓔 N x α) ≤ M := Int.le_floor.mpr (by push_cast; linarith)
      linarith
    · exact Int.le_floor.mpr h.2
  let f : CoeffEvalCondition 𝓔 N → (matrixInProof_2 κ m → ↥(Finset.Icc (-M) M)) := fun x α => ⟨matrixInProof_47 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrFun hxy α
    simpa [f] using congrArg Subtype.val this
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have hM0Impl : 0 ≤ M := Int.floor_nonneg.mpr h0
  have naturalInProof_41 : (M : ℝ) ≤ qInProof := Int.floor_le qInProof
  have hcard : Fintype.card (matrixInProof_2 κ m) = κ * (m + 1) := by simp [matrixInProof_2]
  rw [hcard] at hc
  calc (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) ≤ (((M + 1 - -M).toNat ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((2 * M + 1 : ℤ) : ℝ) ^ (κ * (m + 1)) := by
        push_cast
        congr 1
        have : (M + 1 - -M).toNat = ((2 * M + 1 : ℤ)).toNat := by ring_nf
        rw [this]
        have h2 : (0 : ℤ) ≤ 2 * M + 1 := by omega
        rw [show (((2 * M + 1).toNat : ℕ) : ℝ) = (((2 * M + 1).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg h2]
        push_cast
        ring
    _ ≤ (2 * qInProof + 1) ^ (κ * (m + 1)) := by
        have hMaxEqLeMaxRight_2 : (0 : ℝ) ≤ M := by exact_mod_cast hM0Impl
        apply pow_le_pow_left₀ (by push_cast; linarith)
        push_cast; linarith

end Helpers

theorem submoduleBound_63 : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      0 ≤ FamilyOperations.submoduleInProof_46 (mulNotMemNonunits (w := w) 𝓔 N ϖ R) ∧ FamilyOperations.submoduleInProof_46 (mulNotMemNonunits (w := w) 𝓔 N ϖ R) * ResidueFamilyEstimates.oneInProof sc 6 ≤ 1 := by
  refine ⟨0, 2916, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS 𝓔 hinj qInProof matrixInProof_955 differentiableOnEqExp R hR1 hR2Impl
  by_cases hX : ∃ X : MixedSampleSpace → CoeffEvalCondition 𝓔 N, IsUniformLocal X
  · obtain ⟨X, hXLeExp⟩ := hX
    rw [FamilyOperations.submoduleIdentity_5 _ X hXLeExp]
    refine ⟨valueNonneg _, ?_⟩
    have hT := sc.tEqLeSelfPowLe
    have hΘ := hS.leTransLe
    have hβ : (100 : ℝ) ≤ g.β := by
      have hw := hE.logBound.2.2.2.1
      have : sc.T ≤ sc.T ^ 2916 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have realInProof_154 : (40 : ℝ) ≤ ϖ := by
      rw [hS.hExpIdentity]
      have : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.hValuePos_2; positivity)
      nlinarith
    have hNNRealIdentity_2 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
    have hOneStrictBound_3 : 1 ≤ κ := by
      rw [hS.hPowIdentity]
      exact Nat.one_le_iff_ne_zero.mpr (by
        have := hS.ε_pos
        exact (Nat.ceil_pos.mpr (by positivity)).ne')
    have hR0Impl : 0 ≤ qInProof :=
      le_trans (abs_nonneg _) (matrixInProof_955 (X (Classical.arbitrary MixedSampleSpace)) (⟨0, hOneStrictBound_3⟩, 0))
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
    have hκ : (κ : ℝ) ≤ Θ := hS.realInProof_6
    have hLogIdentity_3 : Real.log (2 * qInProof + 1) ≤ 2 * Θ ^ 2 := by
      rcases le_or_gt qInProof 1 with h1 | h1
      · have : Real.log (2 * qInProof + 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
        have h3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith
        nlinarith
      · have h3 : Real.log (2 * qInProof + 1) ≤ Real.log 3 + Real.log qInProof := by
          rw [← Real.log_mul (by norm_num) (by linarith)]
          exact Real.log_le_log (by linarith) (by linarith)
        have h4 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith
        nlinarith
    have hcardpos : (0 : ℝ) < Fintype.card (CoeffEvalCondition 𝓔 N) := by
      have : Nonempty (CoeffEvalCondition 𝓔 N) := ⟨X (Classical.arbitrary MixedSampleSpace)⟩
      exact_mod_cast Fintype.card_pos
    have hL : Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ 4 * Θ ^ 4 := by
      have hc := cardLeIcc 𝓔 hinj matrixInProof_955 hR0Impl
      have h1 : Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * qInProof + 1) := by
        rw [← Real.log_pow]
        exact Real.log_le_log hcardpos hc
      have h2 : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
        push_cast
        nlinarith
      have h3 : 0 ≤ Real.log (2 * qInProof + 1) := Real.log_nonneg (by linarith)
      calc Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * qInProof + 1) := h1
        _ ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul h2 hLogIdentity_3 h3 (by positivity)
        _ = 4 * Θ ^ 4 := by ring
    have hsq : √(Real.log (Fintype.card (CoeffEvalCondition 𝓔 N))) ≤ 2 * Θ ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hF : ∀ v (Y : MixedSampleSpace → CoeffEvalCondition 𝓔 N), IsUniformLocal Y → radius ((famInProof (w := w) m v (matrixInProof_47 𝓔 N)).Y Y) ≤ 2 * Θ ^ 3 := by
      intro v Y hY
      refine (logCard_9 v (matrixInProof_47 𝓔 N) Y hY).trans ?_
      calc (m : ℝ) * √(Real.log (Fintype.card (CoeffEvalCondition 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
            mul_le_mul hm hsq (Real.sqrt_nonneg _) (by linarith)
        _ = 2 * Θ ^ 3 := by ring
    have hH := addBound_202 hNNRealIdentity_2 R (fun v => famInProof (w := w) m v (matrixInProof_47 𝓔 N)) hF X hXLeExp
    have hCutEqMin : radius ((mulNotMemNonunits (w := w) 𝓔 N ϖ R).Y X) ≤ radius ((MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R).Y X) :=
      distBoundImpMonoLe _ hXLeExp.1 ((MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R).fix X hXLeExp)
    have hb : radius ((mulNotMemNonunits (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
      have zModCastHom_3 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
        rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
        linarith
      have : radius ((MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R).Y X) ≤ 3 * ((4 * (2 * Θ ^ 3) + 2 / ϖ) + 22 / ϖ) := hH
      have hPowEqLeTrans : 1 ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
      have h4 : Θ ^ 4 = Θ * Θ ^ 3 := by ring
      have h5 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by linarith)
      linarith
    have hpowImpl := hS.hPowBound_7
    have hT0Impl : 0 < sc.T := by linarith
    have hFrameIdentity_4 : 0 ≤ Θ := by linarith
    have hkeyImpl : Θ ^ 4 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) := by
      have h1 : (Θ ^ 2916 : ℝ) ^ ((1 / 3 : ℝ) ^ 6) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) :=
        Real.rpow_le_rpow (by positivity) hpowImpl (by positivity)
      have h2 : (Θ ^ 2916 : ℝ) ^ ((1 / 3 : ℝ) ^ 6) = Θ ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4,
          show ((2916 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 6 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h2] at h1
      exact h1
    have hErrBound : ResidueFamilyEstimates.oneInProof sc 6 = (sc.T ^ ((1 / 3 : ℝ) ^ 6))⁻¹ := by
      unfold ResidueFamilyEstimates.oneInProof
      rw [Real.rpow_neg hT0Impl.le]
    have hUnfoldIdentity_2 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
      unfold ResidueFamilyEstimates.oneInProof
      positivity
    calc radius ((mulNotMemNonunits (w := w) 𝓔 N ϖ R).Y X) * ResidueFamilyEstimates.oneInProof sc 6 ≤ Θ ^ 4 * ResidueFamilyEstimates.oneInProof sc 6 :=
          mul_le_mul_of_nonneg_right hb hUnfoldIdentity_2
      _ ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) * ResidueFamilyEstimates.oneInProof sc 6 := mul_le_mul_of_nonneg_right hkeyImpl hUnfoldIdentity_2
      _ = 1 := by rw [hErrBound, mul_inv_cancel₀ (by positivity)]
  · simp [FamilyOperations.submoduleInProof_46, hX]

end ArtinLSeries.Filter
