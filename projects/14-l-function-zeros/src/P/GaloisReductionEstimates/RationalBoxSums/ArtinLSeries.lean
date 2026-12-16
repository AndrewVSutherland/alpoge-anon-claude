module

public import P.WittLinearExtension.TeichmullerFibres.FromBlocksApplyBlocks
public import P.WittLinearExtension.TeichmullerFibres.MatrixLeCone
public import P.WittLinearExtension.TeichmullerFibres.DiagonalTransvection
public import P.ResidueConePoints.ProfileSpans.ExistsSubmoduleIndep
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.DisjointSdiffHframeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 Matrix ArtinLSeries.WittLinearExtension

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : SubmoduleZModCarrier W (m + 1)} {Z : Fin (r + 1) → MixedSampleSpace → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem submoduleMatrixGt_14 (hξ : LamGamCondition S U lam m ξ) (hZImpl : IsUniformLocal fun ω α => Z α ω) (x : WittVectorSubfieldCarrier p) (a) :
    IsFixedByStabilizer (fun ω α => Z α ω) (ξ Z (matrixInProof_53 r x) a) := by
  intro g hg
  rw [hξ.2.zMod_5 Z (matrixInProof_53 r x) _ g hZImpl
    (ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector (by rw [matrixEqOne_9]; exact isUnit_one))]
  have e : (fun α => moveVar g (Z α)) = Z := by
    funext α ω
    exact congrArg (fun F => F ω α) hg
  rw [e]

theorem coneLeMatrix_11 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hc : AntitoneCondition (m + 1) c) (hZImpl : IsUniformLocal fun ω α => Z α ω) (x : WittVectorSubfieldCarrier p) (B : FamElimInrDepNilData) {i : Fin (r + 1)}
    (mulLeAdd : ∀ l, l ≠ i → c l = 0) :
    -coneInProof_9 p (m + 1) (gam_2 c U) ≤ conePairing (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) (B.existsCharZeroIsAlgClosed W) := by
  classical
  set F : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => Z α ω with hArgIdentity
  set f := ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c) with hfdefImpl
  have hfix : IsFixedByStabilizer F f := submoduleMatrixGt_14 S hξ hZImpl x _
  obtain ⟨K, hK⟩ := hZImpl.1.locInProof B.g⁻¹
  have hd : Disjoint B.I (K \ B.I) := Finset.disjoint_sdiff
  have hsplit := LevelLift.arithmeticCondition_8 B.g hd
  have hneg : B.existsCharZeroIsAlgClosed W = (⟨B.g, K \ B.I⟩ : FamElimInrDepNilData).top W ⊞₂ (⟨B.g, B.I ∪ (K \ B.I)⟩ : FamElimInrDepNilData).existsCharZeroIsAlgClosed W :=
    (hsplit.topIdentity (W := W)).2.2
  have step₁ : conePairing f ((⟨B.g, K \ B.I⟩ : FamElimInrDepNilData).top W) +
      conePairing f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FamElimInrDepNilData).existsCharZeroIsAlgClosed W) ≤ conePairing f (B.existsCharZeroIsAlgClosed W) := by
    rw [hneg]
    exact matrixBound _ _ _
  have hloc : Loc (moveVar B.g (submoduleSize (K \ B.I))) := (locSubmoduleSize _).locInProof B.g
  have hMatrixNonneg_4 : SubmoduleMatrixSubmoduleSize ((⟨B.g, K \ B.I⟩ : FamElimInrDepNilData).top W) := by
    rw [FamElimInrDepNilData.topEqSubmoduleSize, locIdentity B.g (locSubmoduleSize _)]
    exact (submoduleMatrix_3 hloc).impMono hloc
  have step₂ : 0 ≤ conePairing f ((⟨B.g, K \ B.I⟩ : FamElimInrDepNilData).top W) := by
    have h := BlocksSumArrowEquivProdArrowTheory.zModGtMatrix S hU hUI ok hξ hc x
    exact matrixNonneg h.1 h.2 hZImpl hMatrixNonneg_4
  have hIs : (⟨B.g, B.I ∪ (K \ B.I)⟩ : FamElimInrDepNilData).Is (moveVar B.g (submoduleSize (B.I ∪ (K \ B.I)))) := by
    have h₀ : (FamElimInrDepNilData.cardLeMul (B.I ∪ (K \ B.I))).Is (submoduleSize (B.I ∪ (K \ B.I))) :=
      ExportDependsOnTheory.setoidIff.2 (setoidIdentity _)
    simpa [FamElimInrDepNilData.move, FamElimInrDepNilData.cardLeMul] using ExportDependsOnTheory.moveLoc h₀ B.g
  have hKL : K ⊆ B.I ∪ (K \ B.I) := fun k hk => by
    by_cases h : k ∈ B.I
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hk, h⟩)
  have key : ∀ ν ν' : MixedSampleSpace, submoduleSize (B.I ∪ (K \ B.I)) ν = submoduleSize (B.I ∪ (K \ B.I)) ν' →
      moveVar B.g⁻¹ F ν = moveVar B.g⁻¹ F ν' := by
    intro ν ν' hν
    have hSubmoduleSizeIdentity_4 : submoduleSize K ν = submoduleSize K ν' := funext fun k => congrFun hν ⟨k.1, hKL k.2⟩
    rw [← submoduleSizeIdentity hK ν, ← submoduleSizeIdentity hK ν', hSubmoduleSizeIdentity_4]
  have hLocEqBy_6 : IsDeterminedBy F (moveVar B.g (submoduleSize (B.I ∪ (K \ B.I)))) := by
    intro ω ω' hω
    calc F ω = moveVar B.g (moveVar B.g⁻¹ F) ω := by rw [zIdentity_4]
      _ = moveVar B.g⁻¹ F (B.g.1.symm ω) := rfl
      _ = moveVar B.g⁻¹ F (B.g.1.symm ω') := key _    _ hω
      _ = moveVar B.g (moveVar B.g⁻¹ F) ω' := rfl
      _ = F ω' := by rw [zIdentity_4]
  have hdiscInProof_2 : (⟨B.g, B.I ∪ (K \ B.I)⟩ : FamElimInrDepNilData).subringInProof_3 f := (hfix.mono hLocEqBy_6).on hIs.ge
  have hMatrixTop : conePairing f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FamElimInrDepNilData).top W) +
      conePairing f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FamElimInrDepNilData).existsCharZeroIsAlgClosed W) = 0 :=
    ((FamElimInrDepNilData.topInProof (W := W) _).sEqStep _).1 (FamElimInrDepNilData.topInProof_3 hdiscInProof_2)
  have insertOnePoint : IsUniformLocal (moveVar B.g (submoduleSize (B.I ∪ (K \ B.I)))) := (submoduleSize_4 _).locInProof B.g
  have hMatrixEqBy_16 : conePairing f ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FamElimInrDepNilData).top W) ≤ coneInProof_9 p (m + 1) (gam_2 c U) := by
    rw [hIs.top, matrixIdentity]
    obtain ⟨k, Y, hind, h₁, h₂⟩ := ZeroFreeHalfPlane.Cone.existsSubmoduleIndep insertOnePoint hZImpl hLocEqBy_6
    rw [leAntisymmSetoidBoundEq h₂ h₁]
    exact AntitoneConstUpdateRowSelfTheory.matrixLeCone S hU hUI ok hξ hc hZImpl x hind mulLeAdd
  linarith

def artinLSeries_74 (s : Finset (Fin (r + 1))) (c : Fin (r + 1) → ℕ → ℝ≥0) : Fin (r + 1) → ℕ → ℝ≥0 :=
  fun l k => if l ∈ s then c l k else 0

omit [NeZero p] [W.IsDense] in
theorem antitoneConditionArtinLSeries {n : ℕ} (hc : AntitoneCondition n c) (s : Finset (Fin (r + 1))) : AntitoneCondition n (artinLSeries_74 s c) := by
  refine ⟨fun l a b hab => ?_, fun l j hj => ?_⟩
  · by_cases h : l ∈ s
    · simpa [artinLSeries_74, h] using hc.1 l hab
    · simp [artinLSeries_74, h]
  · by_cases h : l ∈ s <;> simp [artinLSeries_74, h, hc.2 l j hj]

omit [NeZero p] [W.IsDense] in
theorem insertEqAdd_3 {n : ℕ} {j : Fin (r + 1)} {s : Finset (Fin (r + 1))} (hj : j ∉ s) :
    evalEqZero_2 n (artinLSeries_74 (insert j s) c) = evalEqZero_2 n (artinLSeries_74 {j} c) + evalEqZero_2 n (artinLSeries_74 s c) := by
  funext q
  simp only [evalEqZero_2, artinLSeries_74, Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : q.1 = j
  · subst h1
    simp [hj]
  · by_cases h2 : q.1 ∈ s <;> simp [h1, h2]

omit [NeZero p] [W.IsDense] in
theorem valueEqZero_1167 {n : ℕ} : ZeroFreeHalfPlane.Cone.eNNRealLeMetric p n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  unfold ZeroFreeHalfPlane.Cone.eNNRealLeMetric
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : ZeroFreeHalfPlane.aevalEqRange p ((0 : ℕ → ℝ → ℝ≥0) k) = 0 := by
    funext μ
    simp [ZeroFreeHalfPlane.aevalEqRange]
  rw [h]
  simp [weightMass]

omit [NeZero p] [W.IsDense] in
theorem coneIdentity_69 {n : ℕ} {j : Fin (r + 1)} {s : Finset (Fin (r + 1))} (hj : j ∉ s) :
    coneInProof_9 p n (gam_2 (artinLSeries_74 (insert j s) c) U) = coneInProof_9 p n (gam_2 (artinLSeries_74 {j} c) U) + coneInProof_9 p n (gam_2 (artinLSeries_74 s c) U) := by
  unfold coneInProof_9
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : l = j
  · subst h1
    have z₁ : gam_2 (artinLSeries_74 s c) U l = 0 := by
      funext k μ
      simp [gam_2, artinLSeries_74, hj]
    have z₂ : gam_2 (artinLSeries_74 (insert l s) c) U l = gam_2 (artinLSeries_74 {l} c) U l := by
      funext k μ
      simp [gam_2, artinLSeries_74]
    rw [z₁, z₂, valueEqZero_1167, add_zero]
  · have z₁ : gam_2 (artinLSeries_74 {j} c) U l = 0 := by
      funext k μ
      simp [gam_2, artinLSeries_74, h1]
    have z₂ : gam_2 (artinLSeries_74 (insert j s) c) U l = gam_2 (artinLSeries_74 s c) U l := by
      funext k μ
      simp [gam_2, artinLSeries_74, h1]
    rw [z₁, z₂, valueEqZero_1167, zero_add]

theorem coneLeMatrix_7 (hU : IsOpen U) (hUI : U ⊆ windowRange p) (ok : SubringLamCondition p (gam U) lam) (hξ : LamGamCondition S U lam m ξ)
    (hc : AntitoneCondition (m + 1) c) (hZImpl : IsUniformLocal fun ω α => Z α ω) (x : WittVectorSubfieldCarrier p) (B : FamElimInrDepNilData) :
    -coneInProof_9 p (m + 1) (gam_2 c U) ≤ conePairing (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) c)) (B.existsCharZeroIsAlgClosed W) := by
  have hframe : OrthonormalCondition (matrixInProof_53 r x) :=
    ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl.SubmoduleZModCondition_5.isUnitWittVector (by rw [matrixEqOne_9]; exact isUnit_one)
  have key : ∀ s : Finset (Fin (r + 1)), -coneInProof_9 p (m + 1) (gam_2 (artinLSeries_74 s c) U) ≤
      conePairing (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) (artinLSeries_74 s c))) (B.existsCharZeroIsAlgClosed W) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact coneLeMatrix_11 S hU hUI ok hξ (antitoneConditionArtinLSeries hc ∅) hZImpl x B (i := 0) fun l _ => by
        funext k
        simp [artinLSeries_74]
    | insert j s hj ih =>
      have h1 := coneLeMatrix_11 S hU hUI ok hξ (antitoneConditionArtinLSeries hc {j}) hZImpl x B (i := j) fun l hl => by
        funext k
        simp [artinLSeries_74, hl]
      have h2 := matrixBound (B.existsCharZeroIsAlgClosed W) (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) (artinLSeries_74 {j} c)))
        (ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) (artinLSeries_74 s c)))
      rw [matrixIdentity (B.existsCharZeroIsAlgClosed W), matrixIdentity (B.existsCharZeroIsAlgClosed W), matrixIdentity (B.existsCharZeroIsAlgClosed W)] at h2
      have haddImpl : ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) (artinLSeries_74 {j} c) + evalEqZero_2 (m + 1) (artinLSeries_74 s c)) =
          ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) (artinLSeries_74 {j} c)) ⊞₂ ξ Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) (artinLSeries_74 s c)) :=
        hξ.2.add Z (matrixInProof_53 r x) (evalEqZero_2 (m + 1) (artinLSeries_74 {j} c)) (evalEqZero_2 (m + 1) (artinLSeries_74 s c)) hZImpl hframe
      rw [insertEqAdd_3 hj, coneIdentity_69 hj, haddImpl]
      linarith
  have e : artinLSeries_74 Finset.univ c = c := by
    funext l k
    simp [artinLSeries_74]
  simpa [e] using key Finset.univ

end ArtinLSeries.ProjectiveLineCones.DisjointSdiffHframeTheory
