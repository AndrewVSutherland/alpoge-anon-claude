module
public import P.ResidueConePoints.ProfileSpans.AddEqMin
public import P.ResidueConePoints.ProfileSpans.ExistsSubmoduleIndep
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : MixedSampleSpace → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : MixedSampleSpace → σ → ZMod (p ^ n)}

omit [W.IsDense] in
theorem submoduleMatrix_61 {Γ : Type} {Z : MixedSampleSpace → Γ} {x y : W.M.F} (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z y) : IsFixedByStabilizer Z (x ⊞₂ y) := by
  intro g hg
  rw [isometrySmulLipschitzWithEq, hx g hg, hy g hg]

theorem submoduleMatrixEqMatrix {Γ : Type} [Fintype Γ] {Z : MixedSampleSpace → Γ} (hZImpl : IsUniformLocal Z) {ι : Type} (u : ι → W.M.F) (l : List ι)
    (hl : ∀ i ∈ l, IsFixedByStabilizer Z (u i)) :
    IsFixedByStabilizer Z ((l.map u).foldr (· ⊞₂ ·) 0) ∧
      conePairing (entropyFiltration W Z) ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => conePairing (entropyFiltration W Z) (u i)).sum := by
  induction l with
  | nil => exact ⟨fun g _ => valueEqZero_4 g, by simp⟩
  | cons i l ih =>
    have hi := hl i (List.mem_cons_self ..)
    obtain ⟨h₁, h₂⟩ := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    refine ⟨submoduleMatrix_61 hi h₁, ?_⟩
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    rw [matrixIdentity_74 hZImpl hi h₁, h₂]

theorem sumLeMatrix (hA : ∀ α, MeasurableCondition n (A α)) (hF : IsUniformLocal F) (B : FamElimInrDepNilData) :
    -(∑ α, eNNRealLeMetric p n (A α)) ≤ conePairing (lNeCard S n A F) (B.existsCharZeroIsAlgClosed W) := by
  classical
  have hCoeffNeMemSupportIff_2 : ∀ α, IsUniformLocal fun ω => F ω α := fun α => ((iffCardSubmoduleIndep (E := fun α ω => F ω α)).1 hF).1 α
  obtain ⟨K, hK⟩ := hF.1.locInProof B.g⁻¹
  have hd : Disjoint B.I (K \ B.I) := Finset.disjoint_sdiff
  have hsplit := LevelLift.arithmeticCondition_8 B.g hd
  have hneg : B.existsCharZeroIsAlgClosed W = (⟨B.g, K \ B.I⟩ : FamElimInrDepNilData).top W ⊞₂ (⟨B.g, B.I ∪ (K \ B.I)⟩ : FamElimInrDepNilData).existsCharZeroIsAlgClosed W :=
    (hsplit.topIdentity (W := W)).2.2
  have step₁ : conePairing (lNeCard S n A F) ((⟨B.g, K \ B.I⟩ : FamElimInrDepNilData).top W) +
      conePairing (lNeCard S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FamElimInrDepNilData).existsCharZeroIsAlgClosed W) ≤ conePairing (lNeCard S n A F) (B.existsCharZeroIsAlgClosed W) := by
    rw [hneg]
    exact matrixBound _ _ _
  have hloc : Loc (moveVar B.g (submoduleSize (K \ B.I))) := (locSubmoduleSize _).locInProof B.g
  have hMatrixNonneg_4 : SubmoduleMatrixSubmoduleSize ((⟨B.g, K \ B.I⟩ : FamElimInrDepNilData).top W) := by
    rw [FamElimInrDepNilData.topEqSubmoduleSize, locIdentity B.g (locSubmoduleSize _)]
    exact (submoduleMatrix_3 hloc).impMono hloc
  have step₂ : 0 ≤ conePairing (lNeCard S n A F) ((⟨B.g, K \ B.I⟩ : FamElimInrDepNilData).top W) := by
    rw [matrixIdentity]
    refine le_trans ?_ (matrixBound_2 _ Finset.univ _)
    refine Finset.sum_nonneg fun α _ => ?_
    rw [matrixIdentity]
    exact valuePos_11 S (hA α) (hCoeffNeMemSupportIff_2 α) hMatrixNonneg_4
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
  have hdiscInProof_2 : (⟨B.g, B.I ∪ (K \ B.I)⟩ : FamElimInrDepNilData).subringInProof_3 (lNeCard S n A F) :=
    ((submoduleMatrix_15 S hA hF).mono hLocEqBy_6).on hIs.ge
  have hMatrixTop : conePairing (lNeCard S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FamElimInrDepNilData).top W) +
      conePairing (lNeCard S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FamElimInrDepNilData).existsCharZeroIsAlgClosed W) = 0 :=
    ((FamElimInrDepNilData.topInProof (W := W) _).sEqStep _).1 (FamElimInrDepNilData.topInProof_3 hdiscInProof_2)
  have insertOnePoint : IsUniformLocal (moveVar B.g (submoduleSize (B.I ∪ (K \ B.I)))) := (submoduleSize_4 _).locInProof B.g
  have hcoord : ∀ α, IsDeterminedBy (fun ω => F ω α) (moveVar B.g (submoduleSize (B.I ∪ (K \ B.I)))) :=
    fun α ω ω' h => congrFun (hLocEqBy_6 ω ω' h) α
  have hENNRealGt : ∀ α, conePairing (entropyFiltration W (moveVar B.g (submoduleSize (B.I ∪ (K \ B.I))))) (spanRange S n (A α) fun ω => F ω α) =
      eNNRealLeMetric p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := existsSubmoduleIndep insertOnePoint (hCoeffNeMemSupportIff_2 α) (hcoord α)
    rw [leAntisymmSetoidBoundEq h₂ h₁]
    exact matrixIdentity_72 S (hA α) (hCoeffNeMemSupportIff_2 α) hind
  have hMatrixEqBy_16 : conePairing (lNeCard S n A F) ((⟨B.g, B.I ∪ (K \ B.I)⟩ : FamElimInrDepNilData).top W) = ∑ α, eNNRealLeMetric p n (A α) := by
    rw [hIs.top, matrixIdentity]
    have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, IsFixedByStabilizer (moveVar B.g (submoduleSize (B.I ∪ (K \ B.I))))
        (spanRange S n (A α) fun ω => F ω α) :=
      fun α _ => ((spanRange_4 S (hA α)).eqv.aevalEqU (hCoeffNeMemSupportIff_2 α)).mono (hcoord α)
    have h := (submoduleMatrixEqMatrix insertOnePoint (fun α => spanRange S n (A α) fun ω => F ω α) _ hfix).2
    show conePairing _ (boxSum Finset.univ fun α => spanRange S n (A α) fun ω => F ω α) = _
    rw [boxSum, h, Finset.sum_map_toList]
    exact Finset.sum_congr rfl fun α _ => hENNRealGt α
  linarith

end ZeroFreeHalfPlane.Cone
