module

public import P.WittLinearExtension.DenseCores.SubmoduleZModCondition
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Below
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (asIdealIdentity setoidKer)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.MassActSubmoduleSystemChainData.IsDense
export _root_.ArithmeticProofFramework.GaussianGeometry.IsDense (dense)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.MassActSubmoduleSystemChainData.IsDense
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

structure Core {K : Type} [Field K] (W : GaussianGeometry K) where
  W' : GaussianGeometry K
  dense : W'.IsDense
  φ : W'.M.toSubmoduleSystem.Hom W.M.toSubmoduleSystem
  logLeNatAbs : ∀ (ι : Type) [Fintype ι] (S : W'.M.Sub ι), FiniteMassSubmoduleSystem.rank (M := W.M) (φ.app ι S) = FiniteMassSubmoduleSystem.rank S
  range : ∀ (ι : Type) [Fintype ι] (S : W.M.Sub ι), S ∈ Set.range (φ.app ι) ↔ S ∈ W.M.genClosure W.stepSubspaces ι
  F : ∀ x : PartitionPath MixedAlphabetIndex, x.IsFinitelySupportedFiltration → FiniteMassSubmoduleSystem.mapFiltration φ (logLeNatAbs Unit) (W'.F x) = W.F x
  g : ∀ (g : mixedRenamingGroup) (y : W'.M.F), FiniteMassSubmoduleSystem.mapFiltration φ (logLeNatAbs Unit) (g • y) = g • FiniteMassSubmoduleSystem.mapFiltration φ (logLeNatAbs Unit) y
attribute [instance] Core.dense

theorem coreInProof_6 {K : Type} [Field K] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (W : GaussianGeometry K) :
    Nonempty (Core W) := by
  obtain ⟨b, hb⟩ := asIdealIdentity W
  exact ⟨⟨b.cardIdentity, ⟨fun ι _ => b.cardIdentityEqUniv fun S => (hb ι).subset ⟨S, rfl⟩, hK⟩, b.φ, b.comapBound,
    fun ι _ S => Set.ext_iff.1 (hb ι) S, b.map_F, b.algebraMapIdentity_43⟩⟩
namespace Core
section Field
variable {K : Type} [Field K] {W : GaussianGeometry K} (c : Core W) {Γ : Type}
def evalEqZero_2 (y : c.W'.M.F) : W.M.F := FiniteMassSubmoduleSystem.mapFiltration c.φ (c.logLeNatAbs Unit) y
theorem isometryInProof : Isometry c.evalEqZero_2 := FiniteMassSubmoduleSystem.isometryCone _ _
theorem coneIdentityMatrixEq (x y : c.W'.M.F) : c.evalEqZero_2 (x ⊞₂ y) = c.evalEqZero_2 x ⊞₂ c.evalEqZero_2 y := FiniteMassSubmoduleSystem.coneIdentity _ _ x y
theorem isometryDistEqEq (t : ℝ≥0) (x : c.W'.M.F) : c.evalEqZero_2 (t • x) = t • c.evalEqZero_2 x := FiniteMassSubmoduleSystem.coneIdentity_2 _ _ t x
theorem valueEqZero_31 : c.evalEqZero_2 0 = 0 := FiniteMassSubmoduleSystem.coneEqZero _ _
theorem isometryDistEqEq_2 (x y : c.W'.M.F) : conePairing (c.evalEqZero_2 x) (c.evalEqZero_2 y) = conePairing x y ∧ radius (c.evalEqZero_2 x) = radius x :=
  ⟨FiniteMassSubmoduleSystem.matrixIdentity_43 _ _ x y, by simpa [radius, c.valueEqZero_31] using c.isometryInProof.dist_eq x 0⟩
theorem submoduleLocEq_2 (x : c.W'.M.F) : (c.evalEqZero_2 x).rankMeasure = x.rankMeasure ∧ (c.evalEqZero_2 x).firstMoment = x.firstMoment :=
  ⟨FiniteMassSubmoduleSystem.coneIdentity_3 _ _ x, FiniteMassSubmoduleSystem.coneIdentity_5 _ _ x⟩
theorem submoduleLocEq (g : mixedRenamingGroup) (x : c.W'.M.F) : c.evalEqZero_2 (g • x) = g • c.evalEqZero_2 x := c.g g x
theorem submoduleLocEq_3 (A : ℝ≥0) (x : c.W'.M.F) : c.evalEqZero_2 (x.truncate A) = (c.evalEqZero_2 x).truncate A :=
  FiniteMassSubmoduleSystem.coneIdentity_6 _ _ A x
theorem rangeStepEq {Z : MixedSampleSpace → Γ} (h : Loc Z) : c.evalEqZero_2 (entropyFiltration c.W' Z) = entropyFiltration W Z := c.F _ (setoidKer h)
theorem rangeIff_10 (y : W.M.F) : y ∈ Set.range c.evalEqZero_2 ↔ StepSubCondition W y := by
  refine ⟨?_, fun h => FiniteMassSubmoduleSystem.coneEqY c.φ (c.logLeNatAbs Unit) fun a => (c.range Unit _).2 (h a)⟩
  rintro ⟨x, rfl⟩ t
  exact (c.range Unit _).1 ⟨_, rfl⟩
theorem iffIsometryInjective (Z : MixedSampleSpace → Γ) (x : c.W'.M.F) : IsFixedByStabilizer Z (c.evalEqZero_2 x) ↔ IsFixedByStabilizer Z x :=
  forall_congr' fun g => imp_congr_right fun _ => by rw [← c.submoduleLocEq, c.isometryInProof.injective.eq_iff]
private theorem distIdentity_8 (x y : c.W'.M.F) : dist (c.evalEqZero_2 x) (c.evalEqZero_2 y) = dist x y :=
  c.isometryInProof.dist_eq x y
end Field
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} (c : Core W)
private theorem iffRangeIffDense {Γ : Type} {Z : MixedSampleSpace → Γ} {y : W.M.F} :
    SubmoduleMatrixCombCondition W Z y ↔ ∃ x, SubmoduleMatrixCombCondition c.W' Z x ∧ c.evalEqZero_2 x = y := by
  constructor
  · rintro ⟨hX, hF⟩
    obtain ⟨x, rfl⟩ := (c.rangeIff_10 _).2 hX
    exact ⟨x, ⟨fun t => by simp [GaussianGeometry.IsDense.dense], (c.iffIsometryInjective Z x).1 hF⟩, rfl⟩
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    exact ⟨(c.rangeIff_10 _).1 ⟨x, rfl⟩, (c.iffIsometryInjective Z x).2 hx⟩
private def combGram [NeZero p] {n η Λ} (𝒥 : ExpSymSubmoduleValuationSubringData c.W' n η Λ) : ExpSymSubmoduleValuationSubringData W n η Λ where
  comb E a := c.evalEqZero_2 (𝒥.comb E a)
  addIdentity_7 E a b h := by rw [𝒥.addIdentity_7 E a b h, c.coneIdentityMatrixEq]
  spanIdentityEq E t a h := by rw [𝒥.spanIdentityEq E t a h, c.isometryDistEqEq]
  gram E a b h := by rw [(c.isometryDistEqEq_2 _ _).1, 𝒥.gram E a b h]
  sub E i a h h0 := by rw [𝒥.sub E i a h h0]
  zMod_5 E a g h := by rw [← c.submoduleLocEq, 𝒥.zMod_5 E a g h]
  spanEqTop E E' a h h' hd := by rw [𝒥.spanEqTop E E' a h h' hd]
  mvPolynomialDvdAeval E a α γ β χ i hNeInProof h hl := by rw [𝒥.mvPolynomialDvdAeval E a α γ β χ i hNeInProof h hl]
  submoduleZMod_22 E Z κ a ϱ h hZImpl hLamBound_3 := by
    rw [← c.rangeStepEq hZImpl.2.1, ← c.isometryDistEqEq, ← c.coneIdentityMatrixEq, ← c.coneIdentityMatrixEq,
      𝒥.submoduleZMod_22 E Z κ a ϱ h hZImpl hLamBound_3]
  mass E a h := by rw [← c.rangeStepEq h.1, (c.isometryDistEqEq_2 _ _).1, 𝒥.mass E a h]
  submoduleZMod_40 E Z a h hZImpl := by rw [← c.rangeStepEq (h.1.evalEqZero hZImpl.2.1), (c.isometryDistEqEq_2 _ _).1, 𝒥.submoduleZMod_40 E Z a h hZImpl]
  yMembership E a _ := (c.rangeIff_10 _).1 ⟨_, rfl⟩
  prod E Z a b y y' h hZImpl hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.iffRangeIffDense.1 hy
    obtain ⟨x', hx', rfl⟩ := c.iffRangeIffDense.1 hy'
    rw [← c.coneIdentityMatrixEq, ← c.coneIdentityMatrixEq, c.distIdentity_8, c.distIdentity_8, c.distIdentity_8,
      𝒥.prod E Z a b x x' h hZImpl hx hx']
  pos E Z a y h hZImpl hy := by
    obtain ⟨x, hx, rfl⟩ := c.iffRangeIffDense.1 hy
    rw [(c.isometryDistEqEq_2 _ _).1]
    exact 𝒥.pos E Z a x h hZImpl hx
  moment E a k h := by
    rw [(c.submoduleLocEq_2 _).1, (c.isometryDistEqEq_2 _ 0).2]
    exact 𝒥.moment E a k h
  powDivisibility_3 E E' a ϱ h h' hLamBound_3 := by
    rw [c.distIdentity_8]
    exact 𝒥.powDivisibility_3 E E' a ϱ h h' hLamBound_3
  mean E a h := by rw [(c.submoduleLocEq_2 _).2, 𝒥.mean E a h]
  unit E a β h := by rw [𝒥.unit E a β h]
private theorem combGramIdentity [NeZero p] {n η Λ} (𝒥 : ExpSymSubmoduleValuationSubringData c.W' n η Λ) (l j E₁ E₂ s) :
    (c.combGram 𝒥).polynomialInProof_2 l j E₁ E₂ s = c.evalEqZero_2 (𝒥.polynomialInProof_2 l j E₁ E₂ s) := rfl
theorem zModEqComb [NeZero p] {n η Λ} (𝒥 : ExpSymSubmoduleValuationSubringData c.W' n η Λ) (h : 𝒥.SubmoduleZModCondition_2) :
    ∃ zetaInProof_4 : ExpSymSubmoduleValuationSubringData W n η Λ, zetaInProof_4.SubmoduleZModCondition_2 ∧
    ∀ {σ : Type} [Fintype σ] (E : σ → MixedSampleSpace → ZMod (p ^ n)) a, zetaInProof_4.comb E a = c.evalEqZero_2 (𝒥.comb E a) := by
  refine ⟨c.combGram 𝒥, fun l j E₁ E₂ N s hu hN => ?_, fun E a => rfl⟩
  obtain ⟨h₁, h₂⟩ := h l j E₁ E₂ N s hu hN
  have hh : ∀ z, frobeniusLimit p (N.map (onePointEmbedding p)) (fun v => c.evalEqZero_2 (z v)) (onePointEmbedding p s) =
      c.evalEqZero_2 (frobeniusLimit p (N.map (onePointEmbedding p)) z (onePointEmbedding p s)) := (appRangeCondition p _ · _ c.φ (c.logLeNatAbs Unit))
  simp only [combGramIdentity, ← c.isometryDistEqEq, hh, c.distIdentity_8]
  exact ⟨(c.isometryDistEqEq_2 _ 0).2 ▸ h₁, h₂⟩
end Core

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
