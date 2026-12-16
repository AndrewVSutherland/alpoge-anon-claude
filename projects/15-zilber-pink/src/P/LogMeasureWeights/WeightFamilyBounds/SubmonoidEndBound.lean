module
public import P.LogMeasureWeights.ConePointAverages.SubmonoidEndSubfield

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense]
variable {I₀ : Finset MixedAlphabetIndex} {G : Subgroup mixedRenamingGroup} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : MonotoneCharZeroCondition p W.M}

theorem addLeMid (hG : ∀ g ∈ G, moveVar g (submoduleSize I₀) = submoduleSize I₀) {η : ℝ} {u u' : W.M.F} (hu : DistSubmoduleSizeCondition I₀ η u)
    (hu' : DistSubmoduleSizeCondition I₀ η u') (θ : ℝ≥0) :
    (submonoidEndSubfield I₀ G s t w θ u + submonoidEndSubfield I₀ G s t w θ u') / 2 ≤
      submonoidEndSubfield I₀ G s t w θ (mid u u') + 2 * η * (t * radius w) := by
  have hfix : ∀ x : W.M.F, IsFixedByStabilizer (submoduleSize I₀) (projFixedByStabilizer (submoduleSize I₀) x) := fun x =>
    (projIdentity (submoduleMatrixIsClosed (submoduleSize I₀)).1 (submoduleMatrixIsClosed (submoduleSize I₀)).2 x).1
  set v := projFixedByStabilizer (submoduleSize I₀) u with hvdef
  set v' := projFixedByStabilizer (submoduleSize I₀) u' with withAbs
  have hvImpl : IsFixedByStabilizer (submoduleSize I₀) v := hfix u
  have hv' : IsFixedByStabilizer (submoduleSize I₀) v' := hfix u'
  have hm : IsFixedByStabilizer (submoduleSize I₀) (mid v v') :=
    (SmulBoxSpanDisjointUnionRightData.projIdentitySmul (submoduleMatrixIsClosed (submoduleSize I₀)).1 (submoduleMatrixIsClosed (submoduleSize I₀)).2).convex v hvImpl v' hv' (1 / 2)
      ⟨by norm_num, by norm_num⟩
  have hmid : mid v v' ⊞₂ θ • negCoordinateFiltration W I₀ = mid (v ⊞₂ θ • negCoordinateFiltration W I₀) (v' ⊞₂ θ • negCoordinateFiltration W I₀) := by
    have := midIdentity_8 (W := W) (hG 1 G.one_mem) hvImpl hv' θ
    simpa only [one_smul] using this
  have hc := unfoldMulExpect (G := G) (s := s) (t := t) (w := w) (v ⊞₂ θ • negCoordinateFiltration W I₀)
    (v' ⊞₂ θ • negCoordinateFiltration W I₀) (1 / 2) ⟨by norm_num, by norm_num⟩
  have h3 : (submonoidEndSubfield I₀ G s t w θ v + submonoidEndSubfield I₀ G s t w θ v') / 2 ≤
      submonoidEndSubfield I₀ G s t w θ (mid v v') := by
    rw [unfoldExpectCongrEq hG hvImpl θ, unfoldExpectCongrEq hG hv' θ, unfoldExpectCongrEq hG hm θ, hmid]
    have e : mid (v ⊞₂ θ • negCoordinateFiltration W I₀) (v' ⊞₂ θ • negCoordinateFiltration W I₀) =
        geodesicPoint (v ⊞₂ θ • negCoordinateFiltration W I₀) (v' ⊞₂ θ • negCoordinateFiltration W I₀) (1 / 2) := rfl
    rw [e]
    linarith
  have h1 := subLeDist_13 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ u v
  have h2 := subLeDist_13 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ u' v'
  have h4 := subLeDist_13 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ (mid v v') (mid u u')
  have h5 : dist (mid v v') (mid u u') ≤ (dist u v + dist u' v') / 2 := by
    rw [RadialMetricAction.midIdentity, RadialMetricAction.midIdentity, RadialMetricAction.distIdentity]
    have hb := RadialMetricAction.distBound v v' u u'
    rw [dist_comm v u, dist_comm v' u'] at hb
    have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [this]
    linarith
  have hL : 0 ≤ (t : ℝ) * radius w := mul_nonneg t.2 (valueNonneg w)
  have hη : 0 ≤ η := le_trans dist_nonneg hu
  have k1Impl := mul_le_mul_of_nonneg_left (show dist u v ≤ η from hu) hL
  have k2Impl := mul_le_mul_of_nonneg_left (show dist u' v' ≤ η from hu') hL
  have hu0 : dist u v ≤ η := hu
  have hValueEqZero_27 : dist u' v' ≤ η := hu'
  have k3 : (t : ℝ) * radius w * dist (mid v v') (mid u u') ≤ (t : ℝ) * radius w * η := by
    apply mul_le_mul_of_nonneg_left _ hL
    linarith
  nlinarith

theorem submoduleSizeLeAdd (hG : ∀ g ∈ G, moveVar g (submoduleSize I₀) = submoduleSize I₀) {η : ℝ} {u : W.M.F} (hu : DistSubmoduleSizeCondition I₀ η u)
    (e : ℝ≥0) :
    submonoidEndSubfield I₀ G s t w (1 / 2 + e) (u ⊞₂ (1 / 2 : ℝ≥0) • entropyFiltration W (submoduleSize I₀)) ≤
      submonoidEndSubfield I₀ G s t w e u + 2 * η * (t * radius w) := by
  have hfix : ∀ x : W.M.F, IsFixedByStabilizer (submoduleSize I₀) (projFixedByStabilizer (submoduleSize I₀) x) := fun x =>
    (projIdentity (submoduleMatrixIsClosed (submoduleSize I₀)).1 (submoduleMatrixIsClosed (submoduleSize I₀)).2 x).1
  set v := projFixedByStabilizer (submoduleSize I₀) u with hvdef
  have hvImpl : IsFixedByStabilizer (submoduleSize I₀) v := hfix u
  have e1 : submonoidEndSubfield I₀ G s t w (1 / 2 + e) (v ⊞₂ (1 / 2 : ℝ≥0) • entropyFiltration W (submoduleSize I₀)) =
      submonoidEndSubfield I₀ G s t w e v := by
    unfold submonoidEndSubfield
    refine Finset.expect_congr rfl fun g _ => ?_
    rw [submoduleSizeIdentity_9 (hG g g.2) hvImpl e]
  have h1 := subLeDist_13 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) (1 / 2 + e)
    (u ⊞₂ (1 / 2 : ℝ≥0) • entropyFiltration W (submoduleSize I₀)) (v ⊞₂ (1 / 2 : ℝ≥0) • entropyFiltration W (submoduleSize I₀))
  have h2 := subLeDist_13 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e v u
  have hd : dist (u ⊞₂ (1 / 2 : ℝ≥0) • entropyFiltration W (submoduleSize I₀)) (v ⊞₂ (1 / 2 : ℝ≥0) • entropyFiltration W (submoduleSize I₀)) ≤ dist u v := by
    have := RadialMetricAction.distBound u ((1 / 2 : ℝ≥0) • entropyFiltration W (submoduleSize I₀)) v ((1 / 2 : ℝ≥0) • entropyFiltration W (submoduleSize I₀))
    simpa using this
  have hL : 0 ≤ (t : ℝ) * radius w := mul_nonneg t.2 (valueNonneg w)
  have k1Impl := mul_le_mul_of_nonneg_left (le_trans hd hu) hL
  have k2Impl := mul_le_mul_of_nonneg_left (show dist v u ≤ η by rw [dist_comm]; exact hu) hL
  rw [e1] at h1
  nlinarith

theorem submonoidEndBound_3 (hG : ∀ g ∈ G, moveVar g (submoduleSize I₀) = submoduleSize I₀) {η : ℝ} {u : W.M.F} (hu : SubmoduleMatrixSubmoduleSize u)
    (hη : DistSubmoduleSizeCondition I₀ η u) (e : ℝ≥0) (hx : DistSubmoduleSizeCondition I₀ η (ArithmeticProofFramework.ResidueGeometry.aevalEqRange W e u))
    (hpr : dist (Lift.projInProof G (projFixedByStabilizer (submoduleSize I₀) u ⊞₂ e • negCoordinateFiltration W I₀)) (projFixedByStabilizer (submoduleSize I₀) (projFixedByStabilizer (submoduleSize I₀) u ⊞₂ e • negCoordinateFiltration W I₀)) ≤ η) :
    submonoidEndSubfield I₀ G s t w e u ≤ submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p s) (t • ArithmeticProofFramework.ResidueGeometry.aevalEqRange W e u) w + 5 * η * (t * radius w) := by
  have hfix : ∀ x : W.M.F, IsFixedByStabilizer (submoduleSize I₀) (projFixedByStabilizer (submoduleSize I₀) x) := fun x =>
    (projIdentity (submoduleMatrixIsClosed (submoduleSize I₀)).1 (submoduleMatrixIsClosed (submoduleSize I₀)).2 x).1
  set v := projFixedByStabilizer (submoduleSize I₀) u with hvdef
  have hvImpl : IsFixedByStabilizer (submoduleSize I₀) v := hfix u
  have hB : (FamElimInrDepNilData.cardLeMul I₀).Is (submoduleSize I₀) := ExportDependsOnTheory.setoidIff.2 (setoidIdentity I₀)
  have hCutEqMin : ArithmeticProofFramework.ResidueGeometry.aevalEqRange W e v = projFixedByStabilizer (submoduleSize I₀) (v ⊞₂ e • negCoordinateFiltration W I₀) := by
    rw [iocIdentity hB hvImpl e]
    simp [FamElimInrDepNilData.existsCharZeroIsAlgClosed, FamElimInrDepNilData.cardLeMul]
  have hcf : IsFixedByStabilizer (submoduleSize I₀) (ArithmeticProofFramework.ResidueGeometry.aevalEqRange W e v) := submoduleMatrix_35 (ExportDependsOnTheory.locSubmoduleSize I₀) hvImpl e
  have h5 : submonoidEndSubfield_2 G s t w (projFixedByStabilizer (submoduleSize I₀) (v ⊞₂ e • negCoordinateFiltration W I₀)) =
      submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p s) (t • ArithmeticProofFramework.ResidueGeometry.aevalEqRange W e v) w := by
    rw [← hCutEqMin]
    unfold submonoidEndSubfield_2
    have hg : ∀ g : G, (g : mixedRenamingGroup) • ArithmeticProofFramework.ResidueGeometry.aevalEqRange W e v = ArithmeticProofFramework.ResidueGeometry.aevalEqRange W e v :=
      fun g => hcf g (hG g g.2)
    simp only [hg]
    exact Finset.expect_const ⟨⟨1, G.one_mem⟩, Finset.mem_univ _⟩ _
  have h1 := subLeDist_13 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e u v
  have h2 := unfoldExpectCongrEq (s := s) (t := t) (w := w) hG hvImpl e
  have h3 := liftBound_3 (G := G) (s := s) (t := t) (w := w) (v ⊞₂ e • negCoordinateFiltration W I₀)
  have h4 := subLeDist_23 (G := G) (s := s) (t := t) (w := w) (Lift.projInProof G (v ⊞₂ e • negCoordinateFiltration W I₀))
    (projFixedByStabilizer (submoduleSize I₀) (v ⊞₂ e • negCoordinateFiltration W I₀))
  have h6Impl := submonoidEnd.subLeDist (ξ := w) (s := onePointEmbedding (K := PrimeFieldClosure p) p s) (z := t • ArithmeticProofFramework.ResidueGeometry.aevalEqRange W e v)
    (z' := t • ArithmeticProofFramework.ResidueGeometry.aevalEqRange W e u)
  rw [RadialMetricAction.distIdentity] at h6Impl
  have h8Impl : dist (ArithmeticProofFramework.ResidueGeometry.aevalEqRange W e v) (ArithmeticProofFramework.ResidueGeometry.aevalEqRange W e u) ≤ dist v u :=
    distBound_25 (IsFixedByStabilizer.impMono hvImpl (ExportDependsOnTheory.locSubmoduleSize I₀)) hu e
  have hL : 0 ≤ (t : ℝ) * radius w := mul_nonneg t.2 (valueNonneg w)
  have huv : dist u v ≤ η := hη
  have hValueNonneg_21 : 0 ≤ η := le_trans dist_nonneg huv
  have hvu : dist v u ≤ η := by rw [dist_comm]; exact huv
  have k1Impl := mul_le_mul_of_nonneg_left huv hL
  have k2Impl := mul_le_mul_of_nonneg_left hpr hL
  have k3 : (t : ℝ) * dist (ArithmeticProofFramework.ResidueGeometry.aevalEqRange W e v) (ArithmeticProofFramework.ResidueGeometry.aevalEqRange W e u) * radius w ≤
      (t : ℝ) * radius w * η := by
    have := mul_le_mul_of_nonneg_left (le_trans h8Impl hvu) hL
    nlinarith [valueNonneg w, t.2, dist_nonneg (x := ArithmeticProofFramework.ResidueGeometry.aevalEqRange W e v) (y := ArithmeticProofFramework.ResidueGeometry.aevalEqRange W e u)]
  nlinarith

end ZeroFreeHalfPlane
