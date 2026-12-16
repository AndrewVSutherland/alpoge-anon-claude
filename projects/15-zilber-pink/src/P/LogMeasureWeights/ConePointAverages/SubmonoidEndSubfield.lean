module
public import P.LogMeasureWeights.ConePointAverages.ExistsLocDisjoint
public import P.LogMeasureWeights.ConePointAverages.CardGam
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.RenamingSubgroup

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

def submonoidEndSubfield_2 (G : Subgroup mixedRenamingGroup) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : MonotoneCharZeroCondition p W.M) (z : W.M.F) : ℝ :=
  𝔼 g : G, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p s) (t • ((g : mixedRenamingGroup) • z)) w

def submonoidEndSubfield (I₀ : Finset MixedAlphabetIndex) (G : Subgroup mixedRenamingGroup) [Fintype G] (s : OnePoint (ZMod p)) (t : ℝ≥0) (w : MonotoneCharZeroCondition p W.M)
    (θ : ℝ≥0) (u : W.M.F) : ℝ :=
  𝔼 g : G, submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p s) (t • (u ⊞₂ θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀))) w

variable {I₀ : Finset MixedAlphabetIndex} {G : Subgroup mixedRenamingGroup} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : MonotoneCharZeroCondition p W.M}

theorem unfoldMulExpect : IsGeodesicallyConcave (submonoidEndSubfield_2 G s t w) := by
  intro x y τ hτ
  unfold submonoidEndSubfield_2
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun g _ => ?_
  have hc := submonoidEnd.leOfTendstoOfTendstoConstMul w (onePointEmbedding (K := PrimeFieldClosure p) p s) (t • ((g : mixedRenamingGroup) • x)) (t • ((g : mixedRenamingGroup) • y)) τ hτ
  rw [IsCompleteCAT0.isometrySmulClosureEq (g : mixedRenamingGroup) x y hτ, RadialMetricAction.isometrySmulClosureEq t _ _ hτ]
  exact hc

theorem unfoldSimpRwEq {g : mixedRenamingGroup} (hg : g ∈ G) (z : W.M.F) : submonoidEndSubfield_2 G s t w (g • z) = submonoidEndSubfield_2 G s t w z := by
  unfold submonoidEndSubfield_2
  simp_rw [smul_smul]
  refine Fintype.expect_equiv (Equiv.mulRight ⟨g, hg⟩) _ _ fun h => ?_
  simp only [Equiv.coe_mulRight, Subgroup.coe_mul]

theorem subLeDist_23 (z z' : W.M.F) :
    submonoidEndSubfield_2 G s t w z - submonoidEndSubfield_2 G s t w z' ≤ t * radius w * dist z z' := by
  unfold submonoidEndSubfield_2
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * radius w * dist z z' : ℝ) := Finset.expect_le_expect fun g _ => by
        have h := submonoidEnd.subLeDist w (onePointEmbedding (K := PrimeFieldClosure p) p s) (t • ((g : mixedRenamingGroup) • z)) (t • ((g : mixedRenamingGroup) • z'))
        rw [RadialMetricAction.distIdentity, _root_.dist_smul] at h
        calc _ ≤ (t : ℝ) * dist z z' * radius w := h
          _ = _ := by ring
    _ = _ := Finset.expect_const Finset.univ_nonempty _

theorem liftBound_3 (z : W.M.F) : submonoidEndSubfield_2 G s t w z ≤ submonoidEndSubfield_2 G s t w (Lift.projInProof G z) := by
  haveI : Nonempty W.M.F := ⟨0⟩
  haveI : IsIsometricSMul G W.M.F := ⟨fun g => isometry_smul W.M.F (g : mixedRenamingGroup)⟩
  have hlip : LipschitzWith (t * (radius w).toNNReal) (submonoidEndSubfield_2 G s t w) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have h1 := subLeDist_23 (G := G) (s := s) (t := t) (w := w) a b
    have h2 := subLeDist_23 (G := G) (s := s) (t := t) (w := w) b a
    rw [dist_comm b a] at h2
    rw [Real.dist_eq, abs_sub_le_iff]
    push_cast
    rw [Real.coe_toNNReal _ (RadialMetricAction.valueNonneg w)]
    exact ⟨h1, h2⟩
  have hK : IsClosedConvexNonempty {y : W.M.F | submonoidEndSubfield_2 G s t w z ≤ submonoidEndSubfield_2 G s t w y} := by
    refine ⟨isClosed_le continuous_const hlip.continuous, fun x hx y hy τ hτ => ?_,
      ⟨z, show submonoidEndSubfield_2 G s t w z ≤ submonoidEndSubfield_2 G s t w z from le_rfl⟩⟩
    have hc := unfoldMulExpect (G := G) (s := s) (t := t) (w := w) x y τ hτ
    have ha := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hx) (sub_nonneg.2 hτ.2)
    have hb := mul_le_mul_of_nonneg_left (Set.mem_setOf_eq ▸ hy) hτ.1
    show submonoidEndSubfield_2 G s t w z ≤ _
    nlinarith
  have h0 : ∀ i ∈ (Finset.univ : Finset G), (0 : ℝ) ≤ 1 / Fintype.card G := fun _ _ => by positivity
  have h1 : ∑ _i ∈ (Finset.univ : Finset G), (1 / Fintype.card G : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hm := IsCompleteCAT0.kMembership_3 Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g : G => g • z) h0 h1 hK
    fun g _ => by
      show submonoidEndSubfield_2 G s t w z ≤ submonoidEndSubfield_2 G s t w ((g : mixedRenamingGroup) • z)
      rw [unfoldSimpRwEq g.2]
  rw [IsCompleteCAT0.univEqProj] at hm
  have hfix : MulAction.fixedPoints G W.M.F = {y | ∀ g ∈ G, g • y = y} := by
    ext y
    simp [MulAction.mem_fixedPoints, Subgroup.smul_def]
  rw [hfix] at hm
  exact hm

theorem subLeDist_13 (θ : ℝ≥0) (u u' : W.M.F) :
    submonoidEndSubfield I₀ G s t w θ u - submonoidEndSubfield I₀ G s t w θ u' ≤ t * radius w * dist u u' := by
  unfold submonoidEndSubfield
  rw [← Finset.expect_sub_distrib]
  calc _ ≤ 𝔼 _g : G, (t * radius w * dist u u' : ℝ) := Finset.expect_le_expect fun g _ => by
        set a := θ • ((g : mixedRenamingGroup) • negCoordinateFiltration W I₀)
        have h := submonoidEnd.subLeDist w (onePointEmbedding (K := PrimeFieldClosure p) p s) (t • (u ⊞₂ a)) (t • (u' ⊞₂ a))
        rw [RadialMetricAction.distIdentity] at h
        have h2 := RadialMetricAction.distBound u a u' a
        rw [dist_self, add_zero] at h2
        calc _ ≤ (t : ℝ) * dist (u ⊞₂ a) (u' ⊞₂ a) * radius w := h
          _ ≤ (t : ℝ) * dist u u' * radius w :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 t.2) (RadialMetricAction.valueNonneg w)
          _ = _ := by ring
    _ = _ := Finset.expect_const Finset.univ_nonempty _

theorem unfoldExpectCongrEq (hG : ∀ g ∈ G, moveVar g (submoduleSize I₀) = submoduleSize I₀) {u : W.M.F} (hu : IsFixedByStabilizer (submoduleSize I₀) u) (θ : ℝ≥0) :
    submonoidEndSubfield I₀ G s t w θ u = submonoidEndSubfield_2 G s t w (u ⊞₂ θ • negCoordinateFiltration W I₀) := by
  unfold submonoidEndSubfield submonoidEndSubfield_2
  refine Finset.expect_congr rfl fun g _ => ?_
  rw [smulCommEq (hG g g.2) hu θ]

end ZeroFreeHalfPlane
