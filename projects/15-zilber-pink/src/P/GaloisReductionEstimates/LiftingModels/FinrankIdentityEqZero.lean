module

public import P.GaloisReductionEstimates.LiftingModels.XLeExp

import P.GaloisReductionEstimates.LiftingModels.RangeRenamingOnePoint

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (matrixBound_58 coneSmul smulBoxIdentityGe coneIdentity matrixIdentity_20 isometryCone_2)
export _root_.ArithmeticProofFramework.ResidueGeometry (coneIdentity_2 coneEqZero)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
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

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

namespace IsDenseAtTopTheory

variable {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {Γ : Type} [Group Γ] (a : ResidueGeometry.Action Γ M) (g : Γ)

theorem matrixIdentity_111 (x y : M.F) : conePairing (a.smul g x) (a.smul g y) = conePairing x y := matrixIdentity_20 _ _ x y

theorem rangeGt_3 : SmulBoxClosedConeData {x : M.F × M.F | a.smul g x.1 = x.2} := by
  refine ⟨coneEqZero _ _, fun c x x' (hx : a.smul g x = x') => hx ▸ coneIdentity_2 _ _ c x,
    fun x x' y y' (hx : a.smul g x = x') (hy : a.smul g y = y') => hx ▸ hy ▸ coneIdentity _ _ x y,
    isClosed_eq ((isometryCone_2 _ _).continuous.comp continuous_fst) continuous_snd,
    fun N z z' s hz => (appRangeCondition p _ _ _ (a.hom g) (a.rank_hom_app g Unit)).symm.trans
      (rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => ?_)⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvImpl
  rw [Function.leftInverse_invFun (onePointEmbedding p).injective]
  exact hz w hw

end IsDenseAtTopTheory

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

namespace LiftingModel

variable (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : IsBoundedWeight p γ)

open IsDenseAtTopTheory

include h hG

theorem atTopOnePointEq (g : stableGLModPow p j) {c : eventuallyFixingGL p} (hc : ∀ a, c.1 (reduceModP a) = reduceModP (g.1 a)) {d : FpSpace p}
    (hd : d ≠ 0) :
    O.T.b.smul g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have hcd : c.1 d ≠ 0 := fun h0 => hd (c.1.injective (h0.trans (map_zero _).symm))
  rw [O.F_one_eq_low _ hd, O.F_one_eq_low _ hcd, O.T.act_low g _ (rangeRenamingOnePoint_2 h hG d)]
  refine (O.T.lowIdentity_2 (rangeRenamingOnePoint_2 h hG (c.1 d)) ?_).symm
  filter_upwards [stableGL.atTopSubgroup g, submoduleBound_6 d] with n hn hB
  rw [subgroupZModEqMatrixZMod, matrixZModEqOnePoint h hG hB hn]
  intro a
  rw [← hc a, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr fun r => by rw [← map_smul, c.1.injective.eq_iff]

theorem stepEqPowBoundEq {g : stableGLModPow p j} {i : ℕ} (hg : stableGL.ActsBelow g i) {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ)
    (hi : FinsuppSingleCondition_2 p i φ) : O.T.b.smul g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, hy⟩ := existsDisjointRangeImage h hG hφ hi
  rw [O.H_one_eq_embed φ hφ, O.T.stepEq, subgroupZModEqMatrixZMod, hy _ _ (renamingMatrixZMod evenEmbedding powBoundInProof_21 hg) hI.symm]

theorem matrixNonneg_26 (g : stableGLModPow p j) (i : ℕ) {d : FpSpace p} (hd : d ≠ 0) :
    0 ≤ conePairing (O.lowRange g i) (O.Z.F 1 d) := by
  have hLe_48 := matrixConditionSubmoduleZMod h hG (zModNeZero g i)
  have hw := powEqMul_5 h hG (zModNeZero g i)
  have key : ∀ᶠ n in atTop, dist (columnBoxSum G g ((Finset.range n).erase i)) (coordBoxSum G n) = √(j * windowMass η) ∧
      dist (columnBoxSum G g ((Finset.range n).erase i)) (subspaceFiltration G (Submodule.span (ZMod p) {d}) n) ≤
        √(Real.log p + j * windowMass η) := by
    filter_upwards [rangeRenamingEqSubmoduleZMod h hG g i, stableGL.atTopSubgroup g, eventually_gt_atTop i,
      submoduleBound_6 d] with n hV hn hi hB
    set x := columnBoxSum G g ((Finset.range n).erase i)
    have h0 : conePairing (G.up (j + 1) (evenForm (column g i))) x = 0 := matrixEqZero_8 hLe_48.1 (subringInProof_62 hLe_48.2) (eraseInProof h hG g i _)
    have hxx : radius x ^ 2 = n * (j * windowMass η) - j * windowMass η := by
      have hVV := matrixEqMul_4 h hG (G := G) n; rw [matrixEqPow, hV, powEqMatrix, h0, hw] at hVV; linarith
    have hxV : conePairing x (coordBoxSum G n) = radius x ^ 2 := by
      rw [hV, (smulBoxIdentityGe (G.up (j + 1) (evenForm (column g i))) x).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
        ⟨0, 1, by simp⟩, matrixIdentity, h0, matrixEqPow, zero_add]
    have hsum : (n - 1 : ℝ) * (j * windowMass η) ≤ conePairing (subspaceFiltration G (Submodule.span (ZMod p) {d}) n) x := by
      refine le_trans (le_of_eq ?_) (matrixBound_2 _ _ _)
      rw [Finset.sum_congr rfl fun l hl => matrixEqMul_3 h hG hB (zModNeZero g l)
        (hn.2 l (Finset.mem_range.1 (Finset.mem_of_mem_erase hl))), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
        Nat.cast_pred (by omega)]
    refine ⟨?_, Real.le_sqrt_of_sq_le (by rw [integrableOnEqIoi, hxx, onePointEqLog h hG hd hB, matrixIdentity]; linarith)⟩
    rw [← Real.sqrt_sq dist_nonneg, integrableOnEqIoi, hxV, ← matrixEqPow (coordBoxSum G n), matrixEqMul_4 h hG]
    congr 1; linarith
  have hwn : 0 ≤ j * windowMass η := hw ▸ sq_nonneg _
  have hsq := pow_le_pow_left₀ dist_nonneg (show dist (O.lowRange g i) _ ≤ _ from O.F_one_eq_low d hd ▸
    O.T.distLeR_4 (rangeRenamingGtRange h hG g i) (rangeRenamingOnePoint_2 h hG d) (key.mono fun _ hn => hn.2)) 2
  rw [integrableOnEqIoi, show radius (O.lowRange g i) = _ from O.T.powEqFinrank_2 (rangeRenamingGtRange h hG g i)
    (key.mono fun _ hn => hn.1), O.powEqLog_2 h hG hd, Real.sq_sqrt hwn,
    Real.sq_sqrt (by positivity)] at hsq
  linarith

include hγ

theorem actEqMove (g : stableGLModPow p j) {a : VectorModPow p j} (ha : reduceModP a ≠ 0) :
    O.T.b.smul g (O.Z.F γ (reduceModP a)) = O.Z.F γ (reduceModP (g.1 a)) := by
  obtain ⟨c, hc⟩ := filterIdentity_2 g
  obtain ⟨n, hn⟩ := (stableGL.atTopSubgroup g).exists
  have hcone := O.Z.toLinearMapMembership O.Z (rangeGt_3 O.T.b g) c n ?_ ?_ hγ
  · exact hc a ▸ hcone.1 (reduceModP a) ha
  · exact fun d hd => O.atTopOnePointEq h hG g hc (by rintro rfl; exact hd (by simp [IsSupportedBelow]))
  · intro φ hφ hoverImpl
    show O.T.b.smul g (O.Z.H 1 φ) = O.Z.H 1 (φ ∘ₗ c.1.symm.toLinearMap)
    rw [toLinearMapIdentity_2 hn hc hoverImpl]
    exact O.stepEqPowBoundEq h hG hn hφ hoverImpl

theorem matrixNonneg_25 {i : ℕ} {u : W.M.F} (hu : RenamingDisjointCondition (coordIndices (p ^ (j + 1)) evenEmbedding i) u)
    (hz : ∀ d, ¬ IsSupportedBelow p i d → ∀ᶠ n in atTop,
      conePairing (coordBoxSum G n) u ≤ conePairing (subspaceFiltration G (Submodule.span (ZMod p) {d}) n) u)
    {d : FpSpace p} (hd : d ≠ 0) : 0 ≤ conePairing (O.Z.F γ d) (O.embed u) := by
  have hcone := O.Z.coneImpl (matrixBound_58 O.T.mass (O.embed u)) i ?_ ?_ hγ
  · rw [matrixIdentity]; exact hcone.1 d hd
  · exact fun d' hd' =>
      O.matrixNonneg_6 h hG (by rintro rfl; exact hd' (by simp [IsSupportedBelow])) (hz d' hd')
  · intro φ hφ hoverImpl
    show 0 ≤ conePairing (O.embed u) (O.Z.H 1 φ)
    rw [O.H_one_eq_embed φ hφ]
    obtain ⟨I, hdisj, hlive⟩ := existsDisjointRangeImage h hG hφ hoverImpl
    have h0 : conePairing u (hyperplaneFiltration D η l G φ) = 0 :=
      (matrixIdentity _ _).trans (matrixEqZero_6 hdisj.symm (matrixConditionEqImage h hG hφ).1 hlive hu)
    exact h0 ▸ O.matrixBound_8 u (hyperplaneFiltration D η l G φ)

theorem aIdentity {i : ℕ} {u : W.M.F} (hu : IsFixedByStabilizer (submoduleSize (coordIndices (p ^ (j + 1)) evenEmbedding i)) u) {d : FpSpace p}
    (hd : d ≠ 0) :
    0 ≤ conePairing (O.Z.F γ d) (O.embed u) := by
  refine O.matrixNonneg_25 h hG hγ (hu.renamingZIdentity (dependsOnSubmoduleSize _)) (fun d' hd' => ?_) hd
  obtain ⟨a, rfl⟩ := zModEqD (j := j) d'
  obtain ⟨g, hga, hlowImpl⟩ := finrankIdentityIdentity_4 hd'
  filter_upwards [matrixIdentity_132 h hG (monoSetoid hlowImpl hu)] with n hn
  exact hga ▸ hn.1.ge

theorem matrixNonneg_8 {g : stableGLModPow p j} {i : ℕ} {u : W.M.F} (hu : (matrixZModSubgroupZMod evenEmbedding g i).subringInProof_3 u)
    (hz : ∀ᶠ n in atTop, ∀ BsImpl ≤ coordSubspace p n, conePairing (subspaceFiltration G BsImpl n) u = 0) {d : FpSpace p} (hd : d ≠ 0) :
    0 ≤ conePairing (O.Z.F γ d) (O.embed u) := by
  obtain ⟨n, hn, hi⟩ := ((stableGL.atTopSubgroup g).and (eventually_gt_atTop i)).exists
  refine O.matrixNonneg_25 h hG hγ (rangeImage_3 hn hi hu) (fun d' _ => ?_) hd
  filter_upwards [hz, submoduleBound_6 d'] with m hm hB
  rw [← onePointEqRangeRenaming h hG, hm _ bot_le, hm _ hB]

theorem finrankIdentityEqZero_2 (g : stableGLModPow p j) (i : ℕ) {d : FpSpace p} (hd : d ≠ 0) :
    L2Filtration.PairingsCancelOnSteps (O.G' (column g i)) (O.lowRange g i) (O.Z.F γ d) ∧ conePairing (O.lowRange g i) (O.Z.F γ d) = 0 := by
  obtain ⟨ihInProof_2, hoff⟩ := O.finrankIdentityEqZero h hG g i
  have hLeadDistinct := O.succCondition_2 h hG (zModNeZero g i)
  obtain ⟨n, hn, hinImpl⟩ := ((stableGL.atTopSubgroup g).and (eventually_gt_atTop i)).exists
  have hcone := O.Z.coneImpl (coneSmul O.T.mass ihInProof_2) n ?_ ?_ hγ
  · refine ⟨hcone.1 d hd, ?_⟩
    have h0 := (hLeadDistinct.coneAckMembershipNe hγ).1 d hd
    rw [matrixIdentity] at h0 ⊢
    linarith [(ihInProof_2.sEqStep _).1 (hcone.1 d hd)]
  · intro d' hd'
    have hd0Impl : d' ≠ 0 := by rintro rfl; exact hd' (by simp [IsSupportedBelow])
    have h0 := (hLeadDistinct.coneAckMembershipNe DupNamespaceIsDenseTheory.constIndicatorBase).1 d' hd0Impl
    have h1 := O.matrixNonneg_26 h hG g i hd0Impl
    rw [matrixIdentity] at h0 h1
    exact (ihInProof_2.sEqStep _).2 (by linarith [ihInProof_2.matrixNonpos (O.Z.F 1 d')])
  · intro φ hφ hoverImpl
    show L2Filtration.PairingsCancelOnSteps (O.G' (column g i)) (O.lowRange g i) (O.Z.H 1 φ)
    rw [O.H_one_eq_embed φ hφ]
    obtain ⟨I, hdisj, hlive⟩ := existsDisjointRangeImage h hG hφ hoverImpl
    exact (hoff _ (fixMatrixZMod hn hinImpl hdisj hlive)).1

end LiftingModel

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
