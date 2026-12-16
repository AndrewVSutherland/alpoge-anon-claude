module
public import P.Framework.GaussianModels.CentralLimitModels.PowerInvariantGaussianModel
import P.Framework.GaussianModels.CentralLimitModels.MeasureEqProd

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem isProbabilityMeasureInProof_4 (hm : totalRank L = 1) (x y : L2Filtration L) : IsProbabilityMeasure (jointRankMeasure x y) :=
  ⟨by rw [← ofReal_measureReal (measure_ne_top _ _), measureIdentity_5, hm, ENNReal.ofReal_one]⟩

theorem posNNRealGt {t : ℝ≥0} (ht : t ≠ 0) (x y : L2Filtration L) :
    jointRankMeasure (t • x) (t • y) = (jointRankMeasure x y).map fun z => (t : ℝ) • z := by
  rw [arithmeticActionLeftMulMatrix, arithmeticActionLeftMulMatrix, measureIdentity_13]
  rfl

theorem measureIdentity_30 (hm : totalRank L = 1) : jointRankMeasure (0 : L2Filtration L) 0 = Measure.dirac 0 :=
  measureIdentity _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), stepEqBot, stepEqBot]
    by_cases h : a ≤ 0 ∧ b ≤ 0
    · rw [Set.indicator_of_mem (show (0 : ℝ × ℝ) ∈ Ici a ×ˢ Ici b from h)]
      simp only [h.1, h.2, ↓reduceIte, inf_idem, Pi.one_apply, ENNReal.toReal_one]
      exact hm.symm
    · rw [Set.indicator_of_notMem (show (0 : ℝ × ℝ) ∉ Ici a ×ˢ Ici b from h), ENNReal.toReal_zero]
      rcases not_and_or.1 h with h | h <;> simp [h, CompleteRankLattice.val_bot]
end L2Filtration

private theorem disjointImage {c c' : ℕ} (h : c ≠ c') (I : Finset MixedAlphabetIndex) :
    Disjoint (I.image (MixedAlphabetIndex.supIdentity c)) (I.image (MixedAlphabetIndex.supIdentity c')) :=
  Finset.disjoint_left.2 fun n hn hn' => by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
    exact h (MixedAlphabetIndex.supIdentityIff e).1.symm

namespace RepresentedGaussianModel
variable (P : RepresentedGaussianModel) {I : Finset MixedAlphabetIndex} {x x' : PartitionPath MixedAlphabetIndex}

instance (x x' : PartitionPath MixedAlphabetIndex) : IsProbabilityMeasure (L2Filtration.jointRankMeasure (P.F x) (P.F x')) :=
  L2Filtration.isProbabilityMeasureInProof_4 (L := P.M.Sub Unit) P.rep.mass _ _

theorem moveIdentity_30 (hx : x.IsFinitelySupportedFiltration) (hx' : x'.IsFinitelySupportedFiltration) (g : renamingGroup MixedAlphabetIndex) :
    L2Filtration.jointRankMeasure (P.F (x.move g.1)) (P.F (x'.move g.1)) = L2Filtration.jointRankMeasure (P.F x) (P.F x') := by
  obtain ⟨a, hlg, ha⟩ := P.rep.subEqApp aevalIffImpMap P.model P.gen
  refine L2Filtration.measureIdentity _ _ fun s t => ?_
  rw [L2Filtration.jointRankMeasure_Ici_prod_Ici, ← ha g x s hx, ← ha g x' t hx', ← map_inf ((a.hom g).app Unit)]
  exact (hlg g Unit _).symm

theorem evalIffIdentity_21 (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) (c : ℕ) {w : ℝ} (hw : 0 < w) :
    L2Filtration.jointRankMeasure (P.F ((x.mvPolynomialIffAeval_2 c).dilate w)) (P.F ((x'.mvPolynomialIffAeval_2 c).dilate w)) =
      (L2Filtration.jointRankMeasure (P.F x) (P.F x')).map fun z => w • z := by
  obtain ⟨g, -, -, hg⟩ := moveIdentity_5 c I
  have ne : w.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hw).ne'
  have evalIffEqScaleRoots : ∀ y : PartitionPath MixedAlphabetIndex, y.IsFiltrationOn I → P.F ((y.mvPolynomialIffAeval_2 c).dilate w) = w.toNNReal • P.F (y.move g.1) :=
    fun y hy => by
      have h := P.rep.evalIffEqScaleRoots aevalIffImpMap P.model (aevalIffImpMap.move ⟨I, hy⟩ g.2) ne
      rw [hg y hy]
      rwa [Real.coe_toNNReal _ hw.le] at h
  rw [evalIffEqScaleRoots x hx, evalIffEqScaleRoots x' hx', L2Filtration.posNNRealGt ne, P.moveIdentity_30 ⟨I, hx⟩ ⟨I, hx'⟩, Real.coe_toNNReal _ hw.le]

theorem prodIdentity_67 {I' : Finset MixedAlphabetIndex} {y y' : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) (hy : y.IsFiltrationOn I')
    (hy' : y'.IsFiltrationOn I') (hd : Disjoint I I') : L2Filtration.jointRankMeasure (P.F (x.add y)) (P.F (x'.add y')) =
      ((L2Filtration.jointRankMeasure (P.F x) (P.F x')).prod (L2Filtration.jointRankMeasure (P.F y) (P.F y'))).map fun p => p.1 + p.2 := by
  have gen : ∀ {z : PartitionPath MixedAlphabetIndex} {A : Finset MixedAlphabetIndex}, z.IsFiltrationOn A → ∀ a,
      (P.F z).step a ∈ {S | SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration P.F A) Unit S} :=
    fun hz a => SubmoduleSystem.GeneratedBy.gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add I I' x y hx hy hd, P.add I I' x' y' hx' hy' hd]
  exact FiniteMassSubmoduleSystem.Indep.prodIdentity_7 (P.prod.pEqZero hd) (SubmoduleSystem.submoduleSystemGt _) (SubmoduleSystem.submoduleSystemGt _) P.rep.mass (gen hx) (gen hy) (gen hx')
    (gen hy')

theorem evalIffEqMeasure (hx : x.IsFiltrationOn I) (hx' : x'.IsFiltrationOn I) {J : Type} [Fintype J] [DecidableEq J] {c : J → ℕ}
    (hc : Function.Injective c) {w : J → ℝ} (hw : ∀ k, 0 < w k) (s : Finset J) :
    L2Filtration.jointRankMeasure (P.F (PartitionPath.mprInProof s fun k => (x.mvPolynomialIffAeval_2 (c k)).dilate (w k)))
        (P.F (PartitionPath.mprInProof s fun k => (x'.mvPolynomialIffAeval_2 (c k)).dilate (w k))) =
      (Measure.pi fun _ : J => L2Filtration.jointRankMeasure (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have on : ∀ {z : PartitionPath MixedAlphabetIndex}, z.IsFiltrationOn I → ∀ t : Finset J,
      (PartitionPath.mprInProof t fun k => (z.mvPolynomialIffAeval_2 (c k)).dilate (w k)).IsFiltrationOn (t.biUnion fun k => I.image (MixedAlphabetIndex.supIdentity (c k))) :=
    fun hz t => PartitionPath.biUnionInProof _ _ _ (fun k _ => (hz.mvPolynomialIffAeval_2 _).evalIff (hw k))
      fun k _ k' _ hk => disjointImage (hc.ne hk) I
  induction s using Finset.induction_on with
  | empty =>
    rw [PartitionPath.emptyEqAevalIff, PartitionPath.emptyEqAevalIff, P.rep.zero, L2Filtration.measureIdentity_30 (L := P.M.Sub Unit) P.rep.mass]
    simp only [Finset.sum_empty]
    rw [Measure.map_const, measure_univ, one_smul]
  | insert k t hk ih =>
    rw [PartitionPath.insertIdentity, PartitionPath.insertIdentity, measureEqProd _ w hk, ← ih, ← P.evalIffIdentity_21 hx hx' (c k) (hw k)]
    refine P.prodIdentity_67 ((hx.mvPolynomialIffAeval_2 _).evalIff (hw k)) ((hx'.mvPolynomialIffAeval_2 _).evalIff (hw k)) (on hx t) (on hx' t) ?_
    refine (Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => disjointImage (hc.ne ?_) I
    rintro rfl
    exact hk hk'
end RepresentedGaussianModel

theorem PosMoveAddData.matrixEqUniv_3 (W : PosMoveAddData) (x : PartitionPath MixedAlphabetIndex) :
    W.matrixInProof_44 x = PartitionPath.mprInProof Finset.univ fun c : W.s => (x.mvPolynomialIffAeval_2 c).dilate (W.w c) := by
  funext t
  simp only [PosMoveAddData.matrixInProof_44, PartitionPath.mprInProof, Finset.univ_eq_attach]
  split_ifs
  · exact (Finset.sup_attach W.s fun c => PartitionPath.dilate (W.w c) (PartitionPath.mvPolynomialIffAeval_2 c x) t).symm
  · exact (Finset.inf_attach W.s fun c => PartitionPath.dilate (W.w c) (PartitionPath.mvPolynomialIffAeval_2 c x) t).symm

end ArithmeticProofFramework
