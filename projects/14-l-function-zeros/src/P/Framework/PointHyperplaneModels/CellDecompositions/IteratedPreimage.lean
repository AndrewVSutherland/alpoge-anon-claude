module

public import P.Framework.PointHyperplaneModels.CellDecompositions.SupportMonomial
public import P.Framework.PointHyperplaneModels.CellDecompositions.SubringInProof10Congr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
open Set L2Filtration.Flat

def maxMin_11 (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem maxMinIff {R : ℕ} {x : ℝ} {k : ℤ} :
    k ≤ maxMin_11 R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [maxMin_11, Int.le_floor, le_max_iff, le_min_iff]

theorem maxMinMemIcc (R : ℕ) (x : ℝ) : maxMin_11 R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨maxMinIff.2 (.inl (by simp)), ?_⟩
  rw [maxMin_11, Int.floor_le_iff]
  push_cast
  exact (max_le (by linarith [R.cast_nonneg (α := ℝ)]) (min_le_left _ x)).trans_lt (lt_add_one _)

theorem maxMinIdentity_3 {R : ℕ} {x : ℝ} (h : |x| ≤ R) : maxMin_11 R x = ⌊x⌋ := by
  rw [maxMin_11, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem measurableGtMaxMin (R : ℕ) : Measurable fun x => (maxMin_11 R x : ℝ) :=
  measurable_from_top.comp (measurable_const.max (measurable_const.min measurable_id)).floor

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  [IsFiniteMeasure ν] {Φ : L2Filtration.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

theorem repGtMaxMin {x : M.F} (hx : Φ.Rep f x) (R : ℕ) :
    Φ.Rep (fun ω => maxMin_11 R (f ω)) (roundedTruncation R x) := by
  have hm := (measurableGtMaxMin R).comp (Φ.measurableGtENNReal hx)
  refine repInProof_2 hm (.of_bound hm.aestronglyMeasurable R (ae_of_all _ fun ω => ?_)) fun a => ?_
  · rw [Real.norm_eq_abs]
    exact_mod_cast abs_le.2 (Finset.mem_Icc.1 (maxMinMemIcc R (f ω)))
  simp only [roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity, zero_add, one_mul, sub_zero, div_one,
    NNReal.coe_natCast]
  split_ifs with h₁ h₂ <;> [refine Φ.subringUniv.congr ?_; refine (subringIci hx _).congr ?_;
    refine Φ.subringInProof_166.congr ?_] <;> ext <;> simp [*, ← Int.ceil_le, maxMinIff]

structure MatrixZModCondition (Φ : L2Filtration.Flat (M.Sub Unit) ν) (c : BinaryForms.TopIntSmulSubData M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.subringInProof_10 {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.subringInProof_10 {ω | t ≤ -μ ω} (c.z'.step t)

theorem SupportMonomialTopRangeKyData.maxIdentity {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : BinaryForms.TopIntSmulSubData M}
    (h : SupportMonomialTopRangeKyData n n' κ θ R c) (hn : Φ.Rep f n) (hn' : Φ.Rep (fun ω => -f ω) n') :
    MatrixZModCondition Φ c fun ω => maxMin_11 R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => maxMin_11 R (κ * f ω + θ)) c.z := by
    rw [h.z]
    exact repGtMaxMin (L2Filtration.Flat.natAbsInProof (Φ.smul κ hn) θ) R
  obtain ⟨u, hu⟩ := Φ.ex (Φ.measurableGtENNReal hz).neg (Φ.memLp hz).neg
  have hz' : c.z' = u := h.yIdentity_9 (L2Filtration.Flat.topInProof hz hu) (L2Filtration.Flat.comapBound hn hn' hu)
  exact ⟨L2Filtration.Flat.subringIci hz, fun t => hz' ▸ L2Filtration.Flat.subringIci hu t⟩

variable {e c c' : BinaryForms.TopIntSmulSubData M} {μ φ ψ : Ω → ℤ}
theorem MatrixZModCondition.iteratedPreimage (h : MatrixZModCondition Φ e μ) (m : ℤ) : Φ.subringInProof_10 {ω | μ ω = m} (iteratedPreimage e m) := by
  refine ((h.z m).degreeOfLeN (h.z' (-m))).congr ?_
  ext
  simp [le_antisymm_iff, and_comm]

omit [IsFiniteMeasure ν] in
theorem MatrixZModCondition.shift (h : MatrixZModCondition Φ c φ) (k : ℤ) : MatrixZModCondition Φ (supportMonomial_11 c k) fun ω => φ ω + k := by
  refine ⟨fun t => (h.z _).congr ?_, fun t => (h.z' _).congr ?_⟩ <;>
    ext <;> simp only [mem_ofPred_eq] <;> push_cast <;> constructor <;> intro <;> linarith

private theorem subringLeStep (he : MatrixZModCondition Φ e μ) (hμ : ∀ ω, μ ω ∈ mulMemLinearMap e) {x : M.F} {xs : ℤ → M.F}
    (hx : L2Filtration.PairingsCancelOnSteps e.z e.z' x) {t : ℝ} (eq : ∀ m, x.step t ⊓ iteratedPreimage e m = (xs m).step t ⊓ iteratedPreimage e m)
    {g : ℤ → Ω → ℝ} (hg : ∀ m, Φ.subringInProof_10 {ω | t ≤ g m ω} ((xs m).step t)) :
    Φ.subringInProof_10 {ω | t ≤ g (μ ω) ω} (x.step t) := by
  rw [sEqSup (hx t), Finset.sup_congr rfl fun m _ => eq m]
  refine (subringInProof_10.subringMemSup _ fun m _ => (hg m).degreeOfLeN (he.iteratedPreimage m)).congr ?_
  ext ω
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨m, _, h₁, h₂⟩ => h₂ ▸ h₁, fun h₁ => ⟨μ ω, hμ ω, h₁, rfl⟩⟩

theorem SupportMonomialComapBoundStepStep.maxIdentity {cs : ℤ → BinaryForms.TopIntSmulSubData M} (h : SupportMonomialComapBoundStepStep e c cs) (he : MatrixZModCondition Φ e μ) (hμ : ∀ ω, μ ω ∈ mulMemLinearMap e)
    {φ : ℤ → Ω → ℤ} (hcs : ∀ m, MatrixZModCondition Φ (cs m) (φ m)) : MatrixZModCondition Φ c fun ω => φ (μ ω) ω :=
  ⟨fun t => subringLeStep he hμ h.comapBound.1 (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => subringLeStep he hμ h.comapBound.2 (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem MatrixZModCondition.stepLeReal [Infinite K] {Λ : Frobenius K} (h : MatrixZModCondition Φ c φ) (h' : MatrixZModCondition Φ c' ψ) {B : Set Ω}
    (hB : MeasurableSet B) (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : submonoidEnd Λ M) (j : ℕ) (s : OnePoint K)
    (a : ℝ) : RealValuedLattice.rankDistance ((ξ.subInProof_12 j s c).step a) ((ξ.subInProof_12 j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.existsMvPowerSeries hB.compl
  obtain ⟨T, hT⟩ := Φ.existsMvPowerSeries hB
  have hT' : Φ.subringInProof_10 Bᶜᶜ T := hT.congr (compl_compl B).symm
  have off : ∀ {t : ℝ} {u v : Ω → ℝ} {U V}, Φ.subringInProof_10 {ω | t ≤ u ω} U → Φ.subringInProof_10 {ω | t ≤ v ω} V →
      (∀ ω ∉ B, u ω = v ω) → U ⊓ S = V ⊓ S := fun hU hV huv =>
    (hU.degreeOfLeN hS).isomorphicImpl ((hV.degreeOfLeN hS).congr (by ext ω; simp +contextual [huv ω]))
  refine (ξ.stepLeMul j s c c' (hS.isComplLinearMap hT') (fun a => ?_) (fun a => ?_) a).trans_eq ?_
  · exact ⟨hS.split hT' (h.z a), hS.split hT' (h.z' a), hS.split hT' (h'.z a),
      hS.split hT' (h'.z' a)⟩
  · exact ⟨off (h.z a) (h'.z a) fun ω hω => by simp [eq ω hω],
      off (h.z' a) (h'.z' a) fun ω hω => by simp [eq ω hω]⟩
  · rw [← FiniteMassSubmoduleSystem.subCardEq, hT.aevalEqC]

end ArithmeticProofFramework.ResidueGeometry
