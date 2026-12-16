module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.InftyOnePoint
import P.Framework.PointHyperplaneModels.SpectralRepresentations.OnePointSignIdentityDistAbsData
import P.Framework.PointHyperplaneModels.SpectralRepresentations.ZeroNeOne

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ZeroNeOneOnePointTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X P L : PointHyperplaneModel a}
private abbrev rangeBound (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] :
    Finset (OnePoint K) :=
  Finset.univ.map (onePointEmbedding p)
private abbrev lab (X : PointHyperplaneModel a) (v : OnePoint K) : M.F := X.pointFiltration (Function.invFun (onePointEmbedding p) v)
section
omit [Infinite K] [CharP K p] [PerfectRing K p]
private theorem algebraMapMembership_2 (s : OnePoint (ZMod p)) : onePointEmbedding p s ∈ rangeBound K p :=
  Finset.mem_map_of_mem _ (Finset.mem_univ s)
private theorem rangeBoundEqAdd : ((rangeBound K p).card : ℝ) = p + 1 := by
  simp only [rangeBound, univInProof_11, Nat.cast_add, Nat.cast_one]
private theorem labEqSetoid_2 (X : PointHyperplaneModel a) :
    ∀ v ∈ rangeBound K p, radius (lab X v) = radius (X.pointFiltration OnePoint.infty) :=
  Finset.forall_mem_map.2 fun s _ => by simp only [lab, invFunEqU]; exact PointHyperplaneModel.setoidIdentity_4 X s _
private theorem matrixIdentity_1249 (h : Compatible L X) :
    ∀ v ∈ rangeBound K p, conePairing (lab L v) (lab X v) = pairing L X / 2 :=
  Finset.forall_mem_map.2 fun s _ => by simp only [lab, invFunEqU]; exact h.matrixIdentity_115 s
end
private theorem submoduleIdentity_154 (X : PointHyperplaneModel a) : X.S = radius (submoduleInProof_34 p (rangeBound K p) (lab X)) := by
  rw [PointHyperplaneModel.matrixIdentity_178, matrixEqSubmodule_2]
private theorem submoduleGtSetoid (h : L.IsStarExtremal) :
    ∃ w : MonotoneCharZeroCondition p M, submoduleInProof_80 (rangeBound K p) (lab L) (radius (L.pointFiltration OnePoint.infty)) w := by
  refine OnePointTopNormConData.submoduleGtSetoid ⟨Finset.forall_mem_map.2 fun s _ =>
    Finset.forall_mem_map.2 fun t _ hst => ?_, labEqSetoid_2 L⟩
    (by simp only [rangeBound, univInProof_11]; exact Nat.succ_le_succ (Fact.out : p.Prime).two_le) ?_
  · simp only [lab, invFunEqU]
    exact L.setoidInProof_4 (ne_of_apply_ne _ hst)
  · rw [rangeBoundEqAdd, ← submoduleIdentity_154, (setoidIff_3 L).1 h]
    linarith

variable [IsAlgClosed K] (hM : M.mass = 1)
include hM
private theorem rangeBoundGtLab (h : ExpSymCondition X P) : ∃ (d : ℝ) (φ : MonotoneCharZeroCondition p M),
    OnePointSignIdentityDistAbsData (rangeBound K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • lab P v) (lab X) d φ := by
  have e : ((p : ℝ≥0) + 1) • (2 / ((p : ℝ≥0) + 1)) • P.pointFiltration OnePoint.infty =
      (2 : ℝ≥0) • P.pointFiltration OnePoint.infty := by
    rw [← mul_smul, mul_div_cancel₀ _ (by positivity)]
  refine ⟨_, evalNeZero_15 (Finset.card_pos.2 ⟨_, algebraMapMembership_2 OnePoint.infty⟩) ?_
    (Finset.forall_mem_map.2 fun s _ => ?_)
    (d := dist ((2 / ((p : ℝ≥0) + 1)) • P.pointFiltration OnePoint.infty) (X.pointFiltration OnePoint.infty)) ?_⟩
  · simp only [lab, ← smulEqSetoid]
    exact (submoduleIdentity_154 _).symm.trans (h.placeInProof.addEqZero_2 hM)
  · simp only [lab, invFunEqU, ← smulEqSetoid]
    exact PointHyperplaneModel.distIdentity_45 _ _ _ _
  · rw [← submoduleIdentity_154, h.eq, completionIdentity, ← e, RadialMetricAction.distIdentity, rangeBoundEqAdd, dist_comm]
    push_cast
    ring
theorem matrixLeSub_2 (h : ExpSymCondition X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -conePairing (X.pointFiltration u) (P.pointFiltration s ⊞₂ X.pointFiltration t) ≤ (pairing P X - pairing X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := rangeBoundGtLab hM h
  obtain ⟨w, hw⟩ := submoduleGtSetoid h.placeInProof
  have key := hφ.logHeightLeFinrank_3 hw (labEqSetoid_2 P)
    (fun v hvImpl => by rw [labEqSetoid_2 X v hvImpl]) (matrixIdentity_1249 h.compat.symm)
    (by rw [rangeBoundEqAdd]; push_cast; field_simp)
    (by rw [div_lt_one (by positivity)]
        exact_mod_cast (Fact.out : p.Prime).two_le.trans_lt (lt_add_one p))
    (algebraMapMembership_2 s) (algebraMapMembership_2 t) (algebraMapMembership_2 u) ((onePointEmbedding p).injective.ne hst)
  simp only [lab, invFunEqU] at key
  linarith [PointHyperplaneModel.setoidEqPow X OnePoint.infty, matrixEqPow (X.f 0)]
theorem matrixLeSub_4 (h : ExpSymCondition X ((p : ℝ≥0) • L)) (hc : Compatible L X) {s t : OnePoint (ZMod p)}
    (hst : s ≠ t) (u) : -conePairing (L.pointFiltration u) (X.pointFiltration s ⊞₂ L.pointFiltration t) ≤ (pairing X L - pairing L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := rangeBoundGtLab hM h
  obtain ⟨w, hw⟩ := submoduleGtSetoid ((iffCastNeZeroOut hM).1 h.placeInProof)
  simp only [lab, smulEqSetoid, ← mul_smul] at hφ
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have key := hφ.finitePlaceLeInfinitePlace hw (labEqSetoid_2 L) (fun v hvImpl => by rw [labEqSetoid_2 X v hvImpl]) (matrixIdentity_1249 hc)
    (by rw [rangeBoundEqAdd]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; rw [div_mul_eq_mul_div, one_lt_div (by positivity)]
        linarith)
    (algebraMapMembership_2 s) (algebraMapMembership_2 t) (algebraMapMembership_2 u) ((onePointEmbedding p).injective.ne hst)
  simp only [lab, invFunEqU] at key
  linarith [PointHyperplaneModel.setoidEqPow L OnePoint.infty, matrixEqPow (L.f 0), matrixIdentity (X.f 0) (L.f 0)]

end ArithmeticProofFramework.ResidueGeometry.ZeroNeOneOnePointTheory
