module

public import P.Framework.PointHyperplaneModels.SL2Representations.HLMonoFibreGt
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Count
public import P.Framework.GaussianModelRealization.GaussianModels.GaussianGeometry
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.SumIdentity
import P.CellFunctionalCalculus.ThreePointSymmetry.OnePoint

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

section onePoint_38
open ArithmeticProofFramework.ResidueGeometry RadialMetricAction
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem distLeMatrix_3 (hM : M.mass = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N')
    (h3 : 3 ≤ N'.card) (a r q : OnePoint K → OneCoordFiltration M)
    (h0 : ∀ v, (a v).firstMoment = 0 ∧ (r v).firstMoment = 0 ∧ (q v).firstMoment = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (RadialMetricAction.radius (frobeniusLimit p N' q s) ^ 2 / ξ -
        dist (a v) (ξ⁻¹ • frobeniusLimit p N' q v) * RadialMetricAction.radius (frobeniusLimit p N' q s) +
        ∑ t ∈ N', RadialMetricAction.conePairing (q t) (r v)) -
      RadialMetricAction.radius (frobeniusLimit p N' q s) * (∑ t ∈ N', RadialMetricAction.radius (q t) - RadialMetricAction.radius (frobeniusLimit p N' q s)) ≤
    RadialMetricAction.conePairing (frobeniusLimit p N (fun v => a v ⊞₂ r v) s) (frobeniusLimit p N' q s) := by
  have hg := submoduleInProof_52 p N' q
  have hValueNeZero_17 : ξ ≠ 0 := by
    rintro rfl
    rw [NNReal.coe_zero] at hξ
    linarith [show (3 : ℝ) ≤ N'.card by exact_mod_cast h3]
  have node : ∀ v ∈ N, radius (submoduleInProof_34 p N' q) ^ 2 / ξ -
      dist (a v) (ξ⁻¹ • frobeniusLimit p N' q v) * radius (submoduleInProof_34 p N' q) + ∑ t ∈ N', conePairing (q t) (r v) ≤
      BinaryForms.submonoidEnd.isIntegralToSubring v (a v ⊞₂ r v) (submoduleInProof_34 p N' q) := by
    intro v hvImpl
    have c1 := matrixBound_19 p N' q (by omega) (Finset.disjoint_left.1 hd hvImpl) ξ hξ hValueNeZero_17 (submoduleInProof_34 p N' q)
    have ofNatCond := hg.le (BinaryForms.submonoidEnd.coeffEqSupport _ (r v)) (by simp [BinaryForms.submonoidEnd.MatrixSubmonoidEndCondition, BinaryForms.submonoidEnd.matrixEqZero_9])
    rw [matrixEqPow] at c1
    rw [BinaryForms.submonoidEnd.matrixIdentity_49] at ofNatCond
    rw [dist_comm (a v)]
    linarith [BinaryForms.submonoidEnd.subLeDist (submoduleInProof_34 p N' q) v (ξ⁻¹ • frobeniusLimit p N' q v) (a v),
      BinaryForms.submonoidEnd.addBound_8 (submoduleInProof_34 p N' q) v (a v) (r v)]
  have e := hg.eq
  rw [BinaryForms.submonoidEnd.TotalDegreeTopCondition] at e
  have dg : ∑ t ∈ N', BinaryForms.submonoidEnd.isIntegralToSubring t (q t) (submoduleInProof_34 p N' q) ≤ ∑ t ∈ N', radius (q t) * radius (submoduleInProof_34 p N' q) :=
    Finset.sum_le_sum fun t _ => (BinaryForms.submonoidEnd.matrixBound_3 _ t _).trans
      ((le_abs_self _).trans (by simpa [BinaryForms.submonoidEnd.matrixIdentityMatrixEq] using matrixLeMul (q t) (BinaryForms.submonoidEnd.ringHomBound _ t)))
  have deg := (submoduleInProof_52 p N fun v => a v ⊞₂ r v).le _ hg.fin
  have fib := BinaryForms.submonoidEnd.matrixBound_5 (submoduleInProof_34 p N' q) (submoduleInProof_34 p N fun v => a v ⊞₂ r v) s
  rw [BinaryForms.submonoidEnd.TotalDegreeTopCondition] at deg
  rw [submoduleIdentity_2, submoduleIdentity_2] at fib
  rw [← Finset.sum_mul] at dg
  rw [← submoduleIdentity_7 p N' q s]
  nlinarith [Finset.sum_le_sum node, matrixIdentity (frobeniusLimit p N (fun v => a v ⊞₂ r v) s) (frobeniusLimit p N' q s)]
open Classical in
theorem powLeMatrix_8 (hM : M.mass = 1) (s t u : OnePoint K) (hst : s ≠ t) (hsuImpl : s ≠ u)
    (htu : t ≠ u) (z : OnePoint K → OneCoordFiltration M) : RadialMetricAction.radius (frobeniusLimit p {s, t, u} z s) ^ 2 ≤
      RadialMetricAction.conePairing (z s) (frobeniusLimit p {s, t, u} z s) + RadialMetricAction.conePairing (z t ⊞₂ z u) (frobeniusLimit p {s, t, u} z s) := by
  have H := submoduleInProof_52 p {s, t, u} z
  have e := H.eq
  have h3 := BinaryForms.submonoidEnd.matrixBound_5 (submoduleInProof_34 p {s, t, u} z) (BinaryForms.submonoidEnd.coeffEqSupport _ (z t ⊞₂ z u)) s
  rw [BinaryForms.submonoidEnd.TotalDegreeTopCondition, Finset.sum_insert (by simp [hst, hsuImpl]), Finset.sum_pair htu] at e
  rw [BinaryForms.submonoidEnd.zIdentity_3, submoduleIdentity_2] at h3
  rw [← submoduleIdentity_7 p {s, t, u} z s, ← e]
  linarith [addLeMatrix p htu (z t) (z u) H.fin, matrixIdentity (z t ⊞₂ z u) (frobeniusLimit p {s, t, u} z s),
    submoduleIdentity_2 p {s, t, u} z s ▸ BinaryForms.submonoidEnd.matrixBound_3 (submoduleInProof_34 p {s, t, u} z) s (z s)]
open Classical in
noncomputable def triImpl (x y z : OneCoordFiltration M) : OneCoordFiltration M :=
  frobeniusLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem triIdentity_12 (x y z : OneCoordFiltration M) : RadialMetricAction.radius (triImpl p x y z) = RadialMetricAction.radius (triImpl p y x z) := by
  exact CoeffConditionEvalEvalCondition.onePointIdentity_21 (by simp) (by simp) (by simp) _
theorem triIdentity_11 (x y z : OneCoordFiltration M) : RadialMetricAction.radius (triImpl p x y z) = RadialMetricAction.radius (triImpl p x z y) := by
  exact CoeffConditionEvalEvalCondition.onePointIdentity_23 (by simp) (by simp) (by simp) _
end onePoint_38

open ArithmeticProofFramework.ResidueGeometry RadialMetricAction in
theorem triBound {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2]
    {M : FiniteMassSubmoduleSystem.{0} K} (hM : M.mass = 1) (z : Fin 4 → Fin 4 → OneCoordFiltration M) (hz : ∀ i j, z i j = z j i) :
    RadialMetricAction.radius (triImpl 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + RadialMetricAction.radius (triImpl 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      RadialMetricAction.radius (triImpl 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 +
      RadialMetricAction.radius (triImpl 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (RadialMetricAction.radius (z 0 1 ⊞₂ z 2 3) ^ 2 + RadialMetricAction.radius (z 0 2 ⊞₂ z 1 3) ^ 2 +
        RadialMetricAction.radius (z 0 3 ⊞₂ z 1 2) ^ 2) -
      2 * (RadialMetricAction.radius (z 0 1) ^ 2 + RadialMetricAction.radius (z 0 2) ^ 2 + RadialMetricAction.radius (z 0 3) ^ 2 +
        RadialMetricAction.radius (z 1 2) ^ 2 + RadialMetricAction.radius (z 1 3) ^ 2 + RadialMetricAction.radius (z 2 3) ^ 2) ≤
    RadialMetricAction.radius (triImpl 2 (z 0 1 ⊞₂ z 2 3) (z 0 2 ⊞₂ z 1 3) (z 0 3 ⊞₂ z 1 2)) ^ 2 := by
  letI := ZMod.algebra K 2
  classical
  have key := CoeffConditionEvalEvalCondition.zModBound_19 (K := K) (M := M) (triImpl 2) (fun x y u =>
    ⟨_, by simp, by simp, by simp, rfl⟩) fun j b =>
      if j = OnePoint.infty then (if b = 0 then z 0 3 else z 1 2)
      else if j = ((0 : ZMod 2) : OnePoint (ZMod 2)) then (if b = 0 then z 0 1 else z 2 3)
      else (if b = 0 then z 0 2 else z 1 3)
  have s2 : ∀ g : ZMod 2 → ℝ, ∑ b, g b = g 0 + g 1 := fun g => Fin.sum_univ_two g
  simp only [CoeffConditionEvalEvalCondition.sumEqOnePoint, s2, zero_add, add_zero,
    show (1 : ZMod 2) + 1 = 0 by decide] at key
  simp [show (1 : ZMod 2) ≠ 0 by decide] at key
  rw [triIdentity_11 2 (z 0 1) (z 1 3), triIdentity_12 2 (z 2 3) (z 1 3),
    triIdentity_11 2 (z 1 3) (z 2 3), triIdentity_12 2 (z 1 3) (z 0 3),
    triIdentity_12 2 (z 2 3) (z 0 2), triIdentity_11 2 (z 0 2) (z 2 3)] at key
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2]
  linarith
end ArithmeticProofFramework.Ultralimits
