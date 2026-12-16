module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart
import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TendstoNatFloorMulDivAtTopTendstoTheory
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

section ComplIsComplStepRevData
variable (p : ℕ) [Fact p.Prime]

theorem algebraMapNeZero_3 (f : ℕ) : (p : ℝ≥0) ^ f ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem tendstoGtAtTop_19 : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

def lab (f : ℕ) (z : M.F) : M.F := ((p : ℝ≥0) ^ f)⁻¹ • roundedTruncation (p ^ f * f) ((p : ℝ≥0) ^ f • z)

theorem labEqZIdentity (f : ℕ) (z : M.F) : (p : ℝ≥0) ^ f • lab p f z = roundedTruncation (p ^ f * f) ((p : ℝ≥0) ^ f • z) :=
  smul_inv_smul₀ (algebraMapNeZero_3 p f) _

theorem labGe (f : ℕ) (z : M.F) : IsIntegerStepWithin ((p : ℝ≥0) ^ f • lab p f z) (p ^ f * f) :=
  labEqZIdentity p f z ▸ rangeStepIdentity _ _

theorem distBound_122 (f : ℕ) (z : M.F) : dist (lab p f z) z ≤ √M.mass / p ^ f + dist z (z.truncate f) := by
  have hc := algebraMapNeZero_3 p f
  refine (dist_triangle_right _ _ (z.truncate f)).trans (add_le_add ?_ le_rfl)
  rw [lab, roundedTruncation, Nat.cast_mul, Nat.cast_pow, L2Filtration.mulIdentity_66 hc]
  nth_rw 2 [← inv_smul_smul₀ hc (z.truncate f)]
  grw [RadialMetricAction.distIdentity, dist_comm, L2Filtration.distLeMul]
  simp [FiniteMassSubmoduleSystem.matrixEqRange, div_eq_inv_mul]

theorem tendstoGtLab (z : M.F) : Tendsto (fun f => lab p f z) atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (distBound_122 p · z) ?_
  simpa using ((tendsto_const_nhds (x := √M.mass)).div_atTop (tendstoGtAtTop_19 p)).add
    (L2Filtration.tendstoGtDist_2 z)

theorem labMembership {𝒟 : Set (OneCoordSub M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) {z : M.F} (hz : ∀ a, z.step a ∈ 𝒟) (f : ℕ)
    (a : ℝ) : (lab p f z).step a ∈ 𝒟 := by
  rw [lab, L2Filtration.stepBoundInProof (inv_ne_zero (algebraMapNeZero_3 p f)), roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity]
  split_ifs <;> simp_all [L2Filtration.stepBoundInProof (algebraMapNeZero_3 p f)]
end ComplIsComplStepRevData

section Node
omit [Field K]
def existsIdealMvPolynomial (N : Finset (OnePoint K)) (v : Fin N.card) : OnePoint K := N.equivFin.symm v

theorem algebraMapMemI (N : Finset (OnePoint K)) (v : Fin N.card) : existsIdealMvPolynomial N v ∈ N := (N.equivFin.symm v).2

theorem yIdentity_4 {N : Finset (OnePoint K)} {w : OnePoint K} (hw : w ∈ N) : ∃ v, existsIdealMvPolynomial N v = w :=
  ⟨N.equivFin ⟨w, hw⟩, by simp [existsIdealMvPolynomial]⟩

theorem sumIdentity_148 {A : Type*} [AddCommMonoid A] (N : Finset (OnePoint K)) (F : OnePoint K → A) :
    ∑ v, F (existsIdealMvPolynomial N v) = ∑ w ∈ N, F w :=
  (Equiv.sum_comp N.equivFin.symm fun w : N => F w).trans (Finset.sum_coe_sort N F)
end Node

theorem pairwiseNeEquivFin {a b : OnePoint K} (h : a ≠ b) :
    toZeroMatrix a 0 0 * toZeroMatrix b 0 1 ≠ toZeroMatrix a 0 1 * toZeroMatrix b 0 0 := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;> simp_all [toZeroMatrix, eq_comm]

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))

structure CharZeroCondition_2 (f : ℕ) (y : OnePoint K → OneCoordFiltration M) (D : Data M N.card) : Prop where
  g : D.g = fun v => toZeroMatrix (pNeNatDegree p f (existsIdealMvPolynomial N v))
  z : ∀ v, D.z v = (p : ℝ≥0) ^ f • y (existsIdealMvPolynomial N v)
  fib : ∀ s, D.saturatedFiltration.fiber (homogeneousCoords (pNeNatDegree p f s)) = (p : ℝ≥0) ^ f • frobeniusLimit p N y s

theorem existsInjInjective (f : ℕ) {y : OnePoint K → OneCoordFiltration M} (hy : ∀ v ∈ N, ∃ R, IsIntegerStepWithin ((p : ℝ≥0) ^ f • y v) R) :
    ∃ D, CharZeroCondition_2 p N f y D := by
  classical
  choose! R hR using hy
  let D : Data M N.card :=
    { g := fun v => toZeroMatrix (pNeNatDegree p f (existsIdealMvPolynomial N v))
      det := fun v => by simp [matrixEqOne_2]
      pairwise_point_ne := fun v w hvw => pairwiseNeEquivFin fun h => hvw <| N.equivFin.symm.injective <|
        Subtype.val_injective (Function.LeftInverse.injective ((Frobenius.ofPerfectRing K p).sIdentity_5 f) h)
      z := fun v => (p : ℝ≥0) ^ f • y (existsIdealMvPolynomial N v)
      R := fun v => R (existsIdealMvPolynomial N v)
      int := fun v => hR _ (algebraMapMemI N v) }
  refine ⟨D, rfl, fun _ => rfl, fun s => ?_⟩
  rw [← imageEqPow]
  refine (singleLeSumZeroLeEq (p := p) (N := N.image (pNeNatDegree p f))
    (z := fun v => (p : ℝ≥0) ^ f • y ((Frobenius.ofPerfectRing K p).up f v)) (s := pNeNatDegree p f s) D
    (fun v => pNeNatDegree p f (existsIdealMvPolynomial N v)) (fun w => ?_) (fun v => ?_) (fun v => ?_)).symm
  · aesop (add safe forward yIdentity_4, safe algebraMapMemI)
  · exact (matrixIff_5 _ _).2 rfl
  · rw [Frobenius.sIdentity_5]

theorem labGt (f : ℕ) (z : OnePoint K → OneCoordFiltration M) : ∃ D, CharZeroCondition_2 p N f (fun v => lab p f (z v)) D :=
  existsInjInjective p N f fun v _ => ⟨_, labGe p f (z v)⟩

theorem tendstoGtAtTop_25 {y : ℕ → OnePoint K → OneCoordFiltration M} {z : OnePoint K → OneCoordFiltration M}
    (h : ∀ v ∈ N, Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s : OnePoint K) :
    Tendsto (fun f => frobeniusLimit p N (y f) s) atTop (𝓝 (frobeniusLimit p N z s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => distBound_8 p N (y f) z s) ?_
  simpa using tendsto_finsetSum N fun v hvImpl => (tendsto_iff_dist_tendsto_zero.1 (h v hvImpl))

theorem tendstoGtLab_2 (z : OnePoint K → OneCoordFiltration M) (s : OnePoint K) :
    Tendsto (fun f => frobeniusLimit p N (fun v => lab p f (z v)) s) atTop (𝓝 (frobeniusLimit p N z s)) :=
  tendstoGtAtTop_25 p N (fun v _ => tendstoGtLab p (z v)) s

theorem stepMembership_4 {𝒟 : Set (OneCoordSub M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (closed : RealValuedLattice.isAlgClosedIsLocalRing 𝒟 ⊆ 𝒟)
    (fib : ∀ D : Data M N.card, (∀ v a, (D.z v).step a ∈ 𝒟) → ∀ q ≠ 0, ∀ a, (D.saturatedFiltration.fiber q).step a ∈ 𝒟)
    {z : OnePoint K → OneCoordFiltration M} (hz : ∀ v ∈ N, ∀ a, (z v).step a ∈ 𝒟) (s : OnePoint K) (a : ℝ) :
    (frobeniusLimit p N z s).step a ∈ 𝒟 := by
  refine (L2Filtration.isClosedMembership closed).mem_of_tendsto (tendstoGtLab_2 p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D, hD⟩ := labGt p N f z
  have hc := algebraMapNeZero_3 p f
  rw [← inv_smul_smul₀ hc (frobeniusLimit p N _ s), ← hD.fib, L2Filtration.stepBoundInProof (inv_ne_zero hc)]
  refine fib D (fun v c => ?_) _ (valueNeZero_4 _) _
  rw [hD.z, L2Filtration.stepBoundInProof hc]
  exact labMembership p top bot (hz _ (algebraMapMemI N v)) f _
end ArithmeticProofFramework.ResidueGeometry.TendstoNatFloorMulDivAtTopTendstoTheory
