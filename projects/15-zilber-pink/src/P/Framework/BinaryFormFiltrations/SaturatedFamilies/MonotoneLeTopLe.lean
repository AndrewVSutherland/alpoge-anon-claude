module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegrableOnLim
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqSum

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem subBound_83 {ι : Type} [Fintype ι] {J J' X X' : M.Sub ι} (hJImpl : J' ≤ J) (hX : X ≤ X') :
    FiniteMassSubmoduleSystem.rank (J' ⊓ X') - FiniteMassSubmoduleSystem.rank (J' ⊓ X) ≤ FiniteMassSubmoduleSystem.rank (J ⊓ X') - FiniteMassSubmoduleSystem.rank (J ⊓ X) := by
  have hm := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (J ⊓ X) (J' ⊓ X')
  rw [inf_inf_inf_comm, inf_eq_right.2 hJImpl, inf_eq_left.2 hX] at hm
  linarith [FiniteMassSubmoduleSystem.strictMono_rank.monotone (sup_le (inf_le_inf_left J hX) (inf_le_inf_right X' hJImpl))]

theorem subLeSubIffGt {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    geodesicPoint (subInProof_42 x) (subInProof_42 y) t = subInProof_42 fun j => geodesicPoint (x j) (y j) t := by
  have hD (u v : J → M.F) : dist (subInProof_42 u) (subInProof_42 v) = √(∑ j, dist (u j) (v j) ^ 2) := by
    rw [← distIdentity_61, Real.sqrt_sq dist_nonneg]
  refine (pIdentity ht (le_of_eq ?_) (le_of_eq ?_)).symm <;>
    simp only [hD, distIdentity_13 _ _ ht, distIdentity_16 _ _ ht, mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.1, Real.sqrt_sq (sub_nonneg.2 ht.2)]

theorem natAbsIdentity_11 (z : M.F) (a : ℝ) (q : ℕ) : subInProof_25 (z.shift a) q = (subInProof_25 z q).shift a :=
  L2Filtration.ext (funext fun b => by simp only [L2Filtration.natAbsEqStep, stepIdentity_13, sub_right_comm])

namespace SaturatedFamily
variable (𝔟 limInProof_3 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

theorem matrixIdentity_352 (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.matrixInProof_209 g (z.shift a) q = 𝔟.matrixInProof_209 g z q + a * 𝔟.rank * q := by
  simp only [matrixInProof_209, natAbsIdentity_11, L2Filtration.matrixIdentity_33, L2Filtration.matrixIdentityEq, FiniteMassSubmoduleSystem.subCardEq, 𝔟.mulIdentity_17 hg]
  ring

theorem constEqMatrix_3 (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).matrixInProof_209 g z q = conePairing (L2Filtration.ofLatticeElement S) z * q := by
  simp [matrixInProof_209, SaturatedFamily.constIdentity S hg, stepExactsGt, subInProof_25, matrixIdentity_142, ← Finset.sum_sub_distrib, L2Filtration.matrixIdentity_33,
    matrixIdentity z]
  ring

theorem stepBoundInProof_36 (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.stepInProof_5 g q z a ≤ 𝔟.stepInProof_5 g q z' a :=
  FiniteMassSubmoduleSystem.strictMono_rank.monotone (inf_le_inf_left _ (subTopUniqueLe fun _ => h _))

theorem matrixBound_98 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.matrixInProof_209 g z q ≤ 𝔟.matrixInProof_209 g z' q := by
  rw [← sub_nonneg, matrixEqStep]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.stepBoundInProof_36 q h a)

theorem matrixBound_94 (hConstBound : limInProof_3 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    limInProof_3.matrixInProof_209 g z' q - limInProof_3.matrixInProof_209 g z q ≤ 𝔟.matrixInProof_209 g z' q - 𝔟.matrixInProof_209 g z q := by
  rw [matrixEqStep, matrixEqStep]
  exact integral_mono (integrableGtStep_11 ..) (integrableGtStep_11 ..) fun a =>
    subBound_83 (SaturatedFamily.iSupMonoSubmoduleSystemLe_2 hConstBound g q) (subTopUniqueLe fun _ => h _)

theorem matrixIdentity_298 {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.matrixInProof_209 g' z q = 𝔟.matrixInProof_209 g z q := by
  have hX (w : M.F) (b : ℝ) : Monotone fun i : ℕ => w.step (b - i) := fun i j hij =>
    w.anti (by gcongr)
  simp only [integrableEqStep_2, stepInProof_5, 𝔟.hgMatrixEq_3 hg hg' h q (hX _ _)]

theorem appMatrix_3 {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).matrixInProof_209 g (FiniteMassSubmoduleSystem.mapFiltration φ hφ z) q = 𝔟.matrixInProof_209 g z q := by
  rw [← sub_zero ((𝔟.hom φ).matrixInProof_209 g _ q), ← (𝔟.hom φ).matrixEqZero_32 g q, ← FiniteMassSubmoduleSystem.coneEqZero φ hφ,
    matrixEqStep, integrableEqStep_2]
  congr 1 with b
  exact congrArg₂ _ (𝔟.appMatrix_4 φ hφ g q _) (𝔟.appMatrix_4 φ hφ g q _)

theorem pullEqStep (Λ : Frobenius K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).stepInProof_5 (toZeroMatrix s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.stepInProof_5 (toZeroMatrix (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  simp only [stepInProof_5, 𝔟.pullEqSum Λ s m, L2Filtration.stepBoundInProof (mod_cast hq : (Λ.q : ℝ≥0) ≠ 0)]
  congr! 4 with r j
  push_cast
  field_simp
  ring

theorem pullEqMatrix (Λ : Frobenius K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).matrixInProof_209 (toZeroMatrix s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.matrixInProof_209 (toZeroMatrix (Λ.up 1 s)) z m) := by
  set g' := toZeroMatrix (Λ.up 1 s)
  set F : ℝ → ℝ := fun b => 𝔟.stepInProof_5 g' m z b - 𝔟.stepInProof_5 g' m 0 b
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hF : Integrable F := 𝔟.integrableGtStep_11 g' m z 0
  have key : ∀ a, (𝔟.pull Λ).stepInProof_5 (toZeroMatrix s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a -
      (𝔟.pull Λ).stepInProof_5 (toZeroMatrix s) (Λ.q * m) 0 a = ∑ r : Fin Λ.q, F ((a - (r : ℕ)) / Λ.q) := fun a => by
    simpa [F, RadialMetricAction.valueEqZero_10] using congrArg₂ (· - ·) (𝔟.pullEqStep Λ s m z a) (𝔟.pullEqStep Λ s m 0 a)
  have hr : ∀ r : ℝ, ∫ a, F ((a - r) / Λ.q) = Λ.q * ∫ b, F b := fun r => by
    rw [integral_sub_right_eq_self (fun a => F (a / Λ.q)) r, Measure.integral_comp_div F, abs_of_pos hq,
      smul_eq_mul]
  rw [integrableEqStep_2, integrableEqStep_2]
  simp_rw [key]
  rw [integral_finsetSum _ fun r _ => (hF.comp_div hq.ne').comp_sub_right _]
  simp [hr, F]

theorem addIdentity_260 {N : FiniteMassSubmoduleSystem.{0} K} {𝔠 : SaturatedFamily N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.matrixInProof_209 g' z' q = 𝔟.matrixInProof_209 g z q + m * q) :
    𝔠.isIntegralToSubring g' z' = 𝔟.isIntegralToSubring g z + m := by
  refine tendsto_nhds_unique (𝔠.tendstoGtMatrix_3 hg' z') (((𝔟.tendstoGtMatrix_3 hg z).add_const m).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with q hq
  rw [h q, add_div, mul_div_cancel_right₀ _ (mod_cast hq)]

theorem monotoneLeTopLe : 𝔟.rank ≤ M.mass := by
  simpa [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, 𝔟.mulIdentity_17 (g := (1 : Matrix (Fin 2) (Fin 2) K)) (by simp)] using
    FiniteMassSubmoduleSystem.strictMono_rank.monotone (le_top : 𝔟.supportMemIdeal 1 1 ≤ ⊤)

end SaturatedFamily
end BinaryForms
end ArithmeticProofFramework
