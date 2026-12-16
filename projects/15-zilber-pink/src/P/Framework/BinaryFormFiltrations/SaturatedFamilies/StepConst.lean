module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MonoMonotoneTopValEqData
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegrableOnLim

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem rangeStep_10.iocEqStep_2 {L : Type*} [CompleteRankLattice L] {x : L2Filtration L} (hx : (Set.range x.step).Finite) (a : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, x.step s = x.step a := by
  obtain ⟨b, hb, hba⟩ := L2Filtration.stepIdentity_19 hx a
  refine ⟨a - b, sub_pos.2 hb, fun s hs => le_antisymm ?_ (x.anti hs.2)⟩
  rw [← hba]
  exact x.anti (by linarith [hs.1])

private theorem aLeB_11 {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (h (ε / (|C| + 1)) (by positivity)).trans (add_le_add le_rfl ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self C]

omit [Field K] in
private theorem cofiniteFilter [Infinite K] : (cofinite : Filter (OnePoint K)).NeBot := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ (OnePoint.coe_injective (X := K))
  infer_instance

namespace SaturatedFiltration

def stepConst_2 (y : M.F) (hy : (Set.range y.step).Finite) : SaturatedFiltration M where
  step a := SaturatedFamily.const (y.step a)
  fin := (hy.image SaturatedFamily.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (SaturatedFamily.constEqZero _).1
  anti _ _ h _ := subTopUniqueLe fun _ => y.anti h
  left a := (rangeStep_10.iocEqStep_2 hy a).imp fun _ h => h.imp_right fun h s hs => by rw [h s hs]
  low := (L2Filtration.existsHxStep hy).elim fun R hR => ⟨-(R : ℝ), by rw [hR.low _ le_rfl]⟩
  high := (L2Filtration.existsHxStep hy).elim fun R hR => ⟨(R : ℝ) + 1, by rw [hR.high _ (by linarith)]⟩

theorem stepConstEqY (y : M.F) (hy) (p : K × K) : (stepConst_2 y hy).fiber p = y :=
  L2Filtration.ext <| funext fun a => (IsL2Filtration.stepEqApp _ a).trans (SaturatedFamily.constEqS _ _)

theorem stepConstIdentity (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (stepConst_2 y hy).supportMemIdeal g hg q = subInProof_42 fun _ => y :=
  L2Filtration.ext <| funext fun a =>
    (IsL2Filtration.stepEqApp _ a).trans ((SaturatedFamily.constIdentity _ hg q).trans (IsL2Filtration.stepEqApp (stepGt_11 _) a).symm)

variable (c : SaturatedFiltration M)

theorem oneMulSqrtSqEq {p : K × K} (hp : p ≠ 0) : radius (c.fiber p) = √(c.valEq c) := by
  have h := (oneMulGt (M := M) hp).mulEqPow_7 (c := c) (x := c.fiber p) fun a => by
    rw [SaturatedFiltration.fiber, IsL2Filtration.stepEqApp]
  rw [← one_mul (c.valEq c), h, Real.sqrt_sq (valueNonneg _)]

theorem matrixLeDist_9 (z z' : M.F) (s : OnePoint K) :
    conePairing z (c.fiber (homogeneousCoords s)) - conePairing z' (c.fiber (homogeneousCoords s)) ≤ √(c.valEq c) * dist z z' := by
  rw [matrixIdentity z, matrixIdentity z', ← c.oneMulSqrtSqEq (valueNeZero_4 s)]
  exact matrixLeDist _ _ _

variable [Infinite K]

theorem tendstoGtMatrix_21 (y : M.F) (hy) : Tendsto (fun s : OnePoint K => conePairing y (c.fiber (homogeneousCoords s))) cofinite
    (𝓝 ((stepConst_2 y hy).valEq c)) :=
  (SaturatedFiltration.tendstoGtMatrix_5 (stepConst_2 y hy) c).congr fun s => by rw [stepConstEqY]

theorem tendstoGtMatrix_10 (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => conePairing z (c.fiber (homogeneousCoords s))) cofinite (𝓝 r) := by
  have := cofiniteFilter (K := K)
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  have hC : 0 < √(c.valEq c) + 1 := by positivity
  obtain ⟨y, -, hy, -, d⟩ := L2Filtration.rangeStrictBound z (div_pos (div_pos hε four_pos) hC)
  rw [lt_div_iff₀ hC] at d
  have close : ∀ s, |conePairing z (c.fiber (homogeneousCoords s)) - conePairing y (c.fiber (homogeneousCoords s))| < ε / 4 := fun s =>
    (abs_sub_le_iff.2 ⟨c.matrixLeDist_9 z y s, dist_comm z y ▸ c.matrixLeDist_9 y z s⟩).trans_lt
      (by nlinarith [dist_nonneg (x := z) (y := y), Real.sqrt_nonneg (c.valEq c)])
  refine ⟨_, image_mem_map ((c.tendstoGtMatrix_21 y hy).eventually
    (Metric.ball_mem_nhds _ (div_pos hε four_pos))), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hs hs'
  have h₁ := close s
  have h₂ := close s'
  show |conePairing z (c.fiber (homogeneousCoords s)) - conePairing z (c.fiber (homogeneousCoords s'))| < ε
  rw [abs_lt] at h₁ h₂ hs hs' ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, hs.1, hs.2, hs'.1, hs'.2]

theorem mulLeMatrix_5 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => conePairing z (c.fiber (homogeneousCoords s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ conePairing (c.supportMemIdeal g hg q) (subInProof_42 fun _ => z) := by
  have := cofiniteFilter (K := K)
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hC : 0 ≤ (q : ℝ) * √(c.valEq c) + radius (c.supportMemIdeal g hg q) * √q :=
    add_nonneg (mul_nonneg hq (Real.sqrt_nonneg _)) (mul_nonneg (valueNonneg _) (Real.sqrt_nonneg _))
  refine aLeB_11 (C := (q : ℝ) * √(c.valEq c) + radius (c.supportMemIdeal g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, -, hy, -, d⟩ := L2Filtration.rangeStrictBound z hδ
  have e₀ := (constIdentityMulIdentityGt hg q).mulLeMatrix_3 (c := stepConst_2 y hy) (c' := c)
    (x := subInProof_42 fun _ : Fin q => y) (y := c.supportMemIdeal g hg q) (fun a => by rw [← stepConstIdentity y hy hg q, SaturatedFiltration.supportMemIdeal, IsL2Filtration.stepEqApp])
    (fun a => by rw [SaturatedFiltration.supportMemIdeal, IsL2Filtration.stepEqApp])
  rw [matrixIdentity] at e₀
  have e₁ := mul_le_mul_of_nonneg_left
    (le_of_tendsto' (hr.sub (c.tendstoGtMatrix_21 y hy)) fun s => c.matrixLeDist_9 z y s) hq
  have ddImpl : dist (subInProof_42 fun _ : Fin q => y) (subInProof_42 fun _ => z) = √q * dist z y := by
    rw [← Real.sqrt_sq dist_nonneg, distIdentity_61, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul hq, Real.sqrt_sq dist_nonneg, dist_comm]
  have e₂ := matrixLeDist (c.supportMemIdeal g hg q) (subInProof_42 fun _ : Fin q => y) (subInProof_42 fun _ => z)
  rw [ddImpl] at e₂
  have e₃ := mul_le_mul_of_nonneg_left d.le hC
  nlinarith

end SaturatedFiltration
end BinaryForms
end ArithmeticProofFramework
