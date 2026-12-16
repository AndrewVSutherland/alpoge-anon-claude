module

public import P.Framework.SubmoduleSystems.CAT0Geometry.UnivEqProj
import P.Framework.SubmoduleSystems.CAT0Geometry.NotFalseNotTrue
import P.Framework.SubmoduleSystems.CAT0Geometry.FixedPoints
import P.Framework.SubmoduleSystems.CAT0Geometry.LeOfTendstoOfTendstoConstMul

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

theorem distBound_119 (q : ℕ) (x : (Fin q → Bool) → X) :
    ∑ s, dist (x s) (x fun i => !s i) ^ 2 ≤
      ∑ s, ∑ i, dist (x s) (x (Function.update s i (!s i))) ^ 2 :=
  distLeDistUpdate x
theorem distBound_76 {G : Type} [Group G] [Fintype G] [MulAction G X] [IsIsometricSMul G X] (y : X)
    (n : ℕ) :
    (∑ g : Fin (n + 1) → G, dist (distLimUnder (fun k => if h : k < n + 1 then g ⟨k, h⟩ • y else y) n)
      (proj (MulAction.fixedPoints G X) y) ^ 2) / (Fintype.card G : ℝ) ^ (n + 1)
      ≤ dist y (proj (MulAction.fixedPoints G X) y) ^ 2 / (n + 1) :=
  distBound_154 y n
theorem distBound_101 {K : Set X} (h : IsClosedConvexNonempty K) (u y : X) :
    dist u (proj K y) ^ 2 ≤ dist u (proj K u) ^ 2 + dist u y ^ 2 := by
  have hq := (projLeDist h y).2 (proj K u) (projMembership h u)
  have logbInProof_3 := distBound_4 u y (proj K u) (proj K y)
  have hb : dist (proj K u) (proj K y) ≤ dist u y := by
    simpa [dist_comm] using (lipschitzWithProj h).dist_le_mul u y
  rw [dist_comm (proj K y) (proj K u)] at hq
  nlinarith [sq_nonneg (dist u y - dist (proj K u) (proj K y)), dist_comm y (proj K u)]
theorem distBound_178 {r : Type} [DecidableEq r] {K : Finset r → Set X} (h : CommuteMvPolynomialCondition K) (y : X)
    (S T : Finset r) :
    dist y (proj (K (S ∩ T)) y) ^ 2 ≤ dist y (proj (K S) y) ^ 2 + dist y (proj (K T) y) ^ 2 := by
  have hb := h.projMembership S T (proj (K T) y) (projMembership (h.cc T) y)
  have h1 := distBound_14 (h.cc (S ∩ T)) y hb
  have h2 := distBound_101 (h.cc S) y (proj (K T) y)
  exact (pow_le_pow_left₀ dist_nonneg h1 2).trans h2
theorem distProj {γ : ℝ≥0 → X} {c : ℝ} (h : DistLimUnderCondition γ c) : IsGeodesicallyConcave (limUnderAtTop γ) :=
  h.leOfTendstoOfTendstoConstMul_2
theorem distLeR_3 {x y : ℕ → X} {r : ℝ} (n : ℕ) (h : ∀ i ≤ n, dist (x i) (y i) ≤ r) :
    dist (distLimUnder x n) (distLimUnder y n) ≤ r := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [addIdentity_234, addIdentity_234]
    have hm := addMemIcc_2 n
    refine (dist_geodesicPoint_le _ _ _ _ hm).trans ?_
    have a := ih fun i hi => h i (by omega)
    have b := h (n + 1) le_rfl
    nlinarith [hm.1, hm.2]
theorem kMembership_4 {K : Set X} (hK : IsGeodesicallyConvex K) {x : ℕ → X} (n : ℕ) (h : ∀ i ≤ n, x i ∈ K) :
    distLimUnder x n ∈ K := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [addIdentity_234]
    exact hK _ (ih fun i hi => h i (by omega)) _ (h (n + 1) le_rfl) _ (addMemIcc_2 n)
theorem succDistGt {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] {f : X → Y} (hf : Isometry f)
    (x : ℕ → X) (n : ℕ) :
    f (distLimUnder x n) = distLimUnder (fun i => f (x i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [addIdentity_234, addIdentity_234, lipschitzDistEqEq hf _ _ (addMemIcc_2 n), ih]
theorem distLePow_9 {x : ℕ → X} {p : X} {r : ℝ} (n : ℕ) (hr : ∀ i ≤ n, dist (x i) p ≤ r)
    (h : ∀ i < n, dist (distLimUnder x i) p ^ 2 + dist p (x (i + 1)) ^ 2 ≤
      dist (distLimUnder x i) (x (i + 1)) ^ 2) :
    dist (distLimUnder x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  induction n with
  | zero =>
    simpa [distLimUnder] using pow_le_pow_left₀ dist_nonneg (hr 0 le_rfl) 2
  | succ n ih =>
    have hD := ih (fun i hi => hr i (by omega)) fun i hi => h i (by omega)
    have hs := distBound_153 (addMemIcc_2 n) (h n (by omega))
    have hu := pow_le_pow_left₀ dist_nonneg (hr (n + 1) le_rfl) 2
    rw [addIdentity_234]
    have := addBound_140 n hD (hs.trans (by gcongr))
    simpa using this
end IsCompleteCAT0

end ArithmeticProofFramework
