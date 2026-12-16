module

public import P.MetricUltralimits.CAT0Ultralimits.MetricSpaceDist
public import P.Framework.SubmoduleSystems.CAT0Geometry.UnivEqProj

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace IsCompleteCAT0
variable {ι G : Type*} [Group G] {X : ι → Type*} [∀ a, MetricSpace (X a)] [∀ a, IsCompleteCAT0 (X a)]
  [∀ a, MulAction G (X a)] [∀ a, IsIsometricSMul G (X a)]

theorem distLeR_6 [Fintype ι] {w : ι → ℝ} (hw : ∀ a, 0 < w a) {K : ∀ a, Set (X a)} (hK : ∀ a, IsClosedConvexNonempty (K a))
    (x : ∀ a, X a) (hx : ∀ (g : G) a, g • x a ∈ K a) {r : ℝ}
    (hr : ∀ g : G, ∑ a, w a * dist (g • x a) (x a) ^ 2 ≤ r) :
    ∃ p : ∀ a, X a, (∀ a, p a ∈ K a) ∧ (∀ (g : G) a, g • p a = p a) ∧ ∑ a, w a * dist (p a) (x a) ^ 2 ≤ r := by
  let Y : ι → Type _ := fun a => metricSpaceDist ⟨√(w a), Real.sqrt_pos.2 (hw a)⟩ (X a)
  let c : PiLp 2 Y → ∀ a, X a := fun p a => p.ofLp a
  have distEqSubmodule : ∀ p q : PiLp 2 Y, dist p q ^ 2 = ∑ a, w a * dist (c p a) (c q a) ^ 2 := fun p q => by
    have e : ∑ a, w a * dist (c p a) (c q a) ^ 2 = ∑ a, dist (p.ofLp a) (q.ofLp a) ^ (2 : ℝ) :=
      Finset.sum_congr rfl fun a _ => by
        change _ = (√(w a) * dist (c p a) (c q a)) ^ (2 : ℝ)
        rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hw a).le]
    rw [e, PiLp.dist_eq_sum (by norm_num), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  let : MulAction G (PiLp 2 Y) :=
    { smul := fun g p => WithLp.toLp 2 fun a => (g • c p a : X a)
      one_smul := fun p => congrArg (WithLp.toLp 2) (funext fun a => one_smul G (c p a))
      mul_smul := fun g h p => congrArg (WithLp.toLp 2) (funext fun a => mul_smul g h (c p a)) }
  have smul_apply : ∀ (g : G) (p : PiLp 2 Y) a, c (g • p) a = g • c p a := fun _ _ _ => rfl
  have : IsIsometricSMul G (PiLp 2 Y) := ⟨fun g => Isometry.of_dist_eq fun p q => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distEqSubmodule, distEqSubmodule]
    simp only [smul_apply, dist_smul]⟩
  have cont : ∀ a, Continuous fun p => c p a := fun a => by
    refine (LipschitzWith.of_dist_le_mul (K := (√(w a)).toNNReal⁻¹) fun p q => ?_).continuous
    rw [NNReal.coe_inv, Real.coe_toNNReal _ (Real.sqrt_nonneg _), le_inv_mul_iff₀ (Real.sqrt_pos.2 (hw a))]
    exact PiLp.dist_apply_le p q a
  have conv : IsClosedConvexNonempty {p : PiLp 2 Y | ∀ a, c p a ∈ K a} := by
    refine ⟨?_, fun p hp q hq t ht a => ?_, WithLp.toLp 2 fun a => (hK a).ne.some, fun a => (hK a).ne.some_mem⟩
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun a => (hK a).closed.preimage (cont a)
    · have e : c (geodesicPoint p q t) a = geodesicPoint (c p a) (c q a) t :=
        (ofLpIdentity p q ht a).trans (pIdentityDist (X := X a) _ _ _ ht)
      exact e ▸ (hK a).convex _ (hp a) _ (hq a) t ht
  have tendstoGtAtTop : 0 ≤ r := le_trans (Finset.sum_nonneg fun a _ => mul_nonneg (hw a).le (sq_nonneg _)) (hr 1)
  obtain ⟨p, hp, fix, isOpenMemTarget⟩ := distLeR_2 (G := G) conv (WithLp.toLp 2 x) √r hx fun g =>
    Real.le_sqrt_of_sq_le ((distEqSubmodule _ _).trans_le (hr g))
  exact ⟨c p, hp, fun g a => congrArg (fun q => c q a) (fix g),
    (distEqSubmodule p (WithLp.toLp 2 x)).symm.trans_le ((Real.le_sqrt dist_nonneg tendstoGtAtTop).1 isOpenMemTarget)⟩

theorem distBound_87 (s : Finset ι) {w : ι → ℝ} (hw : ∀ a ∈ s, 0 < w a) {K : ∀ a, Set (X a)}
    (hK : ∀ a, IsClosedConvexNonempty (K a)) (o : ∀ a, X a) (ho : ∀ (g : G) a, g • o a = o a) (x : ∀ a, X a)
    (hx : ∀ (g : G) a, g • x a ∈ K a) :
    ∃ (p : ∀ a, X a) (g₀ : G), (∀ a, p a ∈ K a) ∧ (∀ g : G, ∀ a ∈ s, g • p a = p a) ∧
      ∑ a ∈ s, w a * dist (p a) (x a) ^ 2 ≤ 2 * ∑ a ∈ s, w a * dist (g₀ • x a) (x a) ^ 2 := by
  classical
  let f : G → ℝ := fun g => ∑ a ∈ s, w a * dist (g • x a) (x a) ^ 2
  have bdd : BddAbove (Set.range f) := by
    refine ⟨∑ a ∈ s, w a * (2 * dist (x a) (o a)) ^ 2, Set.forall_mem_range.2 fun g => ?_⟩
    refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hw a ha).le
    have h := dist_triangle_right (g • x a) (x a) (o a)
    rw [← ho g a, dist_smul, ho g a, ← two_mul] at h
    exact pow_le_pow_left₀ dist_nonneg h 2
  have isOpenMemTarget : ∃ g₀, ∀ g, f g ≤ 2 * f g₀ := by
    have one : f 1 = 0 := by simp [f]
    rcases (one.ge.trans (le_ciSup bdd 1)).eq_or_lt with h | h
    · exact ⟨1, fun g => by rw [one, mul_zero, h]; exact le_ciSup bdd g⟩
    · obtain ⟨g₀, h₀⟩ := exists_lt_of_lt_ciSup (half_lt_self h)
      exact ⟨g₀, fun g => by linarith [le_ciSup bdd g]⟩
  obtain ⟨g₀, h₀⟩ := isOpenMemTarget
  obtain ⟨p, mem, fix, le⟩ := distLeR_6 (G := G) (X := fun a : s => X a) (w := fun a => w a)
    (fun a => hw a a.2) (fun a => hK a) (fun a => x a) (fun g a => hx g a) (r := 2 * f g₀)
    fun g => (Finset.sum_coe_sort s fun a => w a * dist (g • x a) (x a) ^ 2).trans_le (h₀ g)
  refine ⟨fun a => if h : a ∈ s then p ⟨a, h⟩ else x a, g₀, fun a => ?_, fun g a ha => ?_, le_trans ?_ le⟩
  · dsimp only
    split_ifs with h
    exacts [mem ⟨a, h⟩, by simpa using hx 1 a]
  · simpa only [dite_eq_left ha] using fix g ⟨a, ha⟩
  · rw [← Finset.sum_coe_sort s]
    exact (Finset.sum_congr rfl fun a _ => by simp only [dite_eq_left a.2]).le

end IsCompleteCAT0
end ArithmeticProofFramework
