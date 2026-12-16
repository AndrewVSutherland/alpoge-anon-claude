module

public import P.Framework.GaussianModels.StepRankIntegrals.StepGt

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RealValuedLattice

private theorem relBound_90 {L : Type*} [CompleteRankLattice L] (p q : L) : val p ≤ val q + rel p q := by
  have := strictMonotoneLe (inf_le_right : p ⊓ q ≤ q); unfold rel; linarith

variable {L : Type*} [CompleteRankLattice L] (hm : totalRank L = 1)
include hm

theorem relLeDist_5 (x y : L2Filtration L) {a b : ℝ} (h : b ≤ a) :
    (a - b) * rel (x.step a) (y.step b) ≤ dist x y := by
  have hi := integrableGtRel_2 x y
  have hptImpl : ∀ c ∈ Icc b a, rel (x.step a) (y.step b) ≤ rel (x.step c) (y.step c) :=
    fun c hc => (relBound_3 (x.anti hc.2) _).trans (relBound _ (y.anti hc.1))
  calc (a - b) * rel (x.step a) (y.step b) = ∫ _ in Icc b a, rel (x.step a) (y.step b) := by
        simp [Real.volume_real_Icc_of_le h]
    _ ≤ ∫ c in Icc b a, rel (x.step c) (y.step c) :=
        setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn measurableSet_Icc hptImpl
    _ ≤ ∫ c, rel (x.step c) (y.step c) :=
        setIntegral_le_integral hi (Eventually.of_forall fun c => relNonneg _ _)
    _ ≤ dist x y := relLeDist_3 hm x y

variable {I : Type*} {l : Filter I} {x : I → L2Filtration L} {y : L2Filtration L} (h : Tendsto x l (𝓝 y))
include h

theorem tendstoGtRel_4 {a b : ℝ} (lt : b < a) :
    Tendsto (fun i => rel ((x i).step a) (y.step b)) l (𝓝 0) ∧
      Tendsto (fun i => rel (y.step a) ((x i).step b)) l (𝓝 0) := by
  have hd : Tendsto (fun i => dist (x i) y / (a - b)) l (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.1 h).div_const (a - b)
  have hab : 0 < a - b := sub_pos.2 lt
  refine ⟨squeeze_zero (fun _ => relNonneg _ _) (fun i => ?_) hd,
    squeeze_zero (fun _ => relNonneg _ _) (fun i => ?_) hd⟩
  · rw [le_div_iff₀ hab, mul_comm]; exact relLeDist_5 hm _ _ lt.le
  · rw [le_div_iff₀ hab, mul_comm, dist_comm]; exact relLeDist_5 hm _ _ lt.le

theorem stepIdentity_36 [l.NeBot] {G : ℝ → ℝ} (cont : Continuous G)
    (lim : ∀ b, Tendsto (fun i => val ((x i).step b)) l (𝓝 (G b))) (b : ℝ) :
    val (y.step b) = G b := by
  have up : ∀ c d, c < d → val (y.step d) ≤ G c := fun c d hcd =>
    le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using (lim c).add (tendstoGtRel_4 hm h hcd).2)
      fun i => relBound_90 _ _
  have totalDegreeIffEval : ∀ c d, c < d → G d ≤ val (y.step c) := fun c d hcd =>
    le_of_tendsto_of_tendsto' (lim d)
      (by simpa using tendsto_const_nhds.add (tendstoGtRel_4 hm h hcd).1)
      fun i => relBound_90 _ _
  apply le_antisymm
  · exact ge_of_tendsto (cont.tendsto b |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Iio b) fun c hc => up c b hc)
  · exact le_of_tendsto (cont.tendsto b |>.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Ioi b) fun d hd => totalDegreeIffEval b d hd)

theorem tendstoGtStep_9 {b : ℝ} (cont : ContinuousAt (fun c => val (y.step c)) b) :
    Tendsto (fun i => rankDistance ((x i).step b) (y.step b)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, traceInProof_6⟩ := Metric.continuousAt_iff.1 cont (ε / 4) (by positivity)
  have isOpenMemTarget : ∀ c, |c - b| < δ → |val (y.step c) - val (y.step b)| < ε / 4 := fun c hc => by
    simpa [Real.dist_eq] using traceInProof_6 (by simpa [Real.dist_eq] using hc)
  have h1 := isOpenMemTarget (b - δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have h2 := isOpenMemTarget (b + δ / 2) (by rw [abs_lt]; constructor <;> linarith)
  have e1 := (tendstoGtRel_4 hm h (a := b) (b := b - δ / 2) (by linarith)).1
  have e2 := (tendstoGtRel_4 hm h (a := b + δ / 2) (b := b) (by linarith)).2
  filter_upwards [(tendsto_order.1 e1).2 (ε / 4) (by positivity),
    (tendsto_order.1 e2).2 (ε / 4) (by positivity)] with i r1 r2
  have t1 := relBound_2 ((x i).step b) (y.step (b - δ / 2)) (y.step b)
  have t2 := relBound_2 (y.step b) (y.step (b + δ / 2)) ((x i).step b)
  have s1 : rel (y.step (b - δ / 2)) (y.step b) = val (y.step (b - δ / 2)) - val (y.step b) := by
    rw [relEqSub_2, sup_eq_left.2 (y.anti (by linarith))]
  have s2 : rel (y.step b) (y.step (b + δ / 2)) = val (y.step b) - val (y.step (b + δ / 2)) := by
    rw [relEqSub_2, sup_eq_left.2 (y.anti (by linarith))]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (valueNonneg_8 _ _), relIdentity_2]
  rw [abs_lt] at h1 h2
  linarith

end L2Filtration
end ArithmeticProofFramework
