module

public import P.Framework.TensorValuations.LiouvilleFlats.CutAndInteriorCoordinatesLe
public import P.Framework.TensorValuations.LiouvilleFlats.EuclideanSpaceSingle

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks

namespace Liouville

theorem distLePos {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane) (e : weierstrassCurveSubmodule → Λ) (π : EuclideanPlane → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = euclideanSpaceSingle l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1 := by
  classical
  obtain ⟨t, htsImpl, ht⟩ := (isCompact_closedBall (0 : EuclideanPlane) 1).elim_nhds_subcover
    (fun x => Metric.ball x κ) fun x _ => Metric.ball_mem_nhds x hκ
  let S := t ∪ univ.image euclideanSpaceSingle
  let e : weierstrassCurveSubmodule → S := fun l => ⟨euclideanSpaceSingle l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  refine ⟨S, inferInstance, inferInstance, Subtype.val, e, fun p =>
    if h : ∃ c ∈ t, p ∈ Metric.ball c κ then ⟨h.choose, mem_union_left _ h.choose_spec.1⟩
    else e (0, true),
    Subtype.val_injective, fun _ => rfl, fun p hp => ?_⟩
  obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 (ht (mem_closedBall_zero_iff.2 hp))
  have h : ∃ c ∈ t, p ∈ Metric.ball c κ := ⟨c, hc, hpc⟩
  simp only [h, ↓reduceDIte]
  exact ⟨(Metric.mem_ball.1 h.choose_spec.2).le, mem_closedBall_zero_iff.1 (htsImpl _ h.choose_spec.1)⟩

theorem injectiveInProof_36 : Function.Injective euclideanSpaceSingle := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h' := congrArg (fun x : EuclideanPlane => (x 0, x 1)) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> first | rfl | norm_num [euclideanSpaceSingle] at h'

theorem distIdentity_130 (b c : Bool) : dist (euclideanSpaceSingle (0, b)) (euclideanSpaceSingle (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [euclideanSpaceSingle, Real.dist_eq]

variable {Λ : Type} {pos : Λ → EuclideanPlane} {e : weierstrassCurveSubmodule → Λ}

def LiouvilleCondition (e : weierstrassCurveSubmodule → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem injectiveZeroNeOne (he : ∀ l, pos (e l) = euclideanSpaceSingle l) (b c : Bool) :
    LiouvilleCondition e (e (0, b)) (e (1, c)) := by
  intro i b' h
  have inj : Function.Injective e := fun l l' h => injectiveInProof_36 (by rw [← he l, ← he l', h])
  exact zero_ne_one (α := Fin 2) ((congrArg Prod.fst (inj (Prod.mk.inj h).1)).trans
    (congrArg Prod.fst (inj (Prod.mk.inj h).2)).symm)

theorem sumLeMul_6 (he : ∀ l, pos (e l) = euclideanSpaceSingle l) (f : TensorValuation Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, LiouvilleCondition e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ s ^ 2 * 128 := fun b c => by
    have := pow_le_pow_left₀ (f.valueNonneg_14 _ _) (h _ _ (injectiveZeroNeOne he b c)) 2
    rwa [mul_pow, he, he, distIdentity_130] at this
  have hq := f.distBound_4 (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.orCommEq (e (1, true)) (e (0, false)), f.orCommEq (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  nlinarith [hs, side true true, side false true, side false false, side true false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem polynomialLeLog_2 (f : TensorValuation Λ) (e : weierstrassCurveSubmodule → Λ) (Q : Type) [Fintype Q] [DecidableEq Q]
    [Nonempty Q] :
    f.val (labelledTensor (cutAndInteriorCoordinates Q) e) ≤
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have hNeInProof : cutAndInteriorCoordinates Q ≠ 0 := fun h => by simpa [cutAndInteriorCoordinates] using congrFun h fun _ => Classical.ofNonempty
  refine (f.mono _ (logIdentity (fun (i : Fin 2) b => (i, !b)) fun _ => Q) e
    (IsRationalTensorRestriction.sub' (fun _ q _ => q) fun z => by simp [cutAndInteriorCoordinates, logIdentity]) hNeInProof).trans_eq ?_
  rw [f.logIdentity, sum_mul]
  rfl

theorem distBound_133 (F : Flat) {ι : Type} (l : ι → LabelledTensor EuclideanPlane) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1)
    {δ κ : ℝ} (hκ : 0 < κ) (sideInProof_6 : ∀ i, 4 * (κ * (l i).logCard_3) ≤ δ) :
    ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → EuclideanPlane) (e : weierstrassCurveSubmodule → Λ) (π : EuclideanPlane → Λ),
      (∀ l, pos (e l) = euclideanSpaceSingle l) →
      (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : LabelledTensor EuclideanPlane) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.logCard_3 ≤ N →
        (∀ G : Flat, G.MemUnivCondition → G.IsPositivelyHomogeneous → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : TensorValuation Λ, f.MemUnivCondition → (∀ p q, LiouvilleCondition e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (labelledTensor (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤
            f.val (labelledTensor (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (labelledTensor x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, hr⟩ := posBound κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN hvImpl f hf hd => ?_⟩
  by_contra! hc
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨G, hG, hCoeffEqBy, hEqInProof_36⟩ := hr Λ pos e he MemConstMaxMaxData.memUniv f hf hd h1.le
  have back : ∀ z : LabelledTensor EuclideanPlane, (∀ u, ‖z.y u‖ ≤ 1) → ∀ M, z.SupportBoxLogCardLE M →
      G.val z ≤ f.val (labelledTensor z.T (π ∘ z.y)) + 2 * κ * M := fun z hz M hM => by
    have h4 : G.val z ≤ G.val (labelledTensor z.T (pos ∘ π ∘ z.y)) + κ * M :=
      G.logBoundAddLeAdd (x := labelledTensor z.T (pos ∘ π ∘ z.y)) hM z.y hκ.le fun u => by
        rw [G.d_eq_dist, dist_comm]; exact (hπ _ (hz u)).1
    have h5 : G.val (labelledTensor z.T (pos ∘ π ∘ z.y)) ≤ f.val (labelledTensor z.T (π ∘ z.y)) + κ * M :=
      hEqInProof_36 (labelledTensor z.T (π ∘ z.y)) M hM fun u => (hπ _ (hz u)).2
    linarith
  have hvx := hvImpl G hG hCoeffEqBy fun i => by
    have h6Impl : F.val (labelledTensor (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).logCard_3 :=
      F.logBoundAddLeAdd (x := l i) (l i).univMemUniv _ hκ.le fun u => by
        rw [F.d_eq_dist]; exact (hπ _ (hl i u)).1
    linarith [back (l i) (hl i) _ (l i).univMemUniv, h2 i, sideInProof_6 i]
  obtain ⟨A, hA, hA'⟩ := x.univMemUniv
  linarith [back x hx N ⟨A, hA, hA'.trans hN⟩]

end Liouville

end ArithmeticProofFramework
