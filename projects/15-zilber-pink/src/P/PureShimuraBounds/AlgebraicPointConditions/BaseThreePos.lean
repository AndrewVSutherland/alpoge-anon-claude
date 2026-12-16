import P.PureShimuraBounds.AlgebraicPointConditions.DimIsLeast
import P.PureShimuraBounds.AlgebraicPointConditions.ExplicitConstantsFormCondition2
import P.PureShimuraBounds.AlgebraicPointConditions.AevalNeEval
import P.PureShimuraBounds.AlgebraicPointConditions.DifferentiableOnIdentity

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.U
open PureShimura PureShimura.mvPolynomialInProof_2 PureShimura.LinearIndependentEvalCondition MvPolynomial Set PureShimuraBounds.K
open SiegelOptimalBounds (MvPolynomialEvalCondition_5)

theorem starIdentityBound_2 {R : ℕ} (b : ContainsSpecialLinearImpl R) : (starIdentity_4 0 b).mvPolynomialInProof_3 20 ≤ A 1 R := by
  have k : ∀ j, (starIdentity_4 0 b).mvPolynomialInProof_3 j ≤ ack 5 (R + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
    ((starIdentity_4 0 b).succImpl j).trans_le ((ack_mono_right 4 i).trans_eq (ack_succ_succ 4 _).symm)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 19 ≤ R from le_trans (by decide) b)
  refine (k 20).trans ((ack_mono_right 5 ?_).trans_eq (ack_succ_succ 5 (r + 18)).symm)
  exact le_trans (by simp only [ack_two]; omega) (ack_mono_left (r + 18) (show 2 ≤ 6 by omega))
theorem baseThreePos (v : padicAlgCl) (ch : BasisDifferentiableCondition) (fx : SiegelOptimalBounds.subgroupRingAut) : FrameContainsSpecialLinearCondition := fun D C b c _ _ _ _ g N _ _ _ _ mvPolynomialLeFinrank V w => by
  have B := (C.base 3 three_pos dvd_rfl).1
  have h := subringInProof_30 v B
  obtain ⟨d, d0, d1, d2, d3⟩ := AlgebraicNumbersMatrixIntermediate.subfieldIff (Γ := D.subMembership 3) v.lv v.fr v.ho h.g1
  obtain ⟨k, k1Impl, -, mvPolynomialInProof, k2Impl, -, primeInProof⟩ := N.bs
  refine ⟨?_, fun δ ⟨T, t, e⟩ => ?_⟩
  · obtain ⟨T, t, e⟩ := w
    obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h.n.wf (range fun δ : ℕ => {J ∈ D.X | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, IsForm D.L D.y₀ (D.subMembership 3) k f},
      ∀ B, IsFrame D.L D.y₀ J B → f B = 0}) (range_nonempty _)
      (forall_mem_range.2 fun δ => h.e ▸ ⟨_, fun f a => t f a.1, rfl⟩)
    exact ⟨δ, _, fun _ => And.right, e.trans (Subset.antisymm (fun J j => ⟨j.1, fun f a => j.2 f a.1⟩) fun J j =>
      ⟨j.1, fun f a => (t f a).elim fun k b => (m ⟨δ + k, rfl⟩ (fun J j => ⟨j.1, fun f a => j.2 f
        ⟨a.1, a.2.imp fun _ z => ⟨z.1.trans le_self_add, z.2⟩⟩⟩) j).2 f ⟨a, k, le_add_self, b⟩⟩)⟩
  obtain ⟨w1Impl, w2Impl, submoduleExpSym⟩ := mvPolynomialLeFinrank δ V ⟨{P | SiegelOptimalBounds.SubfieldWittVectorCondition univ δ P ∧ ∀ y ∈ V, eval (C.θ 3 y) P = 0}, fun _ => And.left, Subset.antisymm
    (fun y u => ⟨(e.le u).1, fun P p => p.2 y u⟩) fun y u => e.ge ⟨u.1, fun f i G j => by
      obtain ⟨n, l, o⟩ := t f i
      obtain ⟨φ, ⟨a1, a2, a3⟩, a⟩ := d2 f n o
      obtain ⟨P, p1, p2⟩ := primeInProof n (φ ^ k) ⟨pow_mem (fMemMinpolyIdentity v.nu a1 a3) k, matrixInProof_263 a2 k⟩
      refine (mul_eq_zero.1 ((a y G j).trans (pow_eq_zero_iff mvPolynomialInProof.ne' |>.1 ((p2 y u.1).trans (u.2 P ⟨⟨⟨n, l, p1⟩, fun _ => trivial⟩,
        fun x s => ?_⟩))))).resolve_right (pow_ne_zero _ (d0 y G j))
      obtain ⟨H, r⟩ := d1 x (e.le s).1
      exact (p2 x (e.le s).1).symm.trans (pow_eq_zero_iff mvPolynomialInProof.ne' |>.2 ((a x H r).symm.trans
        (mul_eq_zero_of_left ((e.le s).2 f i H r) _)))⟩⟩
  have g' : ContainsSpecialLinearImpl (c δ + b) := g.trans le_add_self
  have : mulIdentity (starIdentity_4 0 g') k 0 := ⟨k1Impl.trans le_add_self⟩
  have : mulIdentity (starIdentity_4 0 g') (C.r 3) 0 := ⟨N.r.trans le_add_self⟩
  have : mulIdentity (starIdentity_4 0 g') (c δ) 0 := ⟨le_self_add⟩
  have z : k * (1 + (starIdentity_4 0 g').mvPolynomialInProof_3 2 ^ MixedSiegelBounds.A.kkImpl (Fintype.card (Fin (C.r 3)))) ≤ A 1 (c δ + b) := by
    rw [MixedSiegelBounds.A.kkImpl]
    exact (subgroupEquivEval (starIdentity_4 0 g') _ 20).trans (starIdentityBound_2 g')
  unfold Comp Optimal defect dim chains Subvariety
  rw [show Closed D.L D.y₀ (congruenceSubgroup D.L D.y₀ 3) = _ from h.e]
  refine ⟨w1Impl, (Nat.cast_le.1 w2Impl).trans ((subgroupEquivEval (starIdentity_4 0 g') _ 20).trans (starIdentityBound_2 g')), fun W o => ⟨W, ?_, ⟨o.1, subset_rfl⟩, fun _ u _ => u.2⟩⟩
  obtain ⟨𝒢, q1Impl, q2Impl⟩ := MixedSiegelBounds.A.univCard fx B.model o.1 (ω := (starIdentity_4 0 g').mvPolynomialInProof_3 2) (subgroupEquivEval _ _ _) fun i => let ⟨_, P, a, p⟩ := submoduleExpSym W o i
    ⟨P, p.1, polynomialInProof_3.admValuationBound p.2.1 ((Nat.cast_le.1 a).trans (subgroupEquivEval _ _ _)), p.2.2⟩
  refine ⟨{f | (∃ n ≤ A 1 (c δ + b), IsForm D.L D.y₀ (D.subMembership 3) n f) ∧ ∀ y ∈ W, ∀ G, IsFrame D.L D.y₀ y G → f G = 0},
    fun _ => And.left, Subset.antisymm (fun y u => ⟨(q2Impl.le u).1, fun f p => p.2 y u⟩) fun y u => q2Impl.ge ⟨u.1, fun P p => ?_⟩⟩
  obtain ⟨⟨n, l, m⟩, -⟩ := q1Impl P p
  obtain ⟨S, s1, s2⟩ := B.model.aevalIdentity_3 y u.1
  have x : ∀ y, eval (C.θ 3 y) ((∏ i ∈ S, X i) * P) = (∏ i ∈ S, C.θ 3 y i) * eval (C.θ 3 y) P := fun y => by simp
  have a : matrixInProof_18 D (D.subMembership 3) (k * (1 + n)) fun y => eval (C.θ 3 y) ((∏ i ∈ S, X i) * P) := fun γ i y j => by
    have := (IsHomogeneous.prod S X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i).mul m
    rw [← Finset.card_eq_sum_ones, N.one S s1] at this
    rw [pow_mul, ← mvPolynomialIdentity_11 this]
    exact congrArg (eval · _) (funext fun l => (k2Impl l).2 γ i y j)
  obtain ⟨f, f1, f2⟩ := d3 _ _ (mvPolynomialMemMinpolyIdentity B.differentiableAtGtTop _).1 a (AlgebraicNumbersMatrixIntermediate.differentiableOnIdentity_2 v.lv ch v.nu three_pos B s1 (mvPolynomialMemMinpolyIdentity B.differentiableAtGtTop P).2 a x)
  obtain ⟨G, j⟩ := d1 y u.1
  have := u.2 f ⟨⟨_, (Nat.mul_le_mul_left k (Nat.add_le_add_left l 1)).trans z, f1⟩, fun t i H r => by
    rw [f2 t H r, x, (q2Impl.le i).2 P p, mul_zero, zero_div]⟩ G j
  rw [f2 y G j, x, div_eq_zero_iff, mul_eq_zero] at this
  exact (this.resolve_right (pow_ne_zero _ (d0 y G j))).resolve_left s2

end PureShimuraBounds.U
