module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
public import P.Framework.GaussianModels.StepRankIntegrals.ClosedSubmoduleSystemAction

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

theorem RealValuedLattice.subStrictBound_5 {L : Type*} [Lattice L] [RealValuedLattice L] {D : Set L} {x : L}
    (dir : DirectedOn (· ≤ ·) D) (ne : D.Nonempty) (h : IsLUB D x) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ∈ D, val x - val n < ε := by
  obtain ⟨b, hb, hvImpl⟩ :=
    existsIsLUB dir ne ⟨val x, forall_mem_image.2 fun _ hn => strictMonotoneLe (h.1 hn)⟩
  obtain rfl := hb.unique h
  obtain ⟨_, ⟨n, hn, rfl⟩, lt, -⟩ := hvImpl.exists_between (sub_lt_self (val b) hε)
  exact ⟨n, hn, by linarith⟩

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem}

structure DerivationIntermediateFieldCondition (T : ClosedSubmoduleSystem) (P : Set (T.Sub Unit)) : Prop where
  mem : ∀ n ∈ P, n ∈ T.L Unit
  bdd : ∀ n ∈ P, ∃ φ, T.BoundedDegreeImpl n φ
  sup : ∀ n ∈ P, ∀ n' ∈ P, n ⊔ n' ∈ P
  inf : ∀ n ∈ P, ∀ n' ∈ P, n ⊓ n' ∈ P
  finrankEqSubmodule : ∀ n ∈ P, ∀ ϑ, T.scale ϑ n ∈ P
  ne : P.Nonempty

theorem nIdentityMem : T.o ∈ T.L Unit := nIdentity T.o ▸ T.pow_mem Unit
theorem lubMem : T.o ∈ T.C Unit := T.L_le_C Unit nIdentityMem

theorem BoundedDegreeImpl.mono {n : T.Sub Unit} {φ φ' : ℝ} (h : T.BoundedDegreeImpl n φ) (le : φ ≤ φ') :
    T.BoundedDegreeImpl n φ' :=
  ⟨(subAddCancelSubNonnegLe le lubMem).trans h.1, h.2.trans (subAddCancelSubNonnegLe (neg_le_neg le) lubMem)⟩

theorem relEqIntegralIdentity {ι : Type} [Fintype ι] {S S' : T.Sub ι} (hS : S ∈ T.L ι)
    (hS' : S' ∈ T.L ι) (h : S' ≤ S) :
    (T.rel S S').toReal = T.toLatticeSystem.logIndex S - T.toLatticeSystem.logIndex S' := by
  rw [LatticeSystem.integralIdentityEqRel (N := T.toLatticeSystem) (⟨S, hS⟩ : T.L ι) ⟨S', hS'⟩, T.rel_eq_zero_of_le h,
    ENNReal.toReal_zero, sub_zero]

theorem shiftIdentity_2 (s : ℝ) (x : T.X) : (x.shift s).pt.1 = T.scale (-s) x.pt.1 := by
  rw [T.scale_eq_shift_neg, neg_neg]; rfl

theorem Action.appIdentity_16 {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ) {I ι : Type} [Fintype ι]
    {f : I → T.Sub ι} {n n' : T.Sub ι} (hf : ∀ i, f i ∈ T.C ι) (hn : n ∈ T.C ι) (hn' : n' ∈ T.C ι)
    (h : IsLUB (Set.range f) n) (h' : IsLUB (Set.range fun i => a.app g (f i)) n') :
    n' = a.app g n := by
  have hm := a.mem g⁻¹ n' hn'
  refine le_antisymm (h'.2 (forall_mem_range.2 fun i => (a.valuationIffComap g (hf i) hn).2 (h.1 ⟨i, rfl⟩))) ?_
  have up : n ≤ a.app g⁻¹ n' := h.2 <| forall_mem_range.2 fun i => by
    rw [← a.valuationIffComap g (hf i) hm, a.appEqS_2 g hn']; exact h'.1 ⟨i, rfl⟩
  exact ((a.valuationIffComap g hn hm).2 up).trans_eq (a.appEqS_2 g hn')

namespace DerivationIntermediateFieldCondition
variable {P : Set (T.Sub Unit)} (h : T.DerivationIntermediateFieldCondition P)
include h

private theorem cDistinct {n : T.Sub Unit} (hn : n ∈ P) : ∃ x : T.X, x.pt.1 = n :=
  let ⟨_, hb⟩ := h.bdd n hn
  mvPolynomialIdentity_10 (h.mem n hn) hb

theorem xMemAlgebraicIndependent {x : T.X} {φ : ℝ} (hφ : x.pt.1 ≤ T.scale (-φ) T.o) (ne : ∃ n ∈ P, n ≤ x.pt.1)
    (lub : ∀ b : T.L Unit, (∀ n ∈ P, n ≤ x.pt.1 → n ≤ b.1) → x.pt ≤ b) :
    x ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨n₀, hn₀, hLe_70⟩ := ne
  obtain ⟨ψ, hψ⟩ := h.bdd n₀ hn₀
  set D : Set (T.L Unit) := {m | m.1 ∈ P ∧ m ≤ x.pt}
  have dir : DirectedOn (· ≤ ·) D := fun m hm m' hm' =>
    ⟨m ⊔ m', ⟨h.sup _ hm.1 _ hm'.1, sup_le hm.2 hm'.2⟩, le_sup_left, le_sup_right⟩
  have isLUB : IsLUB D x.pt := ⟨fun _ hm => hm.2, fun b hb =>
    lub b fun n hn le => hb (a := ⟨n, h.mem n hn⟩) ⟨hn, le⟩⟩
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hR : 0 < |φ| + |ψ| + 1 := by positivity
  set R := |φ| + |ψ| + 1
  have bdd : ∀ z : T.X, n₀ ≤ z.pt.1 → z.pt.1 ≤ x.pt.1 → T.BoundedDegreeImpl z.pt.1 R := fun z lo hi =>
    ⟨(hψ.mono (by linarith [le_abs_self ψ, abs_nonneg φ])).1.trans lo,
      (hi.trans hφ).trans (subAddCancelSubNonnegLe (by linarith [le_abs_self φ, abs_nonneg ψ]) lubMem)⟩
  obtain ⟨m, hm, lt⟩ := RealValuedLattice.subStrictBound_5 dir ⟨⟨n₀, h.mem n₀ hn₀⟩, hn₀, hLe_70⟩ isLUB
    (div_pos (pow_pos hε 2) (mul_pos four_pos hR))
  obtain ⟨y, hy⟩ := h.cDistinct (h.sup _ hm.1 _ hn₀)
  have le : y.pt.1 ≤ x.pt.1 := hy ▸ sup_le hm.2 hLe_70
  have sq := distLeRel x y (bdd x hLe_70 le_rfl) (bdd y (hy ▸ le_sup_right) le)
  rw [relEqIntegralIdentity x.pt.2 y.pt.2 le, T.rel_eq_zero_of_le le, ENNReal.toReal_zero, add_zero] at sq
  have my := RealValuedLattice.strictMonotoneLe (show m ≤ y.pt from show m.1 ≤ y.pt.1 from hy ▸ le_sup_left)
  change _ ≤ 4 * R * (val x.pt - val y.pt) at sq
  have e : 4 * R * (ε ^ 2 / (4 * R)) = ε ^ 2 := by field_simp
  refine ⟨y, show y.pt.1 ∈ P from hy ▸ h.sup _ hm.1 _ hn₀,
    (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  nlinarith

theorem closureMembership_4 {x x' : T.X} (hx : x.pt.1 ∈ P) (hx' : x'.pt.1 ∈ P) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : geodesicPoint x x' τ ∈ closure {x : T.X | x.pt.1 ∈ P} := by
  obtain ⟨φ, hφ⟩ := h.bdd _ hx
  obtain ⟨φ', hφ'⟩ := h.bdd _ hx'
  have lub := L2Point.isLUBGtShift x x' hτ
  have term : ∀ s, (ShiftLattice.shift (τ * s) x.pt ⊓ ShiftLattice.shift (-(1 - τ) * s) x'.pt).1 ∈ P :=
    fun s => h.inf _ (shiftIdentity_2 (τ * s) x ▸ h.finrankEqSubmodule _ hx _) _
      (shiftIdentity_2 (-(1 - τ) * s) x' ▸ h.finrankEqSubmodule _ hx' _)
  have down : ∀ (z : T.X) {s : ℝ}, s ≤ 0 → ShiftLattice.shift s z.pt ≤ z.pt := fun z s hs =>
    (z.monotoneGtShift hs).trans_eq (ShiftLattice.shiftEqA _)
  have up : (geodesicPoint x x' τ).pt ≤ x.pt ⊔ x'.pt := lub.2 <| forall_mem_range.2 fun s => by
    rcases le_total 0 s with hs | hs
    · exact inf_le_right.trans ((down x' (by nlinarith [hτ.2])).trans le_sup_right)
    · exact inf_le_left.trans ((down x (by nlinarith [hτ.1])).trans le_sup_left)
  have hM : (geodesicPoint x x' τ).pt.1 ≤ T.scale (-max φ φ') T.o :=
    (show _ ≤ x.pt.1 ⊔ x'.pt.1 from up).trans <|
      sup_le (hφ.mono (le_max_left _ _)).2 (hφ'.mono (le_max_right _ _)).2
  exact h.xMemAlgebraicIndependent hM ⟨_, term 0, lub.1 ⟨0, rfl⟩⟩
    fun b hb => lub.2 (forall_mem_range.2 fun s => hb _ (term s) (lub.1 ⟨s, rfl⟩))

theorem closureMembership_2 : IsClosedConvexNonempty (closure {x : T.X | x.pt.1 ∈ P}) where
  closed := isClosed_closure
  convex y hy y' hy' τ hτ := Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨z, hz, totalDegreeEqElim⟩ := Metric.mem_closure_iff.1 hy (ε / 3) (by positivity)
    obtain ⟨z', hz', hDistIdentity_12⟩ := Metric.mem_closure_iff.1 hy' (ε / 3) (by positivity)
    obtain ⟨w, hw, mulIdentity_9⟩ :=
      Metric.mem_closure_iff.1 (h.closureMembership_4 hz hz' hτ) (ε / 3) (by positivity)
    refine ⟨w, hw, (dist_triangle _ (geodesicPoint z z' τ) _).trans_lt ?_⟩
    have := dist_geodesicPoint_le y y' z z' hτ
    have a₁ := mul_le_mul_of_nonneg_left totalDegreeEqElim.le (sub_nonneg.2 hτ.2)
    have a₂ := mul_le_mul_of_nonneg_left hDistIdentity_12.le hτ.1
    linarith
  ne := let ⟨y, hy⟩ := h.cDistinct h.ne.some_mem
    ⟨y, subset_closure (show y.pt.1 ∈ P from hy ▸ h.ne.some_mem)⟩

theorem xMemClosure {x : T.X} (hx : x ∈ closure {x : T.X | x.pt.1 ∈ P})
    (h0 : T.toLatticeSystem.logIndex x.pt.1 = 0) :
    x ∈ closure {x' ∈ {x : T.X | x.pt.1 ∈ P} | T.toLatticeSystem.logIndex x'.pt.1 = 0} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨y, hy, lt⟩ := Metric.mem_closure_iff.1 hx ε hε
  have rank : ShiftLattice.rank (T.L Unit) = 1 := Nat.cast_one
  have integralIdentity := L2Point.integralIdentityIdentity_9 (-y.integralIdentity) y
  have sq := L2Point.distIdentity_43 (-y.integralIdentity) y x
  rw [rank, mul_one, add_neg_cancel] at integralIdentity
  rw [rank, show x.integralIdentity = 0 from h0, dist_comm, dist_comm y x] at sq
  refine ⟨y.shift (-y.integralIdentity), ⟨(shiftIdentity_2 _ y ▸ h.finrankEqSubmodule _ hy _ :), integralIdentity⟩, ?_⟩
  nlinarith [dist_nonneg (x := x) (y := y.shift (-y.integralIdentity)), dist_nonneg (x := x) (y := y)]

end DerivationIntermediateFieldCondition

end ClosedSubmoduleSystem
end ArithmeticProofFramework
