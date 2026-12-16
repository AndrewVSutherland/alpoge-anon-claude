import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.ArithmeticActionSpanBoundConditionLemmas
import P.PureShimuraVarieties.SiegelSets.HasStrictDerivAtHasStrictFDerivAt
import P.PureShimuraVarieties.SiegelSets.UpMax

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds.AddRightCommCompHasStrictFDerivAtTheory
open PureShimura Filter Topology K Matrix
open scoped Polynomial
open Polynomial (aeval)

section
variable {s : Sc} {i j n : ℕ} {α : Type} [LstSubgroupCondition ℝ α] {f : α → ℝ}
class PbImpl (s : Sc) (p : ℤ[X]) (j : outParam ℕ) : Prop where h : p.natDegree ≤ s.mvPolynomialInProof_3 j ∧ ∀ i, |p.coeff i| ≤ s.mvPolynomialInProof_3 j
instance aevalEqSupport {p : ℤ[X]} [u : PbImpl s p i] [h : valuationSubringInProof ℝ s f j] : valuationSubringInProof ℝ s (fun a => aeval (f a) p) (max i j + 5) :=
  have : mulIdentity s (contDiffAtEqFderiv ℝ α) j := ⟨h.c⟩
  have : mulIdentity s p.natDegree i := ⟨u.h.1⟩
  have : ∀ k, mulIdentity s (p.coeff k).natAbs i := fun k => .mulIdentityNatAbs (u.h.2 k)
  (inferInstance : valuationSubringInProof ℝ s (fun a => ∑ k : Fin (p.natDegree + 1), (p.coeff k : ℝ) * f a ^ k.1) _).up'.continuousAtGt fun a => by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range]; simp only [zsmul_eq_mul]
instance polynomialEqMatrix {G : FlipCondition n ℤ[X]} [∀ x y, PbImpl s (G x y) i] [h : valuationSubringInProof ℝ s f j] : valuationSubringInProof ℝ s (fun a => G.map (aeval (f a))) (max i j + 5) :=
  .algebraMapLeMul h.up.c fun x y => aevalEqSupport (p := G x y)
end

variable {D : Dt} {R b : ℕ} {F : ℕ → ℕ}
theorem subgroupZModEqSingle (s : mvPowerSeries_3 D R) : ∃ a : Fin (D.n + 1) → MatrixMvPolynomialCondition D.n ℤ, (∀ l, (∃ x ∈ D.X, AdelicGaloisAction.HdImpl D x (zeroLocusGt (a l))) ∧ ∀ i, |a l i| ≤ A 103 R) ∧
    ∀ i, a i.succ = a 0 + Pi.single i 1 := by
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl s.1
  have : Dd (sAImpl s.1) D 0 := ⟨s⟩
  obtain ⟨p, q⟩ := asIdealIdentity_2 (ValInvImpTheory.factorialBound s.1) (mvPolynomialValuationSubring (sAImpl s.1) 100) (coneImpl D) (ValInvImpTheory.addIdentity_4 (j := 1) (k := 100)).le
  have t := ValInvImpTheory.ad s.1 (ValInvImpTheory.evalGtIdentity s.1 (j := 101) le_rfl le_rfl) (ValInvImpTheory.coeffEqSupport s.1 (a := 1) (by omega))
  generalize A (1 + 100) R = u at p q t
  refine ⟨fun l i => ⌊u * D.y₀ i⌋ + if l = i.succ then 1 else 0, fun l => ?_, fun i => funext fun k => ?_⟩
  · have e : ∀ i, |((⌊u * D.y₀ i⌋ + if l = i.succ then 1 else 0 : ℤ) : ℝ) - u * D.y₀ i| ≤ 1 := fun i => by
      have := Int.floor_le (u * D.y₀ i)
      have := Int.lt_floor_add_one (u * D.y₀ i)
      rw [abs_le]
      split_ifs <;> push_cast <;> constructor <;> linarith
    refine ⟨q _ ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => le_of_eq_of_le (congrArg (|· - u * D.y₀ i|) (Rat.cast_intCast _)) (e i)),
      fun i => le_trans ?_ (Nat.cast_le.2 t)⟩
    have k := (abs_sub_abs_le_abs_sub _ _).trans (e i)
    have := mul_le_mul_of_nonneg_left ((norm_le_pi_norm D.y₀ i).trans p) u.cast_nonneg
    rw [abs_mul, Nat.abs_cast, ← Int.cast_abs, ← Real.norm_eq_abs] at k
    exact (Int.cast_le (R := ℝ)).1 (by rw [Int.cast_natCast, Nat.cast_succ, Nat.cast_mul]; linarith)
  · simp [Pi.single_apply, (Fin.succ_ne_zero k).symm, eq_comm]

variable {a : Fin (D.n + 1) → MatrixMvPolynomialCondition D.n ℤ} {G : Fin (D.n + 1) → FlipCondition D.n ℤ[X]} {q : Fin (D.n + 1) → ℤ[X]} {μ : Fin (D.n + 1) → ℕ}
variable (c : ∀ l, SpecialClosureComplexity.AlgebraMapCondition_12 D (a l) R (G l) (q l) (μ l))
include c
theorem elimCardMvPolynomial (s : mvPowerSeries_3 D R) : elimCard (A 150 R) (mvPolynomialInProof_2 R G q) := by
  have := ForAllDataInProof.intermediateFieldSubalgebraGt.sAImpl s.1
  have : Dd (sAImpl s.1) D 0 := ⟨s⟩
  have : ∀ l, PbImpl (sAImpl s.1) (q l) 0 := fun l => ⟨(c l).sz.2.2 _ (Set.mem_insert _ _)⟩
  have : ∀ l i j, PbImpl (sAImpl s.1) (G l i j) 0 := fun l i j => ⟨(c l).sz.2.2 _ (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)⟩
  unfold mvPolynomialInProof_2
  exact mvPolynomialValuationSubring (sAImpl s.1) 150
omit c
theorem isSaturatedComapDistinct (g : submoduleCompletion F) (e : topInProof_5 F) : supportMonomial (casesZero F) := fun D R b s l => by
  obtain ⟨a, ha, sp⟩ := subgroupZModEqSingle s
  choose x hx hd using fun l => (ha l).1
  choose G q μ c using fun l => ValuationSubringIsTranscendenc.at e g s 12 13 (by omega) _ (hx l) (a l) (hd l) fun i =>
    ((ha l).2 i).trans (Nat.cast_le.2 (powBoundInProof_22 g R (i := 0)))
  have t := ackBoundZeroLe g s 13
  have : Dd (sAImpl t.1) D 0 := ⟨t⟩
  exact (addNotMemInsert c (u := (sAImpl t.1).mvPolynomialInProof_3 151) (ValInvImpTheory.coeffEqSupport t.1 (a := 1) (j := 151) (by omega))
    (asIdealIdentity_2 (ValInvImpTheory.factorialBound t.1) (elimCardMvPolynomial c t) (atTopMvPolynomial c sp) (ValInvImpTheory.addIdentity_4 (j := 1) (k := 150)).le)
    ((subgroupEquivEval (sAImpl t.1) _ 170).trans ((powBoundInProof_22 g R (j := 170) (k := 40)).trans (powBoundInProof_31 g l)))).imp fun _ h =>
      ⟨h.1, h.2.1, fun x m => h.2.2 x (impCastMul (J.ackBound_7 g (a := 0) (by omega) R) m)⟩

end PureShimuraBounds.SiegelSetBounds.AddRightCommCompHasStrictFDerivAtTheory
