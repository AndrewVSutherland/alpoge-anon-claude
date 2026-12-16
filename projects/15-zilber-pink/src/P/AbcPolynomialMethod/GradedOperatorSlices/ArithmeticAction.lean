module

public import P.AbcPolynomialMethod.WittCellGeometry.ClosedConditionDimCondition
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
import P.AbcPolynomialMethod.WittCellGeometry.ScalarColumnImage

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SumMapRangeIndexPolyTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

section Action
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {b a : M.Sub Unit} (h : b ≤ a)

def subalgebraEnd_7 : subalgebraSubalgebraEnd b a →ₐ[K] (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.subalgebraEnd := (existsSubalgebraEndSub h).choose

open Classical in
def arithmeticActionImpl (f : M.toSubmoduleSystem.subalgebraEnd) : (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.subalgebraEnd :=
  if hf : f ∈ subalgebraSubalgebraEnd b a then subalgebraEnd_7 h ⟨f, hf⟩ else 0

variable {h} {f g : M.toSubmoduleSystem.subalgebraEnd}

theorem arithmeticActionIdentity_9 (hf : f ∈ subalgebraSubalgebraEnd b a) : arithmeticActionImpl h f = subalgebraEnd_7 h ⟨f, hf⟩ := dif_pos hf

theorem arithmeticActionEqEval : arithmeticActionImpl h 1 = 1 := (arithmeticActionIdentity_9 (one_mem _)).trans (map_one _)

theorem arithmeticActionEqZero : arithmeticActionImpl h 0 = 0 := (arithmeticActionIdentity_9 (zero_mem _)).trans (map_zero _)

theorem arithmeticActionIdentity (hf : f ∈ subalgebraSubalgebraEnd b a) (hg : g ∈ subalgebraSubalgebraEnd b a) :
    arithmeticActionImpl h (f * g) = arithmeticActionImpl h f * arithmeticActionImpl h g := by
  rw [arithmeticActionIdentity_9 hf, arithmeticActionIdentity_9 hg, arithmeticActionIdentity_9 (mul_mem hf hg), ← map_mul]; rfl

theorem arithmeticActionIdentity_5 (hf : f ∈ subalgebraSubalgebraEnd b a) (hg : g ∈ subalgebraSubalgebraEnd b a) :
    arithmeticActionImpl h (f + g) = arithmeticActionImpl h f + arithmeticActionImpl h g := by
  rw [arithmeticActionIdentity_9 hf, arithmeticActionIdentity_9 hg, arithmeticActionIdentity_9 (add_mem hf hg), ← map_add]; rfl

theorem actIdentity (r : K) (hf : f ∈ subalgebraSubalgebraEnd b a) : arithmeticActionImpl h (r • f) = r • arithmeticActionImpl h f := by
  rw [arithmeticActionIdentity_9 hf, arithmeticActionIdentity_9 (Subalgebra.smul_mem _ hf r), ← map_smul]; rfl

theorem arithmeticActionIdentity_44 {ι : Type} (s : Finset ι) {F : ι → M.toSubmoduleSystem.subalgebraEnd}
    (hF : ∀ i ∈ s, F i ∈ subalgebraSubalgebraEnd b a) :
    arithmeticActionImpl h (∑ i ∈ s, F i) = ∑ i ∈ s, arithmeticActionImpl h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [arithmeticActionEqZero]
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hF
    rw [Finset.sum_insert hi, Finset.sum_insert hi, arithmeticActionIdentity_5 hF.1 (Subalgebra.sum_mem _ hF.2),
      ih hF.2]

theorem arithmeticActionIdentity_49 (hf : f ∈ subalgebraSubalgebraEnd b a) {S : M.Sub Unit} (hS : S ≤ a) :
    (subInProof_31 h Unit S).subInProof_3 (arithmeticActionImpl h f) = subInProof_31 h Unit (S.subInProof_3 f) := by
  rw [arithmeticActionIdentity_9 hf]; exact (existsSubalgebraEndSub h).choose_spec.1 _ S hS

def subalgebraEnd_6 (u : M.toSubmoduleSystem.subalgebraEndˣ) (hu : u.1 ∈ subalgebraSubalgebraEnd b a) (hu' : u⁻¹.1 ∈ subalgebraSubalgebraEnd b a) :
    (M.relDistinctSubmoduleSystem b a h).toSubmoduleSystem.subalgebraEndˣ :=
  Units.mk (arithmeticActionImpl h u.1) (arithmeticActionImpl h u⁻¹.1) (by rw [← arithmeticActionIdentity hu hu', Units.mul_inv, arithmeticActionEqEval])
    (by rw [← arithmeticActionIdentity hu' hu, Units.inv_mul, arithmeticActionEqEval])

variable (h)
theorem finrankBoundIff {S T : M.Sub Unit} :
    subInProof_31 h Unit S ≤ subInProof_31 h Unit T ↔ S ⊓ a ≤ T ⊓ a ⊔ b := by
  simp only [iffSupLeIffAndIffLeft, SubmoduleSystem.Sub.nIdentity]

theorem finrankBoundEqTop : subInProof_31 h Unit a = ⊤ := by
  obtain ⟨S, hS⟩ := surjectiveInProof_9 (ι := Unit) h ⊤
  rw [eq_top_iff, ← hS, finrankBoundIff, inf_idem]
  exact le_sup_of_le_left inf_le_right

theorem leAntisymmInfLeLeftEq (S : M.Sub Unit) : subInProof_31 h Unit (S ⊓ a ⊔ b) = subInProof_31 h Unit S :=
  le_antisymm ((finrankBoundIff h).2 inf_le_left)
    ((finrankBoundIff h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))

theorem finrankBoundIdentity (S : M.Sub Unit) : rank (subInProof_31 h Unit S) = rank (S ⊓ a) - rank (S ⊓ b) := by
  simp only [subIdentity_21, SubmoduleSystem.Sub.nIdentity]
end Action

section Poly
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

theorem rangeNonneg {A : Type} [Ring A] [Algebra (intermediateFieldAlgebraicClosure p) A]
    (T : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ A) (V : Submodule (intermediateFieldAlgebraicClosure p) A)
    (h : ∀ ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p), idealSpan T ξ ∈ V) (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) :
    T I ∈ V :=
  InvEqUEqTheory.rangeNonneg (p := p) (N := V) (x := T) LinearMap.id h I

omit [Fintype B] [DecidableEq B] in
theorem idealSpanIdentity_25 {A ι : Type} [Ring A] [Algebra (intermediateFieldAlgebraicClosure p) A] (s : Finset ι)
    (T : ι → WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ A) (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) :
    idealSpan (∑ i ∈ s, T i) ξ = ∑ i ∈ s, idealSpan (T i) ξ :=
  map_sum (InvEqUEqTheory.polynomialMvPolynomial_3 ξ) T s

omit [Fintype B] [DecidableEq B] in
theorem idealSpanEqArithmeticAction {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {b a : M.Sub Unit} (h : b ≤ a)
    (T : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ M.toSubmoduleSystem.subalgebraEnd)
    (hT : ∀ I, T I ∈ subalgebraSubalgebraEnd b a) (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) :
    idealSpan (T.mapRange (arithmeticActionImpl h) arithmeticActionEqZero) ξ = arithmeticActionImpl h (idealSpan T ξ) := by
  simp only [idealSpan, WittCoordinatePolynomials.val]
  rw [Finsupp.sum_mapRange_index fun _ => smul_zero _, Finsupp.sum, Finsupp.sum,
    arithmeticActionIdentity_44 _ fun I _ => Subalgebra.smul_mem _ (hT I) _]
  exact Finset.sum_congr rfl fun I _ => (actIdentity _ (hT I)).symm

theorem mulIdentity_583 {A : Type} [Ring A] [Algebra (intermediateFieldAlgebraicClosure p) A]
    {T T' : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ A} {x y : A}
    (h : ∀ ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p), x * idealSpan T ξ * y = idealSpan T' ξ)
    (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) : x * T I * y = T' I := by
  exact DFunLike.congr_fun (InvEqUEqTheory.xEqY_29 (p := p) (x := T.mapRange
    (LinearMap.mulRight (intermediateFieldAlgebraicClosure p) y ∘ₗ LinearMap.mulLeft (intermediateFieldAlgebraicClosure p) x) (map_zero _))
    fun ξ => by rw [← InvEqUEqTheory.finsuppIdentity_28]; exact h ξ) I

theorem toRingHomIdentity {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {ι : Type} (G : SubalgebraEndIdemSupportIdentityData M ι)
    (F : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p) → M.toSubmoduleSystem.subalgebraEnd)
    (Q : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) → ι → ι → Prop)
    (hF : ∀ h h', ∃ co : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ M.toSubmoduleSystem.subalgebraEnd,
      (∀ I ∈ co.support, Q I h h') ∧ ∀ ξ, G.π h' * F ξ * G.π h = idealSpan co ξ) :
    ∃ co : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ M.toSubmoduleSystem.subalgebraEnd, (∀ ξ, F ξ = idealSpan co ξ) ∧
      ∀ I h h', G.π h' * co I * G.π h ≠ 0 → Q I h h' := by
  choose co hQ hvImpl using hF
  have hb : ∀ k k' I, G.π k' * co k k' I * G.π k = co k k' I := fun k k' =>
    mulIdentity_583 fun ξ => by
      rw [← hvImpl k k' ξ, ← mul_assoc, ← mul_assoc, G.idem, mul_assoc _ (G.π k), G.idem]
  refine ⟨∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, co h h', fun ξ => ?_,
    fun I h h' hNeInProof => ?_⟩
  · rw [InvEqUEqTheory.tEqSupport_2 G (F ξ), idealSpanIdentity_25]
    exact Finset.sum_congr rfl fun h' _ => by
      rw [idealSpanIdentity_25]; exact Finset.sum_congr rfl fun h _ => hvImpl h h' ξ
  · contrapose! hNeInProof
    simp only [Finsupp.finset_sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun k _ => ?_
    rw [← hb k k' I]
    by_cases hk' : h' = k'
    · by_cases hk : h = k
      · subst hk hk'; simp [Finsupp.notMem_support_iff.1 (mt (hQ h h' I) hNeInProof)]
      · simp [mul_assoc, G.supportIdentity k h (Ne.symm hk)]
    · simp [← mul_assoc, G.supportIdentity h' k' hk']
end Poly

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.SumMapRangeIndexPolyTheory
