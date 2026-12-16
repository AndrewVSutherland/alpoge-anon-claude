module
public import P.SmallPlaneModels.DifferentialsAndResidues.Shift
public import P.SmallPlaneModels.DifferentialsAndResidues.Submodule

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial TruncatedWittVectorCarrier
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (TruncatedWittVectorCarrier p k) A] [CharP K p]

namespace RedCoordAlgebraMapRedData
variable (M : RedCoordAlgebraMapRedData p k K A) (E : α → A) (P : valuationSubringInProof k K)

def MonomialCondition (b : α) : Prop := M.red (E b) ≠ 0 ∧ ∀ a, P.1 (M.red (E a)) ≤ P.1 (M.red (E b))

def RelIndexCondition (φ : M.Lift) : Prop :=
  ∀ b, M.MonomialCondition E P b → ∀ a, P.1 (φ.logHeightLeFinrank_3 (E a * Ring.inverse (E b))) ≤ 1

def subalgebraInProof_27 : Subalgebra (TruncatedWittVectorCarrier p k) A where
  carrier := {u | ∀ φ : M.Lift, M.RelIndexCondition E P φ → φ.hom u ∈ subringInProof_169 p P.1.integer}
  mul_mem' {u v} hu hvImpl φ hφ := by
    rw [map_mul]
    exact Subring.mul_mem _ (hu φ hφ) (hvImpl φ hφ)
  add_mem' {u v} hu hvImpl φ hφ := by
    rw [map_add]
    exact Subring.add_mem _ (hu φ hφ) (hvImpl φ hφ)
  algebraMap_mem' l φ _ := by
    rw [φ.hAlgebraMapEqTag]
    exact tagMemSubring (fun a => (Valuation.mem_integer_iff _ _).2 (algebraMapLeOne P a)) l

def SubalgebraRedCondition : Prop :=
  ∃ z ∈ M.subalgebraInProof_27 E P, P.1 (derivationRatFunc k M.algebraMapIdentity (M.red z)) = WithZero.exp (supportValuationSubring k M.algebraMapIdentity P)

variable {M E P}

omit [CharP K p] in
private theorem integerIffRed {φ : M.Lift} {u : A} :
    φ.hom u ∈ subringInProof_169 p P.1.integer ↔ P.1 (M.red u) ≤ 1 ∧ P.1 (φ.logHeightLeFinrank_3 u) ≤ 1 := by
  rw [subringIffCoeff_2, φ.hRedIdentity_2, Valuation.mem_integer_iff, Valuation.mem_integer_iff]
  rfl

private theorem integerMembership {φ : M.Lift} {u v w : A} (hvImpl : φ.hom v ∈ subringInProof_169 p P.1.integer)
    (hv1 : P.1 (M.red v) = 1) (hw : φ.hom w ∈ subringInProof_169 p P.1.integer) (h : u * v = w) :
    φ.hom u ∈ subringInProof_169 p P.1.integer := by
  have hr : M.red v ≠ 0 := fun h0 => by simp [h0] at hv1
  have hunit := M.redIsUnit v hr
  have hinv : φ.hom (Ring.inverse v) ∈ subringInProof_169 p P.1.integer := by
    refine vMemSubring hvImpl (by rw [← map_mul, Ring.mul_inverse_cancel v hunit, map_one]) ?_
    rw [φ.hRedIdentity_2, Valuation.mem_integer_iff, M.redIdentity_8, map_inv₀, hv1, inv_one]
  have hu : u = w * Ring.inverse v := by
    rw [← h, mul_assoc, Ring.mul_inverse_cancel v hunit, mul_one]
  rw [hu, map_mul]
  exact Subring.mul_mem _ hw hinv

omit [CharP K p] in
private theorem redLeOne_2 {b : α} (hb : M.MonomialCondition E P b) (a : α) :
    P.1 (M.red (E a * Ring.inverse (E b))) ≤ 1 := by
  have h0 : 0 < P.1 (M.red (E b)) := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
    exact hb.1
  rw [map_mul, M.redIdentity_8, map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one₀ h0]
  exact hb.2 a

omit [CharP K p] in
private theorem inverseMemInteger {φ : M.Lift} {b : α} (hb : M.MonomialCondition E P b)
    (h : ∀ a, P.1 (φ.logHeightLeFinrank_3 (E a * Ring.inverse (E b))) ≤ 1) (a : α) :
    φ.hom (E a * Ring.inverse (E b)) ∈ subringInProof_169 p P.1.integer :=
  integerIffRed.2 ⟨redLeOne_2 hb a, h a⟩

omit [CharP K p] in
theorem redBound_3 {u : A} : u ∈ M.subalgebraInProof_27 E P ↔
    ∀ φ : M.Lift, M.RelIndexCondition E P φ → P.1 (M.red u) ≤ 1 ∧ P.1 (φ.logHeightLeFinrank_3 u) ≤ 1 :=
  forall_congr' fun _ => imp_congr_right fun _ => integerIffRed

theorem hbHunit {φ : M.Lift} {b : α} (hb : M.MonomialCondition E P b)
    (h : ∀ a, P.1 (φ.logHeightLeFinrank_3 (E a * Ring.inverse (E b))) ≤ 1) : M.RelIndexCondition E P φ := by
  intro b' hb' a
  have hunit := M.redIsUnit _ hb'.1
  have hv1 : P.1 (M.red (E b' * Ring.inverse (E b))) = 1 := by
    have h0 : P.1 (M.red (E b)) ≠ 0 := by rw [ne_eq, Valuation.zero_iff]; exact hb.1
    rw [map_mul, M.redIdentity_8, map_mul, map_inv₀, le_antisymm (hb.2 b') (hb'.2 b), mul_inv_cancel₀ h0]
  have hm := integerMembership (inverseMemInteger hb h b') hv1 (inverseMemInteger hb h a)
    (u := E a * Ring.inverse (E b')) (by rw [mul_assoc, ← mul_assoc (Ring.inverse _),
      Ring.inverse_mul_cancel _ hunit, one_mul])
  exact (integerIffRed.1 hm).2

omit [CharP K p] in
theorem inverseMemSubalgebra_2 {b : α} (hb : M.MonomialCondition E P b) (a : α) :
    E a * Ring.inverse (E b) ∈ M.subalgebraInProof_27 E P :=
  fun _ hφ => inverseMemInteger hb (hφ b hb) a

omit [CharP K p] in
theorem inverseMemSubalgebra {b : α} (hb : M.MonomialCondition E P b) {s : A}
    (hs : s ∈ Submodule.span (TruncatedWittVectorCarrier p k) (Set.range E)) : s * Ring.inverse (E b) ∈ M.subalgebraInProof_27 E P := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact inverseMemSubalgebra_2 hb a
  | zero => rw [zero_mul]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Subalgebra.add_mem _ hx hy
  | smul l x _ hx => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ hx l

omit [CharP K p] in
theorem mvPolynomialMemSubalgebra_6 {b : α} (hb : M.MonomialCondition E P b) {Φ : MvPolynomial α (TruncatedWittVectorCarrier p k)} {n : ℕ}
    (hΦ : Φ.IsHomogeneous n) : MvPolynomial.aeval E Φ * Ring.inverse (E b) ^ n ∈ M.subalgebraInProof_27 E P := by
  rw [Φ.as_sum, map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun d hd => ?_
  have hn : ∑ i ∈ d.support, d i = n := by
    have := hΦ (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.aeval_monomial, mul_assoc, ← hn, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod,
    ← Finset.prod_mul_distrib]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.prod_mem _ fun i _ => ?_)
  rw [← mul_pow]
  exact Subalgebra.pow_mem _ (inverseMemSubalgebra_2 hb i) _

theorem uMemSubalgebra {u v w : A} (hvImpl : v ∈ M.subalgebraInProof_27 E P) (hv1 : P.1 (M.red v) = 1)
    (hw : w ∈ M.subalgebraInProof_27 E P) (h : u * v = w) : u ∈ M.subalgebraInProof_27 E P :=
  fun φ hφ => integerMembership (hvImpl φ hφ) hv1 (hw φ hφ) h

omit [CharP K p] in
private theorem finitePlaceStrictBound [IsAlgClosed k] [submoduleInProof_4 k K] (f : K) : {P : valuationSubringInProof k K | 1 < P.1 f}.Finite := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact (rangeStep_2 hf).subset fun P hP => ne_of_gt hP

omit [CharP K p] in
theorem valuationSubringInProof_73 [IsAlgClosed k] [submoduleInProof_4 k K] [Finite α] (φ : M.Lift) :
    {P : valuationSubringInProof k K | ¬M.RelIndexCondition E P φ}.Finite := by
  refine (Set.finite_iUnion fun a : α => Set.finite_iUnion fun b : α =>
    finitePlaceStrictBound (φ.logHeightLeFinrank_3 (E a * Ring.inverse (E b)))).subset fun P hP => ?_
  simp only [RelIndexCondition, not_forall, not_le] at hP
  obtain ⟨b, _, a, h⟩ := hP
  exact Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨b, h⟩⟩

end RedCoordAlgebraMapRedData
end Arithmetic.CurveReduction
