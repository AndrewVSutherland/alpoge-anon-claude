module

public import P.AbcPolynomialMethod.WittCellGeometry.CellGeometry
public import P.ResidueGeometry.AdaptedBases.PrimeZModWittVectorStabData

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

section Algebra
variable {A : Type} [Ring A] [Algebra (intermediateFieldAlgebraicClosure p) A]

variable (p j A) in
def addSubmonoidInProof (w : B → ℤ) : AddSubmonoid (WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p) → A) where
  carrier := {F | ∃ co : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ A,
    (∀ I ∈ co.support, ∀ β, (WittCoordinatePolynomials.mapDomainEqDegree p I β : ℤ) = w β) ∧ ∀ ξ, F ξ = idealSpan co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [WittCoordinatePolynomials.val]⟩
  add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨optionEquivLeftCoeff, hw', hF'⟩
    refine ⟨co + optionEquivLeftCoeff, fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I),
      fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

theorem mvPolynomialMemAddSubmonoid {w : B → ℤ} {I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)}
    (hI : ∀ β, (WittCoordinatePolynomials.mapDomainEqDegree p I β : ℤ) = w β) (a : A) :
    (fun ξ => WittCoordinatePolynomials.ev (intermediateFieldAlgebraicClosure p) (elimInrDep j) ξ (MvPolynomial.monomial I 1) • a) ∈ addSubmonoidInProof p j A w :=
  ⟨.single I a, fun I' h' => Finset.mem_singleton.1 (Finsupp.support_single_subset h') ▸ hI,
    fun _ => by simp [WittCoordinatePolynomials.val]⟩

theorem oneMemAddSubmonoid : 1 ∈ addSubmonoidInProof p j A 0 := by
  convert mvPolynomialMemAddSubmonoid (p := p) (j := j) (w := 0) (I := 0) (fun _ => by simp [WittCoordinatePolynomials.mapDomainEqDegree])
    (1 : A)
  simp [MvPolynomial.monomial_zero', MvPolynomial.C_1]

theorem mulMemAddSubmonoid_2 {w w' : B → ℤ} {F F' : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p) → A} (h : F ∈ addSubmonoidInProof p j A w)
    (h' : F' ∈ addSubmonoidInProof p j A w') :
    F * F' ∈ addSubmonoidInProof p j A (w + w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨optionEquivLeftCoeff, hw', hF'⟩ := h'
  rw [funext hF, funext hF']
  simp only [Pi.mul_def, idealSpan, WittCoordinatePolynomials.val, Finsupp.sum, Finset.sum_mul_sum,
    smul_mul_smul_comm, ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => ?_
  rw [← Finset.sum_fn]
  refine sum_mem fun I' hI' => mvPolynomialMemAddSubmonoid (fun β => ?_) _
  simpa [WittCoordinatePolynomials.mapDomainEqDegree] using congrArg₂ (· + ·) (hw I hI β) (hw' I' hI' β)

theorem prodMemAddSubmonoid {w : B → B → ℤ} {F : B → WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p) → A}
    (h : ∀ β, F β ∈ addSubmonoidInProof p j A (w β)) (l : List B) :
    (fun ξ => (l.map fun β => F β ξ).prod) ∈ addSubmonoidInProof p j A (l.map w).sum := by
  induction l with
  | nil => exact oneMemAddSubmonoid
  | cons β l ih => exact (List.sum_cons (a := w β) ▸ mulMemAddSubmonoid_2 (h β) ih :)
end Algebra

def elimInr_50 (β : B) (i : Fin (j β + 1)) : WittCoordinatePolynomials.elimInr (elimInrDep j) := ⟨(β, i), i.2⟩

variable (p) in
def finsuppSingle_34 (β : B) (I : Fin (j β + 1) →₀ ℕ) : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) :=
  ∑ i, Finsupp.single (elimInr_50 β i) (p ^ (j β - i) * I i)

omit [DecidableEq B] in
theorem mvPolynomialIdentity_215 (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (β : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittCoordinatePolynomials.ev (intermediateFieldAlgebraicClosure p) (elimInrDep j) ξ (MvPolynomial.monomial (finsuppSingle_34 p β I) 1) =
      coeffInProof_9 (ξ β) I := by
  simp only [finsuppSingle_34, MvPolynomial.monomial_sum_one, map_prod, WittCoordinatePolynomials.ev, elimInr_50, coeffInProof_9,
    Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [MvPolynomial.aeval_monomial, map_one, one_mul]
  exact (Finsupp.prod_single_index (by simp)).trans (pow_mul _ _ _)

omit [Fact p.Prime] in
theorem finsuppSingleEqSum (β β' : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittCoordinatePolynomials.mapDomainEqDegree p (finsuppSingle_34 p β I) β' = if β = β' then (∑ i, I i) * p ^ j β else 0 := by
  simp only [WittCoordinatePolynomials.mapDomainEqDegree, finsuppSingle_34, map_sum]
  rcases eq_or_ne β β' with rfl | h
  · rw [if_pos rfl, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (Finsupp.weight_single _ _ _).trans ?_
    simp only [smul_eq_mul, elimInr_50, if_true]
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2), mul_comm]
  · exact (if_neg h).symm ▸ Finset.sum_eq_zero fun i _ =>
      (Finsupp.weight_single _ _ _).trans (by simp [elimInr_50, h])

theorem _root_.ArithmeticProofFramework.PrimePowerModules.IsLocalRingIdealCondition.mulMemAddSubmonoid {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {β : B} {N : MatrixZModCondition M} {D : ℕ}
    {f : WittVector p (intermediateFieldAlgebraicClosure p) → mvPolynomialMatrix M} {co : (Fin (j β + 1) →₀ ℕ) → mvPolynomialMatrix M} (h : IsLocalRingIdealCondition N D f co)
    (a b : ℤ) :
    (fun ξ => N.degreeOfEqMinpoly p D a * f (ξ β) * N.degreeOfEqMinpoly p D b) ∈
      addSubmonoidInProof p j (mvPolynomialMatrix M) (Pi.single β ((b - a) * p ^ j β)) := by
  rcases lt_or_ge b a with hba | hab
  · convert zero_mem (addSubmonoidInProof p j (mvPolynomialMatrix M) _)
    exact h.up _ _ _ hba
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  simp_rw [h.poly, ← mvPolynomialIdentity_215 (j := j), ← Finset.sum_fn]
  refine sum_mem fun I hI => mvPolynomialMemAddSubmonoid (fun β' => ?_) _
  rw [finsuppSingleEqSum]
  rcases eq_or_ne β β' with rfl | hNeInProof
  · rw [if_pos rfl, (Finset.mem_finsuppAntidiag.1 hI).1]
    simp
  · simp [hNeInProof, hNeInProof.symm]

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
