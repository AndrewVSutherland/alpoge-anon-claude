module

public import P.AbcPolynomialMethod.GradedOperatorSlices.MvPolynomialEqZero
public import P.AbcPolynomialMethod.GradedOperatorSlices.StabKeep

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open ArithmeticProofFramework.ResidueGeometry

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ}

namespace MatrixMvPolynomialMatrixZeroLocus
variable (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) {E : Set (subringInProof B)}

theorem mulIdentity_393 (hE : MeasurableSet E) : X.e E * X.e E = X.e E := by
  rw [← X.subLeS.2.1 E E hE hE, Set.inter_self]

theorem cellIdentity_16 (hE : MeasurableSet E) : integrableGtNorm (X.e E) = X.C.cell E := X.subLeS.2.2.2.1 E hE

private theorem subIdentity_214 (hE : MeasurableSet E) : 1 - X.e E = X.e Eᶜ := by
  rw [sub_eq_iff_eq_add', ← X.subLeS.2.2.1 E Eᶜ hE hE.compl disjoint_compl_right,
    Set.union_compl_self, X.subLeS.1]

theorem subEqCell (hE : MeasurableSet E) : integrableGtNorm (1 - X.e E) = X.C.cell Eᶜ := by
  rw [X.subIdentity_214 hE, X.cellIdentity_16 hE.compl]

theorem commuteInProof_16 (hE : MeasurableSet E) {φ : mvPolynomialMatrix Ω} (h : Stab φ (X.C.cell E))
    (h' : Stab φ (X.C.cell Eᶜ)) :
    Commute φ (X.e E) :=
  commuteInProof_8 (X.mulIdentity_393 hE) (by rwa [X.cellIdentity_16 hE]) (by rwa [X.subEqCell hE])

theorem indicatorIdentity_25 (hE : MeasurableSet E) : X.e E = addIdentity_57 X.C (E.indicator 1) := by
  have im : ∀ F, MeasurableSet F → integrableGtNorm (addIdentity_57 X.C (F.indicator 1)) = X.C.cell F :=
    fun F hF => (cellIdentity_8 (.indicatorInProof hF)).trans (congrArg _ (Set.ext fun ω => by
      simp [Set.indicator_apply]))
  refine SubmoduleSystem.eIdentity_7 (X.mulIdentity_393 hE) ?_ ((X.cellIdentity_16 hE).trans (im E hE).symm) ?_
  · rw [← addIdentityIdentity (.indicatorInProof hE) (.indicatorInProof hE), ← Set.inter_indicator_one, Set.inter_self]
  · have : addIdentity_57 X.C (E.indicator 1) + addIdentity_57 X.C (Eᶜ.indicator 1) = 1 := by
      rw [← addIdentity_89 (.indicatorInProof hE) (.indicatorInProof hE.compl), Set.indicator_self_add_compl, addIdentityEqOne]
    rw [sub_eq_of_eq_add' this.symm]
    exact (X.subEqCell hE).trans (im _ hE.compl).symm

theorem prodIdentity_57 {σ : Type} {F : σ → Set (subringInProof B)} (hF : ∀ β, MeasurableSet (F β))
    (l : List σ) : X.e {ω | ∀ β ∈ l, ω ∈ F β} = (l.map fun β => X.e (F β)).prod := by
  induction l with
  | nil => simpa using X.subLeS.1
  | cons β l ih =>
    have hm : MeasurableSet {ω | ∀ γ ∈ l, ω ∈ F γ} := by
      convert MeasurableSet.biInter l.finite_toSet.countable fun γ _ => hF γ using 1
      ext; simp
    simp only [List.forall_mem_cons, Set.setOf_and, Set.setOf_mem_eq, X.subLeS.2.1 _ _ (hF β) hm,
      ih, List.map_cons, List.prod_cons]

theorem funPropMemGt (β : B) : SubMeasurableMemCellData X.C fun ω => (ω β).1 := by
  refine ⟨(measurable_pi_apply β).fst, ?_⟩
  rw [X.law]
  exact ((memLp_id_gaussianReal 2).comp_measurePreserving measurePreserving_fst)
    |>.comp_measurePreserving (measurePreserving_eval _ β)

theorem maxIdentity_11 {N : B → MatrixZModCondition Ω} (up : ∀ β a, X.C.cell {ω | a ≤ (ω β).1} = (N β).up.step a)
    (totalDegreeIffEval : ∀ β a, X.C.cell {ω | a ≤ -(ω β).1} = (N β).totalDegreeIffEval.step a) (D : ℕ) (k : B → ℤ) :
    X.e (maxIdentity (p := p) D k) = univToList fun β => (N β).degreeOfEqMinpoly p D (k β) := by
  have hf : Measurable (coeffFinsuppMeasurableId p D) := (measurable_id.mul_const _).floor
  have hF : ∀ β, MeasurableSet {ω : subringInProof B | coeffFinsuppMeasurableId p D (ω β).1 = k β} :=
    fun β => (hf.comp (measurable_pi_apply β).fst) (measurableSet_singleton _)
  have pr : ∀ β, (N β).degreeOfEqMinpoly p D (k β) = X.e {ω | coeffFinsuppMeasurableId p D (ω β).1 = k β} := fun β => by
    rw [← nIdentity_8 (X.funPropMemGt β) (up β) (totalDegreeIffEval β), MatrixZModCondition.degreeOfEqMinpoly,
      comapSubmoduleCellEq _ (.indicatorInProof (measurableSet_eq_fun hf measurable_const)), X.indicatorIdentity_25 (hF β)]
    rfl
  simp only [univToList, pr, ← X.prodIdentity_57 hF]
  congr 1
  ext
  simp [maxIdentity, coeffFinsuppMeasurableId]
end MatrixMvPolynomialMatrixZeroLocus

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
