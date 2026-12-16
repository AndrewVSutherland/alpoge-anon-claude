module

public import P.MetricUltralimits.UltraproductsAndIdempotents.SubalgebraSubalgebraEnd

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryRepMemTheory
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} (G : SubalgebraEndIdemSupportIdentityData M ι)

theorem interIdentity_4 (s s' : Set ι) (v : M.toSubmoduleSystem.W) : (G.degreeOfEqMinpoly s).1 ((G.degreeOfEqMinpoly s').1 v) = (G.degreeOfEqMinpoly (s ∩ s')).1 v := by
  rw [← G.mulEqInter]; rfl

theorem iffInterIdentityInterSelf {s : Set ι} {v : M.toSubmoduleSystem.W} :
    (fun _ : Unit => v) ∈ (G.intermediateFieldGt s).1 ↔ (G.degreeOfEqMinpoly s).1 v = v := by
  refine ⟨fun ⟨x, _, hx⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  obtain rfl : (G.degreeOfEqMinpoly s).1 (x ()) = v := congrFun hx ()
  rw [interIdentity_4, Set.inter_self]

theorem disjointComplRightMem (s : Set ι) (v : M.toSubmoduleSystem.W) : (fun _ : Unit => (G.degreeOfEqMinpoly s).1 v) ∈ (G.intermediateFieldGt s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem emptyEqZero : G.degreeOfEqMinpoly ∅ = 0 := by
  simp [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly]

theorem disjointComplRightUnionComplSelfMem {s : Set ι} {v : M.toSubmoduleSystem.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.intermediateFieldGt s).1 := by
  have h0 : (G.degreeOfEqMinpoly sᶜ).1 v = 0 := by
    simp only [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by split_ifs; exacts [h i ‹_›, rfl]
  refine (iffInterIdentityInterSelf G).2 ?_
  simpa [h0] using LinearMap.congr_fun (congrArg Subtype.val (by
    rw [← G.unionEqAdd disjoint_compl_right, Set.union_compl_self, G.univEqOne_2] :
      G.degreeOfEqMinpoly s + G.degreeOfEqMinpoly sᶜ = 1)) v

theorem hiLinearMapMem {s s' : Set ι} {f : M.toSubmoduleSystem.subalgebraEnd}
    (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0) {v : M.toSubmoduleSystem.W}
    (hvImpl : (fun _ : Unit => v) ∈ (G.intermediateFieldGt s).1) : (fun _ : Unit => f.1 v) ∈ (G.intermediateFieldGt s').1 := by
  refine G.sBound_3 (fun i hi => ?_) ⟨fun _ => v, hvImpl, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  have hw : (G.π i).1 (x ()) = x () := by
    rw [← G.inlIdentitySumEqSingleEq]; exact (iffInterIdentityInterSelf G (v := x ())).1 hx
  refine disjointComplRightUnionComplSelfMem G (v := f.1 (x ())) fun i' hi' => ?_
  rw [← hw]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (x ())

theorem sumEqOne_2 {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.degreeOfEqMinpoly {i | φ i = d} = 1 := by
  rw [← G.total]
  simp only [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem (φ i) (hD i hi)]
  exacts [if_pos rfl, fun b _ hb => if_neg fun h => hb (Eq.symm h)]

theorem valueEqZero_213 {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.degreeOfEqMinpoly s = 0 :=
  Finset.sum_eq_zero fun i hi => if_neg (h i hi)

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.ProbabilityTheoryRepMemTheory
