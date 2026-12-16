module
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.AdmissibleFamilies.SizeSizeZero
public import P.SmallPlaneModels.BranchClasses.TableEvalRingHom
import all P.SmallPlaneModels.BranchClasses.TableEvalRingHom

@[expose] public section

noncomputable section

open ArithmeticProofFramework AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module Arithmetic.V.EffectiveForm
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {φ A : Type} [CommRing A] {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ}
include hG

theorem PadicValNatData.LeadingDenominatorCondition.submoduleEqAeval_2 {u : CoreBranchComputableGtBranchData s A} {t : PadicValNatData s φ A} {c : LinesBranchData s φ}
    (hu : u.LeadingDenominatorCondition) (ht : t.LeadingDenominatorCondition c u) (hdegImpl : t.SizePolyCentreClassesData (sizeSizeZero A) (G^[i] b)) :
    ∃ D ≤ G^[i + 5] b, ∀ (p : ℕ) [Fact p.Prime] (f : φ), ∀ η ∈ c.lines f, ∀ β : BranchCarrierCarrier s.σ.g → ℕ,
      ∃ Q ∈ RootParFinrankBoundJacData.submoduleInProof_121 (elimInProof_12 p (t.cardLeN c u f)) (D * (∑ l, β l + 1)),
        ∀ (x : IsPointWittVectorCondition p A) (C : NumberFieldMvPolynomialCondition (u.toFunAdditive x.existsPresheafStalk).core),
          Algebra.trace (ResidueGeometry.PrimeFieldClosure p)⟮(u.toFunAdditive x.existsPresheafStalk).functionFieldInProof_4 C η⟯ C.K
              (∏ l, (u.toFunAdditive x.existsPresheafStalk).jumpInProof C ((t.toFunAdditive x.existsPresheafStalk).scale f) η l ^ β l) =
            aeval (AdjoinSimple.gen (ResidueGeometry.PrimeFieldClosure p) ((u.toFunAdditive x.existsPresheafStalk).functionFieldInProof_4 C η))
              (Q.map (Pi.evalRingHom (fun _ => ResidueGeometry.PrimeFieldClosure p) x)) := by
  classical
  set B := G^[i + 1] b with hB
  have hB₁ : ∀ f η c k, (((t.table f η).χ c).coeff k).natDegree ≤ B := fun f η c k =>
    (sizeEqNatDegree _).symm.trans_le (ProjectiveVarietiesCondition_2.aevalIdentityLeMax (sizeSizeZero A).starRingEndEqPadicAlgCl hG ((hdegImpl.table f η).eqn c) k)
  have hB₂ : ∀ f η γ, ((t.table f η).τ γ).natDegree ≤ B := fun f η γ =>
    hG.up ((sizeEqNatDegree _).symm.trans_le ((hdegImpl.table f η).trace γ)) (by omega)
  have hD : 1 + (B + B) ≤ G^[i + 5] b := by
    have h₂ : B + B ≤ G^[i + 2] b := hG.add_memInProof (i := i + 1) le_rfl le_rfl
    have h₃ : B + B + 1 ≤ G^[i + 3] b := hG.succLeCastSucc (i := i + 2) h₂
    exact hG.up (i := i + 3) (by omega) (by omega)
  refine ⟨1 + (B + B), hD, fun p _ f η hη β => ?_⟩
  have hZImpl : (t.table f η).matrixInProof_74 ⊆ t.cardLeN c u f := fun a ha =>
    Set.mem_insert_of_mem _ (Set.mem_biUnion hη ha)
  have hcert := ht f η hη
  have hn := s.powBoundInProof_134 η
  obtain ⟨Q, hQ, hQeq⟩ := traceEqAeval_2 ((subfieldCarrier_5 p (t.cardLeN c u f)).carrierCoeff 1) hn.le
    (χ := fun c => ((t.table f η).χ c).map (mapRingHom (depthInProof_2 p)))
    (τ := fun γ => ((t.table f η).τ γ).map (depthInProof_2 p))
    (c₀ := ((1 + (B + B) : ℕ) : ℤ)) (c₁ := ((1 + (B + B) : ℕ) : ℤ)) (by positivity)
    (fun c => by rw [coeff_map, (hcert.monic c).1, map_one])
    (fun c => natDegree_map_le.trans (hcert.monic c).2)
    (fun c k _ => by
      rw [coeff_map, coe_mapRingHom]
      exact depthMemSubfieldCarrier (hB₁ f η c k) (by push_cast; omega)
        fun e => hZImpl (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, ⟨(e, k), rfl⟩⟩)))
    (fun γ => depthMemSubfieldCarrier (hB₂ f η γ) (by push_cast; omega)
      fun e => hZImpl (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, ⟨e, rfl⟩⟩))) β
  have hQ' : Q ∈ ((subfieldCarrier_5 p (t.cardLeN c u f)).carrierCoeff 1).F ((1 + (B + B)) * (∑ l, β l + 1) : ℕ) 0 :=
    ((subfieldCarrier_5 p (t.cardLeN c u f)).carrierCoeff 1).mono (le_of_eq (by push_cast; ring)) le_rfl hQ
  refine ⟨Q, qMemSubmodule_4 hQ', fun x C => ?_⟩
  have logHeightLeFinrank : (Pi.evalRingHom (fun _ => ResidueGeometry.PrimeFieldClosure p) x).comp (depthInProof_2 p) = x.existsPresheafStalk :=
    RingHom.ext fun _ => rfl
  have hu' : (u.toFunAdditive x.existsPresheafStalk).LeadingDenominatorCondition := CoreBranchComputableGtBranchData.LeadingDenominatorCondition.map (f := x.existsPresheafStalk) hu
  have hh := CoreBranchComputableGtBranchData.LeadingDenominatorCondition.functionFieldJump (C := C) hu' (ht.map hu x.existsPresheafStalk f η hη)
  refine hQeq _ _ (Pi.evalRingHom _ x) _ _ (fun c' => ?_) (fun γ => ?_)
  · rw [Polynomial.map_map, mapRingHom_comp, logHeightLeFinrank]
    exact hh.eqn c'
  · rw [Polynomial.map_map, logHeightLeFinrank]
    exact hh.trace γ

end Arithmetic.CurveReduction
