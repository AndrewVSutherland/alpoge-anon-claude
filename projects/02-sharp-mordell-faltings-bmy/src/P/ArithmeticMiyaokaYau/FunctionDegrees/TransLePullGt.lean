import P.ArithmeticMiyaokaYau.FunctionDegrees.VarPure
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace IdVarTheory
open MvPolynomial FunctionFieldCurves
open scoped Classical

section
variable (hD : PureEtaleCoordinatesSubmoduleData) (hT : GraphEtaleCoordinatesSubmoduleData) (hNatDegreeLeN : ArithmeticEffectiveFormCondition_2) (hP : MvPolynomialDegreeOfCoeffParData) (hR : InlCondition)
variable {Γ : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData}
include hD hT hNatDegreeLeN hP hR

theorem addGt_69 (hC : submonoidEnd Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : LamToNatCondition Γ C φ) (hψ : LamToNatCondition Γ C ψ) :
    LamToNatCondition Γ C fun π x => φ π x + ψ π x := by
  obtain ⟨D, explicitBounds_8, hfDImpl, hDiscrEqOne⟩ := normLeEval hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, mapMulMulNeZeroEq, he⟩ := hφ.1
  obtain ⟨e', hHe_4, heImpl⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, mapMulMulNeZeroEq.add hHe_4, fun π x =>
    ((hNatDegreeLeN ℂ _).add _ _).trans (Nat.add_le_add (he π x) (heImpl π x))⟩, ?_⟩
  have hC3 := hC.pull (etaleCoordinates_5 Γ)
  have hLamIdentity_56 : lamInProof fun p => D ((etaleCoordinates_5 Γ).par p) := explicitBounds_8.comp (etaleCoordinates_5 Γ).powDvdIdeal
  have v1 : ComapDistinctCondition (etaleCoordinates_8 Γ) (fun _ => B) fun _ x w => x.2 (true, w) := pullComapDistinctGt (hD.var (Γ := recInl Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : ComapDistinctCondition (etaleCoordinates_8 Γ) (fun _ => B) fun _ x w => x.2 (false, w) := pullComapDistinctGt (hD.var (Γ := recInl Γ) fun _ => Bool × B) fun _ w => (false, w)
  have wittVector_6 : ComapDistinctCondition (etaleCoordinates_8 Γ) (fun _ => B) fun _ x => x.1.2 := ComapDistinctCondition.pull (hD.var _) (Hom.ackBound_11 (recInl Γ) _)
  have colIdentityMemValuationSubring := submoduleConditionGt_6 hD hP hLamIdentity_56 v1 true
  have IsNoetherianRingIsAlgebraicCondition := submoduleConditionGt_6 hD hP hLamIdentity_56 v1 false
  have BinaryPolynomialImpl := submoduleConditionGt_6 hD hP hLamIdentity_56 v2 true
  have valuationSubringInProof_4 := submoduleConditionGt_6 hD hP hLamIdentity_56 v2 false
  have Z := fun {r} (hr : SubmoduleCondition_6 (etaleCoordinates_8 Γ) r) => submoduleEqZero_15 hD hT hP hC3 hr
  refine submoduleInProof_43.congr (submoduleGt_35 hD (Γ := recInl Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).analyticAtIdentity (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).analyticAtIdentity (D p.1) (fun w => v (false, w)) ∧
      ¬aeval (C p.1 x.1).z (mNePolynomial (D p.1) fun m => v (true, false, m)) = 0 ∧
      ¬aeval (C p.1 x.1).z (mNePolynomial (D p.1) fun m => v (false, false, m)) = 0 ∧
      aeval (C p.1 x.1).z (mNePolynomial (D p.1) (fun m => v (true, true, m)) * mNePolynomial (D p.1) (fun m => v (false, false, m)) +
        mNePolynomial (D p.1) (fun m => v (false, true, m)) * mNePolynomial (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (mNePolynomial (D p.1) (fun m => v (true, false, m)) * mNePolynomial (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).analyticAtIdentity p.2 x.2)
    (hD.and (submoduleIdentity_101 hD (hφ.pull (etaleCoordinates_5 Γ)) hLamIdentity_56 v1) (hD.and (submoduleIdentity_101 hD (hψ.pull (etaleCoordinates_5 Γ)) hLamIdentity_56 v2)
      (hD.and (hD.not (Z IsNoetherianRingIsAlgebraicCondition)) (hD.and (hD.not (Z valuationSubringInProof_4))
        (submoduleEqAeval_4 hD hT hP hC3 (mapB_2 hT (submoduleConditionGtMul_2 hT colIdentityMemValuationSubring valuationSubringInProof_4) (submoduleConditionGtMul_2 hT BinaryPolynomialImpl IsNoetherianRingIsAlgebraicCondition)) (submoduleConditionGtMul_2 hT IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4)
          (submoduleConditionGt_6 hD hP (lamInProof.snd lamInProof.id') wittVector_6 true) (submoduleConditionGt_6 hD hP (lamInProof.snd lamInProof.id') wittVector_6 false))))))) fun p x => ?_
  show φ p.1 x.1 + ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, z1Impl, z2Impl⟩ := aevalIdentity_310 hR hP (hn p.1 x.1) (hfDImpl p.1 x.1) (hDiscrEqOne p.1 x.1)
    refine ⟨v, e1, e2, z1Impl, z2Impl, ?_⟩
    rw [← h, e1, e2, FieldAlgTopParData.analyticAtIdentity, FieldAlgTopParData.analyticAtIdentity, eq_comm, addIff_25 z1Impl z2Impl]
    simp only [map_add, map_mul]
  · rintro ⟨v, e1, e2, z1Impl, z2Impl, h⟩
    rw [e1, e2, FieldAlgTopParData.analyticAtIdentity, FieldAlgTopParData.analyticAtIdentity, addIff_25 z1Impl z2Impl, ← h]
    simp only [map_add, map_mul]

theorem mulGt_40 (hC : submonoidEnd Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : LamToNatCondition Γ C φ) (hψ : LamToNatCondition Γ C ψ) :
    LamToNatCondition Γ C fun π x => φ π x * ψ π x := by
  obtain ⟨D, explicitBounds_8, hfDImpl, hDiscrEqOne⟩ := normLeEval hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, mapMulMulNeZeroEq, he⟩ := hφ.1
  obtain ⟨e', hHe_4, heImpl⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, mapMulMulNeZeroEq.add hHe_4, fun π x =>
    ((hNatDegreeLeN ℂ _).mul _ _).trans (Nat.add_le_add (he π x) (heImpl π x))⟩, ?_⟩
  have hC3 := hC.pull (etaleCoordinates_5 Γ)
  have hLamIdentity_56 : lamInProof fun p => D ((etaleCoordinates_5 Γ).par p) := explicitBounds_8.comp (etaleCoordinates_5 Γ).powDvdIdeal
  have v1 : ComapDistinctCondition (etaleCoordinates_8 Γ) (fun _ => B) fun _ x w => x.2 (true, w) := pullComapDistinctGt (hD.var (Γ := recInl Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : ComapDistinctCondition (etaleCoordinates_8 Γ) (fun _ => B) fun _ x w => x.2 (false, w) := pullComapDistinctGt (hD.var (Γ := recInl Γ) fun _ => Bool × B) fun _ w => (false, w)
  have wittVector_6 : ComapDistinctCondition (etaleCoordinates_8 Γ) (fun _ => B) fun _ x => x.1.2 := ComapDistinctCondition.pull (hD.var _) (Hom.ackBound_11 (recInl Γ) _)
  have colIdentityMemValuationSubring := submoduleConditionGt_6 hD hP hLamIdentity_56 v1 true
  have IsNoetherianRingIsAlgebraicCondition := submoduleConditionGt_6 hD hP hLamIdentity_56 v1 false
  have BinaryPolynomialImpl := submoduleConditionGt_6 hD hP hLamIdentity_56 v2 true
  have valuationSubringInProof_4 := submoduleConditionGt_6 hD hP hLamIdentity_56 v2 false
  refine submoduleInProof_43.congr (submoduleGt_35 hD (Γ := recInl Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).analyticAtIdentity (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).analyticAtIdentity (D p.1) (fun w => v (false, w)) ∧
      aeval (C p.1 x.1).z (mNePolynomial (D p.1) (fun m => v (true, true, m)) * mNePolynomial (D p.1) (fun m => v (false, true, m))) /
      aeval (C p.1 x.1).z (mNePolynomial (D p.1) (fun m => v (true, false, m)) * mNePolynomial (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).analyticAtIdentity p.2 x.2)
    (hD.and (submoduleIdentity_101 hD (hφ.pull (etaleCoordinates_5 Γ)) hLamIdentity_56 v1) (hD.and (submoduleIdentity_101 hD (hψ.pull (etaleCoordinates_5 Γ)) hLamIdentity_56 v2)
        (submoduleEqAeval_4 hD hT hP hC3 (submoduleConditionGtMul_2 hT colIdentityMemValuationSubring BinaryPolynomialImpl) (submoduleConditionGtMul_2 hT IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4)
          (submoduleConditionGt_6 hD hP (lamInProof.snd lamInProof.id') wittVector_6 true) (submoduleConditionGt_6 hD hP (lamInProof.snd lamInProof.id') wittVector_6 false))))) fun p x => ?_
  show φ p.1 x.1 * ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, -, -⟩ := aevalIdentity_310 hR hP (hn p.1 x.1) (hfDImpl p.1 x.1) (hDiscrEqOne p.1 x.1)
    refine ⟨v, e1, e2, ?_⟩
    rw [← h, e1, e2, FieldAlgTopParData.analyticAtIdentity, FieldAlgTopParData.analyticAtIdentity, div_mul_div_comm]
    simp only [map_mul]
  · rintro ⟨v, e1, e2, h⟩
    rw [e1, e2, FieldAlgTopParData.analyticAtIdentity, FieldAlgTopParData.analyticAtIdentity, div_mul_div_comm, ← h]
    simp only [map_mul]

theorem transLePullGt (hC : submonoidEnd Γ C) {φ : ∀ π x, (C π x).K} (hφ : LamToNatCondition Γ C φ) : LamToNatCondition Γ C fun π x => (φ π x)⁻¹ := by
  obtain ⟨D, explicitBounds_8, hfDImpl, -⟩ := normLeEval hD hT hP hR hC hφ hφ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, mapMulMulNeZeroEq, he⟩ := hφ.1
  refine ⟨⟨e, mapMulMulNeZeroEq, fun π x => ((hNatDegreeLeN ℂ _).inv _).trans_le (he π x)⟩, ?_⟩
  have hC3 := hC.pull (etaleCoordinates_5 Γ)
  have hLamIdentity_56 : lamInProof fun p => D ((etaleCoordinates_5 Γ).par p) := explicitBounds_8.comp (etaleCoordinates_5 Γ).powDvdIdeal
  have v1 : ComapDistinctCondition (etaleCoordinates_8 Γ) (fun _ => B) fun _ x w => x.2 (true, w) := pullComapDistinctGt (hD.var (Γ := recInl Γ) fun _ => Bool × B) fun _ w => (true, w)
  have wittVector_6 : ComapDistinctCondition (etaleCoordinates_8 Γ) (fun _ => B) fun _ x => x.1.2 := ComapDistinctCondition.pull (hD.var _) (Hom.ackBound_11 (recInl Γ) _)
  refine submoduleInProof_43.congr (submoduleGt_35 hD (Γ := recInl Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).analyticAtIdentity (D p.1) (fun w => v (true, w)) ∧
      aeval (C p.1 x.1).z (mNePolynomial (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (mNePolynomial (D p.1) (fun m => v (true, true, m))) = (C p.1 x.1).analyticAtIdentity p.2 x.2)
    (hD.and (submoduleIdentity_101 hD (hφ.pull (etaleCoordinates_5 Γ)) hLamIdentity_56 v1)
        (submoduleEqAeval_4 hD hT hP hC3 (submoduleConditionGt_6 hD hP hLamIdentity_56 v1 false) (submoduleConditionGt_6 hD hP hLamIdentity_56 v1 true)
          (submoduleConditionGt_6 hD hP (lamInProof.snd lamInProof.id') wittVector_6 true) (submoduleConditionGt_6 hD hP (lamInProof.snd lamInProof.id') wittVector_6 false)))) fun p x => ?_
  show (φ p.1 x.1)⁻¹ = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, -⟩ := aevalIdentity_310 hR hP (hn p.1 x.1) (hfDImpl p.1 x.1) (hfDImpl p.1 x.1)
    refine ⟨v, e1, ?_⟩
    rw [← h, e1, FieldAlgTopParData.analyticAtIdentity, inv_div]
  · rintro ⟨v, e1, h⟩
    rw [e1, FieldAlgTopParData.analyticAtIdentity, inv_div, ← h]

end
end IdVarTheory
end Arithmetic.EffectiveFormImpl

