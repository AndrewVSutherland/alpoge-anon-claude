module
public import P.SmallPlaneModels.BranchClasses.BranchCore
public import P.SmallPlaneModels.BranchClasses.Small

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {s : BasisBranchData} {R S : Type} [CommRing R] [CommRing S]

namespace ModelMvPolynomialDualIsHomogeneous

variable (P : ModelMvPolynomialDualIsHomogeneous R) (b : CoreBranchComputableGtBranchData s R) (A B : s.σ.Γ) (e : ℕ)

theorem polynomialMapMapEq {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (P.toFunAdditive f).toFunAdditive g = P.toFunAdditive (g.comp f) := by
  simp only [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, Polynomial.map_map, mapRingHom_comp, RingHom.comp_apply]

theorem coeffMapCoeMapRingHomEq (f : R →+* S) : (P.toFunAdditive f).lcInvCoeff = P.lcInvCoeff.map f := by
  simp only [lcInvCoeff, ModelMvPolynomialDualIsHomogeneous.toFunAdditive, coeff_map, coe_mapRingHom, Polynomial.map_mul, map_C]

theorem pivotIdentity : (P.cardLeN b A e).Finite := by
  exact (((((((((rangeCoeff_8 _).union (rangeCoeff_8 _)).union (rangeCoeff_8 _)).union
    (rangeCoeff_8 _)).union (rangeCoeff_8 _)).union (finiteIicNatDegree _)).union (finiteIicNatDegree _)).union
      (finiteIicNatDegree _)).union (Set.finite_iUnion fun _ => rangeCoeff_8 _)).insert _

theorem monicCoreEq (f : R →+* S) : (P.toFunAdditive f).cardLeN (b.toFunAdditive f) A e = f '' P.cardLeN b A e := by
  have hG : (b.kerEqIdeal A).Monic := DepTauCardDepData.monicInProof b.core A
  simp only [cardLeN, Set.image_insert_eq, Set.image_union, Set.image_iUnion, ← rangeCoeffIdentity_4, ← coeffMapEq,
    CoreBranchComputableGtBranchData.mapRingHomIdentity, CoreBranchComputableGtBranchData.mapRingHomIdentity_5, coeffMapCoeMapRingHomEq, ← Polynomial.map_pow,
    ← map_modByMonic _ hG]
  rfl

theorem subringEqP_2 : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ P' : ModelMvPolynomialDualIsHomogeneous A, P'.toFunAdditive A.subtype = P := by
  refine ⟨rangeCoeff_4 P.num ∪ rangeCoeff_4 P.den ∪ rangeCoeff_4 P.hSizeLeN_2 ∪ rangeCoeff_4 P.hSizeLeN_3 ∪
    biUnionSupport P.n ∪ biUnionSupport P.hSizeLeN_4 ∪ biUnionSupport P.a ∪ rangeCoeff_4 P.χ ∪ {P.lcInv}, ?_, fun A hA => ?_⟩
  · exact ((((((((rangeCoeff_8 _).union (rangeCoeff_8 _)).union (rangeCoeff_8 _)).union
      (rangeCoeff_8 _)).union (finiteIicNatDegree _)).union (finiteIicNatDegree _)).union (finiteIicNatDegree _)).union
        (rangeCoeff_8 _)).union (Set.finite_singleton _)
  simp only [Set.union_subset_iff, Set.singleton_subset_iff] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6Impl⟩, h7⟩, h8Impl⟩, h9Impl⟩ := hA
  obtain ⟨num, hnum⟩ := mapRingHomEqQ h1
  obtain ⟨den, hden⟩ := mapRingHomEqQ h2
  obtain ⟨pc, hpc⟩ := mapRingHomEqQ h3
  obtain ⟨analyticAtEqDet, hwc⟩ := mapRingHomEqQ h4
  obtain ⟨n, hn⟩ := subtypeEqQ h5
  obtain ⟨w, hw⟩ := subtypeEqQ h6Impl
  obtain ⟨a, ha⟩ := subtypeEqQ h7
  obtain ⟨χ, hχ⟩ := mapRingHomEqQ h8Impl
  refine ⟨⟨num, den, pc, analyticAtEqDet, n, w, P.hNBound_2, a, χ, ⟨P.lcInv, h9Impl⟩⟩, ?_⟩
  simp only [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, hnum, hden, hpc, hwc, hn, hw, ha, hχ, Subring.coe_subtype]

variable {P b A B e}

theorem LeadingDenominatorCondition.map (h : P.LeadingDenominatorCondition b A B e) (f : R →+* S) :
    (P.toFunAdditive f).LeadingDenominatorCondition (b.toFunAdditive f) A B e := by
  have hE : (b.toFunAdditive f).kerEqIdeal = fun c => (b.kerEqIdeal c).map (mapRingHom f) :=
    funext (CoreBranchComputableGtBranchData.mapRingHomIdentity b f)
  have hN : (b.toFunAdditive f).polynomialMvPolynomial_4 A = fun t => (b.polynomialMvPolynomial_4 A t).map (mapRingHom f) :=
    funext (CoreBranchComputableGtBranchData.mapRingHomIdentity_5 b f A)
  have hD {x y : R[X][Y]} (hxy : x ∣ y) : x.map (mapRingHom f) ∣ y.map (mapRingHom f) :=
    Polynomial.map_dvd _ hxy
  refine ⟨?_, h.nonzero.map f, ?_, ?_, h.lcInvInProof.map _, fun j => ?_, ?_, ?_, ?_⟩
  · rw [hE, hN]
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive] using hD h.fraction
  · rw [hE]
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, derivative_map] using hD h.polar
  · rw [hE, coeffMapCoeMapRingHomEq]
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, mapRingHomIdentity_2] using hD h.wronskian
  · simp only [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (h.hCoeffLeMul j)
  · rw [hE, hN]
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, Polynomial.map_sum, DepTauCardDepData.mapRingHomIdentity_3] using hD h.eqn
  · rw [coeffMapCoeMapRingHomEq]
    exact h.matrixDet_4.map f
  · rw [coeffMapCoeMapRingHomEq]
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive] using Polynomial.map_dvd f h.normIdentity_2

theorem LeadingDenominatorCondition.polynomialMonic {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : LiftsIffSetRangeCondition f)
    (h : ∀ o, (P.toFunAdditive (f o)).LeadingDenominatorCondition (b.toFunAdditive (f o)) A B e) : P.LeadingDenominatorCondition b A B e := by
  have hF := hf.polynomial
  have hG : (b.kerEqIdeal A).Monic := DepTauCardDepData.monicInProof b.core A
  have hE (o : Ω) : (b.toFunAdditive (f o)).kerEqIdeal = fun c => (b.kerEqIdeal c).map (mapRingHom (f o)) :=
    funext (CoreBranchComputableGtBranchData.mapRingHomIdentity b (f o))
  have hN (o : Ω) : (b.toFunAdditive (f o)).polynomialMvPolynomial_4 A = fun t => (b.polynomialMvPolynomial_4 A t).map (mapRingHom (f o)) :=
    funext (CoreBranchComputableGtBranchData.mapRingHomIdentity_5 b (f o) A)
  have hnorm : CoeffNatDegreeCondition (s.σ.irredInProof * s.σ.irredInProof) P.lcInvCoeff :=
    hf.transitionMapMinpolyBound fun o => coeffMapCoeMapRingHomEq P (f o) ▸ (h o).matrixDet_4
  refine ⟨hF.mulIdentity_10 hG fun o => ?_, hf.unfoldPolynomial fun o => (h o).nonzero, hF.mulIdentity_10 hG fun o => ?_,
    hF.mulIdentity_10 hG fun o => ?_, hF.transitionMapMinpolyBound fun o => (h o).lcInvInProof, fun j => hf.minpolyBound fun o => ?_,
    hF.mulIdentity_10 hG fun o => ?_, hnorm, hf.mulIdentity_10 (hnorm.orderEqLeadingCoeff.pow e) fun o => ?_⟩
  · have h1 := (h o).fraction
    rw [hE, hN] at h1
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive] using h1
  · have h1 := (h o).polar
    rw [hE] at h1
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, derivative_map] using h1
  · have h1 := (h o).wronskian
    rw [hE, coeffMapCoeMapRingHomEq] at h1
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, mapRingHomIdentity_2] using h1
  · simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, coeff_map] using (h o).hCoeffLeMul j
  · have h1 := (h o).eqn
    rw [hE, hN] at h1
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive, Polynomial.map_sum, DepTauCardDepData.mapRingHomIdentity_3] using h1
  · have h1 := (h o).normIdentity_2
    rw [coeffMapCoeMapRingHomEq] at h1
    simpa [ModelMvPolynomialDualIsHomogeneous.toFunAdditive] using h1

end ModelMvPolynomialDualIsHomogeneous

end Arithmetic.CurveReduction
