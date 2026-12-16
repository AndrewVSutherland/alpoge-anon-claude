import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType
import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace linearMapExistsExtend

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes)

def toFunAevalIff (E : EqnLocallyOpensToBaseData Ω F) (Z : Finset (PlaceImpl Ω F)) : pImpl Ω E →ₗ[Ω] Z → Ω where
  toFun a P := P.1.val ((a : F) * P.1.aevalIff_4 ^ E P.1)
  map_add' a b := funext fun P => by
    simp only [Submodule.coe_add, add_mul, Pi.add_apply]
    exact P.1.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (aevalIff_24 hC a.2 P.1)
      (aevalIff_24 hC b.2 P.1)
  map_smul' c a := funext fun P => by
    simp only [Submodule.coe_smul, Algebra.smul_def, mul_assoc, RingHom.id_apply, Pi.smul_apply]
    rw [P.1.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (P.1.algebraMapInProof_4 hC.ratFunc c)
      (aevalIff_24 hC a.2 P.1), P.1.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]
    simp

include hC in
theorem valuationIdentityIdentity_122 (P : PlaceImpl Ω F) {a : F} (ha : a ≠ 0) (n : ℤ) :
    P.valuationIdentity (a * P.aevalIff_4 ^ n) = P.valuationIdentity a + n := by
  rw [hC.unfoldVAdd Ω F P a _ ha (zpow_ne_zero n (P.aevalIffNeZero hC.ratFunc_3)),
    P.valuationIdentityIdentity hC.unfoldVAdd (P.aevalIffNeZero hC.ratFunc_3), P.evalIdentity_6 hC.ratFunc_3, mul_one]

include hC in
theorem algebraMapIff_3 (P : PlaceImpl Ω F) (a : F) (n : ℤ) :
    P.oneLeFinrank 1 (a * P.aevalIff_4 ^ n) ↔ P.oneLeFinrank (-(n - 1)) a := by
  by_cases ha : a = 0
  · simp [ha, PlaceImpl.oneLeFinrank]
  have h0 : a * P.aevalIff_4 ^ n ≠ 0 :=
    mul_ne_zero ha (zpow_ne_zero n (P.aevalIffNeZero hC.ratFunc_3))
  rw [P.valuationIdentityIff h0, P.valuationIdentityIff ha, valuationIdentityIdentity_122 hC P ha]
  omega

omit [IrreducibleSubmoduleCondition Ω F] in
theorem finsuppIdentity_115 (Z : Finset (PlaceImpl Ω F)) (Q : PlaceImpl Ω F) :
    (∑ P ∈ Z, Finsupp.single P 1 : EqnLocallyOpensToBaseData Ω F) Q = if Q ∈ Z then 1 else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

end linearMapExistsExtend

theorem linearMapExistsExtend : BaseSubringCondition := by
  intro hB Ω F _ _ _ _ E Z
  have hC := hB.1
  have := hC.ratFunc_5 Ω F E
  obtain ⟨ev, logHeightLeFinrank⟩ := LinearMap.exists_extend (linearMapExistsExtend.toFunAevalIff hC E Z)
  have hvalImpl : ∀ a ∈ pImpl Ω E, ∀ P : Z, ev a P = P.1.val (a * P.1.aevalIff_4 ^ E P) :=
    fun a ha P => by
    have := congrArg (fun g => g ⟨a, ha⟩ P) logHeightLeFinrank
    simpa [linearMapExistsExtend.toFunAevalIff] using this
  set D : EqnLocallyOpensToBaseData Ω F := ∑ P ∈ Z, Finsupp.single P 1 with hD
  have hdegImpl : (E - D).asIdealEqP = E.asIdealEqP - Z.card := by rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, hD, finsuppEqCard]
  have hkerImpl : pImpl Ω E ⊓ LinearMap.ker ev = pImpl Ω (E - D) := by
    ext a
    constructor
    · rintro ⟨haE, hk⟩
      have hk : ev a = 0 := hk
      have haE : a ∈ pImpl Ω E := haE
      rw [hC.placeCondition Ω F] at haE ⊢
      intro Q
      rw [Finsupp.sub_apply, hD, linearMapExistsExtend.finsuppIdentity_115]
      by_cases hQ : Q ∈ Z
      · rw [if_pos hQ, ← linearMapExistsExtend.algebraMapIff_3 hC]
        have h0 : Q.val (a * Q.aevalIff_4 ^ E Q) = 0 := by
          have := congrFun hk ⟨Q, hQ⟩
          rwa [hvalImpl a ((hC.placeCondition Ω F E a).mpr haE)] at this
        have := Q.algebraMapInProof_8 hC.ratFunc_2 (aevalIff_24 hC ((hC.placeCondition Ω F E a).mpr haE) Q)
        rwa [h0, map_zero, sub_zero] at this
      · rw [if_neg hQ, sub_zero]
        exact haE Q
    · intro ha
      have haE : a ∈ pImpl Ω E := by
        rw [hC.placeCondition Ω F] at ha ⊢
        intro Q
        refine Q.leTransInProof ?_ (ha Q)
        rw [Finsupp.sub_apply, hD, linearMapExistsExtend.finsuppIdentity_115]
        split_ifs <;> omega
      refine ⟨haE, ?_⟩
      show ev a = 0
      funext P
      rw [hvalImpl a haE P, Pi.zero_apply]
      apply P.1.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2
      rw [map_zero, sub_zero, linearMapExistsExtend.algebraMapIff_3 hC]
      have := (hC.placeCondition Ω F _ a).mp ha P.1
      rwa [Finsupp.sub_apply, hD, linearMapExistsExtend.finsuppIdentity_115, if_pos P.2] at this
  refine ⟨ev, hvalImpl, hkerImpl, fun h => ?_, hdegImpl⟩
  have := hC.ratFunc_5 Ω F (E - D)
  have hE := hC.ratFunc_10 Ω F E (by omega)
  have hEImpl := hC.ratFunc_10 Ω F (E - D) (by omega)
  have hrn := LinearMap.finrank_range_add_finrank_ker (ev.domRestrict (pImpl Ω E))
  rw [LinearMap.range_domRestrict] at hrn
  have hk : Module.finrank Ω (LinearMap.ker (ev.domRestrict (pImpl Ω E))) =
      Module.finrank Ω (pImpl Ω (E - D)) := by
    rw [← Submodule.finrank_map_subtype_eq, ← hkerImpl, ← Submodule.map_comap_subtype]
    rfl
  rw [hk] at hrn
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  omega

end Arithmetic.Parshin.LatticeChernInequality
