import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData
import P.FunctionFieldValuations.GaussValuationExtensions.MvPolynomialIffHyperfilter
import P.FunctionFieldValuations.GaussValuationExtensions.ReflectReduce

noncomputable section
namespace Arithmetic.FunctionFieldValuations
open ReflectMulPowInvertibleTheory

theorem subringRingHom (_h : ContractData_5) : ValuationSubringCondition_3 := by
  intro K _
  refine ⟨fun R Ω _ _ ψ => ?_, existsValuationSubringAlgebraMap_2⟩
  let Γ : Subring (K × Ω) := (RingHom.prod R.subtype ψ).range
  have hΓ : ArithmeticCondition_585 Γ := by
    rintro b ⟨r, hr⟩
    have h1 : (r : K) = 0 := congrArg Prod.fst hr
    have h2 : ψ r = b := congrArg Prod.snd hr
    rw [← h2, show r = 0 from Subtype.ext h1, map_zero]
  obtain ⟨M, hZornLeNonemptySubring, hM, hmax⟩ := valuationDistinct_3 Γ hΓ
  have hE := ringHomProd hM hmax
  let W : ValuationSubring K :=
    { mvPolynomialEqAdjoin M with
      mem_or_inv_mem' := fun x => by
        rcases eq_or_ne x 0 with rfl | x0
        · exact .inl (mvPolynomialEqAdjoin M).zero_mem
        · exact val hE x0 }
  have schemeInProof_21 : R ≤ W.toSubring := fun a ha => arithmeticMem (hZornLeNonemptySubring ⟨⟨a, ha⟩, rfl⟩)
  let ψ' : W →+* Ω :=
    { toFun := fun a => instMulIdentityCard hM ⟨a.1, a.2⟩
      map_one' := (instMulIdentityCard hM).map_one
      map_mul' := fun a b => (instMulIdentityCard hM).map_mul ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
      map_zero' := (instMulIdentityCard hM).map_zero
      map_add' := fun a b => (instMulIdentityCard hM).map_add ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ }
  refine ⟨W, schemeInProof_21, ψ', fun a => analyticAtIdentity_2 hM (hZornLeNonemptySubring ⟨a, rfl⟩), fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra c
    have v1 : W.valuation (a : K) = 1 := le_antisymm (W.valuation_le_one a) (not_lt.1 c)
    have u := ((W.valuation_eq_one_iff a).2 v1).map ψ'
    rw [h, isUnit_zero_iff] at u
    exact zero_ne_one u
  · by_contra c
    have m := ReflectMulPowInvertibleTheory.detLog hE (s := ⟨a.1, a.2⟩) c
    have u : IsUnit a := IsUnit.of_mul_eq_one (b := ⟨_, m⟩) (Subtype.ext (mul_inv_cancel₀ (valueNeZero_116 c)))
    rw [W.valuation_eq_one_iff] at u
    exact (ne_of_lt h) u

end Arithmetic.FunctionFieldValuations
