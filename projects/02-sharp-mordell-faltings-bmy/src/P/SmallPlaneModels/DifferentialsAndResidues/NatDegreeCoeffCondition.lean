module
public import P.SmallPlaneModels.DifferentialsAndResidues.MapRingHomNum
public import P.SmallPlaneModels.DifferentialsAndResidues.EqZeroOfNegCoeMapRingHom

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open Polynomial TruncatedWittVectorCarrier
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {T : Type} [CommRing T] [CharP T p] {Φ : AddSubgroupMonoEqZeroOfNegEqZeroOf T} {d : ℕ}

theorem numDenMemPow {G num den : (TruncatedWittVectorCarrier p T)[X][Y]} (hG : (Φ.surjectiveEqCoeff p).NatDegreeCoeffCondition_7 d G)
    (hnum : (Φ.surjectiveEqCoeff p).NatDegreeCoeffCondition_7 d num) (hden : (Φ.surjectiveEqCoeff p).NatDegreeCoeffCondition_7 d den) :
    numDen_4 G num den ∈ (Φ.finsuppEqAdd d).F (3 * p * (d * (d + 1) ^ 2)) 1 := by
  have hred : ∀ {Q : (TruncatedWittVectorCarrier p T)[X][Y]}, (Φ.surjectiveEqCoeff p).NatDegreeCoeffCondition_7 d Q →
      natDegreeMapLeArithmetic Q ^ p ∈ (Φ.finsuppEqAdd d).F (p * (d * (d + 1) ^ 2)) 0 := fun h =>
    (Φ.finsuppEqAdd d).sMemSubmodule ((Φ.finsuppEqAdd d).comapLinearMap h.natDegreeMapLeArithmetic.qMemPow p) le_rfl (by simp)
  have hderImpl : ∀ {Q : (TruncatedWittVectorCarrier p T)[X][Y]}, (Φ.surjectiveEqCoeff p).NatDegreeCoeffCondition_7 d Q →
      derivative (natDegreeMapLeArithmetic Q) ^ p ∈ (Φ.finsuppEqAdd d).F (p * (d * (d + 1) ^ 2)) 0 := fun h =>
    (Φ.finsuppEqAdd d).sMemSubmodule ((Φ.finsuppEqAdd d).comapLinearMap (AddSubgroupMonoEqZeroOfNegEqZeroOf.derivativeMembership h.natDegreeMapLeArithmetic.qMemPow) p) le_rfl
      (by simp)
  have hdefImpl : ∀ {Q : (TruncatedWittVectorCarrier p T)[X][Y]}, (Φ.surjectiveEqCoeff p).NatDegreeCoeffCondition_7 d Q →
      derivativeInProof_8 G Q ∈ (Φ.finsuppEqAdd d).F (2 * p * (d * (d + 1) ^ 2)) 1 := fun h => by
    unfold derivativeInProof_8
    refine sub_mem ?_ ?_
    · exact (Φ.finsuppEqAdd d).sMemSubmodule ((Φ.finsuppEqAdd d).mul_mem (hderImpl hG) (AddSubgroupMonoEqZeroOfNegEqZeroOf.mulMembership_37 h.qMemPow))
        (le_of_eq (by ring)) le_rfl
    · exact (Φ.finsuppEqAdd d).sMemSubmodule ((Φ.finsuppEqAdd d).mul_mem (hderImpl h) (AddSubgroupMonoEqZeroOfNegEqZeroOf.mulMembership_37 hG.qMemPow))
        (le_of_eq (by ring)) le_rfl
  unfold numDen_4
  refine sub_mem ?_ ?_
  · exact (Φ.finsuppEqAdd d).sMemSubmodule ((Φ.finsuppEqAdd d).mul_mem (hdefImpl hnum) (hred hden)) (le_of_eq (by ring)) le_rfl
  · exact (Φ.finsuppEqAdd d).sMemSubmodule ((Φ.finsuppEqAdd d).mul_mem (hdefImpl hden) (hred hnum)) (le_of_eq (by ring)) le_rfl

structure NumDenMapRingHomData.NatDegreeCoeffCondition_7 (D : NumDenMapRingHomData p T) (Φ : AddSubgroupMonoEqZeroOfNegEqZeroOf T) (d : ℕ) : Prop where
  G : (Φ.surjectiveEqCoeff p).NatDegreeCoeffCondition_7 d D.G
  num : (Φ.surjectiveEqCoeff p).NatDegreeCoeffCondition_7 d D.num
  den : (Φ.surjectiveEqCoeff p).NatDegreeCoeffCondition_7 d D.den
  n : Φ.NatDegreeCoeffCondition_7 d (C D.n)
  m : Φ.NatDegreeCoeffCondition_7 d (C D.m)
  a : Φ.NatDegreeCoeffCondition_7 d (C D.a)
  U : Φ.NatDegreeCoeffCondition_7 d D.U

theorem NumDenMapRingHomData.isRightMembership {D : NumDenMapRingHomData p T} (hD : D.NatDegreeCoeffCondition_7 Φ d) (hG : D.G.Monic) (hm : D.m.Monic) {c : ℤ}
    {B : T[X][Y]} (hB : B ∈ (Φ.finsuppEqAdd d).F c 0) (r : ℕ) :
    D.valueImpl B r ∈ Φ.F (c + 10 * p * (d * (d + 1) ^ 2)) 1 := by
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have hAddNeZero : ((2 * p - r : ℕ) : ℤ) ≤ 2 * p := by omega
  have hOneLeMul_4 := hD.G.natDegreeMapLeArithmetic
  have hC : (C (D.a ^ (3 * p) * D.n ^ (2 * p - r)) : T[X][Y]) = C D.a ^ (3 * p) * C D.n ^ (2 * p - r) := by
    rw [map_mul, map_pow, map_pow]
  have hM : D.aevalDistinct_3 B r * derivative (natDegreeMapLeArithmetic D.G) ∈ (Φ.finsuppEqAdd d).F (c + 10 * p * (d * (d + 1) ^ 2)) 1 := by
    have h := (Φ.finsuppEqAdd d).mul_mem ((Φ.finsuppEqAdd d).mul_mem ((Φ.finsuppEqAdd d).mul_mem
      ((Φ.finsuppEqAdd d).mul_mem hB (numDenMemPow hD.G hD.num hD.den)) ((Φ.finsuppEqAdd d).comapLinearMap hD.U.qMemPow p))
      ((Φ.finsuppEqAdd d).mul_mem ((Φ.finsuppEqAdd d).comapLinearMap hD.a.qMemPow (3 * p))
        ((Φ.finsuppEqAdd d).comapLinearMap hD.n.qMemPow (2 * p - r)))) (AddSubgroupMonoEqZeroOfNegEqZeroOf.derivativeMembership hOneLeMul_4.qMemPow)
    rw [NumDenMapRingHomData.aevalDistinct_3, hC]
    refine (Φ.finsuppEqAdd d).sMemSubmodule h ?_ (by simp)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hAddNeZero hD0, mul_le_mul_of_nonneg_right hp hD0]
  have hrem := hOneLeMul_4.rangeNonnegMem (monicInProof_7 hG) hM
  have hcoefImpl := (Φ.carrierCoeff d).coeffMembership_11 hrem ((natDegreeMapLeArithmetic D.G).natDegree - 1)
  obtain ⟨-, hmcImpl⟩ := hD.m
  have isHomogeneousGt : D.m ∈ (Φ.carrierCoeff d).F (d * D.m.natDegree) 0 :=
    Φ.fMemCarrierCoeff_2 d hm fun i _ => by simpa using (hmcImpl 0).2 i
  have hmp : D.m ^ p ∈ (Φ.carrierCoeff d).F (d * (D.m ^ p).natDegree) 0 := by
    rw [hm.natDegree_pow]
    exact (Φ.carrierCoeff d).sMemSubmodule ((Φ.carrierCoeff d).comapLinearMap isHomogeneousGt p) (le_of_eq (by push_cast; ring)) (by simp)
  exact Φ.coeffMembership_11 (Φ.subsingletonOrNontrivialMem (hm.pow p) hmp hcoefImpl) _

end Arithmetic.CurveReduction
