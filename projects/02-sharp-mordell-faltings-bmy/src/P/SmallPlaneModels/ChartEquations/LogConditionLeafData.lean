module
public import P.SmallPlaneModels.WittVectorCoeffs.ArithmeticCondition

@[expose] public section

noncomputable section

open Polynomial

namespace Arithmetic.CurveReduction

abbrev arithmeticAbelianHeights_3 (ι : Type) : Type := ι × ι × ι × ι

abbrev ArithmeticCarrier_5 (ι : Type) : Type := {v : Finset ι × ι × ι // v.2.1 ≠ v.2.2 ∧ v.2.1 ∈ v.1 ∧ v.2.2 ∈ v.1}

variable {ι : Type} [DecidableEq ι]

abbrev EtaleCoordinatesCondition_12 (Q : Set (arithmeticAbelianHeights_3 ι)) (v : ArithmeticCarrier_5 ι) : Prop := RootParFinrankBoundJacData.EtaleCoordinates Q v.1.1 v.1.2.1 v.1.2.2

abbrev arithmeticInProof_43 [Fintype ι] {R : Type} [CommRing R] (r : arithmeticAbelianHeights_3 ι → R) (v : ArithmeticCarrier_5 ι) : R[X] :=
  RootParFinrankBoundJacData.mvPolynomialWittVector_6 r v.1.1 v.1.2.1 v.1.2.2

theorem polynomialMapProdGt [Fintype ι] {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : arithmeticAbelianHeights_3 ι → R) (v : ArithmeticCarrier_5 ι) : arithmeticInProof_43 (fun q => f (r q)) v = (arithmeticInProof_43 r v).map f := by
  simp only [arithmeticInProof_43, RootParFinrankBoundJacData.mvPolynomialWittVector_6, RootParFinrankBoundJacData.arithmeticInProof_53, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem existsLeafNode {Q : Set (arithmeticAbelianHeights_3 ι)} {A : Finset ι} {i : ι} (h : RootParFinrankBoundJacData.lamInProof Q A i) (hA : 2 ≤ A.card) :
    ∃ v, EtaleCoordinatesCondition_12 Q v := by
  cases h with
  | leaf => simp at hA
  | node _ _ _ hc _ _ _ => exact ⟨⟨(_, _, _), hc.1, hc.2.1, hc.2.2.1⟩, hc⟩

structure LogConditionLeafData : Prop where
  leafInProof_3 : RootParFinrankBoundJacData.PrimeCharPCondition_143
  leafInProof_5 : RootParFinrankBoundJacData.PrimeCharPCondition_140
  leafInProof_6 : RootParFinrankBoundJacData.AbsoluteValueInjectiveCondition_3
  leafInProof_7 : RootParFinrankBoundJacData.AbsoluteValueInjectiveCondition_2
  logCondition_12 : RootParFinrankBoundJacData.LogCondition_14
  leafInProof_2 : RootParFinrankBoundJacData.NumberFieldFinitePlaceCondition_27
  arithmeticCondition_27 : RootParFinrankBoundJacData.ArithmeticCondition_155

end Arithmetic.CurveReduction
