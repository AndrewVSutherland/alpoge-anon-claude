module
public import P.SmallPlaneModels.DifferentialsAndResidues.CoeffEvalEval
public import P.SmallPlaneModels.ChartEquations.ArithmeticPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open Polynomial TruncatedWittVectorCarrier
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def derivativeInProof_8 (G Q : (TruncatedWittVectorCarrier p R)[X][Y]) : R[X][Y] :=
  derivative (natDegreeMapLeArithmetic G) ^ p * coeffEvalEval Q - derivative (natDegreeMapLeArithmetic Q) ^ p * coeffEvalEval G

def numDen_4 (G num den : (TruncatedWittVectorCarrier p R)[X][Y]) : R[X][Y] :=
  derivativeInProof_8 G num * natDegreeMapLeArithmetic den ^ p - derivativeInProof_8 G den * natDegreeMapLeArithmetic num ^ p

variable (p R) in
structure NumDenMapRingHomData where
  G : (TruncatedWittVectorCarrier p R)[X][Y]
  num : (TruncatedWittVectorCarrier p R)[X][Y]
  den : (TruncatedWittVectorCarrier p R)[X][Y]
  n : R[X]
  m : R[X]
  a : R[X]
  U : R[X][Y]

namespace NumDenMapRingHomData

def tagInProof (D : NumDenMapRingHomData p R) (f : R →+* S) : NumDenMapRingHomData p S where
  G := mapRingHomTag f D.G
  num := mapRingHomTag f D.num
  den := mapRingHomTag f D.den
  n := D.n.map f
  m := D.m.map f
  a := D.a.map f
  U := D.U.map (mapRingHom f)

def aevalDistinct_3 (D : NumDenMapRingHomData p R) (B : R[X][Y]) (r : ℕ) : R[X][Y] :=
  B * numDen_4 D.G D.num D.den * D.U ^ p * C (D.a ^ (3 * p) * D.n ^ (2 * p - r))

def valueImpl (D : NumDenMapRingHomData p R) (B : R[X][Y]) (r : ℕ) : R :=
  (((D.aevalDistinct_3 B r * derivative (natDegreeMapLeArithmetic D.G)) %ₘ natDegreeMapLeArithmetic D.G).coeff ((natDegreeMapLeArithmetic D.G).natDegree - 1) %ₘ
    D.m ^ p).coeff ((D.m ^ p).natDegree - 1)

end NumDenMapRingHomData

theorem derivativeIdentity_66 (f : R →+* S) (G Q : (TruncatedWittVectorCarrier p R)[X][Y]) :
    derivativeInProof_8 (mapRingHomTag f G) (mapRingHomTag f Q) = (derivativeInProof_8 G Q).map (mapRingHom f) := by
  simp only [derivativeInProof_8, mapRingHomIdentity_24, mapRingHomIdentity_18, derivative_map, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_sub]

theorem numDenIdentity (f : R →+* S) (G num den : (TruncatedWittVectorCarrier p R)[X][Y]) :
    numDen_4 (mapRingHomTag f G) (mapRingHomTag f num) (mapRingHomTag f den) = (numDen_4 G num den).map (mapRingHom f) := by
  simp only [numDen_4, derivativeIdentity_66, mapRingHomIdentity_24, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub]

theorem NumDenMapRingHomData.valueEqEval_2 [Nontrivial S] (D : NumDenMapRingHomData p R) (hG : D.G.Monic) (hm : D.m.Monic) (f : R →+* S)
    (B : R[X][Y]) (r : ℕ) : f (D.valueImpl B r) = (D.tagInProof f).valueImpl (B.map (mapRingHom f)) r := by
  have hnum : (D.tagInProof f).aevalDistinct_3 (B.map (mapRingHom f)) r = (D.aevalDistinct_3 B r).map (mapRingHom f) := by
    simp only [NumDenMapRingHomData.aevalDistinct_3, NumDenMapRingHomData.tagInProof, numDenIdentity, Polynomial.map_mul, Polynomial.map_pow,
      map_C, coe_mapRingHom]
  have hOneLeMul_4 : natDegreeMapLeArithmetic (D.tagInProof f).G = (natDegreeMapLeArithmetic D.G).map (mapRingHom f) := mapRingHomIdentity_24 f D.G
  have monicInProof_33 : (natDegreeMapLeArithmetic D.G).Monic := monicInProof_7 hG
  have hmp : (D.m ^ p).Monic := hm.pow p
  simp only [NumDenMapRingHomData.valueImpl, hnum, hOneLeMul_4, derivative_map, ← Polynomial.map_mul,
    ← Polynomial.map_modByMonic _ monicInProof_33, coeff_map, monicInProof_33.natDegree_map]
  simp only [NumDenMapRingHomData.tagInProof, ← Polynomial.map_pow, coe_mapRingHom, ← Polynomial.map_modByMonic _ hmp, coeff_map,
    hmp.natDegree_map]

end Arithmetic.CurveReduction
