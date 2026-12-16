module
public import P.SmallPlaneModels.DifferentialsAndResidues.Subring

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open Polynomial TruncatedWittVectorCarrier
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def natDegreeMapLeArithmetic (Q : (TruncatedWittVectorCarrier p R)[X][Y]) : R[X][Y] := Q.map (mapRingHom toFunCoeff)

def mapRingHomTag (f : R →+* S) (Q : (TruncatedWittVectorCarrier p R)[X][Y]) : (TruncatedWittVectorCarrier p S)[X][Y] := Q.map (mapRingHom (tagInProof f))

def coeffEvalEval (Q : (TruncatedWittVectorCarrier p R)[X][Y]) : R[X][Y] :=
  coeffInProof_5 ((mapRingHomTag ((C : R[X] →+* R[X][Y]).comp C) Q).evalEval (lamWittVector (C X)) (lamWittVector Y))

theorem derivativeIdentity_6 (Q : (TruncatedWittVectorCarrier p R)[X][Y]) : natDegreeMapLeArithmetic (derivative Q) = derivative (natDegreeMapLeArithmetic Q) := by
  exact (derivative_map Q _).symm

theorem derivativeIdentity_22 (f : R →+* S) (Q : (TruncatedWittVectorCarrier p R)[X][Y]) :
    mapRingHomTag f (derivative Q) = derivative (mapRingHomTag f Q) := by
  exact (derivative_map Q _).symm

theorem monicInProof_7 {Q : (TruncatedWittVectorCarrier p R)[X][Y]} (hQ : Q.Monic) : (natDegreeMapLeArithmetic Q).Monic := hQ.map _

theorem mapRingHomIdentity_24 (f : R →+* S) (Q : (TruncatedWittVectorCarrier p R)[X][Y]) :
    natDegreeMapLeArithmetic (mapRingHomTag f Q) = (natDegreeMapLeArithmetic Q).map (mapRingHom f) := by
  simp only [natDegreeMapLeArithmetic, mapRingHomTag, map_map, mapRingHom_comp, tagIdentity_10]

theorem mapMapMapRingHomCompEq {T : Type} [CommRing T] (g : S →+* T) (f : R →+* S) (Q : (TruncatedWittVectorCarrier p R)[X][Y]) :
    mapRingHomTag g (mapRingHomTag f Q) = mapRingHomTag (g.comp f) Q := by
  simp only [mapRingHomTag, map_map, mapRingHom_comp, tagIdentity_7]

theorem tagEqEvalEval (f : R →+* S) (Q : (TruncatedWittVectorCarrier p R)[X][Y]) (x y : TruncatedWittVectorCarrier p R) :
    tagInProof f (Q.evalEval x y) = (mapRingHomTag f Q).evalEval (tagInProof f x) (tagInProof f y) := by
  exact (map_mapRingHom_evalEval (tagInProof f) Q x y).symm

theorem mapRingHomIdentity_18 (f : R →+* S) (Q : (TruncatedWittVectorCarrier p R)[X][Y]) :
    coeffEvalEval (mapRingHomTag f Q) = (coeffEvalEval Q).map (mapRingHom f) := by
  have h : ((C : S[X] →+* S[X][Y]).comp C).comp f =
      (mapRingHom (mapRingHom f)).comp ((C : R[X] →+* R[X][Y]).comp C) := by
    ext a; simp
  have key := tagEqEvalEval (p := p) (mapRingHom (mapRingHom f)) (mapRingHomTag ((C : R[X] →+* R[X][Y]).comp C) Q)
    (lamWittVector (C X)) (lamWittVector Y)
  simp only [tagIdentity_11, coe_mapRingHom, map_C, map_X] at key
  rw [coeffEvalEval, coeffEvalEval, mapMapMapRingHomCompEq, h, ← mapMapMapRingHomCompEq, ← key, coeffIdentity_41, coe_mapRingHom]

variable [Algebra R S]

omit [Fact p.Prime] in
private theorem aevalAevalEqMapRingHom (a b : S) (P : R[X][Y]) :
    aevalAeval a b P = (P.map (mapRingHom (algebraMap R S))).evalEval a b := by
  rw [← eval₂_eval₂RingHom_apply]
  change ((aevalAeval a b).toRingHom : R[X][Y] →+* S) P = eval₂RingHom (eval₂RingHom (algebraMap R S) a) b P
  congr 1
  ext <;> simp

theorem algebraMapEqAevalAeval_2 (Q : (TruncatedWittVectorCarrier p R)[X][Y]) (x y : TruncatedWittVectorCarrier p S) :
    toFunCoeff ((mapRingHomTag (algebraMap R S) Q).evalEval x y) =
      aevalAeval (toFunCoeff x) (toFunCoeff y) (natDegreeMapLeArithmetic Q) := by
  rw [aevalAevalEqMapRingHom, ← mapRingHomIdentity_24, natDegreeMapLeArithmetic, map_mapRingHom_evalEval]

theorem coeffEqAevalAeval_2 (Q : (TruncatedWittVectorCarrier p R)[X][Y]) (x y : S) :
    coeffInProof_5 ((mapRingHomTag (algebraMap R S) Q).evalEval (lamWittVector x) (lamWittVector y)) = aevalAeval x y (coeffEvalEval Q) := by
  have h : ((aevalAeval x y).toRingHom : R[X][Y] →+* S).comp ((C : R[X] →+* R[X][Y]).comp C) = algebraMap R S := by
    ext a; simp
  have key := tagEqEvalEval (p := p) ((aevalAeval x y).toRingHom : R[X][Y] →+* S)
    (mapRingHomTag ((C : R[X] →+* R[X][Y]).comp C) Q) (lamWittVector (C X)) (lamWittVector Y)
  have hx : ((aevalAeval x y).toRingHom : R[X][Y] →+* S) (C X) = x := by simp
  have hy : ((aevalAeval x y).toRingHom : R[X][Y] →+* S) Y = y := by simp
  rw [tagIdentity_11, tagIdentity_11, hx, hy] at key
  rw [coeffEvalEval, ← h, ← mapMapMapRingHomCompEq, ← key, coeffIdentity_41]
  rfl

theorem coeffEqAevalAeval [CharP S p] (Q : (TruncatedWittVectorCarrier p R)[X][Y]) (x : S) (y : TruncatedWittVectorCarrier p S) :
    coeffInProof_5 ((mapRingHomTag (algebraMap R S) Q).evalEval (lamWittVector x) y) = aevalAeval x (toFunCoeff y) (coeffEvalEval Q) +
      aevalAeval x (toFunCoeff y) (derivative (natDegreeMapLeArithmetic Q)) ^ p * coeffInProof_5 y := by
  conv_lhs => rw [← coeffEqU y, ← map_evalRingHom_eval, evalIdentity_289, coeffIdentity_61,
    map_evalRingHom_eval, derivative_map, map_evalRingHom_eval, ← derivativeIdentity_22,
    coeffEqAevalAeval_2, algebraMapEqAevalAeval_2]
  simp only [aIdentity_47, derivativeIdentity_6]

end Arithmetic.CurveReduction
