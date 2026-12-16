import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.MvPolynomial

set_option autoImplicit false

noncomputable section

open MvPolynomial
open SmoothHypersurfaces (matrixInProof_572 mvPolynomialEqMatrix_4)

namespace ProjectiveVarieties
namespace matrixCondition_14
variable {s N : ℕ} {R : Type} [CommRing R]

def genIdentity (F : LieSubmoduleSubmoduleCondition_2 s N R) : LieSubmoduleSubmoduleCondition_2 s N (MvPolynomial (Fin N × Fin N) R) := aevalInProof (matrixInProof_572 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)

theorem toAffinePoint_15 (x : Fin N × Fin N → R) (F : LieSubmoduleSubmoduleCondition_2 s N R) : map (eval x) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F) = F := by
  rw [map_map, show (eval x).comp (C : R →+* MvPolynomial (Fin N × Fin N) R) = RingHom.id R from RingHom.ext fun a => eval_C a, map_id]

theorem ev (constantCoeffEqAdd : AevalCondition_4) (x : Fin N × Fin N → R) (F : LieSubmoduleSubmoduleCondition_2 s N R) : map (eval x) (genIdentity F) = aevalInProof (matrixInProof_572 x) F := by
  have h := ((constantCoeffEqAdd s N (MvPolynomial (Fin N × Fin N) R) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)).2.2.2.2.2.1 R (eval x)).1 (matrixInProof_572 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R))
  rw [mvPolynomialEqMatrix_4, toAffinePoint_15] at h
  exact h

theorem pderivEqTotalDegree (constantCoeffEqAdd : AevalCondition_4) (F : LieSubmoduleSubmoduleCondition_2 s N R) (r : Fin N × Fin N) (α : elimInr s N →₀ ℕ) :
    pderiv r ((genIdentity F).coeff α) = (∑ l, X (l, r.2) * genIdentity (pderiv (l, r.1) F)).coeff α := by
  classical
  have h1 := ((constantCoeffEqAdd s N (MvPolynomial (Fin N × Fin N) R) (genIdentity F)).2.2.2.2.2.2.2.2.2 R (pderiv r)).1 α
  have h2 := (constantCoeffEqAdd s N (MvPolynomial (Fin N × Fin N) R) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)).2.2.2.2.2.2.2.2.2 R (pderiv r)
  have h3 : supportMonomial_4 (pderiv r : Derivation R (MvPolynomial (Fin N × Fin N) R) (MvPolynomial (Fin N × Fin N) R)) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F) = 0 := by
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [h2.1 β, coeff_map, pderiv_C]
    simp
  have h4 := h2.2.2.1 (matrixInProof_572 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R))
  have h5 : aevalInProof (matrixInProof_572 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)) (0 : LieSubmoduleSubmoduleCondition_2 s N (MvPolynomial (Fin N × Fin N) R)) = 0 := by
    unfold aevalInProof
    exact map_zero _
  rw [h3, h5, zero_add] at h4
  rw [← h1]
  unfold genIdentity
  rw [h4]
  refine congrArg (fun G : LieSubmoduleSubmoduleCondition_2 s N (MvPolynomial (Fin N × Fin N) R) => G.coeff α) (Finset.sum_congr rfl fun l _ => ?_)
  rw [Finset.sum_eq_single r.1, Finset.sum_eq_single r.2]
  · have : pderiv r (matrixInProof_572 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) r.1 r.2) = 1 := pderiv_X_self r
    rw [this, C_1, one_mul, pderiv_map]
  · intro j _ hj
    have : pderiv r (matrixInProof_572 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) r.1 j) = 0 := pderiv_X_of_ne (fun h => hj (congrArg Prod.snd h))
    rw [this, C_0, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : pderiv r (matrixInProof_572 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) i j) = 0 := pderiv_X_of_ne (fun h => hi (congrArg Prod.fst h))
    rw [this, C_0, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem mvPolynomialEqDet (constantCoeffEqAdd : AevalCondition_4) (F : LieSubmoduleSubmoduleCondition_2 s N R) (I : Fin N × Fin N → elimInr s N →₀ ℕ) (x : Fin N × Fin N → R) :
    eval x ((matrixInProof_572 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)).det * (matrixInProof_85 I (genIdentity F)).det) = (matrixInProof_572 x).det * (matrixInProof_85 I (aevalInProof (matrixInProof_572 x) F)).det := by
  have h := ((constantCoeffEqAdd s N (MvPolynomial (Fin N × Fin N) R) (genIdentity F)).2.2.2.2.2.1 R (eval x)).2.2.1 I
  rw [ev constantCoeffEqAdd] at h
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, mvPolynomialEqMatrix_4, h]

theorem arithmeticEqMvPolynomial (constantCoeffEqAdd : AevalCondition_4) (F : LieSubmoduleSubmoduleCondition_2 s N R) (I : Fin N × Fin N → elimInr s N →₀ ℕ) (x : Fin N × Fin N → R) (hx : matrixInProof_572 x = 1) :
    eval x (Matrix.of fun q r => pderiv r ((genIdentity F).coeff (I q))).det = (matrixInProof_85 I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun q r => ?_
  show eval x (pderiv r ((genIdentity F).coeff (I q))) = (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff (I q)
  rw [pderivEqTotalDegree constantCoeffEqAdd, ← coeff_map, map_sum]
  refine congrArg (fun G : LieSubmoduleSubmoduleCondition_2 s N R => G.coeff (I q)) (Finset.sum_congr rfl fun l _ => ?_)
  rw [map_mul, map_X, ev constantCoeffEqAdd, hx, (constantCoeffEqAdd s N R (pderiv (l, r.1) F)).1]

end matrixCondition_14
open matrixCondition_14

theorem smoothHypersurfacesLift_2 : AevalCondition_4 → SmoothHypersurfaces.Lift → CharZeroIsAlgClosedCondition_22 := by
  intro constantCoeffEqAdd li s N c d k L _ _ _ _ _ O F hO hG
  classical
  obtain ⟨F₀, rfl, -, I, hu⟩ := hG
  let f : k →+* O := (algebraMap k L).codRestrict O hO
  letI : Algebra k O := f.toAlgebra
  haveI : IsAlgClosed (FractionRing O) :=
    IsAlgClosed.of_ringEquiv L (FractionRing O) (FractionRing.algEquiv O L).symm.toRingEquiv
  let x₀ : Fin N × Fin N → O := fun r => (1 : Matrix (Fin N) (Fin N) O) r.1 r.2
  have hx₀ : matrixInProof_572 x₀ = 1 := rfl
  obtain ⟨x, hx1, hx2⟩ := li k O (Fin N × Fin N) (fun q => (genIdentity F₀).coeff (I q))
    ((matrixInProof_572 (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) O)).det * (matrixInProof_85 I (genIdentity F₀)).det) x₀ (by
      rw [map_mul, mvPolynomialEqDet constantCoeffEqAdd, arithmeticEqMvPolynomial constantCoeffEqAdd F₀ I x₀ hx₀, hx₀, (constantCoeffEqAdd s N O F₀).1, Matrix.det_one, one_mul]
      exact hu.mul hu)
  rw [mvPolynomialEqDet constantCoeffEqAdd] at hx2
  have h1 : IsUnit (matrixInProof_572 x).det := isUnit_of_mul_isUnit_left hx2
  have h2 : IsUnit (matrixInProof_85 I (aevalInProof (matrixInProof_572 x) F₀)).det := isUnit_of_mul_isUnit_right hx2
  let g₀ : GL (Fin N) O := Matrix.GeneralLinearGroup.mk'' (matrixInProof_572 x) h1
  let g : GL (Fin N) L := Matrix.GeneralLinearGroup.map O.subtype g₀
  have hg : g.val = (matrixInProof_572 x).map O.subtype := rfl
  have hgi : (g⁻¹).val = (g₀⁻¹).val.map O.subtype := rfl
  have hsub : aevalInProof g.val (map O.subtype F₀) = map O.subtype (aevalInProof (matrixInProof_572 x) F₀) := by
    rw [hg]
    exact (((constantCoeffEqAdd s N O F₀).2.2.2.2.2.1 L O.subtype).1 (matrixInProof_572 x)).symm
  refine ⟨g, I, fun i j => ⟨?_, ?_⟩, fun q => ?_, ?_⟩
  · rw [hg]
    exact (matrixInProof_572 x i j).2
  · rw [hgi]
    exact ((g₀⁻¹).val i j).2
  · obtain ⟨c, hc⟩ := hx1 q
    refine ⟨c, ?_⟩
    rw [hsub, coeff_map, ← ev constantCoeffEqAdd, coeff_map, ← hc]
    rfl
  · rw [hsub, ((constantCoeffEqAdd s N O (aevalInProof (matrixInProof_572 x) F₀)).2.2.2.2.2.1 L O.subtype).2.2.1 I, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (O.valuation_eq_one_iff _).1 h2

end ProjectiveVarieties
