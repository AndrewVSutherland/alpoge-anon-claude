import P.ShafarevichVarieties.GoodReductionOfForms.ArithmeticAction
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces

def matrixInProof_572 {n : ℕ} {A : Type} (x : Fin n × Fin n → A) : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => x (i, j)

def mvPolynomialInProof_891 {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  subst (matrixInProof_572 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)

theorem mvPolynomialEqMatrix_4 {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R) :
    (matrixInProof_572 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).map (eval x) = matrixInProof_572 x := by
  ext i j
  simp [matrixInProof_572]

theorem evalEqF {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R) (F : MvPolynomial (Fin n) R) :
    map (eval x) (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F) = F := by
  rw [map_map]
  have h : (eval x).comp (C : R →+* MvPolynomial (Fin n × Fin n) R) = RingHom.id R := by
    ext a
    simp
  rw [h, map_id]

theorem evalEqMatrix_8 (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R)
    (F : MvPolynomial (Fin n) R) : map (eval x) (mvPolynomialInProof_891 F) = subst (matrixInProof_572 x) F := by
  have h := ((constantCoeffEqAdd n (MvPolynomial (Fin n × Fin n) R)
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)).2.2.2.2.2.1 R (eval x)).1
    (matrixInProof_572 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
  rw [mvPolynomialEqMatrix_4, evalEqF] at h
  exact h

theorem pderivEqMvPolynomial_12 (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (r : Fin n × Fin n) (α : FilterExpCondition_2 n) :
    pderiv r ((mvPolynomialInProof_891 F).coeff α) = (X r.2 * mvPolynomialInProof_891 (pderiv r.1 F)).coeff α := by
  classical
  have h1 := ((constantCoeffEqAdd n (MvPolynomial (Fin n × Fin n) R) (mvPolynomialInProof_891 F)).2.2.2.2.2.2.2.2.2 R (pderiv r)).1 α
  have h2 := (constantCoeffEqAdd n (MvPolynomial (Fin n × Fin n) R)
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)).2.2.2.2.2.2.2.2.2 R (pderiv r)
  have h3 : coeffIdentity_6 (pderiv r : Derivation R (MvPolynomial (Fin n × Fin n) R) (MvPolynomial (Fin n × Fin n) R))
      (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F) = 0 := by
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [h2.1 β, coeff_map, pderiv_C]
    simp
  have h4 := h2.2.2.1 (matrixInProof_572 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
  have h5 : subst (matrixInProof_572 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
      (0 : MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R)) = 0 := by
    unfold subst
    exact map_zero _
  rw [h3, h5, zero_add] at h4
  rw [← h1]
  unfold mvPolynomialInProof_891
  rw [h4]
  congr 1
  rw [Finset.sum_eq_single r.1, Finset.sum_eq_single r.2]
  · have : pderiv r (matrixInProof_572 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) r.1 r.2) = 1 :=
      pderiv_X_self r
    rw [this, C_1, one_mul, pderiv_map]
  · intro j _ hj
    have : pderiv r (matrixInProof_572 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) r.1 j) = 0 :=
      pderiv_X_of_ne (fun h => hj (congrArg Prod.snd h))
    rw [this, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : pderiv r (matrixInProof_572 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) i j) = 0 :=
      pderiv_X_of_ne (fun h => hi (congrArg Prod.fst h))
    rw [this, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mvPolynomialEqMatrix_9 (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (I : Fin n × Fin n → FilterExpCondition_2 n) (x : Fin n × Fin n → R) :
    eval x ((matrixInProof_572 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).det * (trans I (mvPolynomialInProof_891 F)).det) =
      (matrixInProof_572 x).det * (trans I (subst (matrixInProof_572 x) F)).det := by
  have h := ((constantCoeffEqAdd n (MvPolynomial (Fin n × Fin n) R) (mvPolynomialInProof_891 F)).2.2.2.2.2.1 R (eval x)).2.2.1 I
  rw [evalEqMatrix_8 constantCoeffEqAdd] at h
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, mvPolynomialEqMatrix_4, h]

theorem evalEqDet (constantCoeffEqAdd : MvPolynomialIsHomogeneousCondition_3) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (I : Fin n × Fin n → FilterExpCondition_2 n) (x : Fin n × Fin n → R) (hx : matrixInProof_572 x = 1) :
    eval x (Matrix.of fun q r => pderiv r ((mvPolynomialInProof_891 F).coeff (I q))).det = (trans I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun q r => ?_
  show eval x (pderiv r ((mvPolynomialInProof_891 F).coeff (I q))) = (X r.2 * pderiv r.1 F).coeff (I q)
  rw [pderivEqMvPolynomial_12 constantCoeffEqAdd, ← coeff_map, map_mul, map_X, evalEqMatrix_8 constantCoeffEqAdd, hx, (constantCoeffEqAdd n R (pderiv r.1 F)).1]

theorem smoothHypersurfacesLift_2 : MvPolynomialIsHomogeneousCondition_3 → CharZeroMvPolynomialCondition_16 → Lift → CharZeroIsAlgClosedCondition_22 := by
  intro constantCoeffEqAdd tr li n d k L _ _ _ _ _ O F hd hO hF hG
  classical
  obtain ⟨F₀, rfl, hs⟩ := hG
  let f : k →+* O := (algebraMap k L).codRestrict O hO
  letI : Algebra k O := f.toAlgebra
  haveI : IsAlgClosed (FractionRing O) :=
    IsAlgClosed.of_ringEquiv L (FractionRing O) (FractionRing.algEquiv O L).symm.toRingEquiv
  have hF₀ : F₀.IsHomogeneous d := IsHomogeneous.of_map O.subtype_injective hF
  haveI : CharZero (IsLocalRing.ResidueField O) :=
    charZero_of_injective_ringHom ((IsLocalRing.residue O).comp f).injective
  have hb := (constantCoeffEqAdd n O F₀).2.2.2.2.2.1 (IsLocalRing.ResidueField O) (IsLocalRing.residue O)
  obtain ⟨I, hI⟩ := tr n d (IsLocalRing.ResidueField O) (map (IsLocalRing.residue O) F₀) hd
    (hF₀.map _) (hb.2.2.2.2 hs)
  have hu : IsUnit (trans I F₀).det := by
    rw [hb.2.2.1 I, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hI
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hI
  let x₀ : Fin n × Fin n → O := fun r => (1 : Matrix (Fin n) (Fin n) O) r.1 r.2
  have hx₀ : matrixInProof_572 x₀ = 1 := rfl
  obtain ⟨x, hx1, hx2⟩ := li k O (Fin n × Fin n) (fun q => (mvPolynomialInProof_891 F₀).coeff (I q))
    ((matrixInProof_572 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) O)).det * (trans I (mvPolynomialInProof_891 F₀)).det) x₀ (by
      rw [map_mul, mvPolynomialEqMatrix_9 constantCoeffEqAdd, evalEqDet constantCoeffEqAdd F₀ I x₀ hx₀, hx₀, (constantCoeffEqAdd n O F₀).1, Matrix.det_one, one_mul]
      exact hu.mul hu)
  rw [mvPolynomialEqMatrix_9 constantCoeffEqAdd] at hx2
  have h1 : IsUnit (matrixInProof_572 x).det := isUnit_of_mul_isUnit_left hx2
  have h2 : IsUnit (trans I (subst (matrixInProof_572 x) F₀)).det := isUnit_of_mul_isUnit_right hx2
  let g₀ : GL (Fin n) O := Matrix.GeneralLinearGroup.mk'' (matrixInProof_572 x) h1
  let g : GL (Fin n) L := Matrix.GeneralLinearGroup.map O.subtype g₀
  have hg : g.val = (matrixInProof_572 x).map O.subtype := rfl
  have hgi : (g⁻¹).val = (g₀⁻¹).val.map O.subtype := rfl
  have hsub : subst g.val (map O.subtype F₀) = map O.subtype (subst (matrixInProof_572 x) F₀) := by
    rw [hg]
    exact (((constantCoeffEqAdd n O F₀).2.2.2.2.2.1 L O.subtype).1 (matrixInProof_572 x)).symm
  refine ⟨g, I, fun i j => ⟨?_, ?_⟩, fun q => ?_, ?_⟩
  · rw [hg]
    exact (matrixInProof_572 x i j).2
  · rw [hgi]
    exact ((g₀⁻¹).val i j).2
  · obtain ⟨c, hc⟩ := hx1 q
    refine ⟨c, ?_⟩
    rw [hsub, coeff_map, ← evalEqMatrix_8 constantCoeffEqAdd, coeff_map, ← hc]
    rfl
  · rw [hsub, ((constantCoeffEqAdd n O (subst (matrixInProof_572 x) F₀)).2.2.2.2.2.1 L O.subtype).2.2.1 I, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact (O.valuation_eq_one_iff _).1 h2

end SmoothHypersurfaces
