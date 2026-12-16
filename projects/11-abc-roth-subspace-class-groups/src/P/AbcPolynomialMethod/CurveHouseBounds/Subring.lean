import P.AbcPolynomialMethod.CurveHouseBounds.MvPolynomialAeval

noncomputable section

namespace ExplicitBounds.CurvesImpl

open Polynomial ArithmeticProofFramework Arithmetic Arithmetic.D

section
variable {K : Type} [Field K]

def subringInProof_72 (m j : K) : subringInProof_4 K →ₐ[K] subringInProof_4 K :=
  MvPolynomial.aeval ![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1]

def subringInProof_265 (m j : K) : subringInProof_4 K →ₐ[K] subringInProof_4 K :=
  MvPolynomial.aeval
    ![MvPolynomial.C m⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C j * MvPolynomial.X 1),
      MvPolynomial.C m⁻¹ * MvPolynomial.X 1]

@[simp] theorem subringEqMvPolynomial_4 (m j : K) :
    subringInProof_72 m j (MvPolynomial.X 0) =
      MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) := by
  simp [subringInProof_72]

@[simp] theorem subringEqMvPolynomial_2 (m j : K) :
    subringInProof_72 m j (MvPolynomial.X 1) = MvPolynomial.C m * MvPolynomial.X 1 := by
  simp [subringInProof_72]

@[simp] theorem subringEqMvPolynomial_3 (m j c : K) :
    subringInProof_72 m j (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [subringInProof_72]

def subringInProof_305 {m : K} (hm : m ≠ 0) (j : K) : subringInProof_4 K ≃ₐ[K] subringInProof_4 K :=
  AlgEquiv.ofAlgHom (subringInProof_72 m j) (subringInProof_265 m j)
    (by
      have h : MvPolynomial.C m * MvPolynomial.C m⁻¹ = (1 : subringInProof_4 K) := by
        rw [← map_mul, mul_inv_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [subringInProof_265, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_add, subringEqMvPolynomial_3,
          subringEqMvPolynomial_4, subringEqMvPolynomial_2]
        linear_combination (MvPolynomial.X 0 : subringInProof_4 K) * h
      · simp only [subringInProof_265, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, subringEqMvPolynomial_3,
          subringEqMvPolynomial_2]
        linear_combination (MvPolynomial.X 1 : subringInProof_4 K) * h)
    (by
      have h : MvPolynomial.C m⁻¹ * MvPolynomial.C m = (1 : subringInProof_4 K) := by
        rw [← map_mul, inv_mul_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.zero_eta, subringEqMvPolynomial_4,
          AlgHom.coe_id, id_eq]
        simp only [subringInProof_265, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (MvPolynomial.X 0 : subringInProof_4 K) * h
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.mk_one, subringEqMvPolynomial_2,
          AlgHom.coe_id, id_eq]
        simp only [subringInProof_265, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (MvPolynomial.X 1 : subringInProof_4 K) * h)

private theorem subringIdentity_29 {m : K} (hm : m ≠ 0) (j : K) (p : subringInProof_4 K) :
    subringInProof_305 hm j p = subringInProof_72 m j p := rfl

private theorem subringMvPolynomial_7 (m j : K) (i : Fin 2) :
    (subringInProof_72 m j (MvPolynomial.X i)).IsHomogeneous 1 := by
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : subringInProof_4 K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, subringEqMvPolynomial_4, subringEqMvPolynomial_2]
  · exact ((hX 0).sub ((hX 1).C_mul j)).C_mul m
  · exact (hX 1).C_mul m

private theorem subringIsHomogeneous_3 (m j : K) {p : subringInProof_4 K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (subringInProof_72 m j p).IsHomogeneous n := by
  have h := hp.aeval _ fun i => by simpa [subringInProof_72] using subringMvPolynomial_7 m j i
  rwa [one_mul] at h

private theorem subringLeTotalDegree (m j : K) (p : subringInProof_4 K) :
    (subringInProof_72 m j p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← p.sum_homogeneousComponent, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (subringIsHomogeneous_3 m j
    (MvPolynomial.homogeneousComponent_isHomogeneous i p)).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem mvPolynomialEqSubring {L : Type} [Field L] (φ : K →+* L) (m j : K) :
    (MvPolynomial.map φ).comp (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K) =
      (subringInProof_72 (φ m) (φ j) : subringInProof_4 L →+* subringInProof_4 L).comp (MvPolynomial.map φ) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

private theorem mvPolynomialIdentity_283 (m j : K) (p : subringInProof_4 K) :
    MvPolynomial.pderiv 0 (subringInProof_72 m j p) =
        MvPolynomial.C m * subringInProof_72 m j (MvPolynomial.pderiv 0 p) ∧
      MvPolynomial.pderiv 1 (subringInProof_72 m j p) =
        MvPolynomial.C m * subringInProof_72 m j (MvPolynomial.pderiv 1 p) -
          MvPolynomial.C (m * j) * subringInProof_72 m j (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ring
  | mul_X p i ih =>
    fin_cases i <;>
    · simp [Derivation.leibniz, ih.1, ih.2]
      constructor <;> ring

private theorem subringEqMvPolynomial_7 (G : (subringInProof_4 K)[X]) (α β m j : K) (lam : subringInProof_4 K) :
    mvPolynomialLam (G.map (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K)) (m * (α + j * β)) (m * β)
             (MvPolynomial.C (m ^ 2) * subringInProof_72 m j lam) =
      C (MvPolynomial.C (m ^ 2)) * (mvPolynomialLam G α β lam).map (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K) := by
  ext1 n
  simp only [mvPolynomialLam, coeff_add, coeff_C_mul, coeffEqMvPolynomial_2, coeff_map, coeff_derivative, RingHom.coe_coe,
    (mvPolynomialIdentity_283 m j _).1, (mvPolynomialIdentity_283 m j _).2]
  simp only [map_mul, map_add, map_pow, subringEqMvPolynomial_3, map_natCast, map_one]
  ring

private theorem normIff_13 {R : Type} [CommRing R] {G H : R[X]} {u : R} (hu : IsUnit u)
    (h : R) :
    h ∣ Algebra.norm R (AdjoinRoot.mk G (C u * H)) ↔ h ∣ Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]
  exact ((hu.map (AdjoinRoot.of G)).map (Algebra.norm R)).dvd_mul_left

theorem mvPolynomialIdentity_58 (m j : K) (x z : K) (p : subringInProof_4 K) :
    MvPolynomial.eval ![x, z] (subringInProof_72 m j p) =
      MvPolynomial.eval ![m * (x - j * z), m * z] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem finrankBoundEqSubring {G : (subringInProof_4 K)[X]} (hG : G.Monic) (m j : K) :
    finrankBound (G.map (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K))
            (derivative (G.map (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K))) =
      subringInProof_72 m j (finrankBound G (derivative G)) := by
  rw [derivative_map, finrankBound, finrankBound]
  exact (ExplicitBounds.normIdentity_4 (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K) hG (derivative G)).symm

theorem dataSubring {a N : ℕ} {G : (subringInProof_4 K)[X]} {α β : K} {lam : subringInProof_4 K}
    (hD : DataImpl a N G α β lam) {m : K} (hm : m ≠ 0) (j : K) :
    DataImpl a N (G.map (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K)) (m * (α + j * β)) (m * β)
      (MvPolynomial.C (m ^ 2) * subringInProof_72 m j lam) where
  a1 := hD.a1
  N2 := hD.N2
  form := ⟨hD.form.monic.map _, by rw [hD.form.monic.natDegree_map, hD.form.deg], fun i hi => by
    rw [coeff_map]
    exact subringIsHomogeneous_3 m j (hD.form.hom i hi)⟩
  hlam := (subringIsHomogeneous_3 m j hD.hlam).C_mul _
  vanishingIdealEqIdeal := by
    let ι := algebraMap K (AlgebraicClosure K)
    rw [Polynomial.map_map, mvPolynomialEqSubring, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv
      (subringInProof_305 ((map_ne_zero ι).2 hm) (ι j)).toRingEquiv).toMulEquiv).2 hD.vanishingIdealEqIdeal
  R := by
    intro h h1 h2
    let e := subringInProof_305 hm j
    have hu : IsUnit (MvPolynomial.C (m ^ 2) : subringInProof_4 K) := (pow_ne_zero 2 hm).isUnit.map _
    rw [finrankBoundEqSubring hD.form.monic] at h1
    rw [subringEqMvPolynomial_7, finrankBound, normIff_13 hu,
      ← ExplicitBounds.normIdentity_4 (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K) hD.form.monic] at h2
    have k1Impl : e.symm h ∣ finrankBound G (derivative G) := by
      have := map_dvd e.symm h1
      rwa [← subringIdentity_29 hm j, AlgEquiv.symm_apply_apply] at this
    have k2Impl : e.symm h ∣ finrankBound G (mvPolynomialLam G α β lam) := by
      have := map_dvd e.symm h2
      rwa [RingHom.coe_coe, ← subringIdentity_29 hm j, AlgEquiv.symm_apply_apply] at this
    have hdegImpl : h.totalDegree ≤ (e.symm h).totalDegree := by
      simpa [e, ← subringIdentity_29 hm j] using subringLeTotalDegree m j (e.symm h)
    have := hD.R _ k1Impl k2Impl
    omega

theorem subringEqEval {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) (m j s t : K)
    (hjtImpl : 1 + j * t ≠ 0) :
    (G.map (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K)).eval₂ (MvPolynomial.eval ![1, t / (1 + j * t)])
        ((m / (1 + j * t)) ^ a * s) =
      (m / (1 + j * t)) ^ (a * N) * G.eval₂ (MvPolynomial.eval ![1, t]) s := by
  have hf : (MvPolynomial.eval ![1, t / (1 + j * t)]).comp (subringInProof_72 m j : subringInProof_4 K →+* subringInProof_4 K) =
      MvPolynomial.eval ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, mvPolynomialIdentity_58]
    congr 2
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
  rw [eval₂_map, hf, evalIdentity_107 hG]

end

end ExplicitBounds.CurvesImpl
