import P.SmallPlaneModels.PlaneModelReduction.PolynomialNatDegree

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic.D

private def mvPolynomialInProof_327 {R : Type*} [CommRing R] : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private theorem mvPolynomialEqG {R : Type*} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    mvPolynomialInProof_327 (polynomialInProof_6 G) = G := by
  have h : mvPolynomialInProof_327.comp (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X]))
      ![C X, X]) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [mvPolynomialInProof_327]
    · intro j
      fin_cases j <;> simp [mvPolynomialInProof_327]
  exact RingHom.congr_fun h G

variable {K : Type} [Field K] [NumberField K]

theorem natDegreePos_2 {G : MvPolynomial (Fin 2) K} {i : K →+* AlgebraicNumbers}
    (hG : HasLargeHeight (MvPolynomial.map i G)) :
    0 < (polynomialInProof_6 G).natDegree := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  by_contra h0
  have hc : polynomialInProof_6 G = C ((polynomialInProof_6 G).coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  set a := (polynomialInProof_6 G).coeff 0
  have hPolynomialEqZero_2 : G = eval₂ MvPolynomial.C (MvPolynomial.X 0) a := by
    rw [← mvPolynomialEqG G, hc]
    simp [mvPolynomialInProof_327]
  have key : ((MvPolynomial.aeval ![x, y] : MvPolynomial (Fin 2) AlgebraicNumbers →ₐ[AlgebraicNumbers] Ω) :
      MvPolynomial (Fin 2) AlgebraicNumbers →+* Ω).comp
      ((MvPolynomial.map i).comp (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))) =
      ((aeval x : AlgebraicNumbers[X] →ₐ[AlgebraicNumbers] Ω) : AlgebraicNumbers[X] →+* Ω).comp (mapRingHom i) := by
    apply Polynomial.ringHom_ext <;> simp
  have ha : aeval x (a.map i) = 0 := by
    have := RingHom.congr_fun key a
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom, RingHom.coe_coe] at this
    rw [← this, ← hPolynomialEqZero_2]
    exact hxy
  have hmapImpl : a.map i = 0 := by
    by_contra hNeInProof
    exact hx ⟨_, hNeInProof, ha⟩
  have ha0 : a = 0 := (Polynomial.map_eq_zero_iff i.injective).mp hmapImpl
  apply hirr.ne_zero
  rw [hPolynomialEqZero_2, ha0]
  simp

theorem evalRingHomNeZero {G : MvPolynomial (Fin 2) K} {i : K →+* AlgebraicNumbers}
    (hG : HasLargeHeight (MvPolynomial.map i G))
    (x₀ : K) : (polynomialInProof_6 G).map (evalRingHom x₀) ≠ 0 := by
  obtain ⟨hirr, Ω, _, _, x, y, g, hx, -, hxy, -, -⟩ := hG
  intro h0
  have hdvd : (C (X - C x₀) : K[X][X]) ∣ polynomialInProof_6 G := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro j
    rw [Polynomial.dvd_iff_isRoot]
    have := congrArg (fun p => p.coeff j) h0
    simpa [Polynomial.coeff_map] using this
  have argumentInProof_7 : (MvPolynomial.X 0 - MvPolynomial.C x₀ : MvPolynomial (Fin 2) K) ∣ G := by
    have := map_dvd mvPolynomialInProof_327 hdvd
    rw [mvPolynomialEqG] at this
    simpa [mvPolynomialInProof_327] using this
  obtain ⟨q, hq⟩ := map_dvd (MvPolynomial.map i) argumentInProof_7
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · have := hu.map (MvPolynomial.eval (fun _ => i x₀))
    simp at this
  · have hNeInProof : MvPolynomial.aeval ![x, y] q ≠ 0 := (hu.map (MvPolynomial.aeval ![x, y])).ne_zero
    have h2 := congrArg (MvPolynomial.aeval ![x, y]) hq
    rw [hxy, map_mul] at h2
    have hsub : x - algebraMap AlgebraicNumbers Ω (i x₀) = 0 := by
      simpa [hNeInProof] using h2.symm
    exact hx (by rw [sub_eq_zero.mp hsub]; exact isAlgebraic_algebraMap _)

end ExplicitBounds.PlaneModelReduction
