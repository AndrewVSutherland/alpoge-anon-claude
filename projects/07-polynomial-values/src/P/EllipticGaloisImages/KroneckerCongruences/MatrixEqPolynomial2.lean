module
public import P.EllipticGaloisImages.KroneckerCongruences.PeriodPair

@[expose] public section
namespace Corollaries



private theorem matrixIdentity_715 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : ℕ)
    (t : R) : (matrixInProof_259 l t).map f = matrixInProof_259 l (f t) := by
  ext s i
  simp only [matrixInProof_259, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

private theorem matrixIdentity_669 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : ℕ)
    (t : R) (g : Fin l → R) : (matrixInProof_234 l t g).map f = matrixInProof_234 l (f t) (f ∘ g) := by
  change f.mapMatrix (matrixInProof_234 l t g) = _
  simp only [matrixInProof_234, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← matrixIdentity_715 f l t, ← RingHom.mapMatrix_apply, ← map_pow]
  ext s i
  simp [Matrix.smul_apply]

theorem matrixEqPolynomial_2 {R : Type*} [CommRing R] {l : ℕ}
    {Q : Polynomial (MvPolynomial (Option (Fin l)) ℤ)}
    (hQ : (matrixInProof_234 l (MvPolynomial.X none) fun r => MvPolynomial.X (some r)).charpoly =
        Polynomial.X ^ l - Polynomial.C (∑ r : Fin l,
          MvPolynomial.X none ^ (r : ℕ) * MvPolynomial.X (some r) ^ l) +
        (l : Polynomial (MvPolynomial (Option (Fin l)) ℤ)) * Q) (t : R) (g : Fin l → R) :
    (matrixInProof_234 l t g).charpoly =
      Polynomial.X ^ l - Polynomial.C (∑ r : Fin l, t ^ (r : ℕ) * g r ^ l) +
        (l : Polynomial R) *
          Q.map (MvPolynomial.eval₂Hom (Int.castRingHom R) fun i => Option.elim i t g) := by
  set φ := MvPolynomial.eval₂Hom (Int.castRingHom R) fun i : Option (Fin l) => Option.elim i t g
  have hM : (matrixInProof_234 l (MvPolynomial.X none) fun r => MvPolynomial.X (some r)).map φ =
      matrixInProof_234 l t g := by
    rw [matrixIdentity_669]
    congr 1 <;> simp [φ, Function.comp_def]
  rw [← hM, Matrix.charpoly_map, hQ]
  simp only [map_sum, map_mul, map_pow, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_mul, Polynomial.map_natCast, add_left_inj, sub_right_inj]
  rw [← Polynomial.coe_mapRingHom, map_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [φ]

end Corollaries
