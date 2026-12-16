import P.NumberFieldHouses.EffectiveCurveHeights.MapRingHomIrreducible
import P.NumberFieldHouses.EffectiveCurveHeights.MvPolynomialFractionRing
import P.NumberFieldHouses.EffectiveCurveHeights.NumberFieldMvPolynomialCondition
import P.NumberFieldHouses.EffectiveCurveHeights.Factorial

noncomputable section
namespace Arithmetic.IntegralPoints
open NumberField Polynomial

theorem DepTauCardDepData.coeffEqOne_14 {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]} (hG : DepTauCardDepData a N G) : G.coeff N = 1 := by
  have h := hG.monic.leadingCoeff
  rwa [leadingCoeff, hG.deg] at h

namespace SystemLeadCondition
variable {R : Type} [CommRing R]

def natDegreeIdentity (d : ℕ) (c : R[X]) : MvPolynomial (Fin 2) R :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

def evalDistinct_2 (a N : ℕ) (H : R[X][X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ i ∈ Finset.range (N + 1), monomial i (natDegreeIdentity (a * (N - i)) (H.coeff i))

theorem evalDistinctEqCoeff (a N : ℕ) (H : R[X][X]) (i : ℕ) :
    (evalDistinct_2 a N H).coeff i = if i ≤ N then natDegreeIdentity (a * (N - i)) (H.coeff i) else 0 := by
  simp only [evalDistinct_2, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem isHomogeneousCard (d : ℕ) (c : R[X]) : (natDegreeIdentity d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [D.finsuppEqAdd_8]; simp at hj ⊢; omega

theorem coeffIdentity_125 (d : ℕ) (c : R[X]) (m : Fin 2 →₀ ℕ) :
    (natDegreeIdentity d c).coeff m = 0 ∨ (natDegreeIdentity d c).coeff m = c.coeff (m 1) := by
  have h : (natDegreeIdentity d c).coeff m = ∑ j ∈ Finset.range (d + 1),
      if j = m 1 then (if Finsupp.single 0 (d - j) + Finsupp.single 1 j = m then c.coeff j else 0) else 0 := by
    simp only [natDegreeIdentity, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = m 1
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right]
      intro he
      apply hj
      rw [← he]
      simp
  rw [h, Finset.sum_ite_eq']
  split_ifs <;> simp

theorem mvPolynomialEqPow_25 (m : Fin 2 →₀ ℕ) (c : R) :
    MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

theorem aevalEqPow {d : ℕ} {c : R[X]} (hc : c.natDegree ≤ d) :
    MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (natDegreeIdentity d c) = c := by
  have e : MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (natDegreeIdentity d c) =
      ∑ j ∈ Finset.range (d + 1), C (c.coeff j) * X ^ j := by
    simp only [natDegreeIdentity, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mvPolynomialEqPow_25]
    simp
  rw [e]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  simp [C_mul_X_pow_eq_monomial]

theorem evalDistinctCoeff (a N : ℕ) (H : R[X][X]) (i : ℕ) :
    ((evalDistinct_2 a N H).coeff i).IsHomogeneous (a * (N - i)) := by
  rw [evalDistinctEqCoeff]
  split_ifs
  · exact isHomogeneousCard _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem evalDistinctIdentity_19 (a N : ℕ) (H : R[X][X]) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    ((evalDistinct_2 a N H).coeff i).coeff m = 0 ∨ ((evalDistinct_2 a N H).coeff i).coeff m = (H.coeff i).coeff (m 1) := by
  rw [evalDistinctEqCoeff]
  split_ifs
  · exact coeffIdentity_125 _ _ _
  · exact Or.inl (by simp)

theorem evalDistinctLeN (a N : ℕ) (H : R[X][X]) : (evalDistinct_2 a N H).natDegree ≤ N :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [evalDistinctEqCoeff, ite_eq_right (by omega)]

theorem evalDistinctEqH {a N : ℕ} {H : R[X][X]} (hN : H.natDegree ≤ N)
    (hc : ∀ i, (H.coeff i).natDegree ≤ a * (N - i)) : D.mvPolynomialAeval_9 (evalDistinct_2 a N H) = H := by
  refine Polynomial.ext fun i => ?_
  rw [D.mvPolynomialAeval_9, Polynomial.coeff_map, evalDistinctEqCoeff]
  split_ifs with hi
  · exact aevalEqPow (hc i)
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

theorem lamEqAlgebraMap {S : Type} [CommRing S] (f : R →+* S) (d : ℕ) (c : R[X]) :
    MvPolynomial.map f (natDegreeIdentity d c) = natDegreeIdentity d (c.map f) := by
  simp [natDegreeIdentity, map_sum, MvPolynomial.map_monomial, Polynomial.coeff_map]

theorem evalDistinctIdentity_10 {S : Type} [CommRing S] (f : R →+* S) (a N : ℕ) (H : R[X][X]) :
    (evalDistinct_2 a N H).map (MvPolynomial.map f) = evalDistinct_2 a N (H.map (mapRingHom f)) := by
  refine Polynomial.ext fun i => ?_
  rw [Polynomial.coeff_map, evalDistinctEqCoeff, evalDistinctEqCoeff, Polynomial.coeff_map, coe_mapRingHom]
  split_ifs
  · exact lamEqAlgebraMap f _ _
  · exact map_zero _

theorem evalDistinct_9 [Nontrivial R] {a N : ℕ} {G : R[X][X]} (hG : DepTauCardDepData a N G) : D.MvPolynomialMonicMonicWittVectorData a N (evalDistinct_2 a N G) := by
  have h1 : (evalDistinct_2 a N G).coeff N = 1 := by
    rw [evalDistinctEqCoeff, ite_eq_left le_rfl, hG.coeffEqOne_14, Nat.sub_self, Nat.mul_zero]
    simp [natDegreeIdentity]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one N (evalDistinctLeN a N G) h1,
    natDegree_eq_of_le_of_coeff_ne_zero (evalDistinctLeN a N G) (by rw [h1]; exact one_ne_zero),
    fun i _ => evalDistinctCoeff a N G i⟩

theorem mvPolynomialEqCoeff_19 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) (j : ℕ) :
    (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] P).coeff j =
      P.coeff (Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, finsetSum_coeff]
  simp only [mvPolynomialEqPow_25, coeff_C_mul_X_pow]
  have h1 : (Finsupp.single 0 (n - j) + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = j := by simp
  rw [Finset.sum_eq_single (Finsupp.single 0 (n - j) + Finsupp.single 1 j)]
  · rw [h1, ite_eq_left rfl]
  · intro m hm hNeInProof
    rw [ite_eq_right]
    intro hj
    apply hNeInProof
    have hsum := hP (MvPolynomial.mem_support_iff.mp hm)
    rw [Arithmetic.D.finsuppEqAdd_6] at hsum
    ext k
    fin_cases k <;> simp <;> omega
  · intro hm
    rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

end SystemLeadCondition

theorem DepTauCardDepData.map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (f : R →+* S) {a N : ℕ} {G : R[X][X]}
    (hG : DepTauCardDepData a N G) : DepTauCardDepData a N (G.map (mapRingHom f)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  wt i := by rw [Polynomial.coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (hG.wt i)

theorem Bd.valueNonneg_3 {F : Type} [Field F] [NumberField F] {K : (NumberField.RingOfIntegers F)[X][X]} {Λ : ℝ}
    (hK : Bd K Λ) : 0 ≤ Λ := by
  have h := hK 0 0
  unfold modularFormCard.varLocalHeight at h
  exact (Real.log_nonneg (le_max_left _ _)).trans h

theorem Bd.evalDistinct_2 {F : Type} [Field F] [NumberField F] {K : (NumberField.RingOfIntegers F)[X][X]} {Λ : ℝ}
    (hK : Bd K Λ) (a N : ℕ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((SystemLeadCondition.evalDistinct_2 a N K).coeff i).coeff m : NumberField.RingOfIntegers F) : F))) ≤ Λ := by
  rcases SystemLeadCondition.evalDistinctIdentity_19 a N K i m with h | h
  · rw [h, Arithmetic.D.houseEqZero_2]
    simpa using hK.valueNonneg_3
  · rw [h]
    exact hK i (m 1)

end Arithmetic.IntegralPoints

