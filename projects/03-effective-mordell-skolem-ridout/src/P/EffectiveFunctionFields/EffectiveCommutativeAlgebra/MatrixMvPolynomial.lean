module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.BoundedDegreeRename
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.MvPolynomialEqPderiv
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.SmoothAdjoin
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm Fintype Matrix
open scoped Nat

namespace KerSquareLiftMkPderivTheory

def matrixMvPolynomial_18 {R κ σ μ ν : Type} [CommRing R] [DecidableEq μ] (F : μ → MvPolynomial σ R)
    (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R) :
    Matrix μ ((κ × μ) ⊕ (μ × μ × μ) ⊕ (μ × ν)) (MvPolynomial σ R) :=
  Matrix.of fun j x => match x with
    | .inl (t, k) => D t j * F k
    | .inr (.inl (j', l, k)) => if j' = j then F l * F k else 0
    | .inr (.inr (j', i)) => if j' = j then H i else 0

variable {R S κ σ μ ν : Type} [CommRing R] [CommRing S] [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq μ]

theorem inlIdentity_116 (F : μ → MvPolynomial σ R) (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R)
    (x : (κ × μ) ⊕ (μ × μ × μ) ⊕ (μ × ν) → MvPolynomial σ R) (j : μ) :
    (matrixMvPolynomial_18 F H D *ᵥ x) j = ∑ t, D t j * ∑ k, x (.inl (t, k)) * F k +
      ∑ l, ∑ k, x (.inr (.inl (j, l, k))) * (F l * F k) + ∑ i, x (.inr (.inr (j, i))) * H i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, matrixMvPolynomial_18,
    Matrix.of_apply]
  rw [add_assoc]
  congr 1
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
  · congr 1
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by simp only [↓reduceIte]; ring
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      exact Finset.sum_congr rfl fun i _ => by simp only [↓reduceIte]; ring

omit [Fintype κ] [Fintype μ] [Fintype ν] in
theorem applyIteGt (f : MvPolynomial σ R →+* MvPolynomial σ S) (F : μ → MvPolynomial σ R)
    (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R) :
    (matrixMvPolynomial_18 F H D).map f = matrixMvPolynomial_18 (fun j => f (F j)) (fun i => f (H i)) fun t j => f (D t j) := by
  ext j x
  rcases x with ⟨t, k⟩ | ⟨j', l, k⟩ | ⟨j', i⟩ <;> simp [matrixMvPolynomial_18, apply_ite f]

end KerSquareLiftMkPderivTheory

open KerSquareLiftMkPderivTheory in
theorem hGGValuationCondition : LiftCondition_126 := by
  intro G G' hGG' hlinImpl hrel E g ι κ _ _ w z hw hz hs N hN hdvd
  classical
  have filterInProof_55 : ValuationCondition G := hGG'.1
  have hUnivIdentity_2 : MatrixMvPolynomialCondition_5 G := hlinImpl.2.2.1
  obtain ⟨h, hh, hPowMemIdeal⟩ := hrel E g ι w hw
  have hvImpl : E.FamImpl (2 * g) (Sum.elim z w) := by
    refine ⟨by have := hw.1; omega, by rw [Fintype.card_sum]; have := hw.2.1; have := hz.2.1; omega, ?_⟩
    rintro (t | i)
    · obtain ⟨P, hP0, hPb, hPz⟩ := hz.2.2 t
      exact ⟨P, hP0, boundedDegree (by omega) hPb, hPz⟩
    · obtain ⟨P, hP0, hPb, hPz⟩ := hw.2.2 i
      exact ⟨P, hP0, boundedDegree (by omega) hPb, hPz⟩
  obtain ⟨F, hF, hElimMembership_2⟩ := hrel E (2 * g) (κ ⊕ ι) (Sum.elim z w) hvImpl
  obtain ⟨e, c, d, hq⟩ := mvPolynomialEqPderiv_3 w z F h (G (2 * g))! (G g)! (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _) (fun j => (hF j).1) hElimMembership_2 hPowMemIdeal hs
  have h2g : 2 * g ≤ G^[1] g := by
    have := filterInProof_55.add_memInProof (i := 0) (b := g) (x := g) (y := g) le_rfl le_rfl
    simpa [two_mul] using this
  have hm2Impl : G (2 * g) ≤ G^[2] g := filterInProof_55.powBoundInProof_4 h2g
  have hgm : 2 * g < G (2 * g) := filterInProof_55.valuationStrictBound_2 _
  have hMulIdentity_495 : G g ≤ G (2 * g) := filterInProof_55.1 (by omega)
  have hNeInProof_9 : 3 ≤ G^[2] g := le_trans (by norm_num) (filterInProof_55.powBoundInProof_7 g)
  have hPowEqLeTrans_39 : 5 ≤ G^[3] g := filterInProof_55.up (le_trans (by norm_num) (filterInProof_55.powBoundInProof_7 g)) (by norm_num)
  have hMBound : G (2 * g) ^ 3 ≤ G^[3] g := filterInProof_55.derivIdealSheafIterate_pow_le hm2Impl hNeInProof_9
  have hsize : 5 * G (2 * g) ^ 3 ≤ G^[4] g := filterInProof_55.mulLeMax hPowEqLeTrans_39 hMBound
  have mvPolynomialInProof_45 : G (5 * G (2 * g) ^ 3) ≤ G^[5] g := filterInProof_55.powBoundInProof_4 hsize
  have hmpos : 1 ≤ G (2 * g) := by omega
  have hmM : G (2 * g) ≤ G (2 * g) ^ 3 := Nat.le_self_pow (by norm_num) (G (2 * g))
  have hmm : G (2 * g) * G (2 * g) ≤ G (2 * g) ^ 3 := by rw [pow_three]; exact Nat.le_mul_of_pos_left _ hmpos
  have hLogIdentity_57 : G (2 * g) ≤ 5 * G (2 * g) ^ 3 := by omega
  have hκ : card κ ≤ g := hz.2.1
  have hι : card ι ≤ g := hw.2.1
  let H : Fin (G g) → MvPolynomial (κ ⊕ ι) ℤ := fun i => rename Sum.inr (h i)
  let A := matrixMvPolynomial_18 F H fun t j => pderiv (Sum.inl t) (F j)
  have finsuppSingle_53 : MatrixDerivationCondition (5 * G (2 * g) ^ 3) A := by
    refine ⟨?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have h1 : card κ * G (2 * g) ≤ G (2 * g) * G (2 * g) := Nat.mul_le_mul_right _ (by omega)
      have h2 : G (2 * g) * G g ≤ G (2 * g) * G (2 * g) := Nat.mul_le_mul_left _ hMulIdentity_495
      have h3 : G (2 * g) * G (2 * g) * G (2 * g) = G (2 * g) ^ 3 := by ring
      linarith
    · rintro j (⟨t, k⟩ | ⟨j', l, k⟩ | ⟨j', i⟩)
      · have hA : A j (.inl (t, k)) = pderiv (Sum.inl t) (F j) * F k := rfl
        rw [hA]
        exact boundedDegree (by omega) (boundedDegree_3 (boundedDegreeMvPolynomial_5 (hF j).2 (Sum.inl t)) (hF k).2)
      · have hA : A j (.inr (.inl (j', l, k))) = if j' = j then F l * F k else 0 := rfl
        rw [hA]
        split_ifs
        · exact boundedDegree (g := G (2 * g) + G (2 * g)) (by omega) (boundedDegree_3 (hF l).2 (hF k).2)
        · exact boundedDegreeMvPolynomial_3 _
      · have hA : A j (.inr (.inr (j', i))) = if j' = j then H i else 0 := rfl
        rw [hA]
        split_ifs
        · exact boundedDegree (g := G g) (by omega) (boundedDegreeRename _ (hh i).2)
        · exact boundedDegreeMvPolynomial_3 _
  have hb : ∀ j, Bounded (5 * G (2 * g) ^ 3) (F j) := fun j => boundedDegree hLogIdentity_57 (hF j).2
  have hex : ∃ x, A.map (mvPolynomialInProof_39 ℚ) *ᵥ x = mvPolynomialInProof_39 ℚ ∘ F := by
    refine ⟨fun x => match x with
      | .inl (t, k) => e t k
      | .inr (.inl (j, l, k)) => c j l k
      | .inr (.inr (j, i)) => d j i, ?_⟩
    funext j
    rw [applyIteGt, inlIdentity_116, Function.comp_apply, hq j]
    simp only [H, pderiv_map]
  obtain ⟨N₀, x, hMulPosIdentity_2, hLeOfDvdIdentity_2, -, hx⟩ := hUnivIdentity_2 (5 * G (2 * g) ^ 3) (κ ⊕ ι) (Fin (G (2 * g))) _ A F finsuppSingle_53 hb hex
  have hN₀ : N₀ ∣ N :=
    (Nat.dvd_factorial hMulPosIdentity_2 ((hLeOfDvdIdentity_2.trans mvPolynomialInProof_45).trans (hGG'.le le_rfl (by norm_num)))).trans hdvd
  have hn₁ : (G (2 * g))! ∣ N :=
    (Nat.factorial_dvd_factorial (hGG'.le hm2Impl (by norm_num))).trans hdvd
  refine smoothAdjoin w z F h N (G (2 * g))! N₀ hN hn₁ hN₀ (fun j => (hF j).1) hElimMembership_2 (fun i => (hh i).1)
    (fun t k => x (.inl (t, k))) (fun j l k => x (.inr (.inl (j, l, k)))) (fun j i => x (.inr (.inr (j, i)))) ?_
  intro j
  have := congrFun hx j
  rw [inlIdentity_116, Pi.smul_apply] at this
  exact this.symm

end Arithmetic.EffectiveAlgebra
