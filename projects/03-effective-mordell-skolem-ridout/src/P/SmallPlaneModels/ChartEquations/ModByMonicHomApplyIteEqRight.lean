module
public import P.SmallPlaneModels.ChartEquations.AevalAevalIdentity

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {R S : Type} [CommRing R] [CommRing S]

private theorem monomialEqSum {ι : Type} (s : Finset ι) (e : ι → ℕ × ℕ) (A : ι → R) (i j : ℕ) :
    ((∑ q ∈ s, monomial (e q).2 (monomial (e q).1 (A q)) : R[X][Y]).coeff j).coeff i =
      ∑ q ∈ s, if e q = (i, j) then A q else 0 := by
  rw [finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_monomial]
  by_cases h2 : (e q).2 = j
  · rw [ite_eq_left h2, coeff_monomial]
    by_cases h1 : (e q).1 = i
    · rw [ite_eq_left h1, ite_eq_left (Prod.ext h1 h2)]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 (by rw [h])]
  · rw [ite_eq_right h2, coeff_zero, ite_eq_right fun h => h2 (by rw [h])]

private def arithmeticInProof_364 {d i j : ℕ} (h : i + j ≤ d) : ArithmeticCarrier_4 d :=
  ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), h⟩

private theorem coeffEqAdd_4 {d : ℕ} (A : ArithmeticCarrier_4 d → R) (i j : ℕ) :
    ((arithmeticGt_3 A).coeff j).coeff i = if h : i + j ≤ d then A (arithmeticInProof_364 h) else 0 := by
  have := monomialEqSum Finset.univ (fun q : ArithmeticCarrier_4 d => (q.1.1.val, q.1.2.val)) A i j
  rw [arithmeticGt_3, this]
  split_ifs with h
  · rw [Finset.sum_eq_single (arithmeticInProof_364 h)]
    · simp [arithmeticInProof_364]
    · intro q _ hq
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact hq (Subtype.ext (Prod.ext (Fin.ext he.1) (Fin.ext he.2)))
    · simp
  · refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right]
    intro he
    simp only [Prod.mk.injEq] at he
    exact h (he.1 ▸ he.2 ▸ q.2)

theorem aIdentity_180 {d : ℕ} (A : ArithmeticCarrier_4 d → R) : coeffInProof_6 d (arithmeticGt_3 A) = A := by
  funext q
  rw [coeffInProof_6, coeffEqAdd_4, dite_eq_left q.2]
  rfl

theorem coeffEqZero_37 {d : ℕ} (A : ArithmeticCarrier_4 d → R) {i j : ℕ} (h : d < i + j) :
    ((arithmeticGt_3 A).coeff j).coeff i = 0 := by
  rw [coeffEqAdd_4, dite_eq_right (by omega)]

theorem arithmeticGtEqU {d : ℕ} {u : R[X][Y]} (hu : ∀ i j : ℕ, (u.coeff j).coeff i ≠ 0 → i + j ≤ d) :
    arithmeticGt_3 (coeffInProof_6 d u) = u := by
  ext j i
  rw [coeffEqAdd_4]
  split_ifs with h
  · rfl
  · by_contra hNeInProof
    exact h (hu i j (Ne.symm hNeInProof))

theorem mapRingHomIdentity_9 (f : R →+* S) {d : ℕ} (A : ArithmeticCarrier_4 d → R) :
    arithmeticGt_3 (fun q => f (A q)) = (arithmeticGt_3 A).map (mapRingHom f) := by
  simp only [arithmeticGt_3, Polynomial.map_sum, Polynomial.map_monomial, coe_mapRingHom]

theorem monomialIdentity_4 {d : ℕ} (A : ArithmeticCarrier_4 d → R) :
    arithmeticGt_3 A = ∑ q : ArithmeticCarrier_4 d, A q • (monomial q.1.2.val (monomial q.1.1.val 1) : R[X][Y]) := by
  simp only [arithmeticGt_3, smul_monomial, smul_eq_mul, mul_one]

theorem mapRingHomIdentity_23 (f : R →+* S) (d : ℕ) (u : R[X][Y]) (q : ArithmeticCarrier_4 d) :
    coeffInProof_6 d (u.map (mapRingHom f)) q = f (coeffInProof_6 d u q) := by
  simp only [coeffInProof_6, coeff_map, coe_mapRingHom]

private theorem degreeLtN_2 {n : ℕ} (A : ArithmeticCarrier_4 n → R) :
    (arithmeticGt_3 fun q => if q.1.2.val < n then A q else 0).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  ext i
  rw [coeffEqAdd_4, coeff_zero]
  split_ifs with h h'
  · exact absurd h' (by simp [arithmeticInProof_364]; omega)
  · rfl
  · rfl

theorem monicInProof_24 {n : ℕ} (A : ArithmeticCarrier_4 n → R) : (arithmeticGt_6 A).Monic := by
  nontriviality R
  refine (monic_X_pow n).add_of_left ?_
  rw [degree_X_pow]
  exact degreeLtN_2 A

theorem natDegreeEqN_2 [Nontrivial R] {n : ℕ} (A : ArithmeticCarrier_4 n → R) :
    (arithmeticGt_6 A).natDegree = n := by
  rw [arithmeticGt_6, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degreeLtN_2 A

theorem coeffEqZero_35 {n : ℕ} (A : ArithmeticCarrier_4 n → R) {i j : ℕ} (h : n < i + j) :
    ((arithmeticGt_6 A).coeff j).coeff i = 0 := by
  rw [arithmeticGt_6, coeff_add, coeff_add, coeffEqZero_37 _ h, add_zero, coeff_X_pow]
  split_ifs with hj
  · rw [coeff_one, ite_eq_right (by omega)]
  · rw [coeff_zero]

theorem mapRingHomIdentity_11 (f : R →+* S) {n : ℕ} (A : ArithmeticCarrier_4 n → R) :
    arithmeticGt_6 (fun q => f (A q)) = (arithmeticGt_6 A).map (mapRingHom f) := by
  rw [arithmeticGt_6, arithmeticGt_6, Polynomial.map_add, Polynomial.map_pow, map_X, ← mapRingHomIdentity_9]
  congr 2
  funext q
  split_ifs <;> simp

theorem gIdentity_31 {n : ℕ} {G : R[X][Y]} (hm : G.coeff n = 1)
    (hG : ∀ i j : ℕ, (G.coeff j).coeff i ≠ 0 → i + j ≤ n) : arithmeticGt_6 (coeffInProof_6 n G) = G := by
  ext j i
  rw [arithmeticGt_6, coeff_add, coeff_add, coeffEqAdd_4, coeff_X_pow]
  by_cases hj : j = n
  · subst hj
    rw [ite_eq_left rfl, hm]
    split_ifs with h h'
    · exact absurd h' (by simp [arithmeticInProof_364])
    all_goals rw [add_zero]
  · rw [ite_eq_right hj, coeff_zero, zero_add]
    split_ifs with h h'
    · rfl
    · exact absurd (by simp only [arithmeticInProof_364]; omega) h'
    · by_contra hNeInProof
      exact h (hG i j (Ne.symm hNeInProof))

theorem CoeffCondition_9.map {α : Type} [DecidableEq α] {d : ℕ} {L : α → ArithmeticCarrier_4 d → R} {v : α → R[X][Y]}
    (h : CoeffCondition_9 L v) (f : R →+* S) : CoeffCondition_9 (fun a q => f (L a q)) fun a => (v a).map (mapRingHom f) := by
  intro a b
  simp only [mapRingHomIdentity_23, ← map_mul, ← map_sum, h a b]
  split_ifs <;> simp

private theorem sumIdentity_582 {α : Type} [Fintype α] {d : ℕ} (c : α → R) (v : α → R[X][Y])
    (q : ArithmeticCarrier_4 d) : coeffInProof_6 d (∑ a, c a • v a) q = ∑ a, c a * coeffInProof_6 d (v a) q := by
  simp only [coeffInProof_6, finsetSum_coeff, coeff_smul, smul_eq_mul]

theorem CoeffCondition_9.aEqZero {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {L : α → ArithmeticCarrier_4 d → R}
    {v : α → R[X][Y]} (h : CoeffCondition_9 L v) {c : α → R} (hc : ∑ a, c a • v a = 0) : c = 0 := by
  funext a
  have key : ∑ q, L a q * coeffInProof_6 d (∑ b, c b • v b) q = c a := by
    simp only [sumIdentity_582, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm (L a _), ← Finset.mul_sum, h a, mul_ite, mul_one, mul_zero]
    simp
  rw [← key, hc]
  simp [coeffInProof_6]

theorem CoeffCondition_9.cEqZero_4 {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} {L : α → ArithmeticCarrier_4 d → R}
    {G : R[X][Y]} (hG : G.Monic) {v : α → R[X][Y]} (h : CoeffCondition_9 L fun a => v a %ₘ G) {c : α → R}
    (hc : G ∣ ∑ a, c a • v a) : c = 0 := by
  refine h.aEqZero ?_
  have hmodImpl : ∀ a, c a • v a %ₘ G = c a • (v a %ₘ G) := fun a => by
    rw [← algebraMap_smul R[X] (c a) (v a), smul_modByMonic, algebraMap_smul]
  rw [← (modByMonic_eq_zero_iff_dvd hG).2 hc, ← modByMonicHom_apply, map_sum]
  simp only [modByMonicHom_apply, hmodImpl]

theorem sumIdentity_307 {n : ℕ} {u : R[X][Y]} (hY : u.natDegree + 2 ≤ n)
    (hX : ∀ j, (u.coeff j).natDegree ≤ n) : ∃ c : Fin (n + 1) × Fin (n - 1) → R, u = ∑ a, c a • arithmeticPolynomial R n a := by
  refine ⟨fun a => (u.coeff a.2.val).coeff a.1.val, ?_⟩
  simp only [arithmeticPolynomial, smul_monomial, smul_eq_mul, mul_one]
  ext j i
  rw [monomialEqSum Finset.univ (fun a : Fin (n + 1) × Fin (n - 1) => (a.1.val, a.2.val))]
  by_cases h : i ≤ n ∧ j < n - 1
  · rw [Finset.sum_eq_single (⟨i, by omega⟩, ⟨j, h.2⟩)]
    · rw [ite_eq_left rfl]
    · intro a _ ha
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact ha (Prod.ext (Fin.ext he.1) (Fin.ext he.2))
    · simp
  · rw [Finset.sum_eq_zero]
    · rcases not_and_or.1 h with hi | hj
      · exact coeff_eq_zero_of_natDegree_lt (by have := hX j; omega)
      · simp [coeff_eq_zero_of_natDegree_lt (show u.natDegree < j by omega)]
    · intro a _
      rw [ite_eq_right]
      intro he
      simp only [Prod.mk.injEq] at he
      exact h ⟨he.1 ▸ by omega, he.2 ▸ a.2.2⟩

end Arithmetic.CurveReduction
