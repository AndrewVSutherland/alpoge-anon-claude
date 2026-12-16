import P.NumberFieldHouses.HomogeneousProjections.IsAlgClosedPrimeCondition

noncomputable section
namespace Arithmetic.D
open Polynomial

variable {K : Type} [Field K]

private theorem natDegreeLeB_2 {ι : Type*} (s : Finset ι) (f : ι → K[X]) (b : ℤ)
    (h : ∀ x ∈ s, f x ≠ 0 → ((f x).natDegree : ℤ) ≤ b) :
    ∑ x ∈ s, f x ≠ 0 → ((∑ x ∈ s, f x).natDegree : ℤ) ≤ b := by
  refine Finset.sum_induction f (fun p : K[X] => p ≠ 0 → (p.natDegree : ℤ) ≤ b) ?_ ?_ h
  · intro p q hp hq hpq
    by_cases h1 : p = 0
    · rw [h1, zero_add] at hpq ⊢
      exact hq hpq
    by_cases h2 : q = 0
    · rw [h2, add_zero] at hpq ⊢
      exact hp hpq
    have e1 := hp h1
    have e2 := hq h2
    rcases le_max_iff.mp (natDegree_add_le p q) with h3 | h3
    · have h4 : ((p + q).natDegree : ℤ) ≤ p.natDegree := by exact_mod_cast h3
      linarith
    · have h4 : ((p + q).natDegree : ℤ) ≤ q.natDegree := by exact_mod_cast h3
      linarith
  · intro h0
    exact absurd rfl h0

private theorem valueEqZero_103 {a : ℕ} {b : ℤ} : submoduleInProof_3 a b (0 : K[X][X]) := by
  intro i hi
  simp at hi

private theorem depInProof_22 {a : ℕ} {b : ℤ} {u v : K[X][X]} (hu : submoduleInProof_3 a b u) (hvImpl : submoduleInProof_3 a b v) :
    submoduleInProof_3 a b (u + v) := by
  intro i hi
  rw [coeff_add] at hi ⊢
  by_cases h1 : u.coeff i = 0
  · rw [h1, zero_add] at hi ⊢
    exact hvImpl i hi
  by_cases h2 : v.coeff i = 0
  · rw [h2, add_zero] at hi ⊢
    exact hu i hi
  have e1 := hu i h1
  have e2 := hvImpl i h2
  rcases le_max_iff.mp (natDegree_add_le (u.coeff i) (v.coeff i)) with h3 | h3
  · have h4 : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (u.coeff i).natDegree := by
      exact_mod_cast h3
    linarith
  · have h4 : ((u.coeff i + v.coeff i).natDegree : ℤ) ≤ (v.coeff i).natDegree := by
      exact_mod_cast h3
    linarith

private theorem submoduleInProof_655 {a : ℕ} {b : ℤ} {u : K[X][X]} (hu : submoduleInProof_3 a b u) : submoduleInProof_3 a b (-u) := by
  intro i hi
  rw [coeff_neg] at hi ⊢
  rw [natDegree_neg]
  exact hu i (neg_ne_zero.mp hi)

private theorem submoduleInProof_648 {a : ℕ} {b : ℤ} {u v : K[X][X]} (hu : submoduleInProof_3 a b u) (hvImpl : submoduleInProof_3 a b v) :
    submoduleInProof_3 a b (u - v) := by
  rw [sub_eq_add_neg]
  exact depInProof_22 hu (submoduleInProof_655 hvImpl)

private theorem submoduleInProof_586 {a : ℕ} {b : ℤ} (s : ℤˣ) {u : K[X][X]} (hu : submoduleInProof_3 a b u) :
    submoduleInProof_3 a b (s • u) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hu
  · simpa using submoduleInProof_655 hu

private theorem submoduleInProof_176 {a : ℕ} {n m : ℤ} {u v : K[X][X]} (hu : submoduleInProof_3 a n u) (hvImpl : submoduleInProof_3 a m v) :
    submoduleInProof_3 a (n + m) (u * v) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  have key := natDegreeLeB_2 (Finset.HasAntidiagonal.antidiagonal k)
    (fun x => u.coeff x.1 * v.coeff x.2) (n + m - a * k) (by
      rintro ⟨i, j⟩ hx hNeInProof
      have hij : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h1 : u.coeff i ≠ 0 := left_ne_zero_of_mul hNeInProof
      have h2 : v.coeff j ≠ 0 := right_ne_zero_of_mul hNeInProof
      have e1 := hu i h1
      have e2 := hvImpl j h2
      have e3Impl : ((u.coeff i * v.coeff j).natDegree : ℤ) ≤
          (u.coeff i).natDegree + (v.coeff j).natDegree := by
        exact_mod_cast natDegree_mul_le
      subst hij
      push_cast
      linarith) hk
  linarith

private theorem inlIdentity_9 {a : ℕ} {b : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (h : ∀ i ∈ s, submoduleInProof_3 a b (f i)) : submoduleInProof_3 a b (∑ i ∈ s, f i) :=
  Finset.sum_induction f (submoduleInProof_3 a b) (fun _ _ => depInProof_22) valueEqZero_103 h

private theorem submoduleInProof_664 {a : ℕ} {b : ℤ} {c : K[X]} {k : ℕ}
    (h : c ≠ 0 → (c.natDegree : ℤ) + a * k ≤ b) : submoduleInProof_3 a b (C c * X ^ k) := by
  intro i hi
  rw [coeff_C_mul_X_pow] at hi ⊢
  split_ifs at hi ⊢ with h0
  · subst h0
    exact h hi
  · exact absurd rfl hi

private theorem submoduleNatDegree {a : ℕ} {b : ℤ} {c : K[X]} (h : c ≠ 0 → (c.natDegree : ℤ) ≤ b) :
    submoduleInProof_3 a b (C c) := by
  have e : (C c : K[X][X]) = C c * X ^ 0 := by simp
  rw [e]
  exact submoduleInProof_664 fun hc => by simpa using h hc

private theorem submoduleMembership_15 {a : ℕ} {ι : Type*} (s : Finset ι) (b : ι → ℤ) (f : ι → K[X][X])
    (h : ∀ i ∈ s, submoduleInProof_3 a (b i) (f i)) : submoduleInProof_3 a (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (submoduleNatDegree (a := a) (b := 0) (c := (1 : K[X])) fun _ => by simp)
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact submoduleInProof_176 (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem natDegreeSubmodule_2 {a N : ℕ} {G : K[X][X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : submoduleInProof_3 a (a * N : ℤ) G) :
    ∀ (k : ℕ) (n : ℤ) (u : K[X][X]), u.natDegree = k → submoduleInProof_3 a n u → submoduleInProof_3 a n (u %ₘ G) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · rwa [(modByMonic_eq_self_iff hG).2 hb]
  rw [not_lt] at hb
  have hG0Impl : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact hG0Impl hb
  have integerInProof_15 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have hlc : u.coeff k ≠ 0 := by
    rw [← hk]
    exact leadingCoeff_ne_zero.mpr hu0
  set w : K[X][X] := C (u.coeff k) * X ^ (k - N) with starInProof_8
  have hWBound : submoduleInProof_3 a (n - a * N) w := by
    refine submoduleInProof_664 fun _ => ?_
    have g := hu k hlc
    rw [Nat.cast_sub integerInProof_15]
    linarith
  have hwG : submoduleInProof_3 a n (w * G) := by
    have := submoduleInProof_176 hWBound hw
    rwa [sub_add_cancel] at this
  have hmodImpl : u %ₘ G = (u - w * G) %ₘ G := by
    conv_lhs => rw [← sub_add_cancel u (w * G)]
    rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd hG).2 (dvd_mul_left G w), add_zero]
  rw [hmodImpl]
  by_cases hu' : u - w * G = 0
  · rw [hu', zero_modByMonic]
    exact valueEqZero_103
  have hdegImpl : (w * G).degree = u.degree := by
    rw [hG.degree_mul, starInProof_8, degree_C_mul_X_pow _ hlc, degree_eq_natDegree hG0Impl,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel integerInProof_15]
  have hlead : u.leadingCoeff = (w * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, starInProof_8, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - w * G).degree < u.degree := degree_sub_lt hdegImpl.symm hu0 hlead
  have hnatImpl : (u - w * G).natDegree < k := hk ▸ natDegree_lt_natDegree hu' hlt
  exact ih _ hnatImpl n (u - w * G) rfl (submoduleInProof_648 hu hwG)

private theorem leftMulMatrixEqCoeff {G : K[X][X]} (hG : G.Monic) (u : K[X][X])
    (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) i j =
      ((u * X ^ (j : ℕ)) %ₘ G).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp only [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  rfl

theorem submoduleLeftMulMatrix {a N n : ℕ} {G u : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (submoduleInProof_679 : submoduleInProof_3 a (a * N : ℤ) G) (hu : submoduleInProof_3 a (n : ℤ) u) :
    submoduleInProof_3 n ((N * n : ℕ) : ℤ)
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly := by
  set M := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) with hMdefImpl
  have hM : ∀ i j, M i j ≠ 0 → ((M i j).natDegree : ℤ) + a * (i : ℕ) ≤ n + a * (j : ℕ) := by
    intro i j h
    rw [hMdefImpl, leftMulMatrixEqCoeff] at h ⊢
    have hx : (X : K[X][X]) ^ (j : ℕ) = C 1 * X ^ (j : ℕ) := by simp
    have hxw : submoduleInProof_3 a ((a : ℤ) * (j : ℕ)) ((X : K[X][X]) ^ (j : ℕ)) := by
      rw [hx]
      exact submoduleInProof_664 fun _ => by simp
    exact natDegreeSubmodule_2 hG hN submoduleInProof_679 _ _ _ rfl (submoduleInProof_176 hu hxw) i h
  have hE : ∀ i j : Fin (AdjoinRoot.powerBasis' hG).dim, submoduleInProof_3 n ((n : ℤ) + a * (j : ℕ) - a * (i : ℕ)) (M.charmatrix i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have e1 : M.charmatrix i i = X - C (M i i) := by simp
      have e2 : ((n : ℤ) + a * (i : ℕ) - a * (i : ℕ)) = n := by ring
      rw [e1, e2]
      have hX : submoduleInProof_3 n (n : ℤ) (X : K[X][X]) := by
        have e3Impl : (X : K[X][X]) = C 1 * X ^ 1 := by simp
        rw [e3Impl]
        exact submoduleInProof_664 fun _ => by simp
      refine submoduleInProof_648 hX (submoduleNatDegree fun h => ?_)
      have := hM i i h
      linarith
    · have e1 : M.charmatrix i j = -C (M i j) := by simp [hij]
      rw [e1]
      refine submoduleInProof_655 (submoduleNatDegree fun h => ?_)
      have := hM i j h
      linarith
  rw [Matrix.charpoly, Matrix.det_apply]
  apply inlIdentity_9
  intro σ _
  apply submoduleInProof_586
  have e := Equiv.sum_comp σ (fun j : Fin (AdjoinRoot.powerBasis' hG).dim => (a : ℤ) * (j : ℕ))
  have hsum : ∑ j : Fin (AdjoinRoot.powerBasis' hG).dim, ((n : ℤ) + a * (j : ℕ) - a * ((σ j : Fin _) : ℕ)) = ((N * n : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, e, add_sub_cancel_right,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hN,
      nsmul_eq_mul]
    push_cast
    ring
  rw [← hsum]
  exact submoduleMembership_15 _ _ _ fun j _ => hE (σ j) j

theorem submoduleCastMul : MonicNatDegreeCondition_11 := by
  intro K _ a N n G u hG hN submoduleInProof_679 hu i hi
  have hSubmoduleEqBy_31 : submoduleInProof_3 a ((a : ℤ) * N) G := by
    rwa [Nat.cast_mul] at submoduleInProof_679
  have h := submoduleLeftMulMatrix hG hN hSubmoduleEqBy_31 hu
  set P := (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly
  by_cases h0 : P.coeff (N - i) = 0
  · rw [h0, natDegree_zero]
    exact Nat.zero_le _
  · have e := h (N - i) h0
    have key : ((P.coeff (N - i)).natDegree : ℤ) ≤ ((i * n : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi] at e ⊢
      nlinarith
    exact_mod_cast key

end Arithmetic.D
