import P.SmallPlaneModels.PlaneModelReduction.PolynomialNatDegree

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module Arithmetic.D

section Ring
variable {R : Type*} [CommRing R]

private theorem polynomialEqSupport_2 (G : MvPolynomial (Fin 2) R) :
    polynomialInProof_6 G = ∑ d ∈ G.support, C (C (G.coeff d) * X ^ d 0) * X ^ d 1 := by
  rw [polynomialInProof_6, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

private theorem polynomialEqSupport (G : MvPolynomial (Fin 2) R) (j : ℕ) :
    (polynomialInProof_6 G).coeff j = ∑ d ∈ G.support, if j = d 1 then C (G.coeff d) * X ^ d 0 else 0 := by
  rw [polynomialEqSupport_2, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]

private theorem addLeTotalDegree_2 {G : MvPolynomial (Fin 2) R} {d : Fin 2 →₀ ℕ}
    (hd : d ∈ G.support) :
    d 0 + d 1 ≤ G.totalDegree := by
  have h := MvPolynomial.le_totalDegree hd
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem mvPolynomialEqMapRingHom {S : Type*} [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    polynomialInProof_6 (G.map f) = (polynomialInProof_6 G).map (mapRingHom f) := by
  simp only [polynomialInProof_6]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

theorem natDegreeLeTotalDegree (G : MvPolynomial (Fin 2) R) : (polynomialInProof_6 G).natDegree ≤ G.totalDegree := by
  rw [polynomialEqSupport_2]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := addLeTotalDegree_2 hd; omega)

theorem coeffLeTotalDegree {G : MvPolynomial (Fin 2) R} {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (j : ℕ) :
    ((polynomialInProof_6 G).coeff j).natDegree ≤ δ - j := by
  rw [polynomialEqSupport]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  split_ifs with h
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := addLeTotalDegree_2 hd; omega)
  · simp

private theorem rangeCoeffBound (δ : ℕ) (e : R) (p : R[X]) :
    (rangeCoeff_6 δ e p).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hlinImpl : (C e * X + 1 : R[X]).natDegree ≤ 1 := by compute_degree
  have hpowImpl : ((C e * X + 1 : R[X]) ^ k).natDegree ≤ k :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k hlinImpl)
  calc (C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)).natDegree
      ≤ (C (p.coeff k) * (C e * X + 1) ^ k).natDegree + (X ^ (δ - k) : R[X]).natDegree :=
          natDegree_mul_le
    _ ≤ (0 + k) + (δ - k) :=
        add_le_add (natDegree_mul_le.trans (add_le_add (natDegree_C _).le hpowImpl))
            (natDegree_X_pow_le _)
    _ ≤ δ := by omega

private theorem rangeIdentity_109 (N : ℕ) (a : ℕ → R[X]) (i : ℕ) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).coeff i = if i < N then a i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private theorem rangeLtN (N : ℕ) (a : ℕ → R[X]) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).degree < N := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [rangeIdentity_109, ite_eq_right_iff]
  intro h
  omega

variable [Nontrivial R]

omit [Nontrivial R] in
theorem monicInProof_11 (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : (polynomialNatDegree δ e G).Monic :=
  monic_X_pow_add (rangeLtN _ _)

theorem natDegreeEqPolynomial_3 (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) :
    (polynomialNatDegree δ e G).natDegree = (polynomialInProof_6 G).natDegree := by
  rw [polynomialNatDegree, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact rangeLtN _ _

theorem coeffLeNatDegree_3 {G : MvPolynomial (Fin 2) R} {δ : ℕ} (e : R)
    (hδ : G.totalDegree ≤ δ)
    (i : ℕ) : ((polynomialNatDegree δ e G).coeff i).natDegree ≤ δ * ((polynomialNatDegree δ e G).natDegree - i) := by
  rw [natDegreeEqPolynomial_3, polynomialNatDegree, coeff_add, coeff_X_pow, rangeIdentity_109]
  split_ifs with h₁ h₂ h₂
  · omega
  · simp
  · rw [zero_add]
    refine natDegree_mul_le.trans ?_
    refine (add_le_add (rangeCoeffBound _ _ _)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (rangeCoeffBound _ _ _)))).trans ?_
    have : (polynomialInProof_6 G).natDegree - i = ((polynomialInProof_6 G).natDegree - 1 - i) + 1 := by omega
    rw [this]
    nlinarith
  · simp
end Ring

private theorem rangeCoeffEqEval_2 {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) {δ : ℕ} (e : R)
    {p : R[X]} (hp : p.natDegree ≤ δ) {x t : S} (ht : (x - g e) * t = 1) :
    (rangeCoeff_6 δ e p).eval₂ g t = t ^ δ * p.eval₂ g x := by
  have hx : g e * t + 1 = x * t := by linear_combination (-1 : S) * ht
  rw [rangeCoeff_6, eval₂_finsetSum, eval₂_eq_sum_range' g (n := δ + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_X, eval₂_one, hx]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left]
  ring

private theorem polynomialEqMvPolynomial_3 {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (x y : S)
    (G : MvPolynomial (Fin 2) R) : (polynomialInProof_6 G).eval₂ (eval₂RingHom g x) y =
        MvPolynomial.eval₂ g ![x, y] G := by
  change eval₂RingHom (eval₂RingHom g x) y (polynomialInProof_6 G) = _
  rw [polynomialInProof_6, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp

private theorem rangeIdentity_169 {S : Type*} [CommRing S] {N : ℕ} (hN : 0 < N) (T A y : S) (b : ℕ → S) :
    (A * T * y) ^ N + ∑ j ∈ Finset.range N, T * b j * (T * A) ^ (N - 1 - j) * (A * T * y) ^ j =
      T ^ N * A ^ (N - 1) * (∑ j ∈ Finset.range N, b j * y ^ j + A * y ^ N) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [mul_add, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨k, rfl⟩ : ∃ k, M = j + k := ⟨M - j, by have := Finset.mem_range.mp hj; omega⟩
    rw [show j + k + 1 - 1 - j = k by omega, show j + k + 1 - 1 = j + k by omega]
    ring
  · rw [Nat.add_sub_cancel]
    ring

private theorem evalEqPolynomial_3 {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (G : MvPolynomial (Fin 2) R) {δ : ℕ} (hδ : G.totalDegree ≤ δ)
    (hN : 0 < (polynomialInProof_6 G).natDegree) (e : R)
    (x y t : S) (ht : (x - g e) * t = 1) :
    (polynomialNatDegree δ e G).eval₂ (eval₂RingHom g t) ((polynomialInProof_6 G).leadingCoeff.eval₂ g x * t ^ δ * y) =
      t ^ (δ * (polynomialInProof_6 G).natDegree) * (polynomialInProof_6 G).leadingCoeff.eval₂ g x ^ ((polynomialInProof_6 G).natDegree - 1) *
        MvPolynomial.eval₂ g ![x, y] G := by
  have hdegImpl : ∀ j, ((polynomialInProof_6 G).coeff j).natDegree ≤ δ :=
    fun j => (coeffLeTotalDegree hδ j).trans (Nat.sub_le _ _)
  have hs : ∀ j, (rangeCoeff_6 δ e ((polynomialInProof_6 G).coeff j)).eval₂ g t =
      t ^ δ * ((polynomialInProof_6 G).coeff j).eval₂ g x :=
    fun j => rangeCoeffEqEval_2 g e (hdegImpl j) ht
  have hsN : (rangeCoeff_6 δ e (polynomialInProof_6 G).leadingCoeff).eval₂ g t =
      t ^ δ * (polynomialInProof_6 G).leadingCoeff.eval₂ g x :=
    rangeCoeffEqEval_2 g e (hdegImpl _) ht
  rw [← polynomialEqMvPolynomial_3, eval₂_eq_sum_range (p := polynomialInProof_6 G), Finset.sum_range_succ, polynomialNatDegree]
  simp only [eval₂_add, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C, coe_eval₂RingHom, eval₂_pow,
    hs, hsN, coeff_natDegree]
  rw [pow_mul]
  exact rangeIdentity_169 hN (t ^ δ) _ y (fun j => ((polynomialInProof_6 G).coeff j).eval₂ g x)

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem valueEqPolynomial {L : Type} [Field L] (φ : K →+* L) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ : ℕ}
    (hδ : G₀.totalDegree ≤ δ) (hN : 0 < (polynomialInProof_6 G₀).natDegree) (e : ℕ) (x y t : L)
    (ht : (x - e) * t = 1) :
    valueImpl φ t ((polynomialInProof_6 G₀).leadingCoeff.eval₂ (φ.comp (algebraMap (𝓞 K) K)) x * t ^ δ * y)
        (polynomialNatDegree δ (e : 𝓞 K) G₀) =
      t ^ (δ * (polynomialInProof_6 G₀).natDegree) * (polynomialInProof_6 G₀).leadingCoeff.eval₂
          (φ.comp (algebraMap (𝓞 K) K)) x ^
        ((polynomialInProof_6 G₀).natDegree - 1) * MvPolynomial.eval₂
            (φ.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
  have hte : (x - (φ.comp (algebraMap (𝓞 K) K)) (e : 𝓞 K)) * t = 1 := by rw [map_natCast]; exact ht
  exact evalEqPolynomial_3 _ G₀ hδ hN _ x y t hte

end ExplicitBounds.PlaneModelReduction
