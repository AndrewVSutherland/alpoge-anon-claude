import P.NumberFieldHouses.IntegralPointsAllDegrees.FlatIrreducible

noncomputable section
namespace Arithmetic.IntegralPoints.NumberFieldAlgebraicNumbersCondition_6
open Polynomial

variable {R : Type} [CommRing R]

def supportMonomial_22 (G : MvPolynomial (Fin 2) R) (N : ℕ) : R[X] :=
  ∑ d ∈ G.support, if d 0 + d 1 = N then monomial (d 0) (G.coeff d) else 0

def natDegreeNeEval (a c : R) : R[X][X] := C (C a * X) + C (C c) * X

def computableGtTail (a c : R) (p : ℕ) : R[X][X] :=
  ∑ i ∈ Finset.range p, natDegreeNeEval a c ^ i * (C (C c) * X) ^ (p - 1 - i)

def term (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (d : Fin 2 →₀ ℕ) : R[X][X] :=
  if d 0 + d 1 < N then C (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1)))) * natDegreeNeEval a c ^ d 0 * X ^ d 1
  else C (C (G.coeff d) * X) * computableGtTail a c (d 0) * X ^ d 1

def mvPolynomialDvdAeval (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) : R[X][X] :=
  X ^ N + ∑ d ∈ G.support, term G N a c d

theorem powIdentity_676 (a c : R) (p : ℕ) : computableGtTail a c p * C (C a * X) + (C (C c) * X) ^ p = natDegreeNeEval a c ^ p :=
  geom_sum₂_mul_add _ _ p

theorem addBound_46 {G : MvPolynomial (Fin 2) R} {N : ℕ} (hG : G.totalDegree ≤ N) {d : Fin 2 →₀ ℕ}
    (hd : d ∈ G.support) : d 0 + d 1 ≤ N := by
  have h := (MvPolynomial.le_totalDegree hd).trans hG
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h

def CoeffNatDegreeCondition_6 (A : R[X][X]) (e : ℕ) : Prop := ∀ j, (A.coeff j).natDegree ≤ e - j ∧ (e < j → A.coeff j = 0)

theorem CoeffNatDegreeCondition_6.supportLeUniv {A : R[X][X]} {e : ℕ} (h : CoeffNatDegreeCondition_6 A e) : inrIdentitySubmodule A e := fun j hj ↦ by
  have h1 := (h j).1
  have h2 : j ≤ e := by
    by_contra h'
    exact hj ((h j).2 (by omega))
  omega

theorem CoeffNatDegreeCondition_6.mono {A : R[X][X]} {e f : ℕ} (h : CoeffNatDegreeCondition_6 A e) (he : e ≤ f) : CoeffNatDegreeCondition_6 A f := fun j ↦
  ⟨(h j).1.trans (by omega), fun hj ↦ (h j).2 (by omega)⟩

theorem arithmeticIntegralPoints (e : ℕ) : CoeffNatDegreeCondition_6 (0 : R[X][X]) e := fun j ↦ by simp

theorem CoeffNatDegreeCondition_6.add {A B : R[X][X]} {e : ℕ} (ha : CoeffNatDegreeCondition_6 A e) (hb : CoeffNatDegreeCondition_6 B e) : CoeffNatDegreeCondition_6 (A + B) e := fun j ↦ by
  rw [coeff_add]
  exact ⟨(natDegree_add_le _ _).trans (max_le (ha j).1 (hb j).1),
    fun hj ↦ by rw [(ha j).2 hj, (hb j).2 hj, add_zero]⟩

theorem CoeffNatDegreeCondition_6.mul {A B : R[X][X]} {e f : ℕ} (ha : CoeffNatDegreeCondition_6 A e) (hb : CoeffNatDegreeCondition_6 B f) : CoeffNatDegreeCondition_6 (A * B) (e + f) := fun j ↦ by
  rw [coeff_mul]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ (fun x hx ↦ ?_)
    replace hx : x.1 + x.2 = j := by simpa using hx
    by_cases h1 : x.1 ≤ e
    · by_cases h2 : x.2 ≤ f
      · have h3 := (ha x.1).1
        have h4 := (hb x.2).1
        exact natDegree_mul_le.trans (by omega)
      · rw [(hb x.2).2 (by omega), mul_zero, natDegree_zero]
        exact Nat.zero_le _
    · rw [(ha x.1).2 (by omega), zero_mul, natDegree_zero]
      exact Nat.zero_le _
  · intro hj
    refine Finset.sum_eq_zero (fun x hx ↦ ?_)
    replace hx : x.1 + x.2 = j := by simpa using hx
    by_cases h1 : x.1 ≤ e
    · rw [(hb x.2).2 (by omega), mul_zero]
    · rw [(ha x.1).2 (by omega), zero_mul]

theorem coeffCAbsurd_4 (p : R[X]) {e : ℕ} (hp : p.natDegree ≤ e) : CoeffNatDegreeCondition_6 (C p) e := fun j ↦ by
  rw [coeff_C]
  split_ifs with h
  · subst h
    exact ⟨by simpa using hp, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  · exact ⟨by simp, fun _ ↦ rfl⟩

theorem coeffX_23 : CoeffNatDegreeCondition_6 (X : R[X][X]) 1 := fun j ↦ by
  rw [coeff_X]
  split_ifs with h
  · subst h
    simp
  · exact ⟨by simp, fun _ ↦ rfl⟩

theorem CoeffNatDegreeCondition_6.pow {A : R[X][X]} {e : ℕ} (ha : CoeffNatDegreeCondition_6 A e) (n : ℕ) : CoeffNatDegreeCondition_6 (A ^ n) (n * e) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, ← C_1]
    exact coeffCAbsurd_4 _ (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul ha

theorem CoeffNatDegreeCondition_6.mprInProof {ι : Type*} {e : ℕ} (s : Finset ι) (F : ι → R[X][X]) (h : ∀ i ∈ s, CoeffNatDegreeCondition_6 (F i) e) :
    CoeffNatDegreeCondition_6 (∑ i ∈ s, F i) e :=
  Finset.sum_induction F (fun A ↦ CoeffNatDegreeCondition_6 A e) (fun _ _ ha hb ↦ ha.add hb) (arithmeticIntegralPoints e) h

theorem natDegreeLeOne_10 (a : R[X]) : (C a * X : R[X][X]).natDegree ≤ 1 :=
  (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem coeffCAbsurdNatDegreeC (c : R) : CoeffNatDegreeCondition_6 (C (C c) * X : R[X][X]) 1 := by
  have h := (coeffCAbsurd_4 (C c) (e := 0) (natDegree_C c).le).mul coeffX_23
  rwa [zero_add] at h

theorem coeffCAbsurdNatDegreeCMulLe (a c : R) : CoeffNatDegreeCondition_6 (natDegreeNeEval a c) 1 :=
  (coeffCAbsurd_4 _ ((natDegree_C_mul_le a X).trans natDegree_X_le)).add (coeffCAbsurdNatDegreeC c)

theorem memRangeMono (a c : R) (p : ℕ) : CoeffNatDegreeCondition_6 (computableGtTail a c p) (p - 1) :=
  CoeffNatDegreeCondition_6.mprInProof _ _ fun i hi ↦ by
    rw [Finset.mem_range] at hi
    exact (((coeffCAbsurdNatDegreeCMulLe a c).pow i).mul ((coeffCAbsurdNatDegreeC c).pow (p - 1 - i))).mono (by omega)

theorem coeffXMulOne (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (hG : G.totalDegree ≤ N) :
    inrIdentitySubmodule (mvPolynomialDvdAeval G N a c) N := by
  refine CoeffNatDegreeCondition_6.supportLeUniv (CoeffNatDegreeCondition_6.add ?_ (CoeffNatDegreeCondition_6.mprInProof _ _ fun d hd ↦ ?_))
  · have h := (coeffX_23 (R := R)).pow N
    rwa [mul_one] at h
  · have hs := addBound_46 hG hd
    unfold term
    split_ifs with h
    · exact (((coeffCAbsurd_4 _ (natDegree_C _).le).mul ((coeffCAbsurdNatDegreeCMulLe a c).pow _)).mul (coeffX_23.pow _)).mono (by omega)
    · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
      · rw [h0, show computableGtTail a c 0 = 0 by simp [computableGtTail], mul_zero, zero_mul]
        exact arithmeticIntegralPoints N
      · exact (((coeffCAbsurd_4 _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)).mul (memRangeMono a c _)).mul
          (coeffX_23.pow _)).mono (by omega)

theorem natDegreeLeOne (a c : R) : (natDegreeNeEval a c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C _).le.trans (Nat.zero_le _)) (natDegreeLeOne_10 _))

theorem natDegreeLeSub_5 (a c : R) (p : ℕ) : (computableGtTail a c p).natDegree ≤ p - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have h1 := natDegree_pow_le_of_le i (natDegreeLeOne a c)
    have h2 := natDegree_pow_le_of_le (p - 1 - i) (natDegreeLeOne_10 (C c))
    exact natDegree_mul_le.trans (by omega)

theorem monicEqN_3 [Nontrivial R] (G : MvPolynomial (Fin 2) R) (N : ℕ) (a c : R) (hN : 1 ≤ N) (hG : G.totalDegree ≤ N) :
    (mvPolynomialDvdAeval G N a c).Monic ∧ (mvPolynomialDvdAeval G N a c).natDegree = N := by
  have htail : (∑ d ∈ G.support, term G N a c d).natDegree ≤ N - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun d hd ↦ by
      have hs := addBound_46 hG hd
      unfold term
      split_ifs with h
      · have h1 := natDegree_pow_le_of_le (d 0) (natDegreeLeOne a c)
        have h2 := natDegree_X_pow_le (R := R[X]) (d 1)
        have h3 := natDegree_C (R := R[X]) (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1))))
        refine natDegree_mul_le.trans ?_
        have h4 := (natDegree_mul_le (p := C (C (G.coeff d * a ^ (N - 1 - (d 0 + d 1))))) (q := natDegreeNeEval a c ^ d 0))
        omega
      · rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
        · rw [h0, show computableGtTail a c 0 = 0 by simp [computableGtTail], mul_zero, zero_mul, natDegree_zero]
          exact Nat.zero_le _
        · have h1 := natDegreeLeSub_5 a c (d 0)
          have h2 := natDegree_X_pow_le (R := R[X]) (d 1)
          have h3 := natDegree_C (R := R[X]) (C (G.coeff d) * X)
          refine natDegree_mul_le.trans ?_
          have h4 := (natDegree_mul_le (p := C (C (G.coeff d) * X)) (q := computableGtTail a c (d 0)))
          omega
  have hdegImpl : (∑ d ∈ G.support, term G N a c d).degree < (N : WithBot ℕ) :=
    (degree_le_of_natDegree_le htail).trans_lt (by exact_mod_cast (by omega : N - 1 < N))
  refine ⟨monic_X_pow_add hdegImpl, ?_⟩
  rw [mvPolynomialDvdAeval, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

theorem supportMonomialIdentity_8 {L : Type*} [CommRing L] (φ : R →+* L) (G : MvPolynomial (Fin 2) R) (N : ℕ) (c : R)
    (hN : 1 ≤ N) (hG : G.totalDegree ≤ N) (t y : L) :
    φ ((supportMonomial_22 G N).eval c) * (mvPolynomialDvdAeval G N ((supportMonomial_22 G N).eval c) c).eval₂ (eval₂RingHom φ t) (φ ((supportMonomial_22 G N).eval c) * y)
      = φ ((supportMonomial_22 G N).eval c) ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G := by
  set a := (supportMonomial_22 G N).eval c with ha
  set A := φ a with hA
  set ev : R[X][X] →+* L := eval₂RingHom (eval₂RingHom φ t) (A * y) with logHeightLeFinrank
  change A * ev (mvPolynomialDvdAeval G N a c) = _
  have hIntegrableGtMul : ∀ x, ev (C (C x)) = φ x := fun x ↦ by simp [ev]
  have hCX : ∀ x, ev (C (C x * X)) = φ x * t := fun x ↦ by simp [ev]
  have hX : ev X = A * y := by simp [ev]
  have hcXImpl : ev (C (C c) * X) = φ c * (A * y) := by rw [map_mul, hIntegrableGtMul, hX]
  have hlinImpl : ev (natDegreeNeEval a c) = A * (t + φ c * y) := by
    rw [natDegreeNeEval, map_add, hCX, hcXImpl]
    ring
  have htail : ∀ p, ev (computableGtTail a c p) * (A * t) = (A * (t + φ c * y)) ^ p - (φ c * (A * y)) ^ p := fun p ↦ by
    have h := congrArg ev (powIdentity_676 a c p)
    rw [map_add, map_mul, map_pow, map_pow, hCX, hcXImpl, hlinImpl] at h
    linear_combination h
  have htermImpl : ∀ d ∈ G.support, A * ev (term G N a c d) = A ^ N * (φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1))
      - A ^ N * y ^ N * (if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0) := by
    intro d hd
    have hs := addBound_46 hG hd
    unfold term
    split_ifs with h1 h2 h2
    · omega
    · rw [map_mul, map_mul, map_pow, map_pow, hlinImpl, hIntegrableGtMul, hX, map_mul, map_pow]
      have hN' : N = (N - 1 - (d 0 + d 1)) + d 0 + d 1 + 1 := by omega
      generalize N - 1 - (d 0 + d 1) = k at hN' ⊢
      rw [← hA, hN']
      simp only [mul_pow]
      ring
    · rw [map_mul, map_mul, map_pow, hX, hCX]
      have h := htail (d 0)
      rw [← h2]
      simp only [mul_pow] at h ⊢
      linear_combination (φ (G.coeff d) * (A * y) ^ d 1) * h
    · omega
  have htop : A = ∑ d ∈ G.support, if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0 := by
    rw [hA, ha, supportMonomial_22, eval_finset_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp [eval_monomial]
  have hEqInProof_36 : MvPolynomial.eval₂ φ ![t + φ c * y, y] G =
      ∑ d ∈ G.support, φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1) := by
    rw [MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_two]
  calc A * ev (mvPolynomialDvdAeval G N a c) = A * (A * y) ^ N + ∑ d ∈ G.support, A * ev (term G N a c d) := by
        rw [mvPolynomialDvdAeval, map_add, map_pow, hX, map_sum, mul_add, Finset.mul_sum]
    _ = A * (A * y) ^ N + ∑ d ∈ G.support, (A ^ N * (φ (G.coeff d) * ((t + φ c * y) ^ d 0 * y ^ d 1))
          - A ^ N * y ^ N * (if d 0 + d 1 = N then φ (G.coeff d) * φ c ^ d 0 else 0)) := by
        rw [Finset.sum_congr rfl htermImpl]
    _ = A * (A * y) ^ N + A ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G - A ^ N * y ^ N * A := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← htop, hEqInProof_36]
        ring
    _ = A ^ N * MvPolynomial.eval₂ φ ![t + φ c * y, y] G := by ring

end Arithmetic.IntegralPoints.NumberFieldAlgebraicNumbersCondition_6
