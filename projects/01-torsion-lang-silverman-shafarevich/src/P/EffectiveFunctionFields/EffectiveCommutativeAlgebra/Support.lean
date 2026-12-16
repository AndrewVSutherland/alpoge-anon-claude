module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.Regular
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra.CoeffIsAdmissibleCondition
open MvPolynomial Arithmetic.V.EffectiveForm Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def piFinsetRange (σ : Type) [Fintype σ] [DecidableEq σ] (k : ℕ) : Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (k + 1)).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem iffMemMapEquivMemPiFinset {k : ℕ} {s : σ →₀ ℕ} : s ∈ piFinsetRange σ k ↔ ∀ i, s i ≤ k := by
  rw [piFinsetRange, Finset.mem_map_equiv]
  simp [Fintype.mem_piFinset]

theorem cardIdentity_63 (k : ℕ) : (piFinsetRange σ k).card = (k + 1) ^ Fintype.card σ := by
  simp [piFinsetRange]

theorem sMembership_29 {R : Type} [CommSemiring R] {p : MvPolynomial σ R} {k : ℕ}
    (hp : p.totalDegree ≤ k) {s : σ →₀ ℕ} (hs : s ∈ p.support) : s ∈ piFinsetRange σ k :=
  iffMemMapEquivMemPiFinset.mpr fun i => ((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree p
      i)).trans hp

def matrixInProof_168 {μ ι : Type} (A : Matrix μ ι (MvPolynomial σ ℤ)) (k k' : ℕ) :
    Matrix (μ × piFinsetRange σ k') (ι × piFinsetRange σ k) ℤ :=
  fun p q => (A p.1 q.1 * monomial (q.2 : σ →₀ ℕ) 1).coeff p.2

def aevalIdentity_20 {Λ ι : Type} [CommRing Λ] (k : ℕ) (c : ι × piFinsetRange σ k → Λ) : ι → MvPolynomial σ Λ :=
  fun i => ∑ s : piFinsetRange σ k, monomial (s : σ →₀ ℕ) (c (i, s))

def supportInProof {Λ ι : Type} [CommRing Λ] (k : ℕ) (x : ι → MvPolynomial σ Λ) : ι × piFinsetRange σ k → Λ
    :=
  fun p => (x p.1).coeff p.2

theorem aevalIdentityEqX {Λ ι : Type} [CommRing Λ] {k : ℕ} {x : ι → MvPolynomial σ Λ}
    (hx : ∀ i, (x i).totalDegree ≤ k) : aevalIdentity_20 k (supportInProof k x) = x := by
  funext i
  calc aevalIdentity_20 k (supportInProof k x) i = ∑ s ∈ piFinsetRange σ k, monomial s ((x i).coeff s) :=
        Finset.sum_coe_sort (piFinsetRange σ k) fun s => monomial s ((x i).coeff s)
    _ = ∑ s ∈ (x i).support, monomial s ((x i).coeff s) :=
        (Finset.sum_subset (fun s hs => sMembership_29 (hx i) hs)
          fun s _ hs => by rw [notMem_support_iff.mp hs, monomial_zero]).symm
    _ = x i := (as_sum (x i)).symm

theorem aevalIdentityEqMvPolynomial_2 {Λ ι κ : Type} [CommRing Λ] [Fintype κ] (k : ℕ) (a : κ → Λ)
    (w : κ → ι × piFinsetRange σ k → Λ) :
    aevalIdentity_20 k (∑ j, a j • w j) = ∑ j, (C (a j) : MvPolynomial σ Λ) • aevalIdentity_20 k (w j) := by
  funext i
  simp only [aevalIdentity_20, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum,
      C_mul_monomial]
  exact Finset.sum_comm

theorem mvPolynomialEqAevalIdentity_3 {Λ ι : Type} [CommRing Λ] (k : ℕ) (c : ι × piFinsetRange σ k → ℤ) (i : ι) :
    mvPolynomialInProof_39 Λ (aevalIdentity_20 k c i) = aevalIdentity_20 k (fun q => (c q : Λ)) i := by
  simp [aevalIdentity_20, mvPolynomialInProof_39, map_monomial]

theorem mvPolynomialEqMonomial_18 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ
    ℤ))
    (k : ℕ) (c : ι × piFinsetRange σ k → Λ) (m : μ) (t : σ →₀ ℕ) :
    ((A.map (mvPolynomialInProof_39 Λ) *ᵥ aevalIdentity_20 k c) m).coeff t =
      ∑ q : ι × piFinsetRange σ k, ((A m q.1 * monomial (q.2 : σ →₀ ℕ) 1).coeff t : Λ) * c q := by
  simp only [mulVec, dotProduct, Matrix.map_apply, aevalIdentity_20, Finset.mul_sum, coeff_sum,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_mul_monomial', coeff_mul_monomial']
  split_ifs <;> simp [mvPolynomialInProof_39, coeff_map]

theorem mvPolynomialIdentity_674 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ
    ℤ))
    (k k' : ℕ) (c : ι × piFinsetRange σ k → Λ) (m : μ) (t : piFinsetRange σ k') :
    ((matrixInProof_168 A k k').map (Int.cast : ℤ → Λ) *ᵥ c) (m, t) = ((A.map (mvPolynomialInProof_39 Λ) *ᵥ aevalIdentity_20 k c)
        m).coeff t := by
  rw [mvPolynomialEqMonomial_18]
  rfl

theorem monomialEqZero_4 {p : MvPolynomial σ ℤ} {g k : ℕ} (hp : p.totalDegree ≤ g) {s : σ →₀
    ℕ}
    (hs : s ∈ piFinsetRange σ k) {t : σ →₀ ℕ} (ht : t ∉ piFinsetRange σ (k + g)) : (p * monomial s
        1).coeff t = 0 := by
  rw [coeff_mul_monomial']
  split_ifs with hst
  · rw [mul_one]
    by_contra h
    apply ht
    rw [iffMemMapEquivMemPiFinset]
    intro i
    have h1 := iffMemMapEquivMemPiFinset.mp (sMembership_29 hp (mem_support_iff.mpr h)) i
    have h2 := iffMemMapEquivMemPiFinset.mp hs i
    have h3 := Finsupp.le_def.1 hst i
    rw [Finsupp.tsub_apply] at h1
    omega
  · rfl

theorem mvPolynomialEqZero_131 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] {A : Matrix μ ι (MvPolynomial
    σ ℤ)}
    {g k : ℕ} (hA : ∀ m i, (A m i).totalDegree ≤ g) {c : ι × piFinsetRange σ k → Λ}
    (hc : (matrixInProof_168 A k (k + g)).map (Int.cast : ℤ → Λ) *ᵥ c = 0) : A.map (mvPolynomialInProof_39 Λ) *ᵥ aevalIdentity_20 k
        c = 0 := by
  funext m
  refine MvPolynomial.ext _ _ fun t => ?_
  rw [Pi.zero_apply]
  by_cases ht : t ∈ piFinsetRange σ (k + g)
  · have := congrFun hc (m, ⟨t, ht⟩)
    rw [mvPolynomialIdentity_674] at this
    simpa using this
  · rw [mvPolynomialEqMonomial_18, Finset.sum_eq_zero fun q _ => by
      rw [monomialEqZero_4 (hA m q.1) q.2.2 ht, Int.cast_zero, zero_mul]]
    simp

omit [Fintype σ] [DecidableEq σ] in
theorem mvPolynomialEqP_3 (p : MvPolynomial σ ℤ) : mvPolynomialInProof_39 ℤ p = p := by
  simp [mvPolynomialInProof_39, MvPolynomial.map_id]

theorem aevalIdentityEqZero_13 {μ ι : Type} [Fintype ι] {A : Matrix μ ι (MvPolynomial σ ℤ)} {g k
    : ℕ}
    (hA : ∀ m i, (A m i).totalDegree ≤ g) {c : ι × piFinsetRange σ k → ℤ} (hc : matrixInProof_168 A k (k +
        g) *ᵥ c = 0) :
    A *ᵥ aevalIdentity_20 k c = 0 := by
  have hT : (matrixInProof_168 A k (k + g)).map (Int.cast : ℤ → ℤ) = matrixInProof_168 A k (k + g) :=
    Matrix.ext fun _ _ => Int.cast_id
  have h := mvPolynomialEqZero_131 (Λ := ℤ) hA (c := c) (by rw [hT]; exact hc)
  have hA' : A.map (mvPolynomialInProof_39 ℤ) = A := Matrix.ext fun m i => mvPolynomialEqP_3 (A m i)
  rwa [hA'] at h

theorem supportEqZero_2 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] {A : Matrix μ ι
    (MvPolynomial σ ℤ)}
    {k : ℕ} {x : ι → MvPolynomial σ Λ} (hx : ∀ i, (x i).totalDegree ≤ k) (hAx : A.map (mvPolynomialInProof_39 Λ) *ᵥ
        x = 0)
    (k' : ℕ) : (matrixInProof_168 A k k').map (Int.cast : ℤ → Λ) *ᵥ supportInProof k x = 0 := by
  funext p
  obtain ⟨m, t⟩ := p
  rw [mvPolynomialIdentity_674, aevalIdentityEqX hx, hAx]
  simp

omit [Fintype σ] [DecidableEq σ] in
theorem coeffLeSupport {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded g p) (u : σ →₀ ℕ) :
    (p.coeff u).natAbs ≤ 2 ^ g := by
  by_cases hu : u ∈ p.support
  · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun a _ => Nat.zero_le _)
      hu).trans hp.2
  · rw [notMem_support_iff.mp hu]; simp

theorem matrixCoeffMulMonomial {μ ι : Type} {A : Matrix μ ι (MvPolynomial σ ℤ)} {g k k' : ℕ}
    (hA : ∀ m i, Bounded g (A m i)) (p : μ × piFinsetRange σ k') (q : ι × piFinsetRange σ k) :
    |matrixInProof_168 A k k' p q| ≤ 2 ^ g := by
  simp only [matrixInProof_168, coeff_mul_monomial']
  split_ifs
  · rw [mul_one, Int.abs_eq_natAbs]
    exact_mod_cast coeffLeSupport (hA _ _) _
  · simp

theorem boundedDegreeCard_14 {ι : Type} {k K : ℕ} (c : ι × piFinsetRange σ k → ℤ) (hc : ∀ q, (c q).natAbs ≤
    2 ^ K) (i : ι) :
    Bounded (K + Fintype.card σ * k + (k + 1) ^ Fintype.card σ) (aevalIdentity_20 k c i) := by
  have hmonImpl : ∀ s : piFinsetRange σ k, Bounded (K + Fintype.card σ * k) (monomial (s : σ →₀ ℕ) (c (i,
      s))) := by
    intro s
    rw [monomial_eq, Finsupp.prod]
    have hC : Bounded K (C (c (i, s)) : MvPolynomial σ ℤ) := (boundedDegree_2 σ σ K K 0 0).2.2.2.1 _
        (hc _)
    have hX : ∀ j ∈ (s : σ →₀ ℕ).support, Bounded k ((X j : MvPolynomial σ ℤ) ^ (s : σ →₀ ℕ) j) :=
        by
      intro j _
      have h1 := (boundedDegree_2 σ σ 1 1 (X j) 0).2.2.2.2.2.2.2.1 ((boundedDegree_2 σ σ 1 1 0 0).2.2.1 j)
        ((s : σ →₀ ℕ) j)
      rw [mul_one] at h1
      exact (boundedDegree_2 σ σ _ _ _ 0).1 (iffMemMapEquivMemPiFinset.mp s.2 j) h1
    have hP := ((boundedDegree_2 σ σ k k 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (s : σ →₀ ℕ).support
      (fun j => (X j : MvPolynomial σ ℤ) ^ (s : σ →₀ ℕ) j) hX).2
    have hP' : Bounded (Fintype.card σ * k) (∏ j ∈ (s : σ →₀ ℕ).support, (X j : MvPolynomial σ ℤ) ^
        (s : σ →₀ ℕ) j) :=
      (boundedDegree_2 σ σ _ _ _ 0).1 (Nat.mul_le_mul_right k (Finset.card_le_univ _)) hP
    exact (boundedDegree_2 σ σ K _ _ _).2.2.2.2.2.2.1 hC hP'
  have hsum := ((boundedDegree_2 σ (piFinsetRange σ k) (K + Fintype.card σ * k) 0 0
      0).2.2.2.2.2.2.2.2.2.2.2.2.1
    Finset.univ (fun s : piFinsetRange σ k => monomial (s : σ →₀ ℕ) (c (i, s))) fun s _ => hmonImpl s).1
  rw [Finset.card_univ, Fintype.card_coe, cardIdentity_63] at hsum
  exact hsum

end Arithmetic.EffectiveAlgebra.CoeffIsAdmissibleCondition
