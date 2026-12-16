import Q.WittVectorsAndTensors.FilteredWittVectors.MulCompatibleAddSubgroups

noncomputable section

namespace ExplicitBounds

open WittVectorDegrees

theorem powMemMul_2 {S : Type} [CommRing S] (Φ : MulCompatibleAddSubgroups S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact Φ.mul ih h

theorem prodMemSum {S ι : Type} [CommRing S] (Φ : MulCompatibleAddSubgroups S) (t : Finset ι) (a : ι → S) (w : ι → ℤ)
    (h : ∀ i ∈ t, a i ∈ Φ.F (w i)) : ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, w i) := by
  induction t using Finset.cons_induction with
  | empty => simpa using Φ.one
  | cons i t hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact Φ.mul (h i (Finset.mem_cons_self i t)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

open MvPolynomial

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def addSubgroupMvPolynomial_2 (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by simp
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb)

theorem supportIff_7 {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ addSubgroupMvPolynomial_2 w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x :=
  Iff.rfl

theorem cApplyMemSingletonMem (a : R) : C a ∈ addSubgroupMvPolynomial_2 (σ := σ) w 0 := by
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem mvPolynomialMembership_15 (v : σ) : (X v : MvPolynomial σ R) ∈ addSubgroupMvPolynomial_2 w (w v) := by
  intro b hb
  rw [X] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def mvPolynomialInProof_308 : MulCompatibleAddSubgroups (MvPolynomial σ R) where
  F := addSubgroupMvPolynomial_2 w
  one := C_1 (R := R) ▸ cApplyMemSingletonMem w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem monotoneMvPolynomial_4 : Monotone (mvPolynomialInProof_308 (R := R) w).F :=
  fun _ _ hxy _ hP b hb => (hP b hb).trans hxy

theorem polynomialConditionIff {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ addSubgroupMvPolynomial_2 w (N : ℤ) ↔ PolynomialCondition w N P := by
  simp only [supportIff_7, PolynomialCondition, Nat.cast_le]

theorem prodMemFinsupp_2 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ addSubgroupMvPolynomial_2 w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ addSubgroupMvPolynomial_2 w' (Finsupp.weight w b) := by
  have h : _ ∈ addSubgroupMvPolynomial_2 w' _ := prodMemSum (mvPolynomialInProof_308 w') b.support (fun v => φ v ^ b v)
    (fun v => (b v * w v : ℕ)) fun v _ => by
      simpa using powMemMul_2 (mvPolynomialInProof_308 w') (hφ v) (b v)
  simpa [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum] using h

theorem aevalMembership_7 {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ addSubgroupMvPolynomial_2 w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ addSubgroupMvPolynomial_2 w x) :
    aeval φ Q ∈ addSubgroupMvPolynomial_2 w' x := by
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (mvPolynomialInProof_308 w').mul (cApplyMemSingletonMem w' (Q.coeff b))
    (prodMemFinsupp_2 w w' φ hφ b)
  rw [zero_add] at h
  exact monotoneMvPolynomial_4 w' (hQ b hb) h

end ExplicitBounds
