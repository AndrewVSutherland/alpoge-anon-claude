import P.NumberFieldHouses.HouseAndTraceBounds.HouseDegree

noncomputable section
namespace Arithmetic.AllDegreesForm
open MvPolynomial

variable {R : Type} [CommRing R] {r : ℕ}

private def idealMvPolynomial_11 (R : Type) [CommRing R] (r k : ℕ) : Ideal (MvPolynomial (Fin r) R) where
  carrier := {p | ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0}
  add_mem' := by
    intro p q hp hq μ hμ
    simp [hp μ hμ, hq μ hμ]
  zero_mem' := by intro μ _; simp
  smul_mem' := by
    intro c p hp μ hμ
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
    rw [hp x.2 (by omega), mul_zero]

private lemma coeffEqZero_59 {k : ℕ} {p : MvPolynomial (Fin r) R} :
    p ∈ idealMvPolynomial_11 R r k ↔ ∀ μ : Fin r →₀ ℕ, μ.degree < k → p.coeff μ = 0 := Iff.rfl

private lemma subIff_26 {m : ℕ} {p q : MvPolynomial (Fin r) R} :
    DegreeCoeffCondition m p q ↔ p - q ∈ idealMvPolynomial_11 R r m := by
  simp only [DegreeCoeffCondition, coeffEqZero_59, coeff_sub, sub_eq_zero]

private lemma ltOfLtOfLeLe_2 {k l : ℕ} (existsDenCast : k ≤ l) : idealMvPolynomial_11 R r l ≤ idealMvPolynomial_11 R r k :=
  fun _ hp μ hμ => hp μ (lt_of_lt_of_le hμ existsDenCast)

private lemma pMembership_12 (p : MvPolynomial (Fin r) R) : p ∈ idealMvPolynomial_11 R r 0 :=
  fun _ hμ => absurd hμ (Nat.not_lt_zero _)

private lemma mulMemAdd_18 {k l : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : p ∈ idealMvPolynomial_11 R r k) (hq : q ∈ idealMvPolynomial_11 R r l) : p * q ∈ idealMvPolynomial_11 R r (k + l) := by
  intro μ hμ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h2 : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  rcases lt_or_ge x.1.degree k with h | h
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

private lemma mvPolynomialMembership_42 (i : Fin r) : (X i : MvPolynomial (Fin r) R) ∈ idealMvPolynomial_11 R r 1 := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  exact coeff_zero_X i

private lemma constantCoeffEqZero_4 {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPolynomial_11 R r 1) :
    constantCoeff p = 0 :=
  hp 0 (by simp)

private lemma powMemMul_13 {k : ℕ} {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPolynomial_11 R r k)
    (n : ℕ) : p ^ n ∈ idealMvPolynomial_11 R r (n * k) := by
  induction n with
  | zero => simpa using pMembership_12 (1 : MvPolynomial (Fin r) R)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mulMemAdd_18 ih hp

private lemma prodMemSum_14 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j ∈ idealMvPolynomial_11 R r (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pMembership_12 (1 : MvPolynomial (Fin r) R)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have h := powMemMul_13 (hA j) (d j)
    rw [mul_one] at h
    exact mulMemAdd_18 h ih

private lemma bindMembership_4 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) {k : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p ∈ idealMvPolynomial_11 R r k) : bind₁ A p ∈ idealMvPolynomial_11 R r k := by
  rw [as_sum p, map_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial]
  refine Ideal.mul_mem_left _ _ (ltOfLtOfLeLe_2 ?_ (prodMemSum_14 hA μ.support μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma powMemAdd_4 {a x : MvPolynomial (Fin r) R}
    (ha : a ∈ idealMvPolynomial_11 R r 1) (hx : x ∈ idealMvPolynomial_11 R r 1) (hax : a - x ∈ idealMvPolynomial_11 R r 2)
    (n : ℕ) : a ^ n - x ^ n ∈ idealMvPolynomial_11 R r (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - x ^ (n + 1) = (a - x) * a ^ n + x * (a ^ n - x ^ n) := by ring
    rw [e]
    refine Ideal.add_mem _ (ltOfLtOfLeLe_2 ?_ (mulMemAdd_18 hax (powMemMul_13 ha n)))
      (ltOfLtOfLeLe_2 ?_ (mulMemAdd_18 hx ih)) <;> omega

private lemma prodMemSum_12 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2)
    (s : Finset (Fin r)) (d : Fin r →₀ ℕ) :
    ∏ j ∈ s, A j ^ d j - ∏ j ∈ s, X j ^ d j ∈ idealMvPolynomial_11 R r (∑ j ∈ s, d j + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : A j ^ d j * ∏ i ∈ s, A i ^ d i - X j ^ d j * ∏ i ∈ s, X i ^ d i =
        (A j ^ d j - X j ^ d j) * ∏ i ∈ s, A i ^ d i +
          X j ^ d j * (∏ i ∈ s, A i ^ d i - ∏ i ∈ s, X i ^ d i) := by ring
    rw [e]
    have h1 := powMemAdd_4 (hA j) (mvPolynomialMembership_42 j) (modInProof j) (d j)
    have h2 := powMemMul_13 (mvPolynomialMembership_42 (R := R) j) (d j)
    rw [mul_one] at h2
    refine Ideal.add_mem _ (ltOfLtOfLeLe_2 ?_ (mulMemAdd_18 h1 (prodMemSum_14 hA s d)))
      (ltOfLtOfLeLe_2 ?_ (mulMemAdd_18 h2 ih)) <;> omega

private lemma bindMemAdd {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPolynomial_11 R r k) :
    bind₁ A p - p ∈ idealMvPolynomial_11 R r (k + 1) := by
  rw [as_sum p, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, ← mul_sub]
  refine Ideal.mul_mem_left _ _ (ltOfLtOfLeLe_2 ?_ (prodMemSum_12 hA modInProof _ μ))
  by_contra h
  exact (mem_support_iff.1 hμ) (hp μ (by rw [Finsupp.degree_apply]; omega))

private lemma bindMemI {I : Ideal (MvPolynomial (Fin r) R)}
    {A B : Fin r → MvPolynomial (Fin r) R} (hAB : ∀ i, A i - B i ∈ I)
    (p : MvPolynomial (Fin r) R) : bind₁ A p - bind₁ B p ∈ I := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, bind₁_X_right, bind₁_X_right,
      show bind₁ A p * A i - bind₁ B p * B i =
        (bind₁ A p - bind₁ B p) * A i + bind₁ B p * (A i - B i) by ring]
    exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_left _ (hAB i))

private def polynomialMvPolynomial_2 (A : Fin r → MvPolynomial (Fin r) R) : Module.End R (MvPolynomial (Fin r) R) :=
  1 - (bind₁ A).toLinearMap

private lemma bindIdentity_4 (A : Fin r → MvPolynomial (Fin r) R) (p : MvPolynomial (Fin r) R) :
    polynomialMvPolynomial_2 A p = p - bind₁ A p := rfl

private lemma powMemAdd_3 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2) {k : ℕ}
    {p : MvPolynomial (Fin r) R} (hp : p ∈ idealMvPolynomial_11 R r k) (n : ℕ) :
    (polynomialMvPolynomial_2 A ^ n) p ∈ idealMvPolynomial_11 R r (k + n) := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, bindIdentity_4, ← neg_sub, ← add_assoc]
    exact neg_mem (bindMemAdd hA modInProof ih)

private def mvPolynomialInProof_174 (A : Fin r → MvPolynomial (Fin r) R) (m : ℕ) (i : Fin r) :
    MvPolynomial (Fin r) R :=
  (∑ n ∈ Finset.range m, polynomialMvPolynomial_2 A ^ n) (X i)

private lemma mvPolynomialMembership_30 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2) (m : ℕ)
    (i : Fin r) : mvPolynomialInProof_174 A m i ∈ idealMvPolynomial_11 R r 1 := by
  rw [mvPolynomialInProof_174, LinearMap.sum_apply]
  exact Ideal.sum_mem _ fun n _ =>
    ltOfLtOfLeLe_2 (by omega) (powMemAdd_3 hA modInProof (mvPolynomialMembership_42 i) n)

private lemma bindMembership_2 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2) (m : ℕ)
    (i : Fin r) : bind₁ A (mvPolynomialInProof_174 A m i) - X i ∈ idealMvPolynomial_11 R r m := by
  have key := mul_neg_geom_sum (polynomialMvPolynomial_2 A) m
  rw [show (1 : Module.End R (MvPolynomial (Fin r) R)) - polynomialMvPolynomial_2 A = (bind₁ A).toLinearMap from
    sub_sub_cancel _ _] at key
  have h := LinearMap.congr_fun key (X i)
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply, LinearMap.sub_apply,
    Module.End.one_apply] at h
  rw [mvPolynomialInProof_174, h, sub_sub_cancel_left]
  simpa using neg_mem (powMemAdd_3 hA modInProof (pMembership_12 (X i)) m)

private lemma bindMembership_3 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ A (bind₁ (mvPolynomialInProof_174 A m) y) - y ∈ idealMvPolynomial_11 R r m := by
  have h := bindMemI (A := fun i => bind₁ A (mvPolynomialInProof_174 A m i)) (B := X)
    (bindMembership_2 hA modInProof m) y
  rwa [bind₁_X_left, AlgHom.id_apply, ← bind₁_bind₁] at h

private lemma xMembership_30 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2) {m : ℕ}
    {x : MvPolynomial (Fin r) R} (hx : bind₁ A x ∈ idealMvPolynomial_11 R r m) : x ∈ idealMvPolynomial_11 R r m := by
  suffices ∀ k ≤ m, x ∈ idealMvPolynomial_11 R r k from this m le_rfl
  intro k
  induction k with
  | zero => exact fun _ => pMembership_12 x
  | succ k ih =>
    intro hk
    have e : x = bind₁ A x - (bind₁ A x - x) := by ring
    rw [e]
    exact Ideal.sub_mem _ (ltOfLtOfLeLe_2 hk hx)
      (bindMemAdd hA modInProof (ih (by omega)))

private lemma bindMembership_5 {A : Fin r → MvPolynomial (Fin r) R}
    (hA : ∀ j, A j ∈ idealMvPolynomial_11 R r 1) (modInProof : ∀ j, A j - X j ∈ idealMvPolynomial_11 R r 2) (m : ℕ)
    (y : MvPolynomial (Fin r) R) : bind₁ (mvPolynomialInProof_174 A m) (bind₁ A y) - y ∈ idealMvPolynomial_11 R r m := by
  refine xMembership_30 hA modInProof ?_
  rw [map_sub]
  exact bindMembership_3 hA modInProof m (bind₁ A y)

private def mvPolynomialDvdAeval (i₁ : Fin r) (a : Fin r → R) (j : Fin r) : MvPolynomial (Fin r) R :=
  X j - C (a j) * X i₁

private lemma bindIdentity_5 {i₁ : Fin r} {a : Fin r → R} (ha : a i₁ = 0)
    (η : MvPolynomial (Fin r) R) : bind₁ (mvPolynomialDvdAeval i₁ a) (bind₁ (mvPolynomialDvdAeval i₁ (-a)) η) = η := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (mvPolynomialDvdAeval i₁ a) (mvPolynomialDvdAeval i₁ (-a) i)) = X := by
    funext i
    simp only [mvPolynomialDvdAeval, map_sub, map_mul, bind₁_X_right, bind₁_C_right, Pi.neg_apply, ha,
      map_zero, zero_mul, sub_zero, map_neg]
    ring
  rw [e, bind₁_X_left, AlgHom.id_apply]

private lemma idealSubMemMem (i₁ : Fin r) (a : Fin r → R) (j : Fin r) :
    mvPolynomialDvdAeval i₁ a j ∈ idealMvPolynomial_11 R r 1 :=
  Ideal.sub_mem _ (mvPolynomialMembership_42 j) (Ideal.mul_mem_left _ _ (mvPolynomialMembership_42 i₁))

private lemma aevalEqBind (i₁ : Fin r) (a : Fin r → R) (h : Fin r → MvPolynomial (Fin r) R)
    (η : MvPolynomial (Fin r) R) :
    aeval (mvPolynomialInProof_120 i₁ a h) η = bind₁ (mvPolynomialDvdAeval i₁ a) (bind₁ (fun i => X i + h i) η) := by
  rw [aeval_eq_bind₁, bind₁_bind₁]
  rfl

theorem mvPolynomialSubIff : MvPolynomialMvPolynomialCondition_2 := by
  intro R _ r m i₁ a h ha hh
  set F : Fin r → MvPolynomial (Fin r) R := fun i => X i + h i with hF
  have h2 : ∀ i, h i ∈ idealMvPolynomial_11 R r 2 := fun i => by simpa using subIff_26.1 (hh i)
  have hDerivIdentity : ∀ i, F i - X i ∈ idealMvPolynomial_11 R r 2 := fun i => by simpa [hF] using h2 i
  have hF1Impl : ∀ i, F i ∈ idealMvPolynomial_11 R r 1 := fun i =>
    Ideal.add_mem _ (mvPolynomialMembership_42 i) (ltOfLtOfLeLe_2 (by omega) (h2 i))
  have hΨ := mvPolynomialMembership_30 hF1Impl hDerivIdentity m
  refine ⟨fun i => bind₁ (mvPolynomialInProof_174 F m) (mvPolynomialDvdAeval i₁ (-a) i), ⟨fun i => ⟨?_, ?_⟩, fun η => ⟨?_, ?_⟩⟩⟩
  · exact constantCoeffEqZero_4 (bindMembership_4 hΨ (idealSubMemMem i₁ (-a) i))
  · exact constantCoeffEqZero_4 (bindMembership_4 (idealSubMemMem i₁ a) (hF1Impl i))
  · have e := bindIdentity_5 (i₁ := i₁) (a := -a) (by simp [ha]) (bind₁ F η)
    rw [neg_neg] at e
    rw [subIff_26, aevalEqBind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF, e]
    exact bindMembership_5 hF1Impl hDerivIdentity m η
  · have key := bindMembership_4 (idealSubMemMem i₁ a)
      (bindMembership_3 hF1Impl hDerivIdentity m (bind₁ (mvPolynomialDvdAeval i₁ (-a)) η))
    rw [map_sub, bindIdentity_5 ha] at key
    rw [subIff_26, aevalEqBind, aeval_eq_bind₁, ← bind₁_bind₁, ← hF]
    exact key

end Arithmetic.AllDegreesForm
