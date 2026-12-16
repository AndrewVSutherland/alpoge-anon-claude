import P.FixedDegreeWittMethod.WittCoordinateIdeals.Index
import P.FixedDegreeWittMethod.BlowupSubstitution.EvalIdentityAevalCoeff
import P.FixedDegreeWittMethod.CharacteristicPElimination.SelectSelectAddSelectNot
import P.FixedDegreeWittMethod.BlowupSubstitution.CoordBlowupSubst

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.CharPAuxiliary Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)

def mvPolynomialWittVector_11 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n) (a : Fin n → ℕ)
    (i : Fin n) : MvPolynomial (Fin n) (WittVector p K) :=
  if i = ⟨0, hn⟩ then X i
  else C (a ⟨0, hn⟩ : WittVector p K) * X i - C (a i : WittVector p K) * X ⟨0, hn⟩

private lemma matrixGtPderiv_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) :
    (Matrix.of fun i j => pderiv j (mvPolynomialWittVector_11 (p := p) (K := K) hn a i)).det =
      C (a ⟨0, hn⟩ : WittVector p K) ^ (n - 1) := by
  classical
  set z : Fin n := ⟨0, hn⟩ with hz
  have hM : ∀ i j, (Matrix.of fun i j => pderiv j (mvPolynomialWittVector_11 (p := p) (K := K) hn a i)) i j =
      if i = z then (if j = z then 1 else 0) else
        C (a z : WittVector p K) * (if j = i then 1 else 0) -
          C (a i : WittVector p K) * (if j = z then 1 else 0) := by
    intro i j
    simp only [Matrix.of_apply, mvPolynomialWittVector_11, ← hz]
    split_ifs <;> simp_all [pderiv_X, eq_comm]
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Finset.prod_congr rfl fun i _ => hM i i]
    have : ∀ i : Fin n, (if i = z then
        (if i = z then (1 : MvPolynomial (Fin n) (WittVector p K)) else 0)
        else C (a z : WittVector p K) * (if i = i then 1 else 0) -
          C (a i : WittVector p K) * (if i = z then 1 else 0)) =
        if i = z then 1 else C (a z : WittVector p K) := by
      intro i; split_ifs <;> simp_all
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_ite, Finset.prod_const_one, one_mul,
      Finset.prod_const]
    congr 1
    rw [Finset.filter_ne' Finset.univ z, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  · intro i j hij
    rw [hM]
    have hj : j ≠ z := by
      intro h; subst h; exact absurd hij (Nat.not_lt_zero _)
    have hji : j ≠ i := fun h => by subst h; exact lt_irrefl _ hij
    simp [hj, hji]

theorem mvPolynomialInProof_664 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) (a : Fin n → ℕ) :
    mvPolynomialInProof_85 (p := p) (mvPolynomialWittVector_11 (K := K) hn a) = C ((a ⟨0, hn⟩ : K) ^ (n - 1)) := by
  unfold mvPolynomialInProof_85
  rw [matrixGtPderiv_2, map_pow, map_C]
  simp


section zifyInProof
variable {σ R : Type} [CommRing R] (w : σ → ℕ)

private def addSubgroupMvPolynomial_6 (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, -x ≤ (Finsupp.weight w b : ℤ)}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := fun b hb => by simp at hb
  neg_mem' := fun {P} hP b hb => hP b (by rwa [support_neg] at hb)

private def mvPolynomialInProof_573 : MulCompatibleAddSubgroups (MvPolynomial σ R) where
  F := addSubgroupMvPolynomial_6 w
  one := by
    intro b hb
    rw [← C_1, C_apply] at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    have h1 := hP c hc
    have h2 := hQ d hd
    rw [map_add, Nat.cast_add]
    linarith

private lemma monotoneMvPolynomial_10 : Monotone (mvPolynomialInProof_573 (R := R) w).F := fun x y hxy P hP b hb =>
  le_trans (by linarith) (hP b hb)

private lemma pEqZero_12 {N : ℤ} {P : MvPolynomial σ R} (h1 : P ∈ WeightSubsingletonOrNontrivialTheory.addSubgroupMvPolynomial w N)
    (h2 : P ∈ addSubgroupMvPolynomial_6 w (-(N + 1))) : P = 0 := by
  by_contra hP
  obtain ⟨b, hb⟩ := Finset.nonempty_of_ne_empty (mt support_eq_empty.1 hP)
  have a1 := h1 b hb
  have a2 := h2 b hb
  linarith

end zifyInProof

private lemma prodMemSum_9 {A α : Type} [CommRing A] (Ψ : MulCompatibleAddSubgroups A) (f : α → A) (ω : α → ℤ)
    (hf : ∀ i, f i ∈ Ψ.F (ω i)) (c : α →₀ ℕ) :
    (c.prod fun i e => f i ^ e) ∈ Ψ.F (c.sum fun i e => (e : ℤ) * ω i) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction c.support using Finset.induction_on with
  | empty => simpa using Ψ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Ψ.mul (WeightSubsingletonOrNontrivialTheory.powMemMul_2 Ψ (hf i) (c i)) ih

private lemma evalMemSum {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : MulCompatibleAddSubgroups A) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (b : Fin n × Fin m →₀ ℕ) (c : Fin n →₀ ℕ) (k : K) :
    eval₂ (aeval u).toRingHom g (monomial b (monomial c k)) ∈
      Ψ.F ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) := by
  rw [eval₂_monomial]
  refine Ψ.mul ?_ (prodMemSum_9 Ψ g ω hg b)
  change aeval u (monomial c k) ∈ _
  rw [aeval_monomial]
  simpa using Ψ.mul (hK k) (prodMemSum_9 Ψ u (fun _ => s) hu c)

private def mvPolynomialInProof_622 {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n m) : mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n m :=
  ∑ b ∈ R.support, monomial b (∑ c ∈ (R.coeff b).support with keep b c,
    monomial c ((R.coeff b).coeff c))

private lemma rEqMvPolynomial {n m : ℕ} {K : Type} [Field K]
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n m) :
    R = mvPolynomialInProof_622 keep R + mvPolynomialInProof_622 (fun b c => ¬ keep b c) R := by
  unfold mvPolynomialInProof_622
  rw [← Finset.sum_add_distrib]
  conv_lhs => rw [R.as_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← map_add, Finset.sum_filter_add_sum_filter_not, ← (R.coeff b).as_sum]

private lemma evalMembership_6 {n m : ℕ} {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (Ψ : MulCompatibleAddSubgroups A) (hΨ : Monotone Ψ.F) (hK : ∀ k : K, algebraMap K A k ∈ Ψ.F 0)
    (u : Fin n → A) (g : Fin n × Fin m → A) (s : ℤ) (ω : Fin n × Fin m → ℤ)
    (hu : ∀ i, u i ∈ Ψ.F s) (hg : ∀ v, g v ∈ Ψ.F (ω v))
    (keep : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → Prop) [∀ b c, Decidable (keep b c)]
    (R : mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n m) (X : ℤ)
    (hX : ∀ b ∈ R.support, ∀ c ∈ (R.coeff b).support, keep b c →
      ((c.sum fun _ e => (e : ℤ) * s) + b.sum fun v e => (e : ℤ) * ω v) ≤ X) :
    eval₂ (aeval u).toRingHom g (mvPolynomialInProof_622 keep R) ∈ Ψ.F X := by
  unfold mvPolynomialInProof_622
  rw [eval₂_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [map_sum, eval₂_sum]
  refine AddSubgroup.sum_mem _ fun c hc => ?_
  obtain ⟨hc, hk⟩ := Finset.mem_filter.1 hc
  exact hΨ (hX b hb c hc hk) (evalMemSum Ψ hK u g s ω hu hg b c _)

private lemma coeffConditionWittVector {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] (Ψ : MulCompatibleAddSubgroups A)
    (hΨ : Monotone Ψ.F) (m k : ℕ) : CoeffCondition_6 p Ψ 0 0 m (k : WittVector p A) := by
  induction k with
  | zero => simpa using (CoeffCondition_6.aevalIff : CoeffCondition_6 p Ψ 0 0 m (0 : WittVector p A))
  | succ k ih =>
    rw [Nat.cast_succ]
    refine ih.add hΨ fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using Ψ.one
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]
      exact zero_mem _

private lemma coeffCondition_28 {p : ℕ} [Fact p.Prime] {K A : Type} [Field K] [CommRing A]
    [CharP A p] [Algebra K A] (Ψ : MulCompatibleAddSubgroups A) (hΨ : Monotone Ψ.F) {n m : ℕ} (hn : 0 < n)
    (a : Fin n → ℕ) (γ : ℤ) (y : Fin n → WittVector p A) (hy : ∀ i, CoeffCondition_6 p Ψ 0 γ m (y i))
    (i : Fin n) : CoeffCondition_6 p Ψ 0 γ m (mvPolynomialWittVector p K y (mvPolynomialWittVector_11 hn a i)) := by
  unfold mvPolynomialWittVector_11
  split_ifs
  · simpa [mvPolynomialWittVector] using hy i
  · have h1 := (coeffConditionWittVector Ψ hΨ m (a ⟨0, hn⟩)).mul hΨ (hy i)
    have h2 := (coeffConditionWittVector Ψ hΨ m (a i)).mul hΨ (hy ⟨0, hn⟩)
    rw [zero_add] at h1 h2
    simpa [mvPolynomialWittVector, sub_eq_add_neg] using h1.add hΨ (h2.existsCharZeroIsAlgClosed hΨ)

private lemma aevalIdentityEqElimInr_2 {p : ℕ} {K ι : Type} [CommRing K] (m : ℕ) (l : ι) {j : ℕ}
    (hj : j < m + 1) :
    (aevalIdentity p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj⟩ : elimInr fun _ : ι => m + 1) := by
  simp only [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.aevalIdentity, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

private lemma depEqQ {p : ℕ} {K ι : Type} [Field K] (m : ℕ)
    (Q : MatrixCoeffCarrier K (m + 1) ι) :
    ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev (p := p) K (fun _ : ι => m + 1)
      (aevalIdentity p (fun _ : ι => m + 1) K) Q = Q := by
  have h : (fun v : elimInr (fun _ : ι => m + 1) => (aevalIdentity p (fun _ : ι => m + 1) K v.1.1).coeff v.1.2) =
      X := funext fun v => aevalIdentityEqElimInr_2 m v.1.1 v.2
  simp only [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev, h, aeval_X_left, AlgHom.coe_id, id_eq]

private lemma wittVectorIdentity_124 {p : ℕ} [Fact p.Prime] {K A B σ : Type} [Field K] [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (y : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ.toRingHom (mvPolynomialWittVector p K y P) =
      mvPolynomialWittVector p K (fun i => WittVector.map φ.toRingHom (y i)) P := by
  have h : (WittVector.map (p := p) φ.toRingHom).comp (WittVector.map (algebraMap K A)) =
      WittVector.map (p := p) (algebraMap K B) := by
    ext x j
    simp [WittVector.map_coeff]
  change ((WittVector.map (p := p) φ.toRingHom).comp (eval₂Hom _ y)) P = _
  rw [comp_eval₂Hom, h]
  rfl

private lemma coeffIdentity_44 {p : ℕ} [Fact p.Prime] {K A σ : Type} [Field K] [CommRing A]
    [Algebra K A] (m : ℕ) (y y' : σ → WittVector p A)
    (h : ∀ i, ∀ j ≤ m, (y i).coeff j = (y' i).coeff j) (P : MvPolynomial σ (WittVector p K))
    (j : ℕ) (hj : j ≤ m) : (mvPolynomialWittVector p K y P).coeff j = (mvPolynomialWittVector p K y' P).coeff j := by
  have ht : ∀ z : σ → WittVector p A, WittVector.truncate (m + 1) (mvPolynomialWittVector p K z P) =
      eval₂Hom ((WittVector.truncate (m + 1)).comp (WittVector.map (algebraMap K A)))
        (fun i => WittVector.truncate (m + 1) (z i)) P := by
    intro z
    change ((WittVector.truncate (m + 1)).comp (eval₂Hom _ z)) P = _
    rw [comp_eval₂Hom]
  have hyyImpl : (fun i => WittVector.truncate (m + 1) (y i)) =
      fun i => WittVector.truncate (m + 1) (y' i) := by
    funext i
    ext k
    simp only [WittVector.coeff_truncate]
    exact h i k (by omega)
  have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) ((ht y).trans (hyyImpl ▸ (ht y').symm))
  simpa [WittVector.coeff_truncate] using this

private lemma aevalGtCoeff {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (mvPolynomialWittVector p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialWittVector, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, mvPolynomialWittVector, coe_eval₂Hom, eval₂_X]

private lemma evalEqAeval_12 {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n M) (q : mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * analyticAtMatrix p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : WittVectorDegrees.PolynomialCondition (analyticAtMatrix p) w q) :
    eval₂ (aeval x₀).toRingHom g (mvPolynomialInProof_86 p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold mvPolynomialInProof_86
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have existsCongr : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * analyticAtMatrix p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, existsCongr]
  have hprodImpl : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * analyticAtMatrix p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (analyticAtMatrix p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have hpowImpl : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (analyticAtMatrix p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (analyticAtMatrix p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [hprodImpl, ← hpowImpl]
  ring

private lemma finsuppEqSum_5 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (a : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) => p ^ v.1.2) a = ∑ l, mapDomainEqDegree p a l := by
  simp only [mapDomainEqDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  simp

private lemma mvPolynomialMembership_45 {σ R : Type} [CommRing R] (w : σ → ℕ) (v : σ) :
    (X v : MvPolynomial σ R) ∈ addSubgroupMvPolynomial_6 w (-(w v : ℤ)) := by
  intro b hb
  change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private lemma mvPolynomialMembership_46 {σ R : Type} [CommRing R] (w : σ → ℕ) (k : R) :
    (C k : MvPolynomial σ R) ∈ addSubgroupMvPolynomial_6 w 0 := by
  intro b hb
  simp

private lemma finsuppEqSum_16 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    (∑ i, (Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ)) =
      b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp [mvPolynomialWittVector_3]

private lemma finsuppEqSum_7 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) (z : Fin n) :
    (Finsupp.weight (mvPolynomialWittVector_3 p z) b : ℤ) =
      b.sum fun v e => (e : ℤ) * (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mvPolynomialWittVector_3]
  split_ifs <;> simp

theorem coeffFilter (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] [CharP K p]
    {n : ℕ} (hn : 0 < n) (e : ι ≃ Fin n) (m D w L : ℕ) (a : ι → ℕ)
    (ha : (a (e.symm ⟨0, hn⟩) : K) ≠ 0) (η : Fin n × Fin m → mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n m)
    (hη : ∀ (A : Type) [CommRing A] [Algebra K A] (x : Pt p (Fin n) A) (v : Fin n × Fin m),
      (mvPolynomialWittVector p K x (Matrix.of fun i j =>
          pderiv j (mvPolynomialWittVector_11 hn (a ∘ e.symm) i)).det).coeff 0 ^ (2 * analyticAtMatrix p v) *
          (x v.1).coeff (v.2 + 1) =
        eval₂ (aeval fun l => (x l).coeff 0).toRingHom
          (fun v' => (mvPolynomialWittVector p K x (mvPolynomialWittVector_11 hn (a ∘ e.symm) v'.1)).coeff (v'.2 + 1))
          (η v))
    (q : mvPolynomialWittVector_2 (MvPolynomial (Fin n) K) n m) (hq : ∀ b, q.coeff b ∈ submoduleMvPolynomial_2 p K n m)
    (htwImpl : ∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ D * p ^ m) (hw : PolynomialCondition (analyticAtMatrix p) w q)
    (hvan : ∀ b, (∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b < L * p ^ m) →
      (mvPolynomialInProof_86 p K D w (mvPolynomialInProof_85 (p := p) (mvPolynomialWittVector_11 hn (a ∘ e.symm))) η
        q).coeff b = 0) :
    ∀ I ∈ (filterInProof_3 p m (aevalIdentity p (fun _ : ι => m + 1) K)
      (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) (supportRename p K e m D q)).support,
      mapDomainEqDegree p I () + (n - 1) * (L * p ^ m) ≤ n * ((D + 1) * p ^ m) := by
  classical
  have : Fintype ι := Fintype.ofEquiv _ e.symm
  set z : Fin n := ⟨0, hn⟩ with hz
  set f := mvPolynomialWittVector_11 (p := p) (K := K) hn (a ∘ e.symm) with hf
  set R := mvPolynomialInProof_86 p K D w (mvPolynomialInProof_85 (p := p) f) η q with hR
  set c : K := (a (e.symm z) : K) ^ (n - 1) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ ha
  set Q := supportRename p K e m D q with hQ
  have key : ∀ (A : Type) [CommRing A] [Algebra K A] (y : Pt p ι A),
      algebraMap K A c ^ (2 * w) * ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev (p := p) K _ y Q =
        eval₂ (aeval fun i => (y (e.symm i)).coeff 0).toRingHom
          (fun v => (mvPolynomialWittVector p K (fun i => y (e.symm i)) (f v.1)).coeff (v.2 + 1)) R := by
    intro A _ _ y
    have hΔ : aeval (fun i => (y (e.symm i)).coeff 0) (mvPolynomialInProof_85 (p := p) f) =
        algebraMap K A c := by
      rw [hf, mvPolynomialInProof_664, aeval_C]
      rfl
    have hdetImpl : (mvPolynomialWittVector p K (fun i => y (e.symm i))
        (Matrix.of fun i j => pderiv j (f i)).det).coeff 0 = algebraMap K A c := by
      rw [← aevalGtCoeff]
      exact hΔ
    rw [hR, evalEqAeval_12 D w _ η q _ _ (fun v => (y (e.symm v.1)).coeff (v.2 + 1))
      (fun v => by rw [hΔ, ← hdetImpl]; exact hη A _ v) hw, hΔ]
    congr 1
    rw [hQ]
    unfold supportRename
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hAevalIdentity_4 : ∀ P : MvPolynomial (Fin n) K,
        ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev (p := p) K (fun _ : ι => m + 1) y
          (rename (fun i => elimInr_2 m (e.symm i)) P) =
          aeval (fun i => (y (e.symm i)).coeff 0) P := by
      intro P
      rw [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev, aeval_rename]
      rfl
    have h0 : ∀ i, ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev (p := p) K (fun _ : ι => m + 1) y
        (X (elimInr_2 m i)) = (y i).coeff 0 := fun i => by
      rw [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev, aeval_X]
      rfl
    have h1 : ∀ v : ι × Fin m, ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev (p := p) K (fun _ : ι => m + 1) y
        (X (elimInr_6 m v)) = (y v.1).coeff (v.2 + 1) := fun v => by
      rw [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev, aeval_X]
      rfl
    rw [map_mul, map_mul, map_prod, map_prod, hAevalIdentity_4]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, h0]
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [map_pow, h1]
  set N : ℤ := ((n * ((D + 1) * p ^ m) : ℕ) : ℤ) with hN
  set μ : (Fin n × Fin m →₀ ℕ) → (Fin n →₀ ℕ) → ℤ := fun b c' =>
    (c'.sum fun _ e => (e : ℤ) * 1) + b.sum fun v e => (e : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)
    with hμ
  set hLamEqBy_19 := mvPolynomialInProof_622 (fun b c' => μ b c' ≤ N) R with factorialInProof_189
  set mvPolynomialInProof_1064 := mvPolynomialInProof_622 (fun b c' => ¬ μ b c' ≤ N) R with mvPolynomialInProof_1061
  have hsplit : R = hLamEqBy_19 + mvPolynomialInProof_1064 := rEqMvPolynomial _ R
  set U := aevalIdentity p (fun _ : ι => m + 1) K with hU
  set ω : elimInr (fun _ : ι => m + 1) → ℕ := fun v => p ^ v.1.2 with hω
  set u : Fin n → MatrixCoeffCarrier K (m + 1) ι := fun i => (U (e.symm i)).coeff 0 with hu
  set g : Fin n × Fin m → MatrixCoeffCarrier K (m + 1) ι :=
    fun v => (mvPolynomialWittVector p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1) with hg
  have hUbImpl : ∀ i, CoeffCondition_6 p (WeightSubsingletonOrNontrivialTheory.mvPolynomialInProof_97 ω) 0 1 m (U (e.symm i)) ∧
      CoeffCondition_6 p (mvPolynomialInProof_573 ω) 0 (-1) m (U (e.symm i)) := by
    intro i
    constructor <;> intro j hj <;> rw [hU, aevalIdentityEqElimInr_2 m _ (by omega)]
    · exact WeightSubsingletonOrNontrivialTheory.monotoneMvPolynomial_3 ω (le_of_eq (by simp [hω]))
        (WeightSubsingletonOrNontrivialTheory.mvPolynomialMembership_12 (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
    · exact monotoneMvPolynomial_10 ω (le_of_eq (by simp [hω]))
        (mvPolynomialMembership_45 (R := K) ω ⟨(e.symm i, j), (show j < m + 1 by omega)⟩)
  have hFinitePlace_4 : ∀ i, CoeffCondition_6 p (WeightSubsingletonOrNontrivialTheory.mvPolynomialInProof_97 ω) 0 1 m
      (mvPolynomialWittVector p K (fun i => U (e.symm i)) (f i)) := fun i =>
    coeffCondition_28 _ (WeightSubsingletonOrNontrivialTheory.monotoneMvPolynomial_3 ω) hn _ 1 _ (fun i => (hUbImpl i).1) i
  have hCoeffConditionMvPolynomial : ∀ i, CoeffCondition_6 p (mvPolynomialInProof_573 ω) 0 (-1) m
      (mvPolynomialWittVector p K (fun i => U (e.symm i)) (f i)) := fun i =>
    coeffCondition_28 _ (monotoneMvPolynomial_10 ω) hn _ (-1) _ (fun i => (hUbImpl i).2) i
  have hg1 : ∀ v, g v ∈ (WeightSubsingletonOrNontrivialTheory.mvPolynomialInProof_97 (R := K) ω).F ((p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using hFinitePlace_4 v.1 ((v.2 : ℕ) + 1) (by omega)
  have hg2 : ∀ v, g v ∈ (mvPolynomialInProof_573 (R := K) ω).F (-(p : ℤ) ^ ((v.2 : ℕ) + 1)) := fun v => by
    simpa using hCoeffConditionMvPolynomial v.1 ((v.2 : ℕ) + 1) (by omega)
  have hu1 : ∀ i, u i ∈ (WeightSubsingletonOrNontrivialTheory.mvPolynomialInProof_97 (R := K) ω).F 1 := fun i => by
    simpa using (hUbImpl i).1 0 (Nat.zero_le _)
  have hu2 : ∀ i, u i ∈ (mvPolynomialInProof_573 (R := K) ω).F (-1) := fun i => by
    simpa using (hUbImpl i).2 0 (Nat.zero_le _)
  have hK1 : ∀ k : K, algebraMap K (MatrixCoeffCarrier K (m + 1) ι) k ∈ (WeightSubsingletonOrNontrivialTheory.mvPolynomialInProof_97 (R := K) ω).F 0 :=
    fun k => WeightSubsingletonOrNontrivialTheory.supportIffCApplyMem ω k
  have hK2 : ∀ k : K, algebraMap K (MatrixCoeffCarrier K (m + 1) ι) k ∈ (mvPolynomialInProof_573 (R := K) ω).F 0 :=
    fun k => mvPolynomialMembership_46 ω k
  have polynomialCondition_12 : Q ∈ WeightSubsingletonOrNontrivialTheory.addSubgroupMvPolynomial (R := K) ω N := by
    intro b hb
    have h1 := elimInrFinsupp p K ι n e m D q hq htwImpl b hb
    have h2 : Finsupp.weight ω b ≤ n * ((D + 1) * p ^ m) := by
      rw [hω, finsuppEqSum_5]
      calc ∑ l, mapDomainEqDegree p b l ≤ ∑ _l : ι, (D + 1) * p ^ m := Finset.sum_le_sum fun l _ => h1 l
        _ = n * ((D + 1) * p ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_congr e, Fintype.card_fin,
            smul_eq_mul]
    rw [hN]
    exact_mod_cast h2
  have hR0Impl : eval₂ (aeval u).toRingHom g R = algebraMap K _ c ^ (2 * w) * Q := by
    rw [← key _ U, hU, depEqQ]
  have hle : eval₂ (aeval u).toRingHom g hLamEqBy_19 ∈ (WeightSubsingletonOrNontrivialTheory.mvPolynomialInProof_97 (R := K) ω).F N :=
    evalMembership_6 _ (WeightSubsingletonOrNontrivialTheory.monotoneMvPolynomial_3 ω) hK1 u g 1 _ hu1 hg1 _ R N
      fun b _ c' _ hk => hk
  have hEvalEqBy_2 : eval₂ (aeval u).toRingHom g mvPolynomialInProof_1064 ∈ (WeightSubsingletonOrNontrivialTheory.mvPolynomialInProof_97 (R := K) ω).F N := by
    have h : eval₂ (aeval u).toRingHom g mvPolynomialInProof_1064 =
        algebraMap K _ c ^ (2 * w) * Q - eval₂ (aeval u).toRingHom g hLamEqBy_19 := by
      rw [← hR0Impl, hsplit, eval₂_add]
      ring
    rw [h]
    refine sub_mem ?_ hle
    have := (WeightSubsingletonOrNontrivialTheory.mvPolynomialInProof_97 (R := K) ω).mul (hK1 (c ^ (2 * w))) polynomialCondition_12
    rw [zero_add, map_pow] at this
    exact this
  have hEvalEqBy_5 : eval₂ (aeval u).toRingHom g mvPolynomialInProof_1064 ∈ (mvPolynomialInProof_573 (R := K) ω).F (-(N + 1)) := by
    refine evalMembership_6 _ (monotoneMvPolynomial_10 ω) hK2 u g (-1) _ hu2 hg2 _ R _
      fun b _ c' _ hk => ?_
    have h : ((c'.sum fun _ e => (e : ℤ) * -1) +
        b.sum fun v e => (e : ℤ) * -(p : ℤ) ^ ((v.2 : ℕ) + 1)) = -μ b c' := by
      simp only [hμ, Finsupp.sum, mul_neg, mul_one, Finset.sum_neg_distrib]
      ring
    rw [h]
    rw [not_le] at hk
    linarith
  have hEvalIdentity_34 : eval₂ (aeval u).toRingHom g mvPolynomialInProof_1064 = 0 := pEqZero_12 ω hEvalEqBy_2 hEvalEqBy_5
  set P : Pt p ι (idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) ι) fun _ : Unit => m + 1) := fun l =>
    WittVector.map C (U l) + ∑ k : Unit, WittVector.map C ((Matrix.of fun l (_ : Unit) =>
      (a l : WittVector p (MatrixCoeffCarrier K (m + 1) ι))) l k) *
        aevalIdentity p (fun _ : Unit => m + 1) (MatrixCoeffCarrier K (m + 1) ι) k with hP
  set τ := ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev (p := p) K (fun _ : ι => m + 1) P with hτ
  have hFilterIdentity_4 : filterInProof_3 p m U (Matrix.of fun l (_ : Unit) => (a l : WittVector p _)) Q = τ Q := rfl
  set isUnitInProof_125 : Fin n → idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun i => (P (e.symm i)).coeff 0 with hMulDivCancelIdentity_2
  set hSubtypeIdentity : Fin n × Fin m → idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) ι) (fun _ : Unit => m + 1) :=
    fun v => (mvPolynomialWittVector p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) with hLeCeilIdentity
  have hXMembership_2 : ∀ v : elimInr (fun _ : ι => m + 1), τ (X v) = (P v.1.1).coeff v.1.2 := fun v => by
    rw [hτ, ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ev, aeval_X]
  have hcomp : ∀ X', τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      eval₂ (aeval (R := K) isUnitInProof_125).toRingHom hSubtypeIdentity X' := by
    intro X'
    have h := MvPolynomial.eval₂_comp_left τ.toRingHom (aeval (R := K) u).toRingHom g X'
    rw [show τ (eval₂ (aeval (R := K) u).toRingHom g X') =
      τ.toRingHom (eval₂ (aeval (R := K) u).toRingHom g X') from rfl, h]
    congr 1
    · refine RingHom.ext fun P' => ?_
      change τ (aeval u P') = aeval isUnitInProof_125 P'
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2
      funext i
      change τ ((aevalIdentity p (fun _ : ι => m + 1) K (e.symm i)).coeff 0) = (P (e.symm i)).coeff 0
      rw [aevalIdentityEqElimInr_2 m _ (Nat.succ_pos m)]
      exact hXMembership_2 ⟨(e.symm i, 0), Nat.succ_pos m⟩
    · funext v
      change τ.toRingHom ((mvPolynomialWittVector p K (fun i => U (e.symm i)) (f v.1)).coeff (v.2 + 1)) = _
      rw [← WittVector.map_coeff, wittVectorIdentity_124 τ]
      refine coeffIdentity_44 m _ _ (fun i j hj => ?_) _ _ (by omega)
      rw [WittVector.map_coeff, hU, aevalIdentityEqElimInr_2 m _ (by omega)]
      exact hXMembership_2 _
  have hEvalEqHcomp : eval₂ (aeval (R := K) isUnitInProof_125).toRingHom hSubtypeIdentity mvPolynomialInProof_1064 = 0 := by rw [← hcomp, hEvalIdentity_34, map_zero]
  have hε : algebraMap K _ c ^ (2 * w) * τ Q = eval₂ (aeval (R := K) isUnitInProof_125).toRingHom hSubtypeIdentity hLamEqBy_19 := by
    rw [key _ P, hsplit, eval₂_add, hEvalEqHcomp, add_zero]
  set elimInr_91 : elimInr (fun _ : Unit => m + 1) → ℕ := fun v => p ^ v.1.2 with elimInr_92
  set Ψ := WeightSubsingletonOrNontrivialTheory.mvPolynomialInProof_97 (R := MatrixCoeffCarrier K (m + 1) ι) elimInr_91 with hΨ
  have monotoneInProof_93 : Monotone Ψ.F := WeightSubsingletonOrNontrivialTheory.monotoneMvPolynomial_3 elimInr_91
  have hPb : ∀ l, CoeffCondition_6 p Ψ 0 1 m (P l) := by
    intro l
    refine CoeffCondition_6.add monotoneInProof_93 (fun j _ => ?_) (CoeffCondition_6.mprInProof monotoneInProof_93 fun k _ => ?_)
    · rw [WittVector.map_coeff]
      exact monotoneInProof_93 (by positivity) (WeightSubsingletonOrNontrivialTheory.supportIffCApplyMem elimInr_91 _)
    · have h1 : CoeffCondition_6 p Ψ 0 1 m (aevalIdentity p (fun _ : Unit => m + 1) (MatrixCoeffCarrier K (m + 1) ι) k) := by
        intro j hj
        rw [aevalIdentityEqElimInr_2 m _ (show j < m + 1 by omega)]
        exact monotoneInProof_93 (le_of_eq (by simp [elimInr_92]))
          (WeightSubsingletonOrNontrivialTheory.mvPolynomialMembership_12 elimInr_91 ⟨(k, j), (show j < m + 1 by omega)⟩)
      have h0 := (coeffConditionWittVector Ψ monotoneInProof_93 m (a l)).mul monotoneInProof_93 h1
      rw [zero_add] at h0
      simpa [Matrix.of_apply, map_natCast] using h0
  have hZeroLeIdentity_6 : ∀ i, isUnitInProof_125 i ∈ Ψ.F 1 := fun i => by simpa using hPb (e.symm i) 0 (Nat.zero_le _)
  have hValueNonneg_77 : ∀ k : K, algebraMap K (idealMvPowerSeries (MatrixCoeffCarrier K (m + 1) ι) fun _ : Unit => m + 1) k ∈ Ψ.F 0 :=
    fun k => by rw [MvPolynomial.algebraMap_apply]; exact WeightSubsingletonOrNontrivialTheory.supportIffCApplyMem elimInr_91 _
  have hPowEqBy_200 : ∀ v, hSubtypeIdentity v ∈ Ψ.F (if v.1 = z then (p : ℤ) ^ ((v.2 : ℕ) + 1) else 0) := by
    intro v
    split_ifs with hvImpl
    · have h : mvPolynomialWittVector p K (fun i => P (e.symm i)) (f v.1) = P (e.symm z) := by
        rw [hvImpl, hf]
        simp [mvPolynomialWittVector_11, mvPolynomialWittVector, hz]
      change (mvPolynomialWittVector p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h]
      simpa using hPb (e.symm z) ((v.2 : ℕ) + 1) (by omega)
    · have h : mvPolynomialWittVector p K (fun i => P (e.symm i)) (f v.1) = WittVector.map C
          ((a (e.symm z) : WittVector p (MatrixCoeffCarrier K (m + 1) ι)) * U (e.symm v.1) -
            (a (e.symm v.1) : WittVector p (MatrixCoeffCarrier K (m + 1) ι)) * U (e.symm z)) := by
        rw [hf]
        simp only [mvPolynomialWittVector_11, ← hz, hvImpl, ite_false, mvPolynomialWittVector, coe_eval₂Hom, eval₂_X,
          map_natCast, hP, map_sub, map_mul, Function.comp_apply, Finset.univ_unique,
          Finset.sum_singleton, Matrix.of_apply]
        ring
      change (mvPolynomialWittVector p K (fun i => P (e.symm i)) (f v.1)).coeff (v.2 + 1) ∈ _
      rw [h, WittVector.map_coeff]
      exact WeightSubsingletonOrNontrivialTheory.supportIffCApplyMem elimInr_91 _
  have hbound : eval₂ (aeval (R := K) isUnitInProof_125).toRingHom hSubtypeIdentity hLamEqBy_19 ∈
      Ψ.F (N - ((n - 1) * (L * p ^ m) : ℕ)) := by
    refine evalMembership_6 Ψ monotoneInProof_93 hValueNonneg_77 isUnitInProof_125 hSubtypeIdentity 1 _ hZeroLeIdentity_6 hPowEqBy_200 _ R _ fun b hb c' _ hk => ?_
    have hallImpl : ∀ i, L * p ^ m ≤ Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
      intro i
      by_contra hlt
      exact (mem_support_iff.1 hb) (hvan b ⟨i, not_le.1 hlt⟩)
    have hsum : Finsupp.weight (mvPolynomialWittVector_3 p z) b + (n - 1) * (L * p ^ m) ≤
        ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      refine Nat.add_le_add_left ?_ _
      calc (n - 1) * (L * p ^ m) = ∑ _i ∈ Finset.univ.erase z, L * p ^ m := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hallImpl i
    have hsum' : (Finsupp.weight (mvPolynomialWittVector_3 p z) b : ℤ) + ((n - 1) * (L * p ^ m) : ℕ) ≤
        ∑ i, (Finsupp.weight (mvPolynomialWittVector_3 p i) b : ℤ) := by exact_mod_cast hsum
    rw [← finsuppEqSum_7]
    rw [hμ] at hk
    simp only at hk
    rw [← finsuppEqSum_16] at hk
    linarith
  intro I hI
  rw [hFilterIdentity_4] at hI
  have hNeInProof : (eval₂ (aeval (R := K) isUnitInProof_125).toRingHom hSubtypeIdentity hLamEqBy_19).coeff I ≠ 0 := by
    rw [← hε, MvPolynomial.algebraMap_apply, ← map_pow, coeff_C_mul]
    refine mul_ne_zero (pow_ne_zero _ ?_) (mem_support_iff.1 hI)
    exact (map_ne_zero_iff _ (algebraMap K (MatrixCoeffCarrier K (m + 1) ι)).injective).2 hc0
  have hmem := hbound I (mem_support_iff.2 hNeInProof)
  have hFinsuppIdentity_4 : Finsupp.weight elimInr_91 I = mapDomainEqDegree p I () := by
    rw [elimInr_92, finsuppEqSum_5]
    simp
  rw [hFinsuppIdentity_4, hN] at hmem
  push_cast at hmem ⊢
  linarith

end Arithmetic.FixedDegree
