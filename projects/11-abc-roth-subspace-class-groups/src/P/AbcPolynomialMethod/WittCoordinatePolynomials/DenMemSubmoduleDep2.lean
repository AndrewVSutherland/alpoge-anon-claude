import P.AbcPolynomialMethod.WittCoordinatePolynomials.DenMemSubmoduleDep
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInr

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittVectorCharPTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

omit [CharP K p] [Finite α] [Finite β] in
private theorem denEqZero {I : ProjectiveVarietiesCondition fun _ : α ⊕ β => n}
    {v : elimInr fun _ : α ⊕ β => n} (hvImpl : v ∈ I.support) {a : α} (ha : v.1.1 = .inl a) :
    ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1) = 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_eq_zero hvImpl ?_
  rw [ha]
  simp [mvPolynomialInProof_89, Finsupp.mem_support_iff.1 hvImpl]

omit [CharP K p] in
private theorem pullEqZero (N : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n α) {J : ProjectiveVarietiesCondition fun _ : α ⊕ β => n}
    {v : elimInr fun _ : α ⊕ β => n} (hvImpl : v ∈ J.support) {l : β} (hl : v.1.1 = .inr l) :
    D p K J (SharpInequalityReduction.preimageImpl p K n .inl N) = 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let ω : α ⊕ β → ℝ := Sum.elim 0 1
  have hω : ∀ x, 0 ≤ ω x := by rintro (_ | _) <;> simp [ω]
  have hN : SharpInequalityReduction.preimageImpl p K n .inl N ∈ submoduleDep p _ K ω 0 := by
    rw [pullEqRename]
    exact renameMembership p K Sum.inl_injective ω 0
      (depIffSupport.2 fun a _ => by simp [ω, asIdealEqP, Finsupp.weight_apply])
  have hJImpl : 0 < asIdealEqP p ω J := by
    rw [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_pos' (fun u _ => smul_nonneg (Nat.zero_le _)
      (mul_nonneg (hω _) (valuePos_16 u).le)) ⟨v, hvImpl, ?_⟩
    rw [hl]
    exact smul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hvImpl))
      (by simpa [ω] using valuePos_16 v)
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  linarith [depIffSupport.1 (depMembership J hN) a ha, degreeNonneg (p := p) hω a]

theorem denEqPreimage (t : ℕ) (N : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n α) (A :
    SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β)) :
    depLinearMap p K n den num t (SharpInequalityReduction.preimageImpl p K n .inl N * A) =
      SharpInequalityReduction.preimageImpl p K n .inl N * depLinearMap p K n den num t A := by
  classical
  rw [denEqDep, denEqDep, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : ∃ v ∈ I.support, ∃ a, v.1.1 = .inl a
  · obtain ⟨v, hvImpl, a, ha⟩ := hI
    simp [denEqZero den num hvImpl ha]
  simp only [not_exists, not_and] at hI
  rw [← mul_assoc, mulEqHasAntidiagonal, Finset.sum_eq_single (0, I), depEqOne, Module.End.one_apply]
  · dsimp only
    ring
  · rintro ⟨J, J'⟩ hq hNeInProof
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    obtain ⟨v, hvImpl⟩ : J.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      simp_all
    have hSupportEqBy_2 : v ∈ I.support := by
      simp only [← hq, Finsupp.mem_support_iff, Finsupp.add_apply] at hvImpl ⊢
      omega
    rcases h : v.1.1 with a | l
    · exact absurd h (hI v hSupportEqBy_2 a)
    · rw [pullEqZero N hvImpl h, zero_mul]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)) h

theorem denIdentity_9 {t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    depLinearMap p K n den num t 1 = SharpInequalityReduction.aevalIdentityInl_4 p K n (β := β) den ^ (n * t) :=
        by
  classical
  rw [denEqDep, Finset.sum_eq_single 0]
  · simp only [depEqOne, Module.End.one_apply, depInProof_2, map_zero, Nat.sub_zero, ← one_def,
      map_one, mul_one, one_mul, SharpInequalityReduction.aevalIdentityInl_4, wittVector_43, ← pow_mul]
    ring_nf
  · intro I _ hI
    simp [pderivIdentity_2, coeff_one, Ne.symm hI]
  · intro h
    exact absurd (depIff_5.2 (by rw [depEqZero_4]; exact_mod_cast ht)) h

omit [CharP K p] in
private theorem monomialMemDep_4 {ι κ : Type} {τ : ι → ℝ} (z : Pt p κ (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n
    ι)) (a : ℝ)
    (hz : ∀ v : elimInr fun _ : κ => n, (z v.1.1).coeff v.1.2 ∈ submoduleDep p _ K τ (a * natDegreeBound p v))
    (I : ProjectiveVarietiesCondition fun _ : κ => n) : ev K _ z (monomial I 1) ∈ submoduleDep p _ K τ (a * asIdealEqP p 1 I) := by
  classical
  have key (s : Finset (elimInr fun _ : κ => n)) : ∏ v ∈ s, (z v.1.1).coeff v.1.2 ^ I v ∈
      submoduleDep p _ K τ (∑ v ∈ s, (I v : ℝ) * (a * natDegreeBound p v)) := by
    induction s using Finset.induction_on with
    | empty => simpa using depMembership_2 (p := p) (K := K) (ω := τ) le_rfl
    | insert v s hvImpl ih =>
      rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
      exact mulMemDep (powMemDep (hz v) _) ih
  have e : a * asIdealEqP p 1 I = ∑ v ∈ I.support, (I v : ℝ) * (a * natDegreeBound p v) := by
    simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact key _

omit [Finite α] [Finite β] in
private theorem mvPolynomialMemSubmoduleDep_6 {c : ℕ} (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (v : elimInr fun _ : α ⊕ β => n) :
    (mvPolynomialInProof_89 p K n den num v.1.1).coeff v.1.2 ∈ submoduleDep p _ K τ (t₀ * (n * c + 1) * natDegreeBound p v) := by
  have hvImpl : v.1.2 < n := v.2
  rcases h : v.1.1 with a | l
  · simp [mvPolynomialInProof_89]
  let u : ℝ := t₀ * p / (p : ℝ) ^ n
  have hrel : WittVectorDegrees.AnalyticAtCondition (depInProof_62 p K n τ u) ((c : ℤ) + 1) (n - 1)
      (SharpInequalityReduction.aevalIdentityInl_5 p K n den num l) := by
    intro j hj
    have hb := denMemSubmoduleDep_2 (n := n) den num hden hnum ht₀ hτ l (j := j) (by omega)
    rw [depIffSubmoduleDep]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hinv : WittVectorDegrees.AnalyticAtCondition (depInProof_62 p K n τ u) (((n : ℤ) - 1) * c) (n - 1)
      (-wittVector_45 n (wittVector_43 p K n (β := β) den)) := by
    intro j hj
    have hb := coeffMemSubmoduleDep_10
      (fun j hj => denCoeff (n := n) den hden ht₀ hτ hj) (j := j) (by omega)
    rw [depIffSubmoduleDep]
    convert hb using 2
    simp only [u]
    push_cast
    ring
  have hb := WittVectorDegrees.AnalyticAtCondition.mul hrel hinv v.1.2 (by omega)
  rw [depIffSubmoduleDep] at hb
  simp only [mvPolynomialInProof_89, Sum.elim_inr]
  convert hb using 2
  simp only [u, natDegreeBound]
  push_cast
  ring

theorem denMemSubmoduleDep {c t : ℕ} (hn : 0 < n) (hden : den.totalDegree ≤ c)
    (hnum : ∀ l, (num l).totalDegree ≤ c) {τ : α ⊕ β → ℝ} {t₀ γ : ℝ} {A : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n
        (α ⊕ β)}
    (ht₀ : 0 ≤ t₀) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (hA : A ∈ submoduleDep p _ K τ γ) :
    depLinearMap p K n den num t A ∈ submoduleDep p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ)) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [denEqDep]
  refine Submodule.sum_mem _ fun I hI => ?_
  have hd := depIff_5.1 hI
  have hL := depLePow_2 hn hd.le
  have hDenCoeffIdentity := powMemDep (denCoeff den hden ht₀ hτ hn)
    (n * (p ^ (n - 1) * t - depInProof_2 p I))
  have hDenIdentity_5 := monomialMemDep_4 (mvPolynomialInProof_89 p K n den num) (t₀ * (n * c + 1))
    (mvPolynomialMemSubmoduleDep_6 den num hden hnum ht₀ hτ) I
  refine depBound ?_ (mulMemDep (depMembership I hA) (mulMemDep hDenCoeffIdentity hDenIdentity_5))
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpn : ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
    rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn,
      div_self (pow_ne_zero _ hp.ne')]
  have hdegImpl := powIdentity_39 (p := p) I
  have he : ((n * (p ^ (n - 1) * t - depInProof_2 p I) : ℕ) : ℝ) *
      (t₀ * c * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = n * t₀ * c * (t - asIdealEqP p 1 I) := by
    rw [Nat.cast_mul, Nat.cast_sub hL, Nat.cast_mul, zero_add, pow_one, hdegImpl]
    linear_combination (n * t₀ * c * t) * hpn
  rw [he]
  have h1 : t₀ * asIdealEqP p 1 I ≤ t₀ * t := mul_le_mul_of_nonneg_left hd.le ht₀
  have h2 : 0 ≤ t₀ * c * t := by positivity
  have h3 := degreeNonneg (p := p) (fun l => (hτ l).1) I
  push_cast
  nlinarith

end ExplicitBounds.WittVectorCharPTheory
