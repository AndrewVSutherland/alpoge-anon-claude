import P.AbcPolynomialMethod.WittCoordinatePolynomials.PrimeCharPCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialSubmodule

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittVectorCharPTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ}

section relationsInProof_5

omit [CharP K p] in
private theorem powIdentity_558 (hn : 1 ≤ n) (γ : ℝ) (x : ℤ) (i : ℕ) :
    ((x * (p : ℤ) ^ i : ℤ) : ℝ) * (γ / (p : ℝ) ^ (n - 1)) =
      x * γ * ((p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

omit [CharP K p] in
private theorem depInProof_110 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)} (hn : 1 ≤ n)
    (hD : ∀ j < n, D.coeff j ∈ submoduleDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_62 p K n ω (γ / (p : ℝ) ^ (n - 1))) ((n : ℤ) - 1) (n - 1)
      (wittVector_45 n D) := by
  refine wittVector_66 n fun i hi => ?_
  rw [depIffSubmoduleDep, powIdentity_558 hn, Int.cast_one, one_mul]
  exact hD i (by omega)

omit [CharP K p] in
private theorem aMemSubmoduleDep_4 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {A : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι} {j : ℕ} (hj : j < n)
    (h : A ∈ (depInProof_62 p K n ω (γ / (p : ℝ) ^ (n - 1))).F (((n : ℤ) - 1) * (p : ℤ) ^ j)) :
    A ∈ submoduleDep p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  rwa [depIffSubmoduleDep, powIdentity_558 (by omega), Int.cast_sub, Int.cast_natCast,
    Int.cast_one] at h

omit [CharP K p] in
theorem coeffMemSubmoduleDep_22 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ submoduleDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (wittVector_45 n D).coeff j ∈
      submoduleDep p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  aMemSubmoduleDep_4 hj
    (depInProof_110 (by omega) hD j (by omega))

omit [CharP K p] in
theorem coeffMemSubmoduleDep_10 {ι : Type} {ω : ι → ℝ} {γ : ℝ}
    {D : WittVector p (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)}
    (hD : ∀ j < n, D.coeff j ∈ submoduleDep p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)))
    {j : ℕ} (hj : j < n) :
    (-wittVector_45 n D).coeff j ∈
      submoduleDep p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  aMemSubmoduleDep_4 hj
    ((depInProof_110 (by omega) hD).existsCharZeroIsAlgClosed j (by omega))

end relationsInProof_5

section Relations

omit [CharP K p] in
private theorem depGt_9 {ι : Type} {τ : ι → ℝ} {t₀ : ℝ} (hτ : ∀ l, τ l ≤ t₀)
    (l : ι) {m : ℕ} (hm : m < n) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_62 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 m
      (aevalIdentity p (fun _ : ι => n) K l) := by
  intro j hj
  have hjn : j < n := hj.trans_lt hm
  let v : elimInr fun _ : ι => n := ⟨(l, j), hjn⟩
  have hX : (aevalIdentity p (fun _ : ι => n) K l).coeff j = X v := DepWittVectorTheory.aevalIdentityEqZero v
  rw [depIffSubmoduleDep, hX]
  refine depIffSupport.2 fun a ha => ?_
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  rw [asIdealEqP, Finsupp.weight_single, one_smul]
  calc τ l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ t₀ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right (hτ l) (by positivity)
    _ = ((1 * (p : ℤ) ^ j : ℤ) : ℝ) * (t₀ * p / (p : ℝ) ^ n) := by
        push_cast
        ring

omit [CharP K p] in
private theorem algebraMapMemDep_4 {ι : Type} (τ : ι → ℝ) (u : ℝ) (r : K) :
    algebraMap K (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) r ∈ (depInProof_62 p K n τ u).F 0 := by
  rw [depIffSubmoduleDep, Int.cast_zero, zero_mul, MvPolynomial.algebraMap_eq]
  exact depMembership_5 r le_rfl

omit [CharP K p] in
private theorem coeEvalEval {σ S : Type} [CommRing S] [Algebra K S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S}
    (hΦ : Monotone Φ.F) (hK : ∀ r : K, algebraMap K S r ∈ Φ.F 0) {m : ℕ}
    {x : σ → WittVector p S} (hx : ∀ i, WittVectorDegrees.AnalyticAtCondition Φ 1 m (x i))
    {P : MvPolynomial σ (WittVector p K)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    WittVectorDegrees.AnalyticAtCondition Φ e m (SharpInequalityReduction.mvPolynomialWittVector p K x P) := by
  rw [SharpInequalityReduction.mvPolynomialWittVector, coe_eval₂Hom, eval₂_eq]
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun a ha => ?_
  refine ((WittVectorDegrees.AnalyticAtCondition.coeffEqSupport hK (P.coeff a)).mul (finsuppGtPow _ x a fun i _ => hx i)).mono hΦ ?_
  rw [zero_add, mul_one, Nat.cast_le]
  exact (le_totalDegree ha).trans hP

omit [Fact p.Prime] [CharP K p] in
private theorem aMemSubmoduleDep_2 {ι : Type} {τ : ι → ℝ} {t₀ y : ℝ} {x : ℤ}
    (hx : (x : ℝ) = y) {j : ℕ} {A : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι}
    (h : A ∈ (depInProof_62 p K n τ (t₀ * p / (p : ℝ) ^ n)).F (x * (p : ℤ) ^ j)) :
    A ∈ submoduleDep p _ K τ (t₀ * y * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  subst hx
  rw [depIffSubmoduleDep] at h
  convert h using 2
  push_cast
  ring

variable {α β : Type}

omit [CharP K p] in
theorem denCoeff (den : MvPolynomial α (WittVector p K)) {c : ℕ}
    {τ : α ⊕ β → ℝ} {t₀ : ℝ} (hden : den.totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) {j : ℕ} (hj : j < n) :
    (wittVector_43 p K n (β := β) den).coeff j ∈
      submoduleDep p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) :=
  aMemSubmoduleDep_2 (Int.cast_natCast c)
    (coeEvalEval (monotoneDep_3 τ (by positivity)) (algebraMapMemDep_4 τ _)
      (fun a => depGt_9 (fun l => (hτ l).2) (.inl a) hj) hden j le_rfl)

omit [CharP K p] in
theorem denMemSubmoduleDep_2 (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) {c : ℕ} {τ : α ⊕ β → ℝ} {t₀ : ℝ}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (ht₀ : 0 ≤ t₀)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (l : β) {j : ℕ} (hj : j < n) :
    (SharpInequalityReduction.aevalIdentityInl_5 p K n den num l).coeff j ∈
      submoduleDep p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
  have hΦ : Monotone (depInProof_62 p K n τ (t₀ * p / (p : ℝ) ^ n)).F :=
    monotoneDep_3 τ (by positivity)
  have huni : ∀ l, WittVectorDegrees.AnalyticAtCondition (depInProof_62 p K n τ (t₀ * p / (p : ℝ) ^ n)) 1 j
      (aevalIdentity p (fun _ : α ⊕ β => n) K l) := fun l =>
    depGt_9 (fun l => (hτ l).2) l hj
  have hK := algebraMapMemDep_4 (p := p) (K := K) (n := n) τ (t₀ * p / (p : ℝ) ^ n)
  have hProdEqDerivation := coeEvalEval hΦ hK (fun a => huni (.inl a)) hden
  have hDerivationEqAeval := coeEvalEval hΦ hK (fun a => huni (.inl a)) (hnum l)
  have hrel : WittVectorDegrees.AnalyticAtCondition (depInProof_62 p K n τ (t₀ * p / (p : ℝ) ^ n)) ((c : ℤ) + 1) j
      (SharpInequalityReduction.aevalIdentityInl_5 p K n den num l) := by
    simp only [SharpInequalityReduction.aevalIdentityInl_5, sub_eq_add_neg]
    exact (hProdEqDerivation.mul (huni (.inr l))).add (hDerivationEqAeval.existsCharZeroIsAlgClosed.mono hΦ (by omega))
  exact aMemSubmoduleDep_2 (by norm_num) (hrel j le_rfl)

end Relations

end ExplicitBounds.WittVectorCharPTheory
