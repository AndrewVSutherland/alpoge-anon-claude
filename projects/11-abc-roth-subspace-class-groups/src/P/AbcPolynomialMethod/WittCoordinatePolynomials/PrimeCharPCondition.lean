import P.AbcPolynomialMethod.WittCoordinatePolynomials.WittVector
import P.AbcPolynomialMethod.Specialization.Preimage

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittVectorCharPTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Weight

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def depInProof_2 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : ProjectiveVarietiesCondition dep) : ℕ :=
  Finsupp.weight (fun v : elimInr dep => p ^ v.1.2) I

omit [Fact p.Prime] in
theorem powIdentity_39 {ι : Type} (I : ProjectiveVarietiesCondition fun _ : ι => n) :
    asIdealEqP p 1 I = (depInProof_2 p I : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  simp only [asIdealEqP, depInProof_2, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natDegreeBound, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem depLePow_2 {ι : Type} (hn : 0 < n) {I : ProjectiveVarietiesCondition fun _ : ι => n} {k : ℕ}
    (h : asIdealEqP p 1 I ≤ k) : depInProof_2 p I ≤ p ^ (n - 1) * k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [powIdentity_39, pow_succ, div_mul_eq_div_div_swap, div_self hp.ne',
    ← div_eq_mul_one_div, div_le_iff₀ (by positivity)] at h
  rw [Nat.add_sub_cancel]
  exact_mod_cast h.trans_eq (mul_comm _ _)

def depInProof_67 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) :
    Finset (ProjectiveVarietiesCondition dep) :=
  (depBound_4 (p := p) (dep := dep) b).toFinset

def depInProof_81 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) :
    Finset (ProjectiveVarietiesCondition dep) :=
  (depInProof_67 p dep t).filter fun I => asIdealEqP p 1 I < t

theorem depIff_4 {ι : Type} [Finite ι] {dep : ι → ℕ} {b : ℝ} {I : ProjectiveVarietiesCondition dep} :
    I ∈ depInProof_67 p dep b ↔ asIdealEqP p 1 I ≤ b := by
  rw [depInProof_67, Set.Finite.mem_toFinset]
  rfl

theorem depIff_5 {ι : Type} [Finite ι] {dep : ι → ℕ} {t : ℝ} {I : ProjectiveVarietiesCondition dep} :
    I ∈ depInProof_81 p dep t ↔ asIdealEqP p 1 I < t := by
  rw [depInProof_81, Finset.mem_filter, depIff_4]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

end Weight

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem aEqZero_6 {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  exact (ite_ne_right_iff.1 h).1.symm

theorem depEqZero_4 (ω : ι → ℝ) : asIdealEqP p ω (0 : ProjectiveVarietiesCondition dep) = 0 := by
  rw [asIdealEqP, map_zero]

theorem addIdentity_99 (ω : ι → ℝ) (a b : ProjectiveVarietiesCondition dep) : asIdealEqP p ω (a + b) = asIdealEqP p ω a + asIdealEqP p ω b := by
  rw [asIdealEqP, asIdealEqP, asIdealEqP, map_add]

theorem finsuppEqDep (v : elimInr dep) : asIdealEqP p 1 (Finsupp.single v 1) = natDegreeBound p v := by
  simp [asIdealEqP, Finsupp.weight_apply]

variable [Fact p.Prime]

theorem depMembership_5 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω γ :=
  depIffSupport.2 fun a ha => by rwa [aEqZero_6 ha, depEqZero_4]

theorem depMemSubmoduleDep_15 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : idealMvPowerSeries K dep) ∈ submoduleDep_3 p dep K ω γ :=
  depIffSupport_3.2 fun a ha => by rwa [aEqZero_6 ha, depEqZero_4]

theorem depMembership_2 {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω γ := by
  simpa using depMembership_5 (1 : K) hγ

theorem depMemSubmoduleDep_6 {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep_3 p dep K ω γ := by
  simpa using depMemSubmoduleDep_15 (1 : K) hγ

theorem depMembership_6 [Nontrivial K] {γ : ℝ} (v : elimInr dep) (h : natDegreeBound p v ≤ γ) :
    (X v : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 γ :=
  depIffSupport.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, finsuppEqDep]

theorem depMemSubmoduleDep_14 [Nontrivial K] {γ : ℝ} (v : elimInr dep) (h : γ ≤ natDegreeBound p v) :
    (X v : idealMvPowerSeries K dep) ∈ submoduleDep_3 p dep K 1 γ :=
  depIffSupport_3.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rwa [ha, finsuppEqDep]

theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDep p dep K ω γ ≤ submoduleDep p dep K ω γ' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem submoduleDepBound_3 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : submoduleDep_3 p dep K ω γ ≤ submoduleDep_3 p dep K ω γ' :=
  fun _ hQ => depIffSupport_3.2 fun a ha => h.trans (depIffSupport_3.1 hQ a ha)

end Degrees

section Filtration

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def depInProof_62 {ι : Type} (ω : ι → ℝ) (u : ℝ) : WittVectorDegrees.MulCompatibleAddSubgroups (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) where
  F x := (submoduleDep p _ K ω (x * u)).toAddSubgroup
  one := by
    change (1 : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) ∈ submoduleDep p _ K ω (((0 : ℤ) : ℝ) * u)
    rw [Int.cast_zero, zero_mul, ← C_1]
    exact (mem_restrictSupport_iff K).2 fun a ha => by
      rw [aEqZero_6 ha, Set.mem_ofPred_eq, depEqZero_4]
  mul {x y A B} hA hB := by
    classical
    change A * B ∈ submoduleDep p _ K ω (((x + y : ℤ) : ℝ) * u)
    refine (mem_restrictSupport_iff K).2 fun c hc => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul A B hc)
    rw [Set.mem_ofPred_eq, addIdentity_99, Int.cast_add, add_mul]
    exact add_le_add ((mem_restrictSupport_iff K).1 hA ha) ((mem_restrictSupport_iff K).1 hB hb)

variable {p K n}

omit [Fact p.Prime] in
theorem depIffSubmoduleDep {ι : Type} {ω : ι → ℝ} {u : ℝ} {x : ℤ}
    {A : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι} :
    A ∈ (depInProof_62 p K n ω u).F x ↔ A ∈ submoduleDep p _ K ω (x * u) := Iff.rfl

theorem monotoneDep_3 {ι : Type} (ω : ι → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Monotone (depInProof_62 p K n ω u).F :=
  fun _ _ hxy _ hA => depBound (mul_le_mul_of_nonneg_right (Int.cast_le.mpr hxy) hu) hA

end Filtration

section System

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def supportCoeff_9 {ζ : Type} (k : ℕ) (R : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ζ) :
    SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((aevalIdentity p (fun _ : Option ζ => n) K none).coeff 0 ^
      (n * (p ^ (n - 1) * k - depInProof_2 p a)) *
    ev K _ (fun w => aevalIdentity p (fun _ : Option ζ => n) K (some w) *
      wittVector_45 n (aevalIdentity p (fun _ : Option ζ => n) K none)) (monomial a 1))

def submoduleInProof_200 {ι κ : Type} (w : ℝ) (r : Pt p κ (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)) :
    Submodule K (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) :=
  (submoduleDep_2 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable {α β : Type} (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def wittVector_43 : WittVector p (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β)) :=
  SharpInequalityReduction.mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) den

def mvPolynomialInProof_89 : Pt p (α ⊕ β) (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β)) :=
  Sum.elim 0 fun l =>
    SharpInequalityReduction.aevalIdentityInl_5 p K n den num l * -wittVector_45 n (wittVector_43 p K n den)

def depLinearMap [Finite α] [Finite β] (t : ℕ) :
    SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β) →ₗ[K] SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β) :=
  ∑ I ∈ depInProof_81 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((wittVector_43 p K n den).coeff 0 ^
        (n * (p ^ (n - 1) * t - depInProof_2 p I)) *
      ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1)) ∘ₗ D p K I

omit [CharP K p] in
theorem denEqDep [Finite α] [Finite β] (t : ℕ)
    (A : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β)) :
    depLinearMap p K n den num t A =
      ∑ I ∈ depInProof_81 p (fun _ : α ⊕ β => n) t, D p K I A *
        ((wittVector_43 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - depInProof_2 p I)) *
          ev K _ (mvPolynomialInProof_89 p K n den num) (monomial I 1)) := by
  simp [depLinearMap, LinearMap.sum_apply, mul_assoc]

def submoduleInProof_193 {ι : Type} (T : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι →ₗ[K] SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)
    (θ a : ℕ) (P : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) :
    Submodule K (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) :=
  Submodule.span K
    {x | ∃ I : ProjectiveVarietiesCondition fun _ : ι => n, asIdealEqP p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

end System

def arithmeticSubmoduleMatrix_29 (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def explicitBounds_108 (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def maximalIdealAsIdeal (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def explicitBounds_110 (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def explicitBounds_102 (n k θ a : ℕ) : ℕ :=
  (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def explicitBounds_106 (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def PrimeCharPCondition_115 (S N₁ κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι]
      (dep : ι → ℕ) (Q : idealMvPowerSeries K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 →
      Q ∈ submoduleDep_2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
        grpOver p dep K h ∈ idealDep p (2 * S) Q

end ExplicitBounds.WittVectorCharPTheory
