module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.AvoidsCenters
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination.SingletonMulSingletonHomMonomialTheory
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

theorem jEqPow {p : ℕ} [Fact p.Prime] {R σ : Type} [CommRing R] [CharP R p] (k : ℕ)
    (Y : MvPolynomial σ R) {J : σ →₀ ℕ} (h : (Y ^ p ^ k).coeff J ≠ 0) : ∃ m, J = p ^ k • m := by
  classical
  rw [Y.as_sum, sum_pow_char_pow] at h
  simp only [monomial_pow, coeff_sum, coeff_monomial] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : p ^ k • m = J
  · exact ⟨m, e.symm⟩
  · exact absurd (if_neg e) hm

theorem mulBoundInProof_229 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem valueNonneg_32 (a : ProjectiveVarietiesCondition fun _ : ι => n) : 0 ≤ asIdealEqP p 1 a :=
  degreeNonneg (fun _ => zero_le_one) a

theorem powIdentity_333 (hn : 0 < n) (j : ℕ) :
    (p : ℝ) ^ (n - 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) = (p : ℝ) ^ j := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [e, pow_succ, mul_div_assoc', div_eq_iff (mul_ne_zero (pow_ne_zero _ hp0) hp0)]
  ring

theorem oneLePow_15 (hn : 0 < n) {m : ProjectiveVarietiesCondition fun _ : ι => n} (hm : m ≠ 0) :
    1 ≤ (p : ℝ) ^ (n - 1) * asIdealEqP p 1 m := by
  obtain ⟨v, hvImpl⟩ : ∃ v, m v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm (Finsupp.ext h)
  have hle : Finsupp.single v 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hvImpl)
  have hs : asIdealEqP p 1 (Finsupp.single v 1 : ProjectiveVarietiesCondition fun _ : ι => n) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n := by
    simp [asIdealEqP, Finsupp.weight_single, natDegreeBound]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [← add_tsub_cancel_of_le hle, mLeAdd, hs, mul_add, powIdentity_333 hn]
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ v.1.2 := one_le_pow₀ hp1
  have h2 : 0 ≤ (p : ℝ) ^ (n - 1) * asIdealEqP p 1 (m - Finsupp.single v 1) :=
    mul_nonneg (pow_nonneg (by linarith) _) (valueNonneg_32 _)
  linarith

theorem oneBound_129 [CharP K p] (hn : 0 < n) (Z : idealMvPowerSeries K fun _ : ι => n) {J : ProjectiveVarietiesCondition fun _ : ι => n}
    (hJImpl : J ≠ 0) (h : D p K J (Z ^ p ^ (n - 1)) ≠ 0) : 1 ≤ asIdealEqP p 1 J := by
  rw [pderivIdentity_2, map_pow] at h
  obtain ⟨m, rfl⟩ := jEqPow (n - 1) _ h
  have hm : m ≠ 0 := by
    rintro rfl
    exact hJImpl (smul_zero _)
  have e : asIdealEqP p 1 (p ^ (n - 1) • m) = (p : ℝ) ^ (n - 1) * asIdealEqP p 1 m := by
    rw [asIdealEqP, map_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [e]
  exact oneLePow_15 hn hm

theorem depBound_9 {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDep p (fun _ : ι => n) K 1 γ ≤ submoduleDep p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem evalMemTotalDegree_2 {σ : Type} (φ : WittVector p K →+* idealMvPowerSeries K fun _ : ι => n)
    (hφ : ∀ a, φ a ∈ submoduleDep p (fun _ : ι => n) K 1 0) (x : σ → idealMvPowerSeries K fun _ : ι => n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ l, x l ∈ submoduleDep p (fun _ : ι => n) K 1 δ) (F : MvPolynomial σ (WittVector p K)) :
    eval₂Hom φ x F ∈ submoduleDep p (fun _ : ι => n) K 1 (F.totalDegree * δ) := by
  classical
  have hsum : eval₂Hom φ x F = ∑ s ∈ F.support, eval₂Hom φ x (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [eval₂Hom_monomial]
  have hprodImpl : ∀ t : Finset σ, (∏ i ∈ t, x i ^ s i) ∈ submoduleDep p (fun _ : ι => n) K 1 (((∑ i ∈ t, s i : ℕ) : ℝ) * δ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero, zero_mul]
      simpa using hφ 1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
      exact mulMemDep (powMemDep (hx i) (s i)) ih
  refine depBound_9 ?_ (mulMemDep (hφ (F.coeff s)) (hprodImpl s.support))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_totalDegree hs)) hδ

theorem aevalIdentityMemTotalDegree [CharP K p] (hn : 0 < n) (F : MvPolynomial ι (WittVector p K)) {c : ℕ}
    (hF : F.totalDegree ≤ c) :
    (mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) ∈ submoduleDep p (fun _ : ι => n) K 1 c := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx : ∀ l, WittVector.constantCoeff (aevalIdentity p (fun _ : ι => n) K l) ∈
      submoduleDep p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := fun l => by
    refine depIffSupport.2 fun a ha => ?_
    rw [show WittVector.constantCoeff (aevalIdentity p (fun _ : ι => n) K l) = (aevalIdentity p (fun _ : ι => n) K l).coeff 0 from rfl,
      DepWittVectorTheory.aevalIdentityIdentity (h := hn), support_X, Finset.mem_singleton] at ha
    subst ha
    rw [asIdealEqP, Finsupp.weight_single]
    simp [natDegreeBound, DepWittVectorTheory.elimInrDep_4]
  have hφ : ∀ a, (WittVector.constantCoeff.comp (WittVector.map (algebraMap K (idealMvPowerSeries K fun _ : ι => n)))) a ∈
      submoduleDep p (fun _ : ι => n) K 1 0 := fun a => by
    refine depIffSupport.2 fun m hm => ?_
    rw [RingHom.comp_apply, show ∀ y : WittVector p (idealMvPowerSeries K fun _ : ι => n), WittVector.constantCoeff y = y.coeff 0
      from fun _ => rfl, WittVector.map_coeff, MvPolynomial.algebraMap_eq, mem_support_iff, coeff_C] at hm
    split_ifs at hm with h0
    · subst h0
      simp [asIdealEqP]
    · exact absurd rfl hm
  have hF' := evalMemTotalDegree_2 _ hφ _ (by positivity) hx F
  rw [← comp_eval₂Hom] at hF'
  refine depBound_9 ?_ (powMemDep hF' (p ^ (n - 1)))
  rw [Nat.cast_pow, mul_left_comm, powIdentity_333 hn 0, pow_zero, mul_one]
  exact_mod_cast hF

variable [Fintype ι] [DecidableEq ι]

theorem mulMemDep_2 {N : Submodule K (idealMvPowerSeries K fun _ : ι => n)} {x y : idealMvPowerSeries K fun _ : ι => n} {γ δ : ℝ}
    (hx : x ∈ N * submoduleDep p (fun _ : ι => n) K 1 γ) (hy : y ∈ submoduleDep p (fun _ : ι => n) K 1 δ) :
    x * y ∈ N * submoduleDep p (fun _ : ι => n) K 1 (γ + δ) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mulBoundInProof_229 le_rfl (Submodule.mul_le.2 fun a ha b hb => mulMemDep ha hb) h

theorem mul_mem_span_singleton_mul {s t x : idealMvPowerSeries K fun _ : ι => n} {M : Submodule K (idealMvPowerSeries K fun _ : ι => n)}
    (hx : x ∈ Submodule.span K {s} * M) : t * x ∈ Submodule.span K {t * s} * M := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self t) hx
  rwa [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton] at h

theorem yMemSubmodule_7 {y : idealMvPowerSeries K fun _ : ι => n} {γ : ℝ} (hy : y ∈ submoduleDep p (fun _ : ι => n) K 1 γ) :
    y ∈ Submodule.span K {(1 : idealMvPowerSeries K fun _ : ι => n)} * submoduleDep p (fun _ : ι => n) K 1 γ := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (1 : idealMvPowerSeries K fun _ : ι => n)) hy
  rwa [one_mul] at h

theorem submoduleBound_10 {s t : idealMvPowerSeries K fun _ : ι => n} {γ δ : ℝ} (ht : t ∈ submoduleDep p (fun _ : ι => n) K 1 δ) :
    Submodule.span K {s * t} * submoduleDep p (fun _ : ι => n) K 1 γ ≤
      Submodule.span K {s} * submoduleDep p (fun _ : ι => n) K 1 (δ + γ) := by
  rw [← Set.singleton_mul_singleton, ← Submodule.span_mul_span, mul_assoc]
  exact mulBoundInProof_229 le_rfl (Submodule.mul_le.2 fun a ha b hb =>
    mulMemDep ((Submodule.span_le.2 (Set.singleton_subset_iff.2 ht)) ha) hb)

variable {g : idealMvPowerSeries K fun _ : ι => n} {c : ℕ}

theorem powMemSubmodule_3 (hg : g ∈ submoduleDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjectiveVarietiesCondition fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ asIdealEqP p 1 J) :
    ∀ (N k : ℕ) (I : ProjectiveVarietiesCondition fun _ : ι => n), k ≤ N → asIdealEqP p 1 I < k + 1 →
      D p K I (g ^ N) ∈ Submodule.span K {g ^ (N - k)} * submoduleDep p (fun _ : ι => n) K 1 (c * k) := by
  intro N
  induction N with
  | zero =>
    intro k I hk _
    obtain rfl : k = 0 := by omega
    rw [pow_zero, Nat.cast_zero, mul_zero]
    have h1 : (1 : idealMvPowerSeries K fun _ : ι => n) ∈ submoduleDep p (fun _ : ι => n) K 1 0 := by simpa using powMemDep hg 0
    exact yMemSubmodule_7 (depBound_9 (sub_le_self _ (valueNonneg_32 I)) (depMembership I h1))
  | succ N ih =>
    intro k I hk hI
    rw [pow_succ', mulEqHasAntidiagonal]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hdegImpl : asIdealEqP p 1 I = asIdealEqP p 1 q.1 + asIdealEqP p 1 q.2 := by rw [← hq, mLeAdd]
    by_cases h0 : q.1 = 0
    · have h2 : q.2 = I := by rw [← hq, h0, zero_add]
      rw [h0, h2, depEqOne, Module.End.one_apply]
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · have h3 := mul_mem_span_singleton_mul     (t := g) (ih k I (by omega) hI)
        rwa [← pow_succ', show N - k + 1 = N + 1 - k by omega] at h3
      · obtain rfl : k = N + 1 := by omega
        rw [Nat.sub_self, pow_zero]
        refine yMemSubmodule_7         (depBound_9 ?_ (mulMemDep hg (depMembership I (powMemDep hg N))))
        have := valueNonneg_32        (p := p) I
        push_cast
        nlinarith
    · by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h2 := valueNonneg_32 (p := p) q.2
        have hk1Impl : 1 ≤ k := by
          have : (0 : ℝ) < k := by linarith
          have : 0 < k := by exact_mod_cast this
          omega
        have hI2 : asIdealEqP p 1 q.2 < ((k - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hk1Impl, Nat.cast_one]
          linarith
        have h4 := ih (k - 1) q.2 (by omega) hI2
        rw [show N - (k - 1) = N + 1 - k by omega] at h4
        have h5 := mulMemDep_2 h4 (depMembership q.1 hg)
        have hle : (c : ℝ) * ((k - 1 : ℕ) : ℝ) + ((c : ℝ) - asIdealEqP p 1 q.1) ≤ c * k := by
          rw [Nat.cast_sub hk1Impl, Nat.cast_one]
          linarith [show (c : ℝ) * ((k : ℝ) - 1) = c * k - c by ring]
        rw [mul_comm (D p K q.1 g)]
        exact mulBoundInProof_229 le_rfl (depBound_9 hle) h5

theorem powMemSubmodule_10 (hg : g ∈ submoduleDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjectiveVarietiesCondition fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ asIdealEqP p 1 J) (a e : ℕ) (b : ℝ)
    {A : idealMvPowerSeries K fun _ : ι => n} (hA : A ∈ submoduleDep p (fun _ : ι => n) K 1 b) (I : ProjectiveVarietiesCondition fun _ : ι => n)
    (hI : asIdealEqP p 1 I < e) :
    D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * submoduleDep p (fun _ : ι => n) K 1 (b + c * e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := by
    have h0 : (0 : ℝ) < e := lt_of_le_of_lt (valueNonneg_32 I) hI
    have : 0 < e := by exact_mod_cast h0
    exact ⟨e - 1, by omega⟩
  rw [mulEqHasAntidiagonal]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hdegImpl : asIdealEqP p 1 I = asIdealEqP p 1 q.1 + asIdealEqP p 1 q.2 := by rw [← hq, mLeAdd]
  have h0 := valueNonneg_32 (p := p) q.2
  have hq1Impl : asIdealEqP p 1 q.1 < k + 1 := by push_cast at hI; linarith
  have h1 := powMemSubmodule_3 hg hD (a + (k + 1)) k q.1 (by omega) hq1Impl
  rw [show a + (k + 1) - k = a + 1 by omega, pow_succ] at h1
  have h3 := mulMemDep_2 (submoduleBound_10 hg h1) (depMembership q.2 hA)
  refine mulBoundInProof_229 le_rfl (depBound_9 ?_) h3
  push_cast
  linarith [show (c : ℝ) * ((k : ℝ) + 1) = c * k + c by ring]

theorem submoduleStrictBound (hg : g ∈ submoduleDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjectiveVarietiesCondition fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ asIdealEqP p 1 J) (A : idealMvPowerSeries K fun _ : ι => n) :
    ∀ (e : ℕ) (I : ProjectiveVarietiesCondition fun _ : ι => n), asIdealEqP p 1 I < e →
      g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', asIdealEqP p 1 I' ≤ asIdealEqP p 1 I ∧ x = D p K I' (g * A)} *
        submoduleDep p (fun _ : ι => n) K 1 (c * e) := by
  intro e
  induction e with
  | zero =>
    intro I hI
    exact absurd hI (not_lt.2 (by rw [Nat.cast_zero]; exact valueNonneg_32 (p := p) I))
  | succ e ih =>
    intro I hI
    have key := mulEqHasAntidiagonal (p := p) I g A
    have hmem : ((0 : ProjectiveVarietiesCondition fun _ : ι => n), I) ∈ Finset.HasAntidiagonal.antidiagonal I :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)
    rw [← Finset.add_sum_erase _ _ hmem] at key
    dsimp only at key
    rw [depEqOne, Module.End.one_apply] at key
    have hrestImpl := eq_sub_of_add_eq key.symm
    rw [pow_succ, mul_assoc, hrestImpl, mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun q hq => ?_)
    · rw [mul_comm (g ^ e)]
      refine Submodule.mul_mem_mul (Submodule.subset_span (show D p K I (g * A) ∈
        {x | ∃ I', asIdealEqP p 1 I' ≤ asIdealEqP p 1 I ∧ x = D p K I' (g * A)} from ⟨I, le_rfl, rfl⟩)) (depBound_9 ?_ (powMemDep hg e))
      push_cast
      nlinarith
    · obtain ⟨hNeInProof, hq⟩ := Finset.mem_erase.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hdegImpl : asIdealEqP p 1 I = asIdealEqP p 1 q.1 + asIdealEqP p 1 q.2 := by rw [← hq, mLeAdd]
      have h0 : q.1 ≠ 0 := by
        intro h
        apply hNeInProof
        have h2 : q.2 = I := by rw [← hq, h, zero_add]
        exact Prod.ext h h2
      by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul, mul_zero]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h4 := ih q.2 (by push_cast at hI; linarith)
        have h5 : Submodule.span K {x | ∃ I', asIdealEqP p 1 I' ≤ asIdealEqP p 1 q.2 ∧ x = D p K I' (g * A)} ≤
            Submodule.span K {x | ∃ I', asIdealEqP p 1 I' ≤ asIdealEqP p 1 I ∧ x = D p K I' (g * A)} :=
          Submodule.span_mono fun x ⟨I', hI', hx⟩ => ⟨I', by linarith, hx⟩
        rw [show g ^ e * (D p K q.1 g * D p K q.2 A) = (g ^ e * D p K q.2 A) * D p K q.1 g by ring]
        refine mulBoundInProof_229 le_rfl (depBound_9 ?_)
          (mulMemDep_2 (mulBoundInProof_229 h5 le_rfl h4) (depMembership q.1 hg))
        push_cast
        linarith [show (c : ℝ) * ((e : ℝ) + 1) = c * e + c by ring]

end
end Arithmetic.WittVectorMethod.CharPElimination.SingletonMulSingletonHomMonomialTheory

open Arithmetic.WittVectorMethod.CharPElimination.SingletonMulSingletonHomMonomialTheory ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials in
theorem Arithmetic.WittVectorMethod.CharPElimination.primeCharP_8 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    Arithmetic.WittVectorMethod.RationalPointInProof.MvPolynomialWittVectorCondition_2 p K n := by
  intro p _ K _ _ n ι _ F c e A I hn hF hI g
  classical
  have hg : g ∈ submoduleDep p (fun _ : ι => n) K 1 c := aevalIdentityMemTotalDegree hn F hF
  have hD : ∀ J : ProjectiveVarietiesCondition fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ asIdealEqP p 1 J :=
    fun J hJImpl h => oneBound_129 hn _ hJImpl h
  refine ⟨?_, fun a b hA => powMemSubmodule_10 hg hD a e b hA I hI⟩
  have h := submoduleStrictBound hg hD A e I hI
  rwa [← Nat.cast_mul] at h
