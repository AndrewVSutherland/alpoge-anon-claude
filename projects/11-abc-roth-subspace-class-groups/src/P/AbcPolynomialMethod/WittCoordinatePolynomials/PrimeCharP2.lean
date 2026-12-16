import P.AbcPolynomialMethod.WittCoordinatePolynomials.PrimeCharPCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittVectorCharPTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

private theorem jEqPow {R σ : Type} [CommRing R] [CharP R p]
    (k : ℕ) (Y : MvPolynomial σ R) {J : σ →₀ ℕ} (h : (Y ^ p ^ k).coeff J ≠ 0) :
    ∃ m, J = p ^ k • m := by
  classical
  rw [Y.as_sum, sum_pow_char_pow] at h
  simp only [monomial_pow, coeff_sum, coeff_monomial] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, (ite_ne_right_iff.1 hm).1.symm⟩

private theorem powEqOne_66 (hn : 0 < n) :
    (p : ℝ) ^ (n - 1) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [← Nat.sub_add_cancel hn, pow_succ, Nat.add_sub_cancel]
  field_simp

private theorem valueNonneg_32 (I : ProjectiveVarietiesCondition fun _ : ι => n) : 0 ≤ asIdealEqP p 1 I :=
  degreeNonneg (fun _ => zero_le_one) I

private theorem oneLePow_15 (hn : 0 < n) {m : ProjectiveVarietiesCondition fun _ : ι => n} (hm : m ≠ 0) :
    1 ≤ (p : ℝ) ^ (n - 1) * asIdealEqP p 1 m := by
  have hw : 1 ≤ depInProof_2 p m := by
    obtain ⟨v, hvImpl⟩ := Finsupp.ne_iff.1 hm
    calc 1 ≤ p ^ v.1.2 * m v := Nat.one_le_iff_ne_zero.2
          (mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) hvImpl)
      _ ≤ depInProof_2 p m := by
        rw [depInProof_2, Finsupp.weight_apply, mul_comm]
        exact Finset.single_le_sum (f := fun v ↦ m v • p ^ v.1.2) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.2 hvImpl)
  rw [powIdentity_39, mul_left_comm, powEqOne_66 hn, mul_one]
  exact_mod_cast hw

private theorem oneBound_129 [CharP K p] (hn : 0 < n) (Z : idealMvPowerSeries K fun _ : ι => n)
    {J : ProjectiveVarietiesCondition fun _ : ι => n} (hJImpl : J ≠ 0) (h : D p K J (Z ^ p ^ (n - 1)) ≠ 0) :
    1 ≤ asIdealEqP p 1 J := by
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

private theorem evalMemTotalDegree_2 {σ : Type} (φ : WittVector p K →+* idealMvPowerSeries K fun _ : ι => n)
    (hφ : ∀ a, φ a ∈ submoduleDep p (fun _ : ι => n) K 1 0) (x : σ → idealMvPowerSeries K fun _ : ι => n) {δ : ℝ}
    (hδ : 0 ≤ δ) (hx : ∀ l, x l ∈ submoduleDep p (fun _ : ι => n) K 1 δ)
    (F : MvPolynomial σ (WittVector p K)) :
    eval₂Hom φ x F ∈ submoduleDep p (fun _ : ι => n) K 1 (F.totalDegree * δ) := by
  classical
  have hsum : eval₂Hom φ x F = ∑ s ∈ F.support, eval₂Hom φ x (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    exact map_sum _ _ _
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  rw [eval₂Hom_monomial]
  have hprodImpl : ∀ t : Finset σ,
      ∏ i ∈ t, x i ^ s i ∈ submoduleDep p (fun _ : ι => n) K 1 ((∑ i ∈ t, s i : ℕ) * δ) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hφ 1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
      exact mulMemDep (powMemDep (hx i) (s i)) ih
  refine depBound ?_ (mulMemDep (hφ (F.coeff s)) (hprodImpl s.support))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_totalDegree hs)) hδ

private theorem aevalIdentityMemTotalDegree [CharP K p] (hn : 0 < n)
    (F : MvPolynomial ι (WittVector p K)) {c : ℕ} (hF : F.totalDegree ≤ c) :
    (SharpInequalityReduction.mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) ∈
      submoduleDep p (fun _ : ι => n) K 1 c := by
  classical
  have hx : ∀ l, WittVector.constantCoeff (aevalIdentity p (fun _ : ι => n) K l) ∈
      submoduleDep p (fun _ : ι => n) K 1 ((p : ℝ) / (p : ℝ) ^ n) := fun l ↦ by
    refine depIffSupport.2 fun a ha ↦ ?_
    rw [show WittVector.constantCoeff (aevalIdentity p (fun _ : ι => n) K l) =
        (aevalIdentity p (fun _ : ι => n) K l).coeff 0 from rfl,
      DepWittVectorTheory.aevalIdentityIdentity (h := hn), support_X, Finset.mem_singleton] at ha
    subst ha
    rw [asIdealEqP, Finsupp.weight_single]
    simp [natDegreeBound, DepWittVectorTheory.elimInrDep_4]
  have hφ : ∀ a, (WittVector.constantCoeff.comp
      (WittVector.map (algebraMap K (idealMvPowerSeries K fun _ : ι => n)))) a ∈ submoduleDep p (fun _ : ι => n) K 1 0 :=
    fun a ↦ by
      refine depIffSupport.2 fun m hm ↦ ?_
      rw [RingHom.comp_apply, show ∀ y : WittVector p (idealMvPowerSeries K fun _ : ι => n),
          WittVector.constantCoeff y = y.coeff 0 from fun _ ↦ rfl, WittVector.map_coeff,
        MvPolynomial.algebraMap_eq] at hm
      simp [aEqZero_6 hm, depEqZero_4]
  have hF' := evalMemTotalDegree_2 _ hφ _ (by positivity) hx F
  rw [← comp_eval₂Hom] at hF'
  refine depBound ?_ (powMemDep hF' (p ^ (n - 1)))
  rw [Nat.cast_pow, mul_left_comm, powEqOne_66 hn, mul_one]
  exact_mod_cast hF

private theorem mulMemDep_2 {N : Submodule K (idealMvPowerSeries K fun _ : ι => n)} {x y : idealMvPowerSeries K fun _ : ι => n}
    {γ δ : ℝ} (hx : x ∈ N * submoduleDep p (fun _ : ι => n) K 1 γ)
    (hy : y ∈ submoduleDep p (fun _ : ι => n) K 1 δ) :
    x * y ∈ N * submoduleDep p (fun _ : ι => n) K 1 (γ + δ) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb ↦ mulMemDep ha hb) h

omit [Fact p.Prime] in
private theorem yMemSubmodule_7 {y : idealMvPowerSeries K fun _ : ι => n} {γ : ℝ}
    (hy : y ∈ submoduleDep p (fun _ : ι => n) K 1 γ) :
    y ∈ Submodule.span K {(1 : idealMvPowerSeries K fun _ : ι => n)} * submoduleDep p (fun _ : ι => n) K 1 γ := by
  rwa [← Submodule.one_eq_span, one_mul]

variable [Finite ι] {g : idealMvPowerSeries K fun _ : ι => n} {c : ℕ}

private theorem powMemSubmodule_3 (hg : g ∈ submoduleDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjectiveVarietiesCondition fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ asIdealEqP p 1 J) :
    ∀ (N k : ℕ) (I : ProjectiveVarietiesCondition fun _ : ι => n), k ≤ N → asIdealEqP p 1 I < k + 1 →
      D p K I (g ^ N) ∈ Submodule.span K {g ^ (N - k)} * submoduleDep p (fun _ : ι => n) K 1 (c * k) := by
  classical
  have := Fintype.ofFinite ι
  intro N
  induction N with
  | zero =>
    intro k I hk _
    obtain rfl : k = 0 := by omega
    rw [pow_zero, Nat.cast_zero, mul_zero]
    exact yMemSubmodule_7 (depBound (sub_le_self _ (valueNonneg_32 I))
      (depMembership I (depMembership_2 le_rfl)))
  | succ N ih =>
    intro k I hk hI
    rw [pow_succ', mulEqHasAntidiagonal]
    refine Submodule.sum_mem _ fun q hq ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hdegImpl : asIdealEqP p 1 I = asIdealEqP p 1 q.1 + asIdealEqP p 1 q.2 := by rw [← hq, mLeAdd]
    by_cases h0 : q.1 = 0
    · have h2 : q.2 = I := by rw [← hq, h0, zero_add]
      rw [h0, h2, depEqOne, Module.End.one_apply]
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · have h3 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self g)
          (ih k I (by omega) hI)
        rwa [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ← pow_succ',
          show N - k + 1 = N + 1 - k by omega] at h3
      · obtain rfl : k = N + 1 := by omega
        rw [Nat.sub_self, pow_zero]
        refine yMemSubmodule_7         (depBound ?_ (mulMemDep hg (depMembership I (powMemDep hg N))))
        have := valueNonneg_32        (p := p) I
        push_cast
        nlinarith
    · by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul]
        exact Submodule.zero_mem _
      have h1 := hD q.1 h0 hz
      have h2 := valueNonneg_32 (p := p) q.2
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := by
        refine Nat.exists_eq_add_one.2 ((Nat.cast_pos (α := ℝ)).1 ?_)
        linarith
      have h4 := ih k q.2 (by omega) (by push_cast at hI; linarith)
      rw [show N - k = N + 1 - (k + 1) by omega] at h4
      rw [mul_comm (D p K q.1 g)]
      refine mul_le_mul' le_rfl (depBound ?_) (mulMemDep_2 h4 (depMembership q.1 hg))
      push_cast
      linarith

private theorem powMemSubmodule_10 (hg : g ∈ submoduleDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjectiveVarietiesCondition fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ asIdealEqP p 1 J) (a e : ℕ) (b : ℝ)
    {A : idealMvPowerSeries K fun _ : ι => n} (hA : A ∈ submoduleDep p (fun _ : ι => n) K 1 b) (I : ProjectiveVarietiesCondition fun _ : ι => n)
    (hI : asIdealEqP p 1 I < e) :
    D p K I (g ^ (a + e) * A) ∈
      Submodule.span K {g ^ a} * submoduleDep p (fun _ : ι => n) K 1 (b + c * e) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 :=
    Nat.exists_eq_add_one.2 ((Nat.cast_pos (α := ℝ)).1 ((valueNonneg_32 I).trans_lt hI))
  rw [mulEqHasAntidiagonal]
  refine Submodule.sum_mem _ fun q hq ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hdegImpl : asIdealEqP p 1 I = asIdealEqP p 1 q.1 + asIdealEqP p 1 q.2 := by rw [← hq, mLeAdd]
  have h0 := valueNonneg_32 (p := p) q.2
  have h1 := powMemSubmodule_3 hg hD (a + (k + 1)) k q.1 (by omega) (by push_cast at hI; linarith)
  rw [show a + (k + 1) - k = a + 1 by omega, pow_succ, ← Set.singleton_mul_singleton,
    ← Submodule.span_mul_span, mul_assoc] at h1
  have h2 := mul_le_mul' le_rfl
    (Submodule.mul_le.2 fun _ hx _ hy ↦ mulMemDep
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 hg) hx) hy) h1
  refine mul_le_mul' le_rfl (depBound ?_) (mulMemDep_2 h2 (depMembership q.2 hA))
  push_cast
  linarith

private theorem submoduleStrictBound (hg : g ∈ submoduleDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjectiveVarietiesCondition fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ asIdealEqP p 1 J)
    (A : idealMvPowerSeries K fun _ : ι => n) :
    ∀ (e : ℕ) (I : ProjectiveVarietiesCondition fun _ : ι => n), asIdealEqP p 1 I < e →
      g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', asIdealEqP p 1 I' ≤ asIdealEqP p 1 I ∧
        x = D p K I' (g * A)} * submoduleDep p (fun _ : ι => n) K 1 (c * e) := by
  classical
  have := Fintype.ofFinite ι
  intro e
  induction e with
  | zero =>
    intro I hI
    exact absurd hI (not_lt.2 (by rw [Nat.cast_zero]; exact valueNonneg_32 I))
  | succ e ih =>
    intro I hI
    have key := mulEqHasAntidiagonal (p := p) I g A
    have hmem : ((0 : ProjectiveVarietiesCondition fun _ : ι => n), I) ∈ Finset.HasAntidiagonal.antidiagonal I :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)
    rw [← Finset.add_sum_erase _ _ hmem] at key
    dsimp only at key
    rw [depEqOne, Module.End.one_apply] at key
    rw [pow_succ, mul_assoc, eq_sub_of_add_eq key.symm, mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun q hq ↦ ?_)
    · rw [mul_comm (g ^ e)]
      refine Submodule.mul_mem_mul (Submodule.subset_span ⟨I, le_rfl, rfl⟩)
        (depBound ?_ (powMemDep hg e))
      push_cast
      nlinarith
    obtain ⟨hNeInProof, hq⟩ := Finset.mem_erase.1 hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hdegImpl : asIdealEqP p 1 I = asIdealEqP p 1 q.1 + asIdealEqP p 1 q.2 := by rw [← hq, mLeAdd]
    have h0 : q.1 ≠ 0 := fun h ↦ hNeInProof (Prod.ext h (by rw [← hq, h, zero_add]))
    by_cases hz : D p K q.1 g = 0
    · rw [hz, zero_mul, mul_zero]
      exact Submodule.zero_mem _
    have h1 := hD q.1 h0 hz
    have h4 := ih q.2 (by push_cast at hI; linarith)
    have h5 : Submodule.span K {x | ∃ I', asIdealEqP p 1 I' ≤ asIdealEqP p 1 q.2 ∧ x = D p K I' (g * A)} ≤
        Submodule.span K {x | ∃ I', asIdealEqP p 1 I' ≤ asIdealEqP p 1 I ∧ x = D p K I' (g * A)} :=
      Submodule.span_mono fun x ⟨I', hI', hx⟩ ↦ ⟨I', by linarith, hx⟩
    rw [show g ^ e * (D p K q.1 g * D p K q.2 A) = g ^ e * D p K q.2 A * D p K q.1 g by ring]
    refine mul_le_mul' le_rfl (depBound ?_)
      (mulMemDep_2 (mul_le_mul' h5 le_rfl h4) (depMembership q.1 hg))
    push_cast
    linarith

theorem primeCharP_8 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    SharpInequalityReduction.MvPolynomialWittVectorCondition_3 p K n := by
  intro ι _ F c e A I hn hF hI g
  classical
  have hg : g ∈ submoduleDep p (fun _ : ι => n) K 1 c := aevalIdentityMemTotalDegree hn F hF
  have hD : ∀ J : ProjectiveVarietiesCondition fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ asIdealEqP p 1 J :=
    fun J hJImpl h ↦ oneBound_129 hn _ hJImpl h
  refine ⟨?_, fun a b hA ↦ powMemSubmodule_10 hg hD a e b hA I hI⟩
  exact_mod_cast submoduleStrictBound hg hD A e I hI

end ExplicitBounds.WittVectorCharPTheory
