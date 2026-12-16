module
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution
open MvPolynomial Arithmetic.WittVectorMethod.CharPAuxiliary

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s ρ : ℕ}

def finsuppEquivFunOnFinite (N : ℕ) (n : Fin s → Fin (N + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (n i : ℕ)

theorem nBound_15 (N : ℕ) (n : Fin s → Fin (N + 1)) (i : Fin s) : finsuppEquivFunOnFinite N n i ≤ N :=
  Nat.lt_succ_iff.1 (n i).2

def submoduleMvPolynomial_7 (T : Fin s → R) (ω : Fin (ρ + 1) → R) (N : ℕ) : Submodule K R :=
  Submodule.span K (Set.range fun nb : (Fin s → Fin (N + 1)) × Fin (ρ + 1) =>
    aeval T (monomial (finsuppEquivFunOnFinite N nb.1) (1 : K)) * ω nb.2)

theorem finrankLeCard_2 (T : Fin s → R) (ω : Fin (ρ + 1) → R) (N : ℕ) :
    Module.finrank K (submoduleMvPolynomial_7 (K := K) T ω N) ≤ (ρ + 1) * (N + 1) ^ s := by
  refine (finrank_range_le_card (R := K) _).trans ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [mul_comm]

instance (T : Fin s → R) (ω : Fin (ρ + 1) → R) (N : ℕ) :
    FiniteDimensional K (submoduleMvPolynomial_7 (K := K) T ω N) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

theorem aevalMembership_38 (T : Fin s → R) (ω : Fin (ρ + 1) → R) {N : ℕ} {n : Fin s →₀ ℕ}
    (hn : ∀ i, n i ≤ N) (c : K) (b : Fin (ρ + 1)) :
    aeval T (monomial n c) * ω b ∈ submoduleMvPolynomial_7 (K := K) T ω N := by
  have hmem : aeval T (monomial n (1 : K)) * ω b ∈ submoduleMvPolynomial_7 (K := K) T ω N := by
    refine Submodule.subset_span ⟨(fun i => ⟨n i, Nat.lt_succ_of_le (hn i)⟩, b), ?_⟩
    have h : finsuppEquivFunOnFinite N (fun i => (⟨n i, Nat.lt_succ_of_le (hn i)⟩ : Fin (N + 1))) = n := by
      ext i
      simp [finsuppEquivFunOnFinite]
    simp only [h]
  rw [show monomial n c = c • monomial n (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, smul_mul_assoc]
  exact Submodule.smul_mem _ c hmem

theorem aevalMembership_24 (T : Fin s → R) (ω : Fin (ρ + 1) → R) {Q : MvPolynomial (Fin s) K}
    {M N : ℕ} (hQ : Q.totalDegree ≤ M) {n : Fin s →₀ ℕ} (hn : ∀ i, n i ≤ N) (b : Fin (ρ + 1)) :
    aeval T Q * (aeval T (monomial n (1 : K)) * ω b) ∈ submoduleMvPolynomial_7 (K := K) T ω (N + M) := by
  rw [Q.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [← mul_assoc, ← map_mul, monomial_mul_monomial, mul_one]
  refine aevalMembership_38 (K := K) T ω (fun i => ?_) _ b
  have h1 : m i ≤ M := ((Finsupp.le_degree i m).trans (le_totalDegree hm)).trans hQ
  rw [Finsupp.add_apply]
  have h2 := hn i
  omega

theorem aevalMembership_16 (T : Fin s → R) (ω : Fin (ρ + 1) → R) {Q : MvPolynomial (Fin s) K}
    {M N : ℕ} (hQ : Q.totalDegree ≤ M) {w : R} (hw : w ∈ submoduleMvPolynomial_7 (K := K) T ω N) :
    aeval T Q * w ∈ submoduleMvPolynomial_7 (K := K) T ω (N + M) := by
  have h : submoduleMvPolynomial_7 (K := K) T ω N ≤
      (submoduleMvPolynomial_7 (K := K) T ω (N + M)).comap (LinearMap.mulLeft K (aeval T Q)) := by
    rw [submoduleMvPolynomial_7, Submodule.span_le]
    rintro _ ⟨⟨n, b⟩, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    exact aevalMembership_24 T ω hQ (nBound_15 N n) b
  exact Submodule.mem_comap.1 (h hw)

theorem aevalGen {G : Type} (T : Fin s → R) (gen : G → R) (δ : MvPolynomial (Fin s) K)
    (ω : Fin (ρ + 1) → R) {g : ℕ}
    (finiteIndexInProof_17 : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
      aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) (x : G) {N : ℕ} {w : R}
    (hw : w ∈ submoduleMvPolynomial_7 (K := K) T ω N) : aeval T δ * gen x * w ∈ submoduleMvPolynomial_7 (K := K) T ω (N + g) := by
  have h : submoduleMvPolynomial_7 (K := K) T ω N ≤
      (submoduleMvPolynomial_7 (K := K) T ω (N + g)).comap (LinearMap.mulLeft K (aeval T δ * gen x)) := by
    rw [submoduleMvPolynomial_7, Submodule.span_le]
    rintro _ ⟨⟨n, b⟩, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
    obtain ⟨μ, hμ, heq⟩ := finiteIndexInProof_17 x b
    rw [mul_left_comm, heq, Finset.mul_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [mul_left_comm]
    exact aevalMembership_24 T ω (hμ c) (nBound_15 N n) c
  exact Submodule.mem_comap.1 (h hw)

theorem degreeEqAeval {G : Type} (T : Fin s → R) (gen : G → R)
    (δ : MvPolynomial (Fin s) K) (ω : Fin (ρ + 1) → R) (hω : ω 0 = 1) {g : ℕ}
    (finiteIndexInProof_17 : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
      aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b) :
    ∀ (n : ℕ) (e : G →₀ ℕ), e.degree = n →
      aeval T δ ^ n * aeval gen (monomial e (1 : K)) ∈ submoduleMvPolynomial_7 (K := K) T ω (g * n) := by
  intro n
  induction n with
  | zero =>
    intro e he
    rw [(Finsupp.degree_eq_zero_iff e).1 he]
    have h := aevalMembership_38 (K := K) T ω (N := 0) (n := 0) (fun _ => le_rfl) 1 0
    simpa [hω] using h
  | succ n ih =>
    intro e he
    have he0 : e ≠ 0 := by
      rintro rfl
      rw [map_zero] at he
      exact Nat.succ_ne_zero n he.symm
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 he0
    have hle : Finsupp.single x 1 ≤ e := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hx)
    have hsplit : e - Finsupp.single x 1 + Finsupp.single x 1 = e := tsub_add_cancel_of_le hle
    have hdegImpl : (e - Finsupp.single x 1).degree = n := by
      have h := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single, he] at h
      omega
    have h := aevalGen T gen δ ω finiteIndexInProof_17 x (ih _ hdegImpl)
    rw [← hsplit, monomial_add_single, pow_one, map_mul, aeval_X, Nat.mul_succ]
    convert h using 1
    ring

theorem aevalMembership_2 {G : Type} (T : Fin s → R) (gen : G → R) (δ : MvPolynomial (Fin s) K)
    (ω : Fin (ρ + 1) → R) (hω : ω 0 = 1) {g : ℕ} (hδ : δ.totalDegree ≤ g)
    (finiteIndexInProof_17 : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) K, (∀ b, (μ b).totalDegree ≤ g) ∧
      aeval T δ * gen x * ω a = ∑ b, aeval T (μ b) * ω b)
    {D : ℕ} {P : MvPolynomial G K} (hP : P.totalDegree ≤ D) :
    aeval T δ ^ D * aeval gen P ∈ submoduleMvPolynomial_7 (K := K) T ω (g * D) := by
  rw [P.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have hj : e.degree ≤ D := (le_totalDegree he).trans hP
  rw [show monomial e (P.coeff e) = P.coeff e • monomial e (1 : K) by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  have h1 := degreeEqAeval T gen δ ω hω finiteIndexInProof_17 _ e rfl
  have hQ : (δ ^ (D - e.degree)).totalDegree ≤ g * (D - e.degree) :=
    (totalDegree_pow δ _).trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hδ)
  have h2 := aevalMembership_16 (K := K) T ω hQ h1
  rw [map_pow, ← mul_assoc, ← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hj,
    Nat.sub_add_cancel hj] at h2
  exact h2

theorem genHunit : ∀ (K : Type) [Field K], GenMvPolynomialCondition K := by
  intro K _ s g ρ R G _ _ T gen δ ω hω hunit hδ hg finiteIndexInProof_17
  refine ⟨⟨fun D => (restrictTotalDegree G K D).map (aeval gen).toLinearMap, ?_, ?_, ?_, ?_⟩,
    fun D => rfl⟩
  · intro D D' hDD'
    refine Submodule.map_mono fun P hP => ?_
    rw [mem_restrictTotalDegree] at hP ⊢
    exact hP.trans hDD'
  · exact ⟨1, by rw [SetLike.mem_coe, mem_restrictTotalDegree, totalDegree_one], by simp⟩
  · rintro a b _ _ ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    refine ⟨P * Q, ?_, by simp⟩
    rw [SetLike.mem_coe, mem_restrictTotalDegree] at hP hQ ⊢
    exact (totalDegree_mul P Q).trans (Nat.add_le_add hP hQ)
  · intro D
    let F := (restrictTotalDegree G K D).map (aeval (R := K) gen).toLinearMap
    have hmem : ∀ r ∈ F, aeval T δ ^ D * r ∈ submoduleMvPolynomial_7 (K := K) T ω (g * D) := by
      rintro _ ⟨P, hP, rfl⟩
      rw [SetLike.mem_coe, mem_restrictTotalDegree] at hP
      exact aevalMembership_2 T gen δ ω hω hδ finiteIndexInProof_17 hP
    let f : F →ₗ[K] submoduleMvPolynomial_7 (K := K) T ω (g * D) :=
      ((LinearMap.mulLeft K (aeval T δ ^ D)).domRestrict F).codRestrict _ fun r => hmem r r.2
    have hf : Function.Injective f := by
      intro r r' h
      have h' : aeval T δ ^ D * r = aeval T δ ^ D * r' := congrArg Subtype.val h
      exact Subtype.ext ((hunit.pow D).mul_left_cancel h')
    have hfin : FiniteDimensional K F := FiniteDimensional.of_injective f hf
    refine ⟨hfin, (LinearMap.finrank_le_finrank_of_injective hf).trans
      ((finrankLeCard_2 T ω _).trans ?_)⟩
    have h1 : g * D + 1 ≤ g * (D + 1) := by rw [Nat.mul_succ]; omega
    calc (ρ + 1) * (g * D + 1) ^ s ≤ (ρ + 1) * (g * (D + 1)) ^ s :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 s)
      _ = (ρ + 1) * g ^ s * (D + 1) ^ s := by rw [mul_pow, mul_assoc]

end Arithmetic.WittVectorMethod.BlowupSubstitution
