import P.AbcPolynomialMethod.AbcNullCertificates.MvPolynomialMvPolynomialCondition
import P.AbcPolynomialMethod.AllDegreesAbcConstants.MvPolynomial

noncomputable section
namespace Arithmetic.A
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory (isHomogeneousEqPow)

section totalDegreeMul_4
variable {K : Type} [Field K]

theorem totalDegreeLeN_5 {σ : Type} {φ : MvPolynomial σ K} {n : ℕ} (h : φ.IsHomogeneous n) :
    φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (h.totalDegree h0).le

theorem totalDegreeLeN_4 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem mvPolynomialEqZero_105 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def mvPolynomialInProof_944 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := aeval ![X 0, X 1 - X 0] h

theorem mvPolynomialNeZero_57 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : mvPolynomialInProof_944 h ≠ 0 := by
  have hidImpl : (aeval ![X 0, X 0 + X 1] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K).comp
      (aeval ![X 0, X 1 - X 0]) = AlgHom.id K _ := algHom_ext fun j => by
    fin_cases j <;> simp
  intro e
  apply h0
  have := DFunLike.congr_fun hidImpl h
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
  rw [← this]
  unfold mvPolynomialInProof_944 at e
  rw [e, map_zero]

theorem mvPolynomialIsHomogeneous_55 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (mvPolynomialInProof_944 h).IsHomogeneous δ := by
  have := hh.aeval (![X 0, X 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) K) (n := 1) fun j => by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [mvPolynomialInProof_944] using this

def arithmeticInProof_286 {d : ℕ} (r : ℕ) (i : Fin d) : Fin 2 → LtImpl r × Fin d := ![(LtImpl.a, i), (LtImpl.c, i)]

theorem renameIdentity_34 {d r : ℕ} (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (arithmeticInProof_286 r i) (mvPolynomialInProof_944 h) = mvPolynomialInProof_63 K d r h i := by
  have : (rename (arithmeticInProof_286 r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp (aeval ![X 0, X 1 - X 0]) =
      aeval ![X (LtImpl.a, i), X (LtImpl.c, i) - X (LtImpl.a, i)] := algHom_ext fun j => by
    fin_cases j <;> simp [arithmeticInProof_286]
  exact DFunLike.congr_fun this h

end totalDegreeMul_4

section totalDegreeMul_3
variable (K : Type) [Field K] {d : ℕ} (r : ℕ) (i : Fin d)

def mvPolynomialInProof_823 : MvPolynomial (LtImpl r × Fin d) K :=
  X (LtImpl.t, i) * X (LtImpl.a, i) + X (LtImpl.s, i) * (X (LtImpl.c, i) - X (LtImpl.a, i))

def mvPolynomialInProof_785 (G k : ℕ) : MvPolynomial (LtImpl r × Fin d) K :=
  X (LtImpl.t, i) ^ k * X (LtImpl.s, i) ^ (G - k) * (G.choose k : MvPolynomial (LtImpl r × Fin d) K)

def mvPolynomialInProof_731 (G : ℕ) : MvPolynomial (LtImpl r × Fin d) K :=
  ∑ j ∈ Finset.range G, X (LtImpl.m, i) ^ j * mvPolynomialInProof_823 K r i ^ (G - 1 - j)

theorem mvPolynomialBound_59 : (mvPolynomialInProof_823 K r i).totalDegree ≤ 2 := by
  unfold mvPolynomialInProof_823
  have h1 := totalDegree_mul (X (LtImpl.t, i) : MvPolynomial (LtImpl r × Fin d) K) (X (LtImpl.a, i))
  have h2 := totalDegree_mul (X (LtImpl.s, i) : MvPolynomial (LtImpl r × Fin d) K) (X (LtImpl.c, i) - X (LtImpl.a, i))
  have h3 := totalDegree_sub (X (LtImpl.c, i) : MvPolynomial (LtImpl r × Fin d) K) (X (LtImpl.a, i))
  have h4 := totalDegree_add (X (LtImpl.t, i) * X (LtImpl.a, i) : MvPolynomial (LtImpl r × Fin d) K)
    (X (LtImpl.s, i) * (X (LtImpl.c, i) - X (LtImpl.a, i)))
  simp only [totalDegree_X, max_self] at h1 h2 h3
  have h5 : max (X (LtImpl.t, i) * X (LtImpl.a, i) : MvPolynomial (LtImpl r × Fin d) K).totalDegree
      (X (LtImpl.s, i) * (X (LtImpl.c, i) - X (LtImpl.a, i))).totalDegree ≤ 2 := max_le (by omega) (by omega)
  exact h4.trans h5

theorem mvPolynomialLeG_2 {G k : ℕ} (hk : k ≤ G) : (mvPolynomialInProof_785 K r i G k).totalDegree ≤ G := by
  unfold mvPolynomialInProof_785
  have h1 := totalDegree_mul (X (LtImpl.t, i) ^ k * X (LtImpl.s, i) ^ (G - k) : MvPolynomial (LtImpl r × Fin d) K)
    (G.choose k : MvPolynomial (LtImpl r × Fin d) K)
  have h2 := totalDegree_mul (X (LtImpl.t, i) ^ k : MvPolynomial (LtImpl r × Fin d) K) (X (LtImpl.s, i) ^ (G - k))
  rw [mvPolynomialEqZero_105] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem mvPolynomialBound_68 (G j : ℕ) (hj : j < G) :
    (X (LtImpl.s, i) * (X (LtImpl.m, i) ^ j * mvPolynomialInProof_823 K r i ^ (G - 1 - j)) : MvPolynomial (LtImpl r × Fin d) K).totalDegree
      ≤ 2 * G - 1 - j ∧
    (X (LtImpl.m, i) ^ j * mvPolynomialInProof_823 K r i ^ (G - 1 - j) : MvPolynomial (LtImpl r × Fin d) K).totalDegree ≤ 2 * G := by
  have h1 := totalDegree_mul (X (LtImpl.s, i) : MvPolynomial (LtImpl r × Fin d) K)
    (X (LtImpl.m, i) ^ j * mvPolynomialInProof_823 K r i ^ (G - 1 - j))
  have h2 := totalDegree_mul (X (LtImpl.m, i) ^ j : MvPolynomial (LtImpl r × Fin d) K) (mvPolynomialInProof_823 K r i ^ (G - 1 - j))
  have h3 := totalDegree_pow (mvPolynomialInProof_823 K r i) (G - 1 - j)
  have h4 := Nat.mul_le_mul_left (G - 1 - j) (mvPolynomialBound_59 K r i)
  simp only [totalDegree_X, totalDegree_X_pow] at h1 h2
  constructor <;> omega

theorem mvPolynomialLeMul_10 (G : ℕ) : (mvPolynomialInProof_731 K r i G).totalDegree ≤ 2 * G :=
  totalDegreeLeN_4 _ _ _ fun j hj => (mvPolynomialBound_68 K r i G j (Finset.mem_range.mp hj)).2

theorem mvPolynomialLeMul_13 (G : ℕ) : (X (LtImpl.s, i) * mvPolynomialInProof_731 K r i G).totalDegree ≤ 2 * G := by
  unfold mvPolynomialInProof_731
  rw [Finset.mul_sum]
  exact totalDegreeLeN_4 _ _ _ fun j hj => (mvPolynomialBound_68 K r i G j (Finset.mem_range.mp hj)).1.trans (by omega)

end totalDegreeMul_3

section totalDegreeMul_5
variable {K : Type} [Field K] {d r : ℕ}

theorem addIdentity_877 (i : Fin d) :
    mvPolynomialInProof_297 K d r 4 i = X (LtImpl.c, i) - (X (LtImpl.a, i) + X (LtImpl.b, i)) := by
  have : rel r 4 = X LtImpl.c - (X LtImpl.a + X LtImpl.b) := rfl
  simp [mvPolynomialInProof_297, this]

theorem addIdentity_692 (i : Fin d) :
    mvPolynomialInProof_297 K d r 5 i = X (LtImpl.m, i) - (X (LtImpl.s, i) * X (LtImpl.b, i) + X (LtImpl.t, i) * X (LtImpl.a, i)) := by
  have : rel r 5 = X LtImpl.m - (X LtImpl.s * X LtImpl.b + X LtImpl.t * X LtImpl.a) := rfl
  simp [mvPolynomialInProof_297, this]

theorem powEqMvPolynomial_3 (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (Q₁ Q₂ : MvPolynomial (LtImpl r × Fin d) K)
    (hsum : mvPolynomialInProof_63 K d r h i * Q₁ + X (LtImpl.c, i) ^ G * Q₂ = X (LtImpl.c, i) ^ δ * mvPolynomialInProof_823 K r i ^ G) :
    X (LtImpl.c, i) ^ δ * X (LtImpl.m, i) ^ G = mvPolynomialInProof_63 K d r h i * Q₁ + X (LtImpl.c, i) ^ G * Q₂ +
      mvPolynomialInProof_297 K d r 4 i * (-(X (LtImpl.c, i) ^ δ * (X (LtImpl.s, i) * mvPolynomialInProof_731 K r i G))) +
      mvPolynomialInProof_297 K d r 5 i * (X (LtImpl.c, i) ^ δ * mvPolynomialInProof_731 K r i G) := by
  have hg : mvPolynomialInProof_731 K r i G * (X (LtImpl.m, i) - mvPolynomialInProof_823 K r i) = X (LtImpl.m, i) ^ G - mvPolynomialInProof_823 K r i ^ G :=
    geom_sum₂_mul _ _ _
  rw [addIdentity_877, addIdentity_692]
  unfold mvPolynomialInProof_823 at hsum hg
  linear_combination (-1 : MvPolynomial (LtImpl r × Fin d) K) * hsum - X (LtImpl.c, i) ^ δ * hg

theorem totalDegreeEqMvPolynomial_5 (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (LtImpl r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      mvPolynomialInProof_63 K d r h i * Q₁ + X (LtImpl.c, i) ^ G * Q₂ = X (LtImpl.c, i) ^ δ * mvPolynomialInProof_823 K r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * (X 1 - X 0) ^ (G - k)) = mvPolynomialInProof_944 h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul
          (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := isHomogeneousEqPow (mvPolynomialNeZero_57 h0) (mvPolynomialIsHomogeneous_55 hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), mvPolynomialInProof_785 K r i G k * rename (arithmeticInProof_286 r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), mvPolynomialInProof_785 K r i G k * rename (arithmeticInProof_286 r i) (q₂ k), ?_, ?_, ?_⟩
  · refine totalDegreeLeN_4 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolynomialLeG_2 K r i hk')
      ((totalDegree_rename_le _ _).trans (totalDegreeLeN_5 (h₁ k)))).trans (by omega))
  · refine totalDegreeLeN_4 _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolynomialLeG_2 K r i hk')
      ((totalDegree_rename_le _ _).trans (totalDegreeLeN_5 (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mvPolynomialInProof_823, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have algebraMapIdentity_6 := congrArg (rename (arithmeticInProof_286 r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have pairIdentity : arithmeticInProof_286 r i 0 = (LtImpl.a, i) := rfl
    have f1 : arithmeticInProof_286 r i 1 = (LtImpl.c, i) := rfl
    simp only [map_mul, map_add, map_pow, map_sub, rename_X, renameIdentity_34, pairIdentity, f1] at algebraMapIdentity_6
    unfold mvPolynomialInProof_785
    simp only [mul_pow]
    linear_combination (-(X (LtImpl.t, i) ^ k * X (LtImpl.s, i) ^ (G - k) *
      (G.choose k : MvPolynomial (LtImpl r × Fin d) K))) * algebraMapIdentity_6

theorem depthInProof_2 : MvPolynomialIsHomogeneousCondition_16 := by
  intro K _ d r h δ G i h0 hh
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := totalDegreeEqMvPolynomial_5 (r := r) h δ G i h0 hh
  refine ⟨Q₁, Q₂, -(X (LtImpl.c, i) ^ δ * (X (LtImpl.s, i) * mvPolynomialInProof_731 K r i G)), X (LtImpl.c, i) ^ δ * mvPolynomialInProof_731 K r i G,
    hQ₁, hQ₂.trans (by omega), ?_, ?_, powEqMvPolynomial_3 h δ G i Q₁ Q₂ hsum⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (LtImpl.c, i) ^ δ : MvPolynomial (LtImpl r × Fin d) K) (X (LtImpl.s, i) * mvPolynomialInProof_731 K r i G)
    have := mvPolynomialLeMul_13 K r i G
    simp only [totalDegree_X_pow] at *
    omega
  · have := totalDegree_mul (X (LtImpl.c, i) ^ δ : MvPolynomial (LtImpl r × Fin d) K) (mvPolynomialInProof_731 K r i G)
    have := mvPolynomialLeMul_10 K r i G
    simp only [totalDegree_X_pow] at *
    omega

end totalDegreeMul_5

end Arithmetic.A
