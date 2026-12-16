module

public import P.NumberFieldHouses.WeightedWittVectors.MvPolynomialMvPolynomialCondition
import P.AbcPolynomialMethod.AllDegreesAbcConstants.MvPolynomial

public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory (isHomogeneousEqPow)

namespace MvPolynomialIsHomogeneousCondition_16

variable {K : Type} [Field K] {d r : ℕ}

theorem totalDegreeLeN {σ : Type} {φ : MvPolynomial σ K} {n : ℕ}
    (hφ : φ.IsHomogeneous n) : φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem totalDegreeLeB {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (hf : ∀ j ∈ s, (f j).totalDegree ≤ n) : (∑ j ∈ s, f j).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le hf)

theorem mvPolynomialEqZero_9 {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def totalDegreeMul (r : ℕ) (i : Fin d) : Fin 2 → IhCases r × Fin d := ![(IhCases.valuationEqSubring, i), (IhCases.polynomialMvPolynomial_4, i)]

def mvPolynomialInProof_342 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := rename (Equiv.swap (0 : Fin 2) 1) h

theorem mvPolynomialNeZero_34 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : mvPolynomialInProof_342 h ≠ 0 := by
  intro e
  apply h0
  exact rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective (by rw [map_zero]; exact e)

theorem mvPolynomialIsHomogeneous_34 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (mvPolynomialInProof_342 h).IsHomogeneous δ :=
  hh.rename_isHomogeneous

theorem renameIdentity_16 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (totalDegreeMul r i) (mvPolynomialInProof_342 (h i)) = mvPolynomialInProof_63 K d r h i := by
  have e : (rename (totalDegreeMul r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp
      (rename (Equiv.swap (0 : Fin 2) 1)) = aeval ![X (IhCases.polynomialMvPolynomial_4, i), X (IhCases.valuationEqSubring, i)] :=
    algHom_ext fun j => by fin_cases j <;> simp [totalDegreeMul]
  exact DFunLike.congr_fun e (h i)

def mvPolynomialInProof_60 (r : ℕ) (i : Fin d) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.inlInr_9, i) * X (IhCases.polynomialMvPolynomial_4, i) + X (IhCases.inlInr_12, i) * X (IhCases.valuationEqSubring, i)

def mvPolynomialInProof_510 (r : ℕ) (i : Fin d) (G k : ℕ) : MvPolynomial (IhCases r × Fin d) K :=
  X (IhCases.inlInr_9, i) ^ k * X (IhCases.inlInr_12, i) ^ (G - k) * (G.choose k : MvPolynomial (IhCases r × Fin d) K)

def mvPolynomialInProof_542 (r : ℕ) (i : Fin d) (c : K) (G : ℕ) : MvPolynomial (IhCases r × Fin d) K :=
  ∑ j ∈ Finset.range G, mvPolynomialInProof_60 r i ^ j * C c ^ (G - 1 - j)

theorem mvPolynomialInProof_486 (i : Fin d) :
    (mvPolynomialInProof_60 (K := K) r i).totalDegree ≤ 2 := by
  unfold mvPolynomialInProof_60
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;> simp

theorem mvPolynomialInProof_582 (i : Fin d) {G k : ℕ} (hk : k ≤ G) :
    (mvPolynomialInProof_510 (K := K) r i G k).totalDegree ≤ G := by
  unfold mvPolynomialInProof_510
  have h1 := totalDegree_mul (X (IhCases.inlInr_9, i) ^ k * X (IhCases.inlInr_12, i) ^ (G - k) :
    MvPolynomial (IhCases r × Fin d) K) (G.choose k : MvPolynomial (IhCases r × Fin d) K)
  have h2 := totalDegree_mul (X (IhCases.inlInr_9, i) ^ k : MvPolynomial (IhCases r × Fin d) K)
    (X (IhCases.inlInr_12, i) ^ (G - k))
  rw [mvPolynomialEqZero_9] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem mvPolynomialLeMul_3 (i : Fin d) (c : K) (G : ℕ) :
    (mvPolynomialInProof_542 r i c G).totalDegree ≤ 2 * G := by
  refine totalDegreeLeB _ _ _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 := totalDegree_mul (mvPolynomialInProof_60 (K := K) r i ^ j) (C c ^ (G - 1 - j))
  have h2 := totalDegree_pow (mvPolynomialInProof_60 (K := K) r i) j
  have h3 := Nat.mul_le_mul_left j (mvPolynomialInProof_486 (K := K) (r := r) i)
  have h4 : (C c ^ (G - 1 - j) : MvPolynomial (IhCases r × Fin d) K).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  omega

theorem totalDegreeEqMvPolynomial (h : Fin d → MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h i ≠ 0)
    (hh : (h i).IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (IhCases r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      mvPolynomialInProof_63 K d r h i * Q₁ + X (IhCases.polynomialMvPolynomial_4, i) ^ G * Q₂ =
        X (IhCases.polynomialMvPolynomial_4, i) ^ δ * mvPolynomialInProof_60 r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 1 ^ k * X 0 ^ (G - k)) = mvPolynomialInProof_342 (h i) * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 1 ^ k * X 0 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) k).mul (isHomogeneous_X_pow (R := K) (0 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := isHomogeneousEqPow (mvPolynomialNeZero_34 h0) (mvPolynomialIsHomogeneous_34 hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), mvPolynomialInProof_510 r i G k * rename (totalDegreeMul r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), mvPolynomialInProof_510 r i G k * rename (totalDegreeMul r i) (q₂ k), ?_, ?_, ?_⟩
  · refine totalDegreeLeB _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolynomialInProof_582 i hk')
      ((totalDegree_rename_le _ _).trans (totalDegreeLeN (h₁ k)))).trans (by omega))
  · refine totalDegreeLeB _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolynomialInProof_582 i hk')
      ((totalDegree_rename_le _ _).trans (totalDegreeLeN (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mvPolynomialInProof_60, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have algebraMapIdentity_6 := congrArg (rename (totalDegreeMul r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have pairIdentity : totalDegreeMul r i 0 = (IhCases.valuationEqSubring, i) := rfl
    have f1 : totalDegreeMul r i 1 = (IhCases.polynomialMvPolynomial_4, i) := rfl
    simp only [map_mul, map_add, map_pow, rename_X, renameIdentity_16, pairIdentity, f1] at algebraMapIdentity_6
    unfold mvPolynomialInProof_510
    simp only [mul_pow]
    linear_combination (-(X (IhCases.inlInr_9, i) ^ k * X (IhCases.inlInr_12, i) ^ (G - k) *
      (G.choose k : MvPolynomial (IhCases r × Fin d) K))) * algebraMapIdentity_6

end MvPolynomialIsHomogeneousCondition_16

open MvPolynomialIsHomogeneousCondition_16 in
theorem mvPolynomialTotalDegreeNeg : MvPolynomialIsHomogeneousCondition_16 := by
  intro K _ d r h δ G c i h0 hh _
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := totalDegreeEqMvPolynomial (r := r) h (δ i) G i h0 hh
  refine ⟨Q₁, Q₂, -(X (IhCases.polynomialMvPolynomial_4, i) ^ δ i * mvPolynomialInProof_542 r i c G), hQ₁, hQ₂, ?_, ?_⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (IhCases.polynomialMvPolynomial_4, i) ^ δ i : MvPolynomial (IhCases r × Fin d) K)
      (mvPolynomialInProof_542 r i c G)
    have := mvPolynomialLeMul_3 (r := r) i c G
    simp only [totalDegree_X_pow] at *
    omega
  · have hg : mvPolynomialInProof_542 r i c G * (mvPolynomialInProof_60 r i - C c) = mvPolynomialInProof_60 r i ^ G - C c ^ G :=
      geom_sum₂_mul _ _ _
    have hb : mvPolynomialInProof_157 K d r c i = mvPolynomialInProof_60 r i - C c := rfl
    rw [hb]
    linear_combination (-1 : MvPolynomial (IhCases r × Fin d) K) * hsum + X (IhCases.polynomialMvPolynomial_4, i) ^ δ i * hg

end Arithmetic.BinaryForms.WittVectorWeights
