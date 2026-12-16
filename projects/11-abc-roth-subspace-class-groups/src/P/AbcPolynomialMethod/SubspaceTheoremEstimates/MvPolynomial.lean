import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ArithmeticMembership
import P.AbcPolynomialMethod.AllDegreesAbcConstants.MvPolynomial
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.AlgHomExtMemSupRightTheory
open Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section copy
variable {K : Type} [Field K] {σ : Type}

theorem totalDegreeLeB {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem mvPolynomialLeG (s t : σ) {G k : ℕ} (hk : k ≤ G) :
    (X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K)).totalDegree ≤ G := by
  have h1 := totalDegree_mul (X s ^ k * X t ^ (G - k) : MvPolynomial σ K) (G.choose k :
      MvPolynomial σ K)
  have h2 := totalDegree_mul (X s ^ k : MvPolynomial σ K) (X t ^ (G - k))
  have h3 : ((G.choose k : ℕ) : MvPolynomial σ K).totalDegree = 0 := by
    rw [← map_natCast (C : K →+* MvPolynomial σ K)]
    exact totalDegree_C _
  simp only [totalDegree_X_pow] at h2
  omega

theorem mvPolynomialBound_26 (s x t y : σ) : (X s * X x + X t * X y : MvPolynomial σ
    K).totalDegree ≤ 2 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_ <;>
      simp

theorem totalDegreeEqAeval_8 (h : MvPolynomial (Fin 2) K) {δ : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous
    δ)
    (x y s t : σ) (M : K) (G : ℕ) :
    ∃ Q₁ Q₂ Q₃ : MvPolynomial σ K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      Q₃.totalDegree ≤ 2 * G + δ ∧
      C (M ^ G) * X y ^ δ = aeval ![X x, X y] h * Q₁ + X y ^ G * Q₂ + (X s * X x + X t * X y - C
          M) * Q₃ := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * X 1 ^ (G - k)) = h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * X 1 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul (isHomogeneous_X_pow (R := K) (1
            : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := SupportMonomialSubsetWeightTheory.isHomogeneousEqPow h0 hh hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  have hAevalIdentity_4 : rename ![x, y] h = aeval ![X x, X y] h := by
    have : (rename ![x, y] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial σ K) = aeval ![X x, X y] :=
      algHom_ext fun j => by fin_cases j <;> simp
    exact DFunLike.congr_fun this h
  set L : MvPolynomial σ K := X s * X x + X t * X y with hL
  have hsum : aeval ![X x, X y] h * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₁ k)) +
      X y ^ G * (∑ k ∈ Finset.range (G + 1),
      X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) * rename ![x, y] (q₂
          k)) = X y ^ δ * L ^ G := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, hL, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have algebraMapIdentity_6 := congrArg (rename ![x, y]) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [map_mul, map_add, map_pow, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      hAevalIdentity_4] at algebraMapIdentity_6
    linear_combination (-(X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K))) * algebraMapIdentity_6
  have hg : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)) * (L - C M) = L ^ G - C M ^ G :=
    geom_sum₂_mul _ _ _
  have hL2 : L.totalDegree ≤ 2 := mvPolynomialBound_26 s x t y
  have hD : (∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)).totalDegree ≤ 2 * G := by
    refine totalDegreeLeB _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e1 := totalDegree_mul (L ^ i) (C M ^ (G - 1 - i))
    have e2 := totalDegree_pow L i
    have e3Impl := totalDegree_pow (C M : MvPolynomial σ K) (G - 1 - i)
    rw [totalDegree_C, mul_zero] at e3Impl
    have e4 := Nat.mul_le_mul_left i hL2
    omega
  refine ⟨∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ K) *
      rename ![x, y] (q₁ k),
    ∑ k ∈ Finset.range (G + 1), X s ^ k * X t ^ (G - k) * (G.choose k : MvPolynomial σ
        K) * rename ![x, y] (q₂ k),
    -(X y ^ δ * ∑ i ∈ Finset.range G, L ^ i * C M ^ (G - 1 - i)), ?_, ?_, ?_, ?_⟩
  · refine totalDegreeLeB _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolynomialLeG s t hk')
      ((totalDegree_rename_le _ _).trans (h₁ k).totalDegree_le)).trans (by omega))
  · refine totalDegreeLeB _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (mvPolynomialLeG s t hk')
      ((totalDegree_rename_le _ _).trans (h₂ k).totalDegree_le)).trans (by omega))
  · rw [totalDegree_neg]
    have := totalDegree_mul (X y ^ δ : MvPolynomial σ K) (∑ i ∈ Finset.range G, L ^ i * C M ^ (G -
        1 - i))
    rw [totalDegree_X_pow] at this
    omega
  · rw [map_pow]
    linear_combination (-1 : MvPolynomial σ K) * hsum + X y ^ δ * hg

end copy

theorem infinitePlaceBound_8 (d infinitePlaceInProof : ℕ) (G : ℕ → ℕ) (n : ℕ) :
    d * infinitePlaceInProof + ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) ≤ arithmeticRoth_33 d infinitePlaceInProof G (n + 1) := by
  induction n with
  | zero => simp [arithmeticRoth_33]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    show _ ≤ arithmeticRoth_33 d infinitePlaceInProof G (n + 1) + infinitePlaceInProof + (d - 1) * G (n + 2)
    omega

theorem infinitePlaceBound_6 (d infinitePlaceInProof : ℕ) (G : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    arithmeticRoth_33 d infinitePlaceInProof G (a + 1) ≤ arithmeticRoth_33 d infinitePlaceInProof G (b + 1) := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    refine ih.trans ?_
    show _ ≤ arithmeticRoth_33 d infinitePlaceInProof G (b + 1) + infinitePlaceInProof + (d - 1) * G (b + 2)
    omega

theorem infinitePlaceBound_4 (d infinitePlaceInProof : ℕ) (G : ℕ → ℕ) {n : ℕ} (hn : n ≤ d) :
    ∑ i : Fin d, (infinitePlaceInProof + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) + 2) else 0) ≤ arithmeticRoth_33 d infinitePlaceInProof G (n +
        1) := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have e1 := Fin.sum_univ_eq_sum_range (fun i => if i < n then (d - 1) * G (i + 2) else 0) d
  rw [e1]
  have hs : ∑ i ∈ Finset.range d, (if i < n then (d - 1) * G (i + 2) else 0) =
      ∑ i ∈ Finset.range n, (d - 1) * G (i + 2) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact infinitePlaceBound_8 d infinitePlaceInProof G n

section forms
variable {K : Type} [Field K] {d : ℕ}

def mvPolynomialInProof_522 (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K) (h i)

def mvPolynomialInProof_662 (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) : MvPolynomial (Fin d × Fin 2) K :=
  X (i, 1) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (i', 1)) ^ G ((i : ℕ) + 2)

def mvPolynomialInProof_418 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) (i : Fin
    d) :
    MvPolynomial (Fin d × Fin 2) K :=
  if n ≤ (i : ℕ) then mvPolynomialInProof_522 h i else mvPolynomialInProof_662 δ G i

def mvPolynomialInProof_43 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (Fin d × Fin 2) K :=
  ∏ i, mvPolynomialInProof_418 h δ G n i

theorem mvPolynomialBound_18 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ)
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (i : Fin d) : (mvPolynomialInProof_522 h i).totalDegree ≤ δ i := by
  have H : (mvPolynomialInProof_522 h i).IsHomogeneous (1 * δ i) := by
    unfold mvPolynomialInProof_522
    rw [aeval_def]
    refine (hh i).eval₂ _ _ (fun c => isHomogeneous_C _ c) (fun k => ?_)
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
  rw [one_mul] at H
  exact H.totalDegree_le

theorem mvPolynomialLeCard_5 {σ ι : Type} (s : Finset ι) (f : ι → σ) :
    (∏ i ∈ s, (X (f i) : MvPolynomial σ K)).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
  rw [totalDegree_X]

theorem mvPolynomialInProof_651 (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    (mvPolynomialInProof_662 (K := K) δ G i).totalDegree ≤ δ i + (d - 1) * G ((i : ℕ) + 2) := by
  unfold mvPolynomialInProof_662
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  · refine (totalDegree_pow _ _).trans ?_
    have h1 := mvPolynomialLeCard_5 (K := K) (Finset.univ.erase i) (fun i' : Fin d => (i', (1 :
        Fin 2)))
    have h2 : (Finset.univ.erase i).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1

theorem mvPolynomialLeInfinitePlace {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ →
    ℕ) {infinitePlaceInProof : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ infinitePlaceInProof) (n : ℕ) (i : Fin d) :
    (mvPolynomialInProof_418 h δ G n i).totalDegree ≤ infinitePlaceInProof + if (i : ℕ) < n then (d - 1) * G ((i : ℕ) +
        2) else 0 := by
  unfold mvPolynomialInProof_418
  by_cases hni : n ≤ (i : ℕ)
  · rw [if_pos hni, if_neg (by omega), add_zero]
    exact (mvPolynomialBound_18 h δ hh i).trans (hδ i)
  · rw [if_neg hni, if_pos (by omega)]
    exact (mvPolynomialInProof_651 δ G i).trans (by have := hδ i; omega)

theorem mvPolynomialLeInfinitePlace_2 {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G : ℕ → ℕ) {infinitePlaceInProof
    : ℕ}
    (hh : ∀ i, (h i).IsHomogeneous (δ i)) (hδ : ∀ i, δ i ≤ infinitePlaceInProof) {n : ℕ} (hn : n ≤ d) :
    (mvPolynomialInProof_43 h δ G n).totalDegree ≤ arithmeticRoth_33 d infinitePlaceInProof G (n + 1) := by
  unfold mvPolynomialInProof_43
  exact ((totalDegree_finsetProd _ _).trans
    (Finset.sum_le_sum fun i _ => mvPolynomialLeInfinitePlace G hh hδ n i)).trans (infinitePlaceBound_4
        d infinitePlaceInProof G hn)

theorem mvPolynomialEqUniv_2 (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) {j :
    ℕ} (hj : j < d) :
    mvPolynomialInProof_43 h δ G j = mvPolynomialInProof_522 h ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j,
        hj⟩, mvPolynomialInProof_418 h δ G j i ∧
    mvPolynomialInProof_43 h δ G (j + 1) = mvPolynomialInProof_662 δ G ⟨j, hj⟩ * ∏ i ∈ Finset.univ.erase ⟨j,
        hj⟩, mvPolynomialInProof_418 h δ G j i := by
  constructor
  · rw [mvPolynomialInProof_43, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    simp [mvPolynomialInProof_418]
  · rw [mvPolynomialInProof_43, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
    congr 1
    · simp [mvPolynomialInProof_418]
    · refine Finset.prod_congr rfl fun i hmem => ?_
      have hNeInProof : (i : ℕ) ≠ j := fun e => (Finset.mem_erase.1 hmem).1 (Fin.ext e)
      simp only [mvPolynomialInProof_418]
      by_cases h1 : j ≤ (i : ℕ)
      · rw [if_pos (by omega), if_pos h1]
      · rw [if_neg (by omega), if_neg h1]

variable {ι : Type}

def arithmeticRoth_79 (a cc : ι) : Fin d × Fin 2 → ι × Fin d := fun q => (![a, cc] q.2, q.1)

def mvPolynomialInProof_681 (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) (n : ℕ) :
    MvPolynomial (ι × Fin d) K :=
  rename (arithmeticRoth_79 a cc) (mvPolynomialInProof_43 h δ G n)

theorem renameEqAeval_5 (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (arithmeticRoth_79 a cc) (mvPolynomialInProof_522 h i) = aeval ![X (a, i), X (cc, i)] (h i) := by
  have : (rename (arithmeticRoth_79 a cc)).comp
      (aeval (![X (i, 0), X (i, 1)] : Fin 2 → MvPolynomial (Fin d × Fin 2) K)) =
      (aeval ![X (a, i), X (cc, i)] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (ι × Fin d) K) :=
    algHom_ext fun b => by fin_cases b <;> simp [arithmeticRoth_79]
  exact DFunLike.congr_fun this (h i)

theorem renameMvPolynomial (a cc : ι) (δ : Fin d → ℕ) (G : ℕ → ℕ) (i : Fin d) :
    rename (arithmeticRoth_79 a cc) (mvPolynomialInProof_662 (K := K) δ G i) =
      X (cc, i) ^ δ i * (∏ i' ∈ Finset.univ.erase i, X (cc, i')) ^ G ((i : ℕ) + 2) := by
  simp [mvPolynomialInProof_662, arithmeticRoth_79, map_prod]

theorem mvPolynomialEqAeval_20 (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    mvPolynomialInProof_681 a cc h δ G 0 = ∏ i, aeval ![X (a, i), X (cc, i)] (h i) := by
  unfold mvPolynomialInProof_681 mvPolynomialInProof_43
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => by
      rw [mvPolynomialInProof_418, if_pos (Nat.zero_le _), renameEqAeval_5]

theorem mvPolynomialEqProd_3 (a cc : ι) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ → ℕ) :
    ∃ e : Fin d → ℕ, mvPolynomialInProof_681 a cc h δ G d = ∏ i, X (cc, i) ^ e i := by
  let P : MvPolynomial (ι × Fin d) K → Prop := fun f => ∃ e : Fin d → ℕ, f = ∏ i, X (cc, i) ^ e i
  have hmul : ∀ f g, P f → P g → P (f * g) := by
    rintro f g ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
    exact ⟨e₁ + e₂, by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, pow_add]⟩
  have honeImpl : P 1 := ⟨0, by simp⟩
  have hpowImpl : ∀ f (n : ℕ), P f → P (f ^ n) := by
    rintro f n ⟨e, rfl⟩
    exact ⟨fun i => e i * n, by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm⟩
  have hX : ∀ i : Fin d, P (X (cc, i)) := by
    intro i
    refine ⟨Pi.single i 1, ?_⟩
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  have hprodImpl : ∀ s : Finset (Fin d), P (∏ i ∈ s, X (cc, i)) :=
    fun s => Finset.prod_induction _ P hmul honeImpl fun i _ => hX i
  show P (mvPolynomialInProof_681 a cc h δ G d)
  unfold mvPolynomialInProof_681 mvPolynomialInProof_43
  rw [map_prod]
  refine Finset.prod_induction _ P hmul honeImpl fun i _ => ?_
  rw [mvPolynomialInProof_418, if_neg (not_le.2 i.isLt), renameMvPolynomial]
  exact hmul _ _ (hpowImpl _ _ (hX i)) (hpowImpl _ _ (hprodImpl _))

theorem totalDegreeEqMvPolynomial_2 (a cc s₀ t₀ : ι) {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d → ℕ} (G :
    ℕ → ℕ) (M : K)
    {infinitePlaceInProof : ℕ} (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ infinitePlaceInProof) {j : ℕ} (hj : j < d) :
    ∃ A B Cc : MvPolynomial (ι × Fin d) K,
      A.totalDegree ≤ (d - 1) * G (j + 2) + 2 * G (j + 2) ∧
      B.totalDegree ≤ arithmeticRoth_33 d infinitePlaceInProof G (j + 1) + (G (j + 2) + infinitePlaceInProof) ∧
      Cc.totalDegree ≤ arithmeticRoth_33 d infinitePlaceInProof G (j + 1) + (d - 1) * G (j + 2) + (2 * G (j + 2) + infinitePlaceInProof) ∧
      C (M ^ G (j + 2)) * mvPolynomialInProof_681 a cc h δ G (j + 1) = mvPolynomialInProof_681 a cc h δ G j * A +
        (∏ i, X (cc, i)) ^ G (j + 2) * B +
        (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M) * Cc := by
  obtain ⟨hF, hF1Impl⟩ := mvPolynomialEqUniv_2 h δ G hj
  set i0 : Fin d := ⟨j, hj⟩ with hi0Impl
  obtain ⟨Q₁, Q₂, Q₃, d1, d2, d3, hE⟩ := totalDegreeEqAeval_8 (h i0) (hh i0).1 (hh i0).2.1
    (a, i0) (cc, i0) (s₀, i0) (t₀, i0) M (G (j + 2))
  set R := ∏ i ∈ Finset.univ.erase i0, mvPolynomialInProof_418 h δ G j i with hR
  set C' : MvPolynomial (ι × Fin d) K := (∏ i' ∈ Finset.univ.erase i0, X (cc, i')) ^ G (j +
      2) with hC'
  have rangeConst : (X (cc, i0) : MvPolynomial (ι × Fin d) K) ^ G (j + 2) * C' = (∏ i, X (cc, i)) ^ G (j
      + 2) := by
    rw [hC', ← mul_pow]
    exact congrArg (· ^ G (j + 2)) (Finset.mul_prod_erase Finset.univ
      (fun i => (X (cc, i) : MvPolynomial (ι × Fin d) K)) (Finset.mem_univ i0))
  have hM : rename (arithmeticRoth_79 a cc) (mvPolynomialInProof_662 (K := K) δ G i0) = X (cc, i0) ^ δ i0 * C' :=
    renameMvPolynomial a cc δ G i0
  have hidImpl : C (M ^ G (j + 2)) * mvPolynomialInProof_681 a cc h δ G (j + 1) = mvPolynomialInProof_681 a cc h δ G j * (C' * Q₁) +
      (∏ i, X (cc, i)) ^ G (j + 2) * (rename (arithmeticRoth_79 a cc) R * Q₂) +
      (X (s₀, i0) * X (a, i0) + X (t₀, i0) * X (cc, i0) - C M) * (rename (arithmeticRoth_79 a cc) R * C'
          * Q₃) := by
    unfold mvPolynomialInProof_681
    rw [hF1Impl, hF, map_mul, map_mul, hM, renameEqAeval_5]
    linear_combination (rename (arithmeticRoth_79 a cc) R * C') * hE + (rename (arithmeticRoth_79 a cc) R *
        Q₂) * rangeConst
  have hInsertNotMem : R.totalDegree ≤ arithmeticRoth_33 d infinitePlaceInProof G (j + 1) :=
    ((totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      mvPolynomialLeInfinitePlace G (fun i => (hh i).2.1) (fun i => (hh i).2.2) j i).trans
      (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)))).trans (infinitePlaceBound_4 d infinitePlaceInProof G
          hj.le)
  have hTotalDegreeRenameLeIdentity := (totalDegree_rename_le (arithmeticRoth_79 a cc) R).trans hInsertNotMem
  have hTotalDegreeEqBy_10 : C'.totalDegree ≤ (d - 1) * G (j + 2) := by
    refine (totalDegree_pow _ _).trans ?_
    have h1 := mvPolynomialLeCard_5 (K := K) (Finset.univ.erase i0) (fun i' : Fin d => (cc, i'))
    have h2 : (Finset.univ.erase i0).card = d - 1 := by simp
    rw [h2] at h1
    rw [Nat.mul_comm (d - 1)]
    exact Nat.mul_le_mul_left _ h1
  have hδ := (hh i0).2.2
  refine ⟨C' * Q₁, rename (arithmeticRoth_79 a cc) R * Q₂, rename (arithmeticRoth_79 a cc) R * C' * Q₃, ?_,
      ?_, ?_, hidImpl⟩
  · exact (totalDegree_mul _ _).trans (by omega)
  · exact (totalDegree_mul _ _).trans (by omega)
  · have e1 := totalDegree_mul (rename (arithmeticRoth_79 a cc) R * C') Q₃
    have e2 := totalDegree_mul (rename (arithmeticRoth_79 a cc) R) C'
    omega

end forms

theorem grpOverMemAdd {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} [Fintype
    ι] [Fintype κ]
    [DecidableEq ι] {d m k kkImpl infinitePlaceInProof kY : ℕ} {r : Pt p (κ × Fin d) (idealMvPowerSeries K fun _ : ι × Fin d => m + 1)}
    {mvPolynomialIffValuation : ℕ → ι} {τ : ι → ℝ} {γ : ℕ → ℝ} {g G : ℕ → ℕ} {a cc s₀ t₀ : ι} {M₀ : K}
    {Y : idealMvPowerSeries K fun _ : ι × Fin d => m + 1} {realInProof_134 : ℝ} {h : Fin d → MvPolynomial (Fin 2) K} {δ : Fin d
        → ℕ}
    (hd : 1 ≤ d) (hM : M₀ ≠ 0) (hτ : ∀ x, 0 ≤ τ x)
    (hst : ∀ j, 1 ≤ j → j ≤ d → mvPolynomialIffValuation j = cc ∧ g j = G (j + 1) ∧
      realInProof_134 + max (τ a) (τ cc) * arithmeticRoth_33 d infinitePlaceInProof G (j + 1) ≤ γ j)
    (hkkImpl : kY + 4 * (arithmeticRoth_33 d infinitePlaceInProof G (d + 1) + G (d + 1) + infinitePlaceInProof + 2) ≤ kkImpl) (hk : 2 * kkImpl ≤ k)
    (hrel : ∀ i, grpOver p _ K (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C M₀) ∈ submoduleInProof_15 p K (m +
        1) k r)
    (hh : ∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ infinitePlaceInProof)
    (hHahnSeriesIdentity : Y ∈ submoduleDep p (fun _ : ι × Fin d => m + 1) K 1 kY)
    (hYMemSubmoduleDep : Y ∈ submoduleDep p (fun _ : ι × Fin d => m + 1) K (fun x => τ x.1) realInProof_134)
    (hF1Impl : Y * grpOver p _ K (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (submoduleInProof_280 p K d m k r mvPolynomialIffValuation τ γ g 1 ⊔ submoduleInProof_15 p K (m + 1) k r) * submoduleDep p (fun _ : ι × Fin d => m +
          1) K 1 kkImpl) :
    ∃ e : Fin d → ℕ, Y * grpOver p _ K (∏ i, X (cc, i) ^ e i) ∈ submoduleInProof_280 p K d m k r mvPolynomialIffValuation τ γ g (d +
        1) := by
  obtain ⟨e, he⟩ := mvPolynomialEqProd_3 (K := K) a cc h δ G
  refine ⟨e, ?_⟩
  rw [← he]
  have hmxImpl : 0 ≤ max (τ a) (τ cc) := le_max_of_le_left (hτ a)
  have hMulEqAlgebraMap : ∀ v : Fin d × Fin 2, (fun x : ι × Fin d => τ x.1) (arithmeticRoth_79 a cc v) ≤ max (τ
      a) (τ cc) := by
    rintro ⟨i, b⟩
    fin_cases b
    · first | exact le_max_left _ _ | simp [arithmeticRoth_79]
    · first | exact le_max_right _ _ | simp [arithmeticRoth_79]
  have hdegImpl : ∀ n, 1 ≤ n → n ≤ d →
      Y * grpOver p _ K (mvPolynomialInProof_681 a cc h δ G n) ∈ submoduleDep p (fun _ : ι × Fin d => m + 1) K 1 (k : ℝ) ∧
      Y * grpOver p _ K (mvPolynomialInProof_681 a cc h δ G n) ∈ submoduleDep p (fun _ : ι × Fin d => m + 1) K (fun x => τ
          x.1) (γ n) := by
    intro n h1 hn
    have hdn := mvPolynomialLeInfinitePlace_2 G (fun i => (hh i).2.1) (fun i => (hh i).2.2) hn
    have hmono := infinitePlaceBound_6 d infinitePlaceInProof G hn
    obtain ⟨-, -, hγ⟩ := hst n h1 hn
    constructor
    · have hb := totalDegreeMembership (p := p) (m := m) (mvPolynomialInProof_681 a cc h δ G n)
        ((totalDegree_rename_le _ _).trans (hdn.trans hmono))
      refine qMemDep (mulMemDep hHahnSeriesIdentity hb) ?_
      exact_mod_cast (show kY + arithmeticRoth_33 d infinitePlaceInProof G (d + 1) ≤ k by omega)
    · have hb := grpOverMemSubmoduleDep_8 (p := p) (m := m) (ω := fun x : ι × Fin d => τ
        x.1) hmxImpl (arithmeticRoth_79 a cc) hMulEqAlgebraMap (mvPolynomialInProof_43 h δ G n)
      refine qMemDep (mulMemDep hYMemSubmoduleDep hb) (le_trans ?_ hγ)
      have hc : ((mvPolynomialInProof_43 h δ G n).totalDegree : ℝ) ≤ arithmeticRoth_33 d infinitePlaceInProof G (n + 1) := by
          exact_mod_cast hdn
      linarith [mul_le_mul_of_nonneg_left hc hmxImpl]
  refine arithmeticMembership_2 (rr := r) (τ := fun x : ι × Fin d => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, grpOver p (fun _ : ι × Fin d => m + 1) K (X (mvPolynomialIffValuation j, i))) ^ g j)
    (kkImpl := kkImpl) (fun n => Y * grpOver p _ K (mvPolynomialInProof_681 a cc h δ G n)) hd hk ?_ ?_ hdegImpl
  · show Y * grpOver p _ K (mvPolynomialInProof_681 a cc h δ G 0) ∈ _
    rw [mvPolynomialEqAeval_20]
    exact hF1Impl
  · intro j hj _
    obtain ⟨hLeadingCoeffIdentity, hg, -⟩ := hst (j + 1) (by omega) (by omega)
    obtain ⟨A, B, Cc, dA, dBImpl, modularFormDiscriminant_2, hidImpl⟩ := totalDegreeEqMvPolynomial_2 a cc s₀ t₀ G M₀ hh hj
    have hg' : g (j + 1) = G (j + 2) := hg
    have hA1 : (d - 1) * G (j + 2) ≤ arithmeticRoth_33 d infinitePlaceInProof G (j + 2) := by
      show _ ≤ arithmeticRoth_33 d infinitePlaceInProof G (j + 1) + infinitePlaceInProof + (d - 1) * G (j + 2)
      omega
    have hA : (d - 1) * G (j + 2) ≤ arithmeticRoth_33 d infinitePlaceInProof G (d + 1) :=
      hA1.trans (infinitePlaceBound_6 d infinitePlaceInProof G (show j + 1 ≤ d by omega))
    have hDenEqOne : arithmeticRoth_33 d infinitePlaceInProof G (j + 1) ≤ arithmeticRoth_33 d infinitePlaceInProof G (d + 1) := infinitePlaceBound_6 d infinitePlaceInProof G hj.le
    have hG : G (j + 2) ≤ arithmeticRoth_33 d infinitePlaceInProof G (d + 1) + G (d + 1) := by
      by_cases h1 : d = 1
      · have : j + 2 = d + 1 := by omega
        rw [this]
        omega
      · have : G (j + 2) ≤ (d - 1) * G (j + 2) := Nat.le_mul_of_pos_left _ (by omega)
        omega
    have hb : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → N ≤ kkImpl →
        grpOver p (fun _ : ι × Fin d => m + 1) K f ∈ submoduleDep p (fun _ : ι × Fin d => m + 1) K 1 (kkImpl : ℝ) :=
      fun f N hf hN => totalDegreeMembership f (hf.trans hN)
    have hYbEqLam : ∀ f : MvPolynomial (ι × Fin d) K, ∀ N : ℕ, f.totalDegree ≤ N → kY + N ≤ kkImpl →
        Y * grpOver p (fun _ : ι × Fin d => m + 1) K f ∈ submoduleDep p (fun _ : ι × Fin d => m + 1) K 1 (kkImpl :
            ℝ) :=
      fun f N hf hN => qMemDep (mulMemDep hHahnSeriesIdentity (totalDegreeMembership f hf)) (by exact_mod_cast hN)
    have hc : M₀ ^ G (j + 2) ≠ 0 := pow_ne_zero _ hM
    show Y * grpOver p _ K (mvPolynomialInProof_681 a cc h δ G (j + 1)) ∈ (Submodule.span K
        {(∏ i, grpOver p (fun _ : ι × Fin d => m + 1) K (X (mvPolynomialIffValuation (j + 1), i))) ^ g (j +
            1)} ⊔ submoduleInProof_15 p K (m + 1) k r ⊔
        Submodule.span K {Y * grpOver p _ K (mvPolynomialInProof_681 a cc h δ G j)}) * submoduleDep p (fun _ : ι × Fin d => m
            + 1) K 1 (kkImpl : ℝ)
    rw [hLeadingCoeffIdentity, hg']
    refine (Submodule.smul_mem_iff _ hc).1 ?_
    have hEqInProof_34 := congrArg (grpOver p (fun _ : ι × Fin d => m + 1) K) hidImpl
    simp only [map_add, map_mul, map_pow, map_prod, grpOverIdentity_5] at hEqInProof_34
    have key : (M₀ ^ G (j + 2)) • (Y * grpOver p _ K (mvPolynomialInProof_681 a cc h δ G (j + 1))) =
        Y * grpOver p _ K (mvPolynomialInProof_681 a cc h δ G j) * grpOver p _ K A +
        (∏ i, grpOver p (fun _ : ι × Fin d => m + 1) K (X (cc, i))) ^ G (j + 2) * (Y * grpOver p _ K B) +
        grpOver p _ K (X (s₀, ⟨j, hj⟩) * X (a, ⟨j, hj⟩) + X (t₀, ⟨j, hj⟩) * X (cc, ⟨j, hj⟩) - C M₀) *
          (Y * grpOver p _ K Cc) := by
      rw [Algebra.smul_def, map_pow]
      linear_combination Y * hEqInProof_34
    rw [key]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (hb A _ dA (by omega))
    · exact Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
        (hYbEqLam B _ dBImpl (by omega))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_right (hrel _)))
        (hYbEqLam Cc _ modularFormDiscriminant_2 (by omega))

end ExplicitBounds.SubspaceTheorem.AlgHomExtMemSupRightTheory

namespace ExplicitBounds.SubspaceTheorem
open Arithmetic
open ArithmeticProofFramework

theorem infinitePlaceHaveI : PrimeInfinitePlaceCondition := by
  intro p _ ι κ _ _ _ d m k kkImpl infinitePlaceInProof kY r mvPolynomialIffValuation τ γ g G a cc s₀ t₀ M₀ Y realInProof_134 h δ hd _ hM hτ hst hkkImpl hk
      hrel hh hHahnSeriesIdentity hYMemSubmoduleDep hF1Impl
  haveI : CharP (ResidueGeometry.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p)).injective p
  have hM' : ((M₀ : ℤ) : ResidueGeometry.PrimeFieldClosure p) ≠ 0 := fun e => hM ((CharP.intCast_eq_zero_iff
      (ResidueGeometry.PrimeFieldClosure p) p M₀).1 e)
  exact AlgHomExtMemSupRightTheory.grpOverMemAdd hd hM' hτ hst hkkImpl hk hrel hh hHahnSeriesIdentity hYMemSubmoduleDep hF1Impl

end ExplicitBounds.SubspaceTheorem
