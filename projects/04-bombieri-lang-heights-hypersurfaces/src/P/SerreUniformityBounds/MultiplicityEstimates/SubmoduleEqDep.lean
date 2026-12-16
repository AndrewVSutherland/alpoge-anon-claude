module
public import P.SerreUniformityBounds.MultiplicityEstimates.PartialDerivFun

@[expose] public section

noncomputable section
namespace Corollaries.EllipticTranscendence.XPowEqNatLeOrderTheory
open MvPowerSeries IsLocalRing Finsupp

theorem isLocalRingIff_2 {F : subringInProof_51 ℂ} : F ∈ maximalIdeal (subringInProof_51 ℂ) ↔ constantCoeff F = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

theorem maximalIdealIffOrder (ol : SubringOrderCondition) {F : subringInProof_51 ℂ} {T : ℕ} :
    F ∈ maximalIdeal (subringInProof_51 ℂ) ^ T ↔ (T : ℕ∞) ≤ F.order :=
  (ol F T).2.symm

theorem finrankEqMul (μ : Fin 2 →₀ ℕ) : μ.degree = μ 0 + μ 1 := by rw [degree_eq_sum, Fin.sum_univ_two]

theorem powMemDep_3 {a b : subringInProof_51 ℂ} (ha : a ∈ maximalIdeal (subringInProof_51 ℂ)) (hb : b ∈ maximalIdeal (subringInProof_51 ℂ))
    (h : a - b ∈ maximalIdeal (subringInProof_51 ℂ) ^ 2) (p : ℕ) : a ^ p - b ^ p ∈ maximalIdeal (subringInProof_51 ℂ) ^ (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show a ^ (p + 1) - b ^ (p + 1) = a * (a ^ p - b ^ p) + (a - b) * b ^ p by ring]
    refine add_mem ?_ ?_
    · rw [pow_succ' _ (p + 1)]
      exact Ideal.mul_mem_mul ha ih
    · rw [show p + 1 + 1 = 2 + p by ring, pow_add]
      exact Ideal.mul_mem_mul h (Ideal.pow_mem_pow hb p)

theorem leadMemIdeal {a₀ a₁ : subringInProof_51 ℂ} (h₀ : a₀ ∈ maximalIdeal (subringInProof_51 ℂ)) (h₁ : a₁ ∈ maximalIdeal (subringInProof_51 ℂ))
    (e₀ : a₀ - X 0 ∈ maximalIdeal (subringInProof_51 ℂ) ^ 2) (e₁ : a₁ - X 1 ∈ maximalIdeal (subringInProof_51 ℂ) ^ 2) (p q : ℕ) :
    a₀ ^ p * a₁ ^ q - X 0 ^ p * X 1 ^ q ∈ maximalIdeal (subringInProof_51 ℂ) ^ (p + q + 1) := by
  have hX : ∀ i, (X i : subringInProof_51 ℂ) ∈ maximalIdeal (subringInProof_51 ℂ) := fun i => isLocalRingIff_2.2 (constantCoeff_X i)
  rw [show a₀ ^ p * a₁ ^ q - X 0 ^ p * X 1 ^ q = (a₀ ^ p - X 0 ^ p) * a₁ ^ q + X 0 ^ p * (a₁ ^ q - X 1 ^ q) by ring]
  refine add_mem ?_ ?_
  · rw [show p + q + 1 = (p + 1) + q by ring, pow_add]
    exact Ideal.mul_mem_mul (powMemDep_3 h₀ (hX 0) e₀ p) (Ideal.pow_mem_pow h₁ q)
  · rw [show p + q + 1 = p + (q + 1) by ring, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hX 0) p) (powMemDep_3 h₁ (hX 1) e₁ q)

theorem monomialEqSubring (a b : ℕ) (c : ℂ) : monomial (single 0 a + single 1 b) c = c • ((X 0 : subringInProof_51 ℂ) ^ a * X 1 ^ b) := by
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, mul_one, smul_eq_C_mul]
  ext μ
  rw [coeff_C_mul, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

theorem sumMemRange_26 (ol : SubringOrderCondition) (z : subringInProof_51 ℂ) (M : ℕ) : z - ∑ β ∈ Finset.range M ×ˢ Finset.range M,
    coeff (single 0 β.1 + single 1 β.2) z • ((X 0 : subringInProof_51 ℂ) ^ β.1 * X 1 ^ β.2) ∈ maximalIdeal (subringInProof_51 ℂ) ^ M := by
  classical
  rw [maximalIdealIffOrder ol]
  refine nat_le_order fun μ hμ => ?_
  rw [finrankEqMul] at hμ
  have hSingleEqFinsupp : single 0 (μ 0) + single 1 (μ 1) = μ := Finsupp.ext (Fin.forall_fin_two.2 (by simp))
  simp_rw [← monomialEqSubring, map_sub, map_sum, coeff_monomial]
  rw [Finset.sum_eq_single (μ 0, μ 1)]
  · simp [hSingleEqFinsupp]
  · intro β _ hβ
    rw [ite_eq_right_iff]
    rintro rfl
    exact (hβ (Prod.ext (by simp) (by simp))).elim
  · intro h
    exact absurd (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩) h

section Graded

variable {Γ : Type} (V : ℕ → Submodule ℂ (Γ → subringInProof_51 ℂ))
  (one : ∀ n, (1 : Γ → subringInProof_51 ℂ) ∈ V n) (mul : ∀ {a b : ℕ} {x y : Γ → subringInProof_51 ℂ}, x ∈ V a → y ∈ V b → x * y ∈ V (a + b))
include one mul

theorem sMemSubmodule {a b : ℕ} {x : Γ → subringInProof_51 ℂ} (hx : x ∈ V a) (h : a ≤ b) : x ∈ V b := by
  have := mul hx (one (b - a))
  rwa [mul_one, Nat.add_sub_cancel' h] at this

theorem comapLinearMap {a : ℕ} {x : Γ → subringInProof_51 ℂ} (hx : x ∈ V a) (p : ℕ) : x ^ p ∈ V (a * p) := by
  induction p with
  | zero => simpa using one 0
  | succ p ih => rw [pow_succ, Nat.mul_succ]; exact mul ih hx

theorem prodMemDep_2 {ι : Type} [DecidableEq ι] (s : Finset ι) (x : ι → Γ → subringInProof_51 ℂ) (n : ι → ℕ)
    (h : ∀ i ∈ s, x i ∈ V (n i)) : ∏ i ∈ s, x i ∈ V (∑ i ∈ s, n i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [Fintype Γ]

theorem isIdempotentElemEqIdeal (sep : ∀ γ γ', γ' ≠ γ → ∃ n, ∃ x ∈ V n, constantCoeff (x γ') = 0 ∧ constantCoeff (x γ) ≠ 0)
    (M : ℕ) (γ : Γ) : ∃ n, ∃ e ∈ V n, e γ - 1 ∈ maximalIdeal (subringInProof_51 ℂ) ^ M ∧
      ∀ γ' ≠ γ, e γ' ∈ maximalIdeal (subringInProof_51 ℂ) ^ M := by
  classical
  have valuationBoundTransEq : ∀ γ', ∃ n, ∃ x ∈ V n, constantCoeff (x γ) = 1 ∧ (γ' ≠ γ → constantCoeff (x γ') = 0) := fun γ' => by
    by_cases h : γ' = γ
    · exact ⟨0, 1, one 0, by simp, fun h' => (h' h).elim⟩
    · obtain ⟨n, x, hx, h₀, h₁⟩ := sep γ γ' h
      refine ⟨n, (constantCoeff (x γ))⁻¹ • x, Submodule.smul_mem _ _ hx, ?_, fun _ => ?_⟩ <;>
        simp [Pi.smul_apply, smul_eq_C_mul, h₀, h₁]
  choose n x hx h₁ h₀ using valuationBoundTransEq
  have hP := prodMemDep_2 V one mul Finset.univ x n fun γ' _ => hx γ'
  set P := ∏ γ', x γ'
  have hPMemSubmoduleDep_2 : constantCoeff (P γ) = 1 := by simp [P, Finset.prod_apply, map_prod, h₁]
  have hMaximalIdealIdentity_6 : ∀ γ' ≠ γ, P γ' ∈ maximalIdeal (subringInProof_51 ℂ) := fun γ' hγ' => isLocalRingIff_2.2 (by
    show constantCoeff ((∏ bsInProof_2, x bsInProof_2) γ') = 0
    rw [Finset.prod_apply, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ γ') (h₀ γ' hγ'))
  refine ⟨(∑ γ', n γ') * M * M, 1 - (1 - P ^ M) ^ M,
    Submodule.sub_mem _ (one _) (comapLinearMap V one mul (Submodule.sub_mem _ (one _) (comapLinearMap V one mul hP M)) M), ?_, ?_⟩
  · have : (1 - P γ ^ M) ^ M ∈ maximalIdeal (subringInProof_51 ℂ) ^ M :=
      Ideal.pow_mem_pow (isLocalRingIff_2.2 (by simp [hPMemSubmoduleDep_2])) M
    simpa using neg_mem this
  · intro γ' hγ'
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (1 : subringInProof_51 ℂ) (1 - P γ' ^ M) M
    simp only [Pi.sub_apply, Pi.one_apply, Pi.pow_apply]
    rw [show (1 : subringInProof_51 ℂ) - (1 - P γ' ^ M) ^ M = 1 ^ M - (1 - P γ' ^ M) ^ M by rw [one_pow], hc, sub_sub_cancel]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (hMaximalIdealIdentity_6 γ' hγ') M)

theorem subringNeMaximalIdeal (ol : SubringOrderCondition) (sep : ∀ γ γ', γ' ≠ γ → ∃ n, ∃ x ∈ V n, constantCoeff (x γ') = 0 ∧ constantCoeff (x γ) ≠ 0)
    (gen : ∀ γ i, ∃ n, ∃ x ∈ V n, ∃ d : ℂ, d ≠ 0 ∧ x γ ∈ maximalIdeal (subringInProof_51 ℂ) ∧
      x γ - d • X i ∈ maximalIdeal (subringInProof_51 ℂ) ^ 2) (M : ℕ) (γ : Γ) :
    ∃ L, ∀ z : subringInProof_51 ℂ, ∃ x ∈ V L, x γ - z ∈ maximalIdeal (subringInProof_51 ℂ) ^ M ∧ ∀ γ' ≠ γ, x γ' ∈ maximalIdeal (subringInProof_51 ℂ) ^ M := by
  classical
  obtain ⟨m, e, he, he₁, he₀⟩ := isIdempotentElemEqIdeal V one mul sep M γ
  have norm : ∀ i, ∃ n, ∃ g ∈ V n, g γ ∈ maximalIdeal (subringInProof_51 ℂ) ∧ g γ - X i ∈ maximalIdeal (subringInProof_51 ℂ) ^ 2 := fun i => by
    obtain ⟨n, x, hx, d, hd, h₁, h₂⟩ := gen γ i
    refine ⟨n, d⁻¹ • x, Submodule.smul_mem _ _ hx, ?_, ?_⟩
    · rw [Pi.smul_apply]
      exact Submodule.smul_of_tower_mem _ _ h₁
    · have := Submodule.smul_of_tower_mem _ d⁻¹ h₂
      rwa [smul_sub, smul_smul, inv_mul_cancel₀ hd, one_smul, ← Pi.smul_apply] at this
  obtain ⟨n₀, g₀, hg₀, hNorm_21, hNorm_19⟩ := norm 0
  obtain ⟨n₁, g₁, hg₁, hNorm_20, hNorm_18⟩ := norm 1
  set L := m + n₀ * M + n₁ * M
  set box := Finset.range M ×ˢ Finset.range M
  let G : ℕ × ℕ → Γ → subringInProof_51 ℂ := fun β => e * g₀ ^ β.1 * g₁ ^ β.2
  have hG : ∀ β ∈ box, G β ∈ V L := fun β hβ => by
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hβ
    refine sMemSubmodule V one mul (mul (mul he (comapLinearMap V one mul hg₀ β.1)) (comapLinearMap V one mul hg₁ β.2)) ?_
    have := Nat.mul_le_mul_left n₀ (Finset.mem_range.1 h₁).le
    have := Nat.mul_le_mul_left n₁ (Finset.mem_range.1 h₂).le
    omega
  have hG₀ : ∀ β, ∀ γ' ≠ γ, G β γ' ∈ maximalIdeal (subringInProof_51 ℂ) ^ M := fun β γ' hγ' => by
    simp only [G, Pi.mul_apply]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (he₀ γ' hγ'))
  have hG₁ : ∀ β k, k + 1 ≤ M → k ≤ β.1 + β.2 →
      (X 0 : subringInProof_51 ℂ) ^ β.1 * X 1 ^ β.2 - G β γ ∈ maximalIdeal (subringInProof_51 ℂ) ^ (k + 1) := fun β k hk hSubmoduleIdentity_15 => by
    simp only [G, Pi.mul_apply, Pi.pow_apply]
    rw [show X 0 ^ β.1 * X 1 ^ β.2 - e γ * g₀ γ ^ β.1 * g₁ γ ^ β.2 =
      -((e γ - 1) * (g₀ γ ^ β.1 * g₁ γ ^ β.2) + (g₀ γ ^ β.1 * g₁ γ ^ β.2 - X 0 ^ β.1 * X 1 ^ β.2)) by ring]
    refine neg_mem (add_mem ?_ ?_)
    · exact Ideal.pow_le_pow_right hk (Ideal.mul_mem_right _ _ he₁)
    · exact Ideal.pow_le_pow_right (by omega) (leadMemIdeal hNorm_21 hNorm_20 hNorm_19 hNorm_18 β.1 β.2)
  have binaryPolynomialLam : ∀ k ≤ M, ∀ z ∈ maximalIdeal (subringInProof_51 ℂ) ^ (M - k), ∃ x ∈ V L,
      x γ - z ∈ maximalIdeal (subringInProof_51 ℂ) ^ M ∧ ∀ γ' ≠ γ, x γ' ∈ maximalIdeal (subringInProof_51 ℂ) ^ M := by
    intro k
    induction k with
    | zero => exact fun _ z hz => ⟨0, Submodule.zero_mem _, by simpa using neg_mem hz, fun _ _ => by simp⟩
    | succ k ih =>
      intro hk z hz
      set K := M - (k + 1)
      let c : ℕ × ℕ → ℂ := fun β => coeff (single 0 β.1 + single 1 β.2) z
      set S := ∑ β ∈ box, c β • G β
      have hS : S ∈ V L := Submodule.sum_mem _ fun β hβ => Submodule.smul_mem _ _ (hG β hβ)
      have hBoxIdentity_5 : S γ = ∑ β ∈ box, c β • G β γ := by simp [S, Finset.sum_apply]
      have hz' : z - S γ ∈ maximalIdeal (subringInProof_51 ℂ) ^ (M - k) := by
        rw [show M - k = K + 1 by omega, hBoxIdentity_5, show z - ∑ β ∈ box, c β • G β γ = (z - ∑ β ∈ box, c β •
          ((X 0 : subringInProof_51 ℂ) ^ β.1 * X 1 ^ β.2)) + ∑ β ∈ box, c β • ((X 0 : subringInProof_51 ℂ) ^ β.1 * X 1 ^ β.2 - G β γ) by
          simp only [smul_sub, Finset.sum_sub_distrib]; ring]
        refine add_mem (Ideal.pow_le_pow_right (by omega) (sumMemRange_26 ol z M)) (Submodule.sum_mem _ fun β _ => ?_)
        by_cases hβ : K ≤ β.1 + β.2
        · exact Submodule.smul_of_tower_mem _ _ (hG₁ β K (by omega) hβ)
        · have hdegImpl : (single 0 β.1 + single 1 β.2 : Fin 2 →₀ ℕ).degree < K := by
            rw [finrankEqMul]; simp only [Finsupp.add_apply, Finsupp.single_apply]; simp; omega
          have : c β = 0 := coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hdegImpl) ((maximalIdealIffOrder ol).1 hz))
          simp [this]
      obtain ⟨x, hx, h₁, h₀⟩ := ih (by omega) _ hz'
      refine ⟨x + S, Submodule.add_mem _ hx hS, ?_, fun γ' hγ' => ?_⟩
      · rw [show (x + S) γ - z = x γ - (z - S γ) by simp; ring]
        exact h₁
      · show x γ' + (∑ β ∈ box, c β • G β) γ' ∈ _
        rw [Finset.sum_apply]
        exact add_mem (h₀ γ' hγ') (Submodule.sum_mem _ fun β _ => by
          rw [Pi.smul_apply]; exact Submodule.smul_of_tower_mem _ _ (hG₀ β γ' hγ'))
  exact ⟨L, fun z => binaryPolynomialLam M le_rfl z (by simp)⟩

theorem submoduleEqDep (ol : SubringOrderCondition) (sep : ∀ γ γ', γ' ≠ γ → ∃ n, ∃ x ∈ V n, constantCoeff (x γ') = 0 ∧ constantCoeff (x γ) ≠ 0)
    (gen : ∀ γ i, ∃ n, ∃ x ∈ V n, ∃ d : ℂ, d ≠ 0 ∧ x γ ∈ maximalIdeal (subringInProof_51 ℂ) ∧
      x γ - d • X i ∈ maximalIdeal (subringInProof_51 ℂ) ^ 2) (M : ℕ) :
    ∃ L, ∀ y : Γ → subringInProof_51 ℂ, ∃ x ∈ V L, ∀ γ, x γ - y γ ∈ maximalIdeal (subringInProof_51 ℂ) ^ M := by
  classical
  choose L hL using subringNeMaximalIdeal V one mul ol sep gen M
  refine ⟨∑ γ, L γ, fun y => ?_⟩
  choose x hx h₁ h₀ using fun γ => hL γ (y γ)
  refine ⟨∑ γ, x γ, Submodule.sum_mem _ fun γ _ =>
    sMemSubmodule V one mul (hx γ) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ γ)), fun γ => ?_⟩
  rw [Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ γ), add_sub_right_comm]
  exact add_mem (h₁ γ) (Submodule.sum_mem _ fun γ' hγ' => h₀ γ' γ (Finset.ne_of_mem_erase hγ').symm)

end Graded

end Corollaries.EllipticTranscendence.XPowEqNatLeOrderTheory
