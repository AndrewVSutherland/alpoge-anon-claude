module
public import P.EffectiveHeightBounds.PrimrecPolynomials.IsPoint

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.LeibnizPowGhostComponentTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

section Taylor

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

def coeffImpl (E : Derivation K A A) (δ₀ : A) : ℕ → A → A
  | 0, F => F
  | j + 1, F => δ₀ * E (coeffImpl E δ₀ j F) - (2 * j : A) * E δ₀ * coeffImpl E δ₀ j F

def rangeFactorial_11 (p : ℕ) (E : Derivation K A A) (δ₀ ρ F : A) : A :=
  ∑ j ∈ Finset.range p,
    ((j.factorial : K)⁻¹) • ((-ρ) ^ j * δ₀ ^ (2 * (p - 1 - j)) * coeffImpl E δ₀ j F)

variable (p : ℕ) (E : Derivation K A A) (δ₀ ρ ρ₁ : A)

theorem coeffIdentity_334 (j : ℕ) (F G : A) :
    coeffImpl E δ₀ j (F + G) = coeffImpl E δ₀ j F + coeffImpl E δ₀ j G := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [coeffImpl, ih, map_add]
    ring

theorem coeffIdentity_387 {s : A} (hs : E s = 0) (j : ℕ) (F : A) :
    coeffImpl E δ₀ j (s * F) = s * coeffImpl E δ₀ j F := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [coeffImpl, ih, Derivation.leibniz, hs, smul_eq_mul, mul_zero, add_zero]
    ring

theorem rangeFactorialIdentity_3 (F G : A) :
    rangeFactorial_11 p E δ₀ ρ (F + G) = rangeFactorial_11 p E δ₀ ρ F + rangeFactorial_11 p E δ₀ ρ G := by
  simp only [rangeFactorial_11, coeffIdentity_334, mul_add, smul_add, Finset.sum_add_distrib]

theorem coeffEqZero_102 (j : ℕ) : coeffImpl E δ₀ j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [coeffImpl, ih, map_zero, mul_zero, sub_zero]

theorem rangeFactorialIdentity_4 {β : Type} (s : Finset β) (f : β → A) :
    rangeFactorial_11 p E δ₀ ρ (∑ b ∈ s, f b) = ∑ b ∈ s, rangeFactorial_11 p E δ₀ ρ (f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rangeFactorial_11, coeffEqZero_102]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, rangeFactorialIdentity_3, ih]

theorem rangeFactorialIdentity_2 {s : A} (hs : E s = 0) (F : A) :
    rangeFactorial_11 p E δ₀ ρ (s * F) = s * rangeFactorial_11 p E δ₀ ρ F := by
  simp only [rangeFactorial_11, Finset.mul_sum, coeffIdentity_387 E δ₀ hs, mul_smul_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem rangeFactorialEqPow (hp : 0 < p) (φ : A →ₐ[K] K) (hρ : φ ρ = 0) (F : A) :
    φ (rangeFactorial_11 p E δ₀ ρ F) = φ δ₀ ^ (2 * (p - 1)) * φ F := by
  rw [rangeFactorial_11, map_sum, Finset.sum_eq_single 0]
  · simp [coeffImpl]
  · intro j _ hj
    rw [map_smul, map_mul, map_mul, map_pow, map_neg, hρ, neg_zero, zero_pow hj, zero_mul,
      zero_mul, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hp) h

theorem coeffIdentity_376 (hρ : E ρ = δ₀) (F : A) (j : ℕ) :
    coeffImpl E δ₀ (j + 1) (ρ * F) =
      ρ * coeffImpl E δ₀ (j + 1) F + ((j + 1 : ℕ) : A) * δ₀ ^ 2 * coeffImpl E δ₀ j F := by
  induction j with
  | zero =>
    simp only [coeffImpl, Derivation.leibniz, hρ, smul_eq_mul]
    push_cast
    ring
  | succ j ih =>
    have hX : coeffImpl E δ₀ (j + 1) F =
        δ₀ * E (coeffImpl E δ₀ j F) - (2 * j : A) * E δ₀ * coeffImpl E δ₀ j F := rfl
    have hL : coeffImpl E δ₀ (j + 1 + 1) (ρ * F) = δ₀ * E (coeffImpl E δ₀ (j + 1) (ρ * F)) -
        (2 * ((j + 1 : ℕ) : A)) * E δ₀ * coeffImpl E δ₀ (j + 1) (ρ * F) := rfl
    have hR : coeffImpl E δ₀ (j + 1 + 1) F = δ₀ * E (coeffImpl E δ₀ (j + 1) F) -
        (2 * ((j + 1 : ℕ) : A)) * E δ₀ * coeffImpl E δ₀ (j + 1) F := rfl
    rw [hL, hR, ih]
    have hn : ∀ n : ℕ, E (n : A) = 0 := fun n => E.map_natCast n
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, hρ, hn, smul_eq_mul,
      nsmul_eq_mul, mul_zero, add_zero]
    rw [hX]
    push_cast
    ring

theorem rangeFactorialEqFactorial [CharP K p] (hp : p.Prime) (hρ : E ρ = δ₀) (F : A) :
    rangeFactorial_11 p E δ₀ ρ (ρ * F) =
      ρ ^ p * (-((((p - 1).factorial : K)⁻¹) • ((-1) ^ p * coeffImpl E δ₀ (p - 1) F))) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  set g : ℕ → A := fun j =>
    ((j.factorial : K)⁻¹) • ((-ρ) ^ (j + 1) * δ₀ ^ (2 * (n + 1 - 1 - j)) * coeffImpl E δ₀ j F)
  have hcast : ∀ j : ℕ, j + 1 ≤ n → ((j + 1 : ℕ) : K) ≠ 0 := by
    intro j hj h
    rw [CharP.cast_eq_zero_iff K (n + 1)] at h
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega) h
  have key : ∀ m, m ≤ n → ∑ j ∈ Finset.range (m + 1),
      ((j.factorial : K)⁻¹) • ((-ρ) ^ j * δ₀ ^ (2 * (n + 1 - 1 - j)) *
        coeffImpl E δ₀ j (ρ * F)) = -g m := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [g, Finset.sum_range_one, coeffImpl, pow_zero, one_mul, zero_add, pow_one]
      rw [← smul_neg]
      congr 1
      ring
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega), coeffIdentity_376 E δ₀ ρ hρ]
      have hc := hcast m hm
      have hfac : ((m + 1).factorial : K)⁻¹ * ((m + 1 : ℕ) : K) = (m.factorial : K)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have : (m.factorial : K) ≠ 0 := by
          rw [Ne, CharP.cast_eq_zero_iff K (n + 1)]
          exact (Nat.Prime.dvd_factorial hp).not.2 (by omega)
        field_simp
      have hpowImpl : δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) * δ₀ ^ 2 = δ₀ ^ (2 * (n + 1 - 1 - m)) := by
        rw [← pow_add]
        congr 1
        omega
      simp only [g]
      rw [mul_add, smul_add]
      have h2 : ((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
          (((m + 1 : ℕ) : A) * δ₀ ^ 2 * coeffImpl E δ₀ m F)) =
          (m.factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - m)) *
            coeffImpl E δ₀ m F) := by
        rw [← hfac, mul_smul, ← hpowImpl]
        congr 1
        rw [← map_natCast (algebraMap K A), Algebra.smul_def]
        ring
      rw [h2]
      have h1 : ((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
          (ρ * coeffImpl E δ₀ (m + 1) F)) =
          -(((m + 1).factorial : K)⁻¹ • ((-ρ) ^ (m + 1 + 1) * δ₀ ^ (2 * (n + 1 - 1 - (m + 1))) *
            coeffImpl E δ₀ (m + 1) F)) := by
        rw [← smul_neg]
        congr 1
        ring
      rw [h1]
      abel
  rw [rangeFactorial_11, key n le_rfl]
  simp only [g, Nat.add_sub_cancel, Nat.sub_self, mul_zero, pow_zero, mul_one]
  rw [neg_pow ρ (n + 1), mul_neg, mul_smul_comm]
  congr 2
  ring

variable (filterPadicAlgCl : ℝ → Submodule K A)

theorem powMemAdd_9
    (hmul : ∀ a b x y, x ∈ filterPadicAlgCl a → y ∈ filterPadicAlgCl b → x * y ∈ filterPadicAlgCl (a + b)) {y x : A} {b a : ℝ}
    (hy : y ∈ filterPadicAlgCl b) (hx : x ∈ filterPadicAlgCl a) (n : ℕ) : y ^ n * x ∈ filterPadicAlgCl (n * b + a) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have := hmul _ _ _ _ hy ih
    rw [pow_succ', mul_assoc]
    convert this using 2
    push_cast
    ring

theorem coeffMemMvPolynomial
    (hmul : ∀ a b x y, x ∈ filterPadicAlgCl a → y ∈ filterPadicAlgCl b → x * y ∈ filterPadicAlgCl (a + b))
    (hmono : ∀ a b, a ≤ b → filterPadicAlgCl a ≤ filterPadicAlgCl b) {c e d : ℝ}
    (hδ : δ₀ ∈ filterPadicAlgCl c) (hE : ∀ a x, x ∈ filterPadicAlgCl a → E x ∈ filterPadicAlgCl (a + e)) {F : A} (hF : F ∈ filterPadicAlgCl d)
    (j : ℕ) : coeffImpl E δ₀ j F ∈ filterPadicAlgCl (d + j * (c + e)) := by
  induction j with
  | zero => simp only [coeffImpl, Nat.cast_zero, zero_mul, add_zero]; exact hF
  | succ j ih =>
    simp only [coeffImpl]
    refine Submodule.sub_mem _ ?_ ?_
    · refine hmono _ _ (le_of_eq ?_) (hmul _ _ _ _ hδ (hE _ _ ih))
      push_cast
      ring
    · have h2 := hmul _ _ _ _ (hE _ _ hδ) ih
      have h3 : ((2 * j : ℕ) : A) * (E δ₀ * coeffImpl E δ₀ j F) ∈
          filterPadicAlgCl (c + e + (d + j * (c + e))) := by
        have h5 := nsmul_mem h2 (2 * j)
        rwa [nsmul_eq_mul] at h5
      have h4 : (2 * j : A) * E δ₀ * coeffImpl E δ₀ j F =
          ((2 * j : ℕ) : A) * (E δ₀ * coeffImpl E δ₀ j F) := by
        push_cast; ring
      rw [h4]
      refine hmono _ _ (le_of_eq ?_) h3
      push_cast
      ring

theorem rangeFactorialMemAdd
    (hmul : ∀ a b x y, x ∈ filterPadicAlgCl a → y ∈ filterPadicAlgCl b → x * y ∈ filterPadicAlgCl (a + b))
    (hmono : ∀ a b, a ≤ b → filterPadicAlgCl a ≤ filterPadicAlgCl b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ filterPadicAlgCl c) (hρ : ρ ∈ filterPadicAlgCl r) (hE : ∀ a x, x ∈ filterPadicAlgCl a → E x ∈ filterPadicAlgCl (a + e)) {F : A}
    (hF : F ∈ filterPadicAlgCl d) : rangeFactorial_11 p E δ₀ ρ F ∈ filterPadicAlgCl (d + ((p - 1 : ℕ) : ℝ) * (r + 2 * c + e)) := by
  unfold rangeFactorial_11
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  have hjpImpl : j ≤ p - 1 := by have := Finset.mem_range.1 hj; omega
  have hG := coeffMemMvPolynomial (E := E) (δ₀ := δ₀) (filterPadicAlgCl := filterPadicAlgCl) hmul hmono hδ hE hF j
  have h1 := powMemAdd_9 filterPadicAlgCl hmul hδ hG (2 * (p - 1 - j))
  have hSubmoduleIdentity_25 : -ρ ∈ filterPadicAlgCl r := Submodule.neg_mem _ hρ
  have h2 := powMemAdd_9 filterPadicAlgCl hmul hSubmoduleIdentity_25 h1 j
  rw [mul_assoc]
  refine hmono _ _ ?_ h2
  have hj' : (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hjpImpl
  have hcast : ((2 * (p - 1 - j) : ℕ) : ℝ) = 2 * (((p - 1 : ℕ) : ℝ) - j) := by
    rw [Nat.cast_mul, Nat.cast_sub hjpImpl]; push_cast; ring
  rw [hcast]
  nlinarith [mul_nonneg (sub_nonneg.2 hj') hr, mul_nonneg (sub_nonneg.2 hj') he,
    mul_nonneg (sub_nonneg.2 hj') hc, mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hc]

theorem coeffIdentity_231 (hEqInProof_46 : E ρ = δ₀) (hSizeLePow : E ρ₁ = -(ρ ^ (p - 1) * δ₀))
    (hmul : ∀ a b x y, x ∈ filterPadicAlgCl a → y ∈ filterPadicAlgCl b → x * y ∈ filterPadicAlgCl (a + b))
    (hmono : ∀ a b, a ≤ b → filterPadicAlgCl a ≤ filterPadicAlgCl b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ filterPadicAlgCl c) (hρ : ρ ∈ filterPadicAlgCl r) (hE : ∀ a x, x ∈ filterPadicAlgCl a → E x ∈ filterPadicAlgCl (a + e)) {F : A}
    (hF : F ∈ filterPadicAlgCl d) (j : ℕ) : ∃ Y, j ≤ p → Y ∈ filterPadicAlgCl (d + j * (r + 2 * c + e)) ∧
      coeffImpl E δ₀ j (ρ₁ * F) = ρ₁ * coeffImpl E δ₀ j F + ρ ^ (p - j) * Y := by
  induction j with
  | zero => exact ⟨0, fun _ => ⟨Submodule.zero_mem _, by simp [coeffImpl]⟩⟩
  | succ j ih =>
    obtain ⟨Y, hY⟩ := ih
    set G := coeffImpl E δ₀ j F with hGdef
    refine ⟨-(ρ ^ j * (δ₀ * (δ₀ * G))) + ((p - j : ℕ) : A) * (δ₀ * (δ₀ * Y)) +
      ρ * (δ₀ * E Y) - ((2 * j : ℕ) : A) * (ρ * (E δ₀ * Y)), fun hj => ?_⟩
    obtain ⟨hSubgroupZModEqSubmodule, hDifferentiableOnIdentity⟩ := hY (by omega)
    have hG := coeffMemMvPolynomial (E := E) (δ₀ := δ₀) (filterPadicAlgCl := filterPadicAlgCl) hmul hmono hδ hE hF j
    rw [← hGdef] at hG
    constructor
    · have hs : 0 ≤ r + 2 * c + e := by linarith
      have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.neg_mem _ ?_) ?_) ?_) ?_
      · have := powMemAdd_9 filterPadicAlgCl hmul     hρ (hmul _ _ _ _ hδ (hmul _ _ _ _ hδ hG)) j
        refine hmono _ _ ?_ this
        push_cast
        nlinarith [mul_nonneg hjn hc, mul_nonneg hjn hr, mul_nonneg hjn he]
      · have h5 := nsmul_mem (hmul _ _ _ _ hδ (hmul _ _ _ _ hδ hSubgroupZModEqSubmodule)) (p - j)
        rw [nsmul_eq_mul] at h5
        refine hmono _ _ ?_ h5
        push_cast
        nlinarith
      · refine hmono _ _ ?_ (hmul _ _ _ _ hρ (hmul _ _ _ _ hδ (hE _ _ hSubgroupZModEqSubmodule)))
        push_cast
        nlinarith
      · have h5 := nsmul_mem (hmul _ _ _ _ hρ (hmul _ _ _ _ (hE _ _ hδ) hSubgroupZModEqSubmodule)) (2 * j)
        rw [nsmul_eq_mul] at h5
        refine hmono _ _ ?_ h5
        push_cast
        nlinarith
    · obtain ⟨m, hm⟩ : ∃ m, p = m + j + 1 := ⟨p - j - 1, by omega⟩
      have e1 : p - j = m + 1 := by omega
      have e2 : p - (j + 1) = m := by omega
      have e3Impl : p - 1 = m + j := by omega
      rw [e1] at hDifferentiableOnIdentity
      rw [e2]
      simp only [coeffImpl]
      rw [hDifferentiableOnIdentity, ← hGdef, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow,
        hSizeLePow, hEqInProof_46, e3Impl, e1]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring

theorem rangeFactorialIdentity (hEqInProof_46 : E ρ = δ₀)
    (hSizeLePow : E ρ₁ = -(ρ ^ (p - 1) * δ₀))
    (hmul : ∀ a b x y, x ∈ filterPadicAlgCl a → y ∈ filterPadicAlgCl b → x * y ∈ filterPadicAlgCl (a + b))
    (hmono : ∀ a b, a ≤ b → filterPadicAlgCl a ≤ filterPadicAlgCl b) {c e r d : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hδ : δ₀ ∈ filterPadicAlgCl c) (hρ : ρ ∈ filterPadicAlgCl r) (hE : ∀ a x, x ∈ filterPadicAlgCl a → E x ∈ filterPadicAlgCl (a + e)) {F : A}
    (hF : F ∈ filterPadicAlgCl d) : ∃ Y ∈ filterPadicAlgCl (d + ((p - 1 : ℕ) : ℝ) * (r + 2 * c + e)),
      rangeFactorial_11 p E δ₀ ρ (ρ₁ * F) = ρ₁ * rangeFactorial_11 p E δ₀ ρ F + ρ ^ p * Y := by
  have key := fun j => coeffIdentity_231 p E δ₀ ρ ρ₁ filterPadicAlgCl hEqInProof_46 hSizeLePow hmul hmono hc he hr hδ hρ
    hE hF j
  choose submoduleInProof_94 matroidIsBaseIff using key
  refine ⟨∑ j ∈ Finset.range p, ((j.factorial : K)⁻¹) •
    ((-1 : A) ^ j * (δ₀ ^ (2 * (p - 1 - j)) * submoduleInProof_94 j)), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
    have hjpImpl : j ≤ p - 1 := by have := Finset.mem_range.1 hj; omega
    obtain ⟨hSubgroupZModEqSubmodule, -⟩ := matroidIsBaseIff j (by omega)
    have h1 := powMemAdd_9 filterPadicAlgCl hmul hδ hSubgroupZModEqSubmodule (2 * (p - 1 - j))
    have hUBound_5 : (-1 : A) ^ j * (δ₀ ^ (2 * (p - 1 - j)) * submoduleInProof_94 j) =
        ((-1 : K) ^ j) • (δ₀ ^ (2 * (p - 1 - j)) * submoduleInProof_94 j) := by
      rw [Algebra.smul_def]; simp
    rw [hUBound_5]
    refine Submodule.smul_mem _ _ (hmono _ _ ?_ h1)
    have hj' : (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hjpImpl
    have hcast : ((2 * (p - 1 - j) : ℕ) : ℝ) = 2 * (((p - 1 : ℕ) : ℝ) - j) := by
      rw [Nat.cast_mul, Nat.cast_sub hjpImpl]; push_cast; ring
    rw [hcast]
    nlinarith [mul_nonneg (sub_nonneg.2 hj') hr, mul_nonneg (sub_nonneg.2 hj') he,
      mul_nonneg (sub_nonneg.2 hj') hc]
  · unfold rangeFactorial_11
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjpImpl : j ≤ p := (Finset.mem_range.1 hj).le
    obtain ⟨-, hDifferentiableOnIdentity⟩ := matroidIsBaseIff j hjpImpl
    rw [hDifferentiableOnIdentity, mul_smul_comm, mul_smul_comm, ← smul_add]
    congr 1
    have hpowImpl : ρ ^ p = ρ ^ (p - j) * ρ ^ j := by rw [← pow_add, Nat.sub_add_cancel hjpImpl]
    rw [hpowImpl, neg_pow]
    ring

end Taylor

end Arithmetic.AbelianHeights.LeibnizPowGhostComponentTheory
