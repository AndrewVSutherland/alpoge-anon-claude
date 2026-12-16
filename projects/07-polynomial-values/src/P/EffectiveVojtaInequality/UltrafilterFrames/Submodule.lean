module
public import P.EffectiveFunctionFields.PlaceDeterminants.Bound

@[expose] public section

noncomputable section
open Matrix Module

namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.ModelSubmoduleCondition

theorem mulEqZ_8 {x : ℚ} {m : ℕ} (h : x.den ∣ m) : ∃ z : ℤ, x * m = z := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨x.num * k, by push_cast; rw [← mul_assoc, Rat.mul_den_eq_num]⟩

theorem padicNormLeOne_8 (p : ℕ) [Fact p.Prime] {x : ℚ} {m : ℕ} (h : x.den ∣ m) :
    padicNorm p (x * m) ≤ 1 := by
  obtain ⟨z, hz⟩ := mulEqZ_8 h
  rw [hz]
  exact padicNorm.of_int z

theorem padicNormLeOne_5 (p : ℕ) [Fact p.Prime] {x y : ℚ} (hx : padicNorm p x ≤ 1) (hy : padicNorm p y ≤ 1) :
    padicNorm p (x * y) ≤ 1 := by
  rw [padicNorm.mul]
  exact (mul_le_mul hx hy (padicNorm.nonneg y) zero_le_one).trans_eq (one_mul 1)

theorem denDivisibility_9 {ι κ : Type} [Fintype κ] (s : Finset ι) (f : ι → Matrix κ κ ℚ) {i : ι} (hi : i ∈ s)
    (a b : κ) : (f i a b).den ∣ ∏ i ∈ s, ∏ a, ∏ b, (f i a b).den :=
  ((Finset.dvd_prod_of_mem (fun b => (f i a b).den) (Finset.mem_univ b)).trans
    (Finset.dvd_prod_of_mem (fun a => ∏ b, (f i a b).den) (Finset.mem_univ a))).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ a, ∏ b, (f i a b).den) hi)

theorem denNeZero_7 {ι κ : Type} [Fintype κ] (s : Finset ι) (f : ι → Matrix κ κ ℚ) :
    ∏ i ∈ s, ∏ a, ∏ b, (f i a b).den ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ =>
    Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_ne_zero _

def submoduleInProof_55 {κ : Type} [Fintype κ] (M : Nat.Primes → Matrix κ κ ℚ) (D : ℕ) : Submodule ℤ (κ → ℤ) where
  carrier := {y | ∀ (q : Nat.Primes) a, padicNorm q ((M q *ᵥ fun c => (y c : ℚ) / D) a) ≤ 1}
  add_mem' := by
    intro y z hy hz
    simp only [Set.mem_ofPred_eq] at hy hz ⊢
    intro q a
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h : (fun c => (((y + z) c : ℤ) : ℚ) / D) = (fun c => (y c : ℚ) / D) + fun c => (z c : ℚ) / D := by
      funext c
      simp [add_div]
    rw [h, mulVec_add, Pi.add_apply]
    exact padicNorm.nonarchimedean.trans (max_le (hy q a) (hz q a))
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro q a
    simp [mulVec, dotProduct]
  smul_mem' := by
    intro m y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    intro q a
    have h : (fun c => (((m • y) c : ℤ) : ℚ) / D) = (m : ℚ) • fun c => (y c : ℚ) / D := by
      funext c
      simp [mul_div_assoc]
    rw [h, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    exact padicNormLeOne_5 q (padicNorm.of_int m) (hy q a)

theorem submoduleIffPrimes {κ : Type} [Fintype κ] {M : Nat.Primes → Matrix κ κ ℚ} {D : ℕ} {y : κ → ℤ} :
    y ∈ submoduleInProof_55 M D ↔ ∀ (q : Nat.Primes) a, padicNorm q ((M q *ᵥ fun c => (y c : ℚ) / D) a) ≤ 1 :=
  Iff.rfl

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.ModelSubmoduleCondition

namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.ModelSubmoduleCondition

theorem primesPrime : PrimesMatrixCondition_10 := by
  intro κ _ _ M hfin hdetImpl
  classical
  have hF : ∀ q : Nat.Primes, Fact (q : ℕ).Prime := fun q => ⟨q.2⟩
  have hS : ∀ q, M q ∈ hfin.toFinset := fun q => hfin.mem_toFinset.2 ⟨q, rfl⟩
  obtain ⟨N, hN, inlInr⟩ : ∃ N : ℕ, (∀ q a b, (M q a b).den ∣ N) ∧ N ≠ 0 :=
    ⟨_, fun q a b => denDivisibility_9 _ id (hS q) a b, denNeZero_7 _ id⟩
  obtain ⟨D, hD, hD0⟩ : ∃ D : ℕ, (∀ q a b, ((M q)⁻¹ a b).den ∣ D) ∧ D ≠ 0 :=
    ⟨_, fun q a b => denDivisibility_9 _ (·⁻¹) (hS q) a b, denNeZero_7 _ (·⁻¹)⟩
  obtain ⟨E, hE, hE0⟩ : ∃ E : ℕ, (∀ p q a b, ((M p * (M q)⁻¹) a b).den ∣ E) ∧ E ≠ 0 :=
    ⟨_, fun p q a b => denDivisibility_9 (i := (M p, M q)) (hfin.toFinset ×ˢ hfin.toFinset)
      (fun A : Matrix κ κ ℚ × Matrix κ κ ℚ => A.1 * A.2⁻¹) (Finset.mem_product.2 ⟨hS p, hS q⟩) a b,
      denNeZero_7 (hfin.toFinset ×ˢ hfin.toFinset) (fun A : Matrix κ κ ℚ × Matrix κ κ ℚ => A.1 * A.2⁻¹)⟩
  have hAdjoinMembership_3 : (D : ℚ) ≠ 0 := by exact_mod_cast hD0
  have hNlt : ∀ y : κ → ℤ, ((D * N : ℕ) : ℤ) • y ∈ submoduleInProof_55 M D := by
    intro y
    rw [submoduleIffPrimes]
    intro q a
    have := hF q
    simp only [mulVec, dotProduct]
    refine padicNorm.sum_le' (fun c _ => ?_) zero_le_one
    have h : M q a c * ((((((D * N : ℕ) : ℤ) • y) c : ℤ) : ℚ) / D) = M q a c * N * y c := by
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
    rw [h]
    exact padicNormLeOne_5 q (padicNormLeOne_8 q (hN q a c)) (padicNorm.of_int _)
  have hrank : finrank ℤ (submoduleInProof_55 M D) = Fintype.card κ := by
    refine le_antisymm ((Submodule.finrank_le _).trans (by simp)) ?_
    let f : (κ → ℤ) →ₗ[ℤ] submoduleInProof_55 M D :=
      LinearMap.codRestrict _ (((D * N : ℕ) : ℤ) • LinearMap.id) fun y => by
        rw [LinearMap.smul_apply, LinearMap.id_apply]
        exact hNlt y
    have hf : Function.Injective f := by
      intro y z h
      funext c
      simpa [f, hD0, inlInr] using congrFun (congrArg Subtype.val h) c
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  let b := (finBasisOfFinrankEq ℤ (submoduleInProof_55 M D) hrank).reindex (Fintype.equivFin κ).symm
  let B : Matrix κ κ ℚ := Matrix.of fun c j => ((b j : κ → ℤ) c : ℚ) / D
  have hrepr : ∀ (y : κ → ℤ) (hy : y ∈ submoduleInProof_55 M D),
      B *ᵥ (fun j => (b.repr ⟨y, hy⟩ j : ℚ)) = fun c => (y c : ℚ) / D := by
    intro y hy
    funext c
    have h := congrArg (fun z : submoduleInProof_55 M D => ((z : κ → ℤ) c : ℚ)) (b.sum_repr ⟨y, hy⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_sum, Int.cast_mul] at h
    rw [← h]
    simp only [B, mulVec, dotProduct, of_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hB : IsUnit B.det := by
    let C : Matrix κ κ ℚ := Matrix.of fun j m => (b.repr ⟨_, hNlt (Pi.single m 1)⟩ j : ℚ)
    refine isUnit_det_of_right_inverse (B := (N : ℚ)⁻¹ • C) ?_
    ext c m
    have h := congrFun (hrepr _ (hNlt (Pi.single m 1))) c
    simp only [mulVec, dotProduct] at h
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_apply]
    simp only [C, of_apply]
    rw [h, one_apply]
    have hLogBound_45 : (N : ℚ) ≠ 0 := by exact_mod_cast inlInr
    split_ifs with hcmImpl
    · subst hcmImpl
      simp
      field_simp
    · simp [hcmImpl]
  refine ⟨B, hB.ne_zero, fun q a a' => ⟨?_, ?_⟩⟩
  · have h := (b a').2
    rw [submoduleIffPrimes] at h
    simpa [B, mul_apply, mulVec, dotProduct] using h q a
  · have := hF q
    obtain ⟨z, hz⟩ : ∃ z : κ → ℤ, ∀ c, (M q)⁻¹ c a' * D = z c :=
      ⟨fun c => (mulEqZ_8 (hD q c a')).choose,
        fun c => (mulEqZ_8 (hD q c a')).choose_spec⟩
    obtain ⟨s, e, hs0, hsq, insertInProof_7⟩ : ∃ s e : ℕ, 0 < s ∧ ¬ (q : ℕ) ∣ s ∧ (q : ℕ) ^ e * s = E :=
      ⟨_, _, Nat.ordCompl_pos _ hE0, Nat.not_dvd_ordCompl q.2 hE0, Nat.ordProj_mul_ordCompl_eq_self E q⟩
    have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs0.ne'
    let y : κ → ℤ := fun c => (s : ℤ) * z c
    have hyx : (fun c => (y c : ℚ) / D) = (s : ℚ) • fun c => (M q)⁻¹ c a' := by
      funext c
      simp only [y, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [← hz c]
      field_simp
    have hy : y ∈ submoduleInProof_55 M D := by
      rw [submoduleIffPrimes]
      intro p a''
      have := hF p
      rw [hyx, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hcol : (M p *ᵥ fun c => (M q)⁻¹ c a') a'' = (M p * (M q)⁻¹) a'' a' := by
        simp [mulVec, dotProduct, mul_apply]
      rw [hcol]
      by_cases hpq : p = q
      · subst hpq
        rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdetImpl p)), one_apply]
        split_ifs <;> simp [padicNorm.of_nat]
      · have hP : padicNorm p (((q : ℕ) ^ e : ℕ) : ℚ) = 1 := by
          rw [padicNorm.nat_eq_one_iff]
          intro h
          exact hpq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 q.2).1 (p.2.dvd_of_dvd_pow h)))
        have hq0Impl : ((q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast q.2.ne_zero
        have h : (s : ℚ) * (M p * (M q)⁻¹) a'' a' = (M p * (M q)⁻¹) a'' a' * E / (((q : ℕ) ^ e : ℕ) : ℚ) := by
          rw [← insertInProof_7]
          push_cast
          field_simp
        rw [h, padicNorm.div, hP, div_one]
        exact padicNormLeOne_8 p (hE p q a'' a')
    have hc := hrepr y hy
    rw [hyx] at hc
    have hinv : (s : ℚ) • (B⁻¹ *ᵥ fun c => (M q)⁻¹ c a') = fun j => (b.repr ⟨y, hy⟩ j : ℚ) := by
      rw [← mulVec_smul, ← hc, mulVec_mulVec, nonsing_inv_mul _ hB, one_mulVec]
    have hk : (B⁻¹ *ᵥ fun c => (M q)⁻¹ c a') a = (b.repr ⟨y, hy⟩ a : ℚ) / s := by
      rw [eq_div_iff hs', mul_comm]
      simpa using congrFun hinv a
    have hentry : (B⁻¹ * (M q)⁻¹) a a' = (B⁻¹ *ᵥ fun c => (M q)⁻¹ c a') a := by
      simp [mulVec, dotProduct, mul_apply]
    rw [Matrix.mul_inv_rev, hentry, hk, padicNorm.div, (padicNorm.nat_eq_one_iff s).2 hsq, div_one]
    exact padicNorm.of_int _

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
