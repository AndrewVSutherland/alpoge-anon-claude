module
public import P.DiophantineApplications.CurveFunctionFields.Smooth

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial IntermediateField

namespace ArithmeticCondition_170

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem kaehlerDifferentialDerivation {t s : K} (ht : t ≠ 0)
    (h₀ : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → t ∈ O →
      s • KaehlerDifferential.D k K t ∈
        Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u})
    (h₁ : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → t⁻¹ ∈ O →
      (-(t ^ 2 * s)) • KaehlerDifferential.D k K t⁻¹ ∈
        Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}) :
    RelIndexCondition k t s := by
  have hD : (-(t ^ 2 * s)) • KaehlerDifferential.D k K t⁻¹ = s • KaehlerDifferential.D k K t := by
    rw [Derivation.leibniz_inv, smul_smul]
    congr 1
    field_simp
  unfold RelIndexCondition regularDifferentials
  simp only [Submodule.mem_iInf]
  intro O hO
  rcases O.mem_or_inv_mem t with h | h
  · exact h₀ O hO h
  · rw [← hD]
    exact h₁ O hO h

theorem traceIdentity_48 (𝓑 : MatrixIsSymmHermiteHermiteData k K) (c : Fin (𝓑.m + 1) → k⟮𝓑.t⟯) (l₀ : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K ((∑ l, algebraMap k⟮𝓑.t⟯ K (c l) * 𝓑.ω l) * 𝓑.dual l₀) = c l₀ := by
  simp only [Finset.sum_mul, map_sum, ← Algebra.smul_def, smul_mul_assoc, map_smul, 𝓑.traceEqRepr, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem intermediateFieldIdentity_8 (t : K) : k⟮t⁻¹⟯ = k⟮t⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self k t)
  · rw [adjoin_simple_le_iff]
    simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)

theorem aevalMemAdjoin (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ :=
  algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)

theorem powIdentity_218 {t : K} (ht : t ≠ 0) (x : K) (i n : ℕ) :
    -(t ^ 2 * t ^ i * x / t ^ (i + 2 + n)) = -(x * t⁻¹ ^ n) := by
  rw [pow_add, pow_add, inv_pow]
  field_simp

end ArithmeticCondition_170

open ArithmeticCondition_170

theorem isAlgebraicZeroHcomapEq : ArithmeticCondition_170 := by
  intro hred hSpanGtWithLp k K _ _ _ _ hK t ht
  obtain ⟨𝓑, rfl, hfin, hinf⟩ := hred k K hK t ht
  refine ⟨𝓑, rfl, fun a => ?_⟩
  obtain ⟨l₀, j⟩ := a
  have ht0Impl : 𝓑.t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hcomapEq : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hj : (j : ℕ) + 2 ≤ 𝓑.d l₀ := by omega
  simp only [MatrixIsSymmHermiteHermiteData.s]
  apply kaehlerDifferentialDerivation ht0Impl
  · refine (hSpanGtWithLp k K 𝓑.t _ ht hcomapEq).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hfin f hf
    have h := traceIdentity_48 𝓑 (fun l => ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
      mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aevalMemAdjoin _ _)⟩) l₀
    have he : 𝓑.t ^ (j : ℕ) * 𝓑.dual l₀ * ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
          mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aevalMemAdjoin _ _)⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [he, h]
    show 𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l₀) ∈ Algebra.adjoin k {𝓑.t}
    exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k 𝓑.t) _) (aeval_mem_adjoin_singleton k _)
  · have hFiniteDimensionalEqHcomapEq : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [intermediateFieldIdentity_8]; exact hcomapEq
    have hti : Transcendental k 𝓑.t⁻¹ := fun h => ht   (IsAlgebraic.inv_iff.1 h)
    refine (hSpanGtWithLp k K 𝓑.t⁻¹ _ hti hFiniteDimensionalEqHcomapEq).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hinf f hf
    have hmem : ∀ l, -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l) / 𝓑.t ^ 𝓑.d l) ∈ k⟮𝓑.t⟯ := fun l =>
      have ht' : 𝓑.t ∈ k⟮𝓑.t⟯ := mem_adjoin_simple_self k _
      neg_mem (div_mem (mul_mem (mul_mem (pow_mem ht' _) (pow_mem ht' _))
        (intermediateFieldIdentity_8 (k := k) 𝓑.t ▸ aevalMemAdjoin _ _)) (pow_mem ht' _))
    have h := traceIdentity_48 𝓑 (fun l => ⟨_, hmem l⟩) l₀
    have he : -(𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l₀)) * ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨_, hmem l⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [intermediateFieldIdentity_8, he, h]
    show -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l₀) / 𝓑.t ^ 𝓑.d l₀) ∈ Algebra.adjoin k {𝓑.t⁻¹}
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hj
    have hx := powIdentity_218 ht0Impl (aeval 𝓑.t⁻¹ (c l₀)) (j : ℕ) n
    rw [← hn] at hx
    rw [hx]
    exact neg_mem (mul_mem (aeval_mem_adjoin_singleton k _)
      (pow_mem (Algebra.self_mem_adjoin_singleton k _) _))

end Corollaries.Curves
