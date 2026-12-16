module
public import P.SmallPlaneModels.DifferentialsAndResidues.ValuationSubringEqZero
public import P.SmallPlaneModels.BranchClasses.ProdGt

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

variable (k) in
def ValuationSubringCondition_11 (x : F) {ι : Type} (f : ι → F) (δ : ι → k) (α : valuationSubringInProof k F → F) : Prop :=
  α ∈ submoduleValuationSubring k F ∧ ∀ c, valuationSubringInProof_13 k x (f c • α) = δ c

theorem addIdentity_286 {n p : ℕ} (hn : 2 ≤ n) (hp : 3 ≤ p) :
    ∃ m j : ℕ, n * m + j + p = p * n + 1 ∧ n + 2 ≤ j ∧ j ≤ 2 * n + 1 ∧ m + 2 ≤ p := by
  have h1 : p + n + 1 ≤ p * n := by nlinarith
  have hmodImpl := Nat.mod_lt (p * n - p - n - 1) (by omega : 0 < n)
  have hdivImpl := Nat.div_add_mod (p * n - p - n - 1) n
  refine ⟨(p * n - p - n - 1) / n, (p * n - p - n - 1) % n + n + 2, by omega, by omega,
    by omega, ?_⟩
  by_contra hc
  have h2 : n * p ≤ n * ((p * n - p - n - 1) / n + 1) := Nat.mul_le_mul_left n (by omega)
  rw [mul_add, mul_one, mul_comm n p] at h2
  omega

variable {p : ℕ} [Fact p.Prime] [CharP F p] {x : F} (hx : CoeffSubfieldCondition k x) {ι : Type} {f : ι → F}
  {δ : ι → k} {α β : valuationSubringInProof k F → F}
include hx

theorem ValuationSubringCondition_11.valuationSubringIdentity_16 {n M : ℕ} (hM : M + p = p * n + 1)
    (hf : submoduleInProof_62 k x n ≤ Submodule.span k (Set.range f)) (hα : ValuationSubringCondition_11 k x f δ α)
    (hβ : ValuationSubringCondition_11 k x f δ β) {h : F} (hh : h ∈ submoduleInProof_62 k x M) :
    valuationSubringInProof_13 k x (h • α ^ p) = valuationSubringInProof_13 k x (h • β ^ p) := by
  obtain ⟨φ, hφ⟩ := valuationSubringIdentity_13 hx hα.1
  obtain ⟨ψ, hψ⟩ := valuationSubringIdentity_13 hx hβ.1
  refine valuationSubringIdentity_29 hx hM hα.1 hβ.1 (fun g hg => ?_) h hh
  have heq : Set.EqOn φ ψ (Set.range f) := by
    rintro _ ⟨c, rfl⟩
    rw [hφ, hψ, hα.2, hβ.2]
  have := LinearMap.eqOn_span heq (hf hg)
  rwa [hφ, hψ] at this

theorem ValuationSubringCondition_11.valuationSubringNeZero (hg : 2 ≤ genusImpl k F) {n m j : ℕ} (hn : 2 ≤ n)
    (hj : n + 2 ≤ j) (hM : n * m + j + p = p * n + 1)
    (hf : submoduleInProof_62 k x n ≤ Submodule.span k (Set.range f)) {κ : Type} {η : κ → F}
    (hη : submoduleInProof_62 k x j ≤ Submodule.span k (Set.range η)) (hα : ValuationSubringCondition_11 k x f δ α) {b : ι}
    (hb : f b ∈ submoduleInProof_62 k x n) (hδ : δ b ≠ 0) :
    ∃ (σ : Fin m → ι) (i : κ), valuationSubringInProof_13 k x (((∏ s, f (σ s)) * η i) • α ^ p) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ⟩ := valuationSubringIdentity_13 hx (powMembership_16 hα.1 p)
  have hzeroImpl : ∀ g ∈ submoduleInProof_62 k x (n * m + j), valuationSubringInProof_13 k x (g • α ^ p) = 0 := by
    intro g hg'
    have heq : Set.EqOn φ (0 : F →ₗ[k] k)
        (Set.range fun q : (Fin m → ι) × κ => (∏ s, f (q.1 s)) * η q.2) := by
      rintro _ ⟨q, rfl⟩
      rw [hφ, LinearMap.zero_apply]
      exact hcon q.1 q.2
    rw [← hφ]
    exact LinearMap.eqOn_span heq (prodGt_46 hx hg hn hj hf hη m hg')
  apply hδ
  rw [← hα.2 b]
  exact valuationSubringEqZero_5 hx hM hg hn hα.1 hzeroImpl (f b) hb

end Arithmetic.CurveReduction
