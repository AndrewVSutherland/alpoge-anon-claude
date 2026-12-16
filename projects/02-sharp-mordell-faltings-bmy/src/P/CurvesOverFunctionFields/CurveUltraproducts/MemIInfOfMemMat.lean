import P.CurvesOverFunctionFields.CurveUltraproducts.Aeval

noncomputable section

namespace Arithmetic.Parshin.SpecialisationHeights

open Filter
open scoped NNReal

def avImpl {k : Type} [Field k] (β : Valuation k ℝ≥0) : AbsoluteValue k ℝ where
  toFun a := β a
  map_mul' a b := by simp
  nonneg' a := NNReal.coe_nonneg _
  eq_zero' a := by simp
  add_le' a b := by
    have h : β (a + b) ≤ β a + β b := (β.map_add a b).trans (max_le le_self_add le_add_self)
    exact_mod_cast h

theorem arithmeticGt_7 {k : Type} [Field k] (β : Valuation k ℝ≥0) : ⇑(avImpl β) = fun a => (β a : ℝ) := rfl

theorem isNonarchimedeanInProof {k : Type} [Field k] (β : Valuation k ℝ≥0) : IsNonarchimedean (avImpl β) := fun a b => by
  have h := β.map_add a b
  simp only [arithmeticGt_7]
  exact_mod_cast h

section Mat

variable {k J : Type} [Field k] {r : ℕ} (v : k → ℝ) (A : Matrix (Fin r) J k) (ω : J → ℝ)

def idealEqLog (a : Fin r → k) : ℝ := ⨆ j, v (∑ i, a i * A i j) * ω j

def top : ℝ := ⨆ p : Fin r × J, v (A p.1 p.2) * ω p.2

def submatrixDet : ℝ := ⨆ σ : Fin r → J, v (A.submatrix id σ).det * ∏ j, ω (σ j)

def maxTop : ℝ := max 1 (top v A ω) ^ r * max 1 (submatrixDet v A ω)⁻¹

def idealMembership_2 (p : Fin r → k) : ℝ := (⨆ x : (Fin r → J) × Fin r,
  v ((A.submatrix id x.1).updateCol x.2 p).det * ∏ j ∈ Finset.univ.erase x.2, ω (x.1 j)) / submatrixDet v A ω

end Mat

structure IsCompactContDiffCondition (K : Type) : Type 1 where
  k : Type
  [field : Field k]
  φ : K → k
  v : AbsoluteValue k ℝ

attribute [instance] IsCompactContDiffCondition.field

variable {K : Type} [Field K]

variable (K) in
def gen : Filter (IsCompactContDiffCondition K) := ⨅ p : K × K,
  Filter.principal {τ | τ.φ (p.1 + p.2) = τ.φ p.1 + τ.φ p.2 ∧ τ.φ (p.1 * p.2) = τ.φ p.1 * τ.φ p.2 ∧ τ.φ 1 = 1}

theorem genGt : FilterNatCastData (gen K) fun τ : IsCompactContDiffCondition K => τ.φ :=
  ⟨fun a b => mem_iInf_of_mem (a, b) fun _ h => h.1, fun a b => mem_iInf_of_mem (a, b) fun _ h => h.2.1,
    mem_iInf_of_mem (0, 0) fun _ h => h.2.2⟩

theorem genTendsto {I k : Type} [Field k] {U : Filter I} {φ : I → K → k} (h : FilterNatCastData U (B := fun _ => k) φ)
    {p : IsCompactContDiffCondition K → Prop} (hp : ∀ᶠ τ in gen K, p τ) : ∀ᶠ i in U, ∀ v, p ⟨k, φ i, v⟩ := by
  have ht : Tendsto (fun x : I × AbsoluteValue k ℝ => (⟨k, φ x.1, x.2⟩ : IsCompactContDiffCondition K)) (U ×ˢ ⊤) (gen K) :=
    tendsto_iInf.mpr fun q => tendsto_principal.mpr
      (tendsto_fst.eventually ((h.add q.1 q.2).and ((h.mul q.1 q.2).and h.one)))
  have := ht.eventually hp
  rw [← principal_univ, eventually_prod_principal_iff] at this
  exact this.mono fun i hi v => hi v trivial

theorem appIdentity_18 {k : Type} [Field k] (φ : K →+* k) {p : IsCompactContDiffCondition K → Prop} (hp : ∀ᶠ τ in gen K, p τ)
    (v : AbsoluteValue k ℝ) : p ⟨k, φ, v⟩ :=
  (genTendsto (FilterNatCastData.ofForallMapAddGt (pure ()) (B := fun _ => k) fun _ => φ) hp :) v

def IsCompactContDiffCondition.submoduleEqTop (τ : IsCompactContDiffCondition K) (S : Finset K) : ℝ := ⨆ a : S, τ.v (τ.φ a)

variable (A : Subfield K)

def AlgImpl (f : ∀ τ : IsCompactContDiffCondition K, τ.k) : Prop := ∃ a ∈ A, ∀ᶠ τ in gen K, f τ = τ.φ a

def ProjectiveVarietiesCondition (f : IsCompactContDiffCondition K → ℝ) : Prop := ∃ S T : Finset K, (S : Set K) ⊆ A ∧ (T : Set K) ⊆ A ∧ (∃ t ∈ T, t ≠ 0) ∧
  ∀ᶠ τ in gen K, f τ = τ.submoduleEqTop S / τ.submoduleEqTop T

def EvenEvenData (f : IsCompactContDiffCondition K → ℝ) : Prop := ∃ S T : Finset K, (S : Set K) ⊆ A ∧ (T : Set K) ⊆ A ∧ (∃ t ∈ S, t ≠ 0) ∧
  (∃ t ∈ T, t ≠ 0) ∧ ∀ᶠ τ in gen K, f τ = Real.log (τ.submoduleEqTop S) - Real.log (τ.submoduleEqTop T)

end Arithmetic.Parshin.SpecialisationHeights
