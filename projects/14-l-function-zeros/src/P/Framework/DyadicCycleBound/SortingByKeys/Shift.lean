module
public import P.Framework.DyadicCycleBound.SortingByKeys.Sorted

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {J J' : Type} [Fintype J] {n b T : ℕ}

lemma placeEq_2 {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} (h : PlaceCondition_4 Ψ) (c : O → C → F) {o : O}
    {p : G × J} (e : mvPolynomialEqT Ψ o = some p) : rangeEqD Ψ c p = c o := by
  funext t
  exact sumEqSingleZeroMulEq h.mvPolynomialEqT e
lemma existsPlace {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} {c : O → C → F} {p : G × J} {t : C}
    (e : rangeEqD Ψ c p t = 1) : ∃ o, mvPolynomialEqT Ψ o = some p := by
  exact existsZeroNeOne e

lemma SCondition.injectiveGt {R : Type} {e : J ≃ Fin n} {k : J → R} (h : SCondition e k) (r : R) (m j : ℕ) :
    m * distBound_5 (fun s => k s = r ∧ (e s : ℕ) % m = j) ≤ distBound_5 (k · = r) + m := by
  set f : J → ℕ := fun s => (e s : ℕ) with hf
  have hi : Function.Injective f := fun a b hab => e.injective (Fin.ext hab)
  have key := Comp.injectiveGt (q := m) (j := j) ((univ.filter (k · = r)).image f) ?_
  · rw [Finset.filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter] at key
    unfold distBound_5
    simpa [mul_comm, f] using key
  · intro a ha c hc x hax hxc
    simp only [mem_image, mem_filter, mem_univ, true_and] at ha hc ⊢
    obtain ⟨mulBoundInProof, ha, rfl⟩ := ha
    obtain ⟨sc, hc, rfl⟩ := hc
    have hx : x < n := lt_of_le_of_lt hxc (e sc).2
    refine ⟨e.symm ⟨x, hx⟩, ?_, by simp [f]⟩
    rw [h mulBoundInProof (e.symm ⟨x, hx⟩) sc (by simpa [f, Fin.le_def] using hax) (by simpa [f, Fin.le_def] using hxc)
      (ha.trans hc.symm), ha]

def shift (e : J ≃ Fin n) (m : ℕ) (ι : ℕ → zMod T) : J ⊕ J' → zMod T := Sum.elim (fun s => ι (e s % m)) 0

lemma distBoundLeRange (e : J ≃ Fin n) {m : ℕ} (hm : 0 < m) (ι : ℕ → zMod T) (c : zMod T × J → Option (Fin b) → F)
    (k : zMod T → J → Option (Fin b) → F) (φ : zMod T → J → Option (J ⊕ J'))
    (hφ : ∀ g, MatrixAlgCondition (k g) (fun a => c (g, a)) (φ g)) (hk : ∀ g, SCondition e (k g)) (γ : Fin b → F) (g : zMod T) :
    m * distBound_5 (fun s => rangeEqD (addGtCard (shift e m ι) φ) c (g, s) = arithmeticActionImpl γ) ≤
      ∑ j ∈ range m, distBound_5 (k (g - ι j) · = arithmeticActionImpl γ) + m * m := by
  have hΨ : PlaceCondition_4 (addGtCard (shift e m ι) φ) := PlaceCondition_4.addGtCard fun g => (hφ g).inj
  have sub : (univ.filter fun s => rangeEqD (addGtCard (shift e m ι) φ) c (g, s) = arithmeticActionImpl γ) ⊆
      (range m).biUnion fun j => univ.filter fun s => k (g - ι j) s = arithmeticActionImpl γ ∧ (e s : ℕ) % m = j := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    have h1 : rangeEqD (addGtCard (shift e m ι) φ) c (g, s) none = 1 := by rw [hs]; rfl
    obtain ⟨o, ho⟩ := existsPlace h1
    have hc := placeEq_2 hΨ c ho
    rw [inlIff_2, latticeEqPeriodPair] at ho
    obtain ⟨hm1, hm2Impl⟩ := ho
    have hPrimrecSuccIdentity : o.1 = g - ι ((e s : ℕ) % m) := eq_sub_of_add_eq hm2Impl
    have hkeyImpl := ((hφ o.1).key o.2 s hm1).1
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
    refine ⟨(e s : ℕ) % m, Nat.mod_lt _ hm, ?_, rfl⟩
    rw [← hPrimrecSuccIdentity, ← hkeyImpl, ← hs, hc]
  calc m * distBound_5 (fun s => rangeEqD (addGtCard (shift e m ι) φ) c (g, s) = arithmeticActionImpl γ)
      ≤ m * ∑ j ∈ range m, distBound_5 (fun s => k (g - ι j) s = arithmeticActionImpl γ ∧ (e s : ℕ) % m = j) :=
        Nat.mul_le_mul_left _ (by unfold distBound_5; convert (card_le_card sub).trans card_biUnion_le)
    _ = ∑ j ∈ range m, m * distBound_5 (fun s => k (g - ι j) s = arithmeticActionImpl γ ∧ (e s : ℕ) % m = j) := mul_sum _ _ _
    _ ≤ ∑ j ∈ range m, (distBound_5 (k (g - ι j) · = arithmeticActionImpl γ) + m) := sum_le_sum fun j _ => (hk _).injectiveGt _ _ _
    _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]

lemma addBound_162 {G : Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ι₁ ι₂ : ℕ → G)
    (hι : ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂ : G → ℕ) (e₀ : ∑ g, a₀ g ≤ p * (m₁ * m₂))
    (e₁ : ∀ g, m₁ * a₁ g ≤ ∑ i ∈ range m₁, a₀ (g - ι₁ i) + m₁ * m₁)
    (e₂ : ∀ g, m₂ * a₂ g ≤ ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₂ * m₂) (g : G) : a₂ g ≤ p + m₁ + m₂ := by
  have inj : ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (f := a₀) (g := fun x : ℕ × ℕ => g - ι₂ x.1 - ι₁ x.2)]
    · exact sum_le_sum_of_subset (subset_univ _)
    · intro x hx y hy hxy
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hx hy
      have h' : ι₁ x.2 + ι₂ x.1 = ι₁ y.2 + ι₂ y.1 := by
        simp only at hxy; rw [sub_sub, sub_sub, sub_right_inj] at hxy; rw [add_comm, hxy, add_comm]
      obtain ⟨a, b⟩ := hι x.2 hx.2 x.1 hx.1 y.2 hy.2 y.1 hy.1 h'
      exact Prod.ext b a
  have s1 : m₁ * (m₂ * a₂ g) ≤ m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₁ * (m₂ * m₂) := by
    rw [← mul_add]; exact Nat.mul_le_mul_left _ (e₂ g)
  have s2 : m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) ≤
      ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) + m₂ * (m₁ * m₁) := by
    rw [mul_sum]
    calc ∑ j ∈ range m₂, m₁ * a₁ (g - ι₂ j) ≤ ∑ j ∈ range m₂, (∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) + m₁ * m₁) :=
          sum_le_sum fun j _ => e₁ _
      _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have : m₁ * m₂ * a₂ g ≤ m₁ * m₂ * (p + m₁ + m₂) := by nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

lemma iIdentity_2 {T₁ T₂ : ℕ} (h : T₁ + T₂ = T) : ∃ ι₁ ι₂ : ℕ → zMod T, ∀ i < 2 ^ T₁, ∀ j < 2 ^ T₂, ∀ i' < 2 ^ T₁,
    ∀ j' < 2 ^ T₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i => Fin.append (valuationLeOne T₁ i) 0, fun j => Fin.append 0 (valuationLeOne T₂ j), ?_⟩
  intro i hi j hj i' hi' j' hj' e
  have e1 : valuationLeOne T₁ i = valuationLeOne T₁ i' := funext fun x => by simpa using congrFun e (Fin.castAdd T₂ x)
  have e2 : valuationLeOne T₂ j = valuationLeOne T₂ j' := funext fun x => by simpa using congrFun e (Fin.natAdd T₁ x)
  exact ⟨by rw [← kIdentity hi, e1, kIdentity hi'], by rw [← kIdentity hj, e2, kIdentity hj']⟩

end
end ArithmeticProofFramework.DyadicCycleBound.PlaceImpl
