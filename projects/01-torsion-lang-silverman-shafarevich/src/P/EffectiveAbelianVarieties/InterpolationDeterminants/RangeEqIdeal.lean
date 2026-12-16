import Mathlib
set_option autoImplicit false

namespace CanonicalHeights.P.PlaceWithZeroCondition

open Module Matrix

variable {K : Type*} [Field K]

theorem adjugateEqPerm {X : Type*} {r : ℕ} (g : Fin r → X → K) (hg : LinearIndependent K g) :
    ∃ x : Fin r → X, (of fun i l => g l (x i)).det ≠ 0 := by
  classical
  let ρ : X → (Fin r → K) := fun x l => g l x
  have htop : Submodule.span K (Set.range ρ) = ⊤ := by
    by_contra hNeInProof
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hNeInProof)
    apply hφ
    let d : Fin r → K := fun l => φ (fun j => if l = j then 1 else 0)
    have hd : ∑ l, d l • g l = 0 := by
      funext x
      have h0 : φ (ρ x) = 0 := hle (Submodule.subset_span ⟨x, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ φ (ρ x)] at h0
      simpa [Finset.sum_apply, d, ρ, mul_comm] using h0
    have hd0Impl := Fintype.linearIndependent_iff.1 hg d hd
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.pi_apply_eq_sum_univ φ v]
    simp [show ∀ l, φ (fun j => if l = j then 1 else 0) = 0 from hd0Impl]
  obtain ⟨κ, a, -, hspImpl, hli⟩ := exists_linearIndependent' K ρ
  rw [htop] at hspImpl
  let b := Basis.mk hli (by rw [hspImpl])
  have : Finite κ := Module.Finite.finite_basis b
  let _ : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = r := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hrows : LinearIndependent K (fun i => (of fun i l => g l ((a ∘ e) i)) i) := hli.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hrows)).ne_zero

theorem rangeEqIdeal {Z J : Type*} [Fintype J] (f : J → Z → K) (A B : Set Z)
    (h : ∀ p : J → K, (∀ z ∈ A, ∑ j, p j * f j z = 0) ↔ ∀ z ∈ B, ∑ j, p j * f j z = 0) :
    ∃ (r : ℕ) (j : Fin r → J) (z z' : Fin r → Z),
      r = finrank K (Submodule.span K (Set.range fun j (b : B) => f j b)) ∧ (∀ i, z i ∈ A ∧ z' i ∈ B) ∧
      (of fun i l => f (j l) (z i)).det ≠ 0 ∧ (of fun i l => f (j l) (z' i)).det ≠ 0 ∧
      ∀ g ∈ Submodule.span K (Set.range f), ∃ c : Fin r → K, ∀ w ∈ A ∪ B, g w = ∑ l, c l * f (j l) w := by
  classical
  let specInProof_3 : J → (B → K) := fun j b => f j b
  obtain ⟨κ, a, ha, hspImpl, hli⟩ := exists_linearIndependent' K specInProof_3
  have : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  have hr : Fintype.card κ = finrank K (Submodule.span K (Set.range specInProof_3)) := by
    rw [← hspImpl, finrank_span_eq_card hli]
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let j : Fin (Fintype.card κ) → J := a ∘ e
  have hLinearIndependentEqInjective_2 : LinearIndependent K (fun l => specInProof_3 (j l)) := hli.comp e e.injective
  have push : ∀ (c : Fin (Fintype.card κ) → K) (z : Z),
      ∑ j', (∑ l, if j l = j' then c l else 0) * f j' z = ∑ l, c l * f (j l) z := by
    intro c z
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have hLinearIndependentEqBy_22 : LinearIndependent K (fun l (x : A) => f (j l) x) := by
    rw [Fintype.linearIndependent_iff] at hLinearIndependentEqInjective_2 ⊢
    intro c hc
    apply hLinearIndependentEqInjective_2 c
    have hA : ∀ z ∈ A, ∑ j', (∑ l, if j l = j' then c l else 0) * f j' z = 0 := by
      intro z hz
      rw [push]
      simpa [Finset.sum_apply] using congrFun hc ⟨z, hz⟩
    have hB := (h _).1 hA
    funext x
    have hx := hB x x.2
    rw [push] at hx
    simpa [Finset.sum_apply, specInProof_3] using hx
  obtain ⟨z', hz'⟩ := adjugateEqPerm _ hLinearIndependentEqInjective_2
  obtain ⟨z, hz⟩ := adjugateEqPerm _ hLinearIndependentEqBy_22
  refine ⟨Fintype.card κ, j, fun i => z i, fun i => z' i, hr, fun i => ⟨(z i).2, (z' i).2⟩, hz, hz', ?_⟩
  intro g hg
  obtain ⟨p, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hg
  have hmem : (∑ j', p j' • specInProof_3 j') ∈ Submodule.span K (Set.range fun l => specInProof_3 (j l)) := by
    have hreImpl : Set.range (fun l => specInProof_3 (j l)) = Set.range (specInProof_3 ∘ a) := by
      rw [show (fun l => specInProof_3 (j l)) = (specInProof_3 ∘ a) ∘ e from rfl, Set.range_comp, e.range_eq_univ, Set.image_univ]
    rw [hreImpl, hspImpl]
    exact Submodule.sum_mem _ fun j' _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j', rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  refine ⟨c, ?_⟩
  let q : J → K := fun j' => p j' - ∑ l, if j l = j' then c l else 0
  have hq : ∀ x, ∑ j', q j' * f j' x = (∑ j', p j' • f j') x - ∑ l, c l * f (j l) x := by
    intro x
    simp only [q, sub_mul, Finset.sum_sub_distrib, push]
    simp [Finset.sum_apply]
  have coeffInProof_55 : ∀ x ∈ B, ∑ j', q j' * f j' x = 0 := by
    intro x hx
    rw [hq, sub_eq_zero]
    have := congrFun hc ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, specInProof_3] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact this.symm
  have hqA := (h q).2 coeffInProof_55
  intro w hw
  rcases hw with hw | hw
  · exact sub_eq_zero.1 ((hq w).symm.trans (hqA w hw))
  · exact sub_eq_zero.1 ((hq w).symm.trans (coeffInProof_55 w hw))

end CanonicalHeights.P.PlaceWithZeroCondition
