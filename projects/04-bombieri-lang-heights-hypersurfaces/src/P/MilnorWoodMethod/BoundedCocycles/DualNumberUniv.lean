import P.MilnorWoodMethod.BoundedCocycles.BirationalData

namespace Arithmetic.MilnorWood.Order

open Equiv Filter

private def subgroupMulAut_2 (d : ℕ) : Subgroup (MulAut (DualNumberInProof d)) where
  carrier := {φ | φ (cardLeAdd Finset.univ) = cardLeAdd Finset.univ ∧ ∀ g, epsilonInProof (φ g) = epsilonInProof g}
  mul_mem' := by
    rintro φ ψ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    exact ⟨by simp [MulAut.mul_apply, h₁, h₃], fun g => by simp [MulAut.mul_apply, h₂, h₄]⟩
  one_mem' := ⟨rfl, fun _ => rfl⟩
  inv_mem' := by
    rintro φ ⟨h₁, h₂⟩
    refine ⟨?_, fun g => ?_⟩
    · conv_lhs => rw [← h₁]
      exact MulAut.inv_apply_self _ φ _
    · rw [← h₂ (φ⁻¹ g), MulAut.apply_inv_self]

private def DualNumberSubgroupCarrier (d : ℕ) : Type :=
  {g : DualNumberInProof d // g ∉ Subgroup.zpowers (cardLeAdd (d := d) Finset.univ)}

private lemma univSubgroup_2 {d : ℕ} {φ : MulAut (DualNumberInProof d)} (hφ : φ ∈ subgroupMulAut_2 d)
    {g : DualNumberInProof d} (hg : g ∉ Subgroup.zpowers (cardLeAdd (d := d) Finset.univ)) :
    φ g ∉ Subgroup.zpowers (cardLeAdd (d := d) Finset.univ) := by
  rintro ⟨k, hk⟩
  apply hg
  refine ⟨k, ?_⟩
  have h₁ : φ⁻¹ (cardLeAdd Finset.univ) = cardLeAdd Finset.univ :=
    ((subgroupMulAut_2 d).inv_mem hφ).1
  simp only at hk ⊢
  rw [← MulAut.inv_apply_self _ φ g, ← hk, map_zpow, h₁]

@[instance_reducible] private def mulActionInProof_4 (d : ℕ) : MulAction (subgroupMulAut_2 d) (DualNumberSubgroupCarrier d) where
  smul φ t := ⟨φ.1 t.1, univSubgroup_2 φ.2 t.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] mulActionInProof_4

private lemma cMFieldPropertiesEq {d : ℕ} (φ : subgroupMulAut_2 d) (t : DualNumberSubgroupCarrier d) : (φ • t).1 = φ.1 t.1 :=
  rfl

private lemma univSubgroup_3 {d : ℕ} {g : DualNumberInProof d} (k : ℤ)
    (hg : g ∉ Subgroup.zpowers (cardLeAdd (d := d) Finset.univ)) :
    (cardLeAdd Finset.univ) ^ k * g * (cardLeAdd Finset.univ) ^ (-k) ∉
      Subgroup.zpowers (cardLeAdd (d := d) Finset.univ) := by
  intro h
  apply hg
  have hδ : ∀ m : ℤ, (cardLeAdd (d := d) Finset.univ) ^ m ∈ Subgroup.zpowers (cardLeAdd Finset.univ) :=
    fun m => Subgroup.zpow_mem_zpowers _ m
  have := Subgroup.mul_mem _ (Subgroup.mul_mem _ (hδ (-k)) h) (hδ k)
  simpa [mul_assoc, ← zpow_add] using this

private def permInProof_10 (d : ℕ) : Perm (DualNumberSubgroupCarrier d) where
  toFun t := ⟨(cardLeAdd Finset.univ)⁻¹ * t.1 * cardLeAdd Finset.univ, by
    simpa using univSubgroup_3 (-1) t.2⟩
  invFun t := ⟨cardLeAdd Finset.univ * t.1 * (cardLeAdd Finset.univ)⁻¹, by
    simpa using univSubgroup_3 1 t.2⟩
  left_inv t := Subtype.ext (by simp [mul_assoc])
  right_inv t := Subtype.ext (by simp [mul_assoc])

private def zMod_75 (d : ℕ) (extInProof_5 : UnivSubgroupCondition_2) : DualNumberSubgroupCarrier (d + 2) :=
  ⟨cardLeAdd {0}, (extInProof_5 (d + 2) {0}).1 (Finset.singleton_nonempty 0) (by
    intro h
    have : (1 : Fin (d + 2)) ∈ ({0} : Finset (Fin (d + 2))) := h ▸ Finset.mem_univ _
    simp at this)⟩

private noncomputable def subgroupZpowers (d : ℕ) (extInProof_5 : UnivSubgroupCondition_2) (g : DualNumberInProof (d + 2)) : DualNumberSubgroupCarrier (d + 2) :=
  if h : g ∈ Subgroup.zpowers (cardLeAdd (d := d + 2) Finset.univ) then zMod_75 d extInProof_5 else ⟨g, h⟩

private lemma univSubgroupZpowers {d : ℕ} {extInProof_5 : UnivSubgroupCondition_2} {g : DualNumberInProof (d + 2)}
    (hg : g ∉ Subgroup.zpowers (cardLeAdd (d := d + 2) Finset.univ)) : (subgroupZpowers d extInProof_5 g).1 = g := by
  simp [subgroupZpowers, hg]

private lemma toEmbeddingNeUniv_2 {d : ℕ} {P : Finset (Fin d)} (hP : P ≠ Finset.univ) (π : Perm (Fin d)) :
    P.map π.toEmbedding ≠ Finset.univ := by
  intro h
  apply hP
  rw [← Finset.card_eq_iff_eq_univ] at h ⊢
  simpa using h

private lemma toEmbeddingIdentity_5 {d : ℕ} (P : Finset (Fin d)) (π : Perm (Fin d)) :
    (P.map π.toEmbedding)ᶜ = Pᶜ.map π.toEmbedding := by
  ext x
  simp [Finset.mem_map_equiv]

theorem dualNumberUniv : ArithmeticOrderCondition_5 := by
  intro hW hC extInProof_5 hL hR d
  obtain ⟨c, hc, hcz, hAddBound_29⟩ := hW (DualNumberInProof (d + 2)) epsilonInProof (cardLeAdd Finset.univ) (hC d)
  obtain ⟨lift, hmul, hLinearIndependentEqBy_2, hLift_3⟩ := hL (d + 2)
  obtain ⟨N, hN, hsep⟩ := hR (d + 2)
  have hfix : ∀ π : Perm (Fin (d + 2)), lift π ∈ subgroupMulAut_2 (d + 2) := fun π =>
    ⟨by simpa [Finset.map_univ_equiv] using hLift_3 π Finset.univ (by simp), hLinearIndependentEqBy_2 π⟩
  have hnp : ∀ P : Finset (Fin (d + 2)), P.Nonempty → P ≠ Finset.univ →
      cardLeAdd P ∉ Subgroup.zpowers (cardLeAdd (d := d + 2) Finset.univ) := fun P h₁ h₂ =>
    (extInProof_5 (d + 2) P).1 h₁ h₂
  have hPNeUniv_2 : ∀ P : Finset (Fin (d + 2)), P.Nonempty → P ≠ Finset.univ →
      (cardLeAdd Pᶜ)⁻¹ * cardLeAdd Finset.univ ∉ Subgroup.zpowers (cardLeAdd (d := d + 2) Finset.univ) := by
    intro P h₁ h₂ h
    refine hnp Pᶜ ((Finset.compl_ne_univ_iff_nonempty Pᶜ).1 (by rwa [compl_compl])) (Finset.compl_ne_univ_iff_nonempty _ |>.2 h₁) ?_
    have := Subgroup.mul_mem _ (Subgroup.mem_zpowers (cardLeAdd (d := d + 2) Finset.univ))
      (Subgroup.inv_mem _ h)
    simpa using this
  refine ⟨{
    G := subgroupMulAut_2 (d + 2)
    N := fun j => (N j).comap (subgroupMulAut_2 (d + 2)).subtype
    residual := ⟨fun j => ⟨(hN j).1.comap _, by have := (hN j).2; infer_instance⟩,
      fun g hg => (hsep g.1 fun h => hg (Subtype.ext h)).mono fun j hj h => hj h⟩
    T := DualNumberSubgroupCarrier (d + 2)
    c := c
    isDiag := hc
    matrixCastMulEq := fun g s t => hAddBound_29 g.1 g.2.1 g.2.2 s t _ _ rfl rfl
    z := permInProof_10 (d + 2)
    mulIdentity_93 := fun g t => Subtype.ext (by
      change _ * _ * _ = g.1 (_ * _ * _)
      simp [map_mul, map_inv, g.2.1, cMFieldPropertiesEq])
    hAddIdentity_6 := fun s t => hcz s t _ rfl
    lift := fun π => ⟨lift π, hfix π⟩
    lift_mul := fun π π' h => Subtype.ext (hmul π π' h)
    low := fun P => subgroupZpowers d extInProof_5 (cardLeAdd P)
    high := fun P => subgroupZpowers d extInProof_5 ((cardLeAdd Pᶜ)⁻¹ * cardLeAdd Finset.univ)
    hPNeUniv := fun P h₁ h₂ => ⟨fun π hπ => Subtype.ext ?_, fun π hπ => Subtype.ext ?_,
      fun h => Subtype.ext ?_, fun h => Subtype.ext ?_⟩ }⟩
  · have hm := hnp _ (h₁.map) (toEmbeddingNeUniv_2 h₂ π)
    change lift π (subgroupZpowers d extInProof_5 (cardLeAdd P)).1 = _
    rw [univSubgroupZpowers (hnp P h₁ h₂), univSubgroupZpowers hm, hLift_3 π P hπ]
  · have hm := hPNeUniv_2 _ (h₁.map) (toEmbeddingNeUniv_2 h₂ π)
    change lift π (subgroupZpowers d extInProof_5 _).1 = _
    rw [univSubgroupZpowers (hPNeUniv_2 P h₁ h₂), univSubgroupZpowers hm, map_mul, map_inv, (hfix π).1,
      toEmbeddingIdentity_5, hLift_3 π Pᶜ (fun p hp q hq hlt => by
        simp only [Finset.mem_compl, not_not] at hp hq
        exact hπ q hq p hp hlt)]
  · have hs := (extInProof_5 (d + 2) Pᶜ).2 (fun p hp q hq => by
      simp only [Finset.mem_compl, not_not] at hp hq
      exact h q hq p hp)
    rw [univSubgroupZpowers (hPNeUniv_2 P h₁ h₂), univSubgroupZpowers (hnp P h₁ h₂), hs, compl_compl]
    group
  · have hs := (extInProof_5 (d + 2) P).2 h
    change _ = (cardLeAdd Finset.univ)⁻¹ * (subgroupZpowers d extInProof_5 (cardLeAdd P)).1 * cardLeAdd Finset.univ
    rw [univSubgroupZpowers (hPNeUniv_2 P h₁ h₂), univSubgroupZpowers (hnp P h₁ h₂), hs]
    group

end Arithmetic.MilnorWood.Order
