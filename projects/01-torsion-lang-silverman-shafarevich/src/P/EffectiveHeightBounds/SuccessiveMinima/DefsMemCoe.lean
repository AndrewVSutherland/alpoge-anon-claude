import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Matrix

namespace NumberFieldMatrixCondition_20

variable {F : Type} [Field F] [NumberField F]

theorem sumLeOne {α : Type} (v : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ a ∈ s, v (f a) ≤ 1) : v (∑ a ∈ s, f a) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem oneBound_76 {ι κ : Type} [Fintype κ] (v : FinitePlace F) (A : Matrix ι κ F) (a : κ → F)
    (hA : ∀ i k, v (A i k) ≤ 1) (ha : ∀ k, v (a k) ≤ 1) (l : ι) : v ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine sumLeOne v _ _ fun k _ => ?_
  rw [MulHomClass.map_mul v]
  exact (mul_le_mul (hA l k) (ha k) (apply_nonneg v _) zero_le_one).trans_eq (one_mul 1)

theorem oneBound_12 (v : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 F, (y : F) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F _ y

theorem isIntegralInProof_22 {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun v => by
      have hvImpl := h (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hvImpl
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 (by exact_mod_cast hvImpl)
  exact RingOfIntegers.isIntegral_coe y

end NumberFieldMatrixCondition_20

open scoped Classical in
open NumberFieldMatrixCondition_20 in
theorem defsMemCoe : NumberFieldMatrixCondition_20 := by
  intro F ι _ _ _ _ n M Φ T w G₁ G₂ G₃ hw hΦ h₁ h₂ h₃ hfin
  have m₁ : ∀ a, a ∈ G₁ ↔ a ∈ defsInProof M Φ T := fun a => by rw [← SetLike.mem_coe, h₁]
  have m₂ : ∀ a, a ∈ G₂ ↔ a ∈ defsInProof M Φ {w} := fun a => by rw [← SetLike.mem_coe, h₂]
  have m₃ : ∀ a, a ∈ G₃ ↔ a ∈ defsInProof M Φ (insert w T) := fun a => by
    rw [← SetLike.mem_coe, h₃]
  have hwTImpl : ∀ v ∈ T, v ≠ w := fun v hvImpl h => hw (h ▸ hvImpl)
  have hContinuousWithinAtGt := hΦ w (Finset.mem_insert_self w T)
  have hGetIdentity : ∀ v ∈ T, ∀ i l, v ((Φ v * M) i l) ≤ 1 := fun v hvImpl =>
    hΦ v (Finset.mem_insert_of_mem hvImpl)
  have hint : ∀ a ∈ addSubgroupInProof_13 F n, ∀ (v : FinitePlace F) k, v (a k) ≤ 1 := fun a ha v k =>
    oneBound_12 v (ha k)
  have hA₁ : addSubgroupInProof_13 F n ≤ G₁ := fun a ha => (m₁ a).2
    ⟨fun v hvImpl l => oneBound_76 v _ a (hGetIdentity v hvImpl) (hint a ha v) l, fun v _ k => hint a ha v k⟩
  have hA₂ : addSubgroupInProof_13 F n ≤ G₂ := fun a ha => (m₂ a).2
    ⟨fun v hvImpl l => by
      rw [Finset.mem_singleton.1 hvImpl]
      exact oneBound_76 w _ a hContinuousWithinAtGt (hint a ha w) l, fun v _ k => hint a ha v k⟩
  have h13 : G₁ ≤ G₃ := fun a ha => by
    obtain ⟨hinImpl, hout⟩ := (m₁ a).1 ha
    refine (m₃ a).2 ⟨fun v hvImpl l => ?_, fun v hvImpl k => hout v (fun h => hvImpl
      (Finset.mem_insert_of_mem h)) k⟩
    rcases Finset.mem_insert.1 hvImpl with rfl | hvImpl
    · exact oneBound_76 v _ a hContinuousWithinAtGt (hout v hw) l
    · exact hinImpl v hvImpl l
  have h23 : G₂ ≤ G₃ := fun a ha => by
    obtain ⟨hinImpl, hout⟩ := (m₂ a).1 ha
    refine (m₃ a).2 ⟨fun v hvImpl l => ?_, fun v hvImpl k => hout v (fun h => hvImpl
      (Finset.mem_singleton.1 h ▸ Finset.mem_insert_self w T)) k⟩
    rcases Finset.mem_insert.1 hvImpl with rfl | hvImpl
    · exact hinImpl v (Finset.mem_singleton_self v) l
    · exact oneBound_76 v _ a (hGetIdentity v hvImpl)
        (hout v fun h => hwTImpl v hvImpl (Finset.mem_singleton.1 h)) l
  have hinf : G₂ ⊓ G₁ = addSubgroupInProof_13 F n := by
    refine le_antisymm (fun a ha k => isIntegralInProof_22 fun v => ?_) (le_inf hA₂ hA₁)
    obtain ⟨-, hRelIndex_2⟩ := (m₂ a).1 ha.1
    obtain ⟨-, idealInProof_72⟩ := (m₁ a).1 ha.2
    by_cases hvImpl : v ∈ T
    · exact hRelIndex_2 v (fun h => hwTImpl v hvImpl (Finset.mem_singleton.1 h)) k
    · exact idealInProof_72 v hvImpl k
  change (addSubgroupInProof_13 F n).relIndex G₁ * (addSubgroupInProof_13 F n).relIndex G₂ ≤
    (addSubgroupInProof_13 F n).relIndex G₃
  have e₁ : (addSubgroupInProof_13 F n).relIndex G₁ = G₂.relIndex (G₁ ⊔ G₂) := by
    rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right G₂ G₁, hinf]
  calc (addSubgroupInProof_13 F n).relIndex G₁ * (addSubgroupInProof_13 F n).relIndex G₂
      = (addSubgroupInProof_13 F n).relIndex (G₁ ⊔ G₂) := by
        rw [e₁, mul_comm, AddSubgroup.relIndex_mul_relIndex _ _ _ hA₂ le_sup_right]
    _ ≤ (addSubgroupInProof_13 F n).relIndex G₃ :=
        AddSubgroup.relIndex_le_of_le_right (sup_le h13 h23) hfin

end Arithmetic.FixedDegree
