module
public import P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas

@[expose] public section
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.ExtensionPropertyBaerTheory
open ResidueGeometry ExportDependsOnTheory
variable {A Γ Δ Θ : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Γ] [AddCommGroup Δ]
  [AddCommGroup Θ] {T : MixedSampleSpace → A}

theorem subEqIndex (hT : IsUniformLocal T) (K : AddSubgroup A) (x : A) :
    eventProbability (fun ω => T ω - x ∈ K) = 1 / K.index := by
  classical
  have hc : (Finset.univ.filter (· - x ∈ K)).card = Nat.card K := by
    rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
    exact Finset.card_nbij' (· - x) (· + x) (fun a ha => by simpa using ha)
      (fun a ha => by simpa using ha) (fun a _ => by simp) (fun a _ => by simp)
  have hK : (Nat.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [ExportDependsOnTheory.filterIdentityUnivGt hT (· - x ∈ K), ContinuousDifferentiableCondition.degreeOfEqMinpoly, hc, Fintype.card_eq_nat_card,
    ← K.card_mul_index, Nat.cast_mul, ← div_div, div_self hK]

omit [Fintype A] in
theorem indexIdentity_7 (K K' : AddSubgroup A) :
    (K ⊓ K').index * (K ⊔ K').index = K.index * K'.index := by
  rw [← AddSubgroup.relIndex_mul_index (inf_le_left : K ⊓ K' ≤ K), AddSubgroup.inf_relIndex_left,
    ← AddSubgroup.relIndex_mul_index (le_sup_right : K' ≤ K ⊔ K'),
    AddSubgroup.relIndex_sup_right]
  ring

theorem subMemKerIffAddSubgroup (hT : IsUniformLocal T) (f : A →+ Γ) (f' : A →+ Δ) (e : A →+ Θ)
    (hkerImpl : e.ker = f.ker ⊔ f'.ker) : ConditionallyIndependent (f ∘ T) (f' ∘ T) (e ∘ T) := by
  have hle : f.ker ≤ e.ker := hkerImpl ▸ le_sup_left
  have hle' : f'.ker ≤ e.ker := hkerImpl ▸ le_sup_right
  refine ⟨hT.1.comp _, hT.1.comp _, hT.1.comp _, fun c z t => ?_⟩
  simp only [Function.comp_apply]
  by_cases h : ∃ x, f x = c ∧ f' x = z ∧ e x = t
  ·
    obtain ⟨x, rfl, rfl, rfl⟩ := h
    simp only [← AddMonoidHom.sub_mem_ker_iff, ← AddSubgroup.mem_inf, inf_eq_left.2 hle,
      inf_eq_left.2 hle', subEqIndex hT, one_div_mul_one_div, ← Nat.cast_mul]
    rw [hkerImpl, indexIdentity_7]
  · rw [valueEqZero_26 fun ω hω => h ⟨T ω, hω⟩, zero_mul, eq_comm, mul_eq_zero]
    by_contra! hNeInProof
    obtain ⟨ω, rfl, rfl⟩ : ∃ ω, f (T ω) = c ∧ e (T ω) = t :=
      not_forall_not.1 fun h0 => hNeInProof.1 (valueEqZero_26 h0)
    obtain ⟨ω', rfl, he⟩ : ∃ ω', f' (T ω') = z ∧ e (T ω') = e (T ω) :=
      not_forall_not.1 fun h0 => hNeInProof.2 (valueEqZero_26 h0)
    obtain ⟨k, hk, k', hk', hkkImpl⟩ :=
      AddSubgroup.mem_sup.1 (hkerImpl ▸ e.sub_mem_ker_iff.2 he : T ω' - T ω ∈ _)
    refine h ⟨T ω' - k', ?_, ?_, by rw [map_sub, hle' hk', sub_zero, he]⟩ <;>
      rw [← AddMonoidHom.sub_mem_ker_iff]
    · rwa [sub_right_comm, ← hkkImpl, add_sub_cancel_right]
    · simpa using hk'

end ArithmeticProofFramework.PrimePowerModules.ExtensionPropertyBaerTheory
