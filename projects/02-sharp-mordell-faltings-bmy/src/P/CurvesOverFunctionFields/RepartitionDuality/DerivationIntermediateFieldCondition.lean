import P.CurvesOverFunctionFields.RepartitionDuality.FilterConditionLogBoundCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.PointsImpl.SupportSmulEqSmulDefTheory

open Arithmetic.FunctionFieldCurves

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def DerivationIntermediateFieldCondition (V : Submodule Ω F) : Prop :=
  ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) →
    ∀ v ∈ V, j v ∈ V

theorem wMembership_18 (hspanImpl : Submodule.span Ω (existsMvPolynomialAeval_3 Ω F : Set F) = ⊤)
    {V W : Submodule Ω F} (hV : DerivationIntermediateFieldCondition V) {v : F} (hvImpl : v ∈ V) (hvW : v ∉ W) :
    ∃ w ∈ existsMvPolynomialAeval_3 Ω F, w ∈ V ∧ w ∉ W := by
  classical
  let comb : (existsMvPolynomialAeval_3 Ω F →₀ Ω) →ₗ[Ω] F :=
    Finsupp.linearCombination Ω (fun u : existsMvPolynomialAeval_3 Ω F => (u : F))
  have hex : ∃ n, ∃ c : existsMvPolynomialAeval_3 Ω F →₀ Ω, c.support.card = n ∧ comb c ∈ V ∧ comb c ∉ W := by
    have hv' : v ∈ Submodule.span Ω (Set.range fun u : existsMvPolynomialAeval_3 Ω F => (u : F)) := by
      rw [Subtype.range_coe_subtype]
      exact hspanImpl ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv'
    have hcvImpl : comb c = v := by rw [← hc, Finsupp.linearCombination_apply]
    exact ⟨_, c, rfl, hcvImpl ▸ hvImpl, hcvImpl ▸ hvW⟩
  obtain ⟨c, hcnImpl, hcVImpl, hcWImpl⟩ := Nat.find_spec hex
  have hminImpl : ∀ e : existsMvPolynomialAeval_3 Ω F →₀ Ω, e.support.card < Nat.find hex → comb e ∈ V →
      comb e ∈ W := fun e he heVImpl => by
    by_contra heW
    exact Nat.find_min hex he ⟨e, rfl, heVImpl, heW⟩
  obtain ⟨u₀, minimalPeriodInProof⟩ : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    rintro rfl
    exact hcWImpl (by rw [map_zero]; exact W.zero_mem)
  have hc₀ : c u₀ ≠ 0 := Finsupp.mem_support_iff.1 minimalPeriodInProof
  set b := (c u₀)⁻¹ • c with hb
  have hbs : b.support = c.support := Finsupp.support_smul_eq (inv_ne_zero hc₀)
  have hbV : comb b ∈ V := by rw [hb, map_smul]; exact V.smul_mem _ hcVImpl
  have hbW : comb b ∉ W := by
    rw [hb, map_smul]
    intro h
    apply hcWImpl
    have := W.smul_mem (c u₀) h
    rwa [smul_smul, mul_inv_cancel₀ hc₀, one_smul] at this
  have hb₁ : b u₀ = 1 := by simp [hb, hc₀]
  clear_value b
  refine ⟨comb b, ?_, hbV, hbW⟩
  intro j σ hj
  have hact : ∀ e : existsMvPolynomialAeval_3 Ω F →₀ Ω,
      j (comb e) = comb (e.mapRange σ (map_zero σ)) := fun e => by
    simp only [comb, Finsupp.linearCombination_apply]
    rw [map_finsuppSum, Finsupp.sum_mapRange_index
      (h := fun (i : existsMvPolynomialAeval_3 Ω F) (a : Ω) => a • (i : F)) fun _ => zero_smul Ω _]
    refine Finsupp.sum_congr fun u _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj, u.2 j σ hj]
  set d := b.mapRange σ (map_zero σ) - b with hd
  have hSumIdentity_22 : ∀ u, d u = σ (b u) - b u := fun u => by simp [hd]
  have hdb : ∀ u, b u = 0 → d u = 0 := fun u h => by rw [hSumIdentity_22, h, map_zero, sub_zero]
  have hCombIdentity : comb d = j (comb b) - comb b := by rw [hd, map_sub, hact]
  clear_value d
  have hCombEqSubMem : comb d ∈ V := hCombIdentity ▸ V.sub_mem (hV j σ hj _ hbV) hbV
  have hlt : ∀ e : existsMvPolynomialAeval_3 Ω F →₀ Ω, ∀ u ∈ b.support, e.support ⊆ b.support.erase u →
      e.support.card < Nat.find hex := fun e u hu he => by
    rw [← hcnImpl, ← hbs]
    exact (Finset.card_le_card he).trans_lt (Finset.card_erase_lt_of_mem hu)
  have distInProof_16 : comb d ∈ W := by
    refine hminImpl d (hlt d u₀ (hbs ▸ minimalPeriodInProof) fun u hu => ?_) hCombEqSubMem
    rw [Finsupp.mem_support_iff] at hu
    refine Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (hdb u h)⟩
    rintro rfl
    exact hu (by rw [hSumIdentity_22, hb₁, map_one, sub_self])
  have hd0Impl : d = 0 := by
    by_contra hNeInProof
    obtain ⟨u₁, hu₁⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.2 hNeInProof
    have hd₁ : d u₁ ≠ 0 := Finsupp.mem_support_iff.1 hu₁
    set e := b - (b u₁ / d u₁) • d with he
    have hce : comb e = comb b - (b u₁ / d u₁) • comb d := by rw [he, map_sub, map_smul]
    have hMulIdentity_393 : ∀ u, e u = b u - b u₁ / d u₁ * d u := fun u => by simp [he]
    clear_value e
    have heVImpl : comb e ∈ V := by
      rw [hce]
      exact V.sub_mem hbV (V.smul_mem _ hCombEqSubMem)
    have heW : comb e ∈ W := by
      have hSupportEqFinsupp : u₁ ∈ b.support := Finsupp.mem_support_iff.2 fun h => hd₁ (hdb u₁ h)
      refine hminImpl e (hlt e u₁ hSupportEqFinsupp fun u hu => ?_) heVImpl
      rw [Finsupp.mem_support_iff] at hu
      have hu' := hMulIdentity_393 u
      refine Finset.mem_erase.2
        ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (by rw [hu', h, hdb u h]; ring)⟩
      rintro rfl
      exact hu (by rw [hu', div_mul_cancel₀ _ hd₁, sub_self])
    apply hbW
    have : comb b = comb e + (b u₁ / d u₁) • comb d := by
      rw [hce, sub_add_cancel]
    rw [this]
    exact W.add_mem heW (W.smul_mem _ distInProof_16)
  have : j (comb b) - comb b = 0 := by rw [← hCombIdentity, hd0Impl, map_zero]
  exact sub_eq_zero.1 this

end Arithmetic.FunctionFieldCurves.PointsImpl.SupportSmulEqSmulDefTheory
