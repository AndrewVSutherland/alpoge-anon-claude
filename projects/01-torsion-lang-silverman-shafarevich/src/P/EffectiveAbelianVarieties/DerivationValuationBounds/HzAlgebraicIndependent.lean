module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Tangent2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.RelativeForm
open _root_.Arithmetic.AbelianHeights.Dual

namespace ExistsIsBasisNcardDefTheory
open MvPolynomial

theorem aevalIdentity_107 {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {P : MvPolynomial σ R} {d : ℕ} (hP : P.IsHomogeneous d) (c : A) (x : σ → A) :
    aeval (fun i => c * x i) P = c ^ d * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hP.degree_eq_sum_deg_support hm]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem pEqZero_28 {σ K : Type*} [Field K] [Infinite K] {P : MvPolynomial (Option σ) K} {d : ℕ}
    (hP : P.IsHomogeneous d) (h : bind₁ (fun o : Option σ => o.elim 1 X) P = 0) : P = 0 := by
  have hX : X none * P = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [map_mul, eval_X, map_zero]
    by_cases hvImpl : v none = 0
    · rw [hvImpl, zero_mul]
    have key : aeval (fun o : Option σ => o.elim 1 fun k => v (some k) / v none) P = 0 := by
      have h' := congrArg (aeval fun k => v (some k) / v none) h
      have hfunImpl : (fun o : Option σ => aeval (fun k => v (some k) / v none) (o.elim (1 : MvPolynomial σ K) X)) =
          fun o => o.elim 1 fun k => v (some k) / v none := by
        funext o
        cases o <;> simp
      rwa [aeval_bind₁, map_zero, hfunImpl] at h'
    have hv' : v = fun o : Option σ => v none * o.elim 1 fun k => v (some k) / v none := by
      funext o
      cases o
      · simp
      · simp [mul_div_cancel₀ _ hvImpl]
    have hP0 : eval v P = 0 := by
      change aeval v P = 0
      conv_lhs => rw [hv']
      rw [aevalIdentity_107 hP (v none) fun o => o.elim 1 fun k => v (some k) / v none, key, mul_zero]
    rw [hP0, mul_zero]
  exact (mul_eq_zero.mp hX).resolve_left (X_ne_zero _)

end ExistsIsBasisNcardDefTheory

open ExistsIsBasisNcardDefTheory MvPolynomial IntermediateField in
public theorem hzAlgebraicIndependent : AdjoinRangeCondition_11 := by
  intro _ W ι p G b hDepPos_3 z hz
  have hz' : AlgebraicIndependent AlgebraicClosureCarrier fun k => (z k : ℂ) := hz.map' (f := IntermediateField.val _) Subtype.val_injective
  by_cases h0 : ∀ j, p b j = 0
  · have hle : adjoin AlgebraicClosureCarrier (Set.range fun a : ι × ι => p b a.1 / p b a.2) ≤ ⊥ := by
      rw [adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      simp [h0]
    obtain ⟨c, hc⟩ := mem_bot.mp (hle (z none).2)
    exact hz'.transcendental none (hc ▸ isAlgebraic_algebraMap c)
  push Not at h0
  obtain ⟨j₀, hMulLeAdd⟩ := h0
  set t : ι → ℂ := fun i => p b i / p b j₀
  set M := AlgebraicIndependent.matroid AlgebraicClosureCarrier ℂ
  have hZImpl : M.Indep (Set.range fun k => (z k : ℂ)) := hz'.to_subtype_range
  have hZT : Set.range (fun k => (z k : ℂ)) ⊆ M.closure (Set.range t) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨k, rfl⟩
    have hmem : (z k : ℂ) ∈ adjoin AlgebraicClosureCarrier (Set.range t) := by
      refine adjoin_le_iff.mpr ?_ (z k).2
      rintro _ ⟨⟨i, j⟩, rfl⟩
      change p b i / p b j ∈ _
      rw [← div_div_div_cancel_right₀ hMulLeAdd]
      exact div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩)
    have halg : IsAlgebraic (adjoin AlgebraicClosureCarrier (Set.range t)) (z k : ℂ) :=
      isAlgebraic_algebraMap (⟨_, hmem⟩ : adjoin AlgebraicClosureCarrier (Set.range t))
    exact isAlgebraic_adjoin_iff.mp halg
  obtain ⟨I, hI⟩ := M.exists_isBasis' (Set.range t)
  have hcard : ((G + 1 : ℕ) : ℕ∞) ≤ I.encard := by
    have h1 := hZImpl.encard_le_eRk_of_subset hZT
    rw [Matroid.eRk_closure_eq, ← hI.encard_eq_eRk, hz'.injective.encard_range] at h1
    simpa using h1
  obtain ⟨I', hExistsSubsetEncardEqHcard_2, hExistsSubsetEncardEqHcard⟩ := Set.exists_subset_encard_eq hcard
  have hIndepIdentity_70 : M.Indep I' := hI.indep.subset hExistsSubsetEncardEqHcard_2
  have : Finite I' := (Set.finite_of_encard_eq_coe hExistsSubsetEncardEqHcard).to_subtype
  have hN : Nat.card I' = G + 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hExistsSubsetEncardEqHcard, ENat.toNat_natCast]
  let e' : Option (Fin G) ≃ I' := (finSuccEquiv G).symm.trans ((finCongr hN.symm).trans (Finite.equivFin I').symm)
  choose i hi using fun k => (hExistsSubsetEncardEqHcard_2.trans hI.subset) (e' k).2
  have hr : AlgebraicIndependent AlgebraicClosureCarrier fun k => t (i k) := by
    have h2 := (AlgebraicIndependent.matroid_indep_iff.mp hIndepIdentity_70).comp e' e'.injective
    convert h2 using 1
    funext k
    exact hi k
  obtain ⟨P, d, hP0, houseInProof_7, hPv⟩ := hDepPos_3 fun o => o.elim j₀ i
  have hP1 : aeval (fun o : Option (Option (Fin G)) => o.elim 1 fun k => t (i k)) P = 0 := by
    have h3 := hPv b
    have hpe : (p b ∘ fun o : Option (Option (Fin G)) => o.elim j₀ i) =
        fun o => p b j₀ * o.elim 1 fun k => t (i k) := by
      funext o
      cases o <;> simp [t, mul_div_cancel₀ _ hMulLeAdd]
    rw [hpe, aevalIdentity_107 houseInProof_7] at h3
    exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero _ hMulLeAdd)
  have hQ : bind₁ (fun o : Option (Option (Fin G)) => o.elim 1 X) P = 0 := by
    refine algebraicIndependent_iff.mp hr _ ?_
    have hfunImpl : (fun o : Option (Option (Fin G)) => aeval (fun k => t (i k)) (o.elim (1 : MvPolynomial (Option (Fin G)) AlgebraicClosureCarrier) X)) =
        fun o => o.elim 1 fun k => t (i k) := by
      funext o
      cases o <;> simp
    rw [aeval_bind₁, hfunImpl]
    exact hP1
  exact hP0 (pEqZero_28 houseInProof_7 hQ)

end Arithmetic.AbelianHeights.RelativeForm
