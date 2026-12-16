module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Derivation2

@[expose] public section

namespace Arithmetic.V.EffectiveForm.Field

open Arithmetic.V.DerivationCharZeroTheory Arithmetic.V.DerivationCharZeroTheory.ArithmeticAbelianHeightsCondition_15

private theorem isTranscendenceBasisIdentity_3 {K γ : Type} [Field K] [CharZero K]
    [Finite γ] (κ : IntermediateField ℚ K) (c : γ → K) (hκ : κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ) (τ : Fin m → κ), (∀ b, (τ b : K) = c (j b)) ∧
      IsTranscendenceBasis ℚ τ := by
  classical
  let s : Set κ := Subtype.val ⁻¹' Set.range c
  have hc : Set.range c ⊆ κ := hκ ▸ IntermediateField.subset_adjoin ℚ _
  have htop : IntermediateField.adjoin ℚ s = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    rw [Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, hc hx⟩, rfl⟩, hκ]
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ s) κ := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, htsImpl, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) s
  have hfin : t.Finite := ((Set.finite_range c).preimage Subtype.val_injective.injOn).subset htsImpl
  let : Fintype t := hfin.fintype
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  have hj : ∀ b, ∃ g, c g = (e b : K) := fun b => htsImpl (e b).2
  exact ⟨Fintype.card t, fun b => (hj b).choose, fun b => e b, fun b => (hj b).choose_spec.symm,
    ht.comp_equiv e⟩

theorem liftCondition_6 : LiftCondition_59 := by
  intro dual ext X γ _ c hκ K₀ _ _ hK₀ ι n aevalEqPolynomial T₀ hT
  classical
  obtain ⟨t0, ht0Impl⟩ := exists_isTranscendenceBasis (⊥ : IntermediateField ℚ K₀) K₀
  obtain ⟨d, hd⟩ := dual K₀ ⊥ t0 Subtype.val ht0Impl
  have hLinearIndependentGtAeval : LinearIndependent K₀ d := by
    refine linearIndependent_iff'.2 fun S g hg i hi => ?_
    have h := congrArg (fun D0Impl : Derivation ℚ K₀ K₀ => D0Impl (i : K₀)) hg
    simpa [sumIdentity_9, hd.2, hi] using h
  have : Module.Finite K₀ (Derivation ℚ K₀ K₀) := Module.Finite.of_basis aevalEqPolynomial
  have : Finite t0 := hLinearIndependentGtAeval.finite
  let : Fintype t0 := Fintype.ofFinite t0
  have hcard : Fintype.card t0 = n := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_eq_card_basis aevalEqPolynomial] using hLinearIndependentGtAeval.fintype_card_le_finrank
    · have hspImpl : Submodule.span K₀ (Set.range d) = ⊤ := by
        refine Submodule.eq_top_iff'.2 fun D0Impl => ?_
        have hD0 : D0Impl = ∑ l : t0, D0Impl (l : K₀) • d l := Derivation.ext fun x => by
          rw [sumIdentity_9]
          simpa using sumIdentity_206 ext (RingHom.id K₀) Subtype.val ht0Impl d hd D0Impl x
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, hspImpl, finrank_top, Module.finrank_eq_card_basis aevalEqPolynomial, Fintype.card_fin] at h
  obtain ⟨m, j, τ, hCardLeG, hτ⟩ := isTranscendenceBasisIdentity_3 X.κ c hκ
  have hτ' := (isTranscendenceBasisIff _).2 hτ
  obtain ⟨hSumIdentity_6, hAlgebraMapEqBy_4⟩ := dual X.κ ⊥ (Fin m) τ hτ'
  let B : Fin X.s ⊕ Fin m → X.K := Sum.elim X.T (algebraMap X.κ X.K ∘ τ)
  have hQExpansionIdentity : IsTranscendenceBasis ℚ B := hτ.sumElim_comp X.basis
  have hB : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) B :=
    (isTranscendenceBasisIff _).2 hQExpansionIdentity
  obtain ⟨D2, hD2Impl⟩ := dual X.K ⊥ (Fin X.s ⊕ Fin m) B hB
  have hTi : ∀ i, ι (T₀ i) = X.T i := fun i => (congrFun hT i).symm
  have hInlEqDerivation : ∀ i, D2 (Sum.inl i) = X.D i := fun i => Derivation.ext fun x => by
    have h := sumIdentity_206 ext (RingHom.id X.K) B hB D2 hD2Impl (X.D i) x
    rw [Fintype.sum_sum_type] at h
    simpa [B, X.dual, X.vertical] using h.symm
  have hInrIdentity_38 : ∀ b g, D2 (Sum.inr b) (B g) = if Sum.inr b = g then 1 else 0 :=
    fun b => hD2Impl.2 (Sum.inr b)
  have hpres : ∀ b, ArithmeticCondition_47 X.κ (D2 (Sum.inr b)) := fun b x hx => by
    have h := sumIdentity_206 ext (algebraMap X.κ X.K) τ hτ' hSumIdentity_6 hAlgebraMapEqBy_4 (D2 (Sum.inr b)) ⟨x, hx⟩
    have hb : ∀ b', D2 (Sum.inr b) (algebraMap X.κ X.K (τ b')) = if b = b' then 1 else 0 :=
      fun b' => by simpa [B] using hInrIdentity_38 b (Sum.inr b')
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    have hx' : algebraMap X.κ X.K ⟨x, hx⟩ = x := rfl
    rw [hx'] at h
    rw [h]
    exact (hSumIdentity_6 b ⟨x, hx⟩).2
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((isTranscendenceBasisIff _).1 ht0Impl).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨B', hHB_2, hB'⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l)
      hti.to_subtype_range
  obtain ⟨IsHomogeneousCondition, detFinThree_13⟩ := dual X.K ⊥ B' Subtype.val ((isTranscendenceBasisIff _).2 hB')
  let AnalyticOnNhdBallMapsToKroneckerData : t0 → Derivation ℚ X.K X.K := fun l => IsHomogeneousCondition ⟨ι l, hHB_2 ⟨l, rfl⟩⟩
  have hNormLeMul : ∀ l l' : t0, AnalyticOnNhdBallMapsToKroneckerData l (ι l') = if l = l' then 1 else 0 := fun l l' => by
    have h := detFinThree_13.2 ⟨ι l, hHB_2 ⟨l, rfl⟩⟩ ⟨ι l', hHB_2 ⟨l', rfl⟩⟩
    by_cases hlm : l = l'
    · subst hlm
      simpa using h
    · have hLDistinct : (⟨ι l, hHB_2 ⟨l, rfl⟩⟩ : B') ≠ ⟨ι l', hHB_2 ⟨l', rfl⟩⟩ := fun h' =>
        hlm (Subtype.ext (ι.injective (congrArg Subtype.val h')))
      simp only [hlm, hLDistinct, ↓reduceIte] at h ⊢
      exact h
  let V : Derivation ℚ X.K X.K → t0 → X.K := fun E l => E (ι l)
  let W : Fin X.s ⊕ Fin m → t0 → X.K := fun g => V (D2 g)
  have hexpImpl : ∀ E : Derivation ℚ X.K X.K, V E = ∑ g, E (B g) • W g := fun E => funext fun l => by
    have h := sumIdentity_206 ext (RingHom.id X.K) B hB D2 hD2Impl E (ι l)
    simpa [V, W, Finset.sum_apply] using h
  have hspanImpl : Submodule.span X.K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have hvImpl : v = ∑ l, v l • V (AnalyticOnNhdBallMapsToKroneckerData l) := by
      funext l
      simp [V, hNormLeMul, Finset.sum_apply]
    rw [hvImpl]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [hexpImpl]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have hWl : LinearIndependent X.K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ i' ∈ S, a i' * X.D i' (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, hInlEqDerivation, Finset.sum_apply] using this
    have h2 : ∑ i' ∈ S, a i' * X.D i' (ι (T₀ i)) = 0 := by
      have hc : ∀ i', X.D i' (ι (T₀ i)) = ∑ l : t0, X.D i' (ι l) * ι (d l (T₀ i)) := fun i' =>
        sumIdentity_206 ext ι Subtype.val ht0Impl d hd (X.D i') (T₀ i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [hTi, X.dual, hi] using h2
  obtain ⟨k, σ, mulIdentity_8, hli⟩ := addEqFinrank W hWl hspanImpl
  rw [Module.finrank_fintype_fun_eq_card, hcard] at mulIdentity_8
  let δ : Fin k → Derivation ℚ X.K X.K := fun a => D2 (Sum.inr (σ a))
  let e : Fin k ⊕ Fin X.s ≃ Fin n := finSumFinEquiv.trans (finCongr mulIdentity_8)
  let M : Fin k ⊕ Fin X.s → Fin n → X.K := fun r i =>
    ∑ l : t0, Sum.elim δ X.D r (ι l) * ι (aevalEqPolynomial.repr (d l) i)
  have hdx : ∀ l x, d l x = ∑ i, aevalEqPolynomial.repr (d l) i * aevalEqPolynomial i x := fun l x => by
    conv_lhs => rw [← aevalEqPolynomial.sum_repr (d l)]
    exact sumIdentity_9 _ _ _ x
  have hM : ∀ r x, Sum.elim δ X.D r (ι x) = ∑ i, M r i * ι (aevalEqPolynomial i x) := fun r x => by
    rw [sumIdentity_206 ext ι Subtype.val ht0Impl d hd (Sum.elim δ X.D r) x]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent X.K fun r (l : t0) => Sum.elim δ X.D r (ι l) := by
    convert hli using 1
    funext r
    rcases r with a | i
    · rfl
    · simp [W, V, hInlEqDerivation]
  have hcj : ∀ b, B (Sum.inr b) = c (j b) := hCardLeG
  refine ⟨k, m, e, δ, _, j, matrixNeZero_23 ι e aevalEqPolynomial _ M hM Subtype.val hV, ?_,
    fun a => ⟨hpres _, fun i => ?_, fun b => ?_⟩, fun u => matrixIdentity_404 ι e aevalEqPolynomial _ M hM u⟩
  · convert hQExpansionIdentity.comp_equiv (Equiv.sumComm (Fin m) (Fin X.s)) using 1
    funext g
    rcases g with b | i
    · exact (hcj b).symm
    · rfl
  · simpa [B] using hInrIdentity_38 (σ a) (Sum.inl i)
  · rw [← hcj]
    by_cases hb : σ a = b <;> simp [δ, hInrIdentity_38, hb]

end Arithmetic.V.EffectiveForm.Field
