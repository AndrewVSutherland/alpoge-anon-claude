module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Derivation2

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open DerivationCharZeroTheory DerivationCharZeroTheory.ArithmeticAbelianHeightsCondition_15

namespace LiftCondition_59

theorem isTranscendenceBasisIdentity_2 {K γ : Type} [Field K] [CharZero K] [Fintype γ]
    (κ : IntermediateField ℚ K) (c : γ → K) (hκ : κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ) (x : Fin m → κ), (∀ b, (x b : K) = c (j b)) ∧ IsTranscendenceBasis ℚ x := by
  classical
  subst hκ
  let hCardLeR_2 : γ → gen c := fun g => ⟨c g, IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩⟩
  have hmapImpl : (IntermediateField.adjoin ℚ (Set.range hCardLeR_2)).map (gen c).val = gen c := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have htop : IntermediateField.adjoin ℚ (Set.range hCardLeR_2) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hy : (y : K) ∈ (IntermediateField.adjoin ℚ (Set.range hCardLeR_2)).map (gen c).val := by
      rw [hmapImpl]
      exact y.2
    obtain ⟨y', hy', he⟩ := hy
    have hyyImpl : y' = y := Subtype.ext he
    exact hyyImpl ▸ hy'
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range hCardLeR_2)) (gen c) := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, htsImpl, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range hCardLeR_2)
  have := ((Set.finite_range hCardLeR_2).subset htsImpl).fintype
  let e := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, fun b => (htsImpl (e b).2).choose, fun b => (e b : gen c), fun b => ?_,
    (isTranscendenceBasis_equiv e).2 ht⟩
  exact (congrArg Subtype.val (htsImpl (e b).2).choose_spec).symm

end LiftCondition_59

open LiftCondition_59 in
theorem liftCondition_6 : LiftCondition_59 := by
  intro dual ext X γ _ c hκ K₀ _ _ _ ι n aevalEqPolynomial T₀ hT
  classical
  obtain ⟨m, j, x, hx, hτ⟩ := isTranscendenceBasisIdentity_2 X.κ c hκ
  have hτ' := (isTranscendenceBasisIff _).2 hτ
  obtain ⟨hSumIdentity_6, hAlgebraMapEqBy_4⟩ := dual X.κ ⊥ (Fin m) x hτ'
  let B : Fin m ⊕ Fin X.s → X.K := Sum.elim (c ∘ j) X.T
  have hB : IsTranscendenceBasis ℚ B := by
    have hsum := hτ.sumElim_comp X.basis
    refine (isTranscendenceBasis_equiv' (Equiv.sumComm (Fin m) (Fin X.s)) ?_).2 hsum
    funext g
    rcases g with b | i
    · simp [B, hx]
    · rfl
  have hB' := (isTranscendenceBasisIff _).2 hB
  obtain ⟨D2, hD2Impl⟩ := dual X.K ⊥ (Fin m ⊕ Fin X.s) B hB'
  have hPowBound_83 : ∀ g, c g ∈ X.κ := fun g => hκ ▸ IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩
  have isLeftInProof_7 : ∀ i g, X.D i (c g) = 0 := fun i g => X.vertical i _ (hPowBound_83 g)
  have hInrIdentity_38 : ∀ i, D2 (Sum.inr i) = X.D i := fun i => Derivation.ext fun y => by
    have h := sumIdentity_206 ext (RingHom.id X.K) B hB' D2 hD2Impl (X.D i) y
    rw [Fintype.sum_sum_type] at h
    simpa [B, isLeftInProof_7, X.dual] using h.symm
  have hpres : ∀ b, ArithmeticCondition_47 X.κ (D2 (Sum.inl b)) := fun b y hy => by
    have h := sumIdentity_206 ext (algebraMap X.κ X.K) x hτ' hSumIdentity_6 hAlgebraMapEqBy_4 (D2 (Sum.inl b)) ⟨y, hy⟩
    have hb : ∀ b', D2 (Sum.inl b) (algebraMap X.κ X.K (x b')) = if b = b' then 1 else 0 := fun b' => by
      have h' := hD2Impl.2 (Sum.inl b) (Sum.inl b')
      simpa [B, hx] using h'
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    have hy' : algebraMap X.κ X.K ⟨y, hy⟩ = y := rfl
    rw [hy'] at h
    rw [h]
    exact (hSumIdentity_6 b ⟨y, hy⟩).2
  have hAevalIdentity_16 : ∀ b i, D2 (Sum.inl b) (X.T i) = 0 := fun b i => by
    simpa [B] using hD2Impl.2 (Sum.inl b) (Sum.inr i)
  have arithmeticCondition_167 : ∀ b b', D2 (Sum.inl b) (c (j b')) = 0 ∨ D2 (Sum.inl b) (c (j b')) = 1 := fun b b' => by
    have h := hD2Impl.2 (Sum.inl b) (Sum.inl b')
    simp only [B, Sum.elim_inl, Function.comp_apply] at h
    rw [h]
    split_ifs <;> simp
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
        have hD0 : D0Impl = ∑ l : t0, D0Impl (l : K₀) • d l := Derivation.ext fun y => by
          rw [sumIdentity_9]
          simpa using sumIdentity_206 ext (RingHom.id K₀) Subtype.val ht0Impl d hd D0Impl y
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, hspImpl, finrank_top, Module.finrank_eq_card_basis aevalEqPolynomial, Fintype.card_fin] at h
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((isTranscendenceBasisIff _).1 ht0Impl).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨hDual_35, hsub, hsup⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l) hti.to_subtype_range
  obtain ⟨IsHomogeneousCondition, detFinThree_13⟩ := dual X.K ⊥ hDual_35 Subtype.val ((isTranscendenceBasisIff _).2 hsup)
  let AnalyticOnNhdBallMapsToKroneckerData : t0 → Derivation ℚ X.K X.K := fun l => IsHomogeneousCondition ⟨ι l, hsub ⟨l, rfl⟩⟩
  have hNormLeMul : ∀ l l' : t0, AnalyticOnNhdBallMapsToKroneckerData l (ι l') = if l = l' then 1 else 0 := fun l l' => by
    have h := detFinThree_13.2 ⟨ι l, hsub ⟨l, rfl⟩⟩ ⟨ι l', hsub ⟨l', rfl⟩⟩
    by_cases hll : l = l'
    · subst hll
      simpa using h
    · have hNeInProof : (⟨ι l, hsub ⟨l, rfl⟩⟩ : hDual_35) ≠ ⟨ι l', hsub ⟨l', rfl⟩⟩ :=
        fun h' => hll (Subtype.ext (ι.injective (congrArg Subtype.val h')))
      simp only [hll, hNeInProof, ↓reduceIte] at h ⊢
      exact h
  let V : Derivation ℚ X.K X.K → t0 → X.K := fun E l => E (ι l)
  let W : Fin X.s ⊕ Fin m → t0 → X.K := Sum.elim (fun i => V (X.D i)) fun b => V (D2 (Sum.inl b))
  have hexpImpl : ∀ E : Derivation ℚ X.K X.K, V E = ∑ g, E (B g) • V (D2 g) := fun E => funext fun l => by
    have h := sumIdentity_206 ext (RingHom.id X.K) B hB' D2 hD2Impl E (ι l)
    simpa [V, Finset.sum_apply] using h
  have hmem : ∀ g, V (D2 g) ∈ Submodule.span X.K (Set.range W) := fun g => by
    rcases g with b | i
    · exact Submodule.subset_span ⟨Sum.inr b, rfl⟩
    · rw [hInrIdentity_38]
      exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hspanImpl : Submodule.span X.K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have hvImpl : v = ∑ l, v l • V (AnalyticOnNhdBallMapsToKroneckerData l) := by
      funext l'
      simp [V, hNormLeMul, Finset.sum_apply]
    rw [hvImpl]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [hexpImpl]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hmem g)
  have hbalanced : ∀ i i', X.D i (ι (T₀ i')) = if i = i' then 1 else 0 := fun i i' => by
    simpa [hT] using X.dual i i'
  have hAlgebraMapIdentity_35 : ∀ i y, y ∈ X.κ → X.D i y = 0 := fun i y hy => X.vertical i y hy
  have hWl : LinearIndependent X.K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ i' ∈ S, a i' * X.D i' (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, Finset.sum_apply] using this
    have h2 : ∑ i' ∈ S, a i' * X.D i' (ι (T₀ i)) = 0 := by
      have hc : ∀ i', X.D i' (ι (T₀ i)) = ∑ l : t0, X.D i' (ι l) * ι (d l (T₀ i)) := fun i' =>
        sumIdentity_206 ext ι Subtype.val ht0Impl d hd (X.D i') (T₀ i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [hbalanced, hi] using h2
  obtain ⟨k, σ, mulIdentity_8, hli⟩ := addEqFinrank W hWl hspanImpl
  rw [Module.finrank_fintype_fun_eq_card, hcard] at mulIdentity_8
  let δ : Fin k → Derivation ℚ X.K X.K := fun a => D2 (Sum.inl (σ a))
  let e : Fin k ⊕ Fin X.s ≃ Fin n := finSumFinEquiv.trans (finCongr mulIdentity_8)
  let M : Fin k ⊕ Fin X.s → Fin n → X.K := fun r i => ∑ l : t0, Sum.elim δ X.D r (ι l) * ι (aevalEqPolynomial.repr (d l) i)
  have hdx : ∀ l y, d l y = ∑ i, aevalEqPolynomial.repr (d l) i * aevalEqPolynomial i y := fun l y => by
    conv_lhs => rw [← aevalEqPolynomial.sum_repr (d l)]
    exact sumIdentity_9 _ _ _ y
  have hM : ∀ r y, Sum.elim δ X.D r (ι y) = ∑ i, M r i * ι (aevalEqPolynomial i y) := fun r y => by
    rw [sumIdentity_206 ext ι Subtype.val ht0Impl d hd (Sum.elim δ X.D r) y]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent X.K fun r (l : t0) => Sum.elim δ X.D r (ι l) := by
    convert hli using 1
    funext r
    rcases r with a | i <;> rfl
  exact ⟨k, m, e, δ, _, j, matrixNeZero_23 ι e aevalEqPolynomial _ M hM Subtype.val hV, hB,
    fun a => ⟨hpres _, hAevalIdentity_16 _, arithmeticCondition_167 _⟩, fun u => matrixIdentity_404 ι e aevalEqPolynomial _ M hM u⟩

end Arithmetic.V.EffectiveForm.Field
