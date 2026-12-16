module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition2
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.FinsetSumDerivationApply
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.LamIffSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionCondition_3
open Arithmetic.V.EffectiveForm

section Conj
variable {S : UltrafilterTendstoTendstoCharZero} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

private def derivationInProof_46 (σ : Ω ≃ₐ[S.E] Ω) (D : Derivation S.E Ω Ω) : Derivation S.E Ω Ω where
  toFun x := σ (D (σ.symm x))
  map_add' x y := by simp only [map_add]
  map_smul' c x := by simp only [map_smul, Derivation.map_smul, RingHom.id_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show σ (D (σ.symm (x * y))) = x * σ (D (σ.symm y)) + y * σ (D (σ.symm x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]

private theorem conjIdentity_4 (σ : Ω ≃ₐ[S.E] Ω) (D : Derivation S.E Ω Ω) (Q : S.G.Point Ω) (b : Fin S.ω.g) :
    S.homogeneousRestrictScalars (derivationInProof_46 σ D) (S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Q) b =
      σ (S.homogeneousRestrictScalars D Q b) :=
  S.G.algebraMapIdentity_11 S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) b (D.restrictScalars S.k)
    ((derivationInProof_46 σ D).restrictScalars S.k) (fun t => by
      show σ (D (σ.symm (σ t))) = σ (D t)
      rw [AlgEquiv.symm_apply_apply]) Q

private theorem addIdentity_102 (D : Derivation S.E Ω Ω) (A B : S.G.Point Ω) :
    S.homogeneousRestrictScalars D (A + B) = S.homogeneousRestrictScalars D A + S.homogeneousRestrictScalars D B := by
  funext a
  simp [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, map_add]

end Conj

open GCondition_5 in
theorem algOfSizeGtAlgebraMap_4 {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) {S : UltrafilterTendstoTendstoCharZero} {g : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.AlgebraicIndependentAlgOfSize_2 g P o ξ T) (hbasis : IsTranscendenceBasis S.E fun t : T => ξ t)
    {C : IntermediateField S.E Ω} (Γ : S.CharZeroPointLamGData (G g) θ P o ξ C) :
    ∃ (a : ℕ) (w : Fin a → Ω), AlgebraicIndependent ℚ w ∧
      (∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.Point S.E),
        S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s → ∀ i, σ (w i) = w i) ∧
      ∀ (m : ℕ) (x : C), g ≤ m → AlgOfSize m (fun t : T => ξ t) (algebraMap C Ω x) →
        AlgOfSize (G^[40] m) w (algebraMap C Ω x) := by
  classical
  obtain ⟨hch, hOneNeZeroIdentity, -, heightLeFinrank⟩ := hP
  obtain ⟨_, dataLam, -⟩ := id hS
  have hr : S.r + 1 ≤ g := dataLam.2.2.2.1
  have hL : SizeCalculus.ModelCondition G := hT.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hLogLePow_16 : IsTranscendenceBasis ℚ (fun t : T => ξ t) := isTranscendenceBasisInProof_9 hbasis
  have hy₁ : AlgebraicIndependent ℚ (fun t : T => ξ t) := hLogLePow_16.1
  have hTcard : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using T.card_le_univ
  have hupImpl : ∀ {x : ℕ} (k : ℕ), 1 ≤ k → x ≤ g + 1 → x ≤ G^[k] g := fun k hk hx =>
    hx.trans ((hG.addLeMax 1 g).trans (hG.powLeSize hk le_rfl))
  have hgk : ∀ k : ℕ, g ≤ G^[k] g := fun k => hG.bLePow k g
  let W : Option (Fin (S.r + 1)) → Ω := fun j => j.elim (algebraMap S.k Ω θ) ξ
  let K0 : IntermediateField ℚ Ω := gen W
  have hAlgebraMapEqIntermediateField_3 : algebraMap S.k Ω θ ∈ K0 := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have hIntermediateFieldIdentity_15 : ∀ l, ξ l ∈ K0 := fun l => IntermediateField.subset_adjoin _ _ ⟨some l, rfl⟩
  have hg3 : 3 ≤ G g := by have := hG.addBound_4 g; omega
  obtain ⟨b, hb⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (K := Ω) hbasis
  have hd : ∀ t l, b t (ξ l) ∈ K0 ∧ AlgOfSize (G (G g)) (fun t : T => ξ t) (b t (ξ l)) := by
    intro t l
    refine algOfSizeMembership_2 hL hy₁ (g := G g) (hupImpl 1 le_rfl (by omega)) K0 (fun s => hIntermediateFieldIdentity_15 s)
      ((b t).restrictScalars ℚ) (fun s => ?_) (hIntermediateFieldIdentity_15 l) ((heightLeFinrank l).mono (hG.valuationStrictBound_2 g).le)
    show b t (ξ s) ∈ K0 ∧ AlgOfSize (G g) (fun t : T => ξ t) (b t (ξ s))
    rw [hb t s]
    split_ifs
    · exact ⟨one_mem _, algOfSize_30 _ hg3 (mul_one 1)⟩
    · exact ⟨zero_mem _, algOfSize_30 _ hg3 (mul_zero 0)⟩
  let morGt := CorollariesLogCotangentCondition_3.derivationInProof_13 (E := S.E) S.ω o ξ
  have hElimGtIdentity : ∀ D, S.homogeneousRestrictScalars D P = morGt D := evalIdentityHomogeneousEq S hOneNeZeroIdentity hch
  have hV₁ : ∀ (t : T) a, S.homogeneousRestrictScalars (b t) P a ∈ K0 ∧
      AlgOfSize (G^[2] (G (G g))) (fun t : T => ξ t) (S.homogeneousRestrictScalars (b t) P a) := by
    intro t a
    have h := valueMemAlgOfSize hL hG S hS hy₁ (m := G (G g)) (hgk 2) K0 hAlgebraMapEqIntermediateField_3 o ξ
      (fun l => ⟨hIntermediateFieldIdentity_15 l, (heightLeFinrank l).mono (hgk 2)⟩) (b t) (hd t) a
    rw [hElimGtIdentity]
    exact h
  have hDEqSum_2 : ∀ D : Derivation S.E Ω Ω, D = ∑ t : T, D (ξ t) • b t := fun D =>
    dEqSum hbasis (fun t => b t) hb D
  have hrange : LinearMap.range morGt = Submodule.span Ω (Set.range fun (t : T) a => S.homogeneousRestrictScalars (b t) P a) := by
    apply le_antisymm
    · rintro _ ⟨D, rfl⟩
      rw [hDEqSum_2 D, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [hElimGtIdentity]⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨b t, by funext a; simp only [hElimGtIdentity]⟩
  obtain ⟨q, e, finiteIndexInProof_25, he, hδ, hspImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule (LinearMap.range morGt)
  obtain ⟨-, hY⟩ := algOfSizeIdentity hL hG hy₁ (m := G^[2] (G (G g))) K0
    (fun (t : T) a => S.homogeneousRestrictScalars (b t) P a) (hupImpl 4 (by norm_num) (by omega)) hV₁ e finiteIndexInProof_25
    (fun s => by rw [← hrange]; exact he s) hδ (fun v hvImpl => hspImpl v (by rw [hrange]; exact hvImpl))
  obtain ⟨A, T', -, hcard, hB, halg⟩ :=
    cardIdentity_66 (fun p : Fin q × Fin S.ω.g => e p.1 p.2) ξ T hLogLePow_16
  let a := A.card
  let w : Fin a → Ω := fun i => e (A.equivFin.symm i).1.1 (A.equivFin.symm i).1.2
  have hgen : gen w = gen (fun j : A => e j.1.1 j.1.2) := by
    show IntermediateField.adjoin ℚ (Set.range w) = IntermediateField.adjoin ℚ (Set.range fun j : A => e j.1.1 j.1.2)
    congr 1
    exact A.equivFin.symm.surjective.range_comp (fun j : A => e j.1.1 j.1.2)
  have hLinearIndependentEqBy_2 : AlgebraicIndependent ℚ w :=
    hB.1.comp (Sum.inl ∘ A.equivFin.symm) (Sum.inl_injective.comp A.equivFin.symm.injective)
  have ha : a ≤ Fintype.card T := by
    rw [Fintype.card_coe]
    omega
  have algebraMapSubscheme : ∀ s a', IsAlgebraic (gen w) (e s a') := fun s a' => hgen ▸ halg (s, a')
  have hByIdentity_298 : ∀ D : Derivation ℚ Ω Ω, (∀ i, D (w i) = 0) → ∀ s a', D (e s a') = 0 := fun D hD s a' =>
    FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 D (S := Set.range w) (by rintro _ ⟨i, rfl⟩; exact hD i)
      (algebraMapSubscheme s a')
  have hAlgebraMapIdentity_267 : ∀ D : Derivation ℚ Ω Ω, (∀ i, D (w i) = 0) → ∀ x : C, D (algebraMap C Ω x) = 0 := by
    intro D hD x
    have hE : ∀ c : S.E, D (algebraMap S.E Ω c) = 0 := fun c => FiniteOfAlgebraicIndependentOreTheory.valueEqZero_50 D
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic c))
    obtain ⟨D', hD'⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (E := ℚ) (C := S.E) (K := Ω) D hE
    have hu : ∀ i, D (algebraMap C Ω (Γ.u i)) = 0 := by
      intro i
      rw [← hD']
      refine (Γ.stationary D').1 ((hspanLinearMap_2 S hOneNeZeroIdentity hch e finiteIndexInProof_25 he hδ hspImpl D').2 fun s a' => ?_) i
      rw [hD']
      exact hByIdentity_298 D hD s a'
    exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 D
      (S := Set.range fun i => algebraMap C Ω (Γ.u i)) (by rintro _ ⟨i, rfl⟩; exact hu i) ((Γ.closure _).1 ⟨x, rfl⟩)
  have hIsAlgebraicEqBy_8 : ∀ x : C, IsAlgebraic (Algebra.adjoin ℚ (Set.range w)) (algebraMap C Ω x) := by
    intro x
    have h : IsAlgebraic (gen w) (algebraMap C Ω x) := by
      refine FiniteOfAlgebraicIndependentOreTheory.isAlgebraicInProof_4 fun D => ?_
      have hDerivativeEqPos : ∀ i, D.restrictScalars ℚ (w i) = 0 := fun i =>
        D.map_algebraMap (⟨w i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen w)
      exact hAlgebraMapIdentity_267 (D.restrictScalars ℚ) hDerivativeEqPos x
    rwa [gen, IntermediateField.isAlgebraic_adjoin_iff] at h
  have hinv : ∀ (τ : Ω ≃ₐ[S.E] Ω) (s₀ : S.G.Point S.E),
      S.G.map S.homogeneous ((τ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s₀ →
        ∀ s a', τ (e s a') = e s a' := by
    intro τ s₀ hτ
    have hmem : ∀ v ∈ LinearMap.range morGt, (fun a' => τ (v a')) ∈ LinearMap.range morGt := by
      rintro _ ⟨D, rfl⟩
      refine ⟨derivationInProof_46 τ D, funext fun a' => ?_⟩
      rw [← hElimGtIdentity (derivationInProof_46 τ D), ← hElimGtIdentity D]
      have h1 := conjIdentity_4 τ D P a'
      rw [hτ, addIdentity_102, UltrafilterTendstoTendstoCharZero.MatroidECompAlgebraMapApplyTheory.constEqZero_4, add_zero] at h1
      exact h1
    intro s a'
    have hConj_6 : ∀ s', τ (e s (finiteIndexInProof_25 s')) = if s = s' then 1 else 0 := by
      intro s'
      rw [hδ]
      split_ifs <;> simp
    rw [congrFun (hspImpl _ (hmem _ (he s))) a']
    simp [Finset.sum_apply, hConj_6, ite_apply]
  have hsize : ∀ s a' m, g ≤ m → AlgOfSize (G^[8] m) (fun t : T => ξ t) (e s a') := by
    intro s a' m hgm
    have h7 : G^[3] (G^[2] (G (G g))) = G^[7] g := rfl
    exact ((hY s a').2).mono (by rw [h7]; exact hG.powLeSize (by norm_num) hgm)
  refine ⟨a, w, hLinearIndependentEqBy_2, fun τ s₀ hτ i => hinv τ s₀ hτ _ _, fun m x hgm hx => ?_⟩
  have hMaxEqPowLePowLeft := hG.addLeMax 8 m
  have hD := (hL.2.2.1 : SizeCalculus.InrInlCarrier G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[8] m)
    (Option (Fin a)) (fun o => o.elim (algebraMap C Ω x) w) ⟨by
      show Fintype.card T ≤ G^[8] m
      omega, by
      rw [Fintype.card_option, Fintype.card_fin]
      omega, by
      rintro (_ | i)
      · exact hx.mono (hG.bLePow 8 m)
      · exact hsize _ _ m hgm⟩
    fun h => ((hLinearIndependentEqBy_2.option_iff_transcendental _).1 h) (hIsAlgebraicEqBy_8 x)
  have hPowEqBy_307 : G (G^[8] m) ≤ G^[40] m := by
    rw [← Function.iterate_succ_apply' G 8 m]
    exact hG.powLeSize (by norm_num) le_rfl
  exact AlgOfSize.mono hPowEqBy_307 hD

end Corollaries.LogCotangent.PointConditionCondition_3
