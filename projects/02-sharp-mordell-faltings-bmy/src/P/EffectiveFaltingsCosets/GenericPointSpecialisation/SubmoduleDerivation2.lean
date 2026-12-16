module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SubmoduleDerivation

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointLamCondition
open Module

variable {E L : Type} [Field E] [Field L] [Algebra E L] {g : ℕ} (w : Derivation E L L →ₗ[L] (Fin g → L))

theorem existsDerivation_22 (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D u : Derivation E L L} (hs : ∃ s : Derivation E L L, (fun i => D (w u i)) = w s) :
    ∃ s : Derivation E L L, (fun i => u (w D i)) = w s := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨s - ⁅D, u⁆, funext fun i => ?_⟩
  have h1 := hC D u i
  have h2 : D (w u i) = w s i := congrFun hs i
  rw [map_sub, Pi.sub_apply, ← h1, ← h2]
  ring

theorem derivationIff_2 (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D : Derivation E L L} :
    DerivationIntegralIdentityCondition (⇑w) D ↔ ∀ t : Derivation E L L, ∃ s : Derivation E L L, (fun i => t (w D i)) = w s :=
  ⟨fun hD t => existsDerivation_22 w hC (hD t), fun hD u => existsDerivation_22 w hC (hD u)⟩

theorem derivationIff_4 (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D u s : Derivation E L L} (hD : DerivationIntegralIdentityCondition (⇑w) D) (hu : DerivationIntegralIdentityCondition (⇑w) u)
    (hs : (fun i => D (w u i)) = w s) : DerivationIntegralIdentityCondition (⇑w) s := by
  rw [derivationIff_2 w hC] at hu ⊢
  intro t
  obtain ⟨s1, h1⟩ := hu t
  obtain ⟨s2, h2⟩ := hD s1
  obtain ⟨s3Impl, h3⟩ := hu ⁅t, D⁆
  refine ⟨s2 + s3Impl, funext fun i => ?_⟩
  have e1 : t (w u i) = w s1 i := congrFun h1 i
  have e2 : D (w s1 i) = w s2 i := congrFun h2 i
  have e3Impl : ⁅t, D⁆ (w u i) = w s3Impl i := congrFun h3 i
  have mvPolynomialSubring : D (w u i) = w s i := congrFun hs i
  rw [map_add, Pi.add_apply, ← mvPolynomialSubring, ← e2, ← e1, ← e3Impl, Derivation.commutator_apply]
  ring

def submoduleDerivation_3 : Submodule L (Derivation E L L) where
  carrier := {D | DerivationIntegralIdentityCondition (⇑w) D}
  add_mem' {D D'} hD hD' u := by
    obtain ⟨s, hs⟩ := hD u
    obtain ⟨s', hs'⟩ := hD' u
    exact ⟨s + s', funext fun i => by simp [← congrFun hs i, ← congrFun hs' i]⟩
  zero_mem' u := ⟨0, funext fun i => by simp⟩
  smul_mem' f D hD u := by
    obtain ⟨s, hs⟩ := hD u
    exact ⟨f • s, funext fun i => by simp [← congrFun hs i]⟩

theorem submoduleSubmoduleDerivation [CharZero E] [IsAlgClosed E]
    (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    (intermediateFieldInProof_132 : ∀ (C : IntermediateField E L) (s : L) (μ : Fin g → C),
      (∀ v : Derivation C L L, v s = ∑ i, μ i • w (v.restrictScalars E) i) → ∀ v : Derivation C L L, v s = 0)
    (C : IntermediateField E L) (hN : ∀ D : Derivation E L L, DerivationIntegralIdentityCondition (⇑w) D ↔ ∀ f ∈ C, D f = 0)
    (hCmax : ∀ f, (∀ D : Derivation E L L, DerivationIntegralIdentityCondition (⇑w) D → D f = 0) → f ∈ C) :
    SubmoduleSpanCondition_16 (⇑w) (DerivationIntegralIdentityCondition (⇑w)) := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Submodule L (Fin g → L), W = (submoduleDerivation_3 w).map w := ⟨_, rfl⟩
  have hmemW : ∀ x, x ∈ W ↔ ∃ D : Derivation E L L, DerivationIntegralIdentityCondition (⇑w) D ∧ w D = x := by
    intro x
    rw [hW]
    exact Submodule.mem_map
  have hstab : ∀ D : Derivation E L L, DerivationIntegralIdentityCondition (⇑w) D → ∀ x ∈ W, (fun i => D (x i)) ∈ W := by
    intro D hD x hx
    obtain ⟨u, hu, rfl⟩ := (hmemW x).1 hx
    obtain ⟨s, hs⟩ := hD u
    exact (hmemW _).2 ⟨s, derivationIff_4 w hC hD hu hs, hs.symm⟩
  obtain ⟨m, e, σ, he, hδ, hspanImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule W
  have heC : ∀ s a, e s a ∈ C := fun s a =>
    hCmax _ fun D hD => CorollariesLogCotangentCondition_3.valueEqZero_343 he hδ hspanImpl D (hstab D hD) s a
  have hkill : ∀ (D' : Derivation E C C) (t : Fin m) (j : Fin g), D' ⟨e t j, heC t j⟩ = 0 := by
    intro D' t j
    obtain ⟨Dt, hDt⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (K := L) D'
    obtain ⟨rangeInProof_47, hNormNeNe⟩ : ∃ f : Fin g → C, ∀ a,
        f a = (if a = j then 1 else 0) - ∑ s, if a = σ s then (⟨e s j, heC s j⟩ : C) else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ f : Fin g → C, ∀ a,
        f a = ∑ s, if a = σ s then D' ⟨e s j, heC s j⟩ else 0 := ⟨_, fun _ => rfl⟩
    have hRangeIdentity_26 : ∀ a, D' (rangeInProof_47 a) = -μ a := by
      intro a
      rw [hNormNeNe, hμ, map_sub, map_sum]
      simp only [apply_ite D', D'.map_one_eq_zero, map_zero, ite_self, zero_sub]
    have hLamEqZero : ∀ x ∈ W, ∑ a, algebraMap C L (rangeInProof_47 a) * x a = 0 := by
      intro x hx
      have hxj := congrFun (hspanImpl x hx) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxj
      simp only [hNormNeNe, map_sub, map_sum, apply_ite (algebraMap C L), map_one, map_zero, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, IntermediateField.algebraMap_apply]
      rw [sub_eq_zero, hxj]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    obtain ⟨s0, hs0⟩ : ∃ s0 : L, s0 = ∑ a, algebraMap C L (rangeInProof_47 a) * w Dt a := ⟨_, rfl⟩
    have key : ∀ v : Derivation C L L, v s0 = ∑ a, μ a • w (v.restrictScalars E) a := by
      intro v
      set submoduleZMod_6 : Derivation E L L := v.restrictScalars E with hdescInProof_2
      have hElimInrEqZMod : ∀ f ∈ C, submoduleZMod_6 f = 0 := fun f hf => v.map_algebraMap ⟨f, hf⟩
      have hNMembership : DerivationIntegralIdentityCondition (⇑w) submoduleZMod_6 := (hN submoduleZMod_6).2 hElimInrEqZMod
      have hbrImpl : DerivationIntegralIdentityCondition (⇑w) ⁅submoduleZMod_6, Dt⁆ := (hN _).2 fun f hf => by
        rw [Derivation.commutator_apply, hElimInrEqZMod f hf, map_zero, sub_zero]
        have : Dt f = algebraMap C L (D' ⟨f, hf⟩) := hDt ⟨f, hf⟩
        rw [this]
        exact hElimInrEqZMod _ (SetLike.coe_mem _)
      have hw1 := hLamEqZero _ ((hmemW _).2 ⟨submoduleZMod_6, hNMembership, rfl⟩)
      have hw2Impl := hLamEqZero _ ((hmemW _).2 ⟨_, hbrImpl, rfl⟩)
      have hptImpl : ∀ a, v (algebraMap C L (rangeInProof_47 a) * w Dt a) =
          Dt (algebraMap C L (rangeInProof_47 a) * w submoduleZMod_6 a) + μ a • w submoduleZMod_6 a +
            algebraMap C L (rangeInProof_47 a) * w ⁅submoduleZMod_6, Dt⁆ a := by
        intro a
        have hc : v (w Dt a) - Dt (w submoduleZMod_6 a) = w ⁅submoduleZMod_6, Dt⁆ a := hC submoduleZMod_6 Dt a
        have hl : Dt (algebraMap C L (rangeInProof_47 a)) = -algebraMap C L (μ a) := by rw [hDt, hRangeIdentity_26, map_neg]
        rw [Derivation.leibniz, Derivation.leibniz, v.map_algebraMap, hl, ← hc]
        simp only [smul_eq_mul]
        rw [Algebra.smul_def]
        ring
      rw [hs0, map_sum, Finset.sum_congr rfl fun a _ => hptImpl a, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← map_sum, hw1, hw2Impl, map_zero, zero_add, add_zero]
    have h0 := intermediateFieldInProof_132 C s0 μ key
    obtain ⟨D, hD, hDe⟩ := (hmemW _).1 (he t)
    obtain ⟨v, hvImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (C := C) D (fun f => (hN D).1 hD _ f.2)
    have rationalInProof_3 : v.restrictScalars E = D := Derivation.ext fun x => hvImpl x
    have h1 := h0 v
    rw [key, rationalInProof_3] at h1
    have hsum : ∑ a, μ a • w D a = algebraMap C L (D' ⟨e t j, heC t j⟩) := by
      have heImpl : ∀ a, w D a = e t a := fun a => congrFun hDe a
      simp only [heImpl, hμ, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', hδ, Algebra.smul_def]
    rw [hsum] at h1
    exact (algebraMap C L).injective (h1.trans (map_zero _).symm)
  choose e' heImpl using fun s a => CorollariesLogCotangentCondition_3.algebraMapIdentity_19 (C := C)
    (FiniteOfAlgebraicIndependentOreTheory.isAlgebraicInProof_4 (K := C) fun D' => hkill D' s a)
  have hee : ∀ s, (fun a => algebraMap E L (e' s a)) = e s := fun s => funext fun a => by
    rw [IsScalarTower.algebraMap_apply E C L, heImpl]
    rfl
  refine ⟨m, e', fun t => ⟨?_, fun ht => ?_⟩⟩
  · rintro ⟨D, hD, rfl⟩
    have ht := hspanImpl _ ((hmemW _).2 ⟨D, hD, rfl⟩)
    rw [ht]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hee s⟩)
  · have hle : Submodule.span L (Set.range fun j a => algebraMap E L (e' j a)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      show (fun a => algebraMap E L (e' s a)) ∈ (W : Set (Fin g → L))
      rw [hee s]
      exact he s
    exact (hmemW t).1 (hle ht)

theorem isAlgebraicEqSum_2 [CharZero E] [IsAlgClosed E]
    (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    (intermediateFieldInProof_132 : ∀ (C : IntermediateField E L) (s : L) (μ : Fin g → C),
      (∀ v : Derivation C L L, v s = ∑ i, μ i • w (v.restrictScalars E) i) → ∀ v : Derivation C L L, v s = 0) :
    ∃ Y : Finset L, (∀ s : L ≃+* L, (∀ D, ∃ D', (fun i => s (w D i)) = w D') → ∀ y ∈ Y, s y = y) ∧
      ∀ μ : Fin g → E, (∀ v : Fin g → E, (∃ D, w D = fun i => algebraMap E L (v i)) → ∑ i, μ i * v i = 0) →
        ∃ (N : ℕ) (t y : Fin N → L), (∀ j, IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) (t j) ∧
          IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) (y j)) ∧
          ∀ D, ∑ i, μ i • w D i = ∑ j, t j * D (y j) := by
  classical
  obtain ⟨m, e, σ, he, hδ, hspanImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule (LinearMap.range w)
  set Y : Finset L := Finset.univ.image fun p : Fin m × Fin g => e p.1 p.2
  have hIdealIdentity_6 : ∀ s a, e s a ∈ Y := fun s a => Finset.mem_image.2 ⟨(s, a), Finset.mem_univ _, rfl⟩
  refine ⟨Y, ?_, ?_⟩
  · intro τ hτ y hy
    obtain ⟨⟨s, a⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨D, hD⟩ := he s
    obtain ⟨D', hD'⟩ := hτ D
    have hmem : (fun i => τ (e s i)) ∈ LinearMap.range w := ⟨D', by rw [← hD', hD]⟩
    have h := congrFun (hspanImpl _ hmem) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hδ, apply_ite τ, map_one, map_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    exact h
  · intro μ hμ
    have hst : ∀ D : Derivation E L L, DerivationIntegralIdentityCondition (⇑w) D ↔ ∀ s a, D (e s a) = 0 := by
      intro D
      constructor
      · intro hD
        refine CorollariesLogCotangentCondition_3.valueEqZero_343 he hδ hspanImpl D ?_
        rintro x ⟨u, rfl⟩
        obtain ⟨s, hs⟩ := hD u
        exact ⟨s, hs.symm⟩
      · intro hD u
        obtain ⟨s, hs⟩ := CorollariesLogCotangentCondition_3.vMembership_13 he hspanImpl D hD (LinearMap.mem_range_self _ u)
        exact ⟨s, hs.symm⟩
    set F := IntermediateField.adjoin E (Y : Set L)
    haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
    have hQuotIdentity : ∀ s a, e s a ∈ F := fun s a => IntermediateField.subset_adjoin E _ (hIdealIdentity_6 s a)
    have hDerivation_10 : ∀ D : Derivation E L L, DerivationIntegralIdentityCondition (⇑w) D ↔ ∀ y ∈ Y, D y = 0 := by
      intro D
      rw [hst]
      constructor
      · intro hD y hy
        obtain ⟨⟨s, a⟩, -, rfl⟩ := Finset.mem_image.1 hy
        exact hD s a
      · intro hD s a
        exact hD _ (hIdealIdentity_6 s a)
    let C : IntermediateField E L := (algebraicClosure F L).restrictScalars E
    have hN : ∀ D : Derivation E L L, DerivationIntegralIdentityCondition (⇑w) D ↔ ∀ f ∈ C, D f = 0 := by
      intro D
      rw [hDerivation_10]
      constructor
      · intro hD f hf
        rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at hf
        exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 D (S := (Y : Set L)) hD hf
      · intro hD y hy
        apply hD
        rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
        exact isAlgebraic_algebraMap (⟨y, IntermediateField.subset_adjoin E _ hy⟩ : F)
    have hCmax : ∀ f, (∀ D : Derivation E L L, DerivationIntegralIdentityCondition (⇑w) D → D f = 0) → f ∈ C := by
      intro f hf
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      refine FiniteOfAlgebraicIndependentOreTheory.isAlgebraicInProof_4 fun D => ?_
      refine hf (D.restrictScalars E) ((hDerivation_10 _).2 fun y hy => ?_)
      exact D.map_algebraMap ⟨y, IntermediateField.subset_adjoin E _ hy⟩
    obtain ⟨m', c, hc⟩ := submoduleSubmoduleDerivation w hC intermediateFieldInProof_132 C hN hCmax
    let φ : (Fin g → L) →ₗ[L] L := ∑ i, algebraMap E L (μ i) • LinearMap.proj i
    have hφ : ∀ x, φ x = ∑ i, μ i • x i := fun x => by
      simp [φ, Algebra.smul_def]
    have hzeroImpl : ∀ D, DerivationIntegralIdentityCondition (⇑w) D → ∑ i, μ i • w D i = 0 := by
      intro D hD
      have hle : Submodule.span L (Set.range fun j a => algebraMap E L (c j a)) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        obtain ⟨arithmeticInProof_15, -, hDj⟩ := (hc _).2 (Submodule.subset_span ⟨j, rfl⟩)
        have h := hμ (c j) ⟨arithmeticInProof_15, hDj⟩
        change φ _ = 0
        rw [hφ]
        simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
      have h := hle ((hc (w D)).1 ⟨D, hD, rfl⟩)
      rw [LinearMap.mem_ker, hφ] at h
      exact h
    obtain ⟨N, y, hy⟩ : ∃ (N : ℕ) (y : Fin N → F), IsTranscendenceBasis E y := by
      have hgen : IntermediateField.adjoin E
          (Set.range fun p : (Y : Set L) => (⟨p, IntermediateField.subset_adjoin E _ p.2⟩ : F)) = ⊤ := by
        apply F.lift_injective
        rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
        refine congrArg (IntermediateField.adjoin E) ?_
        ext x
        constructor
        · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
          exact p.2
        · intro hx
          exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      exact FiniteOfAlgebraicIndependentOreTheory.existsIsTranscendenceBasis_2 (C := F) (K := F) hgen
    obtain ⟨b, hb⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (K := L) hy
    choose u hu using fun j => FiniteOfAlgebraicIndependentOreTheory.algebraMapDistinct (K := L) (b j)
    have huy : ∀ j k, u j (y k : L) = if j = k then 1 else 0 := fun j k => by
      rw [← hb j k, ← hu j]
      rfl
    have hByIdentity_298 : ∀ D : Derivation E L L, (∀ k, D (y k : L) = 0) → DerivationIntegralIdentityCondition (⇑w) D := by
      intro D hD
      rw [hst]
      intro s a
      have h := FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (D.compAlgebraMap F) (S := Set.range y)
        (x := ⟨e s a, hQuotIdentity s a⟩) (by rintro _ ⟨k, rfl⟩; exact hD k) (hy.isAlgebraic_field.isAlgebraic _)
      simpa [Derivation.compAlgebraMap_apply] using h
    refine ⟨N, fun j => ∑ i, μ i • w (u j) i, fun j => (y j : L), fun j => ⟨?_, ?_⟩, fun D => ?_⟩
    · refine FiniteOfAlgebraicIndependentOreTheory.isAlgebraicInProof_4 (E := F) fun D => ?_
      set derivationInProof_136 : Derivation E L L := D.restrictScalars E
      have hDy : ∀ k, derivationInProof_136 (y k : L) = 0 := fun k => D.map_algebraMap (y k)
      have hbrImpl : DerivationIntegralIdentityCondition (⇑w) ⁅derivationInProof_136, u j⁆ := hByIdentity_298 _ fun k => by
        rw [Derivation.commutator_apply, huy, hDy, map_zero, sub_zero]
        split_ifs <;> simp
      have h1 := hzeroImpl derivationInProof_136 (hByIdentity_298 derivationInProof_136 hDy)
      have h2 := hzeroImpl _ hbrImpl
      show derivationInProof_136 (∑ i, μ i • w (u j) i) = 0
      have h4 : ∀ i, derivationInProof_136 (μ i • w (u j) i) = μ i • (u j (w derivationInProof_136 i)) + μ i • w ⁅derivationInProof_136, u j⁆ i := fun i => by
        rw [Derivation.map_smul, ← smul_add]
        congr 1
        rw [← hC derivationInProof_136 (u j) i]
        ring
      rw [map_sum, Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_add_distrib, h2, add_zero]
      have h3 : ∑ i, μ i • u j (w derivationInProof_136 i) = u j (∑ i, μ i • w derivationInProof_136 i) := by
        rw [map_sum]
        simp only [Derivation.map_smul]
      rw [h3, h1, map_zero]
    · exact isAlgebraic_algebraMap (y j)
    · set D' : Derivation E L L := D - ∑ j, D (y j : L) • u j with hD'
      have hCommutatorApply : ∀ k, D' (y k : L) = 0 := fun k => by
        simp [hD', huy]
      have h := hzeroImpl D' (hByIdentity_298 D' hCommutatorApply)
      have hw : w D' = w D - ∑ j, D (y j : L) • w (u j) := by
        rw [hD', map_sub, map_sum]
        simp only [map_smul]
      rw [hw] at h
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_sub,
        Finset.sum_sub_distrib] at h
      rw [sub_eq_zero] at h
      rw [h]
      simp only [Finset.smul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.smul_def]
      ring

end Corollaries.LogCotangent.PointLamCondition
