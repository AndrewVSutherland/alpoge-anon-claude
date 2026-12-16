module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.GroupConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial

namespace CorollariesLogCotangentCondition_3

section Linear
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : LogForms ρ)
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)

def derivationInProof_13 : Derivation E K K →ₗ[K] (Fin ω.g → K) where
  toFun D a := ω.value a o ξ D
  map_add' D D' := by
    funext a
    simp [LogForms.value, mul_add, Finset.sum_add_distrib]
  map_smul' f D := by
    funext a
    simp [LogForms.value, Finset.mul_sum, mul_left_comm]

theorem derivationEqValue (D : Derivation E K K) (a : Fin ω.g) : derivationInProof_13 ω o ξ D a = ω.value a o ξ D := rfl

variable {ω o ξ}

theorem aevalIdentity_88 (D D' : Derivation E K K) (a : Fin ω.g) :
    ω.value a o ξ ⇑(D - D') = ω.value a o ξ D - ω.value a o ξ D' :=
  congrFun (map_sub (derivationInProof_13 (E := E) ω o ξ) D D') a

theorem valueIdentity_2 (D D' : Derivation E K K) (a : Fin ω.g) :
    ω.value a o ξ ⇑(D + D') = ω.value a o ξ D + ω.value a o ξ D' :=
  congrFun (map_add (derivationInProof_13 (E := E) ω o ξ) D D') a

theorem valueIdentity_38 (hC : ω.Closed) (h : ω.AevalCondition o ξ) (t u : Derivation E K K) (a : Fin ω.g) :
    t (ω.value a o ξ u) - u (ω.value a o ξ t) = ω.value a o ξ (⁅t, u⁆ : Derivation E K K) := by
  have hb : (⇑(⁅t.restrictScalars k, u.restrictScalars k⁆ : Derivation k K K)) = ⇑(⁅t, u⁆ : Derivation E K K) := by
    funext x
    simp [Derivation.commutator_apply, Derivation.coe_restrictScalars]
  have := hC K o ξ h a (t.restrictScalars k) (u.restrictScalars k)
  rw [hb] at this
  exact this

theorem derivationIdentity_79 (hC : ω.Closed) (h : ω.AevalCondition o ξ) {D u : Derivation E K K}
    (hs : ∃ s : Derivation E K K, (fun a => D (derivationInProof_13 ω o ξ u a)) = derivationInProof_13 ω o ξ s) :
    ∃ s : Derivation E K K, (fun a => u (derivationInProof_13 ω o ξ D a)) = derivationInProof_13 ω o ξ s := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨s - ⁅D, u⁆, funext fun a => ?_⟩
  have h1 := valueIdentity_38 hC h D u a
  have h2 := congrFun hs a
  simp only [derivationEqValue] at h1 h2 ⊢
  rw [aevalIdentity_88, ← h1, ← h2]
  ring

theorem derivationIff_2 (hC : ω.Closed) (h : ω.AevalCondition o ξ) {D : Derivation E K K} :
    DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D ↔ ∀ t : Derivation E K K, ∃ s : Derivation E K K, (fun a => t (derivationInProof_13 ω o ξ D a)) = derivationInProof_13 ω o ξ s :=
  ⟨fun hD t => derivationIdentity_79 hC h (hD t), fun hD u => derivationIdentity_79 hC h (hD u)⟩

theorem derivationIff_4 (hC : ω.Closed) (h : ω.AevalCondition o ξ) {D u s : Derivation E K K}
    (hD : DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D) (hu : DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) u)
    (hs : (fun a => D (derivationInProof_13 ω o ξ u a)) = derivationInProof_13 ω o ξ s) : DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) s := by
  rw [derivationIff_2 hC h] at hu ⊢
  intro t
  obtain ⟨s1, h1⟩ := hu t
  obtain ⟨s2, h2⟩ := hD s1
  obtain ⟨s3Impl, h3⟩ := hu ⁅t, D⁆
  refine ⟨s2 + s3Impl, funext fun a => ?_⟩
  have e1 := congrFun h1 a
  have e2 := congrFun h2 a
  have e3Impl := congrFun h3 a
  have mvPolynomialSubring := congrFun hs a
  simp only [derivationEqValue] at e1 e2 e3Impl mvPolynomialSubring ⊢
  rw [valueIdentity_2, ← mvPolynomialSubring, ← e2, ← e1, ← e3Impl, Derivation.commutator_apply]
  ring

def submoduleDerivation_3 (hC : ω.Closed) (h : ω.AevalCondition o ξ) : Submodule K (Derivation E K K) where
  carrier := {D | DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D}
  add_mem' {D D'} hD hD' u := by
    obtain ⟨s, hs⟩ := hD u
    obtain ⟨s', hs'⟩ := hD' u
    exact ⟨s + s', funext fun a => by simp [← congrFun hs a, ← congrFun hs' a]⟩
  zero_mem' u := ⟨0, funext fun a => by simp⟩
  smul_mem' f D hD u := by
    obtain ⟨s, hs⟩ := hD u
    exact ⟨f • s, funext fun a => by simp [← congrFun hs a]⟩

end Linear

section Echelon
variable {E K : Type} [Field E] [Field K] [Algebra E K] {g m : ℕ} {V : Submodule K (Fin g → K)}
  {e : Fin m → Fin g → K} {σ : Fin m → Fin g}

theorem vMembership_13 (he : ∀ s, e s ∈ V) (hspanImpl : ∀ v ∈ V, v = ∑ s, v (σ s) • e s)
    (D : Derivation E K K) (hD : ∀ s a, D (e s a) = 0) {x : Fin g → K} (hx : x ∈ V) :
    (fun a => D (x a)) ∈ V := by
  have : (fun a => D (x a)) = ∑ s, D (x (σ s)) • e s := by
    funext a
    conv_lhs => rw [hspanImpl x hx]
    simp [Finset.sum_apply, Derivation.leibniz, hD, mul_comm]
  rw [this]
  exact V.sum_mem fun s _ => V.smul_mem _ (he s)

theorem valueEqZero_343 (he : ∀ s, e s ∈ V) (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (hspanImpl : ∀ v ∈ V, v = ∑ s, v (σ s) • e s) (D : Derivation E K K)
    (hD : ∀ x ∈ V, (fun a => D (x a)) ∈ V) (s : Fin m) (a : Fin g) : D (e s a) = 0 := by
  have h0 : (fun a => D (e s a)) = 0 := by
    rw [hspanImpl _ (hD _ (he s))]
    refine Finset.sum_eq_zero fun s' _ => ?_
    simp only [hδ]
    split_ifs <;> simp
  exact congrFun h0 a

end Echelon

section Main
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem algebraMapIdentity_19 [IsAlgClosed E] {C : Type} [Field C] [Algebra E C] {x : C}
    (hx : IsAlgebraic E x) : ∃ c : E, algebraMap E C c = x := by
  have hi := hx.isIntegral
  refine ⟨-(minpoly E x).coeff 0, ?_⟩
  have hx0 := minpoly.aeval E x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hi)),
    (minpoly.monic hi).leadingCoeff, Polynomial.C_1, one_mul, Polynomial.aeval_add, Polynomial.aeval_X,
    Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hx0
  rw [map_neg]
  exact hx0.symm

theorem finiteDimensionalLeFinrank [CharZero E] (hC : ω.Closed) (h : ω.AevalCondition o ξ) :
    ∃ C : IntermediateField E K, (∀ D : Derivation E K K, DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0) ∧
      ∀ f, (∀ D : Derivation E K K, DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D → D f = 0) → f ∈ C := by
  classical
  obtain ⟨m, e, σ, he, hδ, hspanImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule (LinearMap.range (derivationInProof_13 (E := E) ω o ξ))
  obtain ⟨S, hS⟩ : ∃ S : Set K, S = Set.range fun p : Fin m × Fin ω.g => e p.1 p.2 := ⟨_, rfl⟩
  have hmem : ∀ s a, e s a ∈ IntermediateField.adjoin E S := fun s a =>
    IntermediateField.subset_adjoin E S (hS ▸ ⟨(s, a), rfl⟩)
  have hst : ∀ D : Derivation E K K, DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D ↔ ∀ s a, D (e s a) = 0 := by
    intro D
    constructor
    · intro hD
      refine valueEqZero_343 he hδ hspanImpl D ?_
      rintro x ⟨u, rfl⟩
      obtain ⟨s, hs⟩ := hD u
      exact ⟨s, hs.symm⟩
    · intro hD u
      obtain ⟨s, hs⟩ := vMembership_13 he hspanImpl D hD (LinearMap.mem_range_self _ u)
      exact ⟨s, hs.symm⟩
  haveI : CharZero (IntermediateField.adjoin E S) :=
    charZero_of_injective_algebraMap (algebraMap E (IntermediateField.adjoin E S)).injective
  refine ⟨(algebraicClosure (IntermediateField.adjoin E S) K).restrictScalars E, fun D => ?_, fun f hf => ?_⟩
  · rw [hst]
    constructor
    · intro hD f hf
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at hf
      refine FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 D (S := S) ?_ hf
      rw [hS]
      rintro _ ⟨p, rfl⟩
      exact hD p.1 p.2
    · intro hD s a
      apply hD
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      exact isAlgebraic_algebraMap (⟨e s a, hmem s a⟩ : IntermediateField.adjoin E S)
  · rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    refine FiniteOfAlgebraicIndependentOreTheory.isAlgebraicInProof_4 fun D => ?_
    exact hf (D.restrictScalars E) ((hst _).2 fun s a => D.map_algebraMap ⟨e s a, hmem s a⟩)

theorem intermediateFieldEqTop_50 (C : IntermediateField E K) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    IntermediateField.adjoin (↥C) (Set.range ξ) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ IntermediateField.adjoin E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  have hle : IntermediateField.adjoin E (Set.range ξ) ≤
      (IntermediateField.adjoin (↥C) (Set.range ξ)).restrictScalars E :=
    IntermediateField.adjoin_le_iff.2 fun y hy =>
      (IntermediateField.mem_restrictScalars _).2 (IntermediateField.subset_adjoin _ _ hy)
  exact (IntermediateField.mem_restrictScalars _).1 (hle hx)

theorem submoduleSubmoduleDerivation [CharZero k] (intermediateFieldInProof_132 : CharZeroMvPolynomialCondition_18) (hρ : Homogeneous ρ) (hC : ω.Closed) [IsAlgClosed E]
    (h : ω.AevalCondition o ξ) (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) (C : IntermediateField E K)
    (hN : ∀ D : Derivation E K K, DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0)
    (hCmax : ∀ f, (∀ D : Derivation E K K, DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D → D f = 0) → f ∈ C) :
    SubmoduleSpanCondition_16 (derivationInProof_13 (E := E) ω o ξ) (DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ)) := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨W, hW⟩ : ∃ W : Submodule K (Fin ω.g → K), W = (submoduleDerivation_3 hC h).map (derivationInProof_13 (E := E) ω o ξ) := ⟨_, rfl⟩
  have hmemW : ∀ x, x ∈ W ↔ ∃ D : Derivation E K K, DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D ∧ derivationInProof_13 ω o ξ D = x := by
    intro x
    rw [hW]
    exact Submodule.mem_map
  have hstab : ∀ D : Derivation E K K, DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) D → ∀ x ∈ W, (fun a => D (x a)) ∈ W := by
    intro D hD x hx
    obtain ⟨u, hu, rfl⟩ := (hmemW x).1 hx
    obtain ⟨s, hs⟩ := hD u
    exact (hmemW _).2 ⟨s, derivationIff_4 hC h hD hu hs, hs.symm⟩
  obtain ⟨m, e, σ, he, hδ, hspanImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule W
  have heC : ∀ s a, e s a ∈ C := fun s a =>
    hCmax _ fun D hD => valueEqZero_343 he hδ hspanImpl D (hstab D hD) s a
  have hkill : ∀ (D' : Derivation E C C) (t : Fin m) (j : Fin ω.g), D' ⟨e t j, heC t j⟩ = 0 := by
    intro D' t j
    obtain ⟨Dt, hDt⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (K := K) D'
    obtain ⟨rangeInProof_47, hNormNeNe⟩ : ∃ f : Fin ω.g → C, ∀ a,
        f a = (if a = j then 1 else 0) - ∑ s, if a = σ s then (⟨e s j, heC s j⟩ : C) else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ f : Fin ω.g → C, ∀ a,
        f a = ∑ s, if a = σ s then D' ⟨e s j, heC s j⟩ else 0 := ⟨_, fun _ => rfl⟩
    have hRangeIdentity_26 : ∀ a, D' (rangeInProof_47 a) = -μ a := by
      intro a
      rw [hNormNeNe, hμ, map_sub, map_sum]
      simp only [apply_ite D', D'.map_one_eq_zero, map_zero, ite_self, zero_sub]
    have hLamEqZero : ∀ x ∈ W, ∑ a, algebraMap C K (rangeInProof_47 a) * x a = 0 := by
      intro x hx
      have hxj := congrFun (hspanImpl x hx) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxj
      simp only [hNormNeNe, map_sub, map_sum, apply_ite (algebraMap C K), map_one, map_zero, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, IntermediateField.algebraMap_apply]
      rw [sub_eq_zero, hxj]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    obtain ⟨s0, hs0⟩ : ∃ s0 : K, s0 = ∑ a, algebraMap C K (rangeInProof_47 a) * ω.value a o ξ Dt := ⟨_, rfl⟩
    have key : ∀ v : Derivation C K K, v s0 = ∑ a, μ a • ω.value a o ξ v := by
      intro v
      obtain ⟨submoduleZMod_6, hdescInProof_2⟩ : ∃ submoduleZMod_6 : Derivation E K K, ⇑submoduleZMod_6 = ⇑v := ⟨v.restrictScalars E, rfl⟩
      have hElimInrEqZMod : ∀ f ∈ C, submoduleZMod_6 f = 0 := fun f hf => by
        rw [hdescInProof_2]
        exact v.map_algebraMap ⟨f, hf⟩
      have hNMembership : DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) submoduleZMod_6 := (hN submoduleZMod_6).2 hElimInrEqZMod
      have hbrImpl : DerivationIntegralIdentityCondition (derivationInProof_13 (E := E) ω o ξ) ⁅submoduleZMod_6, Dt⁆ := (hN _).2 fun f hf => by
        rw [Derivation.commutator_apply, hElimInrEqZMod f hf, map_zero, sub_zero]
        have : Dt f = algebraMap C K (D' ⟨f, hf⟩) := hDt ⟨f, hf⟩
        rw [this]
        exact hElimInrEqZMod _ (SetLike.coe_mem _)
      have hw1 := hLamEqZero _ ((hmemW _).2 ⟨submoduleZMod_6, hNMembership, rfl⟩)
      have hw2Impl := hLamEqZero _ ((hmemW _).2 ⟨_, hbrImpl, rfl⟩)
      simp only [derivationEqValue] at hw1 hw2Impl
      have hptImpl : ∀ a, v (algebraMap C K (rangeInProof_47 a) * ω.value a o ξ Dt) =
          Dt (algebraMap C K (rangeInProof_47 a) * ω.value a o ξ submoduleZMod_6) + μ a • ω.value a o ξ submoduleZMod_6 +
            algebraMap C K (rangeInProof_47 a) * ω.value a o ξ ⇑(⁅submoduleZMod_6, Dt⁆ : Derivation E K K) := by
        intro a
        have hc := valueIdentity_38 hC h submoduleZMod_6 Dt a
        have hl : Dt (algebraMap C K (rangeInProof_47 a)) = -algebraMap C K (μ a) := by rw [hDt, hRangeIdentity_26, map_neg]
        rw [hdescInProof_2] at hc ⊢
        rw [Derivation.leibniz, Derivation.leibniz, v.map_algebraMap, hl, ← hc]
        simp only [smul_eq_mul]
        rw [Algebra.smul_def]
        ring
      have hvalImpl : ∀ a, ω.value a o ξ submoduleZMod_6 = ω.value a o ξ v := fun a => by rw [hdescInProof_2]
      rw [hs0, map_sum, Finset.sum_congr rfl fun a _ => hptImpl a, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← map_sum, hw1, hw2Impl, map_zero, zero_add, add_zero]
      exact Finset.sum_congr rfl fun a _ => by rw [hvalImpl]
    haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h0 := intermediateFieldInProof_132 k r ι ρ hρ ω C K o ξ h (intermediateFieldEqTop_50 C hξ) s0 μ key
    obtain ⟨D, hD, hDe⟩ := (hmemW _).1 (he t)
    obtain ⟨v, hvImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (C := C) D (fun f => (hN D).1 hD _ f.2)
    have hv' : ⇑v = ⇑D := funext hvImpl
    have h1 := h0 v
    rw [key, hv'] at h1
    have hsum : ∑ a, μ a • ω.value a o ξ D = algebraMap C K (D' ⟨e t j, heC t j⟩) := by
      have heImpl : ∀ a, ω.value a o ξ D = e t a := fun a => congrFun hDe a
      simp only [heImpl, hμ, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', hδ, Algebra.smul_def]
    rw [hsum] at h1
    exact (algebraMap C K).injective (h1.trans (map_zero _).symm)
  choose e' heImpl using fun s a => algebraMapIdentity_19 (C := C)
    (FiniteOfAlgebraicIndependentOreTheory.isAlgebraicInProof_4 (K := C) fun D' => hkill D' s a)
  have hee : ∀ s, (fun a => algebraMap E K (e' s a)) = e s := fun s => funext fun a => by
    rw [IsScalarTower.algebraMap_apply E C K, heImpl]
    rfl
  refine ⟨m, e', fun t => ⟨?_, fun ht => ?_⟩⟩
  · rintro ⟨D, hD, rfl⟩
    have ht := hspanImpl _ ((hmemW _).2 ⟨D, hD, rfl⟩)
    rw [ht]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hee s⟩)
  · have hle : Submodule.span K (Set.range fun j a => algebraMap E K (e' j a)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      show (fun a => algebraMap E K (e' s a)) ∈ (W : Set (Fin ω.g → K))
      rw [hee s]
      exact he s
    exact (hmemW t).1 (hle ht)

end Main

end CorollariesLogCotangentCondition_3

theorem haveICharZero : CorollariesLogCotangentCondition_3 := by
  intro intermediateFieldInProof_132 k _ _ r ι ρ hρ ω _ hC E K _ _ _ _ _ _ _ o ξ h hξ
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨C, hN, hCmax⟩ := CorollariesLogCotangentCondition_3.finiteDimensionalLeFinrank (E := E) hC h
  exact ⟨CorollariesLogCotangentCondition_3.submoduleSubmoduleDerivation intermediateFieldInProof_132 hρ hC h hξ C hN hCmax, C, hN, hCmax⟩

end Corollaries.LogCotangent
