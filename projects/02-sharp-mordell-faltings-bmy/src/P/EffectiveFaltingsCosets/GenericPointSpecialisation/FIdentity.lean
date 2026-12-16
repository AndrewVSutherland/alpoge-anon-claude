module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SubmoduleDerivation

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_14
open MvPolynomial CorollariesLogCotangentCondition_3

variable (S : UltrafilterTendstoTendstoCharZero) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem fEqG_44 {P : S.G.Point K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (homogeneousInProof_2 : P.SrcCompatAevalIffTgtData ξ)
    (applyNonneg_2 : ξ o = 1) (hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) {f g : K →ₐ[S.E] K}
    (hfg : S.G.map S.homogeneous (f.restrictScalars S.k) P = S.G.map S.homogeneous (g.restrictScalars S.k) P) :
    f = g := by
  have h1 := S.G.pointGtHIdentityGt S.homogeneous (f.restrictScalars S.k) homogeneousInProof_2
  have h2 := S.G.pointGtHIdentityGt S.homogeneous (g.restrictScalars S.k) homogeneousInProof_2
  rw [hfg] at h1
  obtain ⟨u, -, tendstoAtTop_26⟩ := h2.existsAlgebraMapRange h1
  have hu1 : u = 1 := by simpa [applyNonneg_2] using (congrFun tendstoAtTop_26 o).symm
  have hcoord : (fun i => f (ξ i)) = fun i => g (ξ i) := by
    funext i
    simpa [hu1] using congrFun tendstoAtTop_26 i
  ext z
  have hmem : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  obtain ⟨a, b, rfl⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ z).1 hmem
  have hq : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, f (aeval ξ q) = g (aeval ξ q) := fun q => by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval, hcoord]
  rw [map_div₀, map_div₀, hq a, hq b]

private theorem algebraicNumbersEqConj (τ : K ≃ₐ[S.E] K) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (τ t) = τ (D t) := by
  refine ⟨Derivation.mk' (τ.toLinearMap.comp (D.toLinearMap.comp τ.symm.toLinearMap)) fun a b => ?_, fun t => ?_⟩
  · show τ (D (τ.symm (a * b))) = a • τ (D (τ.symm b)) + b • τ (D (τ.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  · show τ (D (τ.symm (τ t))) = τ (D t)
    rw [AlgEquiv.symm_apply_apply]

private theorem valueIdentity_18 {P : S.G.Point K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.AevalCondition o ξ)
    (homogeneousInProof_2 : P.SrcCompatAevalIffTgtData ξ) {b : S.G.Point S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b)
    (D D' : Derivation S.E K K) (hD : ∀ t, D' (τ t) = τ (D t)) (a : Fin S.ω.g) :
    S.ω.value a o ξ D' = τ (S.ω.value a o ξ D) := by
  have h1 := S.G.algebraMapIdentity_11 S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) (fun t => hD t) P
  have h2 := congrFun (S.constEqZero_4 D' b) a
  change S.G.natDegreeIdentity S.homogeneous a (D'.restrictScalars S.k) (S.const K b) = 0 at h2
  have e1 := S.G.evalIdentity_11 S.homogeneous a (D'.restrictScalars S.k) homogeneousInProof_2 h
  have e2 := S.G.evalIdentity_11 S.homogeneous a (D.restrictScalars S.k) homogeneousInProof_2 h
  rw [hτ, map_add, h2, add_zero, e1, e2] at h1
  exact h1

theorem fIdentity_22 {P : S.G.Point K}
    (hP : S.GeneratesInProof P) {S₀ : AddSubgroup (S.G.Point S.E)} (hCardIdentity_4 : S₀ ≤ S.addSubgroupPoint P) (hdivImpl : NumberFieldCondition S₀)
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.AevalCondition o ξ) (homogeneousInProof_2 : P.SrcCompatAevalIffTgtData ξ) (C : IntermediateField S.E K)
    (hN : ∀ D : Derivation S.E K K,
      DerivationIntegralIdentityCondition (fun (D : Derivation S.E K K) a => S.ω.value a o ξ D) D ↔ ∀ f ∈ C, D f = 0)
    {s : S.G.Point S.E} (hs : s ∈ S₀) (τ : K →ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s) (f : K) (hf : f ∈ C) : τ f = f := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := UltrafilterTendstoTendstoCharZero.GeneratesInProof.intermediateFieldEqTop S hP homogeneousInProof_2 h.2.1
  obtain ⟨T, hT⟩ := UltrafilterTendstoTendstoCharZero.GeneratesInProof.homogeneousEqConst S hP
  obtain ⟨m, e', σ, hHsp, hHomogeneous_22, hHomogeneous_25⟩ :=
    FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule (LinearMap.range (derivationInProof_13 (E := S.E) S.ω o ξ))
  have hOfAddIdentity : ∀ (b : S.addSubgroupPoint P) s' a, T (.ofAdd b) (e' s' a) = e' s' a := by
    intro b s' a
    set signType_3 := T (.ofAdd b)
    have hV : ∀ v ∈ LinearMap.range (derivationInProof_13 (E := S.E) S.ω o ξ),
        (fun a => signType_3 (v a)) ∈ LinearMap.range (derivationInProof_13 (E := S.E) S.ω o ξ) := by
      rintro _ ⟨D, rfl⟩
      obtain ⟨D', hD'⟩ := algebraicNumbersEqConj S signType_3 D
      exact ⟨D', funext fun a => valueIdentity_18 S h homogeneousInProof_2 signType_3 (hT b) D D' hD' a⟩
    have h1 := hHomogeneous_25 _ (hV _ (hHsp s'))
    have h3 : ∀ t, signType_3 (e' s' (σ t)) = if s' = t then 1 else 0 := fun t => by
      rw [hHomogeneous_22]
      split_ifs <;> simp
    have h4 : (∑ t, signType_3 (e' s' (σ t)) • e' t) = e' s' := by
      simp only [h3, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (congrFun h1 a).trans (congrFun h4 a)
  have hstat : ∀ D : Derivation S.E K K, (∀ s' a, D (e' s' a) = 0) →
      DerivationIntegralIdentityCondition (fun (D : Derivation S.E K K) a => S.ω.value a o ξ D) D := by
    intro D hD u
    have hu := hHomogeneous_25 _ (LinearMap.mem_range_self (derivationInProof_13 (E := S.E) S.ω o ξ) u)
    have hValuationEqOne : (fun a => D (derivationInProof_13 S.ω o ξ u a)) = ∑ t, D (derivationInProof_13 S.ω o ξ u (σ t)) • e' t := by
      funext a
      conv_lhs => rw [hu]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Derivation.leibniz, hD, mul_zero,
        smul_zero, zero_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    obtain ⟨s₁, hs₁⟩ := (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hHsp t) :
      ∑ t, D (derivationInProof_13 S.ω o ξ u (σ t)) • e' t ∈ LinearMap.range (derivationInProof_13 (E := S.E) S.ω o ξ))
    exact ⟨s₁, hValuationEqOne.trans hs₁.symm⟩
  set τ' : Multiplicative S₀ →* (K ≃ₐ[S.E] K) :=
    T.comp (AddMonoidHom.toMultiplicative (AddSubgroup.inclusion hCardIdentity_4)) with hτ'
  set L := IntermediateField.fixedField τ'.range
  have hL : ∀ (y : L) (b : Multiplicative S₀), τ' b y = y := fun y b => by
    have hy := y.2
    rw [IntermediateField.mem_fixedField_iff] at hy
    exact hy _ ⟨b, rfl⟩
  have hAevalIdentity_19 : ∀ s' a, e' s' a ∈ L := fun s' a => by
    rw [IntermediateField.mem_fixedField_iff]
    rintro g ⟨b, rfl⟩
    exact hOfAddIdentity (AddSubgroup.inclusion hCardIdentity_4 (Multiplicative.toAdd b)) s' a
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap S.E L).injective
  have halg : IsAlgebraic L f := by
    refine FiniteOfAlgebraicIndependentOreTheory.isAlgebraicInProof_4 fun D => ?_
    have hst := hstat (D.restrictScalars S.E) fun s' a => D.map_algebraMap ⟨e' s' a, hAevalIdentity_19 s' a⟩
    exact (hN _).1 hst f hf
  have oneLeExpExp : ∀ b : Multiplicative S₀, τ' b • f ∈ (minpoly L f).rootSet K := by
    intro b
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero halg.isIntegral, ?_⟩
    let mvPolynomialInProof_1027 : K →ₐ[L] K := { ((τ' b : K ≃ₐ[S.E] K) : K →+* K) with commutes' := fun y => hL y b }
    have h1 := Polynomial.aeval_algHom_apply mvPolynomialInProof_1027 f (minpoly L f)
    rw [minpoly.aeval, map_zero] at h1
    exact h1
  have hfin : (Set.range fun b : Multiplicative S₀ => τ' b • f).Finite :=
    (Polynomial.rootSet_finite (minpoly L f) K).subset (Set.range_subset_iff.2 oneLeExpExp)
  set b₀ : S.addSubgroupPoint P := AddSubgroup.inclusion hCardIdentity_4 ⟨s, hs⟩
  have tendstoAtTop_25 : τ = (T (.ofAdd b₀) : K →ₐ[S.E] K) := fEqG_44 S homogeneousInProof_2 h.2.1 hξ (by rw [hτ, hT b₀]; rfl)
  have h0 := hdivImpl.withZeroMulIntIdentity τ' hfin (.ofAdd ⟨s, hs⟩)
  rw [tendstoAtTop_25]
  exact h0

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_14
