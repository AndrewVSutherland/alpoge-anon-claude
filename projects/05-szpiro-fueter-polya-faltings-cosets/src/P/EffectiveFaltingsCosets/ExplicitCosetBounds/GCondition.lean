module
public import P.EffectiveFaltingsCosets.ExplicitCosetBounds.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.HomogeneousIdentity
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.LamHaveI2
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial

namespace GCondition_14

theorem zeroLocusRingHom {E K : Type} [Field E] [IsAlgClosed E] [Field K] [Algebra E K] {n : ℕ}
    {ξ : Fin n → K} (hξ : ∃ l, ξ l ∉ Set.range (algebraMap E K)) :
    (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K))).Infinite := by
  classical
  set I := RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K) with hIdef
  have hI : I.IsPrime := RingHom.ker_isPrime _
  intro hfin
  have hradImpl : vanishingIdeal E (zeroLocus E I) = I := by
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical]
  by_cases hptImpl : ∃ x ∈ zeroLocus E I, ∀ p : MvPolynomial (Fin n) E, aeval x p = 0 → aeval ξ p = 0
  · obtain ⟨x, -, hx⟩ := hptImpl
    obtain ⟨l, hl⟩ := hξ
    have h : ξ l = algebraMap E K (x l) := by
      have := hx (X l - C (x l)) (by simp)
      simpa [sub_eq_zero] using this
    exact hl ⟨x l, h.symm⟩
  · push_neg at hptImpl
    choose! p hp0 hpne using hptImpl
    have hq' : ∏ x ∈ hfin.toFinset, p x ∈ vanishingIdeal E (zeroLocus E I) := by
      intro y hy
      rw [map_prod]
      exact Finset.prod_eq_zero (hfin.mem_toFinset.2 hy) (hp0 y hy)
    have hq : ∏ x ∈ hfin.toFinset, p x ∈ I := hradImpl.le hq'
    have hq0Impl : aeval ξ (∏ x ∈ hfin.toFinset, p x) = 0 := RingHom.mem_ker.1 hq
    rw [map_prod] at hq0Impl
    exact Finset.prod_ne_zero_iff.2 (fun x hx => hpne x (hfin.mem_toFinset.1 hx)) hq0Impl

variable (S : UltrafilterTendstoTendstoCharZero)

theorem supportMatrixInfinite {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.Point L) (D : Derivation S.E L L) (hD : S.homogeneousRestrictScalars D δ ≠ 0) : (S.supportMatrix δ).Infinite := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, β, hβ, hMulEqBy_45⟩ := LogForms.Point.existsPointSmul S.homogeneous (δ : S.ω.Point L)
  have hElimGtIdentity : ∀ a, S.homogeneousRestrictScalars D δ a = S.ω.value a o β D := fun a =>
    S.G.evalIdentity_11 S.homogeneous a _ hMulEqBy_45 hβ
  have hnc : ∃ l, β l ∉ Set.range (algebraMap S.E L) := by
    by_contra h
    push_neg at h
    apply hD
    funext a
    rw [hElimGtIdentity a, Pi.zero_apply]
    simp only [LogForms.value]
    refine Finset.sum_eq_zero fun l _ => ?_
    obtain ⟨c, hc⟩ := h l
    rw [← hc, Derivation.map_algebraMap, mul_zero]
  have hZImpl := zeroLocusRingHom (E := S.E) hnc
  set Z := zeroLocus S.E (RingHom.ker (aeval β : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] L)) with spaceInProof_38
  have hmem : ∀ x ∈ Z, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval β q = 0 → aeval x q = 0 :=
    fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
  have hex : ∀ x ∈ Z, ∃ p : S.G.Point S.E, p.SrcCompatAevalIffTgtData x ∧ p ∈ S.supportMatrix δ ∧ x o = 1 := by
    intro x hx
    have hxo : x o = 1 := by
      have := hmem x hx (X o - 1) (by simp [hβ.2.1])
      simpa [sub_eq_zero] using this
    obtain ⟨p, hp⟩ : ∃ p : S.G.Point S.E, p.SrcCompatAevalIffTgtData x :=
      LogForms.Point.existsPoint (ω := S.ω) S.homogeneous (fun i => by
        have := hmem x hx (map (algebraMap S.k S.E) (S.ρ i)) (by
          rw [aeval_map_algebraMap]; exact hβ.2.2 i)
        simpa [aeval_map_algebraMap] using this) ⟨o, hβ.1, by rw [hxo]; exact one_ne_zero⟩
    exact ⟨p, hp, (LogForms.Point.aevalEqZero_5 hMulEqBy_45 hp hβ.2.1 hxo).2 (hmem x hx), hxo⟩
  choose! pt hptImpl using hex
  refine Set.infinite_of_injOn_mapsTo (f := pt) (fun x hx y hy hxy => ?_) (fun x hx => (hptImpl x hx).2.1) hZImpl
  obtain ⟨hpx, -, hxo⟩ := hptImpl x hx
  obtain ⟨hpy, -, hyo⟩ := hptImpl y hy
  rw [hxy] at hpx
  obtain ⟨u, -, hu⟩ := hpx.existsAlgebraMapRange hpy
  have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
  simpa [hu1] using hu.symm

theorem valueIdentity_42 (CountGeneralPositionCondition : CharZeroMvPolynomialCondition_6) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [CharZero K] (P : S.G.Point K) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (hξ : S.ω.AevalCondition o ξ) (homogeneousInProof_2 : P.SrcCompatAevalIffTgtData ξ) (hK : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (C : IntermediateField S.E K) (hDerivationEqZero : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range)
    {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (hlam : ∀ (v : Derivation C K K) i, ∑ a, lam i a • S.ω.value a o ξ v = 0) :
    ∃ (n : ℕ) (δ : S.G.Point K), 0 < n ∧ (∀ (D' : Derivation S.E K K) i, ∑ a, lam i a • S.homogeneousRestrictScalars D' δ a = 0) ∧
      ∀ D : Derivation S.E K K, (∀ f ∈ C, D f = 0) → ∀ a, S.homogeneousRestrictScalars D δ a = n • S.ω.value a o ξ D := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsScalarTower S.k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k S.E K, IsScalarTower.algebraMap_apply S.E C K,
      ← IsScalarTower.algebraMap_apply S.k S.E C]
  have hElimGtIdentity : ∀ (D' : Derivation S.E K K) a, S.homogeneousRestrictScalars D' P a = S.ω.value a o ξ D' := fun D' a =>
    S.G.evalIdentity_11 S.homogeneous a _ homogeneousInProof_2 hξ
  obtain ⟨n, hLam_31, hLam_24, hn, hAlgebraMapIdentity_54, hψ⟩ := CountGeneralPositionCondition S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.closed S.E C K o ξ hξ hK hDerivationEqZero p
    lam hlam
  obtain ⟨ψ, hAlgebraMapEqPolynomial⟩ : ∃ ψ : S.G.Point C, ψ.SrcCompatAevalIffTgtData hLam_24 :=
    LogForms.Point.existsPoint (ω := S.ω) S.homogeneous hAlgebraMapIdentity_54.2.2 ⟨hLam_31, hAlgebraMapIdentity_54.1, by rw [hAlgebraMapIdentity_54.2.1]; exact one_ne_zero⟩
  have hDerivation_11 : ∀ (D' : Derivation S.E K K) a,
      S.homogeneousRestrictScalars D' (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ) a =
        S.ω.value a hLam_31 (fun l => algebraMap C K (hLam_24 l)) D' := fun D' a =>
    S.G.evalIdentity_11 S.homogeneous a _ (S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k C K) hAlgebraMapEqPolynomial)
      (CharZeroMvPolynomialCondition_6.mapOneMapZeroGt (IsScalarTower.toAlgHom S.k C K) hAlgebraMapIdentity_54)
  have hDerivation_8 : ∀ (D' : Derivation S.E K K) a,
      S.homogeneousRestrictScalars D' (n • P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ) a =
        n • S.ω.value a o ξ D' - S.ω.value a hLam_31 (fun l => algebraMap C K (hLam_24 l)) D' := by
    intro D' a
    rw [← hElimGtIdentity, ← hDerivation_11]
    show S.G.natDegreeIdentity S.homogeneous a _ (n • P - _) = _
    rw [map_sub, map_nsmul]
    rfl
  refine ⟨n, n • P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C K) ψ, hn, fun D' i => ?_,
    fun D hD a => ?_⟩
  · rw [Finset.sum_congr rfl fun a _ => by rw [hDerivation_8 D' a, smul_sub, smul_comm (lam i a) n],
      Finset.sum_sub_distrib, ← Finset.smul_sum, sub_eq_zero]
    obtain ⟨maxInProof_6, ofApplyExtIffEq_2, hyCImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsIsTranscendenceBasis_2 (C := C) hK
    obtain ⟨Dc, Dt, v, hDt, hD⟩ := CorollariesLogCotangentCondition_6.derivationEqAlgebraMap_5 hyCImpl D'
    have intermediateFieldAdjoin_53 : ∀ (z : Fin (S.r + 1) → K) o', ∑ a, lam i a • S.ω.value a o' z D' =
        ∑ j, D' (algebraMap C K (ofApplyExtIffEq_2 j)) * ∑ a, lam i a • S.ω.value a o' z (Dt j) +
          ∑ a, lam i a • S.ω.value a o' z v := by
      intro z o'
      have hlinImpl : ∀ a, S.ω.value a o' z D' =
          ∑ j, D' (algebraMap C K (ofApplyExtIffEq_2 j)) * S.ω.value a o' z (Dt j) + S.ω.value a o' z v := by
        intro a
        simp only [LogForms.value]
        rw [Finset.sum_congr rfl fun l _ => congrArg (fun t => aeval z (S.ω.c a o' l) * t) (hD (z l))]
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      simp only [hlinImpl, smul_add, Finset.sum_add_distrib, Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    have incInProof_2 : ∑ a, lam i a • S.ω.value a hLam_31 (fun l => algebraMap C K (hLam_24 l)) v = 0 :=
      Finset.sum_eq_zero fun a _ => by
        simp only [LogForms.value, Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, smul_zero]
    rw [intermediateFieldAdjoin_53, intermediateFieldAdjoin_53, incInProof_2, hlam v i, add_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← CorollariesLogCotangentCondition_6.algebraMapEqLam_2 S.ω lam hLam_31 hLam_24 (Dc j) (Dt j) (hDt j) i, hψ (Dt j) (Dc j) (hDt j) i,
      mul_smul_comm]
  · have finsuppSingle_54 : S.ω.value a hLam_31 (fun l => algebraMap C K (hLam_24 l)) D = 0 := by
      simp only [LogForms.value]
      exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (hD _ (hLam_24 l).2)
    rw [hDerivation_8, finsuppSingle_54, sub_zero]

end GCondition_14

open GCondition_14 ArithmeticCondition_23.PrimeCharPCondition_13 in
theorem gCondition_11 : GCondition_14 := by
  intro CK CountGeneralPositionCondition aevalIdentityEqArithmeticAction S K _ _ _ _ P hP D hD0 hstat
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.k K).injective
  obtain ⟨o, ξ, hξ, homogeneousInProof_2, hK⟩ := hP
  have hElimGtIdentity : ∀ (D' : Derivation S.E K K) a, S.homogeneousRestrictScalars D' P a = S.ω.value a o ξ D' := fun D' a =>
    S.G.evalIdentity_11 S.homogeneous a _ homogeneousInProof_2 hξ
  have hCK := CK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o ξ hξ hK
  dsimp only at hCK
  obtain ⟨⟨m₁, e₁, hcon⟩, C, hMeasurableConditionIdentity, hCmem⟩ := hCK
  have hDIdentity_5 : DerivationIntegralIdentityCondition (fun (D' : Derivation S.E K K) a => S.ω.value a o ξ D') D := by
    have e : (fun (D' : Derivation S.E K K) a => S.ω.value a o ξ D') = fun D' => S.homogeneousRestrictScalars D' P :=
      funext fun D' => funext fun a => (hElimGtIdentity D' a).symm
    rw [e]
    exact hstat
  have hDerivationEqZero : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
    intro f hf
    have hfC : f ∈ C := hCmem f fun D' hD' => by
      obtain ⟨v, hvImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (C := C) D' fun c => (hMeasurableConditionIdentity D').1 hD' c c.2
      rw [← hvImpl]
      exact hf v
    exact ⟨⟨f, hfC⟩, rfl⟩
  obtain ⟨m, p, e, lam, -, hspanImpl, hkerImpl⟩ := S.lamIffSubmodule P
  have hLamIffSubmodule : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, lam i a * t a = 0) ↔ t ∈ Submodule.span S.E (Set.range e) := by
    intro t
    have h := hkerImpl S.E t
    simp only [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul] at h
    exact h
  have hmapImpl : ∀ (mvPolynomialInProof_1020 : Fin S.ω.g → S.E) (t : Fin S.ω.g → S.E), ∑ a, mvPolynomialInProof_1020 a * t a = 0 →
      ∑ a, mvPolynomialInProof_1020 a • algebraMap S.E K (t a) = 0 := fun mvPolynomialInProof_1020 t h => by
    simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
  have hlam : ∀ (v : Derivation C K K) i, ∑ a, lam i a • S.ω.value a o ξ v = 0 := by
    intro v i
    have hvImpl : DerivationIntegralIdentityCondition (fun (D' : Derivation S.E K K) a => S.ω.value a o ξ D') (v.restrictScalars S.E) :=
      (hMeasurableConditionIdentity _).2 fun f hf => v.map_algebraMap (⟨f, hf⟩ : C)
    have hw := (hcon _).1 ⟨_, hvImpl, rfl⟩
    refine lamEqZero_3 (lam i) _ (fun j => hmapImpl _ _ ?_) hw
    obtain ⟨arithmeticInProof_15, -, hDj⟩ := (hcon _).2 (Submodule.subset_span ⟨j, rfl⟩)
    have hAlgebraMapIdentity_116 : ∀ a, S.homogeneousRestrictScalars arithmeticInProof_15 P a = algebraMap S.E K (e₁ j a) := fun a => by
      rw [hElimGtIdentity]
      exact congrFun hDj a
    exact (hLamIffSubmodule _).2 ((hspanImpl (e₁ j)).1 ⟨arithmeticInProof_15, funext hAlgebraMapIdentity_116⟩) i
  obtain ⟨n, δ, hn, hValueIdentityLam, hNormLeD⟩ := valueIdentity_42 S CountGeneralPositionCondition P hξ homogeneousInProof_2 hK C hDerivationEqZero lam hlam
  have tInProof_3 : S.StepSubmoduleSystemCondition P δ := by
    intro mvPolynomialInProof_1020 expInProof_154 D'
    refine lamEqZero_3 mvPolynomialInProof_1020 _ (fun j => hmapImpl _ _ ?_) ((hkerImpl K _).1 (hValueIdentityLam D'))
    exact expInProof_154 (e j) ((hspanImpl (e j)).2 (Submodule.subset_span ⟨j, rfl⟩))
  have hNeInProof : S.homogeneousRestrictScalars D δ ≠ 0 := by
    intro h0
    apply hD0
    have hw0 : ∀ a, S.ω.value a o ξ D = 0 := fun a => by
      have h := congrFun h0 a
      rw [hNormLeD D ((hMeasurableConditionIdentity D).1 hDIdentity_5) a, Pi.zero_apply] at h
      exact (smul_eq_zero.1 h).resolve_left hn.ne'
    have hValueNeZero_17 := S.spanning K o ξ hξ (D.restrictScalars S.k) hw0
    refine Derivation.ext fun f => ?_
    have hf : f ∈ IntermediateField.adjoin S.E (Set.range ξ) := hK ▸ IntermediateField.mem_top
    exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 D (S := Set.range ξ)
      (by rintro _ ⟨l, rfl⟩; exact hValueNeZero_17 l)
      (isAlgebraic_algebraMap (⟨f, hf⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  have hinf := supportMatrixInfinite S δ D hNeInProof
  obtain ⟨c₀, hc₀⟩ := hinf.nonempty
  have hsub := aevalIdentityEqArithmeticAction S K K P δ ⟨o, ξ, hξ, homogeneousInProof_2, hK⟩ tInProof_3
  haveI : Infinite (S.supportMatrix δ) := hinf.to_subtype
  exact Infinite.of_injective (fun c : S.supportMatrix δ => (⟨c - c₀, hsub c c.2 c₀ hc₀⟩ : S.addSubgroupPoint P))
    fun c c' h => Subtype.ext (sub_left_injective (congrArg Subtype.val h))

end Corollaries.LogCotangent
