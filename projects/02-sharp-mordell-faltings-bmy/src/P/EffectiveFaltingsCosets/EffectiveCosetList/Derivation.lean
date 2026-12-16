module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.GPointConditionCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule
public import P.EffectiveFaltingsCosets.GaloisActionOnPoints.ConjHomogeneous

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem finset_sum_derivation_apply {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} (t : Finset ι)
    (f : ι → Derivation R A A) (x : A) : (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

private theorem lamEqAlgebraMap_6 {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {g p : ℕ}
    (lam : Fin p → Fin g → E) (z : Fin g → Ω) (hz : ∀ i, ∑ b, lam i b • z b = 0) :
    ∃ f : Fin g → Fin g → E, (∀ b i, ∑ b', lam i b' * f b b' = 0) ∧
      z = ∑ b, z b • fun b' => algebraMap E Ω (f b b') := by
  classical
  obtain ⟨m, e, σ, he, -, hrep⟩ := FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule (Submodule.span E (Set.range lam))
  have hlam : ∀ i b, lam i b = ∑ s, lam i (σ s) * e s b := fun i b => by
    have h := congrFun (hrep _ (Submodule.subset_span ⟨i, rfl⟩)) b
    simpa [Finset.sum_apply, smul_eq_mul] using h
  have hValueEqZero_24 : ∀ s, ∑ b, e s b • z b = 0 := by
    have key : ∀ v ∈ Submodule.span E (Set.range lam), ∑ b, v b • z b = 0 := by
      intro v hvImpl
      induction hvImpl using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hz i
      | zero => simp
      | add x y _ _ hx hy => simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hx, hy, add_zero]
      | smul c x _ hx => simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, hx, smul_zero]
    exact fun s => key _ (he s)
  refine ⟨fun b b' => (if b' = b then 1 else 0) - ∑ s, if b' = σ s then e s b else 0, fun b i => ?_, ?_⟩
  · simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun b' s => if b' = σ s then lam i b' * e s b else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← hlam i b, sub_self]
  · funext b'
    have h0 : ∀ s, ∑ b, (if b' = σ s then z b * algebraMap E Ω (e s b) else 0) = 0 := fun s => by
      by_cases h : b' = σ s
      · simp only [h, if_true]
        rw [← hValueEqZero_24 s]
        exact Finset.sum_congr rfl fun b _ => by rw [Algebra.smul_def, mul_comm]
      · simp [h]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum, apply_ite (algebraMap E Ω), map_one,
      map_zero, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun b s => z b * if b' = σ s then algebraMap E Ω (e s b) else 0)]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_eq_zero fun s _ => h0 s, sub_zero]

theorem derivationInProof_30 (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {g : ℕ} {θ : S.k} {P : S.G.Point Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.CharZeroPointLamGData g θ P o ξ C) {N : ℕ} (hN : 0 < N)
    (n : Fin N → ℕ) (o' : Fin N → Fin (S.r + 1)) (y : Fin N → Fin (S.r + 1) → C) (hn : ∀ j, 0 < n j)
    (hy : ∀ j (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C),
      (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
        ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.value b (o' j) (y j) D') = n j • ∑ b, Γ.lam i b • S.homogeneousRestrictScalars D P b) :
    let w : Derivation S.E C C → Fin Γ.p → C := fun D i =>
      (n ⟨0, hN⟩ : C)⁻¹ * ∑ b, Γ.lam i b • S.ω.value b (o' ⟨0, hN⟩) (y ⟨0, hN⟩) D
    (∀ j (D : Derivation S.E C C) i, ∑ b, Γ.lam i b • S.ω.value b (o' j) (y j) D = n j • w D i) ∧
      (∀ D, DerivationIntegralIdentityCondition w D → D = 0) ∧ ∀ D : Derivation S.E C C, (∀ j l, D (y j l) = 0) → D = 0 := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  intro w
  have fIdentity : ∀ D' : Derivation S.E C C, ∃ D : Derivation S.E Ω Ω,
      ∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f) := fun D' => FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 D'
  have hwv : ∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C),
      (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
        ∀ i, algebraMap C Ω (w D' i) = ∑ b, Γ.lam i b • S.homogeneousRestrictScalars D P b := by
    intro D D' hD i
    have hn0Impl : ((n ⟨0, hN⟩ : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (hn _).ne'
    simp only [w]
    rw [map_mul, hy _ D D' hD i, map_inv₀, map_natCast, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn0Impl, one_mul]
  have subringLeCard : ∀ j (D : Derivation S.E C C) i,
      ∑ b, Γ.lam i b • S.ω.value b (o' j) (y j) D = n j • w D i := by
    intro j D' i
    obtain ⟨D, hD⟩ := fIdentity D'
    apply (algebraMap C Ω).injective
    rw [hy j D D' hD i, map_nsmul, hwv D D' hD i]
  have lieSubalgebraLeCard : ∀ D', DerivationIntegralIdentityCondition w D' → D' = 0 := by
    intro D' hst
    obtain ⟨D, hD⟩ := fIdentity D'
    have hConstEqHomogeneous : AlgebraicIndependent ℚ fun i => algebraMap C Ω (Γ.u i) :=
      Γ.basis.1.comp Sum.inl Sum.inl_injective
    have hContDiffAtIdentity_4 : AlgebraicIndependent S.E Γ.u :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom S.E C Ω) (hConstEqHomogeneous.extendScalars S.E)
    choose subringIdentityIdentity_14 squarefreeInProof_10 using fun i =>
      FiniteOfAlgebraicIndependentOreTheory.existsDerivation_2 (K := C) hContDiffAtIdentity_4 fun j => if i = j then (1 : C) else 0
    choose matrixInProof_7 hEx using fun i => fIdentity (subringIdentityIdentity_14 i)
    choose s hs using fun i => hst (subringIdentityIdentity_14 i)
    choose EsImpl submoduleSpanInProof_53 using fun i => fIdentity (s i)
    let lv : Fin Γ.p → Derivation S.E Ω Ω →ₗ[Ω] Ω := fun i' =>
      (∑ b, Γ.lam i' b • (LinearMap.proj b : (Fin S.ω.g → Ω) →ₗ[Ω] Ω)) ∘ₗ CorollariesLogCotangentCondition_2.derivationInProof_40 S P
    have hlv : ∀ i' X, lv i' X = ∑ b, Γ.lam i' b • S.homogeneousRestrictScalars X P b := fun i' X => by
      simp [lv, CorollariesLogCotangentCondition_2.derivationInProof_40, LinearMap.sum_apply]
    have hdecompImpl : ∀ (D1 : Derivation S.E Ω Ω) i',
        lv i' D1 = ∑ i, D1 (algebraMap C Ω (Γ.u i)) * algebraMap C Ω (w (subringIdentityIdentity_14 i) i') := by
      intro D1 i'
      have hX : ∀ j, (D1 - ∑ i, D1 (algebraMap C Ω (Γ.u i)) • matrixInProof_7 i) (algebraMap C Ω (Γ.u j)) = 0 := by
        intro j
        rw [Derivation.sub_apply, finset_sum_derivation_apply]
        simp only [Derivation.smul_apply, hEx, squarefreeInProof_10, smul_eq_mul, apply_ite (algebraMap C Ω), map_one, map_zero,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
      have hk := (Γ.kernel _).1 hX i'
      rw [← hlv, map_sub, map_sum, sub_eq_zero] at hk
      rw [hk]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, hlv, hwv _ _ (hEx i)]
    have hDerivationEqBy_3 : DerivationIntegralIdentityCondition (fun X : Derivation S.E Ω Ω => S.homogeneousRestrictScalars X P) D := by
      intro D1
      let D2 : Derivation S.E Ω Ω :=
        ∑ i, (D (D1 (algebraMap C Ω (Γ.u i))) • matrixInProof_7 i + D1 (algebraMap C Ω (Γ.u i)) • EsImpl i)
      have hz : ∀ i', ∑ b, Γ.lam i' b • (fun b => D (S.homogeneousRestrictScalars D1 P b) - S.homogeneousRestrictScalars D2 P b) b = 0 := by
        intro i'
        have hAlgebraMapIdentity_172 : ∀ i, lv i' (EsImpl i) = D (algebraMap C Ω (w (subringIdentityIdentity_14 i) i')) := fun i => by
          rw [hlv, ← hwv _ _ (submoduleSpanInProof_53 i), hD]
          exact congrArg _ (congrFun (hs i) i').symm
        have hMatrixEqAlgebraMap_4 : ∀ i, lv i' (matrixInProof_7 i) = algebraMap C Ω (w (subringIdentityIdentity_14 i) i') := fun i => by rw [hlv, hwv _ _ (hEx i)]
        have h1 : ∑ b, Γ.lam i' b • D (S.homogeneousRestrictScalars D1 P b) = D (lv i' D1) := by
          rw [hlv, map_sum]
          exact Finset.sum_congr rfl fun b _ => (D.map_smul _ _).symm
        simp only [smul_sub, Finset.sum_sub_distrib, h1, ← hlv]
        rw [hdecompImpl D1 i', sub_eq_zero, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add, map_smul, map_smul, hMatrixEqAlgebraMap_4, hAlgebraMapIdentity_172, Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      obtain ⟨f, hf, hzf⟩ := lamEqAlgebraMap_6 Γ.lam _ hz
      choose V hV using fun b => (Γ.constant (f b)).1 (hf b)
      refine ⟨D2 + ∑ b, (D (S.homogeneousRestrictScalars D1 P b) - S.homogeneousRestrictScalars D2 P b) • V b, ?_⟩
      have hsum : S.homogeneousRestrictScalars (∑ b, (D (S.homogeneousRestrictScalars D1 P b) - S.homogeneousRestrictScalars D2 P b) • V b) P =
          ∑ b, (D (S.homogeneousRestrictScalars D1 P b) - S.homogeneousRestrictScalars D2 P b) • S.homogeneousRestrictScalars (V b) P := by
        change CorollariesLogCotangentCondition_2.derivationInProof_40 S P _ = _
        rw [map_sum]
        simp only [map_smul]
        rfl
      show (fun a => D (S.homogeneousRestrictScalars D1 P a)) = S.homogeneousRestrictScalars (D2 + _) P
      rw [CorollariesLogCotangentCondition_2.addIdentity_102, hsum]
      simp only [hV]
      rw [← hzf]
      funext b
      simp
    have hValuationEqOne := (Γ.stationary D).1 hDerivationEqBy_3
    refine Derivation.ext fun f => ?_
    apply (algebraMap C Ω).injective
    rw [← hD f, Derivation.zero_apply, map_zero]
    have halg := (Γ.closure (algebraMap C Ω f)).1 ⟨f, rfl⟩
    exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (D.restrictScalars ℚ)
      (fun x hx => by obtain ⟨i, rfl⟩ := hx; exact hValuationEqOne i) halg
  refine ⟨subringLeCard, lieSubalgebraLeCard, fun D' hkill => lieSubalgebraLeCard D' fun D1 => ⟨⁅D', D1⁆, ?_⟩⟩
  funext i
  simp only [w]
  rw [Derivation.leibniz, Derivation.leibniz_inv, Derivation.map_natCast, smul_zero, smul_zero, add_zero, smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Derivation.map_smul]
  congr 1
  simp only [LogForms.value, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : D' (aeval (y ⟨0, hN⟩) (S.ω.c b (o' ⟨0, hN⟩) l)) = 0 := by
    have h := FiniteOfAlgebraicIndependentOreTheory.mvPolynomialIdentity_18 (D'.restrictScalars S.k) (y ⟨0, hN⟩) (S.ω.c b (o' ⟨0, hN⟩) l)
    simp only [Derivation.restrictScalars_apply, hkill, smul_zero, Finset.sum_const_zero] at h
    exact h
  rw [Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul, Derivation.commutator_apply, hkill, map_zero,
    sub_zero]

end Corollaries.LogCotangent.GPointConditionCondition_2
