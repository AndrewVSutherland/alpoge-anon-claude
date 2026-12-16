module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.ArithmeticAction
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero.MatroidECompAlgebraMapApplyTheory
open NumberField MvPolynomial
variable (S : UltrafilterTendstoTendstoCharZero) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem mapOneMapZeroGt {L₁ L₂ : Type} [Field L₁] [Field L₂] [Algebra S.k L₁] [Algebra S.k L₂]
    (f : L₁ →ₐ[S.k] L₂) {o x} (ho : S.ω.AevalCondition o x) : S.ω.AevalCondition o fun l => f (x l) :=
  ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun i => by rw [← MvPolynomial.comp_aeval_apply, ho.2.2 i, map_zero]⟩

private theorem aevalIdentity_111 (D : Derivation S.E K K) {P : S.G.Point K} {o x} (hx : P.SrcCompatAevalIffTgtData x)
    (ho : S.ω.AevalCondition o x) (a : Fin S.ω.g) : S.homogeneousRestrictScalars D P a = ∑ l, aeval x (S.ω.c a o l) * D (x l) := by
  rw [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, LogForms.GroupLaw.evalIdentity_11 S.G S.homogeneous a _ hx ho]
  rfl

private def derivationInProof_113 (P : S.G.Point K) : Derivation S.E K K →ₗ[K] (Fin S.ω.g → K) where
  toFun D := S.homogeneousRestrictScalars D P
  map_add' D D' := by
    funext a
    have h := P.chartInProof_2 S.homogeneous
    simp only [Pi.add_apply, aevalIdentity_111 S _ h.2 h.1, Derivation.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c D := by
    funext a
    have h := P.chartInProof_2 S.homogeneous
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, aevalIdentity_111 S _ h.2 h.1, Derivation.smul_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

private theorem derivationIdentity_87 (P : S.G.Point K) (D : Derivation S.E K K) :
    derivationInProof_113 S P D = S.homogeneousRestrictScalars D P := rfl

theorem constEqZero_4 (D : Derivation S.E K K) (c : S.G.Point S.E) : S.homogeneousRestrictScalars D (S.const K c) = 0 := by
  obtain ⟨o, x, ho, hx⟩ := LogForms.Point.existsPointSmul S.homogeneous c
  have hx' := LogForms.GroupLaw.pointGtHIdentityGt S.G S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) hx
  funext a
  rw [show S.const K c = S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) c from rfl,
    aevalIdentity_111 S D (LogForms.GroupLaw.pointGtHIdentityGt S.G S.homogeneous _ hx) (mapOneMapZeroGt S _ ho)]
  simp

private theorem existsDerivation_27 (f : K →ₐ[S.E] L) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E L L, ∀ t, D' (f t) = f (D t) := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  letI : Algebra K L := f.toRingHom.toAlgebra
  haveI : IsScalarTower S.E K L := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  obtain ⟨D', hD'⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapDistinct (C := K) (K := L) ((Algebra.linearMap K L).compDer D)
  exact ⟨D', fun t => hD' t⟩

private theorem homogeneousIdentity_4 (f : K →ₐ[S.E] L) (D : Derivation S.E K K) (D' : Derivation S.E L L)
    (h : ∀ t, D' (f t) = f (D t)) (P : S.G.Point K) (a : Fin S.ω.g) :
    S.homogeneousRestrictScalars D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) a = f (S.homogeneousRestrictScalars D P a) :=
  LogForms.GroupLaw.algebraMapIdentity_11 S.G S.homogeneous (f.restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) h P

theorem derivationIffSubmodule (f : K →ₐ[S.E] L) {n : Type} [Finite n] (P : n → S.G.Point K) (v : n → Fin S.ω.g → L) :
    (∃ D : Derivation S.E L L, ∀ i, S.homogeneousRestrictScalars D (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) = v i) ↔
      v ∈ Submodule.span L (Set.range fun (D : Derivation S.E K K) i a => f (S.homogeneousRestrictScalars D (P i) a)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  choose o x ho hx using fun i => LogForms.Point.existsPointSmul S.homogeneous (P i)
  have hAevalIdentity_115 : ∀ (D' : Derivation S.E L L) i a,
      S.homogeneousRestrictScalars D' (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) a =
        ∑ l, f (aeval (x i) (S.ω.c a (o i) l)) * D' (f (x i l)) := by
    intro D' i a
    rw [aevalIdentity_111 S D' (LogForms.GroupLaw.pointGtHIdentityGt S.G S.homogeneous _ (hx i))
      (mapOneMapZeroGt S (f.restrictScalars S.k) (ho i))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← MvPolynomial.comp_aeval_apply]
    rfl
  have hElimGtIdentity : ∀ (D : Derivation S.E K K) i a,
      f (S.homogeneousRestrictScalars D (P i) a) = ∑ l, f (aeval (x i) (S.ω.c a (o i) l)) * f (D (x i l)) := by
    intro D i a
    rw [aevalIdentity_111 S D (hx i) (ho i), map_sum]
    simp only [map_mul]
  constructor
  · rintro ⟨D', hD'⟩
    obtain rfl : v = fun i => S.homogeneousRestrictScalars D' (S.G.map S.homogeneous (f.restrictScalars S.k) (P i)) :=
      funext fun i => (hD' i).symm
    haveI : FaithfulSMul S.E K := (faithfulSMul_iff_algebraMap_injective S.E K).2 (algebraMap S.E K).injective
    letI : Algebra K L := f.toRingHom.toAlgebra
    haveI : IsScalarTower S.E K L := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
    set ξ : n × Fin (S.r + 1) → K := fun q => x q.1 q.2 with hξ
    obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid S.E K).exists_isBasis (Set.range ξ)
      (by rw [AlgebraicIndependent.matroid_e]; exact Set.subset_univ _)
    obtain ⟨hind, hBt, halg⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hB
    haveI : Fintype B := ((Set.finite_range ξ).subset hBt).fintype
    choose IsIntegralIsIntegralAlgebraMap hDb using fun b : B => FiniteOfAlgebraicIndependentOreTheory.existsDerivation_2 (C := K) (K := K) hind
      (fun b' : B => if b' = b then (1 : K) else 0)
    have hkeyImpl : ∀ i l, D' (f (x i l)) = ∑ b : B, D' (f b) * f (IsIntegralIsIntegralAlgebraMap b (x i l)) := by
      let Δ : Derivation S.E K L :=
        D'.compAlgebraMap K - ∑ b : B, D' (f b) • (Algebra.linearMap K L).compDer (IsIntegralIsIntegralAlgebraMap b)
      intro i l
      have h0 : Δ (x i l) = 0 := by
        refine FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 Δ (S := B) (fun s hs => ?_)
          ((IntermediateField.isAlgebraic_adjoin_iff).2 (halg _ ⟨(i, l), rfl⟩))
        have hs' : ∀ b : B, IsIntegralIsIntegralAlgebraMap b s = if (⟨s, hs⟩ : B) = b then 1 else 0 := fun b => hDb b ⟨s, hs⟩
        simp [Δ, Derivation.compAlgebraMap_apply, hs', RingHom.algebraMap_toAlgebra]
      simpa [Δ, Derivation.compAlgebraMap_apply, sub_eq_zero, RingHom.algebraMap_toAlgebra] using h0
    have hsum : (fun i => S.homogeneousRestrictScalars D' (S.G.map S.homogeneous (f.restrictScalars S.k) (P i))) =
        ∑ b : B, D' (f b) • fun i a => f (S.homogeneousRestrictScalars (IsIntegralIsIntegralAlgebraMap b) (P i) a) := by
      funext i a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hAevalIdentity_115, hElimGtIdentity, hkeyImpl, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hsum]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨IsIntegralIsIntegralAlgebraMap b, rfl⟩)
  · intro hvImpl
    induction hvImpl using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨D, rfl⟩ := hw
      obtain ⟨D', hD'⟩ := existsDerivation_27 S f D
      exact ⟨D', fun i => funext fun a => homogeneousIdentity_4 S f D D' hD' (P i) a⟩
    | zero =>
      refine ⟨0, fun i => funext fun a => ?_⟩
      simp [hAevalIdentity_115]
    | add w w' _ _ hw hw' =>
      obtain ⟨D₁, h₁⟩ := hw
      obtain ⟨D₂, h₂⟩ := hw'
      refine ⟨D₁ + D₂, fun i => funext fun a => ?_⟩
      rw [Pi.add_apply, Pi.add_apply, ← h₁, ← h₂]
      simp only [hAevalIdentity_115, Pi.add_apply, Derivation.add_apply, mul_add, Finset.sum_add_distrib]
    | smul c w _ hw =>
      obtain ⟨D₁, h₁⟩ := hw
      refine ⟨c • D₁, fun i => funext fun a => ?_⟩
      rw [Pi.smul_apply, Pi.smul_apply, ← h₁]
      simp only [hAevalIdentity_115, Pi.smul_apply, smul_eq_mul, Derivation.smul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring

theorem derivationIff (f : K →ₐ[S.E] L) (P : S.G.Point K) (v : Fin S.ω.g → S.E) :
    (∃ D : Derivation S.E L L, S.homogeneousRestrictScalars D (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
      fun a => algebraMap S.E L (v a)) ↔ ∃ D : Derivation S.E K K, S.homogeneousRestrictScalars D P = fun a => algebraMap S.E K (v a) := by
  classical
  constructor
  · rintro ⟨D', hD'⟩
    have hmem := (derivationIffSubmodule S f (n := Unit) (fun _ => P) (fun _ a => algebraMap S.E L (v a))).1
      ⟨D', fun _ => hD'⟩
    obtain ⟨m, e, σ, he, -, hspImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule (LinearMap.range (derivationInProof_113 S P))
    have hidImpl : ∀ z ∈ Submodule.span L (Set.range fun (D : Derivation S.E K K) (_ : Unit) a => f (S.homogeneousRestrictScalars D P a)),
        z () = ∑ s, z () (σ s) • fun a => f (e s a) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨D, rfl⟩ := hz
        funext a
        have ha := congrFun (hspImpl _ (LinearMap.mem_range_self (derivationInProof_113 S P) D)) a
        simp only [derivationIdentity_87, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha ⊢
        rw [ha, map_sum]
        simp only [map_mul]
      | zero => simp
      | add z z' _ _ hz hz' =>
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) hz hz'
      | smul c z _ hz =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
        exact congrArg (c • ·) hz
    obtain ⟨D, hD⟩ : (∑ s, algebraMap S.E K (v (σ s)) • e s) ∈ LinearMap.range (derivationInProof_113 S P) :=
      Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (he s)
    refine ⟨D, ?_⟩
    rw [← derivationIdentity_87, hD]
    funext a
    refine f.toRingHom.injective ?_
    have ha := congrFun (hidImpl _ hmem) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at ha
    change f _ = f _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, AlgHom.commutes]
    exact ha.symm
  · rintro ⟨D, hD⟩
    obtain ⟨D', hD'⟩ := existsDerivation_27 S f D
    refine ⟨D', funext fun a => ?_⟩
    rw [homogeneousIdentity_4 S f D D' hD' P a, hD]
    exact f.commutes (v a)

theorem lamIffSubmodule (P : S.G.Point K) : ∃ (m p : ℕ) (e : Fin m → Fin S.ω.g → S.E)
    (lam : Fin p → Fin S.ω.g → S.E), LinearIndependent S.E e ∧
      (∀ v, (∃ D, S.homogeneousRestrictScalars D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e)) ∧
      ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
        v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)) := by
  classical
  let N : Submodule S.E (Fin S.ω.g → S.E) :=
    { carrier := {v | ∃ D, S.homogeneousRestrictScalars D P = fun a => algebraMap S.E K (v a)}
      add_mem' := by
        rintro v w ⟨D, hD⟩ ⟨D', hD'⟩
        refine ⟨D + D', ?_⟩
        rw [← derivationIdentity_87, map_add, derivationIdentity_87, derivationIdentity_87, hD, hD']
        funext a
        simp
      zero_mem' := ⟨0, by
        rw [← derivationIdentity_87, map_zero]
        funext a
        simp⟩
      smul_mem' := by
        rintro c v ⟨D, hD⟩
        refine ⟨algebraMap S.E K c • D, ?_⟩
        rw [← derivationIdentity_87, map_smul, derivationIdentity_87, hD]
        funext a
        simp }
  obtain ⟨m, e, σ, he, hδ, hspImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule N
  let lam : Fin S.ω.g → Fin S.ω.g → S.E := fun i a =>
    (if a = i then 1 else 0) - ∑ s, e s i * if a = σ s then 1 else 0
  have hframe : ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)) := by
    intro M _ _ v
    have hlam : ∀ i, ∑ a, lam i a • v a = v i - ∑ s, e s i • v (σ s) := by
      intro i
      simp only [lam, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hlam, sub_eq_zero]
    constructor
    · intro h
      have hvImpl : v = ∑ s, v (σ s) • fun a => algebraMap S.E M (e s a) := by
        funext a
        rw [h a]
        simp [Finset.sum_apply, Algebra.smul_def, mul_comm]
      rw [hvImpl]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    · intro hvImpl
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 hvImpl
      have hc : ∀ s', (∑ s, c s • fun a => algebraMap S.E M (e s a)) (σ s') = c s' := by
        intro s'
        simp [Finset.sum_apply, hδ]
      intro a
      simp only [hc]
      simp [Finset.sum_apply, Algebra.smul_def, mul_comm]
  refine ⟨m, S.ω.g, e, lam, ?_, fun v => ?_, hframe⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc s
    have := congrFun hc (σ s)
    simpa [Finset.sum_apply, hδ] using this
  · change v ∈ N ↔ _
    constructor
    · intro hvImpl
      rw [hspImpl v hvImpl]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    · intro hvImpl
      exact (Submodule.span_le.2 (by rintro _ ⟨s, rfl⟩; exact he s)) hvImpl

end Corollaries.LogCotangent.UltrafilterTendstoTendstoCharZero.MatroidECompAlgebraMapApplyTheory
