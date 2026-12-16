module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialIsHomogeneousCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.Restrict

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_3
open MvPolynomial

variable (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  (K : IntermediateField S.E Ω)

private theorem polynomialIdentity_6 {ξ : Fin (S.r + 1) → Ω} (hKMembership_5 : ∀ l, ξ l ∈ K) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (fun l => (⟨ξ l, hKMembership_5 l⟩ : K)) p : K) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    rfl
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, IntermediateField.coe_mul, hp]

private theorem mvPolynomialIdentity_18 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) (x : Fin (S.r + 1) → K) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    g (aeval x p) = aeval (fun l => g (x l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply S.k S.E K, g.commutes,
      ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, hp]

private theorem mapOneMapZeroGt {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → K} (hx : S.ω.AevalCondition o x) :
    S.ω.AevalCondition o fun l => g (x l) :=
  ⟨hx.1, show g (x o) = 1 by rw [hx.2.1, map_one], fun i => by rw [← mvPolynomialIdentity_18 S K g x, hx.2.2 i, map_zero]⟩

private def natDegreeIdentity {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → K) (i : Fin p) :
    KaehlerDifferential S.E K :=
  ∑ a, ∑ l, (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) • KaehlerDifferential.D S.E K (x l)

private theorem lamEqAlgebraMap {N : Type} [AddCommGroup N] [Module K N] (L : KaehlerDifferential S.E K →ₗ[K] N)
    {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → K) (i : Fin p) :
    L (natDegreeIdentity S K lam o x i) = ∑ a, ∑ l, (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) •
      L (KaehlerDifferential.D S.E K (x l)) := by
  simp only [natDegreeIdentity, map_sum, map_smul]

private theorem lamEqAlgebraMap_3 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → K} (hx : S.ω.AevalCondition o x) {Q : S.G.Point M}
    (hQ : Q.SrcCompatAevalIffTgtData fun l => g (x l)) (D : Derivation S.E M M) {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (i : Fin p) :
    ∑ a, lam i a • S.homogeneousRestrictScalars D Q a =
      ∑ a, ∑ l, g (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) * D (g (x l)) := by
  simp only [GCondition_5.CastLEProdNonnegTheory.valueIdentity_15 S hQ (mapOneMapZeroGt S K g hx) D, LogForms.value,
    Algebra.smul_def, Finset.mul_sum, map_mul, AlgHom.commutes, mvPolynomialIdentity_18 S K g, mul_assoc]

theorem unfoldIdeal (S : UltrafilterTendstoTendstoCharZero) {Ω Ω' : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field Ω'] [Algebra S.k Ω'] [Algebra S.E Ω'] [IsScalarTower S.k S.E Ω']
    (K : IntermediateField S.E Ω) (f : K →ₐ[S.E] Ω') {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (hP : P.SrcCompatAevalIffTgtData ξ) (ho : S.ω.AevalCondition o ξ) (hKMembership_5 : ∀ l, ξ l ∈ K) {p : ℕ}
    (lam : Fin p → Fin S.ω.g → S.E) (z : K)
    (hkill : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ a, lam i a • S.homogeneousRestrictScalars D P a = 0) → D z = 0)
    {P' : S.G.Point Ω'} (hP' : P'.SrcCompatAevalIffTgtData fun l => f ⟨ξ l, hKMembership_5 l⟩) (D : Derivation S.E Ω' Ω')
    (hD : ∀ i, ∑ a, lam i a • S.homogeneousRestrictScalars D P' a = 0) : D (f z) = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  set x : Fin (S.r + 1) → K := fun l => ⟨ξ l, hKMembership_5 l⟩
  have hxc : S.ω.AevalCondition o x :=
    ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.ext ((polynomialIdentity_6 S K hKMembership_5 (S.ρ i)).trans (ho.2.2 i))⟩
  have hmem : KaehlerDifferential.D S.E K z ∈ Submodule.span K (Set.range (natDegreeIdentity S K lam o x)) := by
    by_contra hz
    obtain ⟨ℓ, hCoeffIdentityIdentity_2, hℓ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
    have hLamIdentity_68 : ∀ i, ℓ (natDegreeIdentity S K lam o x i) = 0 := fun i => by
      have h := Submodule.mem_map_of_mem (f := ℓ) (Submodule.subset_span ⟨i, rfl⟩ :
        natDegreeIdentity S K lam o x i ∈ Submodule.span K (Set.range (natDegreeIdentity S K lam o x)))
      rwa [hℓ, Submodule.mem_bot] at h
    obtain ⟨rangeNatDegree_2, hDx⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapDistinct (E := S.E) (C := K) (K := Ω)
      ((Algebra.linearMap K Ω).compDer (ℓ.compDer (KaehlerDifferential.D S.E K)))
    have hvImpl : ∀ y : K, rangeNatDegree_2 (y : Ω) = algebraMap K Ω (ℓ (KaehlerDifferential.D S.E K y)) := fun y => hDx y
    apply hCoeffIdentityIdentity_2
    apply (algebraMap K Ω).injective
    rw [map_zero, ← hvImpl]
    refine hkill rangeNatDegree_2 fun i => ?_
    rw [lamEqAlgebraMap_3 S K K.val hxc hP rangeNatDegree_2 lam i, ← map_zero (algebraMap K Ω), ← hLamIdentity_68 i, lamEqAlgebraMap]
    simp only [map_sum, map_mul, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by rw [← hvImpl]; rfl
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  let _ : Algebra K Ω' := f.toRingHom.toAlgebra
  have : IsScalarTower S.E K Ω' := IsScalarTower.of_algebraMap_eq fun e => (f.commutes e).symm
  have hL : ∀ y : K, (D.compAlgebraMap K).liftKaehlerDifferential (KaehlerDifferential.D S.E K y) = D (f y) :=
    fun y => (D.compAlgebraMap K).liftKaehlerDifferential_comp_D y
  rw [← hL, ← hc, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, lamEqAlgebraMap]
  have h := lamEqAlgebraMap_3 S K f hxc hP' D lam i
  rw [hD i] at h
  simp only [hL]
  exact (congrArg (c i • ·) h.symm).trans (smul_zero _)

end Corollaries.LogCotangent.GPointConditionCondition_3
