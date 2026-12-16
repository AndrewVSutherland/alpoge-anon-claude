module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.CorollariesLogCotangentCondition2
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SupportMatrixEqPoint
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.AffineMembership
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.FMemAdjoin
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.LinearIndependentIdentity
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.AdjoinMembership

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace CorollariesLogCotangentCondition_8

theorem aevalIdentity_27 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem aevalEqAlgebraMap_2 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

variable (S : UltrafilterTendstoTendstoCharZero)

theorem algebraicClosureIsAlgClosed_3 (hC : AddSubgroupPointCondition) (extraInProof : PointGeneratesCondition) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (hgen : S.ω.IntermediateFieldAdjoinCondition_4 o ξ) :
    Nonempty (S.ω.DerivDerivationVolumeMinorData o ξ) := by
  classical
  obtain ⟨hinImpl, hadj, hallImpl⟩ := hgen
  let Ω := AlgebraicClosure K
  let j : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := j.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let K₁ : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range fun l => algebraMap K Ω (ξ l))
  have hmem : ∀ t : K, algebraMap K Ω t ∈ K₁ := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.k (Set.range ξ) := hadj ▸ IntermediateField.mem_top
    have h1 : algebraMap K Ω t ∈ (IntermediateField.adjoin S.k (Set.range ξ)).map
        (IsScalarTower.toAlgHom S.k K Ω) := ⟨t, ht, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    have hle : IntermediateField.adjoin S.k (⇑(IsScalarTower.toAlgHom S.k K Ω) '' Set.range ξ) ≤
        K₁.restrictScalars S.k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩
    exact hle h1
  let ι : K →ₐ[S.k] K₁ :=
    { toFun := fun t => ⟨algebraMap K Ω t, hmem t⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      commutes' := fun c => Subtype.ext (by
        change algebraMap K Ω (algebraMap S.k K c) = algebraMap S.k Ω c
        rw [← IsScalarTower.algebraMap_apply]) }
  have hValueEqZero_25 : S.ω.AevalCondition o fun l => ι (ξ l) :=
    ⟨hinImpl.1, show ι (ξ o) = 1 by rw [hinImpl.2.1, map_one], fun i => by rw [aevalIdentity_27, hinImpl.2.2 i, map_zero]⟩
  obtain ⟨P, hP⟩ : ∃ P : S.G.Point K₁, P.SrcCompatAevalIffTgtData fun l => ι (ξ l) :=
    LogForms.Point.existsPoint S.homogeneous hValueEqZero_25.2.2 ⟨o, hinImpl.1, by rw [hValueEqZero_25.2.1]; exact one_ne_zero⟩
  have hPowIdentity_114 : S.GeneratesInProof P := by
    refine ⟨o, _, hValueEqZero_25, hP, ?_⟩
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have hk : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (m : ℕ), q.IsHomogeneous m → aeval P.1.rep q = 0 →
      ∀ p : S.G.Point S.E, aeval p.1.rep q = 0 := by
    intro q m hq h0 p
    obtain ⟨u, hu, hx⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange hP (LogForms.Point.repInProof P)
    rw [hx, aevalEqAlgebraMap_2 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu), aevalIdentity_27,
      map_eq_zero_iff ι ι.toRingHom.injective] at h0
    exact hallImpl S.E p q m hq h0
  obtain ⟨H, hH, schemeInProof_20⟩ := supportMatrixEqPoint S hC hk
  have hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ S.supportMatrix P, S.arithmeticActionImpl τ p ∈ S.supportMatrix P := by
    rw [hH]
    exact schemeInProof_20
  have halg : ∀ c : K, IsAlgebraic S.k c → c ∈ Set.range (algebraMap S.k K) :=
    fun c hc => affineMembership S hstab ι hinImpl hadj hP hc
  have tInProof_3 : S.StepSubmoduleSystemCondition P P := by
    refine extraInProof S K₁ K₁ P P hPowIdentity_114 fun q e hq h0 => ?_
    refine (S.supportMatrixIffSpecialises P P).2 (fun _ _ _ h => h) q e hq fun p hp => h0 p ?_
    rw [SetLike.mem_coe, S.supportMatrixIff]
    intro p' hp'
    rw [hH] at hp hp' ⊢
    exact H.add_mem hp' hp
  obtain ⟨n, D, e, he, hvalImpl, fIdentity⟩ := linearIndependentIdentity_5 S tInProof_3 ι hinImpl hadj hP halg
  refine ⟨⟨hinImpl, hadj, n, D, e, he, hvalImpl, ?_⟩⟩
  intro b hb i l
  by_cases hValueNeZero_22 : ξ b = 0
  · rw [hValueNeZero_22, div_zero, map_zero]
    exact Subalgebra.zero_mem _
  obtain ⟨D', hD'⟩ := fIdentity i
  have hElimGtIdentity : S.homogeneousRestrictScalars D' P = fun a => algebraMap S.E K₁ (algebraMap S.k S.E (e i a)) := by
    funext a
    have h1 := congrArg ι (hvalImpl i a)
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply S.k S.E K₁] at h1
    rw [← h1]
    change S.G.natDegreeIdentity S.homogeneous a (D'.restrictScalars S.k) P = _
    rw [LogForms.GroupLaw.evalIdentity_11 S.G S.homogeneous a _ hP hValueEqZero_25]
    simp only [LogForms.value, map_sum, map_mul, aevalIdentity_27, Derivation.coe_restrictScalars, hD']
  have hMapNeZeroIffDistinct : ι (ξ b) ≠ 0 := (map_ne_zero ι).2 hValueNeZero_22
  have hreg := adjoinMembership_17 S hPowIdentity_114 H hH D' _ hElimGtIdentity hP hb hMapNeZeroIffDistinct l
  simp only [← map_div₀, hD'] at hreg
  exact fMemAdjoin_4 ι halg (fun j => ξ j / ξ b) hreg

end CorollariesLogCotangentCondition_8

theorem homogeneousSpanning_4 : CorollariesLogCotangentCondition_8 := by
  intro hC extraInProof k _ _ r ι ρ hρ ω G hspImpl hclImpl K _ _ o ξ hgen
  exact CorollariesLogCotangentCondition_8.algebraicClosureIsAlgClosed_3
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := hspImpl, closed := hclImpl,
      E := AlgebraicClosure k } hC extraInProof hgen

end Corollaries.LogCotangent
