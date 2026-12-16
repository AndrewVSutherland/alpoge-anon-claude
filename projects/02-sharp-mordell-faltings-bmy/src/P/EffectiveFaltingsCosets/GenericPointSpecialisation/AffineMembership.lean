module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_8
open MvPolynomial

private theorem aevalIdentity_197 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem aevalEqAlgebraMap_2 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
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

private theorem aevalEqZero_120 {k E L : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L]
    {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} {P : ω.Point L}
    {x : Fin (r + 1) → L} (h : P.SrcCompatAevalIffTgtData x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e)
    (h0 : aeval x q = 0) : aeval P.1.rep q = 0 := by
  obtain ⟨u, -, hx⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange h (LogForms.Point.repInProof P)
  rw [hx, aevalEqAlgebraMap_2 hq, h0, mul_zero]

variable (S : UltrafilterTendstoTendstoCharZero) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

theorem affineMembership {P : S.G.Point K}
    (hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ S.supportMatrix P, S.arithmeticActionImpl τ p ∈ S.supportMatrix P)
    {K₀ : Type} [Field K₀] [Algebra S.k K₀] (ι : K₀ →ₐ[S.k] K) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K₀}
    (hξ : S.ω.AevalCondition o ξ) (hadj : IntermediateField.adjoin S.k (Set.range ξ) = ⊤)
    (hP : P.SrcCompatAevalIffTgtData fun l => ι (ξ l)) {c : K₀} (hc : IsAlgebraic S.k c) : c ∈ Set.range (algebraMap S.k K₀) := by
  classical
  have hc' : c ∈ IntermediateField.adjoin S.k (Set.range ξ) := hadj ▸ IntermediateField.mem_top
  obtain ⟨r₁, hr₁, s₁, hs₁, hcs⟩ := IntermediateField.mem_adjoin_iff_div.1 hc'
  rw [Algebra.adjoin_range_eq_range_aeval] at hr₁ hs₁
  obtain ⟨a, ha⟩ := hr₁
  obtain ⟨b, hb⟩ := hs₁
  replace ha : aeval ξ a = r₁ := ha
  replace hb : aeval ξ b = s₁ := hb
  by_cases hs0 : s₁ = 0
  · exact ⟨0, by rw [map_zero, hcs, hs0, div_zero]⟩
  obtain ⟨a', hHaAevalIdentity, hHroots_2⟩ := aevalIdentity_35 a o (max a.totalDegree b.totalDegree) (le_max_left _ _)
  obtain ⟨b', hHbHstep, hAevalIdentityMax⟩ := aevalIdentity_35 b o (max a.totalDegree b.totalDegree) (le_max_right _ _)
  set N := max a.totalDegree b.totalDegree
  have hCoreIdentity_2 : aeval ξ a' = r₁ := by rw [hHroots_2 K₀ ξ hξ.2.1, ha]
  have hValueNeZero_22 : aeval ξ b' = s₁ := by rw [hAevalIdentityMax K₀ ξ hξ.2.1, hb]
  have hint : IsIntegral S.E (ι c) := (hc.isIntegral.map ι).tower_top
  obtain ⟨β, hβ⟩ : ∃ β : S.E, algebraMap S.E K β = ι c := by
    have h := IsAlgClosed.degree_eq_one_of_irreducible S.E (minpoly.irreducible hint)
    have hq : (minpoly S.E (ι c)).leadingCoeff = 1 := minpoly.monic hint
    have hx : Polynomial.aeval (ι c) (minpoly S.E (ι c)) = 0 := minpoly.aeval _ _
    rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul, Polynomial.aeval_add,
      Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hx
    exact ⟨-(minpoly S.E (ι c)).coeff 0, by rw [map_neg]; exact hx.symm⟩
  let q : MvPolynomial (Fin (S.r + 1)) S.E :=
    MvPolynomial.map (algebraMap S.k S.E) a' - C β * MvPolynomial.map (algebraMap S.k S.E) b'
  have coeffInProof_59 : q.IsHomogeneous N := by
    have := (isHomogeneous_C (Fin (S.r + 1)) β).mul (hHbHstep.map (algebraMap S.k S.E))
    rw [zero_add] at this
    exact (hHaAevalIdentity.map _).sub this
  have evalDerivative_2 : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
      (x : Fin (S.r + 1) → L), aeval x q = aeval x a' - algebraMap S.E L β * aeval x b' := by
    intro L _ _ _ _ x
    simp only [q, map_sub, map_mul, aeval_C, MvPolynomial.aeval_map_algebraMap]
  have hqPImpl : aeval P.1.rep q = 0 := by
    refine aevalEqZero_120 hP coeffInProof_59 ?_
    rw [evalDerivative_2, aevalIdentity_197, aevalIdentity_197, hCoreIdentity_2, hValueNeZero_22, hβ, hcs, ← map_mul,
      div_mul_cancel₀ _ hs0, sub_self]
  have hloc : ∀ p ∈ S.supportMatrix P, ∀ x, p.SrcCompatAevalIffTgtData x → aeval x (MvPolynomial.map (algebraMap S.k S.E) a') =
      β * aeval x (MvPolynomial.map (algebraMap S.k S.E) b') := by
    intro p hp x hx
    have h1 : aeval p.1.rep q = 0 := hp q N coeffInProof_59 hqPImpl
    obtain ⟨u, hu, hxu⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange hx (LogForms.Point.repInProof p)
    rw [hxu, aevalEqAlgebraMap_2 coeffInProof_59, mul_eq_zero, or_iff_right (pow_ne_zero _ hu), evalDerivative_2] at h1
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap]
    simpa [sub_eq_zero] using h1
  obtain ⟨p, hplImpl, hpb⟩ : ∃ p ∈ S.supportMatrix P, aeval p.1.rep b' ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 := (S.supportMatrixIffSpecialises P P).2 (fun _ _ _ h => h) (MvPolynomial.map (algebraMap S.k S.E) b') N
      (hHbHstep.map _) fun p hp => by rw [MvPolynomial.aeval_map_algebraMap]; exact hcon p hp
    rw [MvPolynomial.aeval_map_algebraMap] at h1
    obtain ⟨u, hu, hxu⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange hP (LogForms.Point.repInProof P)
    rw [hxu, aevalEqAlgebraMap_2 hHbHstep, mul_eq_zero, or_iff_right (pow_ne_zero _ hu), aevalIdentity_197,
      hValueNeZero_22, map_eq_zero_iff ι ι.toRingHom.injective] at h1
    exact hs0 h1
  have hfix : ∀ τ : S.E ≃ₐ[S.k] S.E, τ β = β := by
    intro τ
    have h1 := hloc p hplImpl _ (LogForms.Point.repInProof p)
    have h2 := hloc _ (hstab τ.symm p hplImpl) _
      (LogForms.GroupLaw.pointGtHIdentityGt S.G S.homogeneous (τ.symm : S.E →ₐ[S.k] S.E) (LogForms.Point.repInProof p))
    rw [MvPolynomial.aeval_map_algebraMap, MvPolynomial.aeval_map_algebraMap] at h1 h2
    rw [aevalIdentity_197, aevalIdentity_197] at h2
    have h3 : aeval p.1.rep a' = τ β * aeval p.1.rep b' := by
      have h5 := congrArg τ h2
      rwa [map_mul, show ∀ z, τ ((τ.symm : S.E →ₐ[S.k] S.E) z) = z from fun z => τ.apply_symm_apply z,
        show ∀ z, τ ((τ.symm : S.E →ₐ[S.k] S.E) z) = z from fun z => τ.apply_symm_apply z] at h5
    have h4 : (τ β - β) * aeval p.1.rep b' = 0 := by rw [sub_mul, ← h3, ← h1, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hpb)
  haveI : IsGalois S.k S.E := { }
  have hIntermediateFieldEqBy_2 : β ∈ (⊥ : IntermediateField S.k S.E) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
    exact fun τ _ => hfix τ
  obtain ⟨β₀, hβ₀⟩ := IntermediateField.mem_bot.1 hIntermediateFieldEqBy_2
  refine ⟨β₀, ι.toRingHom.injective ?_⟩
  change ι (algebraMap S.k K₀ β₀) = ι c
  rw [AlgHom.commutes, ← hβ, ← hβ₀, ← IsScalarTower.algebraMap_apply]

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_8
