module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_2
open MvPolynomial

variable (S : UltrafilterTendstoTendstoCharZero)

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

theorem aevalIff_14 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {P : S.G.Point L} {x}
    (h : P.SrcCompatAevalIffTgtData x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange h (LogForms.Point.repInProof P)
  rw [hx, aevalEqAlgebraMap_2 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem pointMembership {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (P : S.G.Point K) {A : Set (S.G.Point S.E)} (hA : S.MvPolynomialIsHomogeneousCondition_8 A P) :
    ∃ 𝒰 : Ultrafilter (S.G.Point S.E), A ∈ 𝒰 ∧ ∀ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ),
      q.IsHomogeneous e → aeval P.1.rep q ≠ 0 → {p : S.G.Point S.E | aeval p.1.rep q ≠ 0} ∈ 𝒰 := by
  let F : Filter (S.G.Point S.E) :=
    { sets := {B | ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧ aeval P.1.rep q ≠ 0 ∧
        A ∩ {p | aeval p.1.rep q ≠ 0} ⊆ B}
      univ_sets := ⟨1, 0, isHomogeneous_one _ _, by simp, Set.subset_univ _⟩
      sets_of_superset := fun ⟨q, e, hq, hP, hB⟩ hBC => ⟨q, e, hq, hP, hB.trans hBC⟩
      inter_sets := fun ⟨q, e, hq, hP, hB⟩ ⟨q', e', hq', hP', hB'⟩ =>
        ⟨q * q', e + e', hq.mul hq', by rw [map_mul]; exact mul_ne_zero hP hP', fun p ⟨hCoeffMemComap, hp⟩ => by
          simp only [Set.mem_setOf_eq, map_mul, ne_eq, mul_eq_zero, not_or] at hp
          exact ⟨hB ⟨hCoeffMemComap, hp.1⟩, hB' ⟨hCoeffMemComap, hp.2⟩⟩⟩ }
  have hF : F.NeBot := by
    refine ⟨fun hbot => ?_⟩
    obtain ⟨q, e, hq, hP, hB⟩ : (∅ : Set (S.G.Point S.E)) ∈ F := hbot ▸ Filter.mem_bot
    refine hP (hA q e hq fun p hp => ?_)
    by_contra h
    exact hB ⟨hp, h⟩
  refine ⟨Ultrafilter.of F, Ultrafilter.of_le F ⟨1, 0, isHomogeneous_one _ _, by simp, Set.inter_subset_left⟩,
    fun q e hq hP => Ultrafilter.of_le F ⟨q, e, hq, hP, Set.inter_subset_right⟩⟩

theorem aevalIffFilter {I : Type} (𝒰 : Ultrafilter I) {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] [IsScalarTower S.k S.E L] (g : (I → S.E) →ₐ[S.E] L)
    (hg : ∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0) (γ : (I → S.G.Point S.E) →+ S.G.Point L)
    (hγ : ∀ (t : I → S.G.Point S.E) (x : I → Fin (S.r + 1) → S.E), (∀ᶠ i in (𝒰 : Filter I), (t i).SrcCompatAevalIffTgtData (x i)) →
      (γ t).SrcCompatAevalIffTgtData fun l => g fun i => x i l)
    (t : I → S.G.Point S.E) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval (γ t).1.rep q = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), aeval (t i).1.rep q = 0 := by
  let X : Fin (S.r + 1) → I → S.E := fun l i => (t i).1.rep l
  have hX : (γ t).SrcCompatAevalIffTgtData fun l => g (X l) :=
    hγ t (fun i => (t i).1.rep) (Filter.Eventually.of_forall fun i => LogForms.Point.repInProof _)
  have logHeightLeFinrank : ∀ i, aeval X q i = aeval (t i).1.rep q := fun i => by
    rw [show aeval X q i = Pi.evalAlgHom S.E (fun _ : I => S.E) i (aeval X q) from rfl, ← AlgHom.comp_apply,
      comp_aeval]
    rfl
  rw [aevalIff_14 S hX hq, ← comp_aeval, AlgHom.comp_apply, hg]
  simp only [logHeightLeFinrank]

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_2
