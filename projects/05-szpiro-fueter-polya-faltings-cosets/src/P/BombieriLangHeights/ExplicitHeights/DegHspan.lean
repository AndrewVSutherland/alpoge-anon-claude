import P.BombieriLangHeights.ExplicitHeights.ComputableLiftArithmeticCondition
import P.BombieriLangHeights.AmpleCotangent.FiniteIUnionSubset

noncomputable section
namespace Arithmetic.ExplicitHeights
open MvPolynomial AmpleCotangent

variable {F : Type} [Field F] {r : ℕ}

private theorem tangentInProof_5 {ι κ : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) F}
    {ρ' : κ → MvPolynomial (Fin (r + 1)) F} (h : ∀ i, ρ i ∈ Ideal.span (Set.range ρ'))
    {L : Type} [Field L] [Algebra F L] {x y : Fin (r + 1) → L} (hT : Tangent ρ' x y) :
    Tangent ρ x y := by
  refine ⟨hT.1, fun i => ?_⟩
  let I : Ideal (MvPolynomial (Fin (r + 1)) F) :=
    { carrier := {p | aeval x p = 0 ∧ ∑ l, y l * aeval x (pderiv l p) = 0}
      add_mem' := by
        rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
        refine ⟨by simp [hp, hq], ?_⟩
        simp only [map_add, mul_add, Finset.sum_add_distrib, hp', hq', add_zero]
      zero_mem' := by simp
      smul_mem' := by
        rintro a p ⟨hp, hp'⟩
        refine ⟨by simp [hp], ?_⟩
        have hl : ∀ l, y l * aeval x (pderiv l (a * p)) =
            aeval x a * (y l * aeval x (pderiv l p)) := by
          intro l
          simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, zero_mul, add_zero]
          ring
        simp only [smul_eq_mul, Finset.sum_congr rfl fun l _ => hl l, ← Finset.mul_sum, hp',
          mul_zero] }
  have hle : Ideal.span (Set.range ρ') ≤ I := Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hT.2 j)
  exact hle (h i)

theorem degHspan_4 : UnivCondition_8 := by
  intro c A B C hA F _ _ r ι ρ deg g e hρ _ s hs
  obtain ⟨t, ht, hspanImpl⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range ρ)).1
    (IsNoetherian.noetherian (Ideal.span (Set.range ρ)))
  have hidx : ∀ p : t, ∃ i, ρ i = p := fun p => ht p.2
  choose idx hidx using hidx
  set ρ' : t → MvPolynomial (Fin (r + 1)) F := fun p => ρ (idx p)
  have hmem : ∀ i, ρ i ∈ Ideal.span (Set.range ρ') := by
    intro i
    have hi : ρ i ∈ Submodule.span (MvPolynomial (Fin (r + 1)) F) (Set.range ρ) :=
      Submodule.subset_span ⟨i, rfl⟩
    rw [hspanImpl] at hi
    have hsub : (t : Set (MvPolynomial (Fin (r + 1)) F)) ⊆ Set.range ρ' := fun p hp =>
      ⟨⟨p, hp⟩, hidx ⟨p, hp⟩⟩
    exact Ideal.span_mono hsub hi
  let s' : MvPolynomialPosHomogeneousTrueData ρ' :=
    { m := s.m, M := s.M, N := s.N, σ := s.σ, pos := s.pos, homogeneous := s.homogeneous
      glue := fun L _ _ x y hT => s.glue L x y (tangentInProof_5 hmem hT)
      polyInProof_2 := fun L _ _ x y hT => s.polyInProof_2 L x y (tangentInProof_5 hmem hT) }
  have hs' : s'.TangentAevalCondition g := fun L _ _ x y hT hg hσ => hs L x y (tangentInProof_5 hmem hT) hg hσ
  set n := Fintype.card t + (r + 1) + ∑ p : t, deg (idx p) + (2 * s.m + s.M)
  have hdegImpl : ∀ p : t, ∃ δ ≤ n, (ρ' p).IsHomogeneous δ := fun p =>
    ⟨deg (idx p), by
      have := Finset.single_le_sum (f := fun q : t => deg (idx q)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ p)
      omega, hρ _⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ z : Fin (r + 1) → F, (∀ p, aeval z (ρ' p) = 0) → aeval z g ≠ 0 →
      Height.logHeight z ≤ K :=
    ⟨_, fun z hz hgzImpl => hA n r F t ρ' g s' hs' (by omega) (by omega) hdegImpl
      (by simp only [s']; omega) F z (Set.mem_univ _) hz hgzImpl⟩
  refine (finiteIUnionSubset F r K).subset fun P ⟨hP, boundedDegree_141⟩ => hK P.rep (fun p => ?_) ?_
  · simpa [ρ', coe_aeval_eq_eval] using hP (idx p)
  · simpa [coe_aeval_eq_eval] using boundedDegree_141

end Arithmetic.ExplicitHeights
