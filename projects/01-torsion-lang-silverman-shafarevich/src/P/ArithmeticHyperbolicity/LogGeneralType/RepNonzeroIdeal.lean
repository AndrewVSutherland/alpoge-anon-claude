import P.ArithmeticHyperbolicity.LogGeneralType.ArithmeticHyperbolicCondition
import P.ArithmeticHyperbolicity.LogGeneralType.SubsetFiniteEmpty

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic

namespace RepNonzeroFgTopTheory

theorem intermediateFieldInProof_41 (k F : Type) [Field k] [CharZero k] [Field F] [CharZero F]
    [Algebra k F] [FiniteDimensional k F] (hk : (⊤ : IntermediateField ℚ k).FG) :
    (⊤ : IntermediateField ℚ F).FG := by
  rw [IntermediateField.fg_top_iff] at hk ⊢
  exact Algebra.EssFiniteType.comp ℚ k F

theorem MvPolynomialReflMoveIntegerCases.mono {N : ℕ} {S T : Set (Space N)} (hST : S ⊆ T) {L : ℝ} {p q : Space N}
    (h : Chain S L p q) : Chain T L p q := by
  induction h with
  | refl p c hc => exact Chain.refl p c hc
  | step L p X a c hX hBallMembership_5 ha hc _ ih =>
    exact Chain.step L p X a c hX (fun z hz => hST (hBallMembership_5 z hz)) ha hc ih

end RepNonzeroFgTopTheory

open RenameIdRepNonzeroTheory RepNonzeroFgTopTheory

theorem subsetFiniteEmpty : ArithmeticHyperbolicCondition_48 := by
  intro hAlgebraMapIdentity_8 hC hHG k _ _ _ N G hk hCoeffEqBy hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, htrImpl, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [renameEqG] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have hGNotMemIdeal : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := hCoeffEqBy g hg
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact hQP hx g hg
  have intermediateFieldInProof_132 : NoEntireCurve {y : Space (V.M + 1) | V.IsPointInProof y} := by
    intro f hf hfVImpl
    refine hG f hf fun z => ⟨(hfVImpl z).1, fun g hg => ?_⟩
    have h := (hfVImpl z).2 _ (hGNotMemIdeal g hg)
    rwa [aeval_map_algebraMap] at h
  have hGT := hHG F V n hn htrImpl intermediateFieldInProof_132
  have hF : (⊤ : IntermediateField ℚ F).FG := intermediateFieldInProof_41 k F hk
  obtain ⟨G', e, hIsHomogeneousIdentity, hRepNonzero_2, hfin⟩ := hAlgebraMapIdentity_8 F V n hn hF hGT
  have hfin' := hfin F (IntermediateField.fg_top F F)
  have hzeroImpl : {x ∈ Q | aeval x.rep G' = 0}.Infinite := by
    intro hfz
    refine (hQ G' e hIsHomogeneousIdentity).2.2 ((hfz.union hfin').subset fun x hx => ?_)
    by_cases h : aeval x.rep G' = 0
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨isPoint_2 V x.rep_nonzero fun g e' hg hgV => ?_, h⟩
      exact (key g e' hg).2 hgV x hx
  exact hRepNonzero_2 ((key G' e hIsHomogeneousIdentity).1 ((hQ G' e hIsHomogeneousIdentity).2.1 hzeroImpl))

theorem subsetFiniteEmpty_2 : ArithmeticHyperbolicCondition_52 := by
  intro hAlgebraMapIdentity_8 hC seqInProof k _ _ _ N G H hk hCoeffEqBy hG F _ _ _
  rcases N with _ | M
  · refine Set.Finite.subset Set.finite_empty fun x _ => ?_
    exact x.rep_nonzero (Subsingleton.elim _ _)
  by_contra hinf
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨V, hM, n, Q, hn, htrImpl, hQP, hQ⟩ := hC F M _ hinf
  subst hM
  have key : ∀ (g : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), g.IsHomogeneous e →
      ((∀ x ∈ Q, aeval x.rep g = 0) ↔ g ∈ V.ideal) := by
    intro g e hg
    have h := (hQ g e hg).1
    rwa [renameEqG] at h
  let φ : F →ₐ[k] ℂ := IsAlgClosed.lift
  let _ : Algebra F ℂ := φ.toRingHom.toAlgebra
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun a => (φ.commutes a).symm
  have hGNotMemIdeal : ∀ g ∈ G, map (algebraMap k F) g ∈ V.ideal := by
    intro g hg
    obtain ⟨e, he⟩ := hCoeffEqBy g (Or.inl hg)
    refine (key _ e (he.map _)).1 fun x hx => ?_
    rw [aeval_map_algebraMap]
    exact (hQP hx).1 g hg
  obtain ⟨x₀, hx₀⟩ := (hQ 0 0 (isHomogeneous_zero _ _ _)).2.2.nonempty
  obtain ⟨h, hH, hRepNonzero⟩ := (hQP hx₀).2
  obtain ⟨e, he⟩ := hCoeffEqBy h (Or.inr hH)
  have hDistLeMul : map (algebraMap k F) h ∉ V.ideal := fun hm => hRepNonzero (by
    rw [← aeval_map_algebraMap F]
    exact (key _ e (he.map _)).2 hm x₀ hx₀)
  have hsub : {y : Space (V.M + 1) | V.IsPointInProof y} ⊆ {y | y ≠ 0 ∧ ∀ g ∈ G, aeval y g = 0} := by
    intro y hy
    refine ⟨hy.1, fun g hg => ?_⟩
    have h := hy.2 _ (hGNotMemIdeal g hg)
    rwa [aeval_map_algebraMap] at h
  have hmodImpl : HyperbolicModulo {y : Space (V.M + 1) | V.IsPointInProof y}
      {y | aeval y (map (algebraMap k F) h) = 0} := by
    intro p hp q hq hch
    rcases hG p (hsub hp) q (hsub hq) fun ε hε => (hch ε hε).imp fun L hL =>
        ⟨hL.1, RepNonzeroFgTopTheory.MvPolynomialReflMoveIntegerCases.mono hsub hL.2⟩ with hc | ⟨integerInProof_22, hWeierstrassCurveDistinct_2⟩
    · exact Or.inl hc
    · refine Or.inr ⟨?_, ?_⟩
      · change aeval p (map (algebraMap k F) h) = 0
        rw [aeval_map_algebraMap]
        exact integerInProof_22 h hH
      · change aeval q (map (algebraMap k F) h) = 0
        rw [aeval_map_algebraMap]
        exact hWeierstrassCurveDistinct_2 h hH
  have hGT := seqInProof F V n e _ hn htrImpl (he.map _) hDistLeMul hmodImpl
  have hF : (⊤ : IntermediateField ℚ F).FG := intermediateFieldInProof_41 k F hk
  obtain ⟨G', e, hIsHomogeneousIdentity, hRepNonzero_2, hfin⟩ := hAlgebraMapIdentity_8 F V n hn hF hGT
  have hfin' := hfin F (IntermediateField.fg_top F F)
  have hzeroImpl : {x ∈ Q | aeval x.rep G' = 0}.Infinite := by
    intro hfz
    refine (hQ G' e hIsHomogeneousIdentity).2.2 ((hfz.union hfin').subset fun x hx => ?_)
    by_cases h : aeval x.rep G' = 0
    · exact Or.inl ⟨hx, h⟩
    · refine Or.inr ⟨isPoint_2 V x.rep_nonzero fun g e' hg hgV => ?_, h⟩
      exact (key g e' hg).2 hgV x hx
  exact hRepNonzero_2 ((key G' e hIsHomogeneousIdentity).1 ((hQ G' e hIsHomogeneousIdentity).2.1 hzeroImpl))

end Arithmetic.Hyperbolic
