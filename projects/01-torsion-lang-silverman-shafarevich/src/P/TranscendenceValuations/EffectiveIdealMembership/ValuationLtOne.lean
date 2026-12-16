import P.TranscendenceValuations.EffectiveIdealMembership.UniformPoints
import P.TranscendenceValuations.EffectiveIdealMembership.FgTopIffTopEquiv
import P.TranscendenceValuations.EffectiveIdealMembership.PrimrecNatMul

set_option autoImplicit false
noncomputable section
namespace UniformPoints.FgAdjoinOfFiniteRelrankBotLeftTheory
open MvPolynomial Set IntermediateField GT UniformBounds.AevalNeZeroOfIsCoprimeIffOfAlgTheory
open DynamicalSetting (AlgebraicClosureCarrier)

theorem maxIdentity (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds_7 : UniformBounds.SubringSpanCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) {K F R L : Type} [Field K] [CharZero K] [Field F] [CharZero F] [Field R] [Field L] [Algebra K F] [Algebra K R] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [Algebra.IsAlgebraic K F] (j : R →ₐ[K] L) (ge : UniformBounds.NumberFieldHeightOneSpectrum K R) (fr : UniformBounds.LeadInlCarrier F j) {n m δ : ℕ} {z : Fin n → R}
    {D : Fin n → Derivation K R R} (b : IsTranscendenceBasis K z) (du : (Matrix.of fun i j => D i (z j)) = 1) (m0 : 0 < m) (le : m ≤ δ) {s : R} {w : Fin (n + 1) → R} (s0 : s ≠ 0)
    (hs : Regular D m s) (hw : ∀ i, Regular D m (s * w i)) (top : adjoin K (range w) = ⊤) : GenElimCondition δ F L := by
  have evalEqSuccAbove := up j fr.1 top
  have f : (⊤ : IntermediateField F L).FG := evalEqSuccAbove ▸ fg_adjoin_of_finite (finite_range _)
  obtain ⟨D', isHomogeneousIdentity, -⟩ := (vEqZero F L f _ (j ∘ z) (trdegEqCardinal j b fr.2)).1
  have e := uniformBounds_7 K F L R j ge fr _ z D D' m ⟨top ▸ fg_adjoin_of_finite (finite_range _), b, fun a c => (Matrix.ext_iff.2 du a c).trans Matrix.one_apply⟩ isHomogeneousIdentity
  have mem : ∀ g, Regular D m g → j g ∈ UniformBounds.ratFuncSubmodule D' m := fun g h => e.ge (Submodule.subset_span ⟨g, AdjoinLeIffRestrictTotalDegreeTheory.gMembership_14 h, rfl⟩)
  have j0Impl : j s ≠ 0 := (map_ne_zero j).2 s0
  obtain ⟨n', z', D'', m', g, a1, a2, a3, a4Impl, ackBound_2⟩ := AdjoinLeIffRestrictTotalDegreeTheory.subMembership m0 ((uniformBounds_3 F L f _ _ D' isHomogeneousIdentity m).2.2.2.1.2 ⟨(Submodule.ne_bot_iff _).2 ⟨_, mem s hs, j0Impl⟩,
    isAlgebraicInProof_67 (top_le_iff.1 (evalEqSuccAbove.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, mem _ (hw i), _, mem s hs, by
      rw [map_mul, mul_div_cancel_left₀ _ j0Impl, Function.comp_apply]⟩))))⟩)
  exact ⟨n', z', D'', m', g, a1, a2, a3, a4Impl.trans le, ackBound_2⟩

theorem valuationLtOne_6 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (evalEqSum : UniformBounds.MatrixLogAddSubgroupCondition) (uniformBounds_7 : UniformBounds.SubringSpanCondition) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) : UniformPoints.UniformCmpCondition := by
  rintro ⟨G, cG, un⟩
  obtain ⟨δ, coreCondition_55, hδ⟩ := size
  refine ⟨_, ackMembership cG coreCondition_55, fun σ n hn m hm K R _ _ _ _ z D r ψ hd ge b du hvImpl hψ ht => ⟨_, le_rfl, ?_⟩⟩
  obtain ⟨d1, d2⟩ := hδ σ n m hn.2 hm.1 hm.2
  have hAddEqSuccLeSucc : n + 1 ≤ δ σ := (Nat.succ_le_succ hn.2).trans d2
  have mem : ∀ g, g ∈ Submodule.span K (range ψ) ↔ Regular D m g := Set.ext_iff.1 hψ
  obtain ⟨pairIdentity, f1⟩ := intermediateFieldEqTop_2 ht
  obtain ⟨s, hs, s0, w, hw, algebraicIndependentElim, top⟩ := gen hn.1 b pairIdentity (Submodule.span K (range ψ)) f1
  obtain ⟨_, E, _, hE, matrixSumApply⟩ := supIdentity K (hd.trans (Nat.le_of_succ_le d2))
  obtain ⟨E', matrixZModEqEval, mE'⟩ := rankIdentity (k := AlgebraicClosureCarrier) E
  obtain ⟨L, _, _, _, _, j, fr⟩ := evalEqSum.2 K R pairIdentity AlgebraicClosureCarrier
  have evalEqSuccAbove := up j fr.1 top
  have f : (⊤ : IntermediateField AlgebraicClosureCarrier L).FG := evalEqSuccAbove ▸ fg_adjoin_of_finite (finite_range _)
  have g2 : GenElimCondition (δ σ) AlgebraicClosureCarrier (⊤ : IntermediateField AlgebraicClosureCarrier L) := maxIdentity vEqZero uniformBounds_7 uniformBounds_3
    ((((topEquiv (F := AlgebraicClosureCarrier) (E := L)).symm : L →ₐ[AlgebraicClosureCarrier] (⊤ : IntermediateField AlgebraicClosureCarrier L)).restrictScalars K).comp j) ge
    ⟨up _ (intermediateFieldAdjoin_22 f).2 fr.1, (topEquiv (F := AlgebraicClosureCarrier) (E := L)).trdeg_eq.trans fr.2⟩ b du hm.1 (hm.2.trans (Nat.le_of_succ_le d2)) s0 ((mem _).1 hs) (fun i => (mem _).1 (hw i)) top
  have algebraicIndependent_60 := algebraicIndependentSucc (F := AlgebraicClosureCarrier) j algebraicIndependentElim
  obtain ⟨a, c, uniformPointsSucc, dbImpl, singleIdentity, nb⟩ := mvPolynomialEqAdjoin hn.1 hAddEqSuccLeSucc (j ∘ w) evalEqSuccAbove algebraicIndependent_60
  refine sMemEval j (evalEqSum.1 K AlgebraicClosureCarrier L R j pairIdentity ge fr).2.1 (fun j => {g | Regular D j g}) (fun O _ _ => ⟨1, 0, by simp⟩)
    (fun _ _ _ _ p q O o c => valuationLtOne_18 O (fun u : Fin n → O => (Matrix.of fun i j => D i (u j)).det) (p O o c) (q O o c)) hm.1 ψ hψ hs s0 w hw algebraicIndependent_60 hvImpl
    fun P₀ derivationSubmodule g => ?_
  obtain ⟨P, p, ⟨x, q, q'⟩, e⟩ := un AlgebraicClosureCarrier (δ σ) (n + 1) hAddEqSuccLeSucc ∅ algebraicIndependent_empty E' (matrixZModEqEval.trans_le hE) {x | eval x P₀ = 0}
    ⟨{P₀}, fun A hA => by rw [hA]; exact derivationSubmodule.trans d1, by simp⟩ ⟨L, _, _, j ∘ w, a, c, ⊤, g, uniformPointsSucc, dbImpl, singleIdentity, nb, g2⟩
  exact ⟨P, p, ⟨x, q, q'⟩, fun y hy => e _ ⟨hy, fun i => mE' _ (matrixSumApply (y i))⟩⟩
end UniformPoints.FgAdjoinOfFiniteRelrankBotLeftTheory
