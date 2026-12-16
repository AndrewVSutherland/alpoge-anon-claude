import P.PureShimuraBounds.EffectiveWitnesses.SubmoduleContainsSpecialLinear
import P.PureShimuraBounds.EffectiveWitnesses.ForAllDataOverCondition
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AevalEqPolynomial
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe5
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ExistsExistsSubmoduleFilter
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ExistsSubmodule6
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.ExistsSubmodule2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SizeBounds
open PureShimura
variable {R : ℕ} {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {t : Fin 2 → FlipCondition D.n ℚ}
theorem submoduleIffLeRfl (h : ComplexityBounds.CutOutInWeightSubmoduleCondition R D y t) : (ZcImpl D y t).p R :=
  let ⟨s, J, j, E, r, A, P, a, b, c, d, e⟩ := h.2.1
  ⟨⟨submoduleIff_6.2 s, R, le_rfl, J, j, E, r, A, P, a, b, c, d, e.1, e.2⟩, h.2.2.1, fun i => subringIffSubalgebra.2 (h.2.2.2 i)⟩
theorem submoduleIffAddSubgroup {s H φ c} (h : ComplexityBounds.ArgCondition_2 R D s H φ c) : (ZsImpl H φ c).p R := ⟨submoduleIff_6.2 h.2.1, subringIffSubalgebra.2 h.2.2.1, h.2.2.2⟩
theorem addSubgroupInProof_58 (h : ComplexityBounds.addSubgroupInProof_2 R D y t) : InvariantKernel.addSubgroupInProof_2 D y t ∧ (AevalMatrixCondition D y t).p R :=
  let ⟨m, ρ, ψ, a, z, e, d⟩ := h
  ⟨⟨m, ρ, ψ, a, z, e, d.existsMvPolynomialIdeal.1⟩, submoduleIffLeRfl d.existsMvPolynomialIdeal.2, R, le_rfl, m, ρ, ψ, a, z, e, d.existsMvPolynomialIdeal.1, ⟨submoduleIffLeRfl d.existsMvPolynomialIdeal.2, d.sz.1, fun i => subringIffSubalgebra.2 (d.sz.2.1 i),
    subringIffSubalgebra.2 d.sz.2.2.1, subringIffSubalgebra.2 d.sz.2.2.2.1, fun p => d.sz.2.2.2.2.1 p.1 p.2, fun i => subringIffSubalgebra.2 (d.sz.2.2.2.2.2 i)⟩, fun i =>
    let ⟨H, φ, c, y', t', h1, h2, v⟩ := d.sub i
    ⟨H, φ, c, y', t', h1.1, h2.1, ⟨submoduleIffLeRfl h2, submoduleIffAddSubgroup h1⟩, fun j => let ⟨H', φ', c', e', g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := v j
      ⟨H', φ', c', e', g1.1, g2, continuousLinearMapInProof, subgroupInProof_2.1, submoduleIffAddSubgroup g1, subringIffSubalgebra.2 subgroupInProof_2.2.1, R, le_rfl, subgroupInProof_2.2.2⟩⟩⟩
theorem existsSubmoduleColIdentity (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) {F : ℕ → ℕ} (g : submoduleCompletion F) : X.MvPolynomialExpCondition (casesZero F) := fun n R b l => (AlgebraicCoordinates.ValuationSubringOverCondition.existsSubmodule_16 b colIdentity l).imp fun _ h =>
  ⟨h.1.trans (((ack_mono_right 6).iterate 18 (J.idLeG g R)).trans (ValInvImpTheory.leRflSuccLe g (by decide))), h.2⟩
theorem submoduleMvPolynomial_14 [Sc] {S : EvenAevalIdentityValuationData} (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (colIdentity : AlgebraicCoordinates.ElimMvPolynomialCondition) (logDetEqMax : InvariantKernel.ContainsSpecialLinearSpanCondition S) (aevalMemSubmodule : W.MvPolynomialAnalyticOnNhdCondition S) (boundedDegreePolynomial : PureShimura.SubringBaseCondition) (pr : InvariantKernel.ClosureRangeCondition) (totalDegreeIffEval : AlgebraicCoordinates.IdealMvPolynomialCondition_14)
    (derivationRatFunc_2 : AlgebraicCoordinates.CharZeroIsAlgClosedCondition_14) (sc : AlgebraicCoordinates.DifferentiableOnMetricCondition_3) (evalInProof : AlgebraicCoordinates.CharZeroMvPolynomialCondition_3) (tb : W.MvPolynomialVolumeCondition) (comapIffValuation : AlgebraicCoordinates.SubringCharZeroCondition) (mulBoundInProof : AlgebraicCoordinates.IsOpenDifferentiableOnCondition_4) (em : InvariantKernel.MvPolynomialSubringCondition_14) (starIdentity_2 : InvariantKernel.MvPolynomialTopCondition_29) (zp : AevalIdentityDenseConditionCondition.MvPolynomialTopCondition_38)
    (avImpl : FixedLocusForms.MvPolynomialTopCondition_90) (fa : InvariantKernel.MatrixSubringCondition_28) (mulIdentity_9 : FixedLocusForms.MatrixSubringCondition_26) : X.submoduleInProof_61 (ValuationSubringValuationCondition (mvPolynomialInProof_3 105)) S := by
  rintro D n R ⟨y, t, c⟩ d l
  obtain ⟨cr, z⟩ := addSubgroupInProof_58 c
  have b : ContainsSpecialLinearImpl R := (submoduleIff_6.1 z.1.1.1).1
  have cut : InvariantKernel.CutOutInWeightImpl D y t := let ⟨_, _, _, _, _, _, h⟩ := cr; h.cut
  have m : ∀ k x, Nat.ble k (mvPolynomialInProof_3 104) = true → ValuationSubringValuationCondition k x ≤ ValuationSubringValuationCondition (mvPolynomialInProof_3 104) x := fun k x h => monotoneInProof_5 (Nat.le_of_ble_eq_true h) le_rfl
  have m' : ∀ k, Nat.ble k (mvPolynomialInProof_3 104) = true → ValuationSubringValuationCondition k R ≤ ValuationSubringValuationCondition (mvPolynomialInProof_3 104) (ValuationSubringValuationCondition (mvPolynomialInProof_3 104) R) := fun k h => (m k R h).trans (rBound_3 _ _)
  have u : ∀ {P : ℕ → Prop} k, Nat.ble k (mvPolynomialInProof_3 104) = true → (∃ c ≤ ValuationSubringValuationCondition k R, P c) → ∃ c ≤ ValuationSubringValuationCondition (mvPolynomialInProof_3 104) (ValuationSubringValuationCondition (mvPolynomialInProof_3 104) R), P c :=
    fun k h => .imp fun _ a => ⟨a.1.trans (m' k h), a.2⟩
  have v : ∀ {P : ℕ → Prop} k, Nat.ble k (mvPolynomialInProof_3 104) = true → (∃ c ≤ A k R, P c) → ∃ c ≤ ValuationSubringValuationCondition (mvPolynomialInProof_3 104) (ValuationSubringValuationCondition (mvPolynomialInProof_3 104) R), P c :=
    fun k h => .imp fun _ a => ⟨a.1.trans ((powBoundInProof_5 k R).trans (m' k h)), a.2⟩
  obtain ⟨c₁, l₁, h⟩ := (zp D y t cr n).matrixAckMembership (R := R) ⟨z, l, trivial⟩
  obtain ⟨w₀, l₂, finsuppStrictBound, h⟩ := h.matrixAckMembership (R := R) ⟨z, l, trivial⟩
  obtain ⟨c₂, l₃, e⟩ := (em w₀ finsuppStrictBound D y t cut n).matrixAckMembership (R := ValuationSubringValuationCondition (mvPolynomialInProof_3 104) R) ⟨(ZcImpl D y t).mono z.1 (rBound_3 _ _), l.trans (rBound_3 _ _), l₂⟩
  obtain ⟨c, lc, h⟩ := AlgebraicCoordinates.T.submoduleInProof_234 (w₀ := w₀) (b.trans (m' 0 rfl)) addBound_2 colIdentity logDetEqMax aevalMemSubmodule cut (l.trans (m' 0 rfl)) d
    ⟨c₁, le_trans l₁ (rBound_3 _ _), finsuppStrictBound, fun D ι X t a b c d M w B e f g => let ⟨r, z, w', v, h1, h2, h3, h4, h5⟩ := h D ι X t a b c d M w B e f g
      ⟨r, z, w', v, h1, h2, h3, h4, fun l y a b c d e => (h5 l y a b c d e).imp_right (.imp fun _ x => ⟨x.1, fun i => ⟨(x.2 i).1, (x.2 i).2⟩⟩)⟩⟩
    ⟨c₂, le_trans l₃ (m _ _ rfl), e.toLexIdentity.elim fun _ x => x⟩
    (u _ rfl (((starIdentity_2 D y t cut n).matrixAckMembership (R := R) ⟨z.1, l, trivial⟩).imp fun _ x => ⟨x.1, x.2.toLexIdentity.elim fun _ x => x⟩))
    (u _ rfl (((avImpl D y t cut n).matrixAckMembership (R := R) ⟨z.1, l, trivial⟩).imp fun _ x => ⟨x.1, x.2.toLexIdentity.elim fun _ x => x⟩))
    (v _ rfl (AlgebraicCoordinates.existsSubmodule_32 b colIdentity pr l)) (v _ rfl (AlgebraicCoordinates.K.existsSubmodule_7 b boundedDegreePolynomial colIdentity pr totalDegreeIffEval comapIffValuation mulBoundInProof l)) (v _ rfl (AlgebraicCoordinates.H.X.existsExistsSubmoduleFilter b boundedDegreePolynomial colIdentity pr totalDegreeIffEval derivationRatFunc_2 sc evalInProof tb comapIffValuation mulBoundInProof l))
    (v _ rfl (AlgebraicCoordinates.ValuationSubringOverCondition.existsSubmodule_16 b colIdentity l)) (u _ rfl ((fa n).matrixAckMembership (R := R) l)) (u _ rfl ((mulIdentity_9 n).matrixAckMembership (R := R) l))
  refine ⟨c, lc.trans ((powBoundInProof_5 99 _).trans ?_), h⟩
  rw [← addIdentity_45, ← addIdentity_45]
  exact monotoneInProof_5 (Nat.le_of_ble_eq_true rfl) le_rfl
end PureShimuraBounds.SizeBounds
