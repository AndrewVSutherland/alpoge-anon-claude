import P.FaltingsHeightBounds.ThetaAffineCharts.AddSubgroupCondition
import P.FaltingsHeightBounds.ThetaAffineCharts.FactorialGood

namespace ExplicitAbelianVarieties

open BotLtDvdMulTheory NumberField Module Real AlgebraicNumberSetting ThetaConstants ThetaConstants.repEqZero subgroupInProof_3 Arithmetic.AbelianHeights

theorem arithmeticGtFactorial :
    Arithmetic.AbelianHeights.ThetaEmbeddingBounds.IntermediateFieldAlgebraicClosure_25 fun g M d => factorialInProof_4 (g + M + d) := by
  intro g M hM h8Impl d
  beta_reduce
  rintro K _ B S σ U t u hK rfl good x
  let A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K := ⟨B.toOver, B.grp, B.proper, B.integral⟩
  obtain ⟨e, rfl⟩ : ∃ e : AlgebraicNumbers →+* ℂ, e.comp (algebraMap K AlgebraicNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  obtain ⟨_, _, X, ρ, k⟩ := existsNumberField (g := GaloisIsCommMonObjOfIsProperOfTheory.dim A) (comapIffValuation A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hLtTwoPowSelf, hPowIdentity_23, hPowIdentity_26⟩ := aevalAevalEqEvalEval (n := Fin (8 * GaloisIsCommMonObjOfIsProperOfTheory.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := matrixFromCols_3 k z.sg z₂ z₃ hPowIdentity_23 hLtTwoPowSelf hPowIdentity_26 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, le, fix⟩ := liftNumberField_2 (A := A) (n := GaloisIsCommMonObjOfIsProperOfTheory.dim A + M + d) (S := S)
    (hK.trans (by omega)) (by omega) hM.ne' (by omega) h8Impl (fun w hw γ ⟨F, h⟩ n Q nd =>
      good w hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2) ⟨F.p, F.prime, F.e, F.above,
        fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ n Q
        fun c => nd ((Int.cast_natCast (R := 𝓞 K) n).symm ▸ c :)) z (by omega) one_ne_zero (by omega)
    fun γ a b => z₁ γ ⟨b, a⟩
  obtain ⟨v, hvImpl, -⟩ := y.logHeightIdentity_4 hM.ne'
  refine ⟨L, ‹_›, y.i, y.Ω, v, N, P, le, y.pNeEval, hvImpl, deg, ⟨p₁, p₂, p₃⟩, fun w hw nd γ hγ ⟨p, _, ι, a, h⟩ => ?_⟩
  simpa using fix w hw (fun c => nd (Int.cast_natCast (R := 𝓞 K) _ ▸ c)) ⟨γ.toRingEquiv, fun z m => hγ ⟨z, m⟩⟩
    ⟨⟨p, ι, a⟩, fun z q => (congrArg (‖ι <| γ z - ·‖) (pow_one z)).trans_lt (h z q)⟩


end ExplicitAbelianVarieties

