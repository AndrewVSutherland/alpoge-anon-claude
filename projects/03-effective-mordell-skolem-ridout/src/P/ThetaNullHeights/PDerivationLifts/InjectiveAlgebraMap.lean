module

public import P.ThetaNullHeights.PDerivationLifts.InfiniteConditionCondition

@[expose] public section

namespace Arithmetic.AbelianHeights.PDerivationLifts

open MvPolynomial

private lemma rankEqExpBound {k : Type} [Field k] (𝒮 : UltrafilterTendstoTendstoCharZero k) (p : ℕ) (t : kˣ) :
    ((t : k) ^ 𝒮.integerInProof_5) ^ 𝒮.rank * ((t : k) ^ 𝒮.monicConditionFactorial) ^ (𝒮.dim + 𝒮.rank) *
      ((t : k) ^ 𝒮.integerInProof_2) ^ p * ((t : k) ^ 𝒮.naturalInProof_7) ^ (p * 𝒮.dim) =
      (t : k) ^ 𝒮.expBound p := by
  have ht : (t : k) ≠ 0 := t.ne_zero
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ ht, UltrafilterTendstoTendstoCharZero.expBound]
  congr 1
  push_cast
  ring

theorem injectiveAlgebraMap_15 : ArithmeticAbelianHeightsCondition_277 := by
  intro hS hE hU p _ k _ _ _ 𝒮 𝒜 P hP t z l f
  have hk : Function.Injective (algebraMap k 𝒜.Gen) := (algebraMap k 𝒜.Gen).injective
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap hk p
  have : CharP 𝒜.gen.Total p := charP_of_injective_ringHom 𝒜.gen.subgroupGtArithmeticAction.injective p
  obtain ⟨δ₀, frameDim, hGen_6, hδ₀, hfr, aevalEqEvalEval⟩ := hP.1
  refine map_injective (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen) 𝒜.coord_injective ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_apply, map_mul, map_C]
  refine hU p k 𝒮 𝒜.Gen 𝒜.gen _ l f _ _ hP.1 (𝒜.isUnitGen f) fun δ ϖ hδ hϖ => ?_
  have hunit : ∀ d : ℤ, algebraMap k 𝒜.Gen ((t : k) ^ d) =
      ((Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t ^ d : 𝒜.Genˣ) : 𝒜.Gen) := fun d => by
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]; rfl
  obtain ⟨δ', hLe_2, hvalImpl, idealSpan_48⟩ := hS p _ _ _ _ _ _ _ _ 𝒜.gen.subgroupGtArithmeticAction 𝒜.depInProof_18
    (𝒜.toAlgebraSubtype t).toOnFunMatrixMatrixOnFunData (Units.map (algebraMap k 𝒜.Gen : k →* 𝒜.Gen) t)
    (algebraMap k 𝒜.Gen z) δ ϖ (fun d v hvImpl => by rw [(𝒜.toAlgebraSubtype t).hDegreeMembership d v hvImpl, hunit]) hϖ
  have logHeightLeFinrank := hE p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒜.gen.subgroupGtArithmeticAction 𝒜.gen.subgroupGtArithmeticAction (𝒜.toAlgebraSubtype t).toOnFunMatrixMatrixOnFunData
    𝒜.gen.funcDualNumber 𝒜.gen.funcDualNumber _ _ _ _ (𝒜.gen.partDerivative f) δ₀ (frameDim f) (hGen_6 f) δ' ϖ l.1 l.2
    𝒜.gen.formForms (𝒜.toAlgebraSubtype t).compatible hδ₀ (hfr f) hLe_2 idealSpan_48
  have key : (eval fun i => δ (algebraMap 𝒮.Base 𝒜.gen.carrierInProof_5 (𝒮.frame f i))).comp
      ((map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)).comp
        (eval₂Hom (C.comp ((𝒜.toAlgebraSubtype t).redInProof_5 : 𝒮.Red →+* 𝒮.Red))
          fun i => (t : k) ^ p • X i + C (z • 𝒮.red (𝒮.frame f i) ^ p))) =
      (eval₂Hom (𝒜.toAlgebraSubtype t).mvPolynomialInProof_36
        fun i => δ' (algebraMap 𝒮.Base 𝒜.gen.carrierInProof_5 (𝒮.frame f i))).comp
        (map (𝒜.gen.coord : 𝒮.Red →+* 𝒜.Gen)) := by
    refine ringHom_ext (fun a => ?_) fun i => ?_
    · simp [(𝒜.toAlgebraSubtype t).hMvPolynomialEqCoord]
    · simp [hvalImpl _ (𝒜.hAlgebraMapMemDep f i), 𝒜.gen.hBaseEqCoord, Algebra.smul_def]
  have h1 := RingHom.congr_fun key (P l f)
  simp only [RingHom.comp_apply, coe_eval₂Hom] at h1
  rw [h1, show map _ (P l f) = _ from aevalEqEvalEval l f, logHeightLeFinrank, (𝒜.toAlgebraSubtype t).hMatrixEqAlgebraMap,
    𝒜.gen.hBaseEqCoord, (𝒜.toAlgebraSubtype t).hMvPolynomialEqCoord,
    (𝒜.toAlgebraSubtype t).hGradeEqPow _ _ (𝒮.hRedMemGrade_2 f), map_smul,
    Algebra.smul_def, ← rankEqExpBound]
  simp only [RingHom.coe_coe, AlgHom.commutes, map_mul, map_pow]
  ring

end Arithmetic.AbelianHeights.PDerivationLifts
