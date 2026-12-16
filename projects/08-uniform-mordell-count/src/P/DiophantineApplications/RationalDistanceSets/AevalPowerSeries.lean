module

public import P.DiophantineApplications.RationalDistanceSets.LiftCondition5
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

noncomputable section

namespace Corollaries.RationalDistanceSets

open Polynomial IntermediateField Corollaries.Curves

variable {k : Type} [Field k]

private lemma powerSeriesEqEvalEval_2 (a : k) (H : k[X][X]) (c : PowerSeries k) :
    PowerSeries.constantCoeff
        ((H.map (aeval (PowerSeries.C a + PowerSeries.X)).toRingHom).eval c) =
      H.evalEval a (PowerSeries.constantCoeff c) := by
  have h : PowerSeries.constantCoeff.comp (aeval (PowerSeries.C a + PowerSeries.X)).toRingHom =
      evalRingHom a := by
    ext <;> simp
  rw [eval_map, hom_eval₂, h, evalEval, ← coe_evalRingHom, eval, hom_eval₂]
  simp

private lemma mvPolynomialEqAlgebraMap_11 (a : k) (p : k[X]) :
    aeval ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k) p =
      algebraMap k[X] (LaurentSeries k) (taylor a p) := by
  have hC : (algebraMap k[X] (LaurentSeries k)).comp C = algebraMap k (LaurentSeries k) :=
    RingHom.ext fun c => by
      rw [RingHom.comp_apply, algebraMap_hahnSeries_apply, Polynomial.coe_C]
      simp [HahnSeries.algebraMap_apply']
  rw [taylor_apply, comp, hom_eval₂, hC, aeval_def]
  simp [add_comm]

private lemma injectiveAeval_7 (a : k) :
    Function.Injective
      (aeval (R := k) ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k)) := by
  intro p q h
  rw [mvPolynomialEqAlgebraMap_11, mvPolynomialEqAlgebraMap_11] at h
  exact taylor_injective a (algebraMap_hahnSeries_injective ℤ h)

theorem aevalPowerSeries : CorollariesCondition_483 := by
  intro mulEqMapMatrix k K _ _ _ G t y a b hG hab hderImpl
  set ψ := (aeval (PowerSeries.C a + PowerSeries.X) : k[X] →ₐ[k] PowerSeries k).toRingHom
  obtain ⟨s, hs0, hs⟩ := mulEqMapMatrix k (G.map ψ) b
    (by rwa [powerSeriesEqEvalEval_2, PowerSeries.constantCoeff_C])
    (by rwa [derivative_map, powerSeriesEqEvalEval_2, PowerSeries.constantCoeff_C])
  set τ := ((PowerSeries.C a + PowerSeries.X : PowerSeries k) : LaurentSeries k)
  let φ₀ : k⟮t⟯ →ₐ[k] LaurentSeries k :=
    (RatFunc.liftAlgHom (aeval τ)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (injectiveAeval_7 a))).comp
      (RatFunc.algEquivOfTranscendental t hG.transcendental).symm.toAlgHom
  have hφ₀ : φ₀ (AdjoinSimple.gen k t) = τ := by
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, RatFunc.algEquivOfTranscendental_symm_gen,
      ← RatFunc.algebraMap_X]
    exact (RatFunc.liftRingHom_algebraMap _ _ X).trans (aeval_X τ)
  have hρ : φ₀.comp (aeval (AdjoinSimple.gen k t)) = aeval τ := algHom_ext (by simp [hφ₀])
  have hψ : (HahnSeries.ofPowerSeries ℤ k).comp ψ = (aeval τ).toRingHom :=
    ringHom_ext (fun c => by simp [ψ, HahnSeries.algebraMap_apply']) (by simp [ψ, τ])
  let _ : Algebra k⟮t⟯ (LaurentSeries k) := φ₀.toRingHom.toAlgebra
  have : FiniteDimensional k⟮t⟯ K :=
    Module.finite_of_finrank_pos (hG.natDegree_eq ▸ hG.natDegree_pos)
  have hint : IsIntegral k⟮t⟯ y := .of_finite _ _
  have htop : k⟮t⟯⟮y⟯ = ⊤ := restrictScalars_injective k (by
    rw [adjoin_simple_adjoin_simple, restrictScalars_top, hG.adjoin_eq])
  have hadj : Algebra.adjoin k⟮t⟯ {y} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, htop, top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop hint hadj
  have hinj : Function.Injective (aeval (R := k) (AdjoinSimple.gen k t)) := by
    refine Function.Injective.of_comp (f := algebraMap k⟮t⟯ K) ?_
    convert transcendental_iff_injective.mp hG.transcendental using 1
    ext p
    simp
  set subgroupInProof_15 := G.map (aeval (R := k) (AdjoinSimple.gen k t)).toRingHom
  have evalRingHomInProof_6 : aeval y subgroupInProof_15 = 0 := by
    rw [aeval_def, eval₂_map]
    convert hG.root using 2
    ext <;> simp
  obtain ⟨q, hq⟩ := minpoly.dvd k⟮t⟯ y evalRingHomInProof_6
  have hSubgroupDistinct : subgroupInProof_15 ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr (ne_zero_of_natDegree_gt hG.natDegree_pos)
  have hq0Impl : q ≠ 0 := by rintro rfl; simp_all
  have hdegImpl : q.natDegree = 0 := by
    have h1 := congrArg natDegree hq
    rw [natDegree_mul (minpoly.ne_zero hint) hq0Impl, natDegree_map_eq_of_injective hinj,
      hG.natDegree_eq, pb.finrank, PowerBasis.ofAdjoinEqTop_dim] at h1
    omega
  have oneLeExpExp : aeval (s : LaurentSeries k) (minpoly k⟮t⟯ pb.gen) = 0 := by
    have h2 : aeval (s : LaurentSeries k) subgroupInProof_15 = 0 := by
      rw [aeval_def, eval₂_map]
      change eval₂ (φ₀.comp (aeval (AdjoinSimple.gen k t))).toRingHom _ _ = 0
      rw [hρ, ← hψ, ← hom_eval₂, ← eval_map, hs, map_zero]
    rw [hq, eq_C_of_natDegree_eq_zero hdegImpl, map_mul, aeval_C, mul_eq_zero] at h2
    refine h2.resolve_right ?_
    rw [RingHom.algebraMap_toAlgebra]
    refine (_root_.map_ne_zero _).mpr fun h => hq0Impl ?_
    rw [eq_C_of_natDegree_eq_zero hdegImpl, h, map_zero]
  let ψ₁ := pb.lift (s : LaurentSeries k) oneLeExpExp
  refine ⟨{ ψ₁.toRingHom with commutes' c := ?_ }, s, hs0, pb.lift_gen _ oneLeExpExp, ?_⟩
  · change ψ₁ (algebraMap k K c) = _
    rw [IsScalarTower.algebraMap_apply k k⟮t⟯ K, AlgHom.commutes, RingHom.algebraMap_toAlgebra]
    exact φ₀.commutes c
  · change ψ₁ (algebraMap k⟮t⟯ K (AdjoinSimple.gen k t)) = _
    rw [AlgHom.commutes, RingHom.algebraMap_toAlgebra]
    exact hφ₀

end Corollaries.RationalDistanceSets
