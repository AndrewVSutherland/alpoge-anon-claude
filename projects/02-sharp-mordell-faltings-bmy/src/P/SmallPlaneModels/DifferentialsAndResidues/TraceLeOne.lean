module
public import P.SmallPlaneModels.DifferentialsAndResidues.RangeNatDegree

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField Polynomial
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

theorem traceLeOne {x : F} [submoduleInProof_4 k k⟮x⟯] (w : k⟮x⟯) (hwK : CoeffSubfieldCondition k w)
    (withZeroInProof : CoeffSubfieldCondition k (w : F)) (b : valuationSubringInProof k k⟮x⟯) (hb : b.valuationIdentity w = 1) (h : F)
    (hh : ∀ Q : valuationSubringInProof k F, (EncPrimrecCondition.natDegreeNeEval (IntermediateField.val k⟮x⟯)).finrankBound Q = b →
      Q.1 (h * derivationRatFunc k Q.u (w : F)) ≤ 1) :
    b.1 (Algebra.trace k⟮x⟯ F h) ≤ 1 := by
  classical
  clear hwK
  change ∀ Q : valuationSubringInProof k F, (intermediateFieldInProof_15 x).finrankBound Q = b → _ at hh
  set m := intermediateFieldInProof_15 (k := k) x
  set S := (m.sMembership b).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.finrankBound Q = b := (m.sMembership b).mem_toFinset
  obtain ⟨c, hc⟩ : ∃ c : valuationSubringInProof k F → k, Set.InjOn c S := by
    let ι := Infinite.natEmbedding k
    refine ⟨fun Q => if h : Q ∈ S then ι (S.equivFin ⟨Q, h⟩) else 0, fun Q hQ Q' hQ' e => ?_⟩
    simp only [Finset.mem_coe] at hQ hQ'
    simp only [hQ, hQ', ↓reduceDIte] at e
    exact congrArg Subtype.val (S.equivFin.injective (Fin.ext (ι.injective e)))
  obtain ⟨y, hy⟩ := approx S (fun Q => algebraMap k F (c Q)) fun _ => -1
  have hy' : ∀ Q, m.finrankBound Q = b → Q.1 (y - algebraMap k F (c Q)) = WithZero.exp (-1) :=
    fun Q hQ => hy Q (hS.2 hQ)
  obtain ⟨hG, hdegImpl⟩ := minpolyIdentity_4 b hc hy'
  have htop := adjoinEqTop_8 b hc hy'
  have : FiniteDimensional k⟮x⟯ F := letIInProof_8 m
  have : Algebra.IsSeparable k⟮x⟯ F := by
    have hle : k⟮(w : F)⟯ ≤ k⟮x⟯ := IntermediateField.adjoin_simple_le_iff.2 w.2
    let := (IntermediateField.inclusion hle).toRingHom.toAlgebra
    have : IsScalarTower k⟮(w : F)⟯ k⟮x⟯ F := .of_algebraMap_eq fun _ => rfl
    have := withZeroInProof.2
    exact Algebra.isSeparable_tower_top_of_isSeparable k⟮(w : F)⟯ k⟮x⟯ F
  have hyi : IsIntegral k⟮x⟯ y := .of_finite _ _
  set G := minpoly k⟮x⟯ y
  set g' := aeval y (derivative G)
  have hg0 : g' ≠ 0 := (Algebra.IsSeparable.isSeparable k⟮x⟯ y).aeval_derivative_ne_zero
    (minpoly.aeval _ _)
  have hreg : ∀ Q, m.finrankBound Q = b → Q.1 (g' * h) ≤ 1 := fun Q hQ => by
    have hu := transcendentalIsSeparable Q
    have hδ : derivationRatFunc k Q.u ≠ 0 := fun e => by
      have := oneIdentity_3 hu
      rw [e] at this
      simp at this
    have hyc : Q.valuationIdentity (y - algebraMap k F (c Q)) = 1 := by
      rw [valuationIdentityIdentity_10 (hy' Q hQ)]
      rfl
    have hMinpoly : Q.1 (derivationRatFunc k Q.u y) = 1 := by
      have := (isSeparableMapDivNe hδ Q hyc).2
      rwa [map_sub, Derivation.map_algebraMap, sub_zero, oneIdentity_3 hu, map_one] at this
    have key := aevalBound_3 withZeroInProof Q (by rw [hQ]; exact hb) (p := G)
      (by rw [hQ]; exact hG) (oneBound_86 b hy' Q hQ) (minpoly.aeval _ _)
    rw [map_mul, hMinpoly, mul_one] at key
    calc Q.1 (g' * h) = Q.1 g' * Q.1 h := map_mul _ _ _
      _ ≤ Q.1 (derivationRatFunc k Q.u (w : F)) * Q.1 h := mul_le_mul' key le_rfl
      _ = Q.1 (h * derivationRatFunc k Q.u (w : F)) := by rw [map_mul, mul_comm]
      _ ≤ 1 := hh Q hQ
  set O := b.1.valuationSubring
  let : Algebra O F := ((algebraMap k⟮x⟯ F).comp (algebraMap O k⟮x⟯)).toAlgebra
  have : IsScalarTower O k⟮x⟯ F := .of_algebraMap_eq fun _ => rfl
  have hlift : ∀ p : k⟮x⟯[X], (∀ i, b.1 (p.coeff i) ≤ 1) → p ∈ lifts (algebraMap O k⟮x⟯) :=
    fun p hp => (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic (hlift G hG) (minpoly.monic hyi)
  have hyO : IsIntegral O y :=
    ⟨q, hqm, by rw [← aeval_def, ← aeval_map_algebraMap k⟮x⟯, hq, minpoly.aeval]⟩
  have hz : g' * h ∈ Algebra.adjoin O {y} := by
    obtain ⟨p, hp⟩ : g' * h ∈ (aeval y : k⟮x⟯[X] →ₐ[k⟮x⟯] F).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval, htop]
      trivial
    have hr : aeval y (p %ₘ G) = g' * h := by
      rw [aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _)]
      exact hp
    have hReflectEqNatDegreeReflectLe : ((p %ₘ G).natDegree : ℤ) < m.asIdealEqP := by
      rw [← hdegImpl]
      exact_mod_cast natDegree_modByMonic_lt p (minpoly.monic hyi) (minpoly.ne_one _ _)
    obtain ⟨r, hr'⟩ := (mem_lifts _).1 (hlift _ (finrankBoundAeval b hc hy' hReflectEqNatDegreeReflectLe
      fun Q hQ => hr ▸ hreg Q hQ))
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨r, by rw [← hr, ← hr', aeval_map_algebraMap]; rfl⟩
  have hmem : h ∈ (Algebra.traceForm k⟮x⟯ F).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin O {y})) := by
    rw [traceForm_dualSubmodule_adjoin O k⟮x⟯ htop hyO, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨g' * h, hz, by rw [smul_eq_mul, inv_mul_cancel_left₀ hg0]⟩
  obtain ⟨r, hr⟩ := Submodule.mem_one.1
    ((LinearMap.BilinForm.mem_dualSubmodule _).1 hmem 1 (Subalgebra.one_mem _))
  rw [Algebra.traceForm_apply, mul_one] at hr
  rw [← hr]
  exact r.2

end FunctionFieldDifferentials
