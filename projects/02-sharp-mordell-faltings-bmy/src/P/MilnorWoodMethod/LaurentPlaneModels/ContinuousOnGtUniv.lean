import P.MilnorWoodMethod.LaurentPlaneModels.Isomorphic
import P.MilnorWoodMethod.LaurentPlaneModels.RelIndexCondition
import P.MilnorWoodMethod.LaurentPlaneModels.ExistsInductionOnEmpty

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : ComputableIrreducibleCondition k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}


private theorem rootSetIffIsRoot {p : ℂ[X]} (hp : p.Monic) {Y : ℂ} : Y ∈ p.rootSet ℂ ↔ p.IsRoot Y := by
  rw [mem_rootSet, coe_aeval_eq_eval]
  exact and_iff_right hp.ne_zero

theorem memInterIffMemOfPredEqEq (u : ComputableIrreducibleCondition k d) (Δ : MvPolynomial (Fin 1) ℂ) (ξ : Fin 1 → ℂ) :
    (zModGtAdd u Δ).detLogIff ξ = u.aevalEqAlgebraMap {ξ 0} := by
  ext z
  simp only [SpaceMvPolynomialIsCoveringMapOnData.detLogIff, zModGtAdd, ComputableIrreducibleCondition.aevalEqAlgebraMap, mem_inter_iff, mem_ofPred_eq, mem_univ, true_and, mem_preimage,
    mem_singleton_iff, funext_iff, Fin.forall_fin_one]
  exact and_comm

theorem arithmeticInProof_168 (hF : SubalgebraCoeffConditionCondition) {γ : ℕ} (hB : OrderEncardCondition B γ) (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1)
    (hf : CoeffCondition_2 (k + 1) f.1) (he : existsMvPolynomialAeval_2 u.1 φ f = 0) (hb : BijectiveOfRealCondition φ b)
    (hx : ∀ z ∈ u.aevalEqAlgebraMap univ, x z φ = z.1 ∧ x z f = z.2) : CommGroupTopologicalSpaceOpenData φ f b u x := by
  obtain ⟨-, -, hfin, hu⟩ := hF B γ k φ f hB hk hφ hf
  obtain ⟨hValuedStrictBound, hT⟩ := hu d u he
  exact ⟨hk, hb, hfin, hValuedStrictBound, fun T => (hT T).1, fun T => (hT T).2.1, fun T => (hT T).2.2, hx⟩

theorem existsSpace (hF : SubalgebraCoeffConditionCondition) {γ : ℕ} (hB : OrderEncardCondition B γ) (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1)
    (hf : CoeffCondition_2 (k + 1) f.1) (he : existsMvPolynomialAeval_2 u.1 φ f = 0) :
    ∃ (b : Fin k → B) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), CommGroupTopologicalSpaceOpenData φ f b u x := by
  classical
  obtain ⟨⟨b, hb⟩, -, -, hu⟩ := hF B γ k φ f hB hk hφ hf
  obtain ⟨hValuedStrictBound, hT⟩ := hu d u he
  have hw : ∀ z ∈ u.aevalEqAlgebraMap univ, ∃ w : B →ₐ[ℂ] ℂ, w φ = z.1 ∧ w f = z.2 := fun z hz =>
    ((hT z.1).2.2 hz.2.1).surjOn ((rootSetIffIsRoot (hT z.1).1).2 hz.2.2)
  obtain ⟨T, hs⟩ := hValuedStrictBound.exists
  obtain ⟨Y, hY⟩ := IsAlgClosed.exists_root (u.F T) (natDegree_pos_iff_degree_pos.1 ((hT T).2.1.symm ▸ hk)).ne'
  obtain ⟨w₀, -⟩ := hw (T, Y) ⟨mem_univ _, hs, hY⟩
  refine ⟨b, fun z => if h : z ∈ u.aevalEqAlgebraMap univ then (hw z h).choose else w₀,
    arithmeticInProof_168 hF hB hk hφ hf he hb fun z hz => ?_⟩
  rw [dite_eq_left hz]
  exact (hw z hz).choose_spec

theorem CommGroupTopologicalSpaceOpenData.ptsEqCard (H : CommGroupTopologicalSpaceOpenData φ f b u x) {T : ℂ} (hT : (u.F T).Separable) : (pts φ T).ncard = k := by
  refine (H.bijOn T hT).ncard_eq.trans (Eq.trans ?_ (H.natDegree T))
  rw [← card_rootSet_eq_natDegree (K := ℂ) hT (IsAlgClosed.splits _), ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

theorem CommGroupTopologicalSpaceOpenData.univEqW_2 (H : CommGroupTopologicalSpaceOpenData φ f b u x) {w : B →ₐ[ℂ] ℂ} (hw : (u.F (w φ)).Separable) :
    (w φ, w f) ∈ u.aevalEqAlgebraMap univ ∧ x (w φ, w f) = w := by
  have hb := H.bijOn _ hw
  have hz : (w φ, w f) ∈ u.aevalEqAlgebraMap univ :=
    ⟨mem_univ _, hw, (rootSetIffIsRoot (H.monic _)).1 (hb.mapsTo (x := w) rfl)⟩
  exact ⟨hz, hb.injOn (H.point _ hz).1 rfl (H.point _ hz).2⟩

theorem CommGroupTopologicalSpaceOpenData.bijOnPts (H : CommGroupTopologicalSpaceOpenData φ f b u x) {T : ℂ} (hT : (u.F T).Separable) :
    BijOn x (u.aevalEqAlgebraMap {T}) (pts φ T) := by
  have hp : ∀ z ∈ u.aevalEqAlgebraMap {T}, x z φ = z.1 ∧ x z f = z.2 := fun z hz => H.point z ⟨mem_univ _, hz.2⟩
  refine ⟨fun z hz => (hp z hz).1.trans hz.1, fun z hz z' hz' e => Prod.ext ?_ ?_, fun w hw => ?_⟩
  · rw [← (hp z hz).1, e, (hp z' hz').1]
  · rw [← (hp z hz).2, e, (hp z' hz').2]
  · obtain rfl : w φ = T := hw
    obtain ⟨hz, e⟩ := H.univEqW_2 hT
    exact ⟨(w φ, w f), ⟨rfl, hz.2⟩, e⟩

theorem CommGroupTopologicalSpaceOpenData.aEqZero (H : CommGroupTopologicalSpaceOpenData φ f b u x) {y : B} (h : ∀ z ∈ u.aevalEqAlgebraMap univ, x z y = 0) : y = 0 := by
  obtain ⟨q, hq, -⟩ := H.basis y
  have h₀ : ∀ᶠ T in Filter.cofinite, ∀ a, (q a).IsRoot T := H.cofinite.mono fun T hT a => by
    refine congrFun (H.basis.cEqZero_12 (c := fun a => (q a).eval T) H.pos (H.ptsEqCard hT) fun w hw => ?_) a
    obtain ⟨z, hz, rfl⟩ := (H.bijOnPts hT).surjOn hw
    rw [← aevalEqEval_7 hw, ← hq]
    exact h z ⟨mem_univ _, hz.2⟩
  have h₁ : ∀ a, q a = 0 := fun a =>
    eq_zero_of_infinite_isRoot _ (infinite_of_finite_compl (h₀.mono fun _ hT => hT a))
  simp [hq, h₁]

theorem CommGroupTopologicalSpaceOpenData.mvPolynomialDistinct_2 (H : CommGroupTopologicalSpaceOpenData φ f b u x) : ∃ N : ℂ[X], (∀ T, (u.F T).Separable → N.eval T ≠ 0) ∧
    ∀ y, ∃ P : Fin k → ℂ[X], ∀ z ∈ u.aevalEqAlgebraMap univ, N.eval z.1 * x z y = ∑ i, (P i).eval z.1 * z.2 ^ (i : ℕ) := by
  obtain ⟨N, hN⟩ := H.basis.isUnitEqFinsupp fun i => f ^ (i : ℕ)
  refine ⟨N.det, fun T hT e => ?_, fun y => ?_⟩
  · obtain ⟨w, hw, hr⟩ := injectiveEqPts H.pos (H.ptsEqCard hT)
    have hm : ∀ i, w i ∈ pts φ T := fun i => hr ▸ mem_range_self i
    have hd := matrixEqDet_3 hm hN
    rw [e, zero_mul] at hd
    refine Matrix.det_vandermonde_ne_zero_iff.2
      (fun i j hij => hw ((H.bijOn T hT).injOn (hm i) (hm j) hij) : Function.Injective fun i => w i f) ?_
    rw [← hd]
    congr 1
    ext i a
    simp [Matrix.vandermonde_apply]
  · obtain ⟨q, hq, -⟩ := H.basis y
    refine ⟨fun i => (N.updateRow i q).det, fun z hz => ?_⟩
    obtain ⟨h₁, h₂⟩ := H.point z hz
    have e := congrArg (x z) (aevalIdentity_68 hN hq)
    rw [aevalEqEval_7 h₁, map_mul, aevalEqEval_5, h₁] at e
    simpa only [map_pow, h₂] using e

theorem CommGroupTopologicalSpaceOpenData.continuousOnGtUniv (H : CommGroupTopologicalSpaceOpenData φ f b u x) (y : B) : ContinuousOn (fun z => x z y) (u.aevalEqAlgebraMap univ) := by
  obtain ⟨N, hN, hP⟩ := H.mvPolynomialDistinct_2
  obtain ⟨P, hP⟩ := hP y
  have hc : ContinuousOn (fun z : ℂ × ℂ => (∑ i, (P i).eval z.1 * z.2 ^ (i : ℕ)) / N.eval z.1) (u.aevalEqAlgebraMap univ) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => hN _ hz.2.1
  exact hc.congr fun z hz => (eq_div_iff (hN _ hz.2.1)).2 ((mul_comm _ _).trans (hP z hz))

end Arithmetic.MilnorWood.PointedCurveAlgebra
