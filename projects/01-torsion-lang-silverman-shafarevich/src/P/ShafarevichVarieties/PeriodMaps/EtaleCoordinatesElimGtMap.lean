import P.ShafarevichVarieties.PeriodMaps.AnalyticAtEuclideanSpace
import P.ShafarevichVarieties.PeriodMaps.ContDiffAtContDiffAtPi
import P.ShafarevichVarieties.PeriodMaps.LinesCompAdd
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open MvPolynomial (eval)
open SmoothHypersurfaces
namespace ProjectiveVarieties.Hodge.hMap_94
variable {n N d : ℕ} {J : Type} {G ξ : J → addSubmonoidInProof N}

theorem inlEqMvPolynomial (cl : ConeIsCompactCondition) (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (ξ j).IsHomogeneous d) {x η η' : E N} {a : ℂ} (a0 : a ≠ 0)
    (q : ConeEvalCondition_2 G ξ x η) (q' : ConeEvalCondition_2 G ξ (a • x) η') : ∃ b : ℂ, η' = a • η + b • x := by
  have t := hMap_33.aevalNeElim h h' a0 q.2.1 q'.2.1
  obtain ⟨u, hu⟩ : ∃ u, u = a⁻¹ • η' - η := ⟨_, rfl⟩
  rw [← hu] at t
  have t' : instLogDetMax G x (a • u) = 0 := funext fun j => by
    refine Eq.trans ?_ ((congrArg (a * ·) (congrFun t j)).trans (mul_zero a))
    simp only [instLogDetMax, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm a]
  have f := q'.2.2 _ (((((cl N J G x).2.2.2.2 d h q.1).2 a a0).2 _).2 t')
  have e := xNeZeroIsHomogeneousXNotMem.fderivIdentity a0 q.1.1 (a⁻¹ • η') u 0 0
  rw [zero_smul, add_zero, add_zero, smul_inv_smul₀ a0, f] at e
  have z : matrixInProof_140 x u u = 0 := (congrArg (xNeZeroIsHomogeneousXNotMem.subringInProof_4 x x u) hu).trans ((map_sub _ _ _).trans (sub_eq_zero.2 (e.symm.trans (q.2.2 u t).symm)))
  obtain ⟨c, hc⟩ := not_forall.1 fun w => (xNeZeroIsHomogeneousXNotMem.aIdentity q.1.1 w).ne' z
  rw [not_not, hu] at hc
  refine ⟨-(a * c), ?_⟩
  rw [← smul_inv_smul₀ a0 η', eq_add_of_sub_eq (eq_neg_of_add_eq_zero_right hc), smul_add, smul_neg, smul_smul, neg_smul, add_comm]

theorem starIdentity (o : DepConditionSourceData) {X : submonoidInProof_2 n} {ε : X.M → FlipCondition N} {c c' : EtaleCoordinates n X.M} {p p' : E n → E N} {z : X.M} (hc : SourceChartAtCondition c) (hc' : SourceChartAtCondition c')
    (q : IdealIndRenameBindData G ε c p z) (q' : IdealIndRenameBindData G ε c' p' z) {s s' a b : ℂ} {D D' : E N} (s0 : s ≠ 0) (hValueNeZero_29 : s' ≠ 0)
    (e : s' • p' (c' z) = a • s • p (c z)) (e' : D' = a • D + b • s • p (c z)) :
    chartAtInProof c' (c' z) (toP c (c z) (evalEqZero_12 p (fun _ => s⁻¹ • D) (c z))) = evalEqZero_12 p' (fun _ => s'⁻¹ • D') (c' z) := by
  obtain ⟨a1, -, a3, a4Impl, -⟩ := o.D1 n X
  obtain ⟨-, t, r, r1, r2⟩ := (o.injectiveNeSubmatrix n N 0 J _ G ε c c' p p' z).2 ((o.injectiveNeSubmatrix n N 0 J _ G ε c c p p z).1 q).1 ((o.injectiveNeSubmatrix n N 0 J _ G ε c' c p' p z).1 q').1
  have k : (c' ∘ c.symm) (c z) = c' z := congrArg c' (c.left_inv q.1)
  have i := q.2.self_of_nhds.1
  have w := r2.self_of_nhds.2
  rw [c.left_inv q.1] at w
  rw [w, smul_smul, smul_smul] at e
  have e2 := smul_left_injective ℂ (xNeZeroIsHomogeneousXNotMem.nz i) e
  have f := ((o.xNeZeroIsHomogeneousXNotMem n N p (fun _ => s⁻¹ • D) _ i).2.2.2.2.2.2.2 p' (fun _ => s'⁻¹ • D') (c' ∘ c.symm) r (s'⁻¹ * (b * s))
    (by rw [k]; exact q'.2.self_of_nhds.1) t r1 (r2.mono fun _ a => a.2)).2 (by
      rw [e', smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_assoc]
      congr 2
      field_simp
      linear_combination -e2)
  rw [k] at f
  rw [f, (a4Impl c c' (a1 c hc).1 (a1 c' hc').1 z ⟨q.1, q'.1⟩).2.2.2.1]
  exact congrArg (algebraicIndependentEqZero c c' (c z)) (DFunLike.congr_fun (a3 c (a1 c hc).1 _ (c.map_source q.1)).2.1 _)
end ProjectiveVarieties.Hodge.hMap_94

namespace ProjectiveVarieties.Hodge
theorem etaleCoordinatesElimGtMap : DepConditionSourceData → ProjectiveVarietiesAddSubmonoid → ProjectiveVarietiesCondition_47 := by
  intro o pa σ J J' _ _ p U G G' P comapIffValuation G₁ g f₁ ga hg y m Z ε X ε₁ ψ v μ ν i₀ _ _ _ v₀ _
  have A := pa σ J J' p U G G' P comapIffValuation G₁ g f₁ ga hg y m
  suffices h : ∀ (i : Fin σ.r) (z : Z.M), ∃ w : E σ.n, ∀ x η β (c' : EtaleCoordinates σ.n X.M) p₁ (s : ℂ), ε z = continuousLinearMapProj x →
      ConeEvalCondition_2 (G' y) (elimGt σ.d' G' y v) x η → eval x ((P y).h β) ≠ 0 → SourceChartAtCondition c' → IdealIndRenameBindData (G₁ y) ε₁ c' p₁ (ψ i z) →
      push P g β i (x, y) = s • p₁ (c' (ψ i z)) → chartAtInProof c' (c' (ψ i z)) w =
        evalEqZero_12 p₁ (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c' (ψ i z)) by
    choose w hw using h
    exact ⟨w, fun z i => hw i z⟩
  intro i z
  by_contra n
  have n0 := not_exists.1 n 0
  simp only [not_forall] at n0
  obtain ⟨x, η, β, c, q, s, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, -⟩ := n0
  refine n ⟨toP c (c (ψ i z)) (evalEqZero_12 q (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c (ψ i z))),
    fun x' η' β' c' q' s' b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow phiInProof => ?_⟩
  obtain ⟨a, a0, rfl⟩ := (((o.sourceInProof_3 _ _ (G' y) x).2.2.2.1 a2.1.1).2.2 x' b2Impl.1.1).1 (a1.symm.trans b1Impl)
  obtain ⟨b, rfl⟩ := hMap_94.inlEqMvPolynomial o.sourceInProof_3 i₀.form v₀.1 a0 a2 b2Impl
  obtain ⟨a', b', e, e'⟩ := ((A x a2.1 β i a3).2.2 v η a2.2.1).2 β' a b a0 b3Impl
  rw [ackBound_3] at e e'
  exact hMap_94.starIdentity o a4Impl b4Impl ackBound_2 pointSubmoduleLePow (left_ne_zero_of_smul (ackBound_3.symm.trans_ne (A x a2.1 β i a3).2.1.1))
    (left_ne_zero_of_smul (phiInProof.symm.trans_ne (A _ b2Impl.1 β' i b3Impl).2.1.1)) (phiInProof.symm.trans e) e'
end ProjectiveVarieties.Hodge
