import P.ShafarevichVarieties.CompactComplexManifolds.Regular
import P.ShafarevichVarieties.CompactComplexManifolds.IntegralReInnerProductSpace

set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.Hodge
namespace submonoidCondition_4
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V) {f g : E n → V} {y : E n}
theorem addIdentity_1044 (h : DifferentiableAt ℝ f y) (h' : DifferentiableAt ℝ g y) : G.contDiffAtInProof (f + g) y = G.contDiffAtInProof f y + G.contDiffAtInProof g y := by
  have a : ∀ j, primrecGtEncode j (f + g) y = primrecGtEncode j f y + primrecGtEncode j g y ∧ isPullbackSpec j (f + g) y = isPullbackSpec j f y + isPullbackSpec j g y := fun j => by
    simp only [primrecGtEncode, isPullbackSpec, fderiv_add h h', ContinuousLinearMap.add_apply]
    constructor <;> module
  simp only [NormedAddCommGroupNormedSpaceCond.contDiffAtInProof, NormedAddCommGroupNormedSpaceCond.contDiffAtInProof_3, NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap, (a _).1, (a _).2, map_add, Finset.sum_add_distrib]
  abel
theorem fderivConstSmulContinuousLinearMapEq (c : ℂ) (h : DifferentiableAt ℝ f y) : G.contDiffAtInProof (c • f) y = c • G.contDiffAtInProof f y := by
  have a : ∀ j, primrecGtEncode j (c • f) y = c • primrecGtEncode j f y ∧ isPullbackSpec j (c • f) y = c • isPullbackSpec j f y := fun j => by
    simp only [primrecGtEncode, isPullbackSpec, fderiv_const_smul h c, ContinuousLinearMap.smul_apply]
    constructor <;> module
  simp only [NormedAddCommGroupNormedSpaceCond.contDiffAtInProof, NormedAddCommGroupNormedSpaceCond.contDiffAtInProof_3, NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap, (a _).1, (a _).2, map_smul, smul_add, Finset.smul_sum]
end submonoidCondition_4

theorem integralIdentityAddBoundMap : MvPolynomialEvalCondition_2 → SubmonoidCondition_5 → NormedAddCommGroupInnerProduct_3 := by
  intro K integralIdentity n V _ _ _ G Z
  obtain ⟨μ, hμ⟩ := integralIdentity n Z
  have := hμ.1
  have := hμ.2.1
  obtain ⟨-, r2, addBound, -⟩ := K.D2 n V G Z
  obtain ⟨-, t2, -, univPiFinset, -⟩ := K.MatrixIntermediateFieldCondition_2 n V G Z
  have sc : ∀ x : Z.M, SourceChartAtCondition_2 (chartAt (E n) x) := fun x => ((K.D1 n Z).1 _ (Z.differentiableAtGtTop x)).1
  have smImpl : ∀ u : Z.M → V, SourceContDiffAtCondition_2 (G.rep u) ↔ ∀ x, ContDiffAt ℝ ∞ (G.rep u (chartAt (E n) x)) (chartAt (E n) x x) := fun u =>
    ⟨fun h x => ((addBound u h).2 _ (sc x) _ (mem_chart_target _ x)).1, fun h => r2 u fun x => ⟨_, sc x, mem_chart_source _ x, h x⟩⟩
  have aevalMemSubmodule : ∀ (u v : Z.M → V) c, G.rep (u + v) c = G.rep u c + G.rep v c := fun u v c => funext fun y => map_add (G.Γ (toP c y)) _ _
  have submoduleInProof_2 : ∀ (a : ℂ) (u : Z.M → V) c, G.rep (a • u) c = a • G.rep u c := fun a u c => funext fun y => map_smul (G.Γ (toP c y)) _ _
  let W : Submodule ℂ (Z.M → V) :=
    { carrier := {u | SourceContDiffAtCondition_2 (G.rep u)}
      add_mem' := fun {u v} p q => (smImpl _).2 fun x => by rw [aevalMemSubmodule]; exact ((smImpl u).1 p x).add ((smImpl v).1 q x)
      zero_mem' := (smImpl _).2 fun x => contDiffAt_const.congr_of_eventuallyEq (.of_forall fun y => map_zero (G.Γ (toP _ y)))
      smul_mem' := fun a u p => (smImpl _).2 fun x => by rw [submoduleInProof_2]; exact ((smImpl u).1 p x).const_smul a }
  have differentiableOnGtEval : ∀ (u : W) x, DifferentiableAt ℝ (G.rep u.1 (chartAt (E n) x)) (chartAt (E n) x x) := fun u x =>
    ((smImpl _).1 u.2 x).differentiableAt (by simp)
  let d : W →ₗ[ℂ] W :=
    { toFun := fun u => ⟨G.matrixInProof_35 u.1, (addBound _ u.2).1⟩
      map_add' := fun u v => Subtype.ext (funext fun x => (congrArg (G.contDiffAtInProof · _) (aevalMemSubmodule u.1 v.1 _)).trans (submonoidCondition_4.addIdentity_1044 G (differentiableOnGtEval u x) (differentiableOnGtEval v x)))
      map_smul' := fun a u => Subtype.ext (funext fun x => (congrArg (G.contDiffAtInProof · _) (submoduleInProof_2 a u.1 _)).trans (submonoidCondition_4.fderivConstSmulContinuousLinearMapEq G a (differentiableOnGtEval u x))) }
  have sg : ∀ u : Z.M → V, SourceContDiffAtCondition_2 (G.rep u) → SourceContDiffAtCondition_2 (G.rep fun x => G.σ (Z.g x) (u x)) := fun u p => (smImpl _).2 fun x =>
    (submonoidCondition_4.eNNRealIdentity (((t2 _ (sc x) _ (mem_chart_target _ x)).1 _).1 (univPiFinset (fun x => G.σ (Z.g x)) (by simp))) ((smImpl u).1 p x)).congr_of_eventuallyEq
      (eventually_of_mem (chart_target_mem_nhds _ x) fun y m => ((t2 _ (sc x) y m).1 fun x => G.σ (Z.g x)).2.1 u)
  have dt : ∀ x, ∃ r : ℝ, 0 < r ∧ (Z.g x).det = r := fun x =>
    ⟨_, (Complex.pos_iff.1 (Z.pos x).det_pos).1, Complex.ext rfl (Complex.pos_iff.1 (Z.pos x).det_pos).2.symm⟩
  obtain ⟨S, _, _, e, he⟩ := submonoidCondition_4.ex μ W (fun x u v => G.q u (G.σ (Z.g x) v) / (Z.g x).det) (fun x u u' v => by simp [add_div])
    (fun x c u v => by simp [mul_div_assoc]) (fun x u v => by
      obtain ⟨r, -, q⟩ := dt x
      rw [map_div₀, G.hStarRingEndIdentity, (K.AddValuationCondition n V G _ (Z.pos x)).2.1, q, Complex.conj_ofReal]) (fun x u u0 => by
      obtain ⟨r, tendstoGtAtTop, q⟩ := dt x
      rw [q, Complex.div_ofReal_re]
      exact div_pos ((K.AddValuationCondition n V G _ (Z.pos x)).2.2.1 u u0) tendstoGtAtTop) fun s p s' p' => ((K.hMap_37 n V G Z).1 s _ p (sg s' p')).1
  exact ⟨{ μ := μ, integralIdentity := hμ, S := S, ι := W.subtype ∘ₗ e.toLinearMap, inj := Subtype.val_injective.comp e.injective
           range := fun u => ⟨fun ⟨s, q⟩ => q ▸ (e s).2, fun p => ⟨e.symm ⟨u, p⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
           inner := he, d := e.symm.toLinearMap ∘ₗ d ∘ₗ e.toLinearMap
           d_eq := fun s => congrArg Subtype.val (e.apply_symm_apply (d (e s))) }⟩

end ProjectiveVarieties.Hodge
