import P.MilnorWoodMethod.GenericSimpleBranching.CentralTransport
import P.MilnorWoodMethod.GenericSimpleBranching.SingleIdentityHgood2

noncomputable section

open Set Filter Topology Metric

namespace Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
open GenusImpl

private def subalgebraInProof_255 (l : ModelCondition) {X : Type} [TopologicalSpace X] {m : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X m)
    (hU : U.MvPolynomialEvalCondition) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | Continuous f ∧ U.MvPolynomialEvalCondition_3 f}
  mul_mem' := fun hf hg => ⟨hf.1.mul hg.1, ((l.detIdentityZeroLeOne m X U hU).2.1 _ _ hf.2 hg.2).2⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, ((l.detIdentityZeroLeOne m X U hU).2.1 _ _ hf.2 hg.2).1⟩
  algebraMap_mem' := fun c => ⟨continuous_const, by
    have hc := (l.detIdentityZeroLeOne m X U hU).1 (MvPolynomial.C c)
    simp only [MvPolynomial.eval_C] at hc
    exact hc⟩

theorem singleIdentityHgood : ArithmeticCondition_172 := by
  intro l al singleIdentity differentiableOnGtEval mm subInProof_11 mapDomainEqDegree g n R _ _ _ _ M hg hM hs hinj
  have hd : (4 * g + 3) + 2 + 1 = 2 * g + (2 * g + 6) := by ring
  obtain ⟨a, a', h, hh, hgood⟩ := subInProof_11 g n (2 * g + 6) ((4 * g + 3) + 2) R M hM hs hinj le_rfl hd
  refine ⟨h, hh, fun m X _ U ρ ψ θ hρ relsInProof hU hmodImpl matrixMembership_12 => ?_⟩
  let S := subalgebraInProof_255 l U hU.1
  have hS : ∀ r : R, (fun x => ρ x r) ∈ S := fun r => ⟨hρ r, hmodImpl r⟩
  have hvalImpl : ∀ x, (M.map (ρ x)).IsAdmissibleImpl := fun x =>
    ⟨((singleIdentity.leadingInProof g R M.toMvPolynomialPolynomialConstBallData hM.1).2.2.2.2 ℂ (ρ x)).1,
      fun i => ((singleIdentity.points R g M.toMvPolynomialPolynomialConstBallData hM.1).2 _ (hM.2 i)).2.2.2.2.1 ℂ (ρ x) |>.1⟩
  obtain ⟨y, _, _, hy₁, hy₂, hOneStrictBound_7, hy⟩ := differentiableOnGtEval g n (2 * g + 6) ((4 * g + 3) + 2) X S M.cardLeDistBound (fun x => M.map (ρ x))
    (fun _ j => a j) (fun _ j => a' j) (by omega) (by omega) hd (fun x => ⟨hvalImpl x, rfl⟩)
    (fun q => by rcases q with ⟨j, w⟩ | ⟨i, j⟩ <;> exact hS _) (fun _ => S.algebraMap_mem _)
    fun _ => S.algebraMap_mem _
  have hElim : ∀ x, ShiftValueCondition (M.map (ρ x)) (fun j => a j) (fun j => a' j) (y x) := fun x => ((hy x).1 _).2 rfl
  have hyg : ∀ x, (y x).ValuationCondition ∧ Function.Injective fun i => ((y x).2 i).2 := fun x => hgood (ρ x) (y x) (relsInProof x) (hElim x)
  refine mapDomainEqDegree m (2 * g + 6) (4 * g + 3) n X U y ψ θ (by omega) (by omega) hU.2.isPreconnected
    (((continuous_pi fun i => (hy₁ i).1).prodMk (continuous_pi fun i => (hy₂ i).1)).prodMk
      (continuous_pi fun i => (hOneStrictBound_7 i).1.1.prodMk (hOneStrictBound_7 i).2.1)) (fun x => (hyg x).1) fun σ hσ => ?_
  have hMeromorphicAtGt := ((al m X U hU.1).1 σ hσ).1
  have hmm := fun N e M' hm hb => mm g n (2 * g + 6) ((4 * g + 3) + 2) N e ((fun x => M.map (ρ x)) ∘ σ) M'
    (fun j => a j) (fun j => a' j) (y ∘ σ) hg (by omega) hd hm hb
    (fun i => ⟨hMeromorphicAtGt _ (hOneStrictBound_7 i).1.2, hMeromorphicAtGt _ (hOneStrictBound_7 i).2.2⟩) fun s => ⟨hvalImpl _, hElim _, hyg _⟩
  obtain ⟨⟨N, e, M', hm, hb, hψ, hθ⟩, hIcoMembership⟩ := matrixMembership_12 σ hσ
  constructor
  · obtain ⟨u, hu, hn⟩ := hmm N e M' hm hb
    exact ⟨N, -e, u, hu, by simpa [neg_div] using hψ, fun he h₀ => hθ (neg_eq_zero.1 he) (hn.1 h₀)⟩
  · intro h₀
    obtain ⟨N, M', hm, hn⟩ := hIcoMembership h₀
    obtain ⟨r, hr, -, hvImpl, -⟩ := hm.2
    have hnb : ¬ (M' 0).notInPrime := fun ⟨T, hT, hpowImpl⟩ =>
      PointedCurveAlgebra.notNotInPrime singleIdentity.arithmeticCondition_3 hg (hvImpl 0 (mem_ball_self hr)).2.1 hn.1
        ⟨T, hT, fun j hj => (hpowImpl j hj).1⟩
    obtain ⟨u, hu, hn'⟩ := hmm N 0 M' hm hnb
    exact ⟨N, u, by simpa using hu, hn'.2 hn⟩

end Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
