import P.MilnorWoodMethod.BranchedCoverFunctions.AnalyticAtGtUniv
import P.MilnorWoodMethod.BranchedCoverFunctions.BijOnIsOpenImage
import P.MilnorWoodMethod.FiberDiscriminants.Subst

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic.MilnorWood.FormsL2Norm.EventuallyImpDistribLeftMetricTheory
open BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

variable {B : Type} [TopologicalSpace B] {k d : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData B 1} {u : B → ComputableIrreducibleCondition k d} {Δ : MvPolynomial (Fin 2) ℂ}
  {O : Set (Space 2)} {O₁ : Set (Space 1)} {σ : Fin U.asIdealEqP → Space 1 → B} {g : Fin U.asIdealEqP → Fin k → Space 2 → ℂ}

structure CommGroupTopologicalSpaceOpenData (u : B → ComputableIrreducibleCondition k d) (Δ : MvPolynomial (Fin 2) ℂ) (O : Set (Space 2)) (O₁ : Set (Space 1))
    (σ : Fin U.asIdealEqP → Space 1 → B) (g : Fin U.asIdealEqP → Fin k → Space 2 → ℂ) : Prop where
  isOpen : IsOpen O
  framePreMembership : ∀ ζ ∈ O, algebraMapIdentity ζ ∈ O₁
  eval_ne : ∀ ζ ∈ O, MvPolynomial.eval ζ Δ ≠ 0
  fderivIdentity_2 : ∀ i, U.IsOpenDifferentiableOnCondition O₁ (σ i)
  bijOn : ∀ v ∈ O₁, BijOn (fun i => σ i v) univ (U.detLogIff v)
  roots : ∀ i, ∀ ζ ∈ O, BijOn (fun j => g i j ζ) univ {Y | ((u (σ i (algebraMapIdentity ζ))).F (ζ 1)).IsRoot Y}
  differentiableOn : ∀ i j, DifferentiableOn ℂ (g i j) O

def evalDistinctEqComapSubmodule (σ : Fin U.asIdealEqP → Space 1 → B) (g : Fin U.asIdealEqP → Fin k → Space 2 → ℂ) (a : Fin U.asIdealEqP × Fin k)
    (ζ : Space 2) : B × ℂ × ℂ := (σ a.1 (algebraMapIdentity ζ), ζ 1, g a.1 a.2 ζ)

theorem analyticAtGtEval_4 (l : ModelCondition) (hu : ∀ p, U.OpensDifferentiableAtToMulData fun x => (u x).1 p) {τ : Space 1 → B} (hτ : U.IsOpenDifferentiableOnCondition O₁ τ)
    {ξ : Space 2} (hξ : algebraMapIdentity ξ ∈ O₁) (Y : ℂ) :
    AnalyticAt ℂ (fun v : Space 2 × ℂ => ((u (τ (algebraMapIdentity v.1))).F (v.1 1)).eval v.2) (ξ, Y) := by
  have h1 : AnalyticAt ℂ (fun v : Space 2 × ℂ => v.1 1) (ξ, Y) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt ξ).comp_of_eq analyticAt_fst rfl
  have h2 : ∀ p, AnalyticAt ℂ (fun v : Space 2 × ℂ => (u (τ (algebraMapIdentity v.1))).1 p) (ξ, Y) := fun p =>
    (((l.locInProof_2.subalgebraBall 1 O₁ hτ.1).1 _ (hu p O₁ τ hτ)).1 _ hξ).comp_of_eq
      ((analyticAtInProof_24 ξ).comp_of_eq analyticAt_fst rfl) rfl
  simp only [ComputableIrreducibleCondition.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul]
  exact ((analyticAt_snd.pow _).sub (h1.pow _)).add (Finset.analyticAt_fun_sum _ fun p _ =>
    ((h2 p).mul (h1.pow _)).mul (analyticAt_snd.pow _))

theorem existsSpace (l : ModelCondition) (hk : 0 < k) (hU : U.MvPolynomialEvalCondition) (hu : ∀ p, U.OpensDifferentiableAtToMulData fun x => (u x).1 p)
    (hΔ : SpaceMvPolynomialCondition_4 U u Δ) {ξ : Space 2} (hξ : MvPolynomial.eval ξ Δ ≠ 0) :
    ∃ O O₁, ∃ (σ : Fin U.asIdealEqP → Space 1 → B) (g : Fin U.asIdealEqP → Fin k → Space 2 → ℂ), ξ ∈ O ∧ CommGroupTopologicalSpaceOpenData u Δ O O₁ σ g := by
  obtain ⟨h0, hs⟩ := hΔ ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := ballMembership l.fderivIdentity_2 hU h0
  have hm := mem_ball_self (x := algebraMapIdentity ξ) hr
  choose g hg hroots using fun i => analyticAtGtUniv (P := fun ζ => (u (σ i (algebraMapIdentity ζ))).F (ζ 1))
    (analyticAtGtEval_4 l hu (h1 i) hm) (fun ζ => PointedCurveAlgebra.monicEqK hk _ _) (fun ζ => PointedCurveAlgebra.natDegreeEqK hk _ _)
    (hs _ ((h2 _ hm).mapsTo (mem_univ i)))
  obtain ⟨O, hO, hopen, hValuationIdentity_10⟩ := _root_.eventually_nhds_iff.1
    ((continuousInProof_23.continuousAt.eventually (ball_mem_nhds _ hr)).and
      (((isOpenDistinct Δ).eventually_mem hξ).and ((eventually_all.2 hroots).and
        (eventually_all.2 fun i => eventually_all.2 fun j => (hg i j).eventually_analyticAt))))
  exact ⟨O, _, σ, g, hValuationIdentity_10, hopen, fun ζ h => (hO ζ h).1, fun ζ h => (hO ζ h).2.1, h1, h2,
    fun i ζ h => (hO ζ h).2.2.1 i, fun i j ζ h => ((hO ζ h).2.2.2 i j).differentiableAt.differentiableWithinAt⟩

omit [TopologicalSpace B] in
theorem vIdentityEq (z : B × ℂ × ℂ) : algebraMapIdentity ((mvPolynomialEval_15 U u Δ).p z) = U.p z.1 := vIdentity_13 _ _

theorem continuousOnInProof (l : ModelCondition) (hU : U.MvPolynomialEvalCondition) : ContinuousOn (mvPolynomialEval_15 U u Δ).p (mvPolynomialEval_15 U u Δ).Ω := by
  have h : ContinuousOn (fun z : B × ℂ × ℂ => U.p z.1) (mvPolynomialEval_15 U u Δ).Ω :=
    (l.fderivIdentity_2 1 B U hU).1.comp continuous_fst.continuousOn fun z hz => hz.1
  exact continuousOn_pi.2 (Fin.forall_fin_two.2
    ⟨continuousOn_pi.1 h 0, (continuous_fst.comp continuous_snd).continuousOn⟩)

namespace CommGroupTopologicalSpaceOpenData

theorem forallFinTwoFderivIdentityEq (h : CommGroupTopologicalSpaceOpenData u Δ O O₁ σ g) (a : Fin U.asIdealEqP × Fin k) {ζ : Space 2} (hζ : ζ ∈ O) :
    (mvPolynomialEval_15 U u Δ).p (evalDistinctEqComapSubmodule σ g a ζ) = ζ :=
  funext (Fin.forall_fin_two.2 ⟨congrFun ((h.fderivIdentity_2 a.1).2.2 _ (h.framePreMembership ζ hζ)).2 0, rfl⟩)

theorem submoduleInProof_403 (h : CommGroupTopologicalSpaceOpenData u Δ O O₁ σ g) (a : Fin U.asIdealEqP × Fin k) : (mvPolynomialEval_15 U u Δ).IsOpenDifferentiableOnCondition O (evalDistinctEqComapSubmodule σ g a) := by
  refine ⟨h.isOpen, ((h.fderivIdentity_2 a.1).2.1.comp continuousInProof_23.continuousOn h.framePreMembership).prodMk
    ((continuous_apply 1).continuousOn.prodMk (h.differentiableOn _ _).continuousOn), fun ζ hζ =>
      ⟨⟨((h.fderivIdentity_2 a.1).2.2 _ (h.framePreMembership ζ hζ)).1, ?_, (h.roots a.1 ζ hζ).mapsTo (mem_univ a.2)⟩, h.forallFinTwoFderivIdentityEq a hζ⟩⟩
  exact (congrArg (MvPolynomial.eval · Δ) (h.forallFinTwoFderivIdentityEq a hζ)).trans_ne (h.eval_ne ζ hζ)

theorem zIdentity_76 (h : CommGroupTopologicalSpaceOpenData u Δ O O₁ σ g) {z : B × ℂ × ℂ} (hz : z ∈ (mvPolynomialEval_15 U u Δ).Ω)
    (hO : (mvPolynomialEval_15 U u Δ).p z ∈ O) {i : Fin U.asIdealEqP} (hi : σ i (U.p z.1) = z.1) :
    ∃ j, evalDistinctEqComapSubmodule σ g (i, j) ((mvPolynomialEval_15 U u Δ).p z) = z := by
  obtain ⟨j, -, hj⟩ := (h.roots i _ hO).surjOn (show z.2.2 ∈ _ by
    rw [mem_ofPred_eq, vIdentityEq, hi]
    exact hz.2.2)
  exact ⟨j, Prod.ext ((congrArg (σ i) (vIdentityEq z)).trans hi) (Prod.ext rfl hj)⟩

theorem bijOnGtUniv (h : CommGroupTopologicalSpaceOpenData u Δ O O₁ σ g) {ζ : Space 2} (hζ : ζ ∈ O) :
    BijOn (fun a => evalDistinctEqComapSubmodule σ g a ζ) univ ((mvPolynomialEval_15 U u Δ).detLogIff ζ) := by
  refine ⟨fun a _ => (h.submoduleInProof_403 a).2.2 ζ hζ, ?_, ?_⟩
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - e
    obtain rfl : i = i' := (h.bijOn _ (h.framePreMembership ζ hζ)).injOn (mem_univ i) (mem_univ i') (congrArg Prod.fst e)
    rw [(h.roots i ζ hζ).injOn (mem_univ j) (mem_univ j') (congrArg (fun z => z.2.2) e)]
  · rintro z ⟨hz, rfl⟩
    have hb := h.framePreMembership _ hζ
    rw [vIdentityEq] at hb
    obtain ⟨i, -, hi⟩ := (h.bijOn _ hb).surjOn (show z.1 ∈ U.detLogIff (U.p z.1) from ⟨hz.1, rfl⟩)
    obtain ⟨j, hj⟩ := h.zIdentity_76 hz hζ hi
    exact ⟨(i, j), mem_univ _, hj⟩

theorem zIdentity_56 (h : CommGroupTopologicalSpaceOpenData u Δ O O₁ σ g) (l : ModelCondition) (hU : U.MvPolynomialEvalCondition) (a : Fin U.asIdealEqP × Fin k)
    {ζ : Space 2} (hζ : ζ ∈ O) :
    ∀ᶠ z in 𝓝[(mvPolynomialEval_15 U u Δ).Ω] (evalDistinctEqComapSubmodule σ g a ζ), evalDistinctEqComapSubmodule σ g a ((mvPolynomialEval_15 U u Δ).p z) = z := by
  obtain ⟨i, j⟩ := a
  have h1 : Tendsto Prod.fst (𝓝[(mvPolynomialEval_15 U u Δ).Ω] (evalDistinctEqComapSubmodule σ g (i, j) ζ)) (𝓝[U.Ω] (σ i (algebraMapIdentity ζ))) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin fun z hz => hz.1
  have h2 : Tendsto (mvPolynomialEval_15 U u Δ).p (𝓝[(mvPolynomialEval_15 U u Δ).Ω] (evalDistinctEqComapSubmodule σ g (i, j) ζ)) (𝓝 ζ) := by
    have := continuousOnInProof l hU _ ((h.submoduleInProof_403 (i, j)).2.2 ζ hζ).1
    rwa [ContinuousWithinAt, h.forallFinTwoFderivIdentityEq _ hζ] at this
  have h3 : ∀ᶠ z in 𝓝[(mvPolynomialEval_15 U u Δ).Ω] (evalDistinctEqComapSubmodule σ g (i, j) ζ), ∀ j', j' ≠ j →
      g i j' ((mvPolynomialEval_15 U u Δ).p z) ≠ z.2.2 := by
    refine eventually_all.2 fun j' => eventually_imp_distrib_left.2 fun hj => ?_
    refine ((((h.differentiableOn i j').continuousOn.continuousAt (h.isOpen.mem_nhds hζ)).tendsto.comp h2).prodMk_nhds
      (continuous_snd.comp continuous_snd).continuousWithinAt).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds fun e => hj ?_)
    exact (h.roots i ζ hζ).injOn (mem_univ j') (mem_univ j) e
  filter_upwards [self_mem_nhdsWithin, h1.eventually ((l.fderivIdentity_2 1 B U hU).2.2.2.1 O₁ _ (h.fderivIdentity_2 i) _ (h.framePreMembership ζ hζ)),
    h2.eventually (h.isOpen.mem_nhds hζ), h3] with z hz hi hO hNeInProof
  obtain ⟨j', hj'⟩ := h.zIdentity_76 hz hO hi
  obtain rfl : j' = j := by_contra fun hj => hNeInProof j' hj (congrArg (fun z => z.2.2) hj')
  exact hj'

end CommGroupTopologicalSpaceOpenData

variable (l : ModelCondition) (hk : 0 < k) (hU : U.MvPolynomialEvalCondition) (hu : ∀ p, U.OpensDifferentiableAtToMulData fun x => (u x).1 p) (hΔ : SpaceMvPolynomialCondition_4 U u Δ)
  (h₀ : Δ ≠ 0)
include l hk hU hu hΔ h₀

theorem continuousOnExistsSpace : (mvPolynomialEval_15 U u Δ).MvPolynomialEvalCondition := by
  refine continuousDomRestrict h₀ (fun z hz => hz.2.1) (continuousOnInProof l hU) fun ξ hξ => ?_
  obtain ⟨O, O₁, σ, g, hValuationIdentity_10, h⟩ := existsSpace l hk hU hu hΔ hξ
  exact ⟨_, inferInstance, O, evalDistinctEqComapSubmodule σ g, h.isOpen, hValuationIdentity_10, h.submoduleInProof_403, fun a ζ hζ => h.zIdentity_56 l hU a hζ,
    fun ζ hζ => h.bijOnGtUniv hζ⟩

theorem fderivIdentityExistsSpace {F : B × ℂ × ℂ → ℂ} (hF : ∀ O O₁ (σ : Fin U.asIdealEqP → Space 1 → B) g a, CommGroupTopologicalSpaceOpenData u Δ O O₁ σ g →
    DifferentiableOn ℂ (F ∘ evalDistinctEqComapSubmodule σ g a) O) : (mvPolynomialEval_15 U u Δ).OpensDifferentiableAtToMulData F := by
  refine ((l.fderivIdentity_2 2 _ _ (continuousOnExistsSpace l hk hU hu hΔ h₀)).2.2.2.2.1 F).2 fun z hz => ?_
  obtain ⟨O, O₁, σ, g, hO, h⟩ := existsSpace l hk hU hu hΔ hz.2.1
  obtain ⟨a, -, ha⟩ := (h.bijOnGtUniv hO).surjOn (show z ∈ _ from ⟨hz, rfl⟩)
  exact ⟨O, evalDistinctEqComapSubmodule σ g a, h.submoduleInProof_403 a, hO, ha, hF O O₁ σ g a h⟩

theorem differentiableOnGt_5 : (mvPolynomialEval_15 U u Δ).OpensDifferentiableAtToMulData fun z => z.2.2 :=
  fderivIdentityExistsSpace l hk hU hu hΔ h₀ fun _ _ _ _ a h => h.differentiableOn a.1 a.2

theorem fderivIdentityAnalyticAtGt {f : B → ℂ} (hf : U.OpensDifferentiableAtToMulData f) : (mvPolynomialEval_15 U u Δ).OpensDifferentiableAtToMulData fun z => f z.1 :=
  fderivIdentityExistsSpace l hk hU hu hΔ h₀ fun _ _ _ _ a h => (hf _ _ (h.fderivIdentity_2 a.1)).comp
    (fun ζ _ => (analyticAtInProof_24 ζ).differentiableAt.differentiableWithinAt) h.framePreMembership

end Arithmetic.MilnorWood.FormsL2Norm.EventuallyImpDistribLeftMetricTheory
