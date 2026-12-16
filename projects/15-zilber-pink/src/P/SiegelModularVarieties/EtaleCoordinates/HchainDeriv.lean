import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.ConstantZero2
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelModularVarieties.SequenceOfBlowupsCondition

private lemma matrixIdentity_1144 {n : Type} [Fintype n] [DecidableEq n]
    (f : Module.Dual ℂ (Matrix n n ℂ)) (M : Matrix n n ℂ) :
    f M = ∑ p, ∑ q, f (Matrix.single p q 1) * M p q := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [show Matrix.single p q (M p q) = M p q • Matrix.single p q (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

private lemma mMemS {n : Type} [Fintype n] (S : Submodule ℂ (Matrix n n ℂ))
    (M : Matrix n n ℂ) (h : ∀ f : Module.Dual ℂ (Matrix n n ℂ), (∀ x ∈ S, f x = 0) → f M = 0) :
    M ∈ S := by
  by_contra hM
  obtain ⟨f, hf, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hM inferInstance
  refine hf (h f fun x hx => ?_)
  have hx' : f x ∈ S.map f := Submodule.mem_map_of_mem hx
  rwa [hS, Submodule.mem_bot] at hx'

private lemma analyticOnNhdGt_14 {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (F : (d → ℂ) → Matrix n n ℂ) (s : Set (d → ℂ)) (hF : AnalyticOnNhdMatrixCondition ℂ F s)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : AnalyticOnNhd ℂ (fun w => f (F w)) s := by
  have e : (fun w => f (F w)) = fun w => ∑ p, ∑ q, f (Matrix.single p q 1) * F w p q :=
    funext fun w => matrixIdentity_1144 f (F w)
  rw [e]
  exact Finset.analyticOnNhd_fun_sum _ fun p _ => Finset.analyticOnNhd_fun_sum _ fun q _ =>
    analyticOnNhd_const.mul (hF p q)

private lemma mvPolynomialMatrixGt {d n : Type} [Fintype n] [DecidableEq n] (h0 : inlInr_2)
    (D : Set (d → ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (hF : ∀ p q, MvPolynomialEvalCondition_11 D fun w => F w p q)
    (f : Module.Dual ℂ (Matrix n n ℂ)) : MvPolynomialEvalCondition_11 D fun w => f (F w) := by
  have h := (h0 (d → ℂ) d D id).1 (n × n) (fun w k => F w k.1 k.2)
    (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q))
    (fun k => hF k.1 k.2)
  have e : (fun w => f (F w)) = fun w => MvPolynomial.eval (fun k : n × n => F w k.1 k.2)
      (∑ p, ∑ q, MvPolynomial.C (f (Matrix.single p q 1)) * MvPolynomial.X (p, q)) := by
    funext w
    rw [matrixIdentity_1144 f (F w)]
    simp [map_sum]
  unfold MvPolynomialEvalCondition_11
  rw [e]
  exact h

private lemma sMembership_42 {d n : Type} [Fintype d] [Fintype n] [DecidableEq n]
    (S : Submodule ℂ (Matrix n n ℂ)) (F : (d → ℂ) → Matrix n n ℂ) (w v : d → ℂ)
    (hF : AnalyticOnNhdMatrixCondition ℂ F {w}) (hS : ∀ᶠ y in 𝓝 w, F y ∈ S) : matrixInProof_35 ℂ F w v ∈ S := by
  refine mMemS S _ fun f hf => ?_
  have hd : ∀ p q, HasFDerivAt (fun y => F y p q) (fderiv ℂ (fun y => F y p q) w) w :=
    fun p q => ((hF p q) w rfl).differentiableAt.hasFDerivAt
  have hsum : HasFDerivAt (fun y => f (F y))
      (∑ p, ∑ q, f (Matrix.single p q 1) • fderiv ℂ (fun y => F y p q) w) w := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      HasFDerivAt.fun_sum (u := Finset.univ) fun q _ => (hd p q).const_mul (f (Matrix.single p q 1))
    convert h using 1
    funext y
    exact matrixIdentity_1144 f (F y)
  have hzeroImpl : HasFDerivAt (fun y => f (F y)) (0 : (d → ℂ) →L[ℂ] ℂ) w :=
    (hasFDerivAt_const 0 w).congr_of_eventuallyEq (hS.mono fun y hy => hf _ hy)
  have h2 := congrArg (fun L : (d → ℂ) →L[ℂ] ℂ => L v) (hsum.unique hzeroImpl)
  rw [matrixIdentity_1144]
  simpa [matrixInProof_35] using h2

private lemma submoduleSpanInProof_46 {n : Type} [Fintype n] (s : Set (Matrix n n ℂ))
    (h : ∀ x ∈ s, ∀ y ∈ s, x * y - y * x ∈ Submodule.span ℂ s) : SubmoduleSubmonoidMatrixCondition_5 (Submodule.span ℂ s) := by
  have h1 : ∀ x ∈ s, ∀ y ∈ Submodule.span ℂ s, x * y - y * x ∈ Submodule.span ℂ s := by
    intro x hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ hy hz =>
      convert add_mem hy hz using 1
      noncomm_ring
    | smul r y _ hy =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ r hy
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx => exact h1 x hx y hy
  | zero => simp
  | add x z _ _ hx hz =>
    convert add_mem hx hz using 1
    noncomm_ring
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ r hx

theorem hchainDeriv : InlInrSubmoduleMatrixCondition_2 := by
  intro h0 h1 hA hB hC d n _ _ _ _ c a Δ D subgroupSubgroupEquiv_5 hc hdetImpl honeImpl hClosedIdentity_4
  obtain ⟨hom, hMC, hchain⟩ := hA d n c D subgroupSubgroupEquiv_5.isOpenInProof hc hdetImpl
  have hLogBound_36 : ∀ u ∈ Δ, ∑ i, deriv (fun t => a t i) u • subringIdentity c i (a u) = 0 := by
    intro u hu
    have e := hchain a u (subgroupSubgroupEquiv_5.analyticAtGtPolynomial u hu) (subgroupSubgroupEquiv_5.maps hu)
    rw [honeImpl u hu, mul_one] at e
    rw [← e]
    ext p q
    have hc1 : (fun t => c (a t) p q) =ᶠ[𝓝 u] fun _ => (1 : Matrix n n ℂ) p q :=
      Filter.eventually_of_mem (subgroupSubgroupEquiv_5.isOpen.mem_nhds hu) fun t ht => congrFun (congrFun (honeImpl t ht) p) q
    simp only [matrixInProof_35, Matrix.of_apply, Matrix.zero_apply]
    rw [hc1.fderiv_eq]
    simp
  obtain ⟨primrecGtUnpair, hu2, K, μ, hμ, logHeightLeFinrank⟩ := hB d n (subringIdentity c) a Δ D subgroupSubgroupEquiv_5 hom hClosedIdentity_4
  have hw2Impl : a primrecGtUnpair ∈ D := subgroupSubgroupEquiv_5.maps hu2
  have hΔ : ∀ᶠ u in 𝓝 primrecGtUnpair, u ∈ Δ := subgroupSubgroupEquiv_5.isOpen.mem_nhds hu2
  have valuationAlgebraMap_5 : ∀ᶠ u in 𝓝 primrecGtUnpair, ∀ j, subringIdentity c j (a u) ∈
      Submodule.span ℂ (Set.range fun i => subringIdentity c i (a primrecGtUnpair)) := by
    refine hC d n (subringIdentity c) a primrecGtUnpair K μ (subgroupSubgroupEquiv_5.analyticAtGtPolynomial primrecGtUnpair hu2)
      (fun i p q => (hom i p q).mono (Set.singleton_subset_iff.2 hw2Impl)) hμ logHeightLeFinrank ?_
    filter_upwards [hΔ] with u hu
    refine ⟨hLogBound_36 u hu, fun j => ?_⟩
    have hmcImpl := hMC (a u) (subgroupSubgroupEquiv_5.maps hu)
    calc ∑ i, deriv (fun t => a t i) u •
          (matrixInProof_35 ℂ (subringIdentity c j) (a u) (Pi.single i 1) - matrixInProof_35 ℂ (subringIdentity c i) (a u) (Pi.single j 1))
        = ∑ i, deriv (fun t => a t i) u •
          (subringIdentity c i (a u) * subringIdentity c j (a u) - subringIdentity c j (a u) * subringIdentity c i (a u)) :=
          Finset.sum_congr rfl fun i _ => by rw [hmcImpl i j]
      _ = (∑ i, deriv (fun t => a t i) u • subringIdentity c i (a u)) * subringIdentity c j (a u) -
          subringIdentity c j (a u) * ∑ i, deriv (fun t => a t i) u • subringIdentity c i (a u) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_sub, smul_mul_assoc, mul_smul_comm]
      _ = 0 := by rw [hLogBound_36 u hu, zero_mul, mul_zero, sub_zero]
  have hallImpl : ∀ w ∈ D, ∀ j, subringIdentity c j w ∈ Submodule.span ℂ (Set.range fun i => subringIdentity c i (a primrecGtUnpair)) := by
    intro w hw j
    refine mMemS _ _ fun f hf => ?_
    refine (h1 d).1 D (fun w => f (subringIdentity c j w)) a primrecGtUnpair subgroupSubgroupEquiv_5.isOpenInProof subgroupSubgroupEquiv_5.conv.isPreconnected
      (analyticOnNhdGt_14 (subringIdentity c j) D (hom j) f) (mvPolynomialMatrixGt h0 D (subringIdentity c j) (hClosedIdentity_4 j) f)
      (subgroupSubgroupEquiv_5.ind primrecGtUnpair hu2) ?_ w hw
    filter_upwards [valuationAlgebraMap_5, hΔ] with u hn hu
    exact ⟨subgroupSubgroupEquiv_5.maps hu, hf _ (hn j)⟩
  have hderImpl : ∀ i j, matrixInProof_35 ℂ (subringIdentity c j) (a primrecGtUnpair) (Pi.single i 1) ∈
      Submodule.span ℂ (Set.range fun i => subringIdentity c i (a primrecGtUnpair)) := fun i j =>
    sMembership_42 _ _ _ _ (fun p q => (hom j p q).mono (Set.singleton_subset_iff.2 hw2Impl))
      (Filter.eventually_of_mem (subgroupSubgroupEquiv_5.isOpenInProof.mem_nhds hw2Impl) fun y hy => hallImpl y hy j)
  refine ⟨primrecGtUnpair, hu2, hLogBound_36 primrecGtUnpair hu2, submoduleSpanInProof_46 _ ?_, hallImpl⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [← hMC _ hw2Impl i j]
  exact sub_mem (hderImpl i j) (hderImpl j i)

end SiegelModularVarieties.SequenceOfBlowupsCondition
