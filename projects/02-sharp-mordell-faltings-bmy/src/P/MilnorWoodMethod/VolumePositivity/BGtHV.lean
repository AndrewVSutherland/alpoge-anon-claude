import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space detIdentity)

variable {X : Type} {n : ℕ}

private lemma oneLeDetIdentity (v : Space n) : 1 ≤ 1 + detIdentity v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

private lemma normLeDetIdentity_3 (v : Space n) (i : Fin n) : ‖v i‖ ≤ 1 + detIdentity v := by
  have h : ‖v i‖ ^ 2 ≤ detIdentity v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  nlinarith [sq_nonneg (‖v i‖ - 1), norm_nonneg (v i)]

private lemma evalLeMultiset (Q : MvPolynomial (Fin n) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : Space n, ‖MvPolynomial.eval ξ Q‖ ≤ K * (1 + detIdentity ξ) ^ Q.totalDegree := by
  refine ⟨∑ m ∈ Q.support, ‖Q.coeff m‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ξ i ^ m i‖ ≤ ∏ i, (1 + detIdentity ξ) ^ m i := by
        gcongr with i
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (normLeDetIdentity_3 ξ i) _
    _ = (1 + detIdentity ξ) ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + detIdentity ξ) ^ Q.totalDegree := by
        refine pow_le_pow_right₀ (oneLeDetIdentity ξ) ?_
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private def OpensCondition (W : SpaceMvPolynomialIsCoveringMapOnData X n) (φ : X → ℝ) : Prop :=
  ∃ (a b : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ∈ W.Ω,
    ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x ≤ C * (1 + detIdentity (W.p x)) ^ b

private lemma OpensCondition.mono {W : SpaceMvPolynomialIsCoveringMapOnData X n} {φ ψ : X → ℝ} (hφ : OpensCondition W φ)
    (h : ∀ x ∈ W.Ω, ψ x ≤ φ x) : OpensCondition W ψ := by
  obtain ⟨a, b, C, hC0Impl, hC⟩ := hφ
  exact ⟨a, b, C, hC0Impl, fun x hx =>
    (mul_le_mul_of_nonneg_left (h x hx) (pow_nonneg (norm_nonneg _) _)).trans (hC x hx)⟩

private lemma OpensCondition.const (W : SpaceMvPolynomialIsCoveringMapOnData X n) {c : ℝ} (hc : 0 ≤ c) :
    OpensCondition W fun _ => c :=
  ⟨0, 0, c, hc, fun x _ => by simp⟩

private lemma OpensCondition.mul {W : SpaceMvPolynomialIsCoveringMapOnData X n} {φ ψ : X → ℝ} (hφ : OpensCondition W φ)
    (hψ : OpensCondition W ψ) (finsuppSingle_54 : ∀ x ∈ W.Ω, 0 ≤ ψ x) : OpensCondition W fun x => φ x * ψ x := by
  obtain ⟨a, b, C, hC0Impl, hC⟩ := hφ
  obtain ⟨a', b', C', hAlgebraMapNeMapZero, hC'⟩ := hψ
  refine ⟨a + a', b + b', C * C', mul_nonneg hC0Impl hAlgebraMapNeMapZero, fun x hx => ?_⟩
  have hs := zero_le_one.trans (oneLeDetIdentity (W.p x))
  calc ‖MvPolynomial.eval (W.p x) W.Δ‖ ^ (a + a') * (φ x * ψ x)
        = (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a * φ x) * (‖MvPolynomial.eval (W.p x) W.Δ‖ ^ a' * ψ x) := by
          ring
    _ ≤ (C * (1 + detIdentity (W.p x)) ^ b) * (C' * (1 + detIdentity (W.p x)) ^ b') :=
        mul_le_mul (hC x hx) (hC' x hx) (mul_nonneg (pow_nonneg (norm_nonneg _) _) (finsuppSingle_54 x hx))
          (mul_nonneg hC0Impl (pow_nonneg hs _))
    _ = C * C' * (1 + detIdentity (W.p x)) ^ (b + b') := by ring

private lemma OpensCondition.pow {W : SpaceMvPolynomialIsCoveringMapOnData X n} {φ : X → ℝ} (hφ : OpensCondition W φ)
    (hConstantCoeffEqZero : ∀ x ∈ W.Ω, 0 ≤ φ x) (k : ℕ) : OpensCondition W fun x => φ x ^ k := by
  induction k with
  | zero => exact OpensCondition.mono (OpensCondition.const W zero_le_one) fun x _ => by simp
  | succ k ih =>
    exact OpensCondition.mono (OpensCondition.mul ih hφ hConstantCoeffEqZero) fun x _ => le_of_eq (pow_succ _ _)

private lemma OpensCondition.add {W : SpaceMvPolynomialIsCoveringMapOnData X n} {φ ψ : X → ℝ} (hφ : OpensCondition W φ)
    (hψ : OpensCondition W ψ) : OpensCondition W fun x => φ x + ψ x := by
  obtain ⟨K, hK0, hK⟩ := evalLeMultiset W.Δ
  obtain ⟨a, b, C, hC0Impl, hC⟩ := hφ
  obtain ⟨a', b', C', hAlgebraMapNeMapZero, hC'⟩ := hψ
  refine ⟨a + a', W.Δ.totalDegree * (a + a') + b + b', K ^ a' * C + K ^ a * C', by positivity,
    fun x hx => ?_⟩
  have hs := oneLeDetIdentity (W.p x)
  have hs0 : 0 ≤ 1 + detIdentity (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + detIdentity (W.p x)
  set d := W.Δ.totalDegree
  have e1 : D ^ a' * (D ^ a * φ x) ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
    calc D ^ a' * (D ^ a * φ x) ≤ D ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a' * (C * s ^ b) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg hC0Impl (pow_nonneg hs0 _))
      _ = K ^ a' * C * s ^ (d * a' + b) := by ring
      _ ≤ K ^ a' * C * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) hC0Impl)
  have e2 : D ^ a * (D ^ a' * ψ x) ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
    calc D ^ a * (D ^ a' * ψ x) ≤ D ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_left (hC' x hx) (pow_nonneg hD0 _)
      _ ≤ (K * s ^ d) ^ a * (C' * s ^ b') :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg hAlgebraMapNeMapZero (pow_nonneg hs0 _))
      _ = K ^ a * C' * s ^ (d * a + b') := by ring
      _ ≤ K ^ a * C' * s ^ (d * (a + a') + b + b') :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
            (mul_nonneg (pow_nonneg hK0 _) hAlgebraMapNeMapZero)
  calc D ^ (a + a') * (φ x + ψ x) = D ^ a' * (D ^ a * φ x) + D ^ a * (D ^ a' * ψ x) := by ring
    _ ≤ _ := by linarith

private lemma OpensCondition.mprInProof {W : SpaceMvPolynomialIsCoveringMapOnData X n} {ι : Type} (s : Finset ι) (φ : ι → X → ℝ)
    (h : ∀ i ∈ s, OpensCondition W (φ i)) : OpensCondition W fun x => ∑ i ∈ s, φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact OpensCondition.mono (OpensCondition.const W le_rfl) fun x _ => by simp
  | insert i s hi ih =>
    refine OpensCondition.mono (OpensCondition.add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) fun x _ => le_of_eq ?_
    rw [Finset.sum_insert hi]

variable [TopologicalSpace X]

private lemma OpensCondition.opensConditionGtNorm {W : SpaceMvPolynomialIsCoveringMapOnData X n} {g : X → ℂ} (hg : W.MvPolynomialEvalCondition_3 g) :
    OpensCondition W fun x => ‖g x‖ := by
  obtain ⟨a, C, hC⟩ := hg.2
  refine ⟨a, a * (W.Δ.totalDegree + 1), max C 0, le_max_right _ _, fun x hx => (hC x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (pow_nonneg (zero_le_one.trans (oneLeDetIdentity _)) _)

private lemma OpensCondition.detIdentityZeroLeOne {W : SpaceMvPolynomialIsCoveringMapOnData X n} {f : X → ℂ} (hf : W.OpensDifferentiableAtToMulData f)
    (hb : OpensCondition W fun x => ‖f x‖) : W.MvPolynomialEvalCondition_3 f := by
  obtain ⟨K, hK0, hK⟩ := evalLeMultiset W.Δ
  obtain ⟨a, b, C, hC0Impl, hC⟩ := hb
  refine ⟨hf, a + b, K ^ b * C, fun x hx => ?_⟩
  have hs := oneLeDetIdentity (W.p x)
  have hs0 : 0 ≤ 1 + detIdentity (W.p x) := zero_le_one.trans hs
  have hD := hK (W.p x)
  have hD0 := norm_nonneg (MvPolynomial.eval (W.p x) W.Δ)
  set D := ‖MvPolynomial.eval (W.p x) W.Δ‖
  set s := 1 + detIdentity (W.p x)
  set d := W.Δ.totalDegree
  calc D ^ (a + b) * ‖f x‖ = D ^ b * (D ^ a * ‖f x‖) := by ring
    _ ≤ D ^ b * (C * s ^ b) := mul_le_mul_of_nonneg_left (hC x hx) (pow_nonneg hD0 _)
    _ ≤ (K * s ^ d) ^ b * (C * s ^ b) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD0 hD _) (mul_nonneg hC0Impl (pow_nonneg hs0 _))
    _ = K ^ b * C * s ^ (b * (d + 1)) := by ring
    _ ≤ K ^ b * C * s ^ ((a + b) * (d + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by nlinarith))
          (mul_nonneg (pow_nonneg hK0 _) hC0Impl)

private lemma mvPolynomialGt_3 (bGt : ModelCondition) {W : SpaceMvPolynomialIsCoveringMapOnData X n} (hW : W.MvPolynomialEvalCondition) {m : ℕ}
    (t : Fin m → X → ℂ) (ht : ∀ i, W.MvPolynomialEvalCondition_3 (t i)) (Q : MvPolynomial (Fin m) ℂ) :
    W.MvPolynomialEvalCondition_3 fun x => MvPolynomial.eval (fun i => t i x) Q := by
  have L := bGt.detIdentityZeroLeOne n X W hW
  induction Q using MvPolynomial.induction_on with
  | C c => exact L.2.2.1 _ _ (L.1 (MvPolynomial.C c)) fun x _ => by simp
  | add p q hp hq => exact L.2.2.1 _ _ (L.2.1 _ _ hp hq).1 fun x _ => by simp
  | mul_X p i hp => exact L.2.2.1 _ _ (L.2.1 _ _ hp (ht i)).2 fun x _ => by simp

private lemma coeffConditionGt_2 (bGt : ModelCondition) {U V T : SpaceMvPolynomialIsCoveringMapOnData X n} {J : X → ℂ}
    (hU : U.MvPolynomialEvalCondition) (hV : U.CoeffCondition_4 V J) (hT : U.CoeffCondition_4 T 1) (hPowEqPolynomial : T.p = U.p)
    (dvdRefl : T.Ω ⊆ V.Ω) : V.CoeffCondition_4 T fun x => (J x)⁻¹ := by
  have hVs : V.MvPolynomialEvalCondition := hV.1
  have hTs : T.MvPolynomialEvalCondition := hT.1
  obtain ⟨h, hh, hBaseChangeDistinct, hcoord⟩ := hV.2.2.1
  have hUV : ∀ f, U.MvPolynomialEvalCondition_3 f → V.MvPolynomialEvalCondition_3 f := hV.2.2.2.1
  have hJ0Impl : ∀ x ∈ V.Ω, J x ≠ 0 := hV.2.2.2.2.2.1
  have reflInProof_10 := hV.2.2.2.2.2.2
  obtain ⟨g, hg, hTopologicalSpaceIsOpenBiUnion, -⟩ := hT.2.2.1
  have hUT : ∀ f, U.MvPolynomialEvalCondition_3 f → T.MvPolynomialEvalCondition_3 f := hT.2.2.2.1
  have hVh : ∀ x ∈ V.Ω, x ∈ U.Ω ∧ h x ≠ 0 := fun x hx => by rw [hBaseChangeDistinct] at hx; exact hx
  have hTU : ∀ x ∈ T.Ω, x ∈ U.Ω := fun x hx => (hVh x (dvdRefl hx)).1
  have LU := bGt.detIdentityZeroLeOne n X U hU
  have LT := bGt.detIdentityZeroLeOne n X T hTs
  have LieFullCondition := bGt.fderivIdentity_2 n X U hU
  have zMod_59 := bGt.fderivIdentity_2 n X V hVs
  have hpU : ∀ i, U.MvPolynomialEvalCondition_3 fun x => U.p x i := fun i =>
    LU.2.2.1 _ _ (LU.1 (MvPolynomial.X i)) fun x _ => by simp
  have hVpImpl : ∀ (O : Set (Space n)) (ρ : Space n → X), U.IsOpenDifferentiableOnCondition O ρ → ∀ η ∈ O, ρ η ∈ V.Ω →
      DifferentiableAt ℂ (V.p ∘ ρ) η := by
    intro O ρ hρ η hη hCardIdentity_51
    have hMemNhdsIdentity : O ∈ 𝓝 η := hρ.1.mem_nhds hη
    have hNatDegreeEqPolynomial : DifferentiableAt ℂ (h ∘ ρ) η := (hh.1 O ρ hρ).differentiableAt hMemNhdsIdentity
    have hNeInProof : ∀ᶠ ζ in 𝓝 η, ρ ζ ∈ V.Ω := by
      filter_upwards [hMemNhdsIdentity, hNatDegreeEqPolynomial.continuousAt.eventually_ne (hVh _ hCardIdentity_51).2] with ζ hζ hζ'
      rw [hBaseChangeDistinct]
      exact ⟨(hρ.2.2 ζ hζ).1, hζ'⟩
    refine differentiableAt_pi.2 fun i => ?_
    obtain ⟨singleMembership, hfi, hSingleMembershipHcoord⟩ := hcoord i
    have hDifferentiableAtIdentity_8 : DifferentiableAt ℂ (singleMembership ∘ ρ) η := (hfi.1 O ρ hρ).differentiableAt hMemNhdsIdentity
    refine (hDifferentiableAtIdentity_8.mul (hNatDegreeEqPolynomial.inv (hVh _ hCardIdentity_51).2)).congr_of_eventuallyEq ?_
    filter_upwards [hNeInProof] with ζ hζ
    show _ = singleMembership (ρ ζ) * (h (ρ ζ))⁻¹
    rw [← div_eq_mul_inv]
    exact eq_div_of_mul_eq (hVh _ hζ).2 (hSingleMembershipHcoord _ hζ)
  have hpT : ∀ i, T.MvPolynomialEvalCondition_3 fun x => V.p x i := by
    intro i
    obtain ⟨singleMembership, hfi, hSingleMembershipHcoord⟩ := hcoord i
    have hinv : T.MvPolynomialEvalCondition_3 h⁻¹ := LT.2.2.2.2.1 h (hUT h hh) fun x hx => (hVh x (dvdRefl hx)).2
    refine LT.2.2.1 _ _ (LT.2.1 _ _ (hUT singleMembership hfi) hinv).2 fun x hx => ?_
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← hSingleMembershipHcoord x (dvdRefl hx), mul_inv_cancel_right₀ (hVh x (dvdRefl hx)).2]
  have hNormLeT_2 : ∀ f, V.MvPolynomialEvalCondition_3 f → T.MvPolynomialEvalCondition_3 f := by
    intro f hf
    have t2SpaceInProof_4 : T.OpensDifferentiableAtToMulData f := by
      intro O σ hσ ξ hξ
      have hLocEqU : U.IsOpenDifferentiableOnCondition O σ := ⟨hσ.1, hσ.2.1, fun ζ hζ =>
        ⟨hTU _ (hσ.2.2 ζ hζ).1, by rw [← hPowEqPolynomial]; exact (hσ.2.2 ζ hζ).2⟩⟩
      have hx₀ : σ ξ ∈ V.Ω := dvdRefl (hσ.2.2 ξ hξ).1
      obtain ⟨O', τ, hτ, hZMod_25, hInlEqBy, hfτ⟩ := (zMod_59.2.2.2.2.1 f).1 hf.1 (σ ξ) hx₀
      have onePoint_32 : Tendsto σ (𝓝 ξ) (𝓝[V.Ω] (σ ξ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hσ.2.1.continuousAt (hσ.1.mem_nhds hξ),
          eventually_of_mem (hσ.1.mem_nhds hξ) fun ζ hζ => dvdRefl (hσ.2.2 ζ hζ).1⟩
      have logHeightLeFinrank : ∀ᶠ ζ in 𝓝 ξ, τ (V.p (σ ζ)) = σ ζ := by
        have hl := zMod_59.2.2.2.1 O' τ hτ (V.p (σ ξ)) hZMod_25
        rw [hInlEqBy] at hl
        exact onePoint_32.eventually hl
      have hd : DifferentiableAt ℂ ((f ∘ τ) ∘ (V.p ∘ σ)) ξ :=
        (hfτ.differentiableAt (hτ.1.mem_nhds hZMod_25)).comp ξ (hVpImpl O σ hLocEqU ξ hξ hx₀)
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [logHeightLeFinrank] with ζ hζ
      simp only [Function.comp_apply, hζ]
    refine OpensCondition.detIdentityZeroLeOne t2SpaceInProof_4 ?_
    obtain ⟨a, C, hC⟩ := hf.2
    have hValueNonneg_26 : ∀ x ∈ T.Ω, MvPolynomial.eval (V.p x) V.Δ ≠ 0 := fun x hx => hVs.2.1 x (dvdRefl hx)
    have hΔ : T.MvPolynomialEvalCondition_3 (fun x => MvPolynomial.eval (V.p x) V.Δ)⁻¹ :=
      LT.2.2.2.2.1 _ (mvPolynomialGt_3 bGt hTs (fun i x => V.p x i) hpT V.Δ) hValueNonneg_26
    have hs : OpensCondition T fun x => 1 + detIdentity (V.p x) :=
      OpensCondition.add (OpensCondition.const T zero_le_one)
        (OpensCondition.mprInProof Finset.univ (fun i x => ‖V.p x i‖ ^ 2) fun i _ =>
          OpensCondition.pow (OpensCondition.opensConditionGtNorm (hpT i)) (fun _ _ => norm_nonneg _) 2)
    have hb := OpensCondition.mul
      (OpensCondition.pow (OpensCondition.opensConditionGtNorm hΔ) (fun _ _ => norm_nonneg _) a)
      (OpensCondition.mul (OpensCondition.const T (abs_nonneg C))
        (OpensCondition.pow hs (fun x _ => zero_le_one.trans (oneLeDetIdentity _))
          (a * (V.Δ.totalDegree + 1)))
        fun x _ => pow_nonneg (zero_le_one.trans (oneLeDetIdentity _)) _)
      fun x _ => mul_nonneg (abs_nonneg C) (pow_nonneg (zero_le_one.trans (oneLeDetIdentity _)) _)
    refine OpensCondition.mono hb fun x hx => ?_
    have hD := hValueNonneg_26 x hx
    have hx' := hC x (dvdRefl hx)
    set D := MvPolynomial.eval (V.p x) V.Δ
    simp only [Pi.inv_apply]
    calc ‖f x‖ = ‖D⁻¹‖ ^ a * (‖D‖ ^ a * ‖f x‖) := by
          rw [← mul_assoc, ← mul_pow, ← norm_mul, inv_mul_cancel₀ hD, norm_one, one_pow, one_mul]
      _ ≤ ‖D⁻¹‖ ^ a * (|C| * (1 + detIdentity (V.p x)) ^ (a * (V.Δ.totalDegree + 1))) :=
          mul_le_mul_of_nonneg_left (hx'.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
            (pow_nonneg (zero_le_one.trans (oneLeDetIdentity _)) _))) (pow_nonneg (norm_nonneg _) _)
  refine ⟨hTs, hT.2.1, ⟨g, hUV g hg, ?_, fun i => ⟨fun x => U.p x i * g x,
    hUV _ (LU.2.1 _ _ (hpU i) hg).2, fun x _ => by rw [hPowEqPolynomial]⟩⟩, hNormLeT_2,
    LT.2.2.2.2.1 J (hNormLeT_2 J hV.2.2.2.2.1) (fun x hx => hJ0Impl x (dvdRefl hx)),
    fun x hx => inv_ne_zero (hJ0Impl x (dvdRefl hx)), ?_⟩
  · ext x
    refine ⟨fun hx => ⟨dvdRefl hx, ?_⟩, fun hx => ?_⟩
    · rw [hTopologicalSpaceIsOpenBiUnion] at hx
      exact hx.2
    · rw [hTopologicalSpaceIsOpenBiUnion]
      exact ⟨(hVh x hx.1).1, hx.2⟩
  · intro O σ hσ ξ hξ cardInProof_130
    have hxV : σ ξ ∈ V.Ω := dvdRefl cardInProof_130
    obtain ⟨O', ρ, hρ, hZMod_25, aevalInProof_83, -⟩ :=
      (LieFullCondition.2.2.2.2.1 0).1 (fun _ _ _ => differentiableOn_const 0) (σ ξ) (hVh _ hxV).1
    have hEquivFinIdentity_4 : ρ (U.p (σ ξ)) ∈ V.Ω := by rw [aevalInProof_83]; exact hxV
    have finiteDimensionalInProof_43 : DifferentiableAt ℂ (V.p ∘ ρ) (U.p (σ ξ)) := hVpImpl O' ρ hρ _ hZMod_25 hEquivFinIdentity_4
    have hdetImpl : (fderiv ℂ (V.p ∘ ρ) (U.p (σ ξ))).det = J (σ ξ) := by
      have hj := reflInProof_10 O' ρ hρ _ hZMod_25 hEquivFinIdentity_4
      rwa [aevalInProof_83] at hj
    have differentiableAtInProof_33 : DifferentiableAt ℂ (U.p ∘ σ) ξ := differentiableAt_pi.2 fun i =>
      ((hUV _ (hpU i)).1 O σ hσ).differentiableAt (hσ.1.mem_nhds hξ)
    have onePoint_32 : Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (σ ξ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hσ.2.1.continuousAt (hσ.1.mem_nhds hξ),
        eventually_of_mem (hσ.1.mem_nhds hξ) fun ζ hζ => (hVh _ (hσ.2.2 ζ hζ).1).1⟩
    have logHeightLeFinrank : (V.p ∘ ρ) ∘ (U.p ∘ σ) =ᶠ[𝓝 ξ] id := by
      have hl := LieFullCondition.2.2.2.1 O' ρ hρ (U.p (σ ξ)) hZMod_25
      rw [aevalInProof_83] at hl
      filter_upwards [onePoint_32.eventually hl, hσ.1.mem_nhds hξ] with ζ hζ hPointwiseSubmoduleEqHmaps
      simp only [Function.comp_apply, hζ, id_eq]
      exact (hσ.2.2 ζ hPointwiseSubmoduleEqHmaps).2
    have hidImpl := ((finiteDimensionalInProof_43.hasFDerivAt.comp ξ differentiableAtInProof_33.hasFDerivAt).congr_of_eventuallyEq logHeightLeFinrank.symm).unique
      (hasFDerivAt_id ξ)
    have h1 : (fderiv ℂ (V.p ∘ ρ) (U.p (σ ξ))).det * (fderiv ℂ (U.p ∘ σ) ξ).det = 1 := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
        ← ContinuousLinearMap.toLinearMap_comp, hidImpl, ContinuousLinearMap.coe_id, LinearMap.det_id]
    rw [hPowEqPolynomial]
    show _ = (J (σ ξ))⁻¹
    rw [← hdetImpl]
    exact eq_inv_of_mul_eq_one_right h1

theorem bGtHV : ModelConditionCondition_20 := by
  intro bGt n X _ U V V' J J' hU hV hV'
  obtain ⟨h, hh, hBaseChangeDistinct, -⟩ := hV.2.2.1
  obtain ⟨h', hh', hHhHV, -⟩ := hV'.2.2.1
  have LU := bGt.detIdentityZeroLeOne n X U hU.1
  have LieFullCondition := bGt.fderivIdentity_2 n X U hU.1
  have hNeInProof : ∃ x ∈ U.Ω, (h * h') x ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hV.2.1
    obtain ⟨x', hx'⟩ := hV'.2.1
    rw [hBaseChangeDistinct] at hx₀
    rw [hHhHV] at hx'
    have hdenseImpl := (LieFullCondition.2.2.2.2.2.2.1 hU.2.isPreconnected h hh.1 ⟨x₀, hx₀.1, hx₀.2⟩).1
    have hnb := mem_closure_iff_nhdsWithin_neBot.1 (hdenseImpl hx'.1)
    have h1 : ∀ᶠ y in 𝓝[U.Ω] x', h' y ≠ 0 :=
      (LieFullCondition.2.2.2.2.2.1 h' hh'.1 x' hx'.1).eventually_ne hx'.2
    have h2 := nhdsWithin_mono x' (fun y (hy : y ∈ {x ∈ U.Ω | h x ≠ 0}) => hy.1) h1
    have h3 : ∀ᶠ y in 𝓝[{x ∈ U.Ω | h x ≠ 0}] x', y ∈ {x ∈ U.Ω | h x ≠ 0} := self_mem_nhdsWithin
    obtain ⟨y, hy1, hy2⟩ := (h3.and h2).exists
    exact ⟨y, hy1.1, mul_ne_zero hy1.2 hy2⟩
  obtain ⟨⟨T, hT, hPowEqPolynomial, hExpIdentity_3⟩, -⟩ := bGt.sliceInProof_4 n X U (h * h') hU (LU.2.1 h h' hh hh').2 hNeInProof
  obtain ⟨g, -, hTopologicalSpaceIsOpenBiUnion, -⟩ := hT.2.2.1
  have hTU : ∀ x ∈ T.Ω, x ∈ U.Ω := fun x hx => by rw [hTopologicalSpaceIsOpenBiUnion] at hx; exact hx.1
  refine ⟨T, fun x => (J x)⁻¹, fun x => (J' x)⁻¹, hPowEqPolynomial,
    coeffConditionGt_2 bGt hU.1 hV hT hPowEqPolynomial fun x hx => ?_,
    coeffConditionGt_2 bGt hU.1 hV' hT hPowEqPolynomial fun x hx => ?_⟩
  · rw [hBaseChangeDistinct]; exact ⟨hTU x hx, left_ne_zero_of_mul (hExpIdentity_3 x hx)⟩
  · rw [hHhHV]; exact ⟨hTU x hx, right_ne_zero_of_mul (hExpIdentity_3 x hx)⟩

end Arithmetic.MilnorWood.VolumePositivity
