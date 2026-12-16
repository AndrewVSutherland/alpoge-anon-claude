import P.ArithmeticHyperbolicity.BranchedCovers.Algebraic

noncomputable section

open Metric Set Topology

namespace Arithmetic.MilnorWood.CoversAndRothBounds
open Hyperbolic (Space detIdentity)

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private def subalgebraInclusion_4 {A R : Subalgebra k K} (h : A ≤ R) (φ : MvPolynomialAevalCondition R) : MvPolynomialAevalCondition A :=
  (show R →ₐ[k] ℂ from φ).comp (Subalgebra.inclusion h)

private lemma subalgebraInclusionIdentity {A R : Subalgebra k K} (h : A ≤ R) (φ : MvPolynomialAevalCondition R) {s : K} (hs : s ∈ A) :
    (subalgebraInclusion_4 h φ).val s = φ.val s := by
  simp only [MvPolynomialAevalCondition.val, dite_eq_left hs, dite_eq_left (h hs)]
  rfl

private lemma mulIdentity_267 {R : Subalgebra k K} (φ : MvPolynomialAevalCondition R) {s t : K} (hs : s ∈ R) (ht : t ∈ R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  simp only [MvPolynomialAevalCondition.val, dite_eq_left hs, dite_eq_left ht, dite_eq_left (R.mul_mem hs ht)]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma valuationEqOne {R : Subalgebra k K} (φ : MvPolynomialAevalCondition R) : φ.val (1 : K) = 1 := by
  simp only [MvPolynomialAevalCondition.val, dite_eq_left R.one_mem]
  exact map_one (show R →ₐ[k] ℂ from φ)

end Points

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {n d c : ℕ} {y : Fin (d + 2) → K}

private lemma ballEqX_3 (connected : SpaceMvPolynomialCondition_3) (space : SubalgebraAdjoinCondition) (inverse : SubalgebraIsFractionRingCondition_8)
    (finite : TopologicalSpaceSpaceCondition_5) (extend : SubalgebraIsFractionRingCondition_7) (projection : PolynomialMvPolynomialNumRelData) (A : GenIndexLocRedData k y n)
    (R : Subalgebra k K) (U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n) (twoInProof_5 : A.ValuationSubringAlgebraMapCondition_4 c) (completionIdentityGt : A.SignIdentityWittVectorCondition R)
    (cardBoundBGt : DerivationDimKerIsClopenFormallyData U A.submonoidEndRes A.D) (b : Fin A.N) (B : ℝ) :
    ∃ (V : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n) (N : ℕ) (T : Fin N → ValuationAlgebraMapNatTraceDualData (MvPolynomialAevalCondition R) n), (∀ γ, (T γ).V = V) ∧
      (∀ γ, (∃ ζ ∈ (T γ).mvPolynomialEqAdjoin, (T γ).ι ζ ∈ U.Ω) → (T γ).MonoMonotoneFiniteSetoidData U ∧ A.DifferentiableOnBallCondition b (T γ)) ∧
      (∃ γ, ∃ ζ ∈ (T γ).mvPolynomialEqAdjoin, (T γ).ι ζ ∈ U.Ω) ∧
      (∀ x ∈ V.Ω, MvPolynomial.eval (V.p x) V.Δ ≠ 0) ∧
      ∀ x ∈ U.Ω, x ∈ V.Ω → (∀ i, ‖x.val (A.w i / A.σ b)‖ ≤ B) →
        ∃ γ, V.p x ∈ ball (T γ).c (T γ).r ∧ (T γ).ι (V.p x) = x := by
  have supportCoeff_37 : A.ring b ≤ R := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (completionIdentityGt.1 i) (completionIdentityGt.2.2 b).1)
  have : IsFractionRing (A.ring b) K := (twoInProof_5.2 b).2.2.1
  have hFG : (A.ring b).FG := Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩
  have htbImpl : IsTranscendenceBasis k (A.z b) := (twoInProof_5.2 b).2.1
  have hzAImpl : ∀ i, A.z b i ∈ A.ring b := fun i => ((A.chartImpl b).2.mem i).1
  have hloc := inverse k K n (d + 2) y (A.ring b) (A.z b) (A.a b) hFG (A.chartImpl b) htbImpl
  have : Nonempty (MvPolynomialAevalCondition R) := ⟨cardBoundBGt.dimKer.2.nonempty.some⟩
  obtain ⟨H, e, hH, qIdentity, he⟩ := extend k K n (A.ring b) R (A.z b) supportCoeff_37 cardBoundBGt.fg hzAImpl htbImpl
  obtain ⟨V, J, hch, hBaseChangeDistinct, hInfLeLeftIdentity, hVpImpl⟩ := (projection k K n R U A.submonoidEndRes (A.z b) A.D cardBoundBGt
    (fun i => supportCoeff_37 (hzAImpl i)) (twoInProof_5.2 b).1 (completionIdentityGt.2.2 b).2.2.1).2 H hH
  obtain ⟨x₀, hx₀⟩ := hch.2.1
  obtain ⟨hembImpl, -⟩ := space k K (Fin A.M) (A.ring b) (fun i => A.w i / A.σ b) rfl
  set matrixInProof_953 := subalgebraInclusion_4 supportCoeff_37 x₀
  set Q : Set (MvPolynomialAevalCondition (A.ring b)) :=
    MvPolynomialAevalCondition.inlIdentity (fun i => A.w i / A.σ b) ⁻¹' univ.pi (fun _ => closedBall 0 B) ∪ {matrixInProof_953} with hQEqAdd
  have hQ : IsCompact Q :=
    (hembImpl.isCompact_preimage (isCompact_univ_pi fun _ => isCompact_closedBall 0 B)).union isCompact_singleton
  obtain ⟨M, cc, r, Φ, hΦ, hFiniteInlIdentity⟩ := finite n _ (MvPolynomialAevalCondition.inlIdentity (A.z b)) Q hloc hQ
  have hmemV : ∀ φ ∈ V.Ω, φ ∈ U.Ω ∧ MvPolynomial.eval (φ.inlIdentity (A.z b)) V.Δ ≠ 0 := fun φ hφ => by
    rw [hBaseChangeDistinct] at hφ
    exact hφ
  have fIdentity : ∀ ψ : MvPolynomialAevalCondition (A.ring b), MvPolynomial.eval (ψ.inlIdentity (A.z b)) H ≠ 0 →
      ∀ s ∈ A.ring b, (e ψ).val s = ψ.val s := fun ψ h => (he ψ h (e ψ)).1 rfl
  have periodPair : ∀ ψ : MvPolynomialAevalCondition (A.ring b), MvPolynomial.eval (ψ.inlIdentity (A.z b)) H ≠ 0 →
      (e ψ).inlIdentity (A.z b) = ψ.inlIdentity (A.z b) := fun ψ h => funext fun i => fIdentity ψ h _ (hzAImpl i)
  have hres : ∀ φ : MvPolynomialAevalCondition R, (subalgebraInclusion_4 supportCoeff_37 φ).inlIdentity (A.z b) = φ.inlIdentity (A.z b) := fun φ =>
    funext fun i => subalgebraInclusionIdentity supportCoeff_37 φ (hzAImpl i)
  have huniq : ∀ φ ∈ V.Ω, e (subalgebraInclusion_4 supportCoeff_37 φ) = φ := by
    intro φ hφ
    have h : MvPolynomial.eval ((subalgebraInclusion_4 supportCoeff_37 φ).inlIdentity (A.z b)) H ≠ 0 := by
      rw [hres]
      exact hInfLeLeftIdentity _ (hmemV φ hφ).2
    exact ((he _ h φ).2 fun s hs => (subalgebraInclusionIdentity supportCoeff_37 φ hs).symm).symm
  let T : Fin M → ValuationAlgebraMapNatTraceDualData (MvPolynomialAevalCondition R) n := fun γ => ⟨V, J, cc γ, r γ, e ∘ Φ γ⟩
  have hInlIdentityIdentity_4 : ∀ γ, ∀ ζ ∈ (T γ).mvPolynomialEqAdjoin, (Φ γ ζ).inlIdentity (A.z b) = ζ := fun γ ζ hζ =>
    (hΦ γ).2.2 ζ (ball_subset_closedBall hζ.1)
  have hMvPolynomialDistinct_26 : ∀ γ, ∀ ζ ∈ (T γ).mvPolynomialEqAdjoin, MvPolynomial.eval ((Φ γ ζ).inlIdentity (A.z b)) H ≠ 0 := fun γ ζ hζ => by
    rw [hInlIdentityIdentity_4 γ ζ hζ]
    exact hInfLeLeftIdentity ζ hζ.2
  have hInlIdentityIdentity_5 : ∀ γ, ∀ ζ ∈ (T γ).mvPolynomialEqAdjoin, ((T γ).ι ζ).inlIdentity (A.z b) = ζ := fun γ ζ hζ => by
    show (e (Φ γ ζ)).inlIdentity (A.z b) = ζ
    rw [periodPair _ (hMvPolynomialDistinct_26 γ ζ hζ), hInlIdentityIdentity_4 γ ζ hζ]
  have hcont : ∀ γ, ContinuousOn (T γ).ι (T γ).mvPolynomialEqAdjoin := fun γ =>
    qIdentity.comp ((hΦ γ).2.1.mono fun ζ hζ => ball_subset_closedBall hζ.1) fun ζ hζ => hMvPolynomialDistinct_26 γ ζ hζ
  have hopen : ∀ γ, IsOpen (T γ).mvPolynomialEqAdjoin := fun γ =>
    isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have hpre : ∀ γ, IsPreconnected (T γ).mvPolynomialEqAdjoin := fun γ =>
    (connected n (ball (cc γ) (2 * r γ)) V.Δ isOpen_ball hch.1.1).2.2 (convex_ball _ _)
  have hdom : ∀ x ∈ V.Ω, ∀ γ, x.inlIdentity (A.z b) ∈ ball (cc γ) (r γ) → x.inlIdentity (A.z b) ∈ (T γ).mvPolynomialEqAdjoin :=
    fun x hx γ h => ⟨ball_subset_ball (by linarith [(hΦ γ).1]) h, (hmemV x hx).2⟩
  refine ⟨V, M, T, fun _ => rfl, ?_, ?_, hch.1.2.1, ?_⟩
  · rintro γ ⟨isOfFinOrderInProof_8, isPrimitiveRoot_16, hU⟩
    have hsub : (T γ).ι '' (T γ).mvPolynomialEqAdjoin ⊆ U.Ω :=
      ((hpre γ).image _ (hcont γ)).subset_isClopen cardBoundBGt.valueNeZero_103 ⟨_, ⟨isOfFinOrderInProof_8, isPrimitiveRoot_16, rfl⟩, hU⟩
    refine ⟨⟨hch, (hΦ γ).1, hopen γ, hcont γ, fun ζ hζ => ?_⟩,
      ⟨hVpImpl, Φ γ, (hΦ γ).2.1, (hΦ γ).2.2, fun ζ hζ s hs => fIdentity _ (hMvPolynomialDistinct_26 γ ζ hζ) s hs⟩⟩
    have hV : (T γ).ι ζ ∈ V.Ω := by
      rw [hBaseChangeDistinct]
      exact ⟨hsub ⟨ζ, hζ, rfl⟩, by rw [hInlIdentityIdentity_5 γ ζ hζ]; exact hζ.2⟩
    exact ⟨hV, by rw [(hVpImpl _ hV).1, hInlIdentityIdentity_5 γ ζ hζ]⟩
  · obtain ⟨γ, hγ, hInr_5⟩ := hFiniteInlIdentity matrixInProof_953 (Or.inr rfl)
    rw [hres] at hγ hInr_5
    refine ⟨γ, _, hdom x₀ hx₀ γ hγ, ?_⟩
    show e (Φ γ (x₀.inlIdentity (A.z b))) ∈ U.Ω
    rw [hInr_5, huniq x₀ hx₀]
    exact (hmemV x₀ hx₀).1
  · intro x hx hxV hB
    have hψ : subalgebraInclusion_4 supportCoeff_37 x ∈ Q := Or.inl fun i _ => by
      rw [mem_closedBall, dist_zero_right]
      show ‖(subalgebraInclusion_4 supportCoeff_37 x).val (A.w i / A.σ b)‖ ≤ B
      rw [subalgebraInclusionIdentity supportCoeff_37 x (Algebra.subset_adjoin ⟨i, rfl⟩)]
      exact hB i
    obtain ⟨γ, hγ, hInr_5⟩ := hFiniteInlIdentity _ hψ
    rw [hres] at hγ hInr_5
    rw [(hVpImpl x hxV).1]
    refine ⟨γ, hγ, ?_⟩
    show e (Φ γ (x.inlIdentity (A.z b))) = x
    rw [hInr_5, huniq x hxV]

theorem connectedSpaceInProof : ContainsSpecialLinearMatrixCondition_9 := by
  intro connected _ space inverse finite extend projection k K _ _ _ _ n d c y A R U _ _ _ twoInProof_5 completionIdentityGt cardBoundBGt
  have hbound : ∀ i, ∃ C : ℝ, ∀ φ : MvPolynomialAevalCondition R, ‖φ.val (A.w i)‖ ^ 2 ≤ C * detIdentity (φ.inlIdentity A.σ) := fun i =>
    cardBoundBGt.normLeEval (Fin A.N) A.σ (A.w i) (fun b' => completionIdentityGt.1 (A.s b')) (completionIdentityGt.1 i) (A.dom i).2
  choose C hC using hbound
  choose V N T hV hgood hLeadDistinct hΔ hcov using fun b =>
    ballEqX_3 connected space inverse finite extend projection A R U twoInProof_5 completionIdentityGt cardBoundBGt b
      (Real.sqrt ((∑ i, |C i|) * A.N))
  classical
  let ι := {p : Σ b, Fin (N b) // ∃ ζ ∈ (T p.1 p.2).mvPolynomialEqAdjoin, (T p.1 p.2).ι ζ ∈ U.Ω}
  let f := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun γ => (f.symm γ).1.1, fun γ => T (f.symm γ).1.1 (f.symm γ).1.2,
    ⟨fun γ => (hgood _ _ (f.symm γ).2).1, ?_⟩, fun γ => (hgood _ _ (f.symm γ).2).2⟩
  intro x hx hallImpl
  have hxV : ∀ b, x ∈ (V b).Ω := by
    intro b
    obtain ⟨γ, hγ⟩ := hLeadDistinct b
    have h := hallImpl (f ⟨⟨b, γ⟩, hγ⟩)
    rw [hV, Equiv.symm_apply_apply] at h
    exact h
  have : Nonempty (Fin A.N) := by
    obtain ⟨b, -⟩ := twoInProof_5.1 ⊤ fun _ => trivial
    exact ⟨b⟩
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun b => ‖x.val (A.σ b)‖) Finset.univ_nonempty
  have hMatrixZModEqMapSub : A.σ b ∈ R := completionIdentityGt.1 (A.s b)
  have hHahnSeriesDistinct : A.σ b ≠ 0 := A.ne b
  have hσ : x.val (A.σ b) ≠ 0 := by
    intro h0
    have h1 := mulIdentity_267 x hMatrixZModEqMapSub (completionIdentityGt.2.2 b).1
    rw [mul_inv_cancel₀ hHahnSeriesDistinct, valuationEqOne, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hs : 0 < ‖x.val (A.σ b)‖ := norm_pos_iff.2 hσ
  have infinitePlaceInProof_41 : ∀ i, ‖x.val (A.w i / A.σ b)‖ ≤ Real.sqrt ((∑ i, |C i|) * A.N) := by
    intro i
    have hmul : x.val (A.w i / A.σ b) * x.val (A.σ b) = x.val (A.w i) := by
      have hLogLeR : A.w i / A.σ b ∈ R := by
        rw [div_eq_mul_inv]
        exact R.mul_mem (completionIdentityGt.1 i) (completionIdentityGt.2.2 b).1
      rw [← mulIdentity_267 x hLogLeR hMatrixZModEqMapSub,
        div_mul_cancel₀ _ hHahnSeriesDistinct]
    have hContDiffEqContDiffId : detIdentity (x.inlIdentity A.σ) ≤ A.N * ‖x.val (A.σ b)‖ ^ 2 := by
      calc detIdentity (x.inlIdentity A.σ) = ∑ b', ‖x.val (A.σ b')‖ ^ 2 := rfl
        _ ≤ ∑ _b' : Fin A.N, ‖x.val (A.σ b)‖ ^ 2 :=
          Finset.sum_le_sum fun b' _ => pow_le_pow_left₀ (norm_nonneg _) (hb b' (Finset.mem_univ _)) 2
        _ = A.N * ‖x.val (A.σ b)‖ ^ 2 := by simp
    have indepInProof_40 : |C i| ≤ ∑ j, |C j| := Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)
    have hwi : ‖x.val (A.w i)‖ ^ 2 ≤ (∑ j, |C j|) * A.N * ‖x.val (A.σ b)‖ ^ 2 :=
      calc ‖x.val (A.w i)‖ ^ 2 ≤ C i * detIdentity (x.inlIdentity A.σ) := hC i x
        _ ≤ |C i| * detIdentity (x.inlIdentity A.σ) := mul_le_mul_of_nonneg_right (le_abs_self _) (by unfold detIdentity; positivity)
        _ ≤ |C i| * (A.N * ‖x.val (A.σ b)‖ ^ 2) := mul_le_mul_of_nonneg_left hContDiffEqContDiffId (abs_nonneg _)
        _ ≤ (∑ j, |C j|) * (A.N * ‖x.val (A.σ b)‖ ^ 2) := mul_le_mul_of_nonneg_right indepInProof_40 (by positivity)
        _ = (∑ j, |C j|) * A.N * ‖x.val (A.σ b)‖ ^ 2 := by ring
    apply Real.le_sqrt_of_sq_le
    rw [← hmul, norm_mul, mul_pow] at hwi
    exact le_of_mul_le_mul_right hwi (by positivity)
  obtain ⟨γ, naturalInProof_45, hGcd⟩ := hcov b x hx (hxV b) infinitePlaceInProof_41
  have hk : ∃ ζ ∈ (T b γ).mvPolynomialEqAdjoin, (T b γ).ι ζ ∈ U.Ω := by
    refine ⟨(V b).p x, ⟨ball_subset_ball ?_ naturalInProof_45, ?_⟩, by rw [hGcd]; exact hx⟩
    · linarith [pos_of_mem_ball naturalInProof_45]
    · rw [hV]
      exact hΔ b x (hxV b)
  let p : ι := ⟨⟨b, γ⟩, hk⟩
  refine ⟨f p, ?_⟩
  show (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).V.p x ∈
      ball (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).c (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).r ∧
    (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).ι ((T (f.symm (f p)).1.1 (f.symm (f p)).1.2).V.p x) = x
  rw [Equiv.symm_apply_apply, hV]
  exact ⟨naturalInProof_45, hGcd⟩

end Arithmetic.MilnorWood.CoversAndRothBounds
