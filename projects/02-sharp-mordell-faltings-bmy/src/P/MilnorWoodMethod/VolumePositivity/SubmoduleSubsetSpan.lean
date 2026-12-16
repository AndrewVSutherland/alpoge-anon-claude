import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open MeasureTheory Set Filter Topology

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space detIdentity)

private lemma valueNonneg_9 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma cLeD {n : ℕ} {c D : ℝ} (hD : 0 ≤ D)
    (h : ∃ᶠ k : ℕ in atTop,
      c * (k : ℝ) ^ (n + 1) ≤ (n + 1).factorial * (D * ((k + (n + 1)).choose (n + 1) : ℕ))) :
    c ≤ D := by
  by_contra hc
  push Not at hc
  have hlim : Tendsto (fun k : ℕ => D * (1 + (n + 1 : ℝ) / k) ^ (n + 1)) atTop (𝓝 (D * (1 + 0) ^ (n + 1))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).pow _)
  rw [add_zero, one_pow, mul_one] at hlim
  obtain ⟨k, hk, hk2Impl, hk1Impl⟩ :=
    (h.and_eventually ((hlim.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop 1))).exists
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast hk1Impl
  have hRangeEqNatDegree : ((n + 1).factorial : ℝ) * ((k + (n + 1)).choose (n + 1) : ℕ) ≤ ((k : ℝ) + (n + 1)) ^ (n + 1) := by
    have := Nat.descFactorial_le_pow (k + (n + 1)) (n + 1)
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    exact_mod_cast this
  have h1 : D * (1 + (n + 1 : ℝ) / k) ^ (n + 1) * (k : ℝ) ^ (n + 1) = D * ((k : ℝ) + (n + 1)) ^ (n + 1) := by
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have h2 : c * (k : ℝ) ^ (n + 1) ≤ D * ((k : ℝ) + (n + 1)) ^ (n + 1) :=
    calc c * (k : ℝ) ^ (n + 1) ≤ _ := hk
      _ = D * (((n + 1).factorial : ℝ) * ((k + (n + 1)).choose (n + 1) : ℕ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRangeEqNatDegree hD
  have h3 : D * (1 + (n + 1 : ℝ) / k) ^ (n + 1) * (k : ℝ) ^ (n + 1) < c * (k : ℝ) ^ (n + 1) :=
    mul_lt_mul_of_pos_right hk2Impl (pow_pos hkInProof _)
  linarith

private lemma dimEqZero_3 {X : Type} {A : Set (X → ℂ)} (h : ∀ f ∈ A, f = 0) : dim A = 0 := by
  unfold dim
  rw [Submodule.span_eq_bot.2 h]
  exact finrank_bot ℂ _

private lemma dimBound_28 {X : Type} {A B : Set (X → ℂ)} (T : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (hB : Module.Finite ℂ (Submodule.span ℂ B)) (hAB : ∀ f ∈ A, T f ∈ B)
    (hinj : ∀ f ∈ Submodule.span ℂ A, T f = 0 → f = 0) : dim A ≤ dim B := by
  have hmapImpl : Submodule.map T (Submodule.span ℂ A) ≤ Submodule.span ℂ B := by
    rw [Submodule.map_span]
    exact Submodule.span_mono (by rintro _ ⟨f, hf, rfl⟩; exact hAB f hf)
  let S : Submodule.span ℂ A →ₗ[ℂ] Submodule.span ℂ B :=
    (T.domRestrict (Submodule.span ℂ A)).codRestrict (Submodule.span ℂ B) fun f => hmapImpl ⟨f, f.2, rfl⟩
  have hS : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have : T f = 0 := by simpa [S] using congrArg Subtype.val hf
    exact Subtype.ext (hinj f f.2 this)
  exact LinearMap.finrank_le_finrank_of_injective hS

private lemma powGt_4 (hL : ModelCondition) {n : ℕ} {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition)
    {h : X → ℂ} (hh : U.MvPolynomialEvalCondition_3 h) (k : ℕ) : U.MvPolynomialEvalCondition_3 (h ^ k) := by
  obtain ⟨aevalEqEvalEval, hring, -⟩ := hL.detIdentityZeroLeOne n X U hU
  induction k with
  | zero =>
    have := aevalEqEvalEval 1
    simp only [map_one] at this
    rw [pow_zero]
    exact this
  | succ k ih =>
    rw [pow_succ]
    exact (hring _ _ ih hh).2

private lemma fEqZero_52 (hL : ModelCondition) {n : ℕ} {X : Type} [TopologicalSpace X] {U V : SpaceMvPolynomialIsCoveringMapOnData X n}
    {J : X → ℂ} (hU : U.IsConnectedCondition) (hUV : U.CoeffCondition_4 V J) {f : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f)
    (hoff : ∀ x ∉ U.Ω, f x = 0) (hzeroImpl : ∀ x ∈ V.Ω, f x = 0) : f = 0 := by
  obtain ⟨-, ⟨x₀, hx₀⟩, ⟨g, hg, hBaseChangeDistinct, -⟩, -⟩ := hUV
  obtain ⟨-, -, -, -, -, hcont, hidImpl, -⟩ := hL.fderivIdentity_2 n X U hU.1
  funext x
  by_cases hx : x ∈ U.Ω
  swap
  · exact hoff x hx
  by_contra hfx
  have hclImpl := (hidImpl hU.2.isPreconnected f hf ⟨x, hx, hfx⟩).1
  rw [hBaseChangeDistinct] at hx₀
  obtain ⟨hUMembership_4, hValueNeZero_49⟩ := hx₀
  have logHeightLeFinrank : ∀ᶠ y in 𝓝[U.Ω] x₀, g y ≠ 0 := (hcont g hg.1 x₀ hUMembership_4).eventually_ne hValueNeZero_49
  have hmem : x₀ ∈ closure {y ∈ U.Ω | f y ≠ 0} := hclImpl hUMembership_4
  rw [mem_closure_iff_nhdsWithin_neBot] at hmem
  have hle : 𝓝[{y ∈ U.Ω | f y ≠ 0}] x₀ ≤ 𝓝[U.Ω] x₀ := nhdsWithin_mono _ fun y hy => hy.1
  obtain ⟨y, hgy, hy⟩ := ((logHeightLeFinrank.filter_mono hle).and self_mem_nhdsWithin).exists
  exact hy.2 (hzeroImpl y (by rw [hBaseChangeDistinct]; exact ⟨hy.1, hgy⟩))

private lemma powLeMax_45 {s d a w u e C₁ C₂ : ℝ} {E k : ℕ} (hk : 0 < k) (hs : 0 ≤ s) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hu : 1 ≤ u) (h₁ : s ^ (2 / (k : ℝ)) * d ^ (2 * E) ≤ C₁ * w) (h₂ : w * u ≤ C₂ * (a ^ 2 * e)) :
    s ^ 2 * d ^ (2 * (E * k)) ≤ (max C₁ 0 * C₂) ^ k * (a ^ (2 * k) * e ^ k) := by
  have hw' : w ≤ C₂ * (a ^ 2 * e) := le_trans (le_mul_of_one_le_right hw hu) h₂
  have hb : s ^ (2 / (k : ℝ)) * d ^ (2 * E) ≤ max C₁ 0 * C₂ * (a ^ 2 * e) :=
    calc _ ≤ C₁ * w := h₁
      _ ≤ max C₁ 0 * w := mul_le_mul_of_nonneg_right (le_max_left _ _) hw
      _ ≤ max C₁ 0 * (C₂ * (a ^ 2 * e)) := mul_le_mul_of_nonneg_left hw' (le_max_right _ _)
      _ = _ := by ring
  have ha : 0 ≤ s ^ (2 / (k : ℝ)) * d ^ (2 * E) := by positivity
  have hpowImpl := pow_le_pow_left₀ ha hb k
  have hs2Impl : (s ^ (2 / (k : ℝ))) ^ k = s ^ 2 := by
    rw [← Real.rpow_mul_natCast hs, div_mul_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]
    exact Real.rpow_two s
  calc s ^ 2 * d ^ (2 * (E * k)) = (s ^ (2 / (k : ℝ)) * d ^ (2 * E)) ^ k := by
        rw [mul_pow, hs2Impl, ← pow_mul, mul_assoc]
    _ ≤ _ := hpowImpl
    _ = _ := by ring

private lemma dimBound_49 (hL : ModelCondition) {n : ℕ} {X : Type} [TopologicalSpace X] {U V : SpaceMvPolynomialIsCoveringMapOnData X n}
    {J : X → ℂ} (hU : U.IsConnectedCondition) (hUV : U.CoeffCondition_4 V J) {ψ : X → ℝ} (hψ : U.ContinuousOnClosedBallCondition ψ) (E k : ℕ)
    {h : X → ℂ} (hh : U.MvPolynomialEvalCondition_3 h) (listHeightLog : ∀ x ∈ V.Ω, h x ≠ 0)
    (hbound : ∀ σ ∈ U.isBoundedAtImInftyGtModularForm ψ, ∃ C : ℝ, ∀ x ∈ V.Ω, ‖σ x‖ ^ 2 * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * (E * k)) ≤
      C * (‖h x‖ ^ (2 * k) * (1 + detIdentity (V.p x)) ^ k)) :
    dim (U.isBoundedAtImInftyGtModularForm ψ) ≤ dim (V.isBoundedAtImInftyGtModularForm ((k : ℝ) • V.α)) := by
  have hUs := hU.1
  obtain ⟨hVs, -, ⟨g, -, hBaseChangeDistinct, -⟩, hmodImpl, -⟩ := id hUV
  have hVU : ∀ x ∈ V.Ω, x ∈ U.Ω := fun x hx => by rw [hBaseChangeDistinct] at hx; exact hx.1
  obtain ⟨aevalEqEvalEval, -⟩ := hL.detIdentityZeroLeOne n X U hUs
  obtain ⟨-, hHfhol_8, hHfhol_3, -, hHfhol_2, -, hHfhol_6, -⟩ := hL.detIdentityZeroLeOne n X V hVs
  obtain ⟨-, pullInProof_23⟩ := hL.sliceInProof n X U hUs
  obtain ⟨-, hFiniteDimensionalEqSubmodule⟩ := hL.sliceInProof n X V hVs
  obtain ⟨-, -, hspanImpl, -⟩ := hL.mass n X U hUs
  set P : X → ℂ := fun x => MvPolynomial.eval (U.p x) (U.Δ ^ (E * k)) with hP
  have hm : V.MvPolynomialEvalCondition_3 (P * (h ^ k)⁻¹) :=
    (hHfhol_8 _ _ (hmodImpl _ (aevalEqEvalEval _))
      (hHfhol_2 _ (hmodImpl _ (powGt_4 hL hUs hh k)) fun x hx => pow_ne_zero _ (listHeightLog x hx))).2
  have hm0 : ∀ x ∈ V.Ω, (P * (h ^ k)⁻¹) x ≠ 0 := by
    intro x hx
    simp only [hP, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (hUs.2.1 x (hVU x hx))) (inv_ne_zero (pow_ne_zero _ (listHeightLog x hx)))
  have hSubmoduleIdentity_12 : V.ContinuousOnClosedBallCondition ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span hHfhol_6)
  apply dimBound_28 (LinearMap.mulLeft ℂ (V.Ω.indicator (P * (h ^ k)⁻¹))) (hFiniteDimensionalEqSubmodule _ hSubmoduleIdentity_12).2.1
  · intro σ hσ
    have hInrIdentity_32 : U.MvPolynomialEvalCondition_3 σ := (pullInProof_23 ψ hψ).2.2.1 σ (Or.inr hσ)
    obtain ⟨C, hC⟩ := hbound σ hσ
    refine ⟨?_, ?_, C, ?_⟩
    · refine (hHfhol_3 _ _ (hHfhol_8 _ _ hm (hmodImpl _ hInrIdentity_32)).2 fun x hx => ?_).1
      simp [Set.indicator_of_mem hx]
    · intro x hx
      simp [Set.indicator_of_notMem hx]
    · intro x hx
      have hb := hC x hx
      have ha : 0 < ‖h x‖ ^ k := pow_pos (norm_pos_iff.2 (listHeightLog x hx)) k
      have he : Real.exp (((k : ℝ) • V.α) x) = (1 + detIdentity (V.p x)) ^ k := by
        rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, SpaceMvPolynomialIsCoveringMapOnData.α, Real.exp_log (by
          have := valueNonneg_9 (V.p x); linarith)]
      rw [he, LinearMap.mulLeft_apply, Pi.mul_apply, Set.indicator_of_mem hx]
      simp only [hP, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, map_pow, norm_mul, norm_inv, norm_pow]
      rw [show (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (E * k) * (‖h x‖ ^ k)⁻¹ * ‖σ x‖) ^ 2 =
          ‖σ x‖ ^ 2 * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * (E * k)) / (‖h x‖ ^ k) ^ 2 by
        field_simp; ring, div_le_iff₀ (by positivity)]
      calc _ ≤ _ := hb
        _ = _ := by ring
  · intro f hf supportInProof_11
    have hfA : f ∈ U.isBoundedAtImInftyGtModularForm ψ := (hspanImpl ψ).subset (SetLike.mem_coe.2 hf)
    obtain ⟨hfhol, hHfhol_7, -⟩ := hfA
    refine fEqZero_52 hL hU hUV hfhol hHfhol_7 fun x hx => ?_
    have := congrFun supportInProof_11 x
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Set.indicator_of_mem hx, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (hm0 x hx)

theorem submoduleSubsetSpan_3 : ModelConditionCondition_92 := by
  intro hL _ hfholInProof_7 hfholInProof_10 _ hfholInProof_6 hfholInProof_8 n X _ U φ hU hφ hvol ε hε
  have hUs := hU.1
  obtain ⟨-, -, -, -, -, -, hDim_2, -⟩ := hL.detIdentityZeroLeOne (n + 1) X U hUs
  have hSubmoduleIdentity_44 : U.ContinuousOnClosedBallCondition U.α := Submodule.subset_span hDim_2
  have hα0 : ∀ x, 0 ≤ U.α x := fun x =>
    Real.log_nonneg (by have := valueNonneg_9 (U.p x); linarith)
  set φ' : X → ℝ := φ + (ε / 2) • U.α with hφ'
  have hSubmoduleIdentity_87 : U.ContinuousOnClosedBallCondition φ' := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hSubmoduleIdentity_44)
  obtain ⟨E, c, hdom⟩ := hfholInProof_8 (n + 1) X U φ' hUs hSubmoduleIdentity_87
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨l, hl⟩ := exists_nat_gt ((c + 1) / (ε / 2))
  have hclImpl : (c : ℝ) + 1 ≤ l * (ε / 2) := ((div_lt_iff₀ hε2).1 hl).le
  have hLogEqMulPos : (0 : ℝ) < l := lt_of_le_of_lt (by positivity) hl
  have hAlgebraMapNeZero : 0 < l := by exact_mod_cast hLogEqMulPos
  obtain ⟨r, W, hW, hHfhol_10⟩ := hdom l
  have key : ∀ D : ℝ, 0 ≤ D → (∀ k : ℕ, 1 ≤ k → (dim (U.isBoundedAtImInftyGtModularForm ((k : ℝ) • (l : ℝ) • φ')) : ℝ) ≤
      D * ((k + (n + 1)).choose (n + 1) : ℕ)) → (l : ℝ) ^ (n + 1) * U.integralIdentity φ ≤ D := by
    intro D hD hdim
    obtain ⟨-, hhom, -⟩ := hfholInProof_10 n X U φ hU hφ
    rw [← hhom l hLogEqMulPos]
    refine le_of_forall_lt_imp_le_of_dense fun c' hc' => ?_
    have evalIdentity_510 := (hfholInProof_7 n X U ((l : ℝ) • φ) c' hUs (Submodule.smul_mem _ _ hφ)).2 hc' (l * (ε / 2))
      (by positivity)
    refine cLeD (n := n) hD ((evalIdentity_510.and_eventually (eventually_ge_atTop 1)).mono ?_)
    rintro k ⟨hk, hk1Impl⟩
    have hw : (k : ℝ) • ((l : ℝ) • φ + ((l : ℝ) * (ε / 2)) • U.α) = (k : ℝ) • (l : ℝ) • φ' := by
      funext x
      simp only [hφ', Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    rw [hw] at hk
    calc _ ≤ _ := hk
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdim k hk1Impl) (by positivity)
  by_cases hPolynomialGtAlgebraMap : W = 0
  · exfalso
    have h0 := key 0 le_rfl fun k hk => ?_
    · have : 0 < (l : ℝ) ^ (n + 1) * U.integralIdentity φ := by positivity
      linarith
    · rw [zero_mul, Nat.cast_nonpos]
      refine dimEqZero_3 fun σ hσ => ?_
      have hkInProof : (0 : ℝ) < k := by exact_mod_cast hk
      obtain ⟨C, hC⟩ := hHfhol_10 k hkInProof σ hσ
      funext x
      by_cases hx : x ∈ U.Ω
      · have hb := hC x hx
        have hsq : sNeMass W x = 0 := by simp [hPolynomialGtAlgebraMap, sNeMass, detIdentity]
        rw [hsq, mul_zero] at hb
        have hΔ : 0 < ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (2 * E) := pow_pos (norm_pos_iff.2 (hUs.2.1 x hx)) _
        have h1 : ‖σ x‖ ^ (2 / (k : ℝ)) = 0 := by
          refine le_antisymm ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          by_contra hNeInProof
          push Not at hNeInProof
          have := mul_pos hNeInProof hΔ
          linarith
        rw [Real.rpow_eq_zero (norm_nonneg _) (by positivity)] at h1
        simpa using h1
      · exact hσ.2.1 x hx
  have hAddIdentity_72 : U.ContinuousOnClosedBallCondition ((l : ℝ) • φ' + (c : ℝ) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hSubmoduleIdentity_87) (Submodule.smul_mem _ _ hSubmoduleIdentity_44)
  obtain ⟨V, h, C₂, ⟨⟨J, hUV⟩, h', hHfhol_11, hExpEqMulPos⟩, hInrIdentity_8, hHfhol_5⟩ :=
    hfholInProof_6 (n + 1) r X U ((l : ℝ) • φ' + (c : ℝ) • U.α) W hU hAddIdentity_72 hW hPolynomialGtAlgebraMap
  have hVU : ∀ x ∈ V.Ω, x ∈ U.Ω := by
    obtain ⟨-, -, ⟨g, -, hBaseChangeDistinct, -⟩, -⟩ := hUV
    intro x hx
    rw [hBaseChangeDistinct] at hx
    exact hx.1
  refine ⟨V, l, hAlgebraMapNeZero, ⟨⟨J, hUV⟩, h', ?_, hExpEqMulPos⟩, ?_⟩
  · obtain ⟨t2SpaceInProof_4, hoff, C, hC⟩ := hHfhol_11
    refine ⟨t2SpaceInProof_4, hoff, max C 0, fun x hx => ?_⟩
    have hle : ((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x ≤ ((l : ℝ) • (φ + ε • U.α) - V.α) x := by
      have := mul_le_mul_of_nonneg_right hclImpl (hα0 x)
      simp only [hφ', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
    calc ‖h' x‖ ^ 2 ≤ C * Real.exp (((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x) := hC x hx
      _ ≤ max C 0 * Real.exp (((l : ℝ) • φ' + (c : ℝ) • U.α + U.α - V.α) x) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle) (le_max_right _ _)
  · have hVs : V.MvPolynomialEvalCondition := hUV.1
    have hdim : ∀ k : ℕ, 1 ≤ k → dim (U.isBoundedAtImInftyGtModularForm ((k : ℝ) • (l : ℝ) • φ')) ≤ dim (V.isBoundedAtImInftyGtModularForm ((k : ℝ) • V.α)) := by
      intro k hk
      have hkInProof : (0 : ℝ) < k := by exact_mod_cast hk
      refine dimBound_49 hL hU hUV (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hSubmoduleIdentity_87)) E k hInrIdentity_8
        (fun x hx => (hHfhol_5 x hx).1) fun σ hσ => ?_
      obtain ⟨C₁, hC₁⟩ := hHfhol_10 k hkInProof σ hσ
      exact ⟨(max C₁ 0 * C₂) ^ k, fun x hx => powLeMax_45 hk (norm_nonneg _) (norm_nonneg _)
        (valueNonneg_9 _) (by have := valueNonneg_9 (U.p x); linarith) (hC₁ x (hVU x hx)) (hHfhol_5 x hx).2⟩
    have hfinalImpl := key V.asIdealEqP (Nat.cast_nonneg _) fun k hk => by
      have h1 := (hdim k hk).trans ((hL.sliceInProof (n + 1) X V hVs).1 k)
      exact_mod_cast h1
    exact_mod_cast hfinalImpl

end Arithmetic.MilnorWood.VolumePositivity
