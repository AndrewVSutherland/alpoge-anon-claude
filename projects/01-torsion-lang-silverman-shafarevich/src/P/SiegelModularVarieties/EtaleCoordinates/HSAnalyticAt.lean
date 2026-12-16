import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.IdealConditionCondition

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelModularVarieties.SequenceOfBlowupsCondition

private lemma mulNonneg_16 {u : ℂ} (hreImpl : |u.re| ≤ 1) (himImpl : 1 ≤ u.im) :
    0 ≤ zilberPinkHeightsIdentity u ∧ zilberPinkHeightsIdentity u ≤ 5 * u.im := by
  have hpos : 0 < u.im := by linarith
  have hn : ‖u + I‖ ^ 2 = u.re ^ 2 + (u.im + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.I_re, Complex.add_im, Complex.I_im, add_zero]
    ring
  have hAbsReLeNormIdentity : u.re ^ 2 ≤ 1 := by
    have := abs_le.mp hreImpl
    nlinarith
  refine ⟨div_nonneg (sq_nonneg _) hpos.le, ?_⟩
  rw [zilberPinkHeightsIdentity, div_le_iff₀ hpos, hn]
  nlinarith [mul_nonneg (sub_nonneg.2 himImpl) (by linarith : (0 : ℝ) ≤ 4 * u.im + 2)]

private lemma submoduleEqV_7 (exactsSubmoduleIdentity : SubmoduleSubalgebraSubringCondition) {g : ℕ} {γ : submoduleAddSubmonoid g} {v : submoduleInProof_9 g}
    (hden : (den γ.1 (sym v)).det ≠ 0) : submoduleInProof_13 γ⁻¹ (submoduleInProof_13 γ v) = v := by
  have h := (((exactsSubmoduleIdentity g v).2 γ hden).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (exactsSubmoduleIdentity g v).1] at h
  exact h.symm

private lemma submoduleEqV_8 (exactsSubmoduleIdentity : SubmoduleSubalgebraSubringCondition) {g : ℕ} {γ : submoduleAddSubmonoid g} {v : submoduleInProof_9 g}
    (hden : (den (γ⁻¹).1 (sym v)).det ≠ 0) : submoduleInProof_13 γ (submoduleInProof_13 γ⁻¹ v) = v := by
  have h := submoduleEqV_7 exactsSubmoduleIdentity (γ := γ⁻¹) hden
  rwa [inv_inv] at h

theorem locInProof_24 : SubgroupMvPolynomialCondition_3 := by
  intro exactsSubmoduleIdentity analyticOnNhdInProof_3 k3 g d e _ _ h S Γ hS g' X φ hφ hinv f hf hfh
  obtain ⟨hLeInfIdentity, hHS_11, hWittVectorIdentity_10⟩ := hφ.matrixEqFinitePlace
  have hI : I ∈ HsInProof := by simp [HsInProof]
  obtain ⟨r, hr, 𝓑, hLoc_7, memUnivPi, hcov⟩ := hS.loc (f I) (hfh I hI)
  choose! mvPolynomialSubring_2 hFinrankEqBy_2 using k3 g'
  set A : ℝ := 125 * (2 + ∑ σ ∈ hLoc_7.toFinset, |mvPolynomialSubring_2 (X.pr (σ (f I)).1)|) with hA
  have hsum : 0 ≤ ∑ σ ∈ hLoc_7.toFinset, |mvPolynomialSubring_2 (X.pr (σ (f I)).1)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hA2 : 2 ≤ A := by rw [hA]; linarith
  have hLogLeAdd_3 : 0 ≤ Real.log A := Real.log_nonneg (by linarith)
  refine ⟨hLeInfIdentity * Real.log A + 3 * hLeInfIdentity, fun u hreImpl himImpl q hq => ?_⟩
  have hu : u ∈ HsInProof := show 0 < u.im by linarith
  obtain ⟨β, hHS_10, hLatticeEqBy, hWittVectorIdentity⟩ := analyticOnNhdInProof_3 g d e h S Γ hS f hf hfh u hu q hq
  subst hLatticeEqBy
  have hcen : f I ∈ ball (f I) r := mem_ball_self hr
  obtain ⟨γ, hγ, σ, hσ, hyyInProof⟩ := hcov _ (hWittVectorIdentity I hI) hcen
  have hInrIdentityIdentity : β I = inrIdentity γ (σ (f I)) := hyyInProof
  have hIsLtIdentity : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hS' : ∀ v ∈ HsInProof, (f v, inrIdentity γ⁻¹ (β v)) ∈ S := fun v hvImpl => hS.intermediateFieldAlgebraicNumbers _ hIsLtIdentity _ (hWittVectorIdentity v hvImpl)
  have ballInProof_13 : (f I, σ (f I)) ∈ S := (memUnivPi σ hσ).2 _ hcen
  have hbase : submoduleInProof_13 γ⁻¹ (β I).1 = (σ (f I)).1 := by
    rw [hInrIdentityIdentity]
    exact submoduleEqV_7 exactsSubmoduleIdentity ((hS.mem _ ballInProof_13).2 γ hγ)
  let α : ℂ → submoduleInProof_9 g' := fun v => X.pr (submoduleInProof_13 γ⁻¹ (β v).1)
  have hAnalyticOnNhdEqBy : AnalyticOnNhd ℂ α HsInProof := by
    intro v hvImpl
    have hden := (hS.mem _ (hWittVectorIdentity v hvImpl)).2 _ hIsLtIdentity
    have hb : AnalyticAt ℂ (fun y => (β y).1) v := analyticAt_fst.comp (f := β) (hHS_10 v hvImpl)
    have ha : AnalyticAt ℂ (submoduleInProof_13 γ⁻¹) (β v).1 := ((exactsSubmoduleIdentity g _).2 _ hden).1
    have hc : AnalyticAt ℂ (fun y => submoduleInProof_13 γ⁻¹ (β y).1) v := ha.comp (f := fun y => (β y).1) hb
    have hp : AnalyticAt ℂ X.pr (submoduleInProof_13 γ⁻¹ (β v).1) := (X.analyticAtGtPolynomial _ (hS' v hvImpl)).1
    exact hp.comp (f := fun y => submoduleInProof_13 γ⁻¹ (β y).1) hc
  have hMapsToEqHS : Set.MapsTo α HsInProof (submoduleInProof_11 g') := fun v hvImpl => (X.analyticAtGtPolynomial _ (hS' v hvImpl)).2
  have hv0Impl : X.pr (σ (f I)).1 ∈ submoduleInProof_11 g' := (X.analyticAtGtPolynomial _ ballInProof_13).2
  have hCardEqBy_37 : α I = X.pr (σ (f I)).1 := congrArg X.pr hbase
  have hJImpl := hFinrankEqBy_2 _ hv0Impl α hAnalyticOnNhdEqBy hMapsToEqHS hCardEqBy_37 u hu
  have hAevalIdentity_17 : φ (X.pr (β u).1) = φ (α u) := by
    have hq1Impl : submoduleInProof_13 γ (submoduleInProof_13 γ⁻¹ (β u).1) = (β u).1 :=
      submoduleEqV_8 exactsSubmoduleIdentity ((hS.mem _ hq).2 _ hIsLtIdentity)
    have he := X.zMod_5 ⟨γ, hγ⟩ (f u, inrIdentity γ⁻¹ (β u)) (hS' u hu)
    dsimp only [inrIdentity] at he
    rw [hq1Impl] at he
    rw [he]
    exact hinv ⟨γ, hγ⟩ (α u) (hMapsToEqHS hu)
  obtain ⟨hk0Impl, hMulEqMulLeMul⟩ := mulNonneg_16 hreImpl himImpl
  have hy : 0 < u.im := hu
  have hSubmatrixIdentity : |mvPolynomialSubring_2 (X.pr (σ (f I)).1)| ≤ ∑ τ ∈ hLoc_7.toFinset, |mvPolynomialSubring_2 (X.pr (τ (f I)).1)| :=
    Finset.single_le_sum (f := fun τ => |mvPolynomialSubring_2 (X.pr (τ (f I)).1)|) (fun _ _ => abs_nonneg _)
      (hLoc_7.mem_toFinset.2 hσ)
  have hy3Impl : 1 ≤ u.im ^ 3 := one_le_pow₀ himImpl
  have hbound : ∀ i j, |castAddNatAdd (α u) i j| ≤ A * u.im ^ 3 := by
    intro i j
    have hk3 : zilberPinkHeightsIdentity u ^ 3 ≤ (5 * u.im) ^ 3 := pow_le_pow_left₀ hk0Impl hMulEqMulLeMul 3
    have h1 : mvPolynomialSubring_2 (X.pr (σ (f I)).1) * zilberPinkHeightsIdentity u ^ 3 ≤ |mvPolynomialSubring_2 (X.pr (σ (f I)).1)| * zilberPinkHeightsIdentity u ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hk0Impl 3)
    have h2 : |mvPolynomialSubring_2 (X.pr (σ (f I)).1)| * zilberPinkHeightsIdentity u ^ 3 ≤ |mvPolynomialSubring_2 (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 :=
      mul_le_mul_of_nonneg_left hk3 (abs_nonneg _)
    have h3 : |mvPolynomialSubring_2 (X.pr (σ (f I)).1)| * u.im ^ 3 ≤
        (2 + ∑ τ ∈ hLoc_7.toFinset, |mvPolynomialSubring_2 (X.pr (τ (f I)).1)|) * u.im ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hy.le 3)
    calc |castAddNatAdd (α u) i j| ≤ mvPolynomialSubring_2 (X.pr (σ (f I)).1) * zilberPinkHeightsIdentity u ^ 3 := hJImpl i j
      _ ≤ |mvPolynomialSubring_2 (X.pr (σ (f I)).1)| * (5 * u.im) ^ 3 := h1.trans h2
      _ ≤ A * u.im ^ 3 := by rw [hA]; nlinarith
  have hX2 : 2 ≤ A * u.im ^ 3 := by nlinarith
  have hHboundIdentity := hWittVectorIdentity_10 (α u) (hMapsToEqHS hu) _ hX2 hbound
  have differentiableOnEqExp : Real.log (A * u.im ^ 3) = Real.log A + 3 * Real.log u.im := by
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
    push_cast
    ring
  have hLogEqBy_9 : 0 ≤ Real.log u.im := Real.log_nonneg himImpl
  rw [hAevalIdentity_17]
  rw [differentiableOnEqExp] at hHboundIdentity
  nlinarith [mul_nonneg (mul_nonneg hHS_11 hLogLeAdd_3) hLogEqBy_9]

end SiegelModularVarieties.SequenceOfBlowupsCondition
