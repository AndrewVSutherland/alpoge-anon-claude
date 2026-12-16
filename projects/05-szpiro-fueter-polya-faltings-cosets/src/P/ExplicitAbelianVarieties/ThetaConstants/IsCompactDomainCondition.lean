import P.ExplicitAbelianVarieties.ThetaConstants.Matrix
import P.ExplicitAbelianVarieties.ThetaConstants.CardElim
import P.ExplicitAbelianVarieties.ThetaConstants.MvPowerSeriesEqZero
import P.ExplicitAbelianVarieties.ThetaConstants.MvPolynomialValuation

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Arithmetic.AbelianHeights MvPolynomial QExpansionSystems

def siegel_2 (g M : ℕ) : Set (CharZeroDerivationRankGermData g M → ℂ) :=
  {p | ∃ τ, SiegelImpl τ ∧ ∃ c : ℂ, c ≠ 0 ∧ p = c • expInProof M τ}

noncomputable def mvPowerSeries_10 {K : Type} [CommRing K] {g : ℕ} (M : ℕ) (ζ : K)
    (b : CharZeroDerivationRankGermData g M) :
    MvPowerSeries (Sym2 (Fin g)) K := fun d =>
  ∑ v ∈ Fintype.piFinset fun _ : Fin g => Finset.Icc (-d.degree : ℤ) d.degree with
    (∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)) ∧ ∀ i j, d s(i, j) = (v i + v j).natAbs ^ 2,
      ζ ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat

def FactorialSiegelCondition : Prop :=
  ∀ g M : ℕ, factorialInProof g ≤ M → 4 ∣ M → ∀ p : CharZeroDerivationRankGermData g M → ℂ, p ∈ siegel_2 g M ↔
  (∃ χ, PhaseCondition χ ∧ ∀ c, p (χ c) ≠ 0) ∧ ∀ G : MvPolynomial _ ℂ,
    G.IsHomogeneous (systemInProof (factorialInProof_107 g M)) →
    (∀ q ∈ siegel_2 g M, eval q G = 0) → eval p G = 0

def FactorialMvPolynomialCondition_2 : Prop :=
  ∀ g M : ℕ, factorialInProof g ≤ M → 4 ∣ M → ∀ (k : ℕ) (G : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ),
  G.IsHomogeneous k → ((∀ q ∈ siegel_2 g M, eval q G = 0) ↔ ∀ d : _ →₀ ℕ,
    d.degree ≤ factorialInProof_107 g M ^ 3 * k →
    MvPowerSeries.coeff d (aeval (mvPowerSeries_10 M (expInProof_3 (2 / M ^ 2))) G) = 0)

def _root_.QExpansionSystems.System.IsCompactDomainCondition {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B) (χ : γ → ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ≠ 0) ∧ ∀ ξ ∈ X.reduced, (∀ c, δ * ‖X.value s ξ‖ ≤ ‖X.value s ξ (χ c)‖) →
    ξ ∈ K

end ExplicitAbelianVarieties

end

section

namespace QExpansionSystems

open MvPolynomial Filter Topology

namespace System

variable {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} {X : System σ ι S B} {χ : γ →
    ι}

private def presheafIdentity (X : System σ ι S B) (s : S) (x : ℂ × (σ → ℂ)) : ι → ℂ := x.1 • X.value s x.2

private theorem reducedDistinct {p : ι → ℂ} (hp : p ∈ X.coneImpl) :
    ∃ s, ∃ x : ℂ × (σ → ℂ), x.1 ≠ 0 ∧ x.2 ∈ X.reduced ∧ presheafIdentity X s x = p := by
  obtain ⟨s, ξ, hξ, c, hc, rfl⟩ := hp
  obtain ⟨s', finiteIndexInProof, hAevalIffEval, c', hc', h⟩ := X.reduce s ξ hξ
  exact ⟨s', (c * c', finiteIndexInProof), mul_ne_zero hc hc', hAevalIffEval, by rw [presheafIdentity, h, smul_smul]⟩

private theorem analyticAtPresheafIdentity (s : S) {x : ℂ × (σ → ℂ)} (hx : x.2 ∈ X.domain) :
    AnalyticAt ℂ (presheafIdentity X s) x :=
  analyticAt_fst.smul ((X.analyticOnNhdValue s _ hx).comp analyticAt_snd)

private theorem presheafIdentityMemCone {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0)
    (hx : x.2 ∈ X.domain) :
    ∀ᶠ z in 𝓝 x, presheafIdentity X s z ∈ X.coneImpl := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0,
    continuous_snd.continuousAt.eventually (X.isOpen.mem_nhds hx)] with z h1 h2 using ⟨s, z.2, h2,
      z.1, h1, rfl⟩

private theorem coneMembership (hX : X.ReducedHasDerivAtCondition id) (hχ : X.IsCompactDomainCondition χ) :
    ∀ p ∈ X.coneImpl, ∃ (φ : ℂ × (σ → ℂ) → ι → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.coneImpl) ∧ ∀ v, fderiv ℂ φ e v = 0 → v = 0 := by
  intro p hp
  obtain ⟨s, ⟨c, ξ⟩, hc, hξ, rfl⟩ := reducedDistinct hp
  have hd := X.hReducedSubsetDomain hξ
  refine ⟨presheafIdentity X s, (c, ξ), analyticAtPresheafIdentity s hd, rfl, presheafIdentityMemCone hc hd, ?_⟩
  rintro ⟨a, w⟩ hvImpl
  have hg := (X.analyticOnNhdValue s _ hd).differentiableAt.hasFDerivAt
  have hφ := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, ξ))).smul (hg.comp (c, ξ) hasFDerivAt_snd)
  have hrel : c • fderiv ℂ (X.value s) ξ w + a • X.value s ξ = 0 := by
    rw [show fderiv ℂ (presheafIdentity X s) (c, ξ) = _ from hφ.fderiv] at hvImpl
    simpa using hvImpl
  have hw : w = 0 := hX s ξ hξ (-a / c) w fun l => by
    have hl : HasDerivAt (fun t : ℂ => ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add ξ
    refine (hasDerivAt_pi.1 (hg.comp_hasDerivAt_of_eq 0 hl (by simp)) l).congr_deriv ?_
    have hc' : c ≠ 0 := hc
    have e : c * fderiv ℂ (X.value s) ξ w l + a * X.value s ξ l = 0 := congrFun hrel l
    rw [id]
    field_simp
    linear_combination e
  obtain ⟨K, -, -, h1, h2⟩ := hχ s 1 one_pos
  have h0 : X.value s ξ ≠ 0 := fun h => h1 ξ (h2 ξ hξ fun _ => by simp [h]) h
  have ha : a = 0 := by simpa [hw, h0] using hrel
  rw [ha, hw, Prod.mk_zero_zero]

private theorem pMemCone [Finite γ] [Nonempty γ] (hχ : X.IsCompactDomainCondition χ) :
    ∀ p ∈ closure X.coneImpl, (∀ c, p (χ c) ≠ 0) → p ∈ X.coneImpl := by
  intro p hp h0
  obtain ⟨δ, hδ, integerInProof_21⟩ : ∃ δ > (0 : ℝ), ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := by
    have h : ∀ᶠ δ : ℝ in 𝓝 0, ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := eventually_all.2 fun c =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using h0 c)
    exact ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin (f := 𝓝[>] 0)).exists.imp
      fun _ k => ⟨k.2, k.1⟩
  choose K hK hd h1 h2 using fun s => hχ s δ hδ
  choose m hm hMinpolyIdentity using fun s =>
    (hK s).exists_forall_le' ((X.analyticOnNhdValue s).continuousOn.mono (hd s)).norm
    fun ξ hξ => norm_pos_iff.2 (h1 s ξ hξ)
  have hU : IsOpen ((⋂ c, {q : ι → ℂ | δ * ‖q‖ < ‖q (χ c)‖}) ∩ {q | ‖q‖ < ‖p‖ + 1}) :=
    (isOpen_iInter_of_finite fun c => isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt continuous_norm continuous_const)
  have hT : IsCompact (⋃ s, presheafIdentity X s '' (Metric.closedBall 0 ((‖p‖ + 1) / m s) ×ˢ K s)) :=
    isCompact_iUnion fun s => ((isCompact_closedBall _ _).prod (hK s)).image_of_continuousOn
      fun x hx => (analyticAtPresheafIdentity s (hd s hx.2)).continuousAt.continuousWithinAt
  have hpT := closure_minimal ?_ hT.isClosed (hU.inter_closure ⟨⟨Set.mem_iInter.2 integerInProof_21,
    lt_add_one ‖p‖⟩, hp⟩)
  · obtain ⟨s, x, hx, rfl⟩ := Set.mem_iUnion.1 hpT
    exact ⟨s, x.2, hd s hx.2, x.1, left_ne_zero_of_mul (h0 (Classical.arbitrary γ)), rfl⟩
  · rintro q ⟨⟨hq1Impl, hq2Impl⟩, hq⟩
    obtain ⟨s, x, hc, hx, rfl⟩ := reducedDistinct hq
    have hxK := h2 s _ hx fun c => by
      have k : δ * ‖x.1 • X.value s x.2‖ < ‖x.1 * X.value s x.2 (χ c)‖ := Set.mem_iInter.1 hq1Impl c
      rw [norm_smul, norm_mul, mul_left_comm] at k
      exact le_of_mul_le_mul_left k.le (norm_pos_iff.2 hc)
    refine Set.mem_iUnion.2 ⟨s, x, ⟨?_, hxK⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ (hm s)]
    exact (mul_le_mul_of_nonneg_left (hMinpolyIdentity s _ hxK) (norm_nonneg _)).trans
      ((norm_smul x.1 (X.value s x.2)).ge.trans (le_of_lt hq2Impl))

private theorem evalEqZero_79 (G : MvPolynomial ι ℂ) :
    ∀ p ∈ X.coneImpl, (∀ᶠ q in 𝓝[X.coneImpl] p, eval q G = 0) → ∀ q ∈ X.coneImpl, eval q G = 0 := by
  rintro p hp hG _ ⟨s', ζ, hζ, d, -, rfl⟩
  obtain ⟨s, x, hc, hx, rfl⟩ := reducedDistinct hp
  obtain ⟨ξ, hξ, c, -, h⟩ := X.conjugate s' s ζ hζ
  have hd := X.hReducedSubsetDomain hx
  have hA : AnalyticOnNhd ℂ (fun x => eval (presheafIdentity X s x) G) (Set.univ ×ˢ X.domain) := fun x hx =>
    (AnalyticOnNhd.eval_mvPolynomial G _ (Set.mem_univ _)).comp (analyticAtPresheafIdentity s hx.2)
  rw [h, smul_smul]
  change eval (presheafIdentity X s (d * c, ξ)) G = 0
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_univ.prod X.isPreconnected)
    (z₀ := x) ⟨Set.mem_univ _, hd⟩ ((tendsto_nhdsWithin_iff.2
      ⟨(analyticAtPresheafIdentity s hd).continuousAt, presheafIdentityMemCone hc hd⟩).eventually hG)
    (Set.mk_mem_prod (Set.mem_univ (d * c)) hξ)

end System

theorem System.isIntegralGtPow_2 {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B)
    (hX : X.ReducedHasDerivAtCondition id) {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → ι} (hχ : X.IsCompactDomainCondition χ) {p : ι →
      ℂ}
    (h₀ : ∀ c, p (χ c) ≠ 0) (hp : ∀ G : MvPolynomial ι ℂ, G.IsHomogeneous (systemInProof B) →
      (∀ q ∈ X.coneImpl, eval q G = 0) → eval p G = 0) : p ∈ X.coneImpl := by
  have ne (c : γ) : ∃ q ∈ X.coneImpl, q (χ c) ≠ 0 := by
    by_contra h
    push Not at h
    have r : systemInProof B ≠ 0 := mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
    have k := hp (MvPolynomial.X (χ c) ^ systemInProof B) (isHomogeneous_X_pow _ _) fun q hq => by
      simp [h q hq, r]
    simp [h₀ c] at k
  obtain ⟨w, hw⟩ := mvPolynomialIffClosure (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := systemInProof B) (T := X.coneImpl) (by
      rintro _ ⟨s, ξ, hξ, c, hc, rfl⟩ d hd
      exact ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, smul_smul _ _ _⟩)
    (coneMembership hX hχ) ne (pMemCone hχ) evalEqZero_79
      (mvPolynomialSingle σ ι S B X)
  exact pMemCone hχ p
    (pMemClosure hw (fun e => h₀ (Classical.arbitrary γ) (congrFun e _)) hp) h₀

end QExpansionSystems

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Arithmetic.AbelianHeights MvPolynomial QExpansionSystems

variable {g M : ℕ}

private theorem hasSumGtSum_3 {Λ D : Type} {f : Λ → ℂ} {a : ℂ} (h : HasSum f a) (n : Λ → D) (s : D →
    Finset Λ)
    (h1 : ∀ d, ∀ v ∈ s d, n v = d) (h2 : ∀ v, v ∉ s (n v) → f v = 0) :
      HasSum (fun d => ∑ v ∈ s d, f v) a := by
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 h).sigma fun d => ?_
  refine (hasSum_subtype_iff_indicator (s := {v | n v = d}) (f := f)).2 ?_
  rw [← Finset.sum_congr rfl fun v hvImpl => Set.indicator_of_mem (s := {v | n v = d}) (h1 d v hvImpl) f]
  refine hasSum_sum_of_ne_finset_zero fun v hvImpl => Set.indicator_apply_eq_zero.2 fun e => h2 v ?_
  rwa [show n v = d from e]

private theorem expIdentity_315 (hM : M ≠ 0) (N : ℤ) :
    expInProof_3 (2 / M ^ 2) ^ (N % (M : ℤ) ^ 2).toNat = expInProof_3 (2 * N / M ^ 2) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h0 : ((M : ℤ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : (((N % (M : ℤ) ^ 2).toNat : ℕ) : ℂ) = N - M ^ 2 * (N / (M : ℤ) ^ 2 : ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg N h0), Int.emod_def]
    push_cast
    rfl
  rw [expInProof_3, ← Complex.exp_nat_mul, h1, ← mul_one (Complex.exp _),
    ← expEqOne_3 (N / (M : ℤ) ^ 2), expInProof_3, expInProof_3,
    ← Complex.exp_add]
  congr 1
  field_simp
  ring

private theorem degreeBoundInProof_8 (v : Fin g → ℤ) (i : Fin g) :
    |v i| ≤ (kindInProof v).degree := by
  have h : (v i + v i).natAbs ^ 2 ≤ (kindInProof v).degree := Finsupp.le_degree s(i, i) (kindInProof v)
  have h2 := (Nat.le_self_pow two_ne_zero _).trans h
  rw [Int.abs_eq_natAbs]
  omega

theorem powGt_8 (hM : M ≠ 0) (b : CharZeroDerivationRankGermData g M) :
    SummableExpCondition {ξ | IsSymmPosDefCondition (matrixInProof_94 M ξ)}
    (mvPowerSeries_10 M (expInProof_3 (2 / M ^ 2)) b) fun ξ => expInProof M (matrixInProof_94 M ξ) b := by
  intro ξ hξ
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ :=
    fun x => expInProof_3 (2 / M ^ 2) ^ ((∑ i, x i * (b.2 i : ℕ)) % (M : ℤ) ^ 2).toNat
  let F : (Fin g → ℤ) → ℂ := fun x =>
    if ∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ) then c x * expInProof_13 (kindInProof x) ξ else 0
  have hvImpl : ∀ l i, (M : ℂ) * mvPolynomialPolynomial_4 (explicitBounds_4 b) l i = v l i := fun l i => by
    simp only [mvPolynomialPolynomial_4, explicitBounds_4, v]
    push_cast
    field_simp
  have hinj : Function.Injective v := fun l l' h => funext fun i =>
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hM : (M : ℤ) ≠ 0) (add_right_cancel (congrFun h i))
  have htermImpl : ∀ l, phaseInProof_2 b * term (matrixInProof_94 M ξ) (explicitBounds_4 b) l = F (v l) :=
    fun l => by
    have hd : ∀ i, (M : ℤ) ∣ v l i - (b.1 i : ℕ) := fun i => ⟨l i, add_sub_cancel_right _ _⟩
    simp only [F, c, ite_eq_left hd]
    rw [expIdentity_315 hM, term, sumIdentity_67 (hvImpl l), expIdentity_4, mul_left_comm, mul_comm,
      phaseInProof_2,
      ← expIdentity_4]
    congr 2
    simp only [dotProduct, explicitBounds_5, explicitBounds_4, v, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
    ring
  have h1 : HasSum (F ∘ v) (expInProof M (matrixInProof_94 M ξ) b) := by
    have h := (summableGtElim_2 hξ.2 (explicitBounds_4 b) none).of_norm.hasSum.mul_left
      (phaseInProof_2 b)
    rw [mulIdentity_20 hξ.1, ← elimIdentity_6 hξ.1]
    simpa only [Option.elim_none, one_mul, elimIdentity_8, Function.comp_def, ← htermImpl] using h
  have h2 : HasSum F (expInProof M (matrixInProof_94 M ξ) b) :=
    (hinj.hasSum_iff fun x hx => ite_eq_right fun hd => by
    choose l hl using hd
    exact hx ⟨l, funext fun i => (sub_eq_iff_eq_add.1 (hl i)).symm⟩).1 h1
  have hexpImpl : ∀ {d : Sym2 (Fin g) →₀ ℕ} {x : Fin g → ℤ},
    (∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2) →
      kindInProof x = d := fun h => Finsupp.ext fun s => Sym2.ind (fun i j => (h i j).symm) s
  have h3 := hasSumGtSum_3 h2 kindInProof (fun d => {x ∈ Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-d.degree : ℤ) d.degree | (∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ)) ∧
        ∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2})
    (fun d x hx => hexpImpl (Finset.mem_filter.1 hx).2.2) fun x hx => ite_eq_right fun hd => hx
      (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i =>
        Finset.mem_Icc.2 (abs_le.1 (degreeBoundInProof_8 x i)),
        hd, fun _ _ => rfl⟩)
  convert h3 using 2 with d
  rw [MvPowerSeries.coeff_apply, mvPowerSeries_10, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨-, hd, he⟩ := Finset.mem_filter.1 hx
  simp only [F, c, ite_eq_left hd, hexpImpl he]

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Arithmetic.AbelianHeights MvPolynomial QExpansionSystems

variable {g M : ℕ}

private theorem cardLePow_14 (hM : M ≠ 0) (p : PhaseSurjectiveSurjectivePhaseData g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → FactorialCarrier (Fin g) M → FactorialCarrier (Fin g) M × Polynomial.nthRootsFinset
    (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.powEqOne b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| PhaseSurjectiveSurjectivePhaseData.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b =>
      congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (FactorialCarrier (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem phaseEqOne_2 (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) (b : FactorialCarrier (Fin g) M) :
    ‖s.phase b * phaseInProof_2 (s.map b)‖ = 1 := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (s.powEqOne b) (by positivity),
    Complex.norm_eq_one_of_pow_eq_one (powEqOne_2 _) (by positivity), one_mul]

private theorem nullEqIntermediateField (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : IsSymmPosDefCondition Ω)
    (b : FactorialCarrier (Fin g) M) : ‖s.null Ω b‖ = ‖expInProof_6 Ω (explicitBounds_4 (s.map b))‖ := by
  rw [PhaseSurjectiveSurjectivePhaseData.null, mulIdentity_20 h.1, ← mul_assoc, norm_mul, phaseEqOne_2 hM,
    one_mul]

private theorem nullBound_5 (hM : M ≠ 0) (hL : factorialInProof g ≤ M) (s : PhaseSurjectiveSurjectivePhaseData g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixIsSymmHermiteHermiteData Ω) : 1 / 2 ≤ ‖s.null Ω‖ := by
  obtain ⟨b, hb⟩ := h.normBoundInProof_2 hL
  obtain ⟨a, rfl⟩ := s.surjective b
  exact (hb.trans_eq (nullEqIntermediateField hM _ h.pNeEval a).symm).trans (norm_le_pi_norm _ a)

private theorem cNeNull {s t : PhaseSurjectiveSurjectivePhaseData g M} {Ω W Z : Matrix (Fin g) (Fin g) ℂ}
    (hs : s.NullCondition Ω W)
    (ht : t.NullCondition Ω Z) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z := by
  obtain ⟨c, hc, h₁, -⟩ := hs
  obtain ⟨d, hd, k₁, -⟩ := ht
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, by rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]⟩

theorem valueIdentity_16 (hL : factorialInProof g ≤ M) (h₄ : 4 ∣ M) : ∃ (S : Type) (_ : Fintype S)
    (X : System (Sym2 (Fin g)) (CharZeroDerivationRankGermData g M) S (factorialInProof_107 g M)) (o : S),
      X.domain = {ξ | IsSymmPosDefCondition (matrixInProof_94 M ξ)} ∧
      X.domain.Nonempty ∧ X.coneImpl = siegel_2 g M ∧ X.ReducedHasDerivAtCondition id ∧ (∀ χ, PhaseCondition χ →
        X.IsCompactDomainCondition χ) ∧
      (∀ ξ, X.value o ξ = expInProof M (matrixInProof_94 M ξ)) ∧
      ∀ s i, ∃ (c : ℂ) (j : CharZeroDerivationRankGermData g M), ∀ ξ, X.value o ξ i = c * X.value s ξ j := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold factorialInProof; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  obtain ⟨fin, card⟩ := cardLePow_14 (g := g) hM PhaseSurjectiveSurjectivePhaseData.NullConditionCondition
  let := Fintype.ofFinite {s : PhaseSurjectiveSurjectivePhaseData g M // s.NullConditionCondition}
  have intermediateFieldFrame : 4 * (g + 1).factorial ≠ 0 := by positivity
  let X : System (Sym2 (Fin g)) (CharZeroDerivationRankGermData g M) {s : PhaseSurjectiveSurjectivePhaseData g M // s.NullConditionCondition}
    (factorialInProof_107 g M) :=
    { domain := {ξ | IsSymmPosDefCondition (matrixInProof_94 M ξ)}
      reduced := {ξ | MatrixIsSymmHermiteHermiteData (matrixInProof_94 M ξ)}
      value := fun s ξ => s.1.null (matrixInProof_94 M ξ)
      pos := by unfold factorialInProof_107; positivity
      cardLePow_3 := by
        refine (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (le_add_left ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
        nlinarith
      cardBound_10 := by
        rw [← Nat.card_eq_fintype_card, factorialInProof_107]
        omega
      isOpen := isOpenMatrix
      isPreconnected := isPreconnectedMatrix
      hReducedSubsetDomain := fun ξ hξ => MatrixIsSymmHermiteHermiteData.pNeEval hξ
      lamMemIcc := fun ξ hξ t ht => matrixGtAdd hξ ht
      domainGtNull := fun s b => by
        refine ((((keyElim g M (s.1.map b) none).mulGt_2 (isOfFinOrder_iff_pow_eq_one.2
          ⟨_, by positivity, powEqOne_2 (s.1.map b)⟩)).mulGt_2 (isOfFinOrder_iff_pow_eq_one.2
            ⟨_, by positivity, s.1.powEqOne b⟩)).congr fun ξ hξ => ?_).mono (le_add_left (by
              nlinarith))
        rw [PhaseSurjectiveSurjectivePhaseData.null, mulIdentity_20 hξ.1, elimIdentity_6 hξ.1,
          Option.elim_none, one_mul]
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixIdentity_89 hM k₁.1
        exact ⟨finiteIndexInProof, k₁, cNeNull h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := sNeFractionalIdeal h₁
        obtain ⟨t, k₃, k₄⟩ := existsNullCondition_2 hM h₂ h₁ k₂
        obtain ⟨finiteIndexInProof, rfl⟩ := matrixIdentity_89 hM k₁.symm
        exact ⟨⟨t, k₃⟩, finiteIndexInProof, k₁, cNeNull h₃ k₄⟩
      lower := fun ξ hξ t ht => by
        have im := ((factorialMatrix g).phaseInProof_3 _ hξ).shift (by
          simpa using intermediateFieldFrame) (B := factorialInProof_107 g M)
          (by rw [factorialInProof_107]; omega) ht
        have k := PhaseCondition_2.mvPolynomialPolynomial_3 (by positivity) im
        refine ⟨k, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_⟩
        rw [nullEqIntermediateField hM _ k, ← elimIdentityEq k.1]
        have e : ((2 * 12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ factorialInProof_107 g M :=
          Nat.cast_le.2 (by rw [factorialInProof_107]; omega)
        push_cast at e
        refine (normLePow_4 intermediateFieldFrame im _ _).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (nullBound_5 hM hL s.1 hξ) (Nat.cast_nonneg _)))
        linarith }
  obtain ⟨o, o₁, o₂⟩ := PhaseSurjectiveSurjectivePhaseData.nullEqPow (g := g) (M := M)
  refine ⟨_, inferInstance, X, ⟨o, o₁⟩, rfl, ?_, Set.ext fun p => ⟨?_, ?_⟩, fun s ξ hξ u v hd => ?_,
    fun χ hχ s δ hδ => ?_, fun ξ => (o₂ _).1, fun s i => ?_⟩
  · have h : IsSymmPosDefCondition (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) :=
      ⟨Matrix.isSymm_one.smul _, by
      convert Matrix.PosDef.one (n := Fin g) (R := ℝ) using 1
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply, e]⟩
    obtain ⟨ξ, hξ⟩ := matrixIdentity_89 hM h.1
    exact ⟨ξ, show IsSymmPosDefCondition (matrixInProof_94 M ξ) from hξ.symm ▸ h⟩
  · rintro ⟨s, ξ, hξ, c, hc, rfl⟩
    obtain ⟨Ω, h₁, d, hd, h₃, -⟩ := s.2.2 _ hξ
    exact ⟨Ω, h₁, c * d⁻¹, mul_ne_zero hc (inv_ne_zero hd), by rw [mul_smul, h₃, inv_smul_smul₀ hd]⟩
  · rintro ⟨Ω, h, c, hc, rfl⟩
    obtain ⟨ξ, rfl⟩ := matrixIdentity_89 hM h.1
    exact ⟨⟨o, o₁⟩, ξ, h, c, hc, congrArg (c • ·) (o₂ _).1.symm⟩
  · refine valueEqZero_80 hM (MatrixIsSymmHermiteHermiteData.vEqZero_2 hξ hL (matrixIsSymm_2 v)
      (c := u) fun b => ?_)
    obtain ⟨a, rfl⟩ := s.1.surjective b
    have p0 : s.1.phase a * phaseInProof_2 (s.1.map a) ≠ 0 := by
      rw [← norm_ne_zero_iff, phaseEqOne_2 hM]
      exact one_ne_zero
    have k := (hd a).const_mul (s.1.phase a * phaseInProof_2 (s.1.map a))⁻¹
    simp only [X, id, PhaseSurjectiveSurjectivePhaseData.null, mulIdentity_20 (matrixIsSymm_2 _),
      ← mul_assoc (s.1.phase a),
      mul_left_comm u, inv_mul_cancel_left₀ p0] at k
    simpa only [matrixIdentity_105] using k
  · obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 12 ^ (2 * (g + 1).factorial * g) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
    have ρ₀ : 0 < ρ := by rw [hρ]; positivity
    refine ⟨_, matrixMembership_5 hM (isCompactBound g (C / (δ * (1 / 2)) / ρ)),
      fun ξ hξ => hξ.1.pNeEval,
      fun ξ hξ => norm_pos_iff.1 (one_half_pos.trans_le (nullBound_5 hM hL s.1 hξ.1)),
        fun ξ hξ h => ⟨hξ, ?_⟩⟩
    obtain ⟨a, ha⟩ := s.1.relBound_6 χ hχ (nNeValuation 4 (1, 0)) ⟨_, sub_zero _⟩
    have e := ((mul_le_mul_of_nonneg_left (nullBound_5 hM hL s.1 hξ) hδ.le).trans (h a)).trans
      ((nullEqIntermediateField hM _ (MatrixIsSymmHermiteHermiteData.pNeEval hξ) _).trans_le (MatrixIsSymmHermiteHermiteData.normLeFactorial hξ ha))
    rw [← hC, ← hρ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ (by
      positivity)] at e
    rw [le_div_iff₀' ρ₀]
    linarith [Real.add_one_le_exp (ρ * hermiteInProof (matrixInProof_94 M ξ))]
  · obtain ⟨j, rfl⟩ := s.1.surjective i
    refine ⟨(s.1.phase j)⁻¹, j, fun ξ => (congrFun (o₂ _).1 _).trans (inv_mul_cancel_left₀ (fun e =>
      ?_) _).symm⟩
    simpa [e] using phaseEqOne_2 hM s.1 j

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Arithmetic.AbelianHeights MvPolynomial QExpansionSystems

private theorem mNeZero {g M : ℕ} (h : factorialInProof g ≤ M) : M ≠ 0 :=
  (lt_of_lt_of_le (by unfold factorialInProof; positivity) h).ne'

theorem addCommMulNeZero : FactorialSiegelCondition := by
  intro g M hL h₄ p
  refine ⟨fun hp => ⟨?_, fun G _ h => h p hp⟩, fun ⟨⟨χ, hχ, h₀⟩, h⟩ => ?_⟩
  · obtain ⟨τ, hτ, c, c₀, rfl⟩ := hp
    obtain ⟨χ, hχ, h₀⟩ :=
      intermediateFieldNeZero addCommInProof neIffEvenTwo (mNeZero hL) h₄ hτ
    refine ⟨χ, hχ, fun b => mul_ne_zero c₀ ?_⟩
    rw [mulIdentity_20 hτ.1]
    exact mul_ne_zero (expNeZero _) (h₀ b)
  · obtain ⟨S, _, X, o, -, -, cone, imm, proper, -⟩ := valueIdentity_16 hL h₄
    rw [← cone] at h ⊢
    exact X.isIntegralGtPow_2 imm (proper χ hχ) h₀ h

theorem domCone : FactorialMvPolynomialCondition_2 := by
  intro g M hL h₄ k G hG
  obtain ⟨S, _, X, o, dom, ne, cone, -, -, value, lin⟩ := valueIdentity_16 hL h₄
  rw [← cone]
  refine X.mvPowerSeriesEqZero_2 ne (o := o) (fun b => ?_)
    (fun s b => (lin s b).imp fun _ => Exists.imp fun _ h ξ _ => h ξ) hG
  simp only [dom, value]
  exact powGt_8 (mNeZero hL) b

end ExplicitAbelianVarieties

end
