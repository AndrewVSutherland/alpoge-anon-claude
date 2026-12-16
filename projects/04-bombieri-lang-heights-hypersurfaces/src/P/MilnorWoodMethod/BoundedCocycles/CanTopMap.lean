import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.Order
open Hyperbolic (Space)

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z] [MulAction G T]

private lemma subsingletonElimEq_2 (ξ : Space 1) : mvPolynomialEqAeval (ξ 0) = ξ :=
  funext fun j => by rw [Subsingleton.elim j 0]; rfl

private def ncardCard (π : Z → X) (s : Z → ℂ) (z : Z) (h : G) : ℝ := ‖s (h⁻¹ • z)‖ ^ 2 / disjointUnionImpl π s (π z)

private def addSubgroupInProof_22 (c : T → T → ℝ) (t₀ b β : T) (p : G → ℝ) : ℝ := ∑' h : G, (c (h • t₀) b - c (h • t₀) β) * p h

open Classical in
private def algebraMapIdentity (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X)
    (τ : Fin C.asIdealEqP → ℂ → Z) (t₀ : T) (z : Z) : T :=
  if hz : ∃ q : G × Fin C.asIdealEqP, q.1 • τ q.2 (C.p (π z) 0) = z then (Classical.choose hz).1 • t₀ else t₀

private lemma boundAnti {c : T → T → ℝ} (hc : AntiBoundMulAutData c) (r b β : T) :
    |c r b - c r β| ≤ 1 / 2 + |c b β| := by
  have h1 := hc.bound r b β
  have h2 := hc.anti β r
  have h3 : c r b - c r β = arithmeticOrder_2 c r b β - c b β := by unfold arithmeticOrder_2; linarith
  rw [h3]
  exact (abs_sub _ _).trans (by linarith)

omit [TopologicalSpace X] [TopologicalSpace Z] in
private lemma powNonneg (π : Z → X) (s : Z → ℂ) (z : Z) (h : G) : 0 ≤ ncardCard π s z h :=
  div_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

private lemma summableGtMul_4 {c : T → T → ℝ} (hc : AntiBoundMulAutData c) (t₀ b β : T) {p : G → ℝ}
    (hp : HasSum p 1) (hp0 : ∀ h, 0 ≤ p h) : Summable fun h : G => (c (h • t₀) b - c (h • t₀) β) * p h := by
  refine Summable.of_norm_bounded (hp.summable.mul_left (1 / 2 + |c b β|)) fun h => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp0 h)]
  exact mul_le_mul_of_nonneg_right (boundAnti hc _ _ _) (hp0 h)

private lemma addSubgroupEqSum {c : T → T → ℝ} (hc : AntiBoundMulAutData c) (t₀ b b' β : T) {p : G → ℝ}
    (hp : HasSum p 1) (hp0 : ∀ h, 0 ≤ p h) :
    addSubgroupInProof_22 c t₀ b' β p - addSubgroupInProof_22 c t₀ b β p = ∑' h : G, (c (h • t₀) b' - c (h • t₀) b) * p h := by
  unfold addSubgroupInProof_22
  rw [← (summableGtMul_4 hc t₀ b' β hp hp0).tsum_sub (summableGtMul_4 hc t₀ b β hp hp0)]
  exact tsum_congr fun h => by ring

private lemma contDiffOnMemNcardCard {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hD : IsOpenIndepCondition G C π c s L) (hL : TopologicalSpaceMulActionCondition_2) (hC : ContDiffOnLogCondition) {O : Set ℂ} {τ : ℂ → Z}
    (hτ : DerivationMatrixPosValuationData (C.pull π) O τ) :
    (∀ (κ : G → ℝ) (M : ℝ), (∀ h, |κ h| ≤ M) →
      ContDiffOn ℝ 2 (eNNRealLeBall κ (arithmeticOrder fun (h : G) t => s (h⁻¹ • τ t))) O) ∧
    ∀ t ∈ O, ncardCard (G := G) π s (τ t) = arithmeticOrder (fun (h : G) t => s (h⁻¹ • τ t)) t ∧ HasSum (ncardCard (G := G) π s (τ t)) 1 := by
  obtain ⟨-, -, -, -, coreInProof_95⟩ := hL X Z G C π hD.cardBound hD.principal
  obtain ⟨-, -, -, hfam⟩ := coreInProof_95 O τ hτ
  obtain ⟨hf, coeffInProof_52⟩ := hfam s L hD.subLeSum_3 hD.cont
  have hPrincipal : ∀ t ∈ O, ∃ h : G, s (h⁻¹ • τ t) ≠ 0 := by
    intro t ht
    obtain ⟨mvPowerSeriesPderiv, hp⟩ := hτ.2.2 t ht
    obtain ⟨z, hz, hs⟩ := hD.alive (mvPolynomialEqAeval t) (π (τ t)) ⟨mvPowerSeriesPderiv, hp⟩
    obtain ⟨g, hg, -⟩ := hD.principal.trans (τ t) z mvPowerSeriesPderiv hz
    exact ⟨g⁻¹, by rwa [inv_inv, hg]⟩
  obtain ⟨-, hsum, spanUniv_33, -⟩ := hC G O _ hf hPrincipal
  have heq : ∀ t ∈ O, ncardCard (G := G) π s (τ t) = arithmeticOrder (fun (h : G) t => s (h⁻¹ • τ t)) t := fun t ht =>
    funext fun h => by simp only [ncardCard, arithmeticOrder, coeffInProof_52 t ht]
  exact ⟨spanUniv_33, fun t ht => ⟨heq t ht, heq t ht ▸ hsum t ht⟩⟩

private lemma hasSumNcardCard {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hD : IsOpenIndepCondition G C π c s L) (hL : TopologicalSpaceMulActionCondition_2) (hC : ContDiffOnLogCondition) {z : Z} (hz : π z ∈ C.Ω) :
    HasSum (ncardCard (G := G) π s z) 1 := by
  obtain ⟨-, -, -, hDerivInProof_12, -⟩ := hL X Z G C π hD.cardBound hD.principal
  obtain ⟨O, τ, hτ, hO, hSubgroupIdentity⟩ := hDerivInProof_12 z hz
  have := ((contDiffOnMemNcardCard hD hL hC hτ).2 _ hO).2
  rwa [hSubgroupIdentity] at this

private lemma ncardCardIdentity_2 {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {π : Z → X} (hP : MatrixSquareAlternatingBlockData G π C.Ω) (s : Z → ℂ) (z : Z) (g h : G) :
    ncardCard π s (g • z) (g * h) = ncardCard π s z h := by
  simp only [ncardCard, hP.inv, mul_inv_rev, mul_smul, inv_smul_smul]

private lemma zIdentity_91 {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {π : Z → X} (hP : MatrixSquareAlternatingBlockData G π C.Ω) {O : Set ℂ}
    {τ : Fin C.asIdealEqP → ℂ → Z} (hτ : ∀ k, DerivationMatrixPosValuationData (C.pull π) O (τ k))
    (hbij : ∀ t ∈ O, BijOn (fun k => π (τ k t)) univ (C.detLogIff (mvPolynomialEqAeval t))) {z : Z} (hz : π z ∈ C.Ω)
    (ht : C.p (π z) 0 ∈ O) : ∃ (g : G) (k : Fin C.asIdealEqP), g • τ k (C.p (π z) 0) = z := by
  obtain ⟨k, -, hk⟩ := (hbij _ ht).surjOn ⟨hz, (subsingletonElimEq_2 _).symm⟩
  obtain ⟨g, hg, -⟩ := hP.trans (τ k (C.p (π z) 0)) z ((hτ k).2.2 _ ht).1 hk.symm
  exact ⟨g, k, hg⟩

private lemma specIdentity_5 {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {π : Z → X} (hP : MatrixSquareAlternatingBlockData G π C.Ω) {O : Set ℂ}
    {τ : Fin C.asIdealEqP → ℂ → Z} (hτ : ∀ k, DerivationMatrixPosValuationData (C.pull π) O (τ k))
    (hbij : ∀ t ∈ O, BijOn (fun k => π (τ k t)) univ (C.detLogIff (mvPolynomialEqAeval t))) (t₀ : T) {z : Z}
    (ht : C.p (π z) 0 ∈ O) {g : G} {k : Fin C.asIdealEqP} (hg : g • τ k (C.p (π z) 0) = z) :
    algebraMapIdentity G C π τ t₀ z = g • t₀ := by
  have hex : ∃ q : G × Fin C.asIdealEqP, q.1 • τ q.2 (C.p (π z) 0) = z := ⟨(g, k), hg⟩
  unfold algebraMapIdentity
  split_ifs with hex'
  swap
  · exact absurd hex hex'
  have hq := Classical.choose_spec hex'
  generalize Classical.choose hex' = q at hq ⊢
  obtain ⟨g', k'⟩ := q
  simp only at hq ⊢
  have e₁ := hP.inv g' (τ k' (C.p (π z) 0))
  have e₂ := hP.inv g (τ k (C.p (π z) 0))
  rw [hq] at e₁
  rw [hg] at e₂
  have hk : k' = k := (hbij _ ht).injOn (mem_univ _) (mem_univ _) (e₁.symm.trans e₂)
  subst hk
  have mvPowerSeriesPderiv := ((hτ k').2.2 _ ht).1
  obtain ⟨g₀, -, huniq⟩ := hP.trans (τ k' (C.p (π z) 0)) z mvPowerSeriesPderiv e₂
  rw [huniq g' hq, huniq g hg]

theorem canTopMap : FinrankConditionCutOutInWeight := by
  intro _ hL hC hLam X Z G T _ _ _ _ _ C π c s L t₀ hD
  obtain ⟨-, hfin, hframe, -, coreInProof_95⟩ := hL X Z G C π hD.cardBound hD.principal
  have hopen : IsOpen (aevalIdentity_13 C)ᶜ := hfin.isClosed.isOpen_compl
  choose ε hε hball using fun i : {t // t ∉ aevalIdentity_13 C} => Metric.isOpen_iff.1 hopen i.1 i.2
  choose τ hτ hbij using fun i : {t // t ∉ aevalIdentity_13 C} =>
    hframe _ Metric.isOpen_ball (convex_ball i.1 (ε i)) (hball i)
  obtain ⟨χ, hχ⟩ := hLam _ (fun i => Metric.ball i.1 (ε i)) fun _ => Metric.isOpen_ball
  have oneLeExpExp : ∀ x ∈ C.Ω, C.p x 0 ∉ aevalIdentity_13 C := fun x hx h => by
    change MvPolynomial.eval (mvPolynomialEqAeval (C.p x 0)) C.Δ = 0 at h
    rw [subsingletonElimEq_2] at h
    exact hD.cardBound.2.1 x hx h
  have hloc : ∀ t ∉ aevalIdentity_13 C, ∃ A : Finset {t // t ∉ aevalIdentity_13 C}, (∀ i ∈ A, t ∈ Metric.ball i.1 (ε i)) ∧
      (∀ i, ContDiffAt ℝ 2 (χ i) t) ∧ ∀ᶠ w in 𝓝 t, ∑ i ∈ A, χ i w = 1 ∧ ∀ i ∉ A, χ i w = 0 := fun t ht => by
    obtain ⟨hcd, A, hA, logHeightLeFinrank⟩ := hχ t (mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hε _)⟩)
    exact ⟨A, hA, hcd, logHeightLeFinrank⟩
  refine ⟨fun z b => ∑' i, χ i (C.p (π z) 0) * addSubgroupInProof_22 c t₀ b (algebraMapIdentity G C π (τ i) t₀ z) (ncardCard (G := G) π s z), ?_, ?_, ?_⟩
  · intro g z b hz
    have hπ : π (g • z) = π z := hD.principal.inv g z
    simp only [hπ]
    refine tsum_congr fun i => ?_
    obtain ⟨A, hA, -, logHeightLeFinrank⟩ := hloc _ (oneLeExpExp _ hz)
    by_cases hi : i ∈ A
    · congr 1
      have ht := hA i hi
      obtain ⟨g₁, k, hg₁⟩ := zIdentity_91 hD.principal (hτ i) (hbij i) hz ht
      have hb₁ := specIdentity_5 hD.principal (hτ i) (hbij i) t₀ ht hg₁
      have hb₂ : algebraMapIdentity G C π (τ i) t₀ (g • z) = (g * g₁) • t₀ :=
        specIdentity_5 hD.principal (hτ i) (hbij i) t₀ (by rwa [hπ]) (by rw [hπ, mul_smul, hg₁])
      rw [hb₁, hb₂]
      unfold addSubgroupInProof_22
      rw [← (Equiv.mulLeft g).tsum_eq]
      refine tsum_congr fun h => ?_
      simp only [Equiv.coe_mulLeft, ncardCardIdentity_2 hD.principal, mul_smul, hD.matrixCastMulEq]
    · rw [logHeightLeFinrank.self_of_nhds.2 i hi, zero_mul, zero_mul]
  · intro z b b' hz
    obtain ⟨A, -, -, logHeightLeFinrank⟩ := hloc _ (oneLeExpExp _ hz)
    have h1 := logHeightLeFinrank.self_of_nhds
    have hs := hasSumNcardCard hD hL hC hz
    have hs0 := powNonneg (G := G) π s z
    rw [tsum_eq_sum (s := A) fun i hi => by rw [h1.2 i hi, zero_mul],
      tsum_eq_sum (s := A) fun i hi => by rw [h1.2 i hi, zero_mul], ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ => by rw [← mul_sub, addSubgroupEqSum hD.isDiag _ _ _ _ hs hs0],
      ← Finset.sum_mul, h1.1, one_mul]
    rfl
  · intro O τ' b hτ'
    have hO := hτ'.1
    refine fun t₁ ht₁ => ContDiffAt.contDiffWithinAt ?_
    have hPrincipal_2 := contDiffOnMemNcardCard hD hL hC hτ'
    obtain ⟨hAlgebraMapIdentity_63, hp₁⟩ := hτ'.2.2 t₁ ht₁
    have hcoord : ∀ t ∈ O, C.p (π (τ' t)) 0 = t := fun t ht => congrFun (hτ'.2.2 t ht).2 0
    have hr : t₁ ∉ aevalIdentity_13 C := by
      have := oneLeExpExp _ hAlgebraMapIdentity_63
      rwa [hcoord t₁ ht₁] at this
    obtain ⟨A, hA, hcd, logHeightLeFinrank⟩ := hloc t₁ hr
    have htermImpl : ∀ i ∈ A, ContDiffAt ℝ 2
        (fun t => addSubgroupInProof_22 c t₀ b (algebraMapIdentity G C π (τ i) t₀ (τ' t)) (ncardCard (G := G) π s (τ' t))) t₁ := by
      intro i hi
      have hti := hA i hi
      obtain ⟨k, -, hk⟩ := (hbij i t₁ hti).surjOn ⟨hAlgebraMapIdentity_63, hp₁⟩
      obtain ⟨-, -, hcompat, -⟩ := coreInProof_95 _ _ (hτ i k)
      obtain ⟨g, hg⟩ := hcompat O τ' t₁ hτ' hti ht₁ hk.symm
      have hκ : ∀ h : G, |c (h • t₀) b - c (h • t₀) (g • t₀)| ≤ 1 / 2 + |c b (g • t₀)| :=
        fun h => boundAnti hD.isDiag _ _ _
      refine ((hPrincipal_2.1 _ _ hκ).contDiffAt (hO.mem_nhds ht₁)).congr_of_eventuallyEq ?_
      filter_upwards [hg, hO.mem_nhds ht₁, Metric.isOpen_ball.mem_nhds hti] with w hw hwO hwi
      have hc := hcoord w hwO
      rw [specIdentity_5 hD.principal (hτ i) (hbij i) t₀ (by rw [hc]; exact hwi) (by rw [hc, hw]),
        (hPrincipal_2.2 w hwO).1]
      rfl
    have hMvPolynomialIdentity_3 : (fun t => ∑' i, χ i (C.p (π (τ' t)) 0) *
        addSubgroupInProof_22 c t₀ b (algebraMapIdentity G C π (τ i) t₀ (τ' t)) (ncardCard (G := G) π s (τ' t))) =ᶠ[𝓝 t₁]
        fun t => ∑ i ∈ A, χ i t * addSubgroupInProof_22 c t₀ b (algebraMapIdentity G C π (τ i) t₀ (τ' t)) (ncardCard (G := G) π s (τ' t)) := by
      filter_upwards [logHeightLeFinrank, hO.mem_nhds ht₁] with w hw hwO
      rw [hcoord w hwO]
      exact tsum_eq_sum fun i hi => by rw [hw.2 i hi, zero_mul]
    exact (ContDiffAt.sum fun i hi => (hcd i).mul (htermImpl i hi)).congr_of_eventuallyEq hMvPolynomialIdentity_3

end Arithmetic.MilnorWood.Order
