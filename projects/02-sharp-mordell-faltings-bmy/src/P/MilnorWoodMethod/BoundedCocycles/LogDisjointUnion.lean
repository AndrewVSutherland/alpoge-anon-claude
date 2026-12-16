import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.Order

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T]

private def arithmeticOrder_12 (c : T → T → ℝ) (t₀ b : T) (i j : G) : ℝ := arithmeticOrder_2 c b (i • t₀) (j • t₀)

private lemma boundInProof_7 {c : T → T → ℝ} (hc : AntiBoundMulAutData c) (t₀ b : T) (i j : G) :
    |arithmeticOrder_12 c t₀ b i j| ≤ 1 :=
  (hc.bound _ _ _).trans (by norm_num)

private lemma antiEq {c : T → T → ℝ} (hc : AntiBoundMulAutData c) (t₀ b : T) (i j : G) :
    arithmeticOrder_12 c t₀ b i j = -arithmeticOrder_12 c t₀ b j i := by
  simp only [arithmeticOrder_12, arithmeticOrder_2]
  rw [hc.anti b (i • t₀), hc.anti (i • t₀) (j • t₀), hc.anti (j • t₀) b]
  ring

private lemma reSumZeroRe {c : T → T → ℝ} (hc : AntiBoundMulAutData c) (t₀ b : T) :
    ArithmeticOrderCondition_2 (arithmeticOrder_12 (G := G) c t₀ b) := by
  intro k x v hvImpl
  have hreImpl : ∑ i, (v i).re = 0 := by rw [← Complex.re_sum, hvImpl, Complex.zero_re]
  have himImpl : ∑ i, (v i).im = 0 := by rw [← Complex.im_sum, hvImpl, Complex.zero_im]
  have e1 : ∑ i, ∑ j, c b (x i • t₀) * (v i).re * (v j).im = 0 := by
    simp [← Finset.mul_sum, himImpl]
  have e2 : ∑ i, ∑ j, c (x j • t₀) b * (v i).re * (v j).im = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, ← Finset.mul_sum, hreImpl]
  have key : ∑ i, ∑ j, arithmeticOrder_12 c t₀ b (x i) (x j) * (v i).re * (v j).im =
      ∑ i, ∑ j, c (x i • t₀) (x j • t₀) * (v i).re * (v j).im := by
    simp only [arithmeticOrder_12, arithmeticOrder_2, add_mul, Finset.sum_add_distrib, e1, e2, zero_add, add_zero]
  rw [key]
  exact hc.pairwiseEqInjOn k (fun i => x i • t₀) v hvImpl

private lemma addIdentity_974 {c : T → T → ℝ} (hc : AntiBoundMulAutData c) (t₀ b b' : T) (i j : G) :
    arithmeticOrder_12 c t₀ b i j + (c (j • t₀) b' - c (j • t₀) b) - (c (i • t₀) b' - c (i • t₀) b) =
      arithmeticOrder_12 c t₀ b' i j := by
  simp only [arithmeticOrder_12, arithmeticOrder_2]
  rw [hc.anti b (i • t₀), hc.anti b' (i • t₀)]
  ring

private lemma mulIdentity_1074 {c : T → T → ℝ} (hsmulImpl : ∀ (g : G) s t, c (g • s) (g • t) = c s t)
    (t₀ b : T) (g i j : G) : arithmeticOrder_12 c t₀ b (g * i) (g * j) = arithmeticOrder_12 c t₀ (g⁻¹ • b) i j := by
  have h1 := hsmulImpl g (g⁻¹ • b) (i • t₀)
  have h2 := hsmulImpl g (j • t₀) (g⁻¹ • b)
  rw [smul_inv_smul] at h1 h2
  simp only [arithmeticOrder_12, arithmeticOrder_2, mul_smul, h1, h2, hsmulImpl]

private lemma unfoldFderivEq_2 {f f' : ℂ → ℝ} {t : ℂ} (h : f =ᶠ[𝓝 t] f') : relativeInequalityAtDet f t = relativeInequalityAtDet f' t := by
  simp only [relativeInequalityAtDet, h.fderiv.fderiv_eq]

private lemma unfoldFderivEqEq_3 {a a' : ℂ → ℂ →L[ℝ] ℝ} {t : ℂ} (h : a =ᶠ[𝓝 t] a') :
    fderivInProof_7 a t = fderivInProof_7 a' t := by
  simp only [fderivInProof_7, h.fderiv_eq]

section Data
variable {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}

private lemma disjointUnionIdentity_6 (hL : TopologicalSpaceMulActionCondition_2) (hD : IsOpenIndepCondition G C π c s L) {O : Set ℂ} {τ : ℂ → Z}
    (hτ : DerivationMatrixPosValuationData (C.pull π) O τ) :
    AddSubmonoidIsOpenIsOpenAnalyticOn O (fun (g : G) t => s (g⁻¹ • τ t)) ∧ (∀ t ∈ O, ∃ g : G, s (g⁻¹ • τ t) ≠ 0) ∧
      ∀ t ∈ O, disjointUnionImpl π s (π (τ t)) = arithmeticOrder_5 (fun (g : G) t => s (g⁻¹ • τ t)) t := by
  obtain ⟨-, -, -, -, h⟩ := hL X Z G C π hD.cardBound hD.principal
  obtain ⟨-, -, -, hfam⟩ := h O τ hτ
  obtain ⟨hF, hsum⟩ := hfam s L hD.subLeSum_3 hD.cont
  refine ⟨hF, fun t ht => ?_, hsum⟩
  obtain ⟨mvPowerSeriesPderiv, hp⟩ := hτ.2.2 t ht
  obtain ⟨z, hz, hs⟩ := hD.alive (mvPolynomialEqAeval t) (π (τ t)) ⟨mvPowerSeriesPderiv, hp⟩
  obtain ⟨g, hg, -⟩ := hD.principal.trans (τ t) z mvPowerSeriesPderiv hz
  exact ⟨g⁻¹, by rwa [inv_inv, hg]⟩

omit [TopologicalSpace X] in
private lemma tIdentity_39 {O : Set ℂ} {τ : ℂ → Z} (hτ : DerivationMatrixPosValuationData (C.pull π) O τ) {t : ℂ} (ht : t ∈ O) :
    C.p (π (τ t)) 0 = t :=
  congrFun (hτ.2.2 t ht).2 0

variable {t₀ : T} {u : Z → T → ℝ}

private lemma addIdentity_947 (hL : TopologicalSpaceMulActionCondition_2) (hC : ContDiffOnLogCondition) (hD : IsOpenIndepCondition G C π c s L)
    (hU : AevalUniformBoundsCondition G C π c s t₀ u) (z : Z) (b b' : T) (m : ℝ) (hz : π z ∈ C.Ω)
    (hm : ∀ t, c t b' = c t b + m) : u z b' = u z b + m := by
  obtain ⟨-, -, -, hex, -⟩ := hL X Z G C π hD.cardBound hD.principal
  obtain ⟨O, τ, hτ, hO, hSubgroupIdentity⟩ := hex z hz
  generalize C.p (π z) 0 = t at hO hSubgroupIdentity
  subst hSubgroupIdentity
  obtain ⟨hF, hNeInProof, coeffInProof_52⟩ := disjointUnionIdentity_6 hL hD hτ
  have h1 := ((hC G O _ hF hNeInProof).2.1 t hO).tsum_eq
  have hp : ∀ g : G, ‖s (g⁻¹ • τ t)‖ ^ 2 / disjointUnionImpl π s (π (τ t)) =
      arithmeticOrder (fun (g : G) t => s (g⁻¹ • τ t)) t g := by
    intro g
    rw [coeffInProof_52 t hO]
    rfl
  have hsub := hU.sub (τ t) b b' hz
  simp only [hm, add_sub_cancel_left, hp, tsum_mul_left, h1, mul_one] at hsub
  linarith

private def fderivInProof_15 (c : T → T → ℝ) (s : Z → ℂ) (t₀ : T) (u : Z → T → ℝ) (τ : ℂ → Z) (b : T)
    (t : ℂ) : ℂ →L[ℝ] ℝ :=
  mulEqPosDef (arithmeticOrder_12 (G := G) c t₀ b) (arithmeticOrder fun (g : G) t => s (g⁻¹ • τ t)) t -
    fderiv ℝ (fun w => u (τ w) b) t

private lemma fderivInProof_12 (hL : TopologicalSpaceMulActionCondition_2) (hC : ContDiffOnLogCondition) (hD : IsOpenIndepCondition G C π c s L)
    (hU : AevalUniformBoundsCondition G C π c s t₀ u) {O : Set ℂ} {τ : ℂ → Z} (hτ : DerivationMatrixPosValuationData (C.pull π) O τ) {t : ℂ}
    (ht : t ∈ O) (b b' : T) : fderivInProof_15 (G := G) c s t₀ u τ b' t = fderivInProof_15 (G := G) c s t₀ u τ b t := by
  obtain ⟨hF, hNeInProof, coeffInProof_52⟩ := disjointUnionIdentity_6 hL hD hτ
  set κ : G → ℝ := fun g => c (g • t₀) b' - c (g • t₀) b
  have hκ : ∀ g, |κ g| ≤ 1 / 2 + |c b' b| := by
    intro g
    have h1 := hD.isDiag.bound (g • t₀) b' b
    have h2 : κ g = arithmeticOrder_2 c (g • t₀) b' b - c b' b := by
      simp only [κ, arithmeticOrder_2]
      rw [hD.isDiag.anti b (g • t₀)]
      ring
    rw [h2]
    exact (abs_sub _ _).trans (by linarith)
  obtain ⟨-, -, -, hconn⟩ := hC G O _ hF hNeInProof
  have hg := ((hconn _ (boundInProof_7 hD.isDiag t₀ b)).2 t ht).2.1 κ _ hκ
  have hordImpl : (fun i j => arithmeticOrder_12 c t₀ b i j + κ j - κ i) = arithmeticOrder_12 c t₀ b' := by
    funext i j
    exact addIdentity_974 hD.isDiag t₀ b b' i j
  rw [hordImpl] at hg
  have spanUniv_33 : eNNRealLeBall κ (arithmeticOrder fun (g : G) t => s (g⁻¹ • τ t)) =ᶠ[𝓝 t] fun w => u (τ w) b' - u (τ w) b := by
    filter_upwards [hτ.1.mem_nhds ht] with w hw
    rw [hU.sub (τ w) b b' (hτ.2.2 w hw).1, coeffInProof_52 w hw]
    rfl
  have hdu : ∀ b, DifferentiableAt ℝ (fun w => u (τ w) b) t := fun b =>
    ((hU.smooth O τ b hτ).differentiableOn (by norm_num)).differentiableAt (hτ.1.mem_nhds ht)
  simp only [fderivInProof_15]
  rw [hg, spanUniv_33.fderiv_eq, fderiv_fun_sub (hdu b') (hdu b)]
  abel

private lemma fderivInProof_16 (hD : IsOpenIndepCondition G C π c s L) (hU : AevalUniformBoundsCondition G C π c s t₀ u) {O : Set ℂ}
    {τ τ' : ℂ → Z} (hτ : DerivationMatrixPosValuationData (C.pull π) O τ) {g : G} {t : ℂ} (ht : t ∈ O)
    (h : ∀ᶠ w in 𝓝 t, τ' w = g • τ w) (b : T) :
    fderivInProof_15 (G := G) c s t₀ u τ' b t = fderivInProof_15 (G := G) c s t₀ u τ (g⁻¹ • b) t := by
  have hf : ∀ w, τ' w = g • τ w → ∀ k : G, s (k⁻¹ • τ' w) = s ((g⁻¹ * k)⁻¹ • τ w) := by
    intro w hw k
    rw [hw, mul_inv_rev, inv_inv, mul_smul]
  have hp : ∀ w, τ' w = g • τ w → ∀ k : G, arithmeticOrder (fun (k : G) t => s (k⁻¹ • τ' t)) w k =
      arithmeticOrder (fun (k : G) t => s (k⁻¹ • τ t)) w (g⁻¹ * k) := by
    intro w hw k
    simp only [arithmeticOrder, arithmeticOrder_5, hf w hw]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun k => ‖s (k⁻¹ • τ w)‖ ^ 2)
  have hconn : mulEqPosDef (arithmeticOrder_12 c t₀ b) (arithmeticOrder fun (k : G) t => s (k⁻¹ • τ' t)) t =
      mulEqPosDef (arithmeticOrder_12 c t₀ (g⁻¹ • b)) (arithmeticOrder fun (k : G) t => s (k⁻¹ • τ t)) t := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [h] with w hw
    simp only [hp t h.self_of_nhds, hp w hw]
    rw [← (Equiv.mulLeft g).tsum_eq]
    refine tsum_congr fun i => ?_
    rw [← (Equiv.mulLeft g).tsum_eq]
    refine tsum_congr fun j => ?_
    simp [mulIdentity_1074 hD.matrixCastMulEq]
  have hu : (fun w => u (τ' w) b) =ᶠ[𝓝 t] fun w => u (τ w) (g⁻¹ • b) := by
    filter_upwards [h, hτ.1.mem_nhds ht] with w hw hwO
    have := hU.inv g (τ w) (g⁻¹ • b) (hτ.2.2 w hwO).1
    rwa [smul_inv_smul, ← hw] at this
  simp only [fderivInProof_15, hconn, hu.fderiv_eq]

end Data

theorem logDisjointUnion : ArithmeticOrderCondition_11 := by
  intro hL hC X Z G T _ _ _ _ _ C π c s L t₀ u hD hU
  classical
  let w : X → ℝ := fun x => Real.log (disjointUnionImpl π s x)
  let submoduleInProof_80 : X → (ℂ → Z) → Prop := fun x τ =>
    ∃ O, DerivationMatrixPosValuationData (C.pull π) O τ ∧ C.p x 0 ∈ O ∧ π (τ (C.p x 0)) = x
  let μ : X → ℝ := fun x =>
    if h : ∃ τ, submoduleInProof_80 x τ then relativeInequalityAtDet (fun t => w (π (h.choose t))) (C.p x 0) else 0
  let a : X → ℂ →L[ℝ] ℝ := fun x =>
    if h : ∃ τ, submoduleInProof_80 x τ then fderivInProof_15 (G := G) c s t₀ u h.choose t₀ (C.p x 0) else 0
  have key : ∀ O τ, DerivationMatrixPosValuationData (C.pull π) O τ → ∀ t ∈ O,
      μ (π (τ t)) = relativeInequalityAtDet (fun t => w (π (τ t))) t ∧ a (π (τ t)) = fderivInProof_15 (G := G) c s t₀ u τ t₀ t := by
    intro O τ hτ t ht
    have hx := tIdentity_39 hτ ht
    have h : ∃ τ', submoduleInProof_80 (π (τ t)) τ' := ⟨τ, O, hτ, by rw [hx]; exact ht, by rw [hx]⟩
    obtain ⟨O', hτ', ht', hπ⟩ := h.choose_spec
    rw [hx] at ht' hπ
    obtain ⟨-, -, -, -, hcompat⟩ := hL X Z G C π hD.cardBound hD.principal
    obtain ⟨g, hg⟩ := ((hcompat O' _ hτ').2.2.1 O τ t hτ ht' ht hπ.symm)
    refine ⟨?_, ?_⟩
    · simp only [μ, h, ↓reduceDIte, hx]
      refine unfoldFderivEq_2 ?_
      filter_upwards [hg] with v hvImpl
      rw [hvImpl, hD.principal.inv]
    · simp only [a, h, ↓reduceDIte, hx]
      rw [fderivInProof_16 hD hU hτ' ht' hg, fderivInProof_12 hL hC hD hU hτ' ht' t₀ (g⁻¹ • t₀)]
  refine ⟨μ, a, hU.inv, fun z b b' m hz hm => addIdentity_947 hL hC hD hU z b b' m hz hm,
    fun O τ hτ => ?_⟩
  obtain ⟨hF, hNeInProof, coeffInProof_52⟩ := disjointUnionIdentity_6 hL hD hτ
  obtain ⟨differentiableOnEqExp, -, -, hconn⟩ := hC G O _ hF hNeInProof
  set p := arithmeticOrder fun (g : G) t => s (g⁻¹ • τ t)
  have hw : EqOn (fun t => w (π (τ t))) (fun t => Real.log (arithmeticOrder_5 (fun (g : G) t => s (g⁻¹ • τ t)) t)) O :=
    fun t ht => by simp only [w, coeffInProof_52 t ht]
  have hu : ∀ b, ContDiffOn ℝ 2 (fun t => u (τ t) b) O := fun b => hU.smooth O τ b hτ
  have hc0 := hconn _ (boundInProof_7 hD.isDiag t₀ t₀)
  have hform : ContDiffOn ℝ 1 (fderivInProof_15 (G := G) c s t₀ u τ t₀) O :=
    hc0.1.sub ((hu t₀).fderiv_of_isOpen hτ.1 (by norm_num))
  refine ⟨differentiableOnEqExp.congr hw, hform.congr fun t ht => (key O τ hτ t ht).2,
    fun b => (hu b).of_le (by norm_num), fun t ht => ⟨(key O τ hτ t ht).1, ?_, fun b => ?_⟩⟩
  · have fderivInProof_20 : relativeInequalityAtDet (fun t => w (π (τ t))) t = relativeInequalityAtDet (fun t => Real.log (arithmeticOrder_5 (fun (g : G) t => s (g⁻¹ • τ t)) t)) t :=
      unfoldFderivEq_2 (hw.eventuallyEq_of_mem (hτ.1.mem_nhds ht))
    have ha : fderivInProof_7 (fun t => a (π (τ t))) t = fderivInProof_7 (fderivInProof_15 (G := G) c s t₀ u τ t₀) t :=
      unfoldFderivEqEq_3 (Filter.eventuallyEq_of_mem (hτ.1.mem_nhds ht) fun v hvImpl => (key O τ hτ v hvImpl).2)
    have hA : DifferentiableAt ℝ (mulEqPosDef (arithmeticOrder_12 (G := G) c t₀ t₀) p) t :=
      (hc0.1.differentiableOn one_ne_zero).differentiableAt (hτ.1.mem_nhds ht)
    have hB : DifferentiableAt ℝ (fderiv ℝ fun w => u (τ w) t₀) t :=
      (((hu t₀).fderiv_of_isOpen hτ.1 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        one_ne_zero).differentiableAt (hτ.1.mem_nhds ht)
    have hsymm := ((hu t₀).contDiffAt (hτ.1.mem_nhds ht)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])
    have hFderivIdentity_3 : fderivInProof_7 (fderivInProof_15 (G := G) c s t₀ u τ t₀) t = fderivInProof_7 (mulEqPosDef (arithmeticOrder_12 (G := G) c t₀ t₀) p) t := by
      have : fderivInProof_15 (G := G) c s t₀ u τ t₀ = fun v => mulEqPosDef (arithmeticOrder_12 (G := G) c t₀ t₀) p v -
          fderiv ℝ (fun w => u (τ w) t₀) v := rfl
      rw [this, fderivInProof_7, fderiv_fun_sub hA hB]
      simp only [sub_apply, fderivInProof_7, hsymm 1 Complex.I]
      ring
    rw [(key O τ hτ t ht).1, ha, hFderivIdentity_3, fderivInProof_20]
    exact ((hc0.2 t ht).2.2 (antiEq hD.isDiag t₀ t₀) (reSumZeroRe hD.isDiag t₀ t₀))
  · rw [(key O τ hτ t ht).1, (key O τ hτ t ht).2, ← fderivInProof_12 hL hC hD hU hτ ht t₀ b,
      unfoldFderivEq_2 (hw.eventuallyEq_of_mem (hτ.1.mem_nhds ht))]
    have := ((hconn _ (boundInProof_7 hD.isDiag t₀ b)).2 t ht).1
    simpa [fderivInProof_15] using this

end Arithmetic.MilnorWood.Order
