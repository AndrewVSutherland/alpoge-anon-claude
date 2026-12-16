import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace rangeIdentity_50

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Hyperbolic (Space endInProof_2 fderivInProof_2 tendstoGtAtTop_3 fderivInProof ContDiffHasCompactSupportCondition)

variable {n : ℕ}

theorem fderivIdentity_49 {f g : Space n → ℂ} {y : Space n} (h : f =ᶠ[𝓝 y] g) (v : Space n) :
    fderivInProof_2 f y v = fderivInProof_2 g y v := by
  unfold Hyperbolic.fderivInProof_2; rw [h.fderiv_eq]

theorem fderivEqEq {f g : Space n → ℂ} {y : Space n} (h : f =ᶠ[𝓝 y] g) (v : Space n) :
    endInProof_2 f y v = endInProof_2 g y v := by
  unfold Hyperbolic.endInProof_2; rw [h.fderiv_eq]

theorem fderivFderivEqEq_2 {f g : Space n → ℂ} {y : Space n} (h : f =ᶠ[𝓝 y] g) :
    evalLeUniv f y = evalLeUniv g y := by
  funext j; exact fderivIdentity_49 h _

theorem unfoldSumCongrEq_10 {a b : Space n → Space n} {y : Space n} (h : a =ᶠ[𝓝 y] b) :
    arithmeticInProof_130 a y = arithmeticInProof_130 b y := by
  unfold arithmeticInProof_130
  exact Finset.sum_congr rfl fun j _ => fderivEqEq (h.mono fun z hz => congrFun hz j) _

theorem valueEqZero_373 (y : Space n) : evalLeUniv (fun _ : Space n => (0 : ℂ)) y = 0 := by
  funext j; simp [evalLeUniv, Hyperbolic.fderivInProof_2]

theorem valueEqZero_489 (y : Space n) : arithmeticInProof_130 (fun _ : Space n => (0 : Space n)) y = 0 := by
  simp [arithmeticInProof_130, Hyperbolic.endInProof_2]

theorem contDiffOnGt_5 (hK : CoordsSpaceFderivMemLpData) {O : Set (Space n)} (hO : IsOpen O) {g : Space n → ℂ}
    (hg : ContDiffOn ℝ ∞ g O) (v : Space n) : ContDiffOn ℝ ∞ (fun z => endInProof_2 g z v) O :=
  fun y hy => ((hK.smooth n g y v (hg.contDiffAt (hO.mem_nhds hy))).1).contDiffWithinAt

theorem integrableOnGtMul (hK : SpaceContDiffAtFderivMemLpData) {O : Set (Space n)} (hO : IsOpen O) {g θ : Space n → ℂ}
    (hg : ContDiffOn ℝ ∞ g O) (hθ : ContDiffHasCompactSupportCondition O θ) : IntegrableOn (fun y => g y * θ y) O := by
  have h := (hK.parts n O g θ 0 hO hg hθ).1
  exact (h.1.continuous.integrable_of_hasCompactSupport h.2.1).integrableOn

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {C : MvPolynomialSubmoduleSubgroupData Y n}

theorem secIdentity_2 (hG : C.RestrictIsOpenBaseSecData) {O : Set (Space n)} {σ : Space n → Y} (hS : C.IsOpenDifferentiableOnCondition O σ)
    {ξ : Space n} (hξ : ξ ∈ O) :
    σ ξ ∈ C.mvPolynomialEqAdjoin ∧ C.p (σ ξ) = ξ ∧ C.sec (σ ξ) =ᶠ[𝓝 ξ] σ := by
  have hp : C.p (σ ξ) = ξ := hS.2.2.2 ξ hξ
  refine ⟨?_, hp, (hG.fderivIdentity_2 O σ hS).2 ξ hξ⟩
  show C.p (σ ξ) ∈ C.base
  rw [hp]; exact hS.2.1 hξ

theorem secIdentity (hG : C.RestrictIsOpenBaseSecData) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Y → E} {K : Set (Space n)} (hf : C.IsCompactBaseCondition K f) {x : Y} (hx : x ∈ C.mvPolynomialEqAdjoin)
    (hxK : C.p x ∉ K) : f ∘ C.sec x =ᶠ[𝓝 (C.p x)] fun _ => 0 := by
  filter_upwards [hG.hSecIdentity x hx, hf.1.isClosed.isOpen_compl.mem_nhds hxK] with ξ h1 h2
  exact hf.2.2 _ h1.1 (by rw [h1.2.1]; exact h2)

omit [TopologicalSpace Y] in
theorem smoothInProof_9 (hK : CoordsSpaceFderivMemLpData) {v : Y → Space n} (hvImpl : C.ValuationSubringMvPolynomial v) : C.SmoothImpl v := by
  intro x hx
  obtain ⟨g, hg⟩ := hvImpl x hx
  have logHeightLeFinrank : (v ∘ C.sec x) =ᶠ[𝓝 (C.p x)] evalLeUniv g := hg.mono fun ξ h => h.2.symm
  have hgx : ContDiffAt ℝ ∞ g (C.p x) := hg.self_of_nhds.1
  refine ContDiffAt.congr_of_eventuallyEq ?_ logHeightLeFinrank
  rw [contDiffAt_pi]
  intro j
  exact (hK.smooth n g (C.p x) (tendstoGtAtTop_3 j) hgx).2

theorem closedInProof_40 (hK : SchemeBranchSmoothCurveIntegralData) (hG : C.RestrictIsOpenBaseSecData) {v : Y → Space n} (hvImpl : C.ValuationSubringMvPolynomial v) :
    C.ClosedImpl v := by
  have hs := smoothInProof_9 hK.first hvImpl
  intro O σ hS θ hθ j k
  have hO : IsOpen O := hS.1
  have hc : ContDiffOn ℝ ∞ (v ∘ σ) O := (hG.smooth (Space n) v hs).2 O σ hS
  have hTotalDegreeLePow : ∀ i, ContDiffOn ℝ ∞ (fun y => (v ∘ σ) y i) O := fun i => contDiffOn_pi.mp hc i
  have ht : ∀ w, ContDiffHasCompactSupportCondition O (fun y => fderivInProof_2 θ y w) := fun w =>
    (hK.second.parts n O _ θ w hO (hTotalDegreeLePow j) hθ).2.2.2.1
  have hint : ∀ i w, IntegrableOn (fun y => (v ∘ σ) y i * fderivInProof_2 θ y w) O := fun i w =>
    integrableOnGtMul hK.second hO (hTotalDegreeLePow i) (ht w)
  have colIdentityMemValuationSubring : ∫ y in O, (v ∘ σ) y k * fderivInProof_2 θ y (tendstoGtAtTop_3 j) =
      -∫ y in O, fderivInProof_2 (fun z => (v ∘ σ) z k) y (tendstoGtAtTop_3 j) * θ y :=
    (hK.second.parts n O _ θ (tendstoGtAtTop_3 j) hO (hTotalDegreeLePow k) hθ).2.2.2.2.2
  have BinaryPolynomialImpl : ∫ y in O, (v ∘ σ) y j * fderivInProof_2 θ y (tendstoGtAtTop_3 k) =
      -∫ y in O, fderivInProof_2 (fun z => (v ∘ σ) z j) y (tendstoGtAtTop_3 k) * θ y :=
    (hK.second.parts n O _ θ (tendstoGtAtTop_3 k) hO (hTotalDegreeLePow j) hθ).2.2.2.2.2
  have hsym : EqOn (fun y => fderivInProof_2 (fun z => (v ∘ σ) z k) y (tendstoGtAtTop_3 j) * θ y)
      (fun y => fderivInProof_2 (fun z => (v ∘ σ) z j) y (tendstoGtAtTop_3 k) * θ y) O := by
    intro ξ hξ
    obtain ⟨hd, hp, hsecImpl⟩ := secIdentity_2 hG hS hξ
    obtain ⟨g, hg⟩ := hvImpl _ hd
    rw [hp] at hg
    have e : ∀ i, (fun z => (v ∘ σ) z i) =ᶠ[𝓝 ξ] fun z => fderivInProof_2 g z (tendstoGtAtTop_3 i) := fun i =>
      (hg.and hsecImpl).mono fun z h => by
        show v (σ z) i = fderivInProof_2 g z (tendstoGtAtTop_3 i)
        rw [← h.2, ← h.1.2]; rfl
    have g2 : ContDiffAt ℝ 2 g ξ := hg.self_of_nhds.1.of_le (by simp)
    simp only
    rw [fderivIdentity_49 (e k), fderivIdentity_49 (e j), hK.second.symm n g ξ (tendstoGtAtTop_3 k) (tendstoGtAtTop_3 j) g2]
  simp only [Pi.zero_apply, zero_mul, integral_zero]
  rw [integral_sub (hint k _) (hint j _), colIdentityMemValuationSubring, BinaryPolynomialImpl, setIntegral_congr_fun hO.measurableSet hsym]
  ring

theorem matrixMembership_45 (hG : C.RestrictIsOpenBaseSecData) {u : Y → ℂ} (hu : C.SmoothImpl u) : C.ValuationSubringMvPolynomial (C.matrixMembership u) := by
  intro x hx
  refine ⟨u ∘ C.sec x, ?_⟩
  filter_upwards [hG.hSecIdentity x hx] with ξ h
  obtain ⟨hd, hp, hs⟩ := h
  have h1 := hu _ hd
  rw [hp] at h1
  have e : u ∘ C.sec (C.sec x ξ) =ᶠ[𝓝 ξ] u ∘ C.sec x := hs.fun_comp u
  refine ⟨h1.congr_of_eventuallyEq e.symm, ?_⟩
  unfold MvPolynomialSubmoduleSubgroupData.matrixMembership; rw [hp]; exact (fderivFderivEqEq_2 e).symm

theorem matrixMembership_44 (hG : C.RestrictIsOpenBaseSecData) {u : Y → ℂ} {K : Set (Space n)} (hu : C.IsCompactBaseCondition K u) :
    C.IsCompactBaseCondition K (C.matrixMembership u) := by
  refine ⟨hu.1, hu.2.1, fun x hx hxK => ?_⟩
  unfold MvPolynomialSubmoduleSubgroupData.matrixMembership
  rw [fderivFderivEqEq_2 (secIdentity hG hu hx hxK), valueEqZero_373]

theorem smoothInProof_19 (hK : CoordsSpaceFderivMemLpData) (hG : C.RestrictIsOpenBaseSecData) {a : Y → Space n} (ha : C.SmoothImpl a) :
    C.SmoothImpl (C.natDegreeBound a) := by
  intro x hx
  have e : C.natDegreeBound a ∘ C.sec x =ᶠ[𝓝 (C.p x)] arithmeticInProof_130 (a ∘ C.sec x) := by
    filter_upwards [hG.hSecIdentity x hx] with ξ h
    show C.natDegreeBound a (C.sec x ξ) = _
    unfold MvPolynomialSubmoduleSubgroupData.natDegreeBound; rw [h.2.1]; exact unfoldSumCongrEq_10 (h.2.2.fun_comp a)
  refine ContDiffAt.congr_of_eventuallyEq ?_ e
  unfold arithmeticInProof_130
  refine ContDiffAt.sum fun j _ => ?_
  exact (hK.smooth n _ _ _ (contDiffAt_pi.mp (ha x hx) j)).1

theorem isOpenContDiffOn (hK : SchemeBranchSmoothCurveIntegralData) (hG : C.RestrictIsOpenBaseSecData) {a : Y → Space n} (ha : C.SmoothImpl a) :
    C.SecCondition a (C.natDegreeBound a) := by
  intro O σ hS θ hθ
  have hO : IsOpen O := hS.1
  have hc : ContDiffOn ℝ ∞ (a ∘ σ) O := (hG.smooth (Space n) a ha).2 O σ hS
  have hTotalDegreeLePow : ∀ j, ContDiffOn ℝ ∞ (fun y => (a ∘ σ) y j) O := fun j => contDiffOn_pi.mp hc j
  have P : ∀ j, ∫ y in O, (a ∘ σ) y j * endInProof_2 θ y (tendstoGtAtTop_3 j) =
      -∫ y in O, endInProof_2 (fun z => (a ∘ σ) z j) y (tendstoGtAtTop_3 j) * θ y := fun j =>
    (hK.second.parts n O _ θ (tendstoGtAtTop_3 j) hO (hTotalDegreeLePow j) hθ).2.2.2.2.1
  have SubDegCondition : ∀ j, IntegrableOn (fun y => (a ∘ σ) y j * endInProof_2 θ y (tendstoGtAtTop_3 j)) O := fun j =>
    integrableOnGtMul hK.second hO (hTotalDegreeLePow j) (hK.second.parts n O _ θ (tendstoGtAtTop_3 j) hO (hTotalDegreeLePow j) hθ).2.2.1
  have countInProof : ∀ j, IntegrableOn (fun y => endInProof_2 (fun z => (a ∘ σ) z j) y (tendstoGtAtTop_3 j) * θ y) O :=
    fun j => integrableOnGtMul hK.second hO (contDiffOnGt_5 hK.first hO (hTotalDegreeLePow j) _) hθ
  have e : EqOn (fun y => (C.natDegreeBound a ∘ σ) y * θ y)
      (fun y => ∑ j, endInProof_2 (fun z => (a ∘ σ) z j) y (tendstoGtAtTop_3 j) * θ y) O := by
    intro ξ hξ
    obtain ⟨_, hp, hsecImpl⟩ := secIdentity_2 hG hS hξ
    show C.natDegreeBound a (σ ξ) * θ ξ = _
    unfold MvPolynomialSubmoduleSubgroupData.natDegreeBound
    rw [hp, unfoldSumCongrEq_10 (hsecImpl.fun_comp a), arithmeticInProof_130, Finset.sum_mul]
  rw [setIntegral_congr_fun hO.measurableSet e, integral_finsetSum _ (fun j _ => countInProof j),
    integral_finsetSum _ (fun j _ => SubDegCondition j), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [P j, neg_neg]

theorem unfoldSecIdentity (hG : C.RestrictIsOpenBaseSecData) {a : Y → Space n} {K : Set (Space n)} (ha : C.IsCompactBaseCondition K a) :
    C.IsCompactBaseCondition K (C.natDegreeBound a) := by
  refine ⟨ha.1, ha.2.1, fun x hx hxK => ?_⟩
  unfold MvPolynomialSubmoduleSubgroupData.natDegreeBound
  rw [unfoldSumCongrEq_10 (secIdentity hG ha hx hxK), valueEqZero_489]

omit [TopologicalSpace Y] in
theorem smoothEqAdd (hK : CoordsSpaceFderivMemLpData) {a a' : Y → Space n} (c : ℂ) (ha : C.SmoothImpl a)
    (ha' : C.SmoothImpl a') : C.SmoothImpl (a + a') ∧ C.SmoothImpl (c • a) ∧ ∀ x ∈ C.mvPolynomialEqAdjoin,
      C.natDegreeBound (a + a') x = C.natDegreeBound a x + C.natDegreeBound a' x ∧ C.natDegreeBound (c • a) x = c * C.natDegreeBound a x := by
  have d : ∀ (b : Y → Space n), C.SmoothImpl b → ∀ x ∈ C.mvPolynomialEqAdjoin, ∀ j,
      DifferentiableAt ℝ (fun z => (b ∘ C.sec x) z j) (C.p x) := fun b hb x hx j =>
    (contDiffAt_pi.mp (hb x hx) j).differentiableAt (by simp)
  refine ⟨fun x hx => (ha x hx).add (ha' x hx), fun x hx => (ha x hx).const_smul c,
    fun x hx => ⟨?_, ?_⟩⟩
  · unfold MvPolynomialSubmoduleSubgroupData.natDegreeBound arithmeticInProof_130
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (hK.ring n _ _ (C.p x) (tendstoGtAtTop_3 j) (d a ha x hx j) (d a' ha' x hx j)).1
  · unfold MvPolynomialSubmoduleSubgroupData.natDegreeBound arithmeticInProof_130
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := (hK.ring n (fun _ => c) _ (C.p x) (tendstoGtAtTop_3 j) (differentiableAt_const c)
      (d a ha x hx j)).2.2.2.2.1
    have h0 : endInProof_2 (fun _ : Space n => c) (C.p x) (tendstoGtAtTop_3 j) = 0 := by simp [Hyperbolic.endInProof_2]
    rw [h0, zero_mul, add_zero] at h
    exact h

theorem smoothEqSubMembership (hK : SpaceContDiffAtFderivMemLpData) (hG : C.RestrictIsOpenBaseSecData) (hb : IsOpen C.base) {φ : Y → ℝ}
    {κ : Space n → ℝ} (hφ : C.SmoothImpl φ) (hκ : ContDiffOn ℝ ∞ κ C.base) :
    C.SmoothImpl (fun x => φ x + κ (C.p x)) ∧ ∀ x ∈ C.mvPolynomialEqAdjoin, ∀ v,
      C.subMembership (fun x => φ x + κ (C.p x)) x v = C.subMembership φ x v + fderivInProof κ (C.p x) v := by
  have e : ∀ x ∈ C.mvPolynomialEqAdjoin, (fun x => φ x + κ (C.p x)) ∘ C.sec x =ᶠ[𝓝 (C.p x)]
      fun z => (φ ∘ C.sec x) z + κ z := by
    intro x hx
    filter_upwards [hG.pull ℝ κ x hx] with z hz
    simp only [Function.comp_apply] at hz ⊢
    rw [hz]
  have hk : ∀ x ∈ C.mvPolynomialEqAdjoin, ContDiffAt ℝ ∞ κ (C.p x) := fun x hx =>
    hκ.contDiffAt (hb.mem_nhds hx)
  refine ⟨fun x hx => ((hφ x hx).add (hk x hx)).congr_of_eventuallyEq (e x hx),
    fun x hx v => ?_⟩
  unfold MvPolynomialSubmoduleSubgroupData.subMembership
  rw [(hK.spaceInProof_2 n _ _ _ v).2 (e x hx)]
  exact (hK.spaceContDiffAt n _ _ 0 _ v ((hφ x hx).of_le (by simp))
    ((hk x hx).of_le (by simp))).1

theorem formsImpl (hK : SchemeBranchSmoothCurveIntegralData) (hG : C.RestrictIsOpenBaseSecData) (hb : IsOpen C.base) : C.SubgroupCoreConditionCondition where
  exact _ hvImpl := ⟨smoothInProof_9 hK.first hvImpl, closedInProof_40 hK hG hvImpl⟩
  matrixMembership _ hu := ⟨matrixMembership_45 hG hu, fun _ h => matrixMembership_44 hG h⟩
  natDegreeBound _ ha := ⟨smoothInProof_19 hK.first hG ha, isOpenContDiffOn hK hG ha, fun _ h => unfoldSecIdentity hG h⟩
  linear _ _ c ha ha' := smoothEqAdd hK.first c ha ha'
  subMembership _ _ hφ hκ := smoothEqSubMembership hK.second hG hb hφ hκ

end rangeIdentity_50

theorem rangeIdentity_50 : ArithmeticHyperbolicCondition_2 := by
  intro hK logMax_19 n Y _ _ C hC
  exact rangeIdentity_50.formsImpl hK (logMax_19 n Y C hC) hC.isOpen

end Arithmetic.MilnorWood.L2Extension
