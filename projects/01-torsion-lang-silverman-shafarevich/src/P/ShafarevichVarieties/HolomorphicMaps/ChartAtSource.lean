import P.ShafarevichVarieties.HolomorphicMaps.SourceFinProdFinEquiv
import P.ShafarevichVarieties.HolomorphicMaps.CenterInvariant
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.Hodge.hMap_69
open IsNoetherianRingIsAlgebraicCondition
variable {n r : ℕ} {Z Y : submonoidInProof_2 (r * n)} {X : submonoidInProof_2 n} (π : Y.M ≃ₜ (Fin r → X.M)) (ψ : Fin r → Z.M → X.M)

def up (z : Z.M) : Y.M := π.symm fun i => ψ i z
theorem totalDegreeIffEval (z : Z.M) (i : Fin r) : π (up π ψ z) i = ψ i z := congrFun (π.apply_symm_apply _) i
theorem prodIdentity_3 (c : EtaleCoordinates (r * n) Z.M) (c' : Fin r → EtaleCoordinates n X.M) :
    detLog (up π ψ) c (mk π c') = fun y => linearIndependentIdentity fun i => summableBound (ψ i) c (c' i) y :=
  funext fun y => congrArg linearIndependentIdentity (funext fun i => congrArg (c' i) (totalDegreeIffEval π ψ (c.symm y) i))
theorem zModIff {c' : Fin r → EtaleCoordinates n X.M} {z : Z.M} (h : ∀ i, ψ i z ∈ (c' i).source) : up π ψ z ∈ (mk π c').source :=
  (submoduleInProof_284 π c').zModIff.2 fun i => by rw [totalDegreeIffEval]; exact h i
theorem aevalIdentity_45 {f : Fin r → E (r * n) → E n} {y : E (r * n)} (h : ∀ i, AnalyticAtCondition_2 (f i) y) : AnalyticAtCondition_2 (fun y => linearIndependentIdentity fun i => f i y) y :=
  (eventually_all.2 h).mono fun z q => (continuousLinearMapProj_3 ℂ).differentiableAt.comp z (differentiableAt_pi.2 q)

variable {π ψ}
theorem rel (C : MvPolynomialEvalCondition_2) (hp : SubmonoidSubmoduleReflSourceData X Y π) {F : Z.M → ℂ} (o : ArithmeticHeightTransferCondition (up π ψ) F) {μ : Z.M → E (r * n) →L[ℝ] E (r * n)}
    {ν : X.M → E n →L[ℝ] E n} {ν' : Y.M → E (r * n) →L[ℝ] E (r * n)}
    (h : ∀ (c : Fin r → EtaleCoordinates n X.M) c' (W : Fin r → E n → E n) y, SourceCondition_3 π c c' → (∀ i, AbsoluteValueCastCondition ν (c i) (W i) (π y i)) →
      AbsoluteValueCastCondition ν' c' (fun z => linearIndependentIdentity fun i => W i (zMemRange z i)) y) (R : ChartAtSummableBoundCondition ψ μ ν) : SubringMulVecCondition (up π ψ) μ ν' := by
  obtain ⟨k, w, hw⟩ := R
  refine ⟨fun y => ?_, fun z => linearIndependentIdentity fun i => w i z, fun z => ?_⟩
  · choose c W q using fun i => k (π y i)
    exact ⟨_, _, h c _ W y (submoduleInProof_284 π c) q⟩
  obtain ⟨c, W, l, q⟩ := hw z
  choose c' W' l' q using q
  have l2Impl := h c' _ W' (up π ψ z) (submoduleInProof_284 π c') fun i => by rw [totalDegreeIffEval]; exact l' i
  have p : Pair (up π ψ) c (mk π c') z := ⟨l.1, l2Impl.1, l.2.1, l2Impl.2.1⟩
  refine ⟨c, _, W, _, l, l2Impl, ((TendstoFilterCondition.fIdentity_9 l.2.1 ?_).eventually_nhds.and (aevalIdentity_45 q)).mono fun y e => e.2.congr_of_eventuallyEq e.1⟩
  filter_upwards [TendstoFilterCondition.aevalIdentity_57 o.1 p] with x a
  have d := ((TendstoFilterCondition.aevalDistinct C o a).restrictScalars ℝ).hasFDerivAt
  have e1 : ∀ i, summableBound (ψ i) c (c' i) = lieInProof_7 ℝ i ∘ detLog (up π ψ) c (mk π c') := fun i => by
    rw [prodIdentity_3]; exact funext fun y => (equivSymmApplyApplyEq (fun i => summableBound (ψ i) c (c' i) y) i).symm
  have e2 : ∀ i, fderiv ℝ (summableBound (ψ i) c (c' i)) (c x) (W (c x)) = zMemRange (fderiv ℝ (detLog (up π ψ) c (mk π c')) (c x) (W (c x))) i := fun i => by
    rw [e1, ((lieInProof_7 ℝ i).hasFDerivAt.comp _ d).fderiv]; rfl
  have e3Impl : ∀ i, summableBound (ψ i) c (c' i) (c x) = c' i (π (up π ψ x) i) := fun i => by
    rw [totalDegreeIffEval]; exact congrArg (fun x => c' i (ψ i x)) (c.left_inv a.2.2.1)
  have submoduleRefl : ∀ y, submoduleInProof_14 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y) := fun y => ⟨(hp.submoduleRefl y).1, (hp.submoduleRefl y).2⟩
  simp only [e2, e3Impl]
  rw [TendstoFilterCondition.submoduleRatFunc_2 a.2.2.1, (toPIdentity_2 submoduleRefl (submoduleInProof_284 π c') (fun i => (l' i).1) a.2.2.2).2, fromBlocksIdentity_4]
  simp only [equivSymmApplyApplyEq, (submoduleInProof_284 π c').at a.2.2.2]
  conv_lhs => rw [← yIdentity_41 (fderiv ℝ (detLog (up π ψ) c (mk π c')) (c x) (W (c x)))]
  rfl
end ProjectiveVarieties.Hodge.hMap_69

namespace ProjectiveVarieties.Hodge
open hMap_69 SmoothHypersurfaces.Hodge in
theorem projectiveVarietiesMap_11 : MvPolynomialEvalCondition_2 → SubmonoidConditionSubmonoidCondition → SubmonoidEtaleCoordinatesCondition_4 → SubmonoidEtaleCoordinatesCondition_5 → SubmonoidContinuousCondition → SubmonoidModelCondition_6 → SubmonoidModelCondition_8 := fun C _ valuationLtOne_3 pl subringIdentityColIdentity mulMemToSubmodule n r m G => by
  obtain ⟨C₀, c1, hC⟩ := mulMemToSubmodule (r * n) (Fin m → ℂ) G
  refine ⟨C₀ * ((r * n : ℕ) : ℝ), by positivity, fun Z X K ψ Ω k b j μ ν a pMemIdeal fb h => ?_⟩
  rcases j with _ | j
  · simp
  obtain ⟨Y, π, hp⟩ := valuationLtOne_3 n r X
  obtain ⟨p1, p2⟩ := pl n r X Y π hp
  choose ν' n1 n2Impl using p2
  obtain ⟨F, o, rfl⟩ := subringIdentityColIdentity (r * n) Z Y (up π ψ) Ω (π.symm.continuous.comp (continuous_pi pMemIdeal.1)) fun z => by
    obtain ⟨c, c', f, a1, a2, a3, a4Impl, ackBound_2⟩ := pMemIdeal.2 z
    refine ⟨c, IsNoetherianRingIsAlgebraicCondition.mk π c', f, ⟨a1, ((p1 c').2 _ (IsNoetherianRingIsAlgebraicCondition.submoduleInProof_284 π c') fun i => (a4Impl i).1).1, a2, zModIff π ψ fun i => (a4Impl i).2.1⟩, ?_⟩
    rw [prodIdentity_3]
    exact ⟨aevalIdentity_45 fun i => (a4Impl i).2.2, a3, ackBound_2⟩
  have q := hC Z Y K _ F k b (List.ofFn fun i => (μ i, ν' (ν i))) a o fb (List.forall_mem_ofFn_iff.2 fun i =>
    ⟨hMap_69.rel C hp o (n1 _) (h i).1, (h i).2.1, n2Impl _ a (h i).2.2⟩)
  rw [List.map_ofFn, List.length_ofFn] at q
  refine q.trans (mul_le_mul_of_nonneg_right ?_ (by unfold detIdentity; positivity))
  rw [mul_assoc, mul_pow C₀, mul_pow (C₀ ^ _), ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 2]
  refine mul_le_mul_of_nonneg_right (le_self_pow₀ c1 (by omega)) ?_
  rw [pow_mul]
  exact sq_nonneg _
end ProjectiveVarieties.Hodge
