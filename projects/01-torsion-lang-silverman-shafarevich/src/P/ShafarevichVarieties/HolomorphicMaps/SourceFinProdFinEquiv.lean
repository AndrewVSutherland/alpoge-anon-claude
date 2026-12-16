import P.ShafarevichVarieties.HolomorphicMaps.ValuationSubringMatrixConditionData
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.Hodge.IsNoetherianRingIsAlgebraicCondition
variable {n r : ℕ}

theorem equivSymmApplyApplyEq (y : Fin r → E n) (i : Fin r) : zMemRange (linearIndependentIdentity y) i = y i := by
  funext j; simp only [zMemRange, linearIndependentIdentity, Equiv.symm_apply_apply]
theorem yIdentity_41 (y : E (r * n)) : linearIndependentIdentity (fun i => zMemRange y i) = y := by
  funext a; simp only [zMemRange, linearIndependentIdentity, Prod.mk.eta, Equiv.apply_symm_apply]
theorem singleIdentity_95 (i i' : Fin r) (j : Fin n) (c : ℂ) :
    zMemRange (Pi.single (finProdFinEquiv (i', j)) c : E (r * n)) i = if i = i' then Pi.single j c else 0 := by
  funext k
  by_cases h : i = i' <;> simp [zMemRange, Pi.single_apply, h]

def idealIdentity (f : Fin r → E n → E n) : E (r * n) → E (r * n) := fun z => linearIndependentIdentity fun i => f i (zMemRange z i)

section
variable (𝕜 : Type) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
def lieInProof_7 (i : Fin r) : E (r * n) →L[𝕜] E n := ContinuousLinearMap.pi fun j => .proj (finProdFinEquiv (i, j))
def continuousLinearMapProj_3 : (Fin r → E n) →L[𝕜] E (r * n) := ContinuousLinearMap.pi fun a =>
  (ContinuousLinearMap.proj (finProdFinEquiv.symm a).2 : E n →L[𝕜] ℂ) ∘L .proj (finProdFinEquiv.symm a).1
variable {𝕜}
def detEqFromCols (A : Fin r → E n →L[𝕜] E n) : E (r * n) →L[𝕜] E (r * n) := continuousLinearMapProj_3 𝕜 ∘L ContinuousLinearMap.pi fun i => A i ∘L lieInProof_7 𝕜 i
theorem fromBlocksIdentity_4 (A : Fin r → E n →L[𝕜] E n) (w : E (r * n)) : detEqFromCols A w = linearIndependentIdentity fun i => A i (zMemRange w i) := rfl
theorem hasFDerivAtGtFderiv_2 {f : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, DifferentiableAt 𝕜 (f i) (zMemRange z i)) :
    HasFDerivAt (idealIdentity f) (detEqFromCols fun i => fderiv 𝕜 (f i) (zMemRange z i)) z :=
  (continuousLinearMapProj_3 𝕜).hasFDerivAt.comp z (hasFDerivAt_pi.2 fun i => HasFDerivAt.comp z (h i).hasFDerivAt (lieInProof_7 𝕜 i).hasFDerivAt)
theorem contDiffAtIdealIdentity {f : Fin r → E n → E n} {z : E (r * n)} (h : ∀ i, ContDiffAt 𝕜 ∞ (f i) (zMemRange z i)) : ContDiffAt 𝕜 ∞ (idealIdentity f) z :=
  (continuousLinearMapProj_3 𝕜).contDiff.contDiffAt.comp z (contDiffAt_pi.2 fun i => ContDiffAt.comp z (h i) (lieInProof_7 𝕜 i).contDiff.contDiffAt)
theorem continuousLinearMapCompApplyGt (A B : Fin r → E n →L[𝕜] E n) : detEqFromCols A ∘L detEqFromCols B = detEqFromCols fun i => A i ∘L B i := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, fromBlocksIdentity_4, equivSymmApplyApplyEq]
end

theorem continuousLinearMapGt (A : Fin r → E n →L[ℝ] E n) : normLeSingle (detEqFromCols A) = detEqFromCols fun i => normLeSingle (A i) :=
  ContinuousLinearMap.ext fun _ => funext fun _ => rfl

def equivPerm : Fin (r * n) ≃ Fin n × Fin r := finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
def valuationLePow (g : Fin r → FlipCondition n) : FlipCondition (r * n) := (blockDiagonal g).submatrix equivPerm equivPerm
theorem finProdFinEquivIdentity (g : Fin r → FlipCondition n) (i i' : Fin r) (j j' : Fin n) :
    valuationLePow g (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) = if i = i' then g i j j' else 0 := by
  simp only [valuationLePow, equivPerm, submatrix_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    blockDiagonal_apply]
theorem finProdFinEquivSurjectiveGt (A : Fin r → E n →L[ℝ] E n) : arithmeticEqMvPolynomial (detEqFromCols A) = valuationLePow fun i => arithmeticEqMvPolynomial (A i) := by
  ext a b
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [finProdFinEquivIdentity]
  show zMemRange (detEqFromCols A (Pi.single _ 1)) i j = _
  rw [fromBlocksIdentity_4, equivSymmApplyApplyEq, singleIdentity_95]
  by_cases h : i = i' <;> simp [h, arithmeticEqMvPolynomial]
theorem pullIdentity_19 (A : Fin r → E n →L[ℝ] E n) (g : Fin r → FlipCondition n) : pull (detEqFromCols A) (valuationLePow g) = valuationLePow fun i => pull (A i) (g i) := by
  unfold pull
  rw [finProdFinEquivSurjectiveGt]
  unfold valuationLePow
  rw [transpose_submatrix, ← submatrix_map, submatrix_mul_equiv, submatrix_mul_equiv, blockDiagonal_transpose,
    blockDiagonal_map _ _ (map_zero _), ← blockDiagonal_mul, ← blockDiagonal_mul]
theorem sumIdentity_786 (g : Fin r → FlipCondition n) (w v : E (r * n)) : w ⬝ᵥ valuationLePow g *ᵥ v = ∑ i, zMemRange w i ⬝ᵥ g i *ᵥ zMemRange v i := by
  simp only [dotProduct, mulVec]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [finProdFinEquivIdentity, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl
theorem starIdentity_30 (g : Fin r → FlipCondition n) (w : E (r * n)) : starInProof (valuationLePow g) w = ∑ i, starInProof (g i) (zMemRange w i) := by
  unfold starInProof
  rw [sumIdentity_786, Complex.re_sum]
  rfl
theorem posDefInProof_21 {g : Fin r → FlipCondition n} (h : ∀ i, (g i).PosDef) : (valuationLePow g).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · unfold valuationLePow IsHermitian
    rw [conjTranspose_submatrix, blockDiagonal_conjTranspose, funext fun i => (h i).1.eq]
  · rw [sumIdentity_786]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
    exact Finset.sum_pos' (fun l _ => (h l).posSemidef.dotProduct_mulVec_nonneg (zMemRange x l))
      ⟨i, Finset.mem_univ _, (h i).dotProduct_mulVec_pos (x := zMemRange x i) fun e => ha (congrFun e j)⟩

def toFunInvFun_3 : (Fin r → E n) ≃ₜ E (r * n) where
  toFun := linearIndependentIdentity
  invFun y := fun i => zMemRange y i
  left_inv y := funext (equivSymmApplyApplyEq y)
  right_inv := yIdentity_41
  continuous_toFun := (continuousLinearMapProj_3 ℂ).continuous
  continuous_invFun := continuous_pi fun i => (lieInProof_7 ℂ i).continuous

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (π : Y ≃ₜ (Fin r → X))
def submoduleInProof_14 (c : Fin r → EtaleCoordinates n X) (c' : EtaleCoordinates (r * n) Y) : Prop :=
  c'.source = {y | ∀ i, π y i ∈ (c i).source} ∧ ∀ y ∈ c'.source, c' y = linearIndependentIdentity fun i => c i (π y i)
def mk (c : Fin r → EtaleCoordinates n X) : EtaleCoordinates (r * n) Y :=
  π.transOpenPartialHomeomorph ((OpenPartialHomeomorph.pi c).transHomeomorph toFunInvFun_3)
theorem submoduleInProof_284 (c : Fin r → EtaleCoordinates n X) : submoduleInProof_14 π c (mk π c) :=
  ⟨Set.ext fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩, fun _ _ => rfl⟩

variable {π} {c d : Fin r → EtaleCoordinates n X} {c' d' : EtaleCoordinates (r * n) Y} {y : Y}
theorem submoduleInProof_14.zModIff (h : submoduleInProof_14 π c c') : y ∈ c'.source ↔ ∀ i, π y i ∈ (c i).source := by rw [h.1]; rfl
theorem submoduleInProof_14.at (h : submoduleInProof_14 π c c') (hy : y ∈ c'.source) (i : Fin r) : zMemRange (c' y) i = c i (π y i) := by rw [h.2 y hy, equivSymmApplyApplyEq]
theorem submoduleInProof_14.ev (h : submoduleInProof_14 π c c') (hy : y ∈ c'.source) {P : Fin r → E n → Prop} (hP : ∀ i, ∀ᶠ z in 𝓝 (c i (π y i)), P i z) :
    ∀ᶠ z in 𝓝 (c' y), ∃ x ∈ c'.source, z = c' x ∧ ∀ i, P i (c i (π x i)) := by
  have e : ∀ i, ∀ᶠ z in 𝓝 (c' y), P i (zMemRange z i) := fun i =>
    ((lieInProof_7 ℂ i).continuous.tendsto' _ _ (h.at hy i)).eventually (hP i)
  filter_upwards [c'.open_target.mem_nhds (c'.map_source hy), eventually_all.2 e] with z hz hz'
  refine ⟨_, c'.map_target hz, (c'.right_inv hz).symm, fun i => ?_⟩
  rw [← h.at (c'.map_target hz), c'.right_inv hz]
  exact hz' i
theorem submoduleInProof_14.differentiableAtEqToP (h : submoduleInProof_14 π c c') (h' : submoduleInProof_14 π d d') (hy : y ∈ c'.source) (hy' : y ∈ d'.source) :
    d' ∘ c'.symm =ᶠ[𝓝 (c' y)] idealIdentity fun i => d i ∘ (c i).symm := by
  filter_upwards [h.ev hy (P := fun _ _ => True) fun _ => Eventually.of_forall fun _ => trivial,
    (c'.continuousAt_symm (c'.map_source hy)).preimage_mem_nhds (d'.open_source.mem_nhds (by rwa [c'.left_inv hy]))] with z hz hz'
  obtain ⟨x, hx, rfl, -⟩ := hz
  show d' (c'.symm (c' x)) = linearIndependentIdentity fun i => d i ((c i).symm (zMemRange (c' x) i))
  rw [h'.2 _ hz', c'.left_inv hx]
  exact congrArg linearIndependentIdentity (funext fun i => by rw [h.at hx, (c i).left_inv (h.zModIff.1 hx i)])
theorem submoduleInProof_14.algebraicIndependentEqZero (h : submoduleInProof_14 π c c') (h' : submoduleInProof_14 π d d') (hy : y ∈ c'.source) (hy' : y ∈ d'.source)
    (hd : ∀ i, DifferentiableAt ℂ (d i ∘ (c i).symm) (c i (π y i))) :
    DifferentiableAt ℂ (d' ∘ c'.symm) (c' y) ∧ algebraicIndependentEqZero c' d' (c' y) = detEqFromCols fun i => algebraicIndependentEqZero (c i) (d i) (c i (π y i)) := by
  simp only [← h.at hy] at hd ⊢
  exact ⟨((hasFDerivAtGtFderiv_2 hd).congr_of_eventuallyEq (h.differentiableAtEqToP h' hy hy')).differentiableAt,
    ((hasFDerivAtGtFderiv_2 fun i => (hd i).restrictScalars ℝ).congr_of_eventuallyEq (h.differentiableAtEqToP h' hy hy')).fderiv⟩

variable [ChartedSpace (E n) X] [ChartedSpace (E (r * n)) Y]
  (submoduleRefl : ∀ y, submoduleInProof_14 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y)) (h : submoduleInProof_14 π c c') (hc : ∀ i, SourceChartAtCondition (c i))
include submoduleRefl h hc
theorem differentiableAtGtTop : SourceChartAtCondition c' := fun x₀ x hx =>
  have q := fun i => hc i (π x₀ i) (π x i) ⟨h.zModIff.1 hx.1 i, (submoduleRefl x₀).zModIff.1 hx.2 i⟩
  ⟨(h.algebraicIndependentEqZero (submoduleRefl x₀) hx.1 hx.2 fun i => (q i).1).1, ((submoduleRefl x₀).algebraicIndependentEqZero h hx.2 hx.1 fun i => (q i).2).1⟩
theorem toPIdentity_2 (hy : y ∈ c'.source) : toP c' (c' y) = detEqFromCols (fun i => toP (c i) (c i (π y i))) ∧
    chartAtInProof c' (c' y) = detEqFromCols fun i => chartAtInProof (c i) (c i (π y i)) := by
  have q := fun i => hc i (π y i) (π y i) ⟨h.zModIff.1 hy i, mem_chart_source _ _⟩
  have e := fun i => (c i).left_inv (h.zModIff.1 hy i)
  simp only [toP, chartAtInProof, c'.left_inv hy, e]
  exact ⟨(h.algebraicIndependentEqZero (submoduleRefl y) hy (mem_chart_source _ _) fun i => (q i).1).2,
    ((submoduleRefl y).algebraicIndependentEqZero h (mem_chart_source _ _) hy fun i => (q i).2).2⟩
end ProjectiveVarieties.Hodge.IsNoetherianRingIsAlgebraicCondition
