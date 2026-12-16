import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.MixedShimuraVarieties.MixedCaseAssembly.ClsCondition

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixSpanBoundCondition
open PureShimura SubmoduleFinAttributeCandData Matrix MvPolynomial
open SiegelModularVarieties (IdealIndRenameBindData Pt)
open SiegelModularVarieties.F (AlgebraicNumbersImpl ClosedConditionDimCondition_2 MvPolynomialIsHomogeneousCondition_9)

section
variable {κ κ' ι : Type} {x y z : κ → ℂ} {x' y' : κ' → ℂ} {α : ι → κ →₀ ℕ} {N : ℕ}
theorem invNeZeroDivEqInvMul_2 (h : IdealIndRenameBindData x y) (c₀ c : κ) : y c / y c₀ = x c / x c₀ := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0
theorem invNeZeroSmulSmul (h : IdealIndRenameBindData x y) : IdealIndRenameBindData y x :=
  let ⟨s, s0, e⟩ := h
  ⟨s⁻¹, inv_ne_zero s0, by rw [e, inv_smul_smul₀ s0]⟩
theorem mulNeZeroSmulSmul (h : IdealIndRenameBindData x y) (h' : IdealIndRenameBindData y z) : IdealIndRenameBindData x z :=
  let ⟨s, s0, e⟩ := h
  let ⟨t, t0, e'⟩ := h'
  ⟨t * s, mul_ne_zero t0 s0, by rw [e', e, smul_smul]⟩
theorem mulDivCancelMatrixGt (f : κ' → κ) (h : IdealIndRenameBindData x y) : IdealIndRenameBindData (fun i => x (f i)) fun i => y (f i) := by
  obtain ⟨s, s0, rfl⟩ := h
  exact ⟨s, s0, rfl⟩
theorem mulDivMulLeftMulNeZeroIffLeftEq {c : κ} (h : x c ≠ 0) : IdealIndRenameBindData (fun k => x k / x c) x := ⟨x c, h, funext fun _ => (mul_div_cancel₀ _ h).symm⟩
def matrixInProof_26 (x : κ → ℂ) (x' : κ' → ℂ) (i : κ × κ') : ℂ := x i.1 * x' i.2
theorem matrixNeZero_7 (n : x ≠ 0) (n' : x' ≠ 0) : matrixInProof_26 x x' ≠ 0 :=
  let ⟨c, h⟩ := Function.ne_iff.1 n
  let ⟨c', h'⟩ := Function.ne_iff.1 n'
  Function.ne_iff.2 ⟨(c, c'), mul_ne_zero h h'⟩
theorem matrixEqMul_29 (i j : κ × κ') : matrixInProof_26 x x' i / matrixInProof_26 x x' j = x i.1 / x j.1 * (x' i.2 / x' j.2) := mul_div_mul_comm _ _ _ _
theorem matrixInProof_506 (h : IdealIndRenameBindData x y) (h' : IdealIndRenameBindData x' y') : IdealIndRenameBindData (matrixInProof_26 x x') (matrixInProof_26 y y') := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨t, t0, rfl⟩ := h'
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => mul_mul_mul_comm _ _ _ _⟩
theorem cDistinct_2 (n : y ≠ 0) (n' : y' ≠ 0) (h : IdealIndRenameBindData (matrixInProof_26 x x') (matrixInProof_26 y y')) : IdealIndRenameBindData x y ∧ IdealIndRenameBindData x' y' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  obtain ⟨c', hc'⟩ := Function.ne_iff.1 n'
  replace hc : y c ≠ 0 := hc
  replace hc' : y' c' ≠ 0 := hc'
  replace e : ∀ i j, y i * y' j = s * (x i * x' j) := fun i j => congrFun e (i, j)
  have n0 := right_ne_zero_of_mul ((e c c').symm.trans_ne (mul_ne_zero hc hc'))
  refine ⟨⟨s * x' c' / y' c', div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hc', funext fun i => ?_⟩,
    s * x c / y c, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hc, funext fun j => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc', e]; ring
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc, mul_comm, e]; ring
theorem evalIdentity_203 (α : ι → κ →₀ ℕ) (x : κ → ℂ) (i : ι) : OptimalSubvarieties.optionEquivLeftEqZero α x i = eval x (monomial (α i) 1) := by
  rw [eval_monomial, one_mul]; rfl
theorem powNeZeroDegreeIdentity (h : ∀ i, (α i).degree = N) (p : IdealIndRenameBindData x y) : IdealIndRenameBindData (OptimalSubvarieties.optionEquivLeftEqZero α x) (OptimalSubvarieties.optionEquivLeftEqZero α y) := by
  obtain ⟨s, s0, rfl⟩ := p
  exact ⟨s ^ N, pow_ne_zero _ s0, funext fun i => by
    rw [Pi.smul_apply, evalIdentity_203, evalIdentity_203, OptimalSubvarieties.mvPolynomialIdentity_2 (isHomogeneous_monomial _ (h i))]; rfl⟩
theorem kMembership_5 (h : ∀ i, (α i).degree = N) {K : Subfield ℂ} (x0 : x ≠ 0) (m : ∀ c₀ c, x c / x c₀ ∈ K) (i₀ i : ι) :
    OptimalSubvarieties.optionEquivLeftEqZero α x i / OptimalSubvarieties.optionEquivLeftEqZero α x i₀ ∈ K := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
  rw [invNeZeroDivEqInvMul_2 (powNeZeroDegreeIdentity h (mulDivMulLeftMulNeZeroIffLeftEq hc))]
  exact div_mem (prod_mem fun k _ => pow_mem (m c k) _) (prod_mem fun k _ => pow_mem (m c k) _)
end

theorem algebraicNumbers_5 (k3 : SiegelModularVarieties.F.subgroupInProof_7) {A κ : Type} [Fintype κ] [TopologicalSpace A] {θ : A → κ → ℂ} {W : Set A}
    (hc : ∀ i, ContinuousOn (fun T => θ T i) W) (ne : ∀ T ∈ W, θ T ≠ 0)
    (d : ∀ T ∈ W, T ∈ closure {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ AlgebraicNumbersImpl}) : MvPolynomialIsHomogeneousCondition_9 θ AlgebraicNumbersImpl W :=
  (k3 _ _ W θ).2 AlgebraicNumbersImpl W {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ AlgebraicNumbersImpl} (fun _ h => h.1) (fun x h => ⟨ne x h.1, h.2⟩) (by
    rintro _ ⟨k, P, -, -, rfl⟩ h T hT
    exact closure_minimal (t := {0}) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) isClosed_singleton
      ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 hc) T hT).mono
        fun _ h => h.1).mem_closure_image (d T hT)))

theorem monicEqAlgebraMap {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    ∃ c, IsAlgebraic ℚ c ∧ ∀ σ : ℂ ≃+* ℂ, σ c = c → σ a = a ∧ σ b = b := by
  have := IntermediateField.finiteDimensional_adjoin_pair ha.isIntegral hb.isIntegral
  obtain ⟨c, hc⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ {a, b})
  refine ⟨c, (IsAlgebraic.of_finite ℚ c).algebraMap, fun σ s => ?_⟩
  have f : ∀ t ∈ IntermediateField.adjoin ℚ {c}, σ t = t := fun t h => by
    induction h using IntermediateField.adjoin_induction with
    | mem t h => exact h ▸ s
    | algebraMap q => simp
    | add _ _ _ _ u v => simp [u, v]
    | inv _ _ u => simp [u]
    | mul _ _ _ _ u v => simp [u, v]
  exact ⟨f ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩ (hc.ge trivial),
    f ⟨b, IntermediateField.subset_adjoin _ _ (by simp)⟩ (hc.ge trivial)⟩

variable {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {B : SubmoduleFinAttributeCandData g} {σ : ℂ ≃+* ℂ}
theorem degreeEqN (D : OptimalSubvarieties.distLeAdd g r M 𝔲) : ∃ N, ∀ i, (D.α i).degree = N := by
  rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
  exacts [⟨0, isEmptyElim⟩, ⟨_, fun j => (D.hom j i).1⟩]
theorem matrixMapMul_2 (D : OptimalSubvarieties.distLeAdd g r M 𝔲) {κ : Type} {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {p p' : B.P r}
    (h : ClosedConditionDimCondition_2 (OptimalSubvarieties.detEqUniv g r) (OptimalSubvarieties.co M) σ p.1 p'.1) (h' : ClosedConditionDimCondition_2 B.D.X θ σ p.2 p'.2) : ClosedConditionDimCondition_2 (B.X r) (intermediateFieldIdentity D.θ θ) σ p p' := by
  obtain ⟨N, hN⟩ := degreeEqN D
  refine ⟨⟨h.1, h'.1⟩, ⟨h.2.1, h'.2.1⟩, ?_⟩
  rw [show (fun i => σ (intermediateFieldIdentity D.θ θ p i)) = matrixInProof_26 (OptimalSubvarieties.optionEquivLeftEqZero D.α fun i => σ (OptimalSubvarieties.co M p.1 i)) fun i => σ (θ p.2 i) from
    funext fun i => by simp only [intermediateFieldIdentity, matrixInProof_26, OptimalSubvarieties.distLeAdd.θ, OptimalSubvarieties.optionEquivLeftEqZero, map_mul, map_finsuppProd, map_pow]]
  exact matrixInProof_506 (powNeZeroDegreeIdentity hN h.2.2) h'.2.2
theorem filterMembership {p : B.P r} (h : p ∈ B.X r) : B.filterInProof_4 p ∈ B.E.X := (B.prodIdentity_2.2.1 _ _).2 ⟨B.singleIdentity_6.2.2.2.2.1.1 h.1.2, h.2⟩

theorem addBoundLieClosure (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) : AlgebraicNumbersCondition_3 := fun D C M p m0 maxLeMaxRightMap h i j => by
  refine OptimalSubvarieties.xMemK ((a.G.f.coeffX_4 AlgebraicNumbersImpl inferInstance).2.1 _ (((x.lieClosure D).1.image fun z => C.θ M z i / C.θ M z j).mono ?_))
  rintro _ ⟨σ, s, rfl⟩
  have e := C.ex M σ m0 maxLeMaxRightMap (s _ (OptimalSubvarieties.algebraicNumbersIffIsAlgebraic.2 (C.base M m0 maxLeMaxRightMap).2))
  obtain ⟨p', u, m, c⟩ := e.1 p h.1
  exact ⟨p', (y.mkHu D C σ p p' u m h).1, (invNeZeroDivEqInvMul_2 (e.2 p p' u m c).2.2 j i).trans (map_div₀ σ _ _).symm⟩
end MixedShimura.MatrixSpanBoundCondition
