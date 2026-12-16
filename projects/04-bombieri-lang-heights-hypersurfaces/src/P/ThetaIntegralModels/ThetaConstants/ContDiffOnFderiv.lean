module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Sets.Opens

@[expose] public section

noncomputable section

namespace Arithmetic.MatrixConditionSubmonoidSingleData

open scoped ContDiff
open TopologicalSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def subalgebraInProof_12 (U : Opens (ι → ℂ)) : Subalgebra ℂ (U → ℂ) where
  carrier := {f | ∃ F : (ι → ℂ) → ℂ, ContDiffOn ℂ ∞ F U ∧ ∀ x : U, f x = F x}
  mul_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x * F' x, hF.mul hF', fun x => by simp [h, h']⟩
  add_mem' := by
    rintro f f' ⟨F, hF, h⟩ ⟨F', hF', h'⟩
    exact ⟨fun x => F x + F' x, hF.add hF', fun x => by simp [h, h']⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiffOn_const, fun _ => rfl⟩

variable {U : Opens (ι → ℂ)} {V : Opens (κ → ℂ)}

def subalgebraInProof_12.subalgebraInProof_96 (F : (ι → ℂ) → ℂ) (hF : ContDiffOn ℂ ∞ F U) : subalgebraInProof_12 U :=
  ⟨fun x => F x, F, hF, fun _ => rfl⟩

def subalgebraInProof_12.castSuccEqLast (f : subalgebraInProof_12 U) : (ι → ℂ) → ℂ := Function.extend Subtype.val f.1 0

@[simp]
theorem subalgebraInProof_12.subalgebraIdentity (f : subalgebraInProof_12 U) (x : U) : subalgebraInProof_12.castSuccEqLast f x = f.1 x :=
  Subtype.val_injective.extend_apply _ _ x

theorem subalgebraInProof_12.contDiffOnSubalgebra (f : subalgebraInProof_12 U) : ContDiffOn ℂ ∞ (subalgebraInProof_12.castSuccEqLast f) U := by
  obtain ⟨F, hF, h⟩ := f.2
  exact hF.congr fun x hx => (subalgebraInProof_12.subalgebraIdentity f ⟨x, hx⟩).trans (h ⟨x, hx⟩)

theorem subalgebraInProof_12.differentiableAtSubalgebra (f : subalgebraInProof_12 U) {x : ι → ℂ} (hx : x ∈ U) :
    DifferentiableAt ℂ (subalgebraInProof_12.castSuccEqLast f) x :=
  ((subalgebraInProof_12.contDiffOnSubalgebra f).contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)

theorem subalgebraInProof_12.continuousInProof (f : subalgebraInProof_12 U) : Continuous f.1 := by
  have h := (subalgebraInProof_12.contDiffOnSubalgebra f).continuousOn
  rw [continuousOn_iff_continuous_domRestrict] at h
  convert h using 1
  funext x
  simp

theorem subalgebraInProof_12.fderivIdentity_80 (f : subalgebraInProof_12 U) {F : (ι → ℂ) → ℂ} (h : ∀ x : U, f.1 x = F x) (x : U) :
    fderiv ℂ (subalgebraInProof_12.castSuccEqLast f) x = fderiv ℂ F x := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [U.isOpen.mem_nhds x.2] with y hy
  exact (subalgebraInProof_12.subalgebraIdentity f ⟨y, hy⟩).trans (h ⟨y, hy⟩)

theorem subalgebraInProof_12.contDiffOnGtFderiv_2 (f : subalgebraInProof_12 U) (v : ι → ℂ) :
    ContDiffOn ℂ ∞ (fun x => fderiv ℂ (subalgebraInProof_12.castSuccEqLast f) x v) U := by
  exact ((subalgebraInProof_12.contDiffOnSubalgebra f).fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const

def subalgebraInProof_12.derivationAdicCompletion (U : Opens (ι → ℂ)) (v : ι → ℂ) : Derivation ℂ (subalgebraInProof_12 U) (subalgebraInProof_12 U) where
  toFun f := subalgebraInProof_12.subalgebraInProof_96 _ (subalgebraInProof_12.contDiffOnGtFderiv_2 f v)
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (subalgebraInProof_12.castSuccEqLast (f + g)) x v =
      fderiv ℂ (subalgebraInProof_12.castSuccEqLast f) x v + fderiv ℂ (subalgebraInProof_12.castSuccEqLast g) x v
    rw [subalgebraInProof_12.fderivIdentity_80 (f + g) (F := subalgebraInProof_12.castSuccEqLast f + subalgebraInProof_12.castSuccEqLast g)
      (fun y => by simp) x, ((subalgebraInProof_12.differentiableAtSubalgebra f x.2).hasFDerivAt.add
      (subalgebraInProof_12.differentiableAtSubalgebra g x.2).hasFDerivAt).fderiv]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change fderiv ℂ (subalgebraInProof_12.castSuccEqLast (c • f)) x v = c * fderiv ℂ (subalgebraInProof_12.castSuccEqLast f) x v
    rw [subalgebraInProof_12.fderivIdentity_80 (c • f) (F := fun y => c * subalgebraInProof_12.castSuccEqLast f y) (fun y => by simp) x,
      ((subalgebraInProof_12.differentiableAtSubalgebra f x.2).hasFDerivAt.const_mul c).fderiv]
    rfl
  map_one_eq_zero' := Subtype.ext <| funext fun x => show fderiv ℂ (subalgebraInProof_12.castSuccEqLast 1) x v = 0 by
    rw [subalgebraInProof_12.fderivIdentity_80 1 (F := fun _ => 1) (fun y => rfl) x, (hasFDerivAt_const (1 : ℂ) _).fderiv]
    rfl
  leibniz' f g := Subtype.ext <| funext fun x => show fderiv ℂ (subalgebraInProof_12.castSuccEqLast (f * g)) x v =
      f.1 x * fderiv ℂ (subalgebraInProof_12.castSuccEqLast g) x v + g.1 x * fderiv ℂ (subalgebraInProof_12.castSuccEqLast f) x v by
    rw [subalgebraInProof_12.fderivIdentity_80 (f * g) (F := subalgebraInProof_12.castSuccEqLast f * subalgebraInProof_12.castSuccEqLast g)
      (fun y => by simp) x, ((subalgebraInProof_12.differentiableAtSubalgebra f x.2).hasFDerivAt.mul
      (subalgebraInProof_12.differentiableAtSubalgebra g x.2).hasFDerivAt).fderiv]
    simp

theorem subalgebraInProof_12.fderivIdentity_9 (v : ι → ℂ) (f : subalgebraInProof_12 U) (x : U) :
    (subalgebraInProof_12.derivationAdicCompletion U v f).1 x = fderiv ℂ (subalgebraInProof_12.castSuccEqLast f) x v := rfl

theorem subalgebraInProof_12.subalgebraEqD (v : ι → ℂ) (f : subalgebraInProof_12 U) {F : (ι → ℂ) → ℂ}
    (h : ∀ x : U, f.1 x = F x) (x : U) {d : ℂ} (hd : HasDerivAt (fun t : ℂ => F (x.1 + t • v)) d 0) :
    (subalgebraInProof_12.derivationAdicCompletion U v f).1 x = d := by
  rw [subalgebraInProof_12.fderivIdentity_9, subalgebraInProof_12.fderivIdentity_80 f h]
  have hF : DifferentiableAt ℂ F x := by
    refine (subalgebraInProof_12.differentiableAtSubalgebra f x.2).congr_of_eventuallyEq ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    exact (h ⟨y, hy⟩).symm.trans (subalgebraInProof_12.subalgebraIdentity f ⟨y, hy⟩).symm
  have hl : HasDerivAt (fun t : ℂ => x.1 + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x.1
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x.1 + (0 : ℂ) • v) := by
    simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℂ) hl).unique hd

def subalgebraInProof_12.valueImpl (x : U) : subalgebraInProof_12 U →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : U => ℂ) x).comp (subalgebraInProof_12 U).val

def subalgebraInProof_12.preimageImpl (Φ : (ι → ℂ) → κ → ℂ) (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U V) :
    subalgebraInProof_12 V →ₐ[ℂ] subalgebraInProof_12 U where
  toFun f := ⟨fun x => f.1 ⟨Φ x, hm x.2⟩, fun x => subalgebraInProof_12.castSuccEqLast f (Φ x),
    (subalgebraInProof_12.contDiffOnSubalgebra f).comp hΦ hm, fun x => (subalgebraInProof_12.subalgebraIdentity f ⟨Φ x, hm x.2⟩).symm⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def subalgebraInProof_12.matrixDependent [DecidableEq ι] (f : ι → subalgebraInProof_12 U) : subalgebraInProof_12 U :=
  (Matrix.of fun s t : ι => subalgebraInProof_12.derivationAdicCompletion U (Pi.single t 1) (f s)).det

theorem subalgebraInProof_12.subalgebraEqMatrix_3 [DecidableEq ι] (f : ι → subalgebraInProof_12 U) (x : U) :
    (subalgebraInProof_12.matrixDependent f).1 x =
      (Matrix.of fun s t : ι => fderiv ℂ (subalgebraInProof_12.castSuccEqLast (f s)) x (Pi.single t 1)).det :=
  AlgHom.map_det (subalgebraInProof_12.valueImpl x) (Matrix.of fun s t : ι => subalgebraInProof_12.derivationAdicCompletion U (Pi.single t 1) (f s))

theorem subalgebraInProof_12.subalgebraMatrixDependent [DecidableEq ι] {U' : Opens (ι → ℂ)} (Φ : (ι → ℂ) → ι → ℂ)
    (hΦ : ContDiffOn ℂ ∞ Φ U) (hm : Set.MapsTo Φ U U') (f : ι → subalgebraInProof_12 U') (x : U) :
    (subalgebraInProof_12.matrixDependent fun s => subalgebraInProof_12.preimageImpl Φ hΦ hm (f s)).1 x =
      (subalgebraInProof_12.matrixDependent f).1 ⟨Φ x, hm x.2⟩ * LinearMap.det (fderiv ℂ Φ x : (ι → ℂ) →ₗ[ℂ] ι → ℂ) := by
  set L : (ι → ℂ) →ₗ[ℂ] ι → ℂ :=
    LinearMap.pi fun s => (fderiv ℂ (subalgebraInProof_12.castSuccEqLast (f s)) (Φ x) : (ι → ℂ) →ₗ[ℂ] ℂ) with hL
  have polynomialAeval_27 : DifferentiableAt ℂ Φ x :=
    (hΦ.contDiffAt (U.isOpen.mem_nhds x.2)).differentiableAt (by simp)
  have hA : (Matrix.of fun s t : ι => fderiv ℂ (subalgebraInProof_12.castSuccEqLast (f s)) (Φ x) (Pi.single t 1)) =
      LinearMap.toMatrix' L := by
    ext s t
    simp [LinearMap.toMatrix'_apply, L]
  rw [subalgebraInProof_12.subalgebraEqMatrix_3, subalgebraInProof_12.subalgebraEqMatrix_3, ← LinearMap.det_toMatrix', hA, ← Matrix.det_mul,
    ← LinearMap.toMatrix'_comp]
  congr 1
  ext s t
  have hfsImpl : ∀ y : U, (subalgebraInProof_12.preimageImpl Φ hΦ hm (f s)).1 y = (subalgebraInProof_12.castSuccEqLast (f s) ∘ Φ) y :=
    fun y => (subalgebraInProof_12.subalgebraIdentity (f s) ⟨Φ y, hm y.2⟩).symm
  rw [Matrix.of_apply, subalgebraInProof_12.fderivIdentity_80 _ hfsImpl x,
    fderiv_comp (x : ι → ℂ) (subalgebraInProof_12.differentiableAtSubalgebra (f s) (hm x.2)) polynomialAeval_27]
  simp [LinearMap.toMatrix'_apply, L]

theorem subalgebraInProof_12.fEqZero_7 (hU : Convex ℝ (U : Set (ι → ℂ))) (f : subalgebraInProof_12 U) (x : U)
    (h : ∀ᶠ y in nhds x, f.1 y = 0) : f = 0 := by
  apply Subtype.ext
  funext y
  change f.1 y = 0
  set ℓ : ℂ → ι → ℂ := fun t => x.1 + t • (y.1 - x.1) with hℓ
  have hContinuousEqContinuousConst : Continuous ℓ := by fun_prop
  set S : Set ℂ := ℓ ⁻¹' U with hS
  have hSo : IsOpen S := U.isOpen.preimage hContinuousEqContinuousConst
  have hSc : Convex ℝ S := by
    intro a ha b hb θ μ hθ hμ hMulEqMulLeMulOfNonnegRight_4
    have hAddIdentity_256 : (θ : ℂ) + μ = 1 := by exact_mod_cast hMulEqMulLeMulOfNonnegRight_4
    have key : ℓ (θ • a + μ • b) = θ • ℓ a + μ • ℓ b := by
      funext i
      simp only [hℓ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.real_smul]
      linear_combination (x.1 i) * hAddIdentity_256.symm
    change ℓ (θ • a + μ • b) ∈ (U : Set (ι → ℂ))
    rw [key]
    exact hU ha hb hθ hμ hMulEqMulLeMulOfNonnegRight_4
  have h0 : (0 : ℂ) ∈ S := by simp [hS, hℓ]
  have h1 : (1 : ℂ) ∈ S := by simp [hS, hℓ]
  have hd : DifferentiableOn ℂ (fun t => subalgebraInProof_12.castSuccEqLast f (ℓ t)) S := fun t ht =>
    ((subalgebraInProof_12.differentiableAtSubalgebra f ht).comp t (by fun_prop : DifferentiableAt ℂ ℓ t)).differentiableWithinAt
  have hx : ∀ᶠ z in nhds x.1, subalgebraInProof_12.castSuccEqLast f z = 0 := by
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at h
    filter_upwards [h, U.isOpen.mem_nhds x.2] with z hz hzUImpl
    rw [show z = (⟨z, hzUImpl⟩ : U).1 from rfl, subalgebraInProof_12.subalgebraIdentity]
    exact hz _ rfl
  have ht : Filter.Tendsto ℓ (nhds 0) (nhds x.1) := by
    simpa [hℓ] using hContinuousEqContinuousConst.tendsto 0
  have hz := (hd.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hSc.isPreconnected h0
    (ht.eventually hx) h1
  simpa [hℓ] using hz

theorem subalgebraInProof_12.isDomainImpl (hU : Convex ℝ (U : Set (ι → ℂ))) (hNeInProof : (U : Set (ι → ℂ)).Nonempty) :
    IsDomain (subalgebraInProof_12 U) := by
  obtain ⟨x₀, hx₀⟩ := hNeInProof
  have : Nontrivial (subalgebraInProof_12 U) := ⟨⟨0, 1, fun h => by
    have := congrArg (fun f : subalgebraInProof_12 U => f.1 ⟨x₀, hx₀⟩) h
    simp at this⟩⟩
  have : NoZeroDivisors (subalgebraInProof_12 U) := ⟨fun {f g} hfg => by
    by_contra hc
    obtain ⟨x, hx⟩ : ∃ x : U, f.1 x ≠ 0 := by
      by_contra hf
      exact hc (Or.inl (Subtype.ext (funext fun y => not_not.1 fun hy => hf ⟨y, hy⟩)))
    refine hc (Or.inr ?_)
    refine (subalgebraInProof_12.fEqZero_7 hU g x ?_)
    filter_upwards [(subalgebraInProof_12.continuousInProof f).continuousAt.eventually_ne hx] with y hy
    have : f.1 y * g.1 y = 0 := congrArg (fun k : subalgebraInProof_12 U => k.1 y) hfg
    exact (mul_eq_zero.1 this).resolve_left hy⟩
  exact NoZeroDivisors.to_isDomain _

end Arithmetic.MatrixConditionSubmonoidSingleData
