import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.TaylorExpansion

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

section Frames

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

structure Frame (W : WeierstrassCurve K) where
  e : Fin 3 → AlgebraicClosure K
  s : AlgebraicClosure K
  root : ∀ i, aeval (e i) W.twoTorsionPolynomial.toPoly = 0
  inj : Function.Injective e
  sq : s ^ 2 = e 1 - e 0

namespace Frame

variable (fr : Frame W)

def subringIdentity : AlgebraicClosure K := fr.e 1 - fr.e 0

def lam : AlgebraicClosure K := (fr.e 2 - fr.e 0) / (fr.e 1 - fr.e 0)

def X (x : AlgebraicClosure K) : AlgebraicClosure K := (x - fr.e 0) / fr.subringIdentity

def Y (x y : AlgebraicClosure K) : AlgebraicClosure K :=
  (y + (algebraMap K (AlgebraicClosure K) W.a₁ * x + algebraMap K (AlgebraicClosure K) W.a₃) / 2) /
    (fr.subringIdentity * fr.s)

open Classical in
def mvPolynomialEqAeval : Pt W → (weierstrassCurveSubmodule fr.lam).toAffine.Point
  | .zero => 0
  | .some x y _ =>
    if h : (weierstrassCurveSubmodule fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then .some _ _ h else 0

def reorder (σ : Equiv.Perm (Fin 3)) : Frame W where
  e := fr.e ∘ σ
  s := Classical.choose (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)
  root i := fr.root (σ i)
  inj := fr.inj.comp σ.injective
  sq := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (fr.e (σ 1) - fr.e (σ 0)) two_pos)

def frameInProof_44 : Frame W := fr.reorder (Equiv.swap 0 1)
def frameInProof_45 : Frame W := fr.reorder (Equiv.swap 1 2)

def addSubgroupLam (N : ℕ) (T : Pt W) (n : ℕ) : AddSubgroup (weierstrassCurveSubmodule fr.lam).toAffine.Point :=
  AddSubgroup.zmultiples (fr.mvPolynomialEqAeval ((N / n) • T))

def H : ℝ := affineHeightImpl fr.lam + 1

end Frame

def pointSubmodule_2 {submoduleInProof : Type*} [Field submoduleInProof] {V : WeierstrassCurve.Affine submoduleInProof} : V.Point → submoduleInProof
  | .zero => 0
  | .some _ y _ => y

def intermediateFieldAlgebraicClosure (W : WeierstrassCurve K) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K (W.twoTorsionPolynomial.toPoly.rootSet (AlgebraicClosure K))

instance intermediateFieldAlgebraicClosure.instNumberField {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) :
    NumberField (intermediateFieldAlgebraicClosure W) := by
  have : FiniteDimensional K (intermediateFieldAlgebraicClosure W) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  exact { to_charZero := charZero_of_injective_algebraMap (algebraMap K (intermediateFieldAlgebraicClosure W)).injective
          to_finiteDimensional := Module.Finite.trans K (intermediateFieldAlgebraicClosure W) }

theorem Frame.univMembership_2 (fr : Frame W) (i : Fin 3) : fr.e i ∈ intermediateFieldAlgebraicClosure W :=
  IntermediateField.subset_adjoin _ _ ((mem_rootSet).2
    ⟨Cubic.ne_zero_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial]), fr.root i⟩)

def Frame.lamDivMem (fr : Frame W) : intermediateFieldAlgebraicClosure W :=
  ⟨fr.lam, div_mem (sub_mem (fr.univMembership_2 2) (fr.univMembership_2 0)) (sub_mem (fr.univMembership_2 1) (fr.univMembership_2 0))⟩

def intermediateFieldInProof_16 {E : Type*} [Field E] [CharZero E] (x : E) : IntermediateField ℚ E := IntermediateField.adjoin ℚ {x}

def KInProof (fr : Frame W) (T : Pt W) : IntermediateField ℚ (AlgebraicClosure K) :=
  IntermediateField.normalClosure ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K (AlgebraicClosure K)) ∪ Set.range fr.e ∪
    {fr.s, fr.frameInProof_44.s, fr.frameInProof_45.s, pointSubmodule (fr.mvPolynomialEqAeval T), pointSubmodule_2 (fr.mvPolynomialEqAeval T), pointSubmodule (fr.frameInProof_44.mvPolynomialEqAeval T), pointSubmodule_2 (fr.frameInProof_44.mvPolynomialEqAeval T),
      pointSubmodule (fr.frameInProof_45.mvPolynomialEqAeval T), pointSubmodule_2 (fr.frameInProof_45.mvPolynomialEqAeval T)})) (AlgebraicClosure K)

end Frames

section primeAlgebraicNumbers

def CoreCondition {E : Type*} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (x y : E) : Prop :=
  Core.numberFieldHeightOneSpectrum w 2 = 1 ∧ Core.numberFieldHeightOneSpectrum w x = 1 ∧ Core.numberFieldHeightOneSpectrum w (1 - x) = 1 ∧ Core.numberFieldHeightOneSpectrum w (y - x) < 1

variable {F L : Type*} [Field F] [Field L] [CharZero F] [CharZero L]

def LtImpl (ι τ : F →+* L) : IntermediateField ℚ L := ι.toRatAlgHom.fieldRange ⊔ τ.toRatAlgHom.fieldRange

def LtImpl.left (ι τ : F →+* L) : F →+* LtImpl ι τ :=
  ι.codRestrict (LtImpl ι τ) (fun a => (le_sup_left : ι.toRatAlgHom.fieldRange ≤ LtImpl ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

def LtImpl.right (ι τ : F →+* L) : F →+* LtImpl ι τ :=
  τ.codRestrict (LtImpl ι τ) (fun a => (le_sup_right : τ.toRatAlgHom.fieldRange ≤ LtImpl ι τ) ((AlgHom.mem_fieldRange).2 ⟨a, rfl⟩))

end primeAlgebraicNumbers

section IteratedDerivatives

def UltrafilterTendstoTendstoCharZero {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) (T : Pt W) : Prop :=
  0 < N ∧ addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, overSpec W σ T ∈ AddSubgroup.zmultiples T

def NumberFieldWeierstrassCurveCondition_109 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic], Nonempty (Frame W)

def NumberFieldWeierstrassCurveCondition_49 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    UltrafilterTendstoTendstoCharZero W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ i : ℕ,
      (MvPolynomialIsHomogeneousCondition_2 fr.lam (fr.addSubgroupLam N T n)).coeff i ∈ intermediateFieldAlgebraicClosure W

def NumberFieldWeierstrassCurveCondition_25 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    UltrafilterTendstoTendstoCharZero W N T → ∀ fr : Frame W,
      logFinrank_8 (intermediateFieldAlgebraicClosure W) fr.lamDivMem ≤
        Real.log (2 * N) + 24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * fr.H + 20 * Real.log (2 * N))

def hcoordEach : Prop := NumberFieldWeierstrassCurveCondition_49 ∧ NumberFieldWeierstrassCurveCondition_25

def NumberFieldLamCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (lam : F) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (ι : F →+* L),
    (∀ p : ℕ, p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (intermediateFieldInProof_16 lam) →
      (∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
          (v.valuation F lam ≠ 1 ∨ v.valuation F (1 - lam) ≠ 1) ∧
          Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal)) ∨
      (∃ τ : F →+* L, τ lam ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 (LtImpl ι τ)),
          (p : 𝓞 (LtImpl ι τ)) ∈ w.asIdeal ∧ CoreCondition w (LtImpl.left ι τ lam) (LtImpl.right ι τ lam) ∧
          ∀ a : F, Core.numberFieldHeightOneSpectrum w (LtImpl.left ι τ a) ≤ 1 →
            Core.numberFieldHeightOneSpectrum w (LtImpl.right ι τ a - LtImpl.left ι τ a) < 1)) ∧
    Real.log |(discr (intermediateFieldInProof_16 lam) : ℝ)| ≤
      (Module.finrank ℚ (intermediateFieldInProof_16 lam) : ℝ) ^ 2 *
        ∑ p ∈ (discr (intermediateFieldInProof_16 lam)).natAbs.primeFactors, Real.log p

def NumberFieldWeierstrassCurveCondition_40 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    UltrafilterTendstoTendstoCharZero W N T → ∀ (fr : Frame W) (subalgebraInProof_15 : ℕ), 1024 ≤ subalgebraInProof_15 →
      affineHeightImpl fr.lam ≤ (Core.coreInProof_2 subalgebraInProof_15 : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.coreInProof_2 subalgebraInProof_15 : ℝ) ^ 9 ∨
        logNumberField_2 (intermediateFieldInProof_16 fr.lamDivMem) ≤ (Module.finrank ℚ (intermediateFieldAlgebraicClosure W) : ℝ) *
          (2 * (Core.coreInProof_2 subalgebraInProof_15 : ℝ) + Real.log (6 * N) +
            (Module.finrank ℚ (intermediateFieldAlgebraicClosure W) : ℝ) * logFinrank_8 (intermediateFieldAlgebraicClosure W) fr.lamDivMem +
            (Module.finrank ℚ (intermediateFieldAlgebraicClosure W) : ℝ) ^ 3 *
              ((10 * fr.H + 50 * Real.log (6 * N)) / subalgebraInProof_15 + (Core.coreInProof_2 subalgebraInProof_15 : ℝ)))

def hscalarImpl : Prop := NumberFieldWeierstrassCurveCondition_109 → NumberFieldWeierstrassCurveCondition_25 → NumberFieldWeierstrassCurveCondition_40 → NumberFieldWeierstrassCurveCondition_28

def FrameCondition_2 : Prop := NumberFieldWeierstrassCurveCondition_28 → NumberFieldWeierstrassCurveCondition_29

end IteratedDerivatives

end

end IsogenyEstimates.F

