import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.TaylorExpansion
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine
import P.EllipticTranscendence.IsogenyEstimates.AddValuationWithTop
import P.EllipticTranscendence.IsogenyEstimates.Frame
import P.EllipticTranscendence.IsogenyEstimates.Subfield

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.F

open NumberField IsDedekindDomain Polynomial WeierstrassCurve.Affine

noncomputable section

theorem elimGtEqSubmodule {submoduleInProof : Type} [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof)
    (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) : G.coreInProof_40 (elimGt l C) = V.submoduleInProof_283 l C := by
  funext i
  fin_cases i <;> rfl

def NumberFieldWeierstrassCurveCondition_41 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K),
    Module.finrank ℚ (intermediateFieldAlgebraicClosure W) ≤ 6 * Module.finrank ℚ K

def NumberFieldWeierstrassCurveCondition_91 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    UltrafilterTendstoTendstoCharZero W N T → ∀ (fr : Frame W) (n : ℕ), n ∣ N → ∀ g : Polynomial (AlgebraicClosure K),
      (∀ i, g.coeff i ∈ intermediateFieldAlgebraicClosure W) → (∑ᶠ S ∈ toAffinePoint_12 fr.lam (fr.addSubgroupLam N T n), g.eval (pointSubmodule S)) ∈ intermediateFieldAlgebraicClosure W

def NumberFieldLamCondition_7 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (lam : E) (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (ι : E →+* L) (p : ℕ), p.Prime → p ≠ 2 → (p : ℤ) ∣ discr (intermediateFieldInProof_16 lam) →
      (∃ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal ∧
          (Core.numberFieldHeightOneSpectrum v (ι lam) ≠ 1 ∨ Core.numberFieldHeightOneSpectrum v (1 - ι lam) ≠ 1)) ∨
      (∃ s : L ≃+* L, s (ι lam) ≠ ι lam ∧ ∃ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal ∧
          CoreCondition w (ι lam) (s (ι lam)) ∧ ∀ a : L, Core.numberFieldHeightOneSpectrum w a ≤ 1 → Core.numberFieldHeightOneSpectrum w (s a - a) < 1)

def SubmoduleCharZeroCondition_12 : Prop :=
  ∀ (submoduleInProof submoduleCharZero : Type) [Field submoduleInProof] [Field submoduleCharZero] [CharZero submoduleInProof] [CharZero submoduleCharZero] [DecidableEq submoduleInProof]
    [DecidableEq submoduleCharZero] (φ : submoduleInProof →+* submoduleCharZero) (l : submoduleInProof)
    (m : (weierstrassCurveSubmodule l).toAffine.Point →+ (weierstrassCurveSubmodule (φ l)).toAffine.Point),
    (∀ (x y : submoduleInProof) (h : (weierstrassCurveSubmodule l).toAffine.Nonsingular x y),
        ∃ h' : (weierstrassCurveSubmodule (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C],
      valuationIdentity (φ l) (C.map m) = valuationIdentity l C ∧ (∀ i, elimGt (φ l) (C.map m) i = φ (elimGt l C i)) ∧
        MvPolynomialIsHomogeneousCondition_2 (φ l) (C.map m) = (MvPolynomialIsHomogeneousCondition_2 l C).map φ ∧ V.gam (φ l) (C.map m) = φ (V.gam l C)

def SubmoduleCharZeroCondition_24 : Prop :=
  ∀ (submoduleInProof submoduleCharZero : Type) [Field submoduleInProof] [Field submoduleCharZero] [CharZero submoduleInProof] [CharZero submoduleCharZero] [DecidableEq submoduleInProof]
    [DecidableEq submoduleCharZero] (φ : submoduleInProof →+* submoduleCharZero) (l : submoduleInProof)
    (m : (weierstrassCurveSubmodule l).toAffine.Point →+ (weierstrassCurveSubmodule (φ l)).toAffine.Point),
    (∀ (x y : submoduleInProof) (h : (weierstrassCurveSubmodule l).toAffine.Nonsingular x y),
        ∃ h' : (weierstrassCurveSubmodule (φ l)).toAffine.Nonsingular (φ x) (φ y), m (.some x y h) = .some (φ x) (φ y) h') →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C],
      (valuationIdentity (φ l) (C.map m) = valuationIdentity l C ∧ (∀ i, elimGt (φ l) (C.map m) i = φ (elimGt l C i)) ∧
        MvPolynomialIsHomogeneousCondition_2 (φ l) (C.map m) = (MvPolynomialIsHomogeneousCondition_2 l C).map φ ∧ V.gam (φ l) (C.map m) = φ (V.gam l C)) ∧
      mvPolynomialBound_2 (φ l) (C.map m) = φ (mvPolynomialBound_2 l C) ∧ linearIndependentIff (φ l) (C.map m) = φ (linearIndependentIff l C) ∧
        spanIff (φ l) (C.map m) = φ (spanIff l C) ∧ g (φ l) (C.map m) = (g l C).map φ

open Classical in
def NumberFieldWeierstrassCurveCondition_74 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    UltrafilterTendstoTendstoCharZero W N T → ∀ fr : Frame W,
      NumberField (KInProof fr T) ∧ IsGalois ℚ (KInProof fr T) ∧ (∀ x ∈ intermediateFieldAlgebraicClosure W, x ∈ KInProof fr T) ∧
      ∀ fr' ∈ ({fr, fr.frameInProof_44, fr.frameInProof_45} : Set (Frame W)),
        ∃ (hl : fr'.lam ∈ KInProof fr T) (leRflLtPowSelf : (weierstrassCurveSubmodule (⟨fr'.lam, hl⟩ : KInProof fr T)).toAffine.Point),
          addOrderOf leRflLtPowSelf = N ∧ ((pointSubmodule leRflLtPowSelf : KInProof fr T) : AlgebraicClosure K) = pointSubmodule (fr'.mvPolynomialEqAeval T) ∧
            ((pointSubmodule_2 leRflLtPowSelf : KInProof fr T) : AlgebraicClosure K) = pointSubmodule_2 (fr'.mvPolynomialEqAeval T)

def TendstoFilterCondition_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    UltrafilterTendstoTendstoCharZero W N T → ∀ fr : Frame W, ∀ fr' ∈ ({fr, fr.frameInProof_44, fr.frameInProof_45} : Set (Frame W)),
      ∀ v : HeightOneSpectrum (𝓞 (intermediateFieldAlgebraicClosure W)), Core.numberFieldHeightOneSpectrum v (2 * (N : intermediateFieldAlgebraicClosure W)) = 1 →
        Core.numberFieldHeightOneSpectrum v fr'.lamDivMem < 1 →
        ∃ α : ℕ, α ∣ N ∧ V.gam fr'.lam (fr'.addSubgroupLam N T α) ≠ 0 ∧ ∃ hγ : V.gam fr'.lam (fr'.addSubgroupLam N T α) ∈ intermediateFieldAlgebraicClosure W,
          Core.numberFieldHeightOneSpectrum v (⟨V.gam fr'.lam (fr'.addSubgroupLam N T α), hγ⟩ : intermediateFieldAlgebraicClosure W) ≤
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-(Real.sqrt N / 2)) ∧
            affineHeightImpl (V.gam fr'.lam (fr'.addSubgroupLam N T α)) ≤ 2 * affineHeightImpl fr'.lam + 20 * Real.log (2 * N)

def TendstoFilterCondition_4 : Prop :=
  TendstoFilterCondition_3 → G.NumberFieldFinitePlaceCondition_33 → G.DivisorsCardCondition_3 → G.NumberFieldLogFinrankCondition_3 → G.NumberFieldHeightOneSpectrum_41 → G.NumberFieldHeightOneSpectrum_38 → G.NumberFieldHeightOneSpectrum_35 → G.CharZeroAffineHeightCondition → NumberFieldWeierstrassCurveCondition_25

def NumberFieldWeierstrassCurveCondition_62 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
    UltrafilterTendstoTendstoCharZero W N T → 5 ≤ N → ∀ (fr : Frame W) (subalgebraInProof_15 : ℕ), 1024 ≤ subalgebraInProof_15 →
      affineHeightImpl fr.lam ≤ (Core.coreInProof_2 subalgebraInProof_15 : ℝ) ∨ (N : ℝ) ≤ 16 * (Core.coreInProof_2 subalgebraInProof_15 : ℝ) ^ 9 ∨
        ∀ Ps : Finset ℕ,
          (∀ p ∈ Ps, p.Prime ∧ Core.coreInProof_2 subalgebraInProof_15 < p ∧ ¬ p ∣ 6 * N ∧ (p : ℤ) ∣ discr (intermediateFieldInProof_16 fr.lamDivMem) ∧
            ∀ v : HeightOneSpectrum (𝓞 (intermediateFieldAlgebraicClosure W)), (p : 𝓞 (intermediateFieldAlgebraicClosure W)) ∈ v.asIdeal →
              v.valuation (intermediateFieldAlgebraicClosure W) fr.lamDivMem = 1 ∧ v.valuation (intermediateFieldAlgebraicClosure W) (1 - fr.lamDivMem) = 1) →
          ∑ p ∈ Ps, Real.log p ≤ (Module.finrank ℚ (intermediateFieldAlgebraicClosure W) : ℝ) ^ 3 *
            ((10 * fr.H + 50 * Real.log (6 * N)) / subalgebraInProof_15 + (Core.coreInProof_2 subalgebraInProof_15 : ℝ))

def FrCondition : Prop := NumberFieldWeierstrassCurveCondition_62 → NumberFieldLamCondition → NumberFieldWeierstrassCurveCondition_74 → G.NumberFieldLogFinrankCondition_3 → G.NumberFieldHeightOneSpectrum_35 → NumberFieldWeierstrassCurveCondition_40

def NumberFieldWeierstrassCurveCondition_121 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → NumberFieldAffineHeightCondition A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ) (T : Pt W),
      UltrafilterTendstoTendstoCharZero W N T → CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) ^ k1Impl < N → ∀ fr : Frame W,
        fr.H ≤ (CutOutInWeightContainsSpecial A B (Module.finrank ℚ K) : ℝ) * (Core.coreInProof_2 (CutOutInWeightContainsSpecial A B (Module.finrank ℚ K)) : ℝ) *
          Real.log (6 * N)

def FrCondition_2 : Prop := NumberFieldWeierstrassCurveCondition_41 → G.NumberFieldFinrankCondition_97 → G.NumberFieldLogFinrankCondition_3 → NumberFieldWeierstrassCurveCondition_25 → NumberFieldWeierstrassCurveCondition_40 → NumberFieldWeierstrassCurveCondition_121

def NumberFieldAlgebraicNumbersCondition_14 : Prop := G.subfieldInProof_13 → NumberFieldWeierstrassCurveCondition_121 → NumberFieldWeierstrassCurveCondition_28

end

end IsogenyEstimates.F
