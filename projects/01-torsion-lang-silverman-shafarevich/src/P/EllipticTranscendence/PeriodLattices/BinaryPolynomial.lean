import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.ArithmeticAction
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.PeriodPairIsElliptic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.P

open Filter Topology UpperHalfPlane Metric ModularForm
open scoped MatrixGroups

noncomputable section

abbrev EvalEvalCondition : Type := Germ (𝓝 (0 : ℂ)) ℂ

def idealMvPowerSeries : Subring EvalEvalCondition where
  carrier := {f | ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (g : EvalEvalCondition) = f}
  mul_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, hg.mul hh, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g + h, hg.add hh, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨-g, hg.neg, rfl⟩

def idealMvPowerSeries.const (c : ℂ) : idealMvPowerSeries := ⟨((fun _ => c : ℂ → ℂ) : EvalEvalCondition), ⟨fun _ => c, analyticAt_const, rfl⟩⟩

def ev : idealMvPowerSeries →+* ℂ := Germ.valueRingHom.comp idealMvPowerSeries.subtype

def analyticAtId : idealMvPowerSeries := ⟨((fun t => t : ℂ → ℂ) : EvalEvalCondition), ⟨fun t => t, analyticAt_id, rfl⟩⟩

theorem tendstoGtPow_2 (e : ℕ+) : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 ((0 : ℂ) ^ (e : ℕ))) :=
    (continuous_pow (e : ℕ)).tendsto 0
  rwa [zero_pow (PNat.ne_zero e)] at h

def toFunCompTendsto (e : ℕ+) : EvalEvalCondition →+* EvalEvalCondition where
  toFun f := f.compTendsto (fun t : ℂ => t ^ (e : ℕ)) (tendstoGtPow_2 e)
  map_one' := rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl

def hasDerivAtEqEta (e : ℕ+) : idealMvPowerSeries →+* idealMvPowerSeries :=
  ((toFunCompTendsto e).comp idealMvPowerSeries.subtype).codRestrict idealMvPowerSeries (by
    rintro ⟨_, g, hg, rfl⟩
    refine ⟨g ∘ fun t : ℂ => t ^ (e : ℕ), AnalyticAt.comp_of_eq hg (analyticAt_id.pow _) ?_, ?_⟩
    · simp [PNat.ne_zero e]
    · exact (Germ.coe_compTendsto g (tendstoGtPow_2 e)).symm)

def instMulIdentityCard (f : idealMvPowerSeries) : ℂ → ℂ := Quotient.out (f : EvalEvalCondition)

theorem fIdentity_10 (f : idealMvPowerSeries) : ((instMulIdentityCard f : ℂ → ℂ) : EvalEvalCondition) = f := Quotient.out_eq _

theorem analyticAtIdentity_2 (f : idealMvPowerSeries) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ instMulIdentityCard f =ᶠ[𝓝 0] g := by
  obtain ⟨g, hg, hgf⟩ := f.2
  refine ⟨g, hg, Germ.coe_eq.mp ?_⟩
  rw [fIdentity_10, hgf]

def aevalIdentity_57 (F : Polynomial idealMvPowerSeries) (s : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (F.natDegree + 1), Polynomial.C (instMulIdentityCard (F.coeff j) s) * Polynomial.X ^ j

theorem constEqC (c : ℂ) : ev (idealMvPowerSeries.const c) = c := rfl

theorem valueEqZero_429 : ev analyticAtId = 0 := rfl

theorem pNatNeZeroEq (e : ℕ+) (f : idealMvPowerSeries) : ev (hasDerivAtEqEta e f) = ev f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  show (g ∘ fun t : ℂ => t ^ (e : ℕ)) 0 = g 0
  simp [PNat.ne_zero e]

theorem powIdentity_313 (e : ℕ+) : hasDerivAtEqEta e analyticAtId = analyticAtId ^ (e : ℕ) := by
  apply Subtype.ext
  show ((((fun t : ℂ => t) ∘ fun t : ℂ => t ^ (e : ℕ)) : ℂ → ℂ) : EvalEvalCondition) =
    ((fun t : ℂ => t : ℂ → ℂ) : EvalEvalCondition) ^ (e : ℕ)
  rw [← Germ.coe_pow]
  rfl

theorem arithmeticActionEqEval {n : ℕ} (z : Fin n → ℂ) : arithmeticActionImpl (fun _ => 1) z = z := by
  funext k
  simp [arithmeticActionImpl, algebraMapInProof_7]

theorem valueNeZero_189 : analyticAtId ≠ 0 := by
  intro h
  have h1 : ((fun t : ℂ => t : ℂ → ℂ) : EvalEvalCondition) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : EvalEvalCondition) :=
    congrArg Subtype.val h
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h1)
  obtain ⟨t, ht, ht'⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ht' (Set.mem_singleton_iff.mpr ht)

def haveILimUnder : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (fun τ => discriminant τ / E₄ τ ^ 3)

def LamAlgebraicNumbersCondition : Prop :=
  (DifferentiableOn ℂ upperHalfPlaneOfComplex HsInProof ∧
      DifferentiableOn ℂ (fun z => discriminant (UpperHalfPlane.ofComplex z)) HsInProof) ∧
    (∀ (γ : SL(2, ℤ)) (τ : ℍ), discriminantInProof (γ • τ) = discriminantInProof τ ∧
      discriminant (γ • τ) =
        (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
          ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ) ∧
    (∀ y0Impl : ℝ, 0 < y0Impl → ∃ C : ℝ, ∀ τ : ℍ, y0Impl ≤ τ.im →
      ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im)) ∧
    AnalyticAt ℂ haveILimUnder 0 ∧ haveILimUnder 0 = 0 ∧
    ∃ ContainsSpecialLinearPtsCondition C : ℝ, ∀ z : ℂ, ContainsSpecialLinearPtsCondition ≤ z.im →
      upperHalfPlaneOfComplex z * haveILimUnder (eeImpl z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖upperHalfPlaneOfComplex z‖

def NumberFieldIsCMCondition : Prop := Function.Surjective discriminantInProof

def germInProof (L : PeriodPair) : ℂ := 1728 * L.g₂ ^ 3 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2)

def PeriodPairLatticeCondition_25 : Prop :=
  ∀ L L' : PeriodPair, L.g₂ = L'.g₂ → L.g₃ = L'.g₃ → L.lattice = L'.lattice

def PeriodPairLIdentityCondition : Prop :=
  (∀ L : PeriodPair, 0 < (L.ω₂ / L.ω₁).im → germInProof L = upperHalfPlaneOfComplex (L.ω₂ / L.ω₁)) ∧
    (∀ (L : PeriodPair) (l : ℂ), IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l →
      germInProof L = (IsogenyEstimates.weierstrassCurveSubmodule l).c₄ ^ 3 / (IsogenyEstimates.weierstrassCurveSubmodule l).Δ) ∧
    ∀ L L' : PeriodPair, germInProof L = germInProof L' →
      ∃ s : ℂ, s ≠ 0 ∧ (L'.lattice : Set ℂ) = (fun z => s * z) '' (L.lattice : Set ℂ)

def DiscriminantCondition_2 : Prop := ∀ τ τ' : ℍ, discriminantInProof τ = discriminantInProof τ' → ∃ γ : SL(2, ℤ), τ' = γ • τ

def IdealCondition : Prop := PeriodPairLatticeCondition_25 ∧ PeriodPairLIdentityCondition ∧ DiscriminantCondition_2

def subgroupEquiv_4 : Prop :=
  (∀ (e e' : ℕ+) (f : idealMvPowerSeries), hasDerivAtEqEta e (hasDerivAtEqEta e' f) = hasDerivAtEqEta (e * e') f) ∧
    (∀ f : idealMvPowerSeries, f ≠ 0 → ∃ (k : ℕ) (u : idealMvPowerSeries), IsUnit u ∧ f = analyticAtId ^ k * u) ∧
    (∀ u : idealMvPowerSeries, IsUnit u → ∃ g : idealMvPowerSeries, (u : EvalEvalCondition) = Germ.map Complex.exp (g : EvalEvalCondition)) ∧
    IsDomain idealMvPowerSeries

def colIdentityMemValuationSubring : Prop :=
  ∀ (F : Polynomial idealMvPowerSeries) (y0Impl : ℂ), (F.map ev).rootMultiplicity y0Impl = 1 →
    ∃ y : idealMvPowerSeries, ev y = y0Impl ∧ F.IsRoot y

def PolynomialIsRootCondition : Prop :=
  ∀ (F : Polynomial idealMvPowerSeries) (y0Impl : ℂ), F.map ev ≠ 0 → (F.map ev).IsRoot y0Impl →
    ∃ (e : ℕ+) (y : idealMvPowerSeries), ev y = y0Impl ∧ (F.map (hasDerivAtEqEta e)).IsRoot y

def PolynomialMonicCondition_7 : Prop :=
  ∀ F : Polynomial idealMvPowerSeries, F.Monic →
    ∃ (e : ℕ+) (m : Multiset idealMvPowerSeries),
      F.map (hasDerivAtEqEta e) = (m.map fun a => Polynomial.X - Polynomial.C a).prod

def PolynomialMultisetCondition : Prop :=
  ∀ F : Polynomial idealMvPowerSeries, F ≠ 0 →
    ∃ (e : ℕ+) (m : Multiset idealMvPowerSeries), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ w : ℂ,
      (aevalIdentity_57 F (s ^ (e : ℕ))).IsRoot w →
        ∃ y ∈ m, w = instMulIdentityCard y s / instMulIdentityCard F.leadingCoeff (s ^ (e : ℕ))

def BinaryPolynomialImpl : Prop := PolynomialIsRootCondition ∧ PolynomialMonicCondition_7 ∧ PolynomialMultisetCondition

def GermCondition_9 : Prop :=
  ∀ h y : idealMvPowerSeries, h ≠ 0 → ev h = 0 → ev y = 0 →
    ∃ (m : ℕ+) (ψ : idealMvPowerSeries), ev ψ = 0 ∧ (fun s => instMulIdentityCard h (instMulIdentityCard ψ s)) =ᶠ[𝓝 0] instMulIdentityCard (hasDerivAtEqEta m y)

def GermCondition_7 : Prop :=
  ∀ a b : idealMvPowerSeries, b ≠ 0 → ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : idealMvPowerSeries),
    (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ ContainsSpecialLinearPtsCondition : ℝ, ∀ u : ℂ, ContainsSpecialLinearPtsCondition ≤ u.im →
      instMulIdentityCard a (eeImpl u ^ ((e * m : ℕ+) : ℕ)) / instMulIdentityCard b (eeImpl u ^ ((e * m : ℕ+) : ℕ)) =
        upperHalfPlaneOfComplex ((e' : ℂ) * u + instMulIdentityCard φ (eeImpl u))

def subIff : Prop := GermCondition_9 ∧ GermCondition_7

def NumberFieldCondition_12 : Prop :=
  ∀ (n : ℕ) (V : MvPolynomialPolynomialConstBallData n) (i : Fin n), i ∈ V.S → ∀ z0 ∈ HsInProof,
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ 𝓑 : Set (cardCharZero n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ HsInProof) → ballInProof z ∈ V.V → 0 < ‖z i - z0‖ → ‖z i - z0‖ < ρ →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ), γ i = 1 ∧ z = arithmeticActionImpl γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ HsInProof, β.β u i = w

def NumberFieldIndepConditionCondition_2 : Prop :=
  ∀ (n : ℕ) (V : MvPolynomialPolynomialConstBallData n) (i : Fin n), i ∈ V.S →
    ∃ Y : ℝ, ∃ 𝓑 : Set (cardCharZero n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V ∧ 0 < β.e i) ∧
      (∀ z : Fin n → ℂ, (∀ k, z k ∈ HsInProof) → ballInProof z ∈ V.V → Y < (z i).im →
        ∃ β ∈ 𝓑, ∃ u ∈ R, ∃ γ : Fin n → SL(2, ℤ),
          γ i ∈ Subgroup.zpowers ModularGroup.T ∧ z = arithmeticActionImpl γ (β.β u)) ∧
      ∀ β ∈ 𝓑, ∀ w : ℂ, Y < w.im → ∃ u ∈ HsInProof, β.β u i = w

def ModelSpecCondition : Prop := NumberFieldCondition_12 ∧ NumberFieldIndepConditionCondition_2

def ModelSpecCondition_2 : Prop :=
  ∀ (n : ℕ) (V : MvPolynomialPolynomialConstBallData n), V.S.Nonempty →
    ∃ 𝓑 : Set (cardCharZero n), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Over β V) ∧
      ∃ valueEqZero_27 : Set (Fin n → ℂ), valueEqZero_27.Finite ∧ V.V ⊆ valueEqZero_27 ∪ ⋃ β ∈ 𝓑, ballInProof '' (β.β '' R)

def SubgroupEquivBinaryPolynomial : Prop := subgroupEquiv_4 ∧ colIdentityMemValuationSubring ∧ BinaryPolynomialImpl ∧ subIff ∧ ModelSpecCondition ∧ ModelSpecCondition_2

def IdealConditionCondition_10 : Prop := LamAlgebraicNumbersCondition → NumberFieldIsCMCondition → IdealCondition → SubgroupEquivBinaryPolynomial

end

end JInvariantUnlikelyIntersections.P
