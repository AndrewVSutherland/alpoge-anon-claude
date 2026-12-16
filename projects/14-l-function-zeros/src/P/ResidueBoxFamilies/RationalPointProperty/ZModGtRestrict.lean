module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.GaloisReductionEstimates.UniformModularVariables.ZModGtRestrict
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.AddMonoidAlgebraCondition
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.ResidueConePoints.PrimewiseSpans.DistLeLog
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace FamilyOperations

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

private theorem valueNonneg_337 (τ h : ℝ) : 0 ≤ toFunToLex τ h := Real.sqrt_nonneg _

private theorem unfoldSqrtLeSqrtLe_7 {τ h h' : ℝ} (hτ : 0 ≤ τ) (hh : h ≤ h') : toFunToLex τ h ≤ toFunToLex τ h' := by
  unfold toFunToLex
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hh hτ]

theorem hXValueNonneg {y : FamImpl w Γ} {S Λ Λ' e e' : ℝ} (h : distLeAdd y S Λ e) (hΛ : Λ ≤ Λ') (he : e ≤ e') :
    distLeAdd y S Λ' e' := by
  intro X X' hX hX' τ h0 h1 hτ
  have := h X X' hX hX' τ h0 h1 hτ
  have hk := valueNonneg_337 τ S
  nlinarith [mul_le_mul_of_nonneg_right hΛ hk]

theorem comapSubmodule_4 {f : Γ' → Γ} (hf : SubmoduleCondition_3 f) {y : FamImpl w Γ} {S Λ e : ℝ} (h : distLeAdd y S Λ e) :
    distLeAdd (comapSubmodule f hf y) S Λ e := by
  intro X X' hX hX' τ h0 h1 hτ
  refine h _ _ (comapGt hf X hX) (comapGt hf X' hX') τ h0 h1 ?_
  refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o ho => ?_) hτ
  intro hc
  exact ho (by rw [hc])

theorem hXDist_2 {y y' : FamImpl w Γ} {S Λ Λ' e e' : ℝ} (h : distLeAdd y S Λ e) (h' : distLeAdd y' S Λ' e') :
    distLeAdd (add y y') S (Λ + Λ') (e + e') := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  have b := h' X X' hX hX' τ h0 h1 hτ
  show dist (y.Y X ⊞₂ y'.Y X) (y.Y X' ⊞₂ y'.Y X') ≤ _
  refine (RadialMetricAction.distBound _ _ _ _).trans ?_
  linarith

theorem smulInProof (c : ℝ≥0) {y : FamImpl w Γ} {S Λ e : ℝ} (h : distLeAdd y S Λ e) :
    distLeAdd (y.smul c) S (c * Λ) (c * e) := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  show dist (c • y.Y X) (c • y.Y X') ≤ _
  rw [RadialMetricAction.distIdentity]
  have hc : (0 : ℝ) ≤ c := c.2
  nlinarith [mul_le_mul_of_nonneg_left a hc]

theorem hXDist (ρ : ℝ≥0) (φ : Γ → Θ) {y : FamImpl w Γ} {S Λ e : ℝ} (hS : Real.log (Fintype.card Θ) ≤ S)
    (h : distLeAdd y S Λ e) : distLeAdd (distDistBound ρ φ y) S (Λ + 2 * ρ) e := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  show dist (y.Y X ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o))
    (y.Y X' ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X' o)) ≤ _
  have hp : (eventProbability fun o => φ (X o) ≠ φ (X' o)) ≤ τ := by
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o ho => ?_) hτ
    intro hc
    exact ho (by rw [hc])
  have hN : ∀ Z : MixedSampleSpace → Θ, (Set.range Z).ncard ≤ Fintype.card Θ := fun Z => by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  have b : dist (entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)) (entropyFiltration w.A.toGaussianGeometry fun o => φ (X' o)) ≤
      2 * toFunToLex τ (Real.log (Fintype.card Θ)) := distLeLog_2 w.A.toGaussianGeometry (Loc.comp hX.1 φ) (Loc.comp hX'.1 φ) (hN _) (hN _) h0 h1 hp
  have hk := unfoldSqrtLeSqrtLe_7 (h := Real.log (Fintype.card Θ)) h0 hS
  refine (RadialMetricAction.distBound _ _ _ _).trans ?_
  rw [RadialMetricAction.distIdentity]
  have hρ : (0 : ℝ) ≤ ρ := ρ.2
  have c := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left hk (by norm_num))) hρ
  nlinarith

theorem univCard_4 (θ : ℝ≥0) {y : FamImpl w Γ} {S Λ e : ℝ} (h : distLeAdd y S Λ e) : distLeAdd (univCard θ y) S Λ e := by
  intro X X' hX hX' τ h0 h1 hτ
  exact (distBound_25 ((y.fix X hX).impMono hX.1) ((y.fix X' hX').impMono hX'.1) θ).trans
    (h X X' hX hX' τ h0 h1 hτ)

private theorem submoduleMatrix_191 {Γ₁ Γ₂ : Type} {Z₁ : MixedSampleSpace → Γ₁} {Z₂ : MixedSampleSpace → Γ₂} {u : w.A.M.F}
    (h : IsFixedByStabilizer (pairVariables Z₁ Z₂) u) : IsFixedByStabilizer (pairVariables Z₂ Z₁) u :=
  h.mono fun o o' he => by
    simp only [pairVariables, Prod.mk.injEq] at he ⊢
    exact ⟨he.2, he.1⟩

theorem pushInProof_5 [Nonempty Φ] {y : FamImpl w (Γ × Φ)} {S Λ e : ℝ} (h : distLeAdd y S Λ e) : distLeAdd (push y) S Λ e := by
  intro X X' hX hX' τ inlInProof_57 hτ1 hpr
  obtain ⟨U, hU, hind⟩ := isRatLeSqrt Φ (hX.1.evalEqZero hX'.1)
  have hiX : Indep X U := (hind.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule U) (ExportDependsOnTheory.submoduleInjective X X')).symm
  have hIndepEqMono_35 : Indep X' U := (hind.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule U) (ExportDependsOnTheory.submoduleInjective_2 X X')).symm
  have evalInProof_31 : IsUniformLocal (pairVariables X U) := indepIff.2 ⟨hX, hU, hiX⟩
  have hIndepIffIdentity_25 : IsUniformLocal (pairVariables X' U) := indepIff.2 ⟨hX', hU, hIndepEqMono_35⟩
  show dist ((push y).Y X) ((push y).Y X') ≤ e + Λ * toFunToLex τ S
  rw [pushIdentity y X U evalInProof_31, pushIdentity y X' U hIndepIffIdentity_25]
  have hf : IsFixedByStabilizer (pairVariables U X) (y.Y (pairVariables X U)) := submoduleMatrix_191 (y.fix _ evalInProof_31)
  have hf' : IsFixedByStabilizer (pairVariables U X') (y.Y (pairVariables X' U)) := submoduleMatrix_191 (y.fix _ hIndepIffIdentity_25)
  rw [← ShareDistSmulTheory.eqvEq (W := w.A.toGaussianGeometry) hind (ExportDependsOnTheory.submoduleInjective X X') hf,
    ← ShareDistSmulTheory.eqvEq (W := w.A.toGaussianGeometry) hind (ExportDependsOnTheory.submoduleInjective_2 X X') hf']
  refine (ShareDistSmulTheory.distBound_12 _ _ _).trans (h _ _ evalInProof_31 hIndepIffIdentity_25 τ inlInProof_57 hτ1 ?_)
  refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o ho => ?_) hpr
  intro hx
  apply ho
  simp only [pairVariables, hx]

private theorem distBound_309 {u u' : w.A.M.F} (t : ℝ≥0) (R : ℕ) :
    dist (BinaryForms.roundedTruncation R (t • u)) (BinaryForms.roundedTruncation R (t • u')) ≤ t * dist u u' + 2 := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have r1 : dist ((t • u).truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R (t • u)) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos ((t • u).truncate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have r2 : dist ((t • u').truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R (t • u')) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos ((t • u').truncate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c := (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul (t • u) (t • u')
  simp only [NNReal.coe_one, one_mul] at c
  rw [ArithmeticProofFramework.RadialMetricAction.distIdentity] at c
  have h4 := dist_triangle4 (BinaryForms.roundedTruncation R (t • u)) ((t • u).truncate (R : ℝ≥0)) ((t • u').truncate (R : ℝ≥0))
    (BinaryForms.roundedTruncation R (t • u'))
  linarith [dist_comm (BinaryForms.roundedTruncation R (t • u)) ((t • u).truncate (R : ℝ≥0))]

theorem hXSub {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) {z : Fin k → FamImpl w Γ} {S Λ e : ℝ} (h : ∀ v, distLeAdd (z v) S Λ e) :
    distLeAdd (aevalEqAlgebraMap hν pt t R z) S Λ (e + 2 / t) := by
  intro X X' hX hX' τ inlInProof_57 hτ1 hpr
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  have hq0Impl : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := hptImpl.1
    rw [e1, e2] at hg
    norm_num at hg
  set E := e + Λ * toFunToLex τ S with hE
  have hip : ∀ v, dist (BinaryForms.roundedTruncation R (t • (z v).Y X)) (BinaryForms.roundedTruncation R (t • (z v).Y X')) ≤ t * E + 2 := by
    intro v
    have h1 := distBound_309 (u := (z v).Y X) (u' := (z v).Y X') t R
    have h2 : (t : ℝ) * dist ((z v).Y X) ((z v).Y X') ≤ t * E :=
      mul_le_mul_of_nonneg_left (h v X X' hX hX' τ inlInProof_57 hτ1 hpr) t.2
    linarith
  have hSLeUniv := ArithmeticProofFramework.BinaryForms.distBound_11 (supportMonomialData_2 hν t R z X) (supportMonomialData_2 hν t R z X') rfl _ hq0Impl
  have hsum : ∑ v, dist ((supportMonomialData_2 hν t R z X).z v) ((supportMonomialData_2 hν t R z X').z v) ≤ k * (t * E + 2) := by
    refine (Finset.sum_le_sum fun v _ => hip v).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  show dist (relationsInProof hν pt t R z X) (relationsInProof hν pt t R z X') ≤ e + 2 / t + Λ * toFunToLex τ S
  unfold relationsInProof
  rw [ArithmeticProofFramework.RadialMetricAction.distIdentity]
  have hc := L2Filtration.distBound_2 hm ((supportMonomialData_2 hν t R z X).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
    ((supportMonomialData_2 hν t R z X').saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ)))
  have zeroLeCardDistinct : (0 : ℝ) ≤ (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) := NNReal.coe_nonneg _
  calc ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) * dist ((supportMonomialData_2 hν t R z X).saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment
        ((supportMonomialData_2 hν t R z X').saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment
      ≤ ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) * (k * (t * E + 2)) :=
        mul_le_mul_of_nonneg_left (hc.trans (hSLeUniv.trans hsum)) zeroLeCardDistinct
    _ = e + 2 / t + Λ * toFunToLex τ S := by
        rw [hE]
        push_cast
        field_simp
        ring

end One

section ZModCarrier

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem restrictInProof_70 (ρ : ℝ≥0) (y : FamImpl w (∀ α, ZMod (q α))) {S : ℝ}
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) : distLeAdd (restrictImpl ρ q' y) S (2 * ρ) 0 := by
  intro X X' hX hX' τ inlInProof_57 hτ1 hpr
  obtain ⟨A₁, hA, hind⟩ := isRatLeSqrt (∀ α, ZMod (q α)) (hX.1.evalEqZero hX'.1)
  let c : (∀ α, ZMod (q' α)) → ∀ α, ZMod (q α) := fun x α => ((x α).val : ZMod (q α))
  let B : MixedSampleSpace → ∀ α, ZMod (q α) := fun o => A₁ o + c (X o)
  have hB : IsUniformLocal B ∧ Indep B (pairVariables X X') :=
    Indep.mvPolynomialDvdAeval hA hind fun p => Equiv.addRight (c p.1)
  let A₂ : MixedSampleSpace → ∀ α, ZMod (q α) := fun o => B o - c (X' o)
  have hA₂ : IsUniformLocal A₂ ∧ Indep A₂ (pairVariables X X') :=
    Indep.mvPolynomialDvdAeval hB.1 hB.2 fun p => Equiv.subRight (c p.2)
  have eqvInProof_52 : IsUniformLocal (pairVariables X A₁) :=
    indepIff.2 ⟨hX, hA, (hind.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective X X')).symm⟩
  have hHX_8 : IsUniformLocal (pairVariables X' A₂) :=
    indepIff.2 ⟨hX', hA₂.1,
      (hA₂.2.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (ExportDependsOnTheory.submoduleInjective_2 X X')).symm⟩
  show dist ((push (famZMod_5 ρ q' y)).Y X) ((push (famZMod_5 ρ q' y)).Y X') ≤ 0 + 2 * ρ * toFunToLex τ S
  rw [pushIdentity _ X A₁ eqvInProof_52, pushIdentity _ X' A₂ hHX_8]
  have hf := submoduleMatrix_191 ((famZMod_5 ρ q' y).fix _ eqvInProof_52)
  have hf' := submoduleMatrix_191 ((famZMod_5 ρ q' y).fix _ hHX_8)
  rw [← ShareDistSmulTheory.eqvEq (W := w.A.toGaussianGeometry) hind (ExportDependsOnTheory.submoduleInjective X X') hf,
    ← ShareDistSmulTheory.eqvEq (W := w.A.toGaussianGeometry) hA₂.2 (ExportDependsOnTheory.submoduleInjective_2 X X') hf']
  refine (ShareDistSmulTheory.distBound_12 _ _ _).trans ?_
  have hyeq : (fun o => zMod_2 (A₂ o) (X' o)) = fun o => zMod_2 (A₁ o) (X o) := by
    funext o α
    simp only [zMod_2, A₂, B, c, Pi.add_apply, Pi.sub_apply, sub_add_cancel]
  show dist (y.Y (fun o => zMod_2 (A₁ o) (X o)) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => A₁ o)
      (y.Y (fun o => zMod_2 (A₂ o) (X' o)) ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => A₂ o) ≤ _
  rw [hyeq]
  refine (RadialMetricAction.distBound _ _ _ _).trans ?_
  rw [dist_self, zero_add, RadialMetricAction.distIdentity]
  have hcard : (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
    simp [Fintype.card_pi, ZMod.card]
  have hrange : ∀ Z : MixedSampleSpace → ∀ α, ZMod (q α), (Set.range Z).ncard ≤ Fintype.card (∀ α, ZMod (q α)) := by
    intro Z
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have hZModIdentity_18 : (eventProbability fun o => A₁ o ≠ A₂ o) ≤ τ := by
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o ho => ?_) hpr
    intro hx
    apply ho
    simp only [A₂, B, hx, add_sub_cancel_right]
  have hF := ZeroFreeHalfPlane.distLeLog_2 w.A.toGaussianGeometry hA.1 hA₂.1.1 (hrange A₁) (hrange A₂) inlInProof_57 hτ1 hZModIdentity_18
  rw [hcard] at hF
  have hk := unfoldSqrtLeSqrtLe_7 (h := Real.log (∏ α, (q α : ℝ))) inlInProof_57 hS
  have hρ : (0 : ℝ) ≤ ρ := ρ.2
  calc (ρ : ℝ) * dist (entropyFiltration w.A.toGaussianGeometry fun o => A₁ o) (entropyFiltration w.A.toGaussianGeometry fun o => A₂ o)
      ≤ ρ * (2 * toFunToLex τ (Real.log (∏ α, (q α : ℝ)))) := mul_le_mul_of_nonneg_left hF hρ
    _ ≤ ρ * (2 * toFunToLex τ S) := by gcongr
    _ = 0 + 2 * ρ * toFunToLex τ S := by ring

theorem zModGtRestrict_2 (ρ : ℝ≥0) (y : FamImpl w (∀ α, ZMod (q α))) {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) (hS' : Real.log (∏ α, (q' α : ℝ)) ≤ S)
    (hq : ∑ α, (q'' α : ℝ) / q' α ≤ 1) :
    Le (fun (a : ∀ α, ZMod (q' α)) (d : ∀ α, ZMod (q'' α)) => zMod_2 a d) (restrictImpl ρ q' y)
      (FamImpl.productSubmodules fun α => (FamImpl.filterLocal ρ : FamImpl w (ZMod (q'' α))))
      (2 * ρ * toFunToLex (∑ α, (q'' α : ℝ) / q' α) S) :=
  HCValAddOfLtTheory.zModGtRestrict ρ y hS

end ZModCarrier

end FamilyOperations

end ArtinLSeries
