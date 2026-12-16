module

public import P.ResidueGeometry.PrimeErrorTerms.SubmoduleZModCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Box
import P.ResidueGeometry.PrimeErrorTerms.ToNNRealLeOneLine
import P.ResidueGeometry.PrimeErrorTerms.UnusedSectionVars
import P.ResidueGeometry.ScaleRegimes.HbaseHr

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}

private theorem SubIffFamCondition_3.mono {j a a' c c' : ℕ} (h : SubIffFamCondition_3 d n C₀ j a c) (ha : a' ≤ a)
    (hc : c ≤ c') : SubIffFamCondition_3 d n C₀ j a' c' := by
  filter_upwards [h, antitoneStrictBound, cLeLam 1] with s h he hl 𝒮 V hV hs
  obtain ⟨y, hy, hL⟩ := h 𝒮 V hV hs
  refine ⟨y, hy.mono le_rfl (pow_le_pow_right₀ hl hc), ?_⟩
  unfold RedAlgebraMapMapAlgebraMapOnFunData at hL ⊢
  exact hL.mono (he.2.1 ha) fun p hp E hE => (hp E hE).trans (he.2.1 ha)
private theorem SubIffFamCondition_2.mono {j a c c' : ℕ} (h : SubIffFamCondition_2 d n C₀ j a c) (hc : c ≤ c') :
    SubIffFamCondition_2 d n C₀ j a c' := by
  filter_upwards [h, cLeLam 1] with s h hl 𝒮
  obtain ⟨l, y, hy, hm⟩ := h 𝒮
  exact ⟨l, y, hy.mono le_rfl (pow_le_pow_right₀ hl hc), hm⟩
private theorem SubIffFamCondition_4.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SubIffFamCondition_4 d n C₀ C₁ j a c)
    (hc : c ≤ c') : SubIffFamCondition_4 d n C₀ C₁ j a c' := by
  filter_upwards [h, cLeLam 1] with s h hl 𝒮 z hz hzJ L hL
  obtain ⟨y, hy, hl'⟩ := h 𝒮 z hz hzJ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [pow_le_pow_right₀ hl hc]), hl'⟩
private theorem succPosLe (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, ∃ c, SubIffFamCondition_3 d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, unusedSectionVarsInProof hA h₀ a⟩
  | succ j ih =>
    intro hj a
    obtain ⟨a₅, h₅⟩ := existsUnusedSectionVars_2 hA h₀ hj a
    obtain ⟨a₄, h₄⟩ := existsUnusedSectionVars hA h₀ hj a₅
    obtain ⟨a₃, h₃⟩ := existsAevalIdentity hA h₀ hj a₄
    obtain ⟨a₂, h₂⟩ := existsStarIdentityAevalIdentity hA h₀ hj a₃
    obtain ⟨c₂, t₂⟩ := ih (by omega) a₂
    obtain ⟨c₄, t₄⟩ := ih (by omega) a₄
    obtain ⟨C₂, e₂⟩ := h₂ c₂
    obtain ⟨C₃, e₃⟩ := h₃ C₂
    obtain ⟨C₄, e₄⟩ := h₄ (max C₃ c₄)
    exact (h₅ C₄).imp fun _ e =>
      e (e₄ ((e₃ (e₂ t₂)).mono (le_max_left _ _)) (t₄.mono le_rfl (le_max_right _ _)))
private theorem monoZeroLeLe (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) :
    ∀ j ≤ n, ∀ a, ∃ c, SubIffFamCondition_4 d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, arithmeticInProof_30 hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a
    obtain ⟨b, h⟩ := fgDefMapSpanGt hA h₀ C₁ hj a
    obtain ⟨c₁, t₁⟩ := succPosLe hA h₀ (j + 1) hj b
    obtain ⟨c₂, t₂⟩ := ih (by omega) b
    exact (h (max c₁ c₂)).imp fun _ e =>
      e (t₁.mono le_rfl (le_max_left _ _)) (t₂.mono (le_max_right _ _))
private theorem zLeValuationIdentity (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) :
    ∃ c : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ j : Fin n,
    ∀ (𝒮 : FamImpl A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z → z ≤ C₁ * s.J →
      IsRatValuationIdentityCondition d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.erImpl 5)
        (s.valuationIdentity_5 * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => monoZeroLeLe hA h₀ C₁ (j + 1) j.2 5
  exact ⟨_, Filter.eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩
end ArithmeticProofFramework.ResidueGeometry
