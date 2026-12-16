import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.Cases
noncomputable section
namespace Arithmetic.EffectiveFormImpl
open scoped Classical

namespace ISupNonnegIdTheory
variable {P : Type} [CardNatAbsCondition P] {V : P → Type}

theorem mulDivMulRight {f g : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (h : ProjectiveVarietiesCondition V f) (e : ∀ π τ, g π τ = f π τ) : ProjectiveVarietiesCondition V g := by
  have : g = f := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem xEqInr {α β : Type} (x : α ⊕ β) (h : ¬∃ a, x = .inl a) : ∃ b, x = .inr b := by
  cases x with
  | inl a => exact absurd ⟨a, rfl⟩ h
  | inr b => exact ⟨b, rfl⟩

theorem singleIdentityEvalIdentity {f a b : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (h₁ : PowBoundAddBoundLamSqLeData V a) (h₂ : PowBoundAddBoundLamSqLeData V b) (hb : ∀ π τ, b π τ ≠ 0)
    (e : ∀ π τ, f π τ = a π τ / b π τ) : ProjectiveVarietiesCondition V f := by
  obtain ⟨I, S, hS, singleIdentity⟩ := h₁
  obtain ⟨J, T, hT, evalIdentity⟩ := h₂
  refine ⟨I, J, S, T, hS, hT, fun π τ => ⟨fun h0 => hb π τ ?_, by rw [e, singleIdentity, evalIdentity]⟩⟩
  rw [evalIdentity, h0]
  simp

theorem existsValuePos {f : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (h : ProjectiveVarietiesCondition V f) : ∃ a b : ∀ π, IsCompactContDiffCondition (V π) → ℝ, PowBoundAddBoundLamSqLeData V a ∧ PowBoundAddBoundLamSqLeData V b ∧
    (∀ π τ, 0 < b π τ) ∧ ∀ π τ, f π τ = a π τ / b π τ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := h
  refine ⟨fun π τ => ⨆ i, τ.v (S π τ i), fun π τ => ⨆ j, τ.v (T π τ j), ⟨I, S, hS, fun _ _ => rfl⟩,
    ⟨J, T, hT, fun _ _ => rfl⟩, fun π τ => ?_, fun π τ => (e π τ).2⟩
  have := hT.1.1 π
  exact valuePos_50 τ.v _ (e π τ).1

theorem valueNonneg_137 {f : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (h : ProjectiveVarietiesCondition V f) (π) (τ) : 0 ≤ f π τ := by
  obtain ⟨a, b, h₁, -, hb, e⟩ := existsValuePos h
  rw [e]
  exact div_nonneg (h₁.valueNonneg_3 π τ) (hb π τ).le

theorem pullNeGt (ha : PullAlgLamProjData) {P' : Type} [CardNatAbsCondition P'] {ρ : P' → P} {f : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (h : ProjectiveVarietiesCondition V f)
    (t : lamInProof ρ) : ProjectiveVarietiesCondition (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := existsValuePos h
  exact singleIdentityEvalIdentity (PowBoundAddBoundLamSqLeData.pull ha h₁ t) (PowBoundAddBoundLamSqLeData.pull ha h₂ t) (fun π τ => (hb _ τ).ne') fun π τ => e _ τ

theorem mulGt_27 (ha : PullAlgLamProjData) {f g : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (hf : ProjectiveVarietiesCondition V f) (hg : ProjectiveVarietiesCondition V g) :
    ProjectiveVarietiesCondition V fun π τ => f π τ * g π τ := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := existsValuePos hf
  obtain ⟨c, d, h₃, h₄, hd, e'⟩ := existsValuePos hg
  refine singleIdentityEvalIdentity (PowBoundAddBoundLamSqLeData.mul ha h₁ h₃) (PowBoundAddBoundLamSqLeData.mul ha h₂ h₄) (fun π τ => (mul_pos (hb π τ) (hd π τ)).ne') fun π τ => ?_
  rw [e, e', div_mul_div_comm]

theorem maxGt_6 (ha : PullAlgLamProjData) {f : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (hf : ProjectiveVarietiesCondition V f) : ProjectiveVarietiesCondition V fun π τ => (f π τ)⁻¹ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := hf
  have hA : PowBoundAddBoundLamSqLeData V fun π τ => ⨆ i, τ.v (S π τ i) := ⟨I, S, hS, fun _ _ => rfl⟩
  have hB : PowBoundAddBoundLamSqLeData V fun π τ => ⨆ j, τ.v (T π τ j) := ⟨J, T, hT, fun _ _ => rfl⟩
  refine singleIdentityEvalIdentity (PowBoundAddBoundLamSqLeData.mul ha hB (PowBoundAddBoundLamSqLeData.vanishingIdealIff ha (ha.ite hS ha.zero ha.one)))
    (PowBoundAddBoundLamSqLeData.max ha hA (PowBoundAddBoundLamSqLeData.vanishingIdealIff ha (ha.ite hS ha.one ha.zero))) (fun π τ => ?_) fun π τ => ?_
  · have := hS.1.1 π
    by_cases h0 : S π τ = 0
    · rw [if_pos h0, τ.v.map_one]
      exact (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
    · rw [if_neg h0, τ.v.map_zero]
      exact (lt_of_lt_of_le (valuePos_50 τ.v _ h0) (le_max_left _ _)).ne'
  · have := hS.1.1 π
    have := hT.1.1 π
    rw [(e π τ).2]
    by_cases h0 : S π τ = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0, τ.v.map_one, τ.v.map_zero, mul_one,
        max_eq_left (Real.iSup_nonneg fun _ => τ.v.nonneg _), inv_div]

theorem maxGt_5 (ha : PullAlgLamProjData) {f g : ∀ π, IsCompactContDiffCondition (V π) → ℝ} (hf : ProjectiveVarietiesCondition V f) (hg : ProjectiveVarietiesCondition V g) :
    ProjectiveVarietiesCondition V fun π τ => max (f π τ) (g π τ) := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := existsValuePos hf
  obtain ⟨c, d, h₃, h₄, hd, e'⟩ := existsValuePos hg
  refine singleIdentityEvalIdentity (PowBoundAddBoundLamSqLeData.max ha (PowBoundAddBoundLamSqLeData.mul ha h₁ h₄) (PowBoundAddBoundLamSqLeData.mul ha h₃ h₂)) (PowBoundAddBoundLamSqLeData.mul ha h₂ h₄)
    (fun π τ => (mul_pos (hb π τ) (hd π τ)).ne') fun π τ => ?_
  rw [e, e', ← max_div_div_right (mul_pos (hb π τ) (hd π τ)).le, mul_div_mul_right _ _ (hd π τ).ne',
    mul_comm (b π τ) (d π τ), mul_div_mul_right _ _ (hb π τ).ne']

theorem sumProd_2 (ha : PullAlgLamProjData) {I : P → Type} {F : ∀ π, IsCompactContDiffCondition (V π) → I π → ℝ} (hI : FormsNcardCondition I)
    (hF : ProjectiveVarietiesCondition (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) (s : ∀ π, Finset (I π)) :
    ProjectiveVarietiesCondition V fun π τ => ∏ i ∈ s π, F π τ i := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := existsValuePos hF
  refine singleIdentityEvalIdentity (PowBoundAddBoundLamSqLeData.inlMemInr ha (F := fun π τ i => a ⟨π, i⟩ τ) hI h₁ s)
    (PowBoundAddBoundLamSqLeData.inlMemInr ha (F := fun π τ i => b ⟨π, i⟩ τ) hI h₂ s)
    (fun π τ => (Finset.prod_pos fun i _ => hb ⟨π, i⟩ τ).ne') fun π τ => ?_
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => e ⟨π, i⟩ τ

end ISupNonnegIdTheory
end Arithmetic.EffectiveFormImpl
