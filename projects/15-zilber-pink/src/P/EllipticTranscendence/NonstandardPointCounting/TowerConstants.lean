import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.F

noncomputable section

open Filter Topology

abbrev filterInProof_5 : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev X (N ℓ : ℕ) : Type := (Fin N → ℂ) × (Fin ℓ → ℂ)

abbrev ArgCarrier (α : Type) : Type := ℕ → Finset α

abbrev SequenceOfBlowups_2 (N ℓ : ℕ) : Type := ArgCarrier (X N ℓ)

def eeImpl (w : ℂ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * w)

def submoduleInProof_23 (T : ℕ → ℝ) (m : ℕ) : ℝ := Real.log (T m) ^ 2

def subringInProof_3 {α : Type} (S : ArgCarrier α) (P : ℕ → α → Prop) : Prop :=
  ∀ᶠ m in filterInProof_5, ∀ x ∈ S m, P m x

def ContainsSpecialLinearImpl {α : Type} (T : ℕ → ℝ) (S : ArgCarrier α) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ m in filterInProof_5, T m ^ η ≤ ((S m).card : ℝ)

def ArgCondition_2 {α : Type} (S' S : ArgCarrier α) : Prop := ∀ m, S' m ⊆ S m

def Base {N ℓ : ℕ} (T : ℕ → ℝ) (S : SequenceOfBlowups_2 N ℓ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ subringInProof_3 S (fun m x => ‖x.1‖ ≤ T m ^ (-η))

structure IdealIndRenameBindData (ℓ : ℕ) where
  r : ℕ
  p : ℕ
  lam : ℕ → Fin r → ℂ
  c : ℕ → Fin p → ℂ
  κ : Fin p → Fin ℓ → ℚ
  algebraMapDistinct_2 : ∀ m j, c m j ≠ 0
  tendstoGtLam_3 : Tendsto lam filterInProof_5 (𝓝 0)

def IdealIndRenameBindData.isUnitIffEval {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (m : ℕ) (E : Fin ℓ → ℂ) : Fin π.p → ℂ :=
  fun j => π.c m j * eeImpl (∑ i, ((π.κ j i : ℚ) : ℂ) * E i)

abbrev IdealIndRenameBindData.W {ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (N : ℕ) : Type :=
  (Fin π.r → ℂ) × (Fin π.p → ℂ) × (Fin N → ℂ)

def IdealIndRenameBindData.arg {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (m : ℕ) (x : X N ℓ) : π.W N :=
  (π.lam m, π.isUnitIffEval m x.2, x.1)

def IntegralIdentityLogCondition {N ℓ : ℕ} (T : ℕ → ℝ) (π : IdealIndRenameBindData ℓ) (S : SequenceOfBlowups_2 N ℓ) : Prop :=
  ∀ C : ℝ, subringInProof_3 S (fun m x => ‖π.isUnitIffEval m x.2‖ ≤ T m ^ (-C))

def DepSubmoduleSubgroupEquivDepData {ℓ : ℕ} (π' π : IdealIndRenameBindData ℓ) : Prop :=
  ∃ R : (Fin π'.r → ℂ) × (Fin π'.p → ℂ) → (Fin π.r → ℂ) × (Fin π.p → ℂ),
    AnalyticAt ℂ R 0 ∧ R 0 = 0 ∧
      ∀ᶠ m in filterInProof_5, ∀ E : Fin ℓ → ℂ, (π.lam m, π.isUnitIffEval m E) = R (π'.lam m, π'.isUnitIffEval m E)

def AnalyticAtSubringCondition_2 {N ℓ : ℕ} (π : IdealIndRenameBindData ℓ) (S : SequenceOfBlowups_2 N ℓ) (Φ : π.W N → ℂ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  AnalyticAt ℂ Φ 0 ∧ ∃ γ : ℕ → ℂ, (∀ m, γ m ≠ 0) ∧
    subringInProof_3 S (fun m x => f m =ᶠ[𝓝 x] fun y => γ m * Φ (π.arg m y))

def ArgCondition_3 {N ℓ : ℕ} (T : ℕ → ℝ) (S : SequenceOfBlowups_2 N ℓ) (f : ℕ → X N ℓ → ℂ) : Prop :=
  ∃ (π : IdealIndRenameBindData ℓ) (Φ : π.W N → ℂ), IntegralIdentityLogCondition T π S ∧ AnalyticAtSubringCondition_2 π S Φ f

def matrixEqEval {N : ℕ} (j : ℕ) (t : Fin N → ℂ) : Fin N → ℂ := fun i => if (i : ℕ) < j then 0 else t i

def argInProof (N : ℕ) (j : ℕ) : Fin N → ℂ := fun i => if (i : ℕ) = j then 1 else 0

def MvPolynomialInlCarrier {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (Φ : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) : Prop :=
  Φ =ᶠ[𝓝 0] fun w => Φ (w.1, w.2.1, A.symm (matrixEqEval j (A w.2.2)))

def AnalyticAtSubringCondition {N ℓ : ℕ} (T : ℕ → ℝ) (S : SequenceOfBlowups_2 N ℓ) (s : ℕ) (π : IdealIndRenameBindData ℓ)
    (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ) : Prop :=
  s ≤ N ∧ IntegralIdentityLogCondition T π S ∧ ∀ j : Fin s,
    AnalyticAt ℂ (P j) 0 ∧ MvPolynomialInlCarrier A j (P j) ∧
      ¬ ((fun u : ℂ => P j (0, 0, u • A.symm (argInProof N j))) =ᶠ[𝓝 0] fun _ => 0) ∧
      subringInProof_3 S (fun m x => P j (π.arg m x) = 0 ∧
        fderiv ℂ (P j) (π.arg m x) (0, 0, A.symm (argInProof N j)) ≠ 0)

def TowerConstantsImpl {N ℓ : ℕ} (T : ℕ → ℝ) (S : SequenceOfBlowups_2 N ℓ) (s : ℕ) : Prop :=
  ∃ (π : IdealIndRenameBindData ℓ) (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (P : Fin s → π.W N → ℂ), AnalyticAtSubringCondition T S s π A P

def ZsImpl {N ℓ s : ℕ} (π : IdealIndRenameBindData ℓ) (P : Fin s → π.W N → ℂ) (m : ℕ) : Set (X N ℓ) :=
  {y | ∀ j, P j (π.arg m y) = 0}

def FilterSubmoduleCondition {N ℓ : ℕ} (T : ℕ → ℝ) (S : SequenceOfBlowups_2 N ℓ) : Prop :=
  ∃ κ : Fin ℓ → ℚ, κ ≠ 0 ∧ ∀ᶠ m in filterInProof_5, ∃ c : ℝ, ∀ x ∈ S m,
    |(∑ i, ((κ i : ℚ) : ℂ) * x.2 i).im - c| ≤ submoduleInProof_23 T m

theorem subsetRfl {α : Type} (S : ArgCarrier α) : ArgCondition_2 S S := fun _ => subset_rfl

theorem subringInProof_65 {α : Type} {S : ArgCarrier α} {P Q : ℕ → α → Prop} (h : subringInProof_3 S P)
    (hPQ : ∀ m x, P m x → Q m x) : subringInProof_3 S Q :=
  h.mono fun m hm x hx => hPQ m x (hm x hx)

theorem subringInProof_58 {α : Type} {S S' : ArgCarrier α} {P : ℕ → α → Prop} (h : subringInProof_3 S P) (hs : ArgCondition_2 S' S) :
    subringInProof_3 S' P :=
  h.mono fun m hm x hx => hm x (hs m hx)

theorem containsSpecialLinearGtEmpty {α : Type} (T : ℕ → ℝ) (hT : Tendsto T filterInProof_5 atTop) :
    ¬ ContainsSpecialLinearImpl T (fun _ => (∅ : Finset α)) := by
  rintro ⟨η, -, h⟩
  have h2 : ∀ᶠ m in filterInProof_5, 1 ≤ T m := hT.eventually_ge_atTop 1
  obtain ⟨m, hm, h1⟩ := (h.and h2).exists
  have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  simp at hm
  linarith

end

end UnlikelyIntersections.F
