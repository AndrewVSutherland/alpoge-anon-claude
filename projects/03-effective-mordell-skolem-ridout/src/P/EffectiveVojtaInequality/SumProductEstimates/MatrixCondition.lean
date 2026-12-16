module
public import P.EffectiveVojtaInequality.SumProductEstimates.RangeBound2
public import P.EffectiveVojtaInequality.SumProductEstimates.SuppPos2
public import P.EffectiveVojtaInequality.SumProductEstimates.ExistsLogLogNonneg

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CuspFormENNRealCondition
open Finset Real SuppLamTheory SumPropSumProductRightTheory
open scoped Classical

variable {Ω Ω₁ Ω₂ α β γ δ : Type}

private lemma valueNonneg_44 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (E : Ω → Prop) : 0 ≤ μ.arithmeticOrder E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private lemma unfoldMatrixLe_2 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.arithmeticOrder E ≤ μ.arithmeticOrder F := by
  unfold matrixInProof_18.arithmeticOrder
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private lemma addBound_91 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) {E F G : Ω → Prop} (h : ∀ ω, G ω → E ω ∨ F ω) :
    μ.arithmeticOrder G ≤ μ.arithmeticOrder E + μ.arithmeticOrder F := by
  rw [← ConcaveOnIdConcaveOnTheory.addIdentity_137 μ E G]
  exact add_le_add (unfoldMatrixLe_2 μ hμ fun ω h' => h'.1)
    (unfoldMatrixLe_2 μ hμ fun ω h' => (h ω h'.2).resolve_left h'.1)

private lemma oneIdentity_134 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (E : Ω → Prop) (h : μ.arithmeticOrder (fun ω => ¬ E ω) ≤ 0) :
    μ.arithmeticOrder E = 1 := by
  have h0 : 0 ≤ μ.arithmeticOrder (fun ω => ¬ E ω) := valueNonneg_44 μ hμ _
  have hs : μ.arithmeticOrder E + μ.arithmeticOrder (fun ω => ¬ E ω) = 1 := by
    unfold matrixInProof_18.arithmeticOrder
    rw [Finset.sum_filter_add_sum_filter_not]
    exact hμ.2
  linarith

private lemma suppBound_4 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (Z : Ω → ℤ) (c : Ω → δ)
    (hLamIdentity_15 : ∀ l, 2 * μ.arithmeticOrder (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.arithmeticOrder fun ω => c ω = l)
    {B E : Ω → Prop} (hB : ∀ ω, B ω → 0 < Z ω) (hE : ∀ ω, E ω → B ω) :
    (∑ l ∈ μ.supp.image c, μ.arithmeticOrder (fun ω => c ω = l) *
      logInProof_22 (μ.arithmeticOrder (fun ω => c ω = l ∧ E ω) / μ.arithmeticOrder (fun ω => c ω = l))) / 2 ≤ μ.suppInProof B c := by
  refine le_trans ?_ (ConcaveOnIdConcaveOnTheory.suppBound_2 μ hμ B c fun l =>
    le_trans (mul_le_mul_of_nonneg_left (unfoldMatrixLe_2 μ hμ fun ω h => ⟨h.2, hB ω h.1⟩) (by norm_num)) (hLamIdentity_15 l))
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro l _
  have hm := valueNonneg_44 μ hμ (fun ω => c ω = l)
  apply mul_le_mul_of_nonneg_left _ hm
  apply ConcaveOnIdConcaveOnTheory.logBound_95
  · exact div_nonneg (valueNonneg_44 μ hμ _) hm
  · exact div_le_div_of_nonneg_right (unfoldMatrixLe_2 μ hμ fun ω h => ⟨hE ω h.2, h.1⟩) hm
  · exact div_le_one_of_le₀ (unfoldMatrixLe_2 μ hμ fun ω h => h.2) hm

def MatrixCondition_46 (ε θ : ℝ) : Prop :=
  ∀ {Ω δ γ : Type} (μ : matrixInProof_18 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.SuppCondition →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.arithmeticOrder (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.arithmeticOrder (fun ω => A (c ω) (Z ω)) * μ.arithmeticOrder (fun ω => B (V ω))) →
    μ.SuppCondition_2 W (fun ω => (c ω, Z ω + V ω)) →
    (∀ l, 2 * μ.arithmeticOrder (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.arithmeticOrder fun ω => c ω = l) →
    (∀ ρ : ℝ, 0 < ρ → μ.suppInProof (fun ω => ρ < (Z ω : ℝ)) c = 0 ∨
      ε * μ.suppInProof (fun ω => ρ < (Z ω : ℝ)) c < μ.suppInProof (fun ω => ρ < (Z ω : ℝ)) W) →
    ∀ r R : ℕ, 1 ≤ R → (r : ℝ) ≤ θ * R → μ.arithmeticOrder (fun ω => V ω < -(r : ℤ)) ≤ θ →
      μ.arithmeticOrder (fun ω => (r : ℤ) < V ω) ≤ θ →
    suppImage μ Z c (4 * R) ≤ (suppImage μ Z c R + μ.arithmeticOrder (fun ω => (R : ℤ) < V ω)) / 32

def MatrixCondition_60 (ε θ : ℝ) : Prop :=
  ∀ {Ω δ γ : Type} (μ : matrixInProof_18 Ω) (Z V : Ω → ℤ) (c : Ω → δ) (W : Ω → γ), μ.SuppCondition →
    (∀ (A : δ → ℤ → Prop) (B : ℤ → Prop), μ.arithmeticOrder (fun ω => A (c ω) (Z ω) ∧ B (V ω)) =
      μ.arithmeticOrder (fun ω => A (c ω) (Z ω)) * μ.arithmeticOrder (fun ω => B (V ω))) →
    μ.SuppCondition_2 W (fun ω => (c ω, Z ω + V ω)) →
    (∀ l, 2 * μ.arithmeticOrder (fun ω => c ω = l ∧ 0 < Z ω) ≤ μ.arithmeticOrder fun ω => c ω = l) →
    (∀ ρ : ℝ, 0 < ρ → μ.suppInProof (fun ω => ρ < (Z ω : ℝ)) c = 0 ∨
      ε * μ.suppInProof (fun ω => ρ < (Z ω : ℝ)) c < μ.suppInProof (fun ω => ρ < (Z ω : ℝ)) W) →
    μ.arithmeticOrder (fun ω => V ω < 0) ≤ θ → μ.arithmeticOrder (fun ω => 0 < V ω) ≤ θ →
    suppImage μ Z c 0 ≤ (suppImage μ Z c 0 + μ.arithmeticOrder (fun ω => 0 < V ω)) / 32

theorem matrixConditionPos (bGt : MatrixLogCondition) (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ MatrixCondition_46 ε θ := by
  obtain ⟨θ, hθ, hLe_81, hS⟩ := LogNonposSuppTheory.rangeBound_38 bGt ε hε hSubMemPow
  refine ⟨θ, hθ, hLe_81, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind hdetImpl hLamIdentity_15 hnc r R hR hrR hneg hpos
  set T := suppImage μ Z c (4 * R) with hSubmatrixSucc
  set A := suppImage μ Z c R with toFinsetInProof_2
  set w := μ.arithmeticOrder (fun ω => (R : ℤ) < V ω) with algebraMapInProof_188
  have hA : 0 ≤ A := suppImageNonneg μ hμ Z c R
  have hw : 0 ≤ w := valueNonneg_44 μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have primeInProof_33 : ∀ j ∈ range R,
      ε * T / 2 < μ.suppInProof (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.mp hj
    have hρ : (0 : ℝ) < ((2 * R + j : ℕ) : ℝ) + 1 / 2 := by positivity
    have hlowImpl : T / 2 ≤ μ.suppInProof (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
      suppBound_4 μ hμ Z c hLamIdentity_15 (E := fun ω => ((4 * R : ℝ)) < (Z ω : ℝ))
        (fun ω h => by
          have : (0 : ℝ) < Z ω := lt_trans hρ h
          exact_mod_cast this)
        (fun ω h => by
          have : ((2 * R + j : ℕ) : ℝ) + 1 / 2 ≤ 4 * R := by push_cast; linarith
          exact lt_of_le_of_lt this h)
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.suppInProof (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left hlowImpl hε.le
      linarith
  have hsum : ∑ j ∈ range R, μ.suppInProof (fun ω => ((2 * R + j : ℕ) : ℝ) + 1 / 2 < (Z ω : ℝ)) W ≤
      R * (3 * ε / 256 * (A + w) + ε * T / 16) :=
    hS μ Z V c W hμ hind hdetImpl r R hR hrR hneg hpos (ε * T / 16) (by positivity)
  have hlowerImpl := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) primeInProof_33
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlowerImpl
  have h32 : 3 * ε / 256 * (A + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hupImpl : (R : ℝ) * (3 * ε / 256 * (A + w) + ε * T / 16) ≤ R * (7 * (ε * T) / 16) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have injectivePos_2 : 0 < (R : ℝ) * (ε * T) := by positivity
  nlinarith

theorem matrixConditionPos_2 (bGt : MatrixLogCondition) (ε : ℝ) (hε : 0 < ε) (hSubMemPow : ε ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ MatrixCondition_60 ε θ := by
  obtain ⟨θ, hθ, hLe_81, hS⟩ := SumPropEqIffIffTheory_2.suppPos bGt ε hε hSubMemPow
  refine ⟨θ, hθ, hLe_81, ?_⟩
  intro Ω δ γ μ Z V c W hμ hind hdetImpl hLamIdentity_15 hnc hneg hpos
  set T := suppImage μ Z c 0 with hSubmatrixSucc
  set w := μ.arithmeticOrder (fun ω => 0 < V ω) with algebraMapInProof_188
  have hA : 0 ≤ T := suppImageNonneg μ hμ Z c 0
  have hw : 0 ≤ w := valueNonneg_44 μ hμ _
  by_contra hlt
  rw [not_le] at hlt
  have hT : 0 < T := lt_of_le_of_lt (by positivity) hlt
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hlowImpl : T / 2 ≤ μ.suppInProof (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
    suppBound_4 μ hμ Z c hLamIdentity_15 (E := fun ω => (0 : ℝ) < (Z ω : ℝ))
      (fun ω h => by
        have : (0 : ℝ) < Z ω := lt_trans hρ h
        exact_mod_cast this)
      (fun ω h => by
        have h1 : (0 : ℤ) < Z ω := by exact_mod_cast h
        have : (1 : ℝ) ≤ Z ω := by exact_mod_cast h1
        linarith)
  have primeInProof_33 : ε * T / 2 < μ.suppInProof (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) W := by
    rcases hnc _ hρ with h0 | h1
    · linarith
    · have : ε * (T / 2) ≤ ε * μ.suppInProof (fun ω => (1 / 2 : ℝ) < (Z ω : ℝ)) c :=
        mul_le_mul_of_nonneg_left hlowImpl hε.le
      linarith
  have hValuationIff : (∑ l ∈ μ.supp.image c, μ.arithmeticOrder (fun ω => c ω = l) *
      logInProof_22 (μ.arithmeticOrder (fun ω => c ω = l ∧ 0 < Z ω) / μ.arithmeticOrder (fun ω => c ω = l))) = T := by
    rw [hSubmatrixSucc]
    unfold suppImage
    simp only [Int.cast_pos]
  have hupImpl := hS μ Z V c W hμ hind hdetImpl hneg hpos (ε * T / 16) (by positivity)
  rw [hValuationIff] at hupImpl
  have h32 : 3 * ε / 256 * (T + w) ≤ 3 * ε / 256 * (32 * T) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have injectivePos_2 : 0 < ε * T := by positivity
  linarith

private lemma ltAbsLt {s z t : ℤ} (hs : s = 1 ∨ s = -1) (h : t < s * z ∨ s * z < -t) :
    (t : ℝ) < |(z : ℝ)| := by
  have h' : t < z ∨ t < -z := by rcases hs with rfl | rfl <;> rcases h with h | h <;> omega
  rw [lt_abs]
  rcases h' with h' | h'
  · left; exact_mod_cast h'
  · right; exact_mod_cast h'

private lemma suppImageEqLam (μ : matrixInProof_18 Ω) (X : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    suppImage_2 μ X lam t =
      suppImage μ (fun ω => 1 * X ω) lam t + suppImage μ (fun ω => -1 * X ω) lam t := by
  unfold suppImage_2
  rw [Finset.sum_pair (by norm_num)]
  rfl

private lemma mulBoundInProof_147 (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (h₁ : μ₁.SuppCondition) (h₂ : μ₂.SuppCondition) (X : Ω₁ → ℤ)
    (Y : Ω₂ → ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) (t : ℤ) :
    ((μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => s * X ω.1 < -t) ≤ arithmeticOrder_4 μ₁ μ₂ X Y t ∧
      (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => t < s * X ω.1) ≤ arithmeticOrder_4 μ₁ μ₂ X Y t) ∧
    ((μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => s * Y ω.2 < -t) ≤ arithmeticOrder_4 μ₁ μ₂ X Y t ∧
      (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => t < s * Y ω.2) ≤ arithmeticOrder_4 μ₁ μ₂ X Y t) := by
  rw [DisjointSubCondition.mulIdentityAndTrueGt μ₁ μ₂ h₂ (fun x => s * X x < -t), DisjointSubCondition.mulIdentityAndTrueGt μ₁ μ₂ h₂ (fun x => t < s * X x),
    DisjointSubCondition.mulIdentityTrueAndGt μ₁ μ₂ h₁ (fun y => s * Y y < -t), DisjointSubCondition.mulIdentityTrueAndGt μ₁ μ₂ h₁ (fun y => t < s * Y y)]
  have a₁ := valueNonneg_44 μ₁ h₁ (fun x => (t : ℝ) < |(X x : ℝ)|)
  have a₂ := valueNonneg_44 μ₂ h₂ (fun y => (t : ℝ) < |(Y y : ℝ)|)
  have x₁ := unfoldMatrixLe_2 μ₁ h₁ (E := fun x => s * X x < -t) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => ltAbsLt hs (Or.inr h)
  have x₂ := unfoldMatrixLe_2 μ₁ h₁ (E := fun x => t < s * X x) (F := fun x => (t : ℝ) < |(X x : ℝ)|)
    fun x h => ltAbsLt hs (Or.inl h)
  have y₁ := unfoldMatrixLe_2 μ₂ h₂ (E := fun y => s * Y y < -t) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => ltAbsLt hs (Or.inr h)
  have y₂ := unfoldMatrixLe_2 μ₂ h₂ (E := fun y => t < s * Y y) (F := fun y => (t : ℝ) < |(Y y : ℝ)|)
    fun y h => ltAbsLt hs (Or.inl h)
  unfold arithmeticOrder_4
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private lemma lamEqMul_2 (ε : ℝ) (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCondition_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : α → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => A (lam ω.1) (s * X ω.1) ∧ B (s * Y ω.2)) =
        (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => A (lam ω.1) (s * X ω.1)) * (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => B (s * Y ω.2))) ∧
    (μ₁.inlMemInr μ₂).SuppCondition_2 W (fun ω => (lam ω.1, s * X ω.1 + s * Y ω.2)) ∧
    (∀ l, 2 * (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => lam ω.1 = l ∧ 0 < s * X ω.1) ≤
      (μ₁.inlMemInr μ₂).arithmeticOrder fun ω => lam ω.1 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.inlMemInr μ₂).suppInProof (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) = 0 ∨
      ε * (μ₁.inlMemInr μ₂).suppInProof (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) (fun ω => lam ω.1) <
        (μ₁.inlMemInr μ₂).suppInProof (fun ω => ρ < ((s * X ω.1 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, hm₁, -, hW, hn₁, -⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' hScIdentity_4 h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · rw [DisjointSubCondition.mulIdentity_438 μ₁ μ₂ (fun x => A (lam x) (s * X x)) (fun y => B (s * Y y)),
      DisjointSubCondition.mulIdentityAndTrueGt μ₁ μ₂ h₂ (fun x => A (lam x) (s * X x)),
      DisjointSubCondition.mulIdentityTrueAndGt μ₁ μ₂ h₁ (fun y => B (s * Y y))]
  · have := hW ω hω ω' hScIdentity_4 h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.1, by linear_combination s * this.2.2⟩
  · rw [DisjointSubCondition.mulIdentityAndTrueGt μ₁ μ₂ h₂ (fun x => lam x = l ∧ 0 < s * X x),
      DisjointSubCondition.mulIdentityAndTrueGt μ₁ μ₂ h₂ (fun x => lam x = l)]
    exact hm₁ l s hs
  · rw [DisjointSubCondition.unfoldMatrixGt_6 μ₁ μ₂ h₂ (fun x => ρ < ((s * X x : ℤ) : ℝ)) lam]
    exact hn₁ s ρ hs hρ

private lemma mulIdentity_644 (ε : ℝ) (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCondition_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    (∀ (A : β → ℤ → Prop) (B : ℤ → Prop),
      (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => A (mu ω.2) (s * Y ω.2)) * (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => B (s * X ω.1))) ∧
    (μ₁.inlMemInr μ₂).SuppCondition_2 W (fun ω => (mu ω.2, s * Y ω.2 + s * X ω.1)) ∧
    (∀ l, 2 * (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => mu ω.2 = l ∧ 0 < s * Y ω.2) ≤
      (μ₁.inlMemInr μ₂).arithmeticOrder fun ω => mu ω.2 = l) ∧
    (∀ ρ : ℝ, 0 < ρ → (μ₁.inlMemInr μ₂).suppInProof (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) = 0 ∨
      ε * (μ₁.inlMemInr μ₂).suppInProof (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) (fun ω => mu ω.2) <
        (μ₁.inlMemInr μ₂).suppInProof (fun ω => ρ < ((s * Y ω.2 : ℤ) : ℝ)) W) := by
  obtain ⟨h₁, h₂, -, hm₂, hW, -, hn₂⟩ := H
  refine ⟨fun A B => ?_, fun ω hω ω' hScIdentity_4 h => ?_, fun l => ?_, fun ρ hρ => ?_⟩
  · have e : (fun ω : Ω₁ × Ω₂ => A (mu ω.2) (s * Y ω.2) ∧ B (s * X ω.1)) =
        fun ω => B (s * X ω.1) ∧ A (mu ω.2) (s * Y ω.2) := funext fun ω => propext and_comm
    rw [e, DisjointSubCondition.mulIdentity_438 μ₁ μ₂ (fun x => B (s * X x)) (fun y => A (mu y) (s * Y y)),
      DisjointSubCondition.mulIdentityAndTrueGt μ₁ μ₂ h₂ (fun x => B (s * X x)),
      DisjointSubCondition.mulIdentityTrueAndGt μ₁ μ₂ h₁ (fun y => A (mu y) (s * Y y)), mul_comm]
  · have := hW ω hω ω' hScIdentity_4 h
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.2.1, by linear_combination s * this.2.2⟩
  · rw [DisjointSubCondition.mulIdentityTrueAndGt μ₁ μ₂ h₁ (fun y => mu y = l ∧ 0 < s * Y y),
      DisjointSubCondition.mulIdentityTrueAndGt μ₁ μ₂ h₁ (fun y => mu y = l)]
    exact hm₂ l s hs
  · rw [DisjointSubCondition.unfoldMatrixGt_4 μ₁ μ₂ h₁ (fun y => ρ < ((s * Y y : ℤ) : ℝ)) mu]
    exact hn₂ s ρ hs hρ

private lemma lamBound_44 {ε θ : ℝ} (hD : MatrixCondition_46 ε θ) (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCondition_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : arithmeticOrder_4 μ₁ μ₂ X Y r ≤ θ) :
    suppImage μ₁ (fun x => s * X x) lam (4 * R) ≤
      (suppImage μ₁ (fun x => s * X x) lam R + suppImage μ₂ (fun y => s * Y y) mu R) / 32 := by
  obtain ⟨i, d, m, n⟩ := lamEqMul_2 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := mulBoundInProof_147 μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.inlMemInr μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (DisjointSubCondition.mulNonnegMatrix μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [DisjointSubCondition.lamIdentity_25 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    DisjointSubCondition.lamIdentity_25 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    DisjointSubCondition.mulIdentityTrueAndGt μ₁ μ₂ h₁ (fun y => (R : ℤ) < s * Y y)] at key
  have w₁ : μ₂.arithmeticOrder (fun y => (R : ℤ) < s * Y y) ≤ μ₂.arithmeticOrder (fun y => (R : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    unfoldMatrixLe_2 μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := DisjointSubCondition.lamBound_37 μ₂ h₂ (fun y => s * Y y) mu R
  linarith

private lemma mulLeLam_8 {ε θ : ℝ} (hD : MatrixCondition_46 ε θ) (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCondition_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (r R : ℕ) (hR : 1 ≤ R) (hrR : (r : ℝ) ≤ θ * R) (ht : arithmeticOrder_4 μ₁ μ₂ X Y r ≤ θ) :
    suppImage μ₂ (fun y => s * Y y) mu (4 * R) ≤
      (suppImage μ₂ (fun y => s * Y y) mu R + suppImage μ₁ (fun x => s * X x) lam R) / 32 := by
  obtain ⟨i, d, m, n⟩ := mulIdentity_644 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := mulBoundInProof_147 μ₁ μ₂ h₁ h₂ X Y s hs r
  rw [Int.cast_natCast] at hneg hpos
  have key := hD (μ₁.inlMemInr μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (DisjointSubCondition.mulNonnegMatrix μ₁ μ₂ h₁ h₂) i d m n r R hR hrR (hneg.trans ht) (hpos.trans ht)
  rw [DisjointSubCondition.lamIdentity_27 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    DisjointSubCondition.lamIdentity_27 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    DisjointSubCondition.mulIdentityAndTrueGt μ₁ μ₂ h₂ (fun x => (R : ℤ) < s * X x)] at key
  have w₁ : μ₁.arithmeticOrder (fun x => (R : ℤ) < s * X x) ≤ μ₁.arithmeticOrder (fun x => (R : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    unfoldMatrixLe_2 μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := DisjointSubCondition.lamBound_37 μ₁ h₁ (fun x => s * X x) lam R
  linarith

private lemma lamBound_38 {ε θ : ℝ} (hZImpl : MatrixCondition_60 ε θ) (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCondition_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : arithmeticOrder_4 μ₁ μ₂ X Y 0 ≤ θ) :
    suppImage μ₁ (fun x => s * X x) lam 0 ≤
      (suppImage μ₁ (fun x => s * X x) lam 0 + suppImage μ₂ (fun y => s * Y y) mu 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := lamEqMul_2 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨-, hneg, hpos⟩ := mulBoundInProof_147 μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := hZImpl (μ₁.inlMemInr μ₂) (fun ω => s * X ω.1) (fun ω => s * Y ω.2) (fun ω => lam ω.1) W
    (DisjointSubCondition.mulNonnegMatrix μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [DisjointSubCondition.lamIdentity_25 μ₁ μ₂ h₂ (fun x => s * X x) lam,
    DisjointSubCondition.mulIdentityTrueAndGt μ₁ μ₂ h₁ (fun y => 0 < s * Y y)] at key
  have w₁ : μ₂.arithmeticOrder (fun y => 0 < s * Y y) ≤ μ₂.arithmeticOrder (fun y => (0 : ℝ) < ((s * Y y : ℤ) : ℝ)) :=
    unfoldMatrixLe_2 μ₂ h₂ fun y h => by exact_mod_cast h
  have w₂ := DisjointSubCondition.lamBound_37 μ₂ h₂ (fun y => s * Y y) mu 0
  linarith

private lemma mulLeLam_6 {ε θ : ℝ} (hZImpl : MatrixCondition_60 ε θ) (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (X : Ω₁ → ℤ)
    (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β) (W : Ω₁ × Ω₂ → γ) (H : LamCondition_10 ε μ₁ μ₂ X lam Y mu W) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : arithmeticOrder_4 μ₁ μ₂ X Y 0 ≤ θ) :
    suppImage μ₂ (fun y => s * Y y) mu 0 ≤
      (suppImage μ₂ (fun y => s * Y y) mu 0 + suppImage μ₁ (fun x => s * X x) lam 0) / 32 := by
  obtain ⟨i, d, m, n⟩ := mulIdentity_644 ε μ₁ μ₂ X lam Y mu W H s hs
  have h₁ := H.1
  have h₂ := H.2.1
  obtain ⟨⟨hneg, hpos⟩, -⟩ := mulBoundInProof_147 μ₁ μ₂ h₁ h₂ X Y s hs 0
  simp only [Int.cast_zero, neg_zero] at hneg hpos
  have key := hZImpl (μ₁.inlMemInr μ₂) (fun ω => s * Y ω.2) (fun ω => s * X ω.1) (fun ω => mu ω.2) W
    (DisjointSubCondition.mulNonnegMatrix μ₁ μ₂ h₁ h₂) i d m n (hneg.trans ht) (hpos.trans ht)
  rw [DisjointSubCondition.lamIdentity_27 μ₁ μ₂ h₁ (fun y => s * Y y) mu,
    DisjointSubCondition.mulIdentityAndTrueGt μ₁ μ₂ h₂ (fun x => 0 < s * X x)] at key
  have w₁ : μ₁.arithmeticOrder (fun x => 0 < s * X x) ≤ μ₁.arithmeticOrder (fun x => (0 : ℝ) < ((s * X x : ℤ) : ℝ)) :=
    unfoldMatrixLe_2 μ₁ h₁ fun x h => by exact_mod_cast h
  have w₂ := DisjointSubCondition.lamBound_37 μ₁ h₁ (fun x => s * X x) lam 0
  linarith

private lemma oneIdentity_178 (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (X : Ω → ℤ) (lam : Ω → α)
    (h₁ : suppImage μ (fun ω => 1 * X ω) lam 0 ≤ 0) (h₂ : suppImage μ (fun ω => -1 * X ω) lam 0 ≤ 0) :
    μ.arithmeticOrder (fun ω => X ω = 0) = 1 := by
  apply oneIdentity_134 μ hμ
  have p₁ := DisjointSubCondition.lamBound_37 μ hμ (fun ω => 1 * X ω) lam 0
  have p₂ := DisjointSubCondition.lamBound_37 μ hμ (fun ω => -1 * X ω) lam 0
  have := addBound_91 μ hμ (E := fun ω => (0 : ℝ) < ((1 * X ω : ℤ) : ℝ))
    (F := fun ω => (0 : ℝ) < ((-1 * X ω : ℤ) : ℝ)) (G := fun ω => ¬ X ω = 0) fun ω h => by
      rcases lt_or_gt_of_ne h with h | h
      · right
        have : (X ω : ℝ) < 0 := by exact_mod_cast h
        push_cast
        linarith
      · left
        have : (0 : ℝ) < X ω := by exact_mod_cast h
        push_cast
        linarith
  linarith

theorem suppImageBound_3 : MatrixLogCondition → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧
    ∀ {Ω₁ Ω₂ α β γ : Type} (μ₁ : matrixInProof_18 Ω₁) (μ₂ : matrixInProof_18 Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ) (mu : Ω₂ → β)
      (W : Ω₁ × Ω₂ → γ),
    LamCondition_10 ε μ₁ μ₂ X lam Y mu W →
    (arithmeticOrder_4 μ₁ μ₂ X Y 0 ≤ θ → (μ₁.inlMemInr μ₂).arithmeticOrder (fun ω => X ω.1 = 0 ∧ Y ω.2 = 0) = 1) ∧
    ∀ r R : ℕ, 1 ≤ r → arithmeticOrder_4 μ₁ μ₂ X Y r ≤ θ → (r : ℝ) ≤ θ * R →
      suppImage_2 μ₁ X lam (4 * R) + suppImage_2 μ₂ Y mu (4 * R) ≤
        (suppImage_2 μ₁ X lam R + suppImage_2 μ₂ Y mu R) / 8 := by
  intro bGt ε hε hSubMemPow
  obtain ⟨θ₁, hθ₁, hBGt_5, hD⟩ := matrixConditionPos bGt ε hε hSubMemPow
  obtain ⟨realInProof_3, hθ₀, -, hZImpl⟩ := matrixConditionPos_2 bGt ε hε hSubMemPow
  refine ⟨min θ₁ realInProof_3, lt_min hθ₁ hθ₀, (min_le_left _ _).trans (by linarith), ?_⟩
  intro Ω₁ Ω₂ α β γ μ₁ μ₂ X lam Y mu W H
  have h₁ := H.1
  have h₂ := H.2.1
  have hp : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hn : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := Or.inr rfl
  refine ⟨fun ht => ?_, fun r R hr ht hrR => ?_⟩
  · have ht' : arithmeticOrder_4 μ₁ μ₂ X Y 0 ≤ realInProof_3 := ht.trans (min_le_right _ _)
    have a₁ := lamBound_38 hZImpl μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have a₂ := lamBound_38 hZImpl μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have b₁ := mulLeLam_6 hZImpl μ₁ μ₂ X lam Y mu W H 1 hp ht'
    have b₂ := mulLeLam_6 hZImpl μ₁ μ₂ X lam Y mu W H (-1) hn ht'
    have c₁ := suppImageNonneg μ₁ h₁ (fun x => 1 * X x) lam 0
    have c₂ := suppImageNonneg μ₁ h₁ (fun x => -1 * X x) lam 0
    have d₁ := suppImageNonneg μ₂ h₂ (fun y => 1 * Y y) mu 0
    have d₂ := suppImageNonneg μ₂ h₂ (fun y => -1 * Y y) mu 0
    rw [DisjointSubCondition.mulIdentity_438 μ₁ μ₂ (fun x => X x = 0) (fun y => Y y = 0),
      oneIdentity_178 μ₁ h₁ X lam (by linarith) (by linarith),
      oneIdentity_178 μ₂ h₂ Y mu (by linarith) (by linarith), one_mul]
  · have hθ : min θ₁ realInProof_3 ≤ θ₁ := min_le_left _ _
    have ht' : arithmeticOrder_4 μ₁ μ₂ X Y r ≤ θ₁ := ht.trans hθ
    have hMulEqMulLeMulOfNonnegRight_12 : (r : ℝ) ≤ θ₁ * R := hrR.trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg R))
    have hR : 1 ≤ R := by
      have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h4 : θ₁ * R ≤ 1 / 4 * R := mul_le_mul_of_nonneg_right hBGt_5 (Nat.cast_nonneg R)
      have : (1 : ℝ) ≤ R := by linarith
      exact_mod_cast this
    have a₁ := lamBound_44 hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR hMulEqMulLeMulOfNonnegRight_12 ht'
    have a₂ := lamBound_44 hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR hMulEqMulLeMulOfNonnegRight_12 ht'
    have b₁ := mulLeLam_8 hD μ₁ μ₂ X lam Y mu W H 1 hp r R hR hMulEqMulLeMulOfNonnegRight_12 ht'
    have b₂ := mulLeLam_8 hD μ₁ μ₂ X lam Y mu W H (-1) hn r R hR hMulEqMulLeMulOfNonnegRight_12 ht'
    have c₁ := suppImageNonneg μ₁ h₁ (fun x => 1 * X x) lam R
    have c₂ := suppImageNonneg μ₁ h₁ (fun x => -1 * X x) lam R
    have d₁ := suppImageNonneg μ₂ h₂ (fun y => 1 * Y y) mu R
    have d₂ := suppImageNonneg μ₂ h₂ (fun y => -1 * Y y) mu R
    rw [suppImageEqLam, suppImageEqLam, suppImageEqLam, suppImageEqLam]
    linarith

end Corollaries.SumProduct.CuspFormENNRealCondition
