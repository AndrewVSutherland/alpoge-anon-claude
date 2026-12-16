module
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.Max
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.DepTauCardDepData

open ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory

theorem aevalIdentityBound_4 {γ γ' e : ℝ} {om vMembership_5 : ℕ → ℝ} (hγ : γ ≤ γ') (hom : om ≤ vMembership_5) :
    aevalIdentity_4 γ e om ≤ aevalIdentity_4 γ' e vMembership_5 := by
  intro i
  have hp : prevImpl_2 γ om i ≤ prevImpl_2 γ' vMembership_5 i := by
    unfold prevImpl_2
    split_ifs
    · exact add_le_add (hom 0) (max_le_max hγ le_rfl)
    · exact hom _
  have hx : toNNRealInProof_2 γ e om i ≤ toNNRealInProof_2 γ' e vMembership_5 i := by
    unfold toNNRealInProof_2
    exact max_le_max (by linarith [hom i]) le_rfl
  have hy : toNNRealInProof_3 e om i ≤ toNNRealInProof_3 e vMembership_5 i := by
    unfold toNNRealInProof_3
    exact max_le_max (by linarith [hom i, hom (i + 1)]) le_rfl
  show (toNNRealInProof_2 γ e om i + toNNRealInProof_3 e om i) / 2 ≤ (toNNRealInProof_2 γ' e vMembership_5 i + toNNRealInProof_3 e vMembership_5 i) / 2
  linarith

theorem valueNonneg_50 (γ e : ℝ) (om : ℕ → ℝ) : 0 ≤ aevalIdentity_4 γ e om := by
  intro i
  have h1 : 0 ≤ toNNRealInProof_2 γ e om i := by unfold toNNRealInProof_2; exact le_max_right _ _
  have h2 : 0 ≤ toNNRealInProof_3 e om i := by unfold toNNRealInProof_3; exact le_max_right _ _
  show 0 ≤ (toNNRealInProof_2 γ e om i + toNNRealInProof_3 e om i) / 2
  linarith

theorem aevalIdentityIdentity_58 (γ e : ℝ) (om : ℕ → ℝ) : aevalIdentity_4 (max γ 0) e om = aevalIdentity_4 γ e om := by
  have h : ∀ i, prevImpl_2 (max γ 0) om i = prevImpl_2 γ om i := by
    intro i
    unfold prevImpl_2
    rw [max_eq_left (le_max_right γ 0)]
  funext i
  simp only [aevalIdentity_4, toNNRealInProof_2, h]

theorem sumGtIsomorphicEq {τ : ℝ} (hτ : 0 < τ) (γ e : ℝ) (om : ℕ → ℝ) :
    aevalIdentity_4 (τ * γ) (τ * e) (τ • om) = τ • aevalIdentity_4 γ e om := by
  funext i
  have hm : ∀ x : ℝ, max (τ * x) 0 = τ * max x 0 := fun x => by
    rw [mul_max_of_nonneg _ _ hτ.le, mul_zero]
  have hp : prevImpl_2 (τ * γ) (τ • om) i = τ * prevImpl_2 γ om i := by
    unfold prevImpl_2
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, hm, mul_add]
    · simp only [Pi.smul_apply, smul_eq_mul]
  have hx : toNNRealInProof_2 (τ * γ) (τ * e) (τ • om) i = τ * toNNRealInProof_2 γ e om i := by
    unfold toNNRealInProof_2
    rw [hp, ← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hy : toNNRealInProof_3 (τ * e) (τ • om) i = τ * toNNRealInProof_3 e om i := by
    unfold toNNRealInProof_3
    rw [← hm]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [aevalIdentity_4, Pi.smul_apply, smul_eq_mul, hx, hy]
  ring

theorem aevalIdentityNonneg_4 {γ e : ℝ} {om : ℕ → ℝ} (h : ∀ i, 0 ≤ om i - om (i + 1) ∧ om i - om (i + 1) ≤ max γ 0)
    (i : ℕ) : 0 ≤ aevalIdentity_4 γ e om i - aevalIdentity_4 γ e om (i + 1) ∧
      aevalIdentity_4 γ e om i - aevalIdentity_4 γ e om (i + 1) ≤ max γ 0 := by
  have key : ∀ x y : ℝ, x ≤ y →
      0 ≤ max (y - e) 0 - max (x - e) 0 ∧ max (y - e) 0 - max (x - e) 0 ≤ y - x := by
    intro x y hxy
    constructor
    · have : max (x - e) 0 ≤ max (y - e) 0 := max_le_max (by linarith) le_rfl
      linarith
    · have h3 : max (y - e) 0 ≤ max (x - e) 0 + (y - x) := by
        apply max_le
        · have := le_max_left (x - e) 0
          linarith
        · have := le_max_right (x - e) 0
          linarith
      linarith
  have hprev : ∀ j, prevImpl_2 γ om (j + 1) = om j := by
    intro j
    simp [prevImpl_2]
  have hY : ∀ j, toNNRealInProof_3 e om j = toNNRealInProof_2 γ e om (j + 1) := by
    intro j
    simp only [toNNRealInProof_3, toNNRealInProof_2, hprev]
  have intermediateFieldAdjoin_53 : ∀ j, aevalIdentity_4 γ e om j = (toNNRealInProof_2 γ e om j + toNNRealInProof_2 γ e om (j + 1)) / 2 := by
    intro j
    simp only [aevalIdentity_4, hY]
  have hs : 0 ≤ (prevImpl_2 γ om i + om i) - (prevImpl_2 γ om (i + 2) + om (i + 2)) ∧
      (prevImpl_2 γ om i + om i) - (prevImpl_2 γ om (i + 2) + om (i + 2)) ≤ 4 * max γ 0 := by
    have p2 : prevImpl_2 γ om (i + 2) = om (i + 1) := hprev (i + 1)
    have a : 0 ≤ om i - om (i + 1) ∧ om i - om (i + 1) ≤ max γ 0 := h i
    have b : 0 ≤ om (i + 1) - om (i + 2) ∧ om (i + 1) - om (i + 2) ≤ max γ 0 := h (i + 1)
    rw [p2]
    cases i with
    | zero =>
      have p0 : prevImpl_2 γ om 0 = om 0 + max γ 0 := by simp [prevImpl_2]
      rw [p0]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    | succ k =>
      have p1 : prevImpl_2 γ om (k + 1) = om k := hprev k
      have c : 0 ≤ om k - om (k + 1) ∧ om k - om (k + 1) ≤ max γ 0 := h k
      rw [p1]
      constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  obtain ⟨hs1, hs2Impl⟩ := hs
  have kkImpl : 0 ≤ toNNRealInProof_2 γ e om i - toNNRealInProof_2 γ e om (i + 2) ∧
      toNNRealInProof_2 γ e om i - toNNRealInProof_2 γ e om (i + 2) ≤
        ((prevImpl_2 γ om i + om i) - (prevImpl_2 γ om (i + 2) + om (i + 2))) / 2 := by
    have := key ((prevImpl_2 γ om (i + 2) + om (i + 2)) / 2) ((prevImpl_2 γ om i + om i) / 2) (by linarith)
    simp only [toNNRealInProof_2]
    constructor <;> linarith [this.1, this.2]
  have t1 := intermediateFieldAdjoin_53 i
  have t2 : aevalIdentity_4 γ e om (i + 1) = (toNNRealInProof_2 γ e om (i + 1) + toNNRealInProof_2 γ e om (i + 2)) / 2 := intermediateFieldAdjoin_53 (i + 1)
  rw [t1, t2]
  constructor <;> linarith [kkImpl.1, kkImpl.2]

end ZeroFreeHalfPlane.DepTauCardDepData
