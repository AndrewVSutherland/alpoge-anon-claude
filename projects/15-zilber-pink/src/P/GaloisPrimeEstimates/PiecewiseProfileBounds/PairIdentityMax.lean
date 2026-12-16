module
public import P.GaloisPrimeEstimates.PiecewiseProfileBounds.Max
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory.BoundCondition

theorem pairIdentityEqZero_2 (γ e : ℝ) : pairIdentity_3 γ e 0 = 0 := rfl

theorem pairIdentityEqAevalIdentity (γ e : ℝ) (N : ℕ) : pairIdentity_3 γ e (N + 1) = aevalIdentity_4 γ e (pairIdentity_3 γ e N) :=
  Function.iterate_succ_apply' _ _ _

theorem prevEqMax (γ : ℝ) (om : ℕ → ℝ) : prevImpl_2 γ om 0 = om 0 + max γ 0 := if_pos rfl

theorem prevIdentity (γ : ℝ) (om : ℕ → ℝ) (i : ℕ) : prevImpl_2 γ om (i + 1) = om i := by
  simp [prevImpl_2]

theorem maxBound_145 {a b g : ℝ} (hg : 0 ≤ g) (h : a ≤ b + g) : max a 0 ≤ max b 0 + g :=
  max_le (by linarith [le_max_left b 0]) (by linarith [le_max_right b 0])

theorem maxLeSub {x c : ℝ} (hc : 0 ≤ c) : max x 0 - c ≤ max (x - c) 0 := by
  have h1 := le_max_left (x - c) 0
  have h2 := le_max_right (x - c) 0
  have : max x 0 ≤ max (x - c) 0 + c := max_le (by linarith) (by linarith)
  linarith

theorem maxIdentity_64 {γ : ℝ} (hγ : 0 ≤ γ) (x : ℝ) : max (γ * x) 0 = γ * max x 0 := by
  rw [mul_max_of_nonneg _ _ hγ, mul_zero]

theorem valueNonneg_50 (γ e : ℝ) (om : ℕ → ℝ) (i : ℕ) : 0 ≤ aevalIdentity_4 γ e om i := by
  have h1 := le_max_right ((prevImpl_2 γ om i + om i) / 2 - e) 0
  have h2 := le_max_right ((om i + om (i + 1)) / 2 - e) 0
  simp only [aevalIdentity_4, toNNRealInProof_2, toNNRealInProof_3]
  linarith

theorem antitoneAevalIdentity {γ e : ℝ} {om : ℕ → ℝ} (h : Antitone om) : Antitone (aevalIdentity_4 γ e om) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have hp : prevImpl_2 γ om (i + 1) ≤ prevImpl_2 γ om i := by
    rw [prevIdentity]
    cases i with
    | zero => rw [prevEqMax]; linarith [le_max_right γ 0]
    | succ k => rw [prevIdentity]; exact h (Nat.le_succ k)
  have h1 : om (i + 1) ≤ om i := h (Nat.le_succ i)
  have h2 : om (i + 1 + 1) ≤ om (i + 1) := h (Nat.le_succ (i + 1))
  have a1 : max ((prevImpl_2 γ om (i + 1) + om (i + 1)) / 2 - e) 0 ≤ max ((prevImpl_2 γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om (i + 1) + om (i + 1 + 1)) / 2 - e) 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [aevalIdentity_4, toNNRealInProof_2, toNNRealInProof_3]
  linarith

theorem prevBound {γ : ℝ} {om vMembership_5 : ℕ → ℝ} (h : ∀ i, om i ≤ vMembership_5 i) (i : ℕ) : prevImpl_2 γ om i ≤ prevImpl_2 γ vMembership_5 i := by
  cases i with
  | zero => rw [prevEqMax, prevEqMax]; linarith [h 0]
  | succ k => rw [prevIdentity, prevIdentity]; exact h k

theorem aevalIdentityBound_4 {γ e : ℝ} {om vMembership_5 : ℕ → ℝ} (h : ∀ i, om i ≤ vMembership_5 i) (i : ℕ) :
    aevalIdentity_4 γ e om i ≤ aevalIdentity_4 γ e vMembership_5 i := by
  have hp := prevBound (γ := γ) h i
  have a1 : max ((prevImpl_2 γ om i + om i) / 2 - e) 0 ≤ max ((prevImpl_2 γ vMembership_5 i + vMembership_5 i) / 2 - e) 0 :=
    max_le_max (by linarith [h i]) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e) 0 ≤ max ((vMembership_5 i + vMembership_5 (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith [h i, h (i + 1)]) le_rfl
  simp only [aevalIdentity_4, toNNRealInProof_2, toNNRealInProof_3]
  linarith

theorem aevalIdentityBound_19 {γ e e' : ℝ} (he : e ≤ e') (om : ℕ → ℝ) (i : ℕ) : aevalIdentity_4 γ e' om i ≤ aevalIdentity_4 γ e om i := by
  have a1 : max ((prevImpl_2 γ om i + om i) / 2 - e') 0 ≤ max ((prevImpl_2 γ om i + om i) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  have a2 : max ((om i + om (i + 1)) / 2 - e') 0 ≤ max ((om i + om (i + 1)) / 2 - e) 0 :=
    max_le_max (by linarith) le_rfl
  simp only [aevalIdentity_4, toNNRealInProof_2, toNNRealInProof_3]
  linarith

theorem aevalIdentityBound_16 {γ e : ℝ} (he : 0 ≤ e) (om : ℕ → ℝ) (i : ℕ) : aevalIdentity_4 γ 0 om i - e ≤ aevalIdentity_4 γ e om i := by
  have a1 := maxLeSub (x := (prevImpl_2 γ om i + om i) / 2) he
  have a2 := maxLeSub (x := (om i + om (i + 1)) / 2) he
  simp only [aevalIdentity_4, toNNRealInProof_2, toNNRealInProof_3, sub_zero]
  linarith

theorem aevalIdentityBound_20 {γ c : ℝ} (hc : 0 ≤ c) (om : ℕ → ℝ) (i : ℕ) :
    aevalIdentity_4 γ 0 om i - c ≤ aevalIdentity_4 γ 0 (fun k => om k - c) i := by
  have hp : prevImpl_2 γ (fun k => om k - c) i = prevImpl_2 γ om i - c := by
    cases i with
    | zero => rw [prevEqMax, prevEqMax]; show om 0 - c + max γ 0 = om 0 + max γ 0 - c; ring
    | succ k => rw [prevIdentity, prevIdentity]
  have a1 := maxLeSub (x := (prevImpl_2 γ om i + om i) / 2) hc
  have a2 := maxLeSub (x := (om i + om (i + 1)) / 2) hc
  rw [show (prevImpl_2 γ om i + om i) / 2 - c = (prevImpl_2 γ om i - c + (om i - c)) / 2 by ring] at a1
  rw [show (om i + om (i + 1)) / 2 - c = (om i - c + (om (i + 1) - c)) / 2 by ring] at a2
  simp only [aevalIdentity_4, toNNRealInProof_2, toNNRealInProof_3, sub_zero, hp]
  linarith

theorem sumGtIsomorphicEq {γ : ℝ} (hγ : 0 ≤ γ) (om : ℕ → ℝ) (i : ℕ) :
    aevalIdentity_4 γ 0 (fun k => γ * om k) i = γ * aevalIdentity_4 1 0 om i := by
  have hp : prevImpl_2 γ (fun k => γ * om k) i = γ * prevImpl_2 1 om i := by
    cases i with
    | zero =>
      rw [prevEqMax, prevEqMax, max_eq_left hγ, max_eq_left zero_le_one]
      show γ * om 0 + γ = γ * (om 0 + 1)
      ring
    | succ k => rw [prevIdentity, prevIdentity]
  simp only [aevalIdentity_4, toNNRealInProof_2, toNNRealInProof_3, sub_zero, hp]
  rw [show (γ * prevImpl_2 1 om i + γ * om i) / 2 = γ * ((prevImpl_2 1 om i + om i) / 2) by ring,
    show (γ * om i + γ * om (i + 1)) / 2 = γ * ((om i + om (i + 1)) / 2) by ring,
    maxIdentity_64 hγ, maxIdentity_64 hγ]
  ring

theorem pairIdentityNonneg (γ e : ℝ) (N i : ℕ) : 0 ≤ pairIdentity_3 γ e N i := by
  cases N with
  | zero => simp [pairIdentityEqZero_2]
  | succ N => rw [pairIdentityEqAevalIdentity]; exact valueNonneg_50 _ _ _ _

theorem antitonePairIdentity {γ e : ℝ} (he : 0 ≤ e) (N : ℕ) : Antitone (pairIdentity_3 γ e N) := by
  induction N with
  | zero => intro a b _; simp [pairIdentityEqZero_2]
  | succ N ih => rw [pairIdentityEqAevalIdentity]; exact antitoneAevalIdentity ih

theorem pairIdentityBound_5 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : pairIdentity_3 γ e N i ≤ pairIdentity_3 γ e N (i + 1) + max γ 0 := by
  have hg : 0 ≤ max γ 0 := le_max_right γ 0
  induction N generalizing i with
  | zero => simp only [pairIdentityEqZero_2, Pi.zero_apply, zero_add]; exact hg
  | succ N ih =>
    have hp : prevImpl_2 γ (pairIdentity_3 γ e N) i ≤ prevImpl_2 γ (pairIdentity_3 γ e N) (i + 1) + max γ 0 := by
      rw [prevIdentity]
      cases i with
      | zero => rw [prevEqMax]
      | succ k => rw [prevIdentity]; exact ih k
    have a1 := maxBound_145 hg (show (prevImpl_2 γ (pairIdentity_3 γ e N) i + pairIdentity_3 γ e N i) / 2 - e ≤
      (prevImpl_2 γ (pairIdentity_3 γ e N) (i + 1) + pairIdentity_3 γ e N (i + 1)) / 2 - e + max γ 0 by linarith [ih i])
    have a2 := maxBound_145 hg (show (pairIdentity_3 γ e N i + pairIdentity_3 γ e N (i + 1)) / 2 - e ≤
      (pairIdentity_3 γ e N (i + 1) + pairIdentity_3 γ e N (i + 1 + 1)) / 2 - e + max γ 0 by linarith [ih i, ih (i + 1)])
    rw [pairIdentityEqAevalIdentity]
    simp only [aevalIdentity_4, toNNRealInProof_2, toNNRealInProof_3]
    linarith

theorem pairIdentityBound {γ e : ℝ} (hγ : γ ≤ 1) (he : 0 ≤ e) (N i : ℕ) : pairIdentity_3 γ e N i ≤ N / 4 := by
  have h0 : ∀ N : ℕ, pairIdentity_3 γ e N 0 ≤ N / 4 := by
    intro N
    induction N with
    | zero => simp [pairIdentityEqZero_2]
    | succ N ih =>
      have n0 := pairIdentityNonneg γ e N 0
      have n1 := pairIdentityNonneg γ e N 1
      have a1 : pairIdentity_3 γ e N 1 ≤ pairIdentity_3 γ e N 0 := antitonePairIdentity he N (Nat.zero_le 1)
      have hg : max γ 0 ≤ 1 := max_le hγ zero_le_one
      have hg0 : 0 ≤ max γ 0 := le_max_right γ 0
      have b1Impl : toNNRealInProof_2 γ e (pairIdentity_3 γ e N) 0 ≤ (pairIdentity_3 γ e N 0 + max γ 0 + pairIdentity_3 γ e N 0) / 2 := by
        unfold toNNRealInProof_2; rw [prevEqMax]; exact max_le (by linarith) (by linarith)
      have b2Impl : toNNRealInProof_3 e (pairIdentity_3 γ e N) 0 ≤ (pairIdentity_3 γ e N 0 + pairIdentity_3 γ e N 1) / 2 := by
        show max ((pairIdentity_3 γ e N 0 + pairIdentity_3 γ e N 1) / 2 - e) 0 ≤ _
        exact max_le (by linarith) (by linarith)
      have ht : pairIdentity_3 γ e (N + 1) 0 = (toNNRealInProof_2 γ e (pairIdentity_3 γ e N) 0 + toNNRealInProof_3 e (pairIdentity_3 γ e N) 0) / 2 := by
        rw [pairIdentityEqAevalIdentity]; rfl
      rw [ht]
      push_cast
      linarith
  exact (antitonePairIdentity he N (Nat.zero_le i)).trans (h0 N)

theorem pairIdentityEqZero_4 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : pairIdentity_3 γ e N = 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pairIdentityEqAevalIdentity, ih]
    funext i
    have hg : max γ 0 = 0 := max_eq_right hγ
    have hp : prevImpl_2 γ (0 : ℕ → ℝ) i = 0 := by
      cases i with
      | zero => rw [prevEqMax, hg]; simp
      | succ k => rw [prevIdentity]; rfl
    have hx : max (((0 : ℝ) + 0) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    show (max ((prevImpl_2 γ 0 i + 0) / 2 - e) 0 + max ((0 + 0) / 2 - e) 0) / 2 = 0
    rw [hp, hx]
    norm_num

theorem measurableGtPairIdentity {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => pairIdentity_3 (γ μ) e N i := by
  induction N generalizing i with
  | zero => simp only [pairIdentityEqZero_2, Pi.zero_apply]; exact measurable_const
  | succ N ih =>
    have hp : Measurable fun μ => prevImpl_2 (γ μ) (pairIdentity_3 (γ μ) e N) i := by
      cases i with
      | zero => simp only [prevEqMax]; exact (ih 0).add (hγ.max measurable_const)
      | succ k => simp only [prevIdentity]; exact ih k
    have hx : Measurable fun μ => max ((prevImpl_2 (γ μ) (pairIdentity_3 (γ μ) e N) i + pairIdentity_3 (γ μ) e N i) / 2 - e) 0 :=
      (((hp.add (ih i)).div_const 2).sub_const e).max measurable_const
    have hy : Measurable fun μ => max ((pairIdentity_3 (γ μ) e N i + pairIdentity_3 (γ μ) e N (i + 1)) / 2 - e) 0 :=
      ((((ih i).add (ih (i + 1))).div_const 2).sub_const e).max measurable_const
    simp only [pairIdentityEqAevalIdentity, aevalIdentity_4, toNNRealInProof_2, toNNRealInProof_3]
    exact (hx.add hy).div_const 2

theorem pairIdentityIdentity_3 {γ : ℝ} (hγ : 0 ≤ γ) (N : ℕ) : pairIdentity_3 γ 0 N = fun i => γ * pairIdentity_3 1 0 N i := by
  induction N with
  | zero => funext i; simp [pairIdentityEqZero_2]
  | succ N ih => rw [pairIdentityEqAevalIdentity, pairIdentityEqAevalIdentity, ih]; funext i; exact sumGtIsomorphicEq hγ _ i

theorem pairIdentityBound_8 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : pairIdentity_3 γ e N i ≤ pairIdentity_3 γ 0 N i := by
  induction N generalizing i with
  | zero => simp [pairIdentityEqZero_2]
  | succ N ih =>
    rw [pairIdentityEqAevalIdentity, pairIdentityEqAevalIdentity]
    exact (aevalIdentityBound_19 he _ i).trans (aevalIdentityBound_4 ih i)

theorem pairIdentityBound_11 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : pairIdentity_3 γ 0 N i - e * N ≤ pairIdentity_3 γ e N i := by
  induction N generalizing i with
  | zero => simp [pairIdentityEqZero_2]
  | succ N ih =>
    have hc : 0 ≤ e * N := mul_nonneg he (Nat.cast_nonneg N)
    have h1 := aevalIdentityBound_20 (γ := γ) hc (pairIdentity_3 γ 0 N) i
    have h2 := aevalIdentityBound_4 (γ := γ) (e := 0) (om := fun k => pairIdentity_3 γ 0 N k - e * N) (vMembership_5 := pairIdentity_3 γ e N)
      (fun k => by show pairIdentity_3 γ 0 N k - e * N ≤ pairIdentity_3 γ e N k; linarith [ih k]) i
    have h3 := aevalIdentityBound_16 (γ := γ) he (pairIdentity_3 γ e N) i
    rw [pairIdentityEqAevalIdentity, pairIdentityEqAevalIdentity]
    push_cast
    linarith

theorem pairIdentityBound_7 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) (N i : ℕ) :
    γ * pairIdentity_3 1 0 N i - e * N ≤ pairIdentity_3 γ e N i ∧ pairIdentity_3 γ e N i ≤ γ * pairIdentity_3 1 0 N i := by
  have hs : pairIdentity_3 γ 0 N i = γ * pairIdentity_3 1 0 N i := by rw [pairIdentityIdentity_3 hγ N]
  exact ⟨hs ▸ pairIdentityBound_11 he N i, hs ▸ pairIdentityBound_8 he N i⟩

theorem prevMax {γ γ' D : ℝ} {om vMembership_5 : ℕ → ℝ} (h : ∀ i, |om i - vMembership_5 i| ≤ D) (i : ℕ) :
    |prevImpl_2 γ om i - prevImpl_2 γ' vMembership_5 i| ≤ D + |max γ 0 - max γ' 0| := by
  have hδ := abs_nonneg (max γ 0 - max γ' 0)
  cases i with
  | zero =>
    rw [prevEqMax, prevEqMax, show om 0 + max γ 0 - (vMembership_5 0 + max γ' 0) = (om 0 - vMembership_5 0) + (max γ 0 - max γ' 0) by ring]
    exact (abs_add_le _ _).trans (by linarith [h 0])
  | succ k => rw [prevIdentity, prevIdentity]; linarith [h k]

theorem aevalIdentityMax {γ γ' e D : ℝ} {om vMembership_5 : ℕ → ℝ} (h : ∀ i, |om i - vMembership_5 i| ≤ D) (i : ℕ) :
    |aevalIdentity_4 γ e om i - aevalIdentity_4 γ' e vMembership_5 i| ≤ D + |max γ 0 - max γ' 0| / 4 := by
  have hp := abs_le.1 (prevMax (γ := γ) (γ' := γ') h i)
  have h0 := abs_le.1 (h i)
  have h1 := abs_le.1 (h (i + 1))
  have m1 := (abs_max_sub_max_le_abs ((prevImpl_2 γ om i + om i) / 2 - e) ((prevImpl_2 γ' vMembership_5 i + vMembership_5 i) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ :
      |(prevImpl_2 γ om i + om i) / 2 - e - ((prevImpl_2 γ' vMembership_5 i + vMembership_5 i) / 2 - e)| ≤ D + |max γ 0 - max γ' 0| / 2)
  have prodEqMul := (abs_max_sub_max_le_abs ((om i + om (i + 1)) / 2 - e) ((vMembership_5 i + vMembership_5 (i + 1)) / 2 - e) 0).trans
    (abs_le.2 ⟨by linarith, by linarith⟩ : |(om i + om (i + 1)) / 2 - e - ((vMembership_5 i + vMembership_5 (i + 1)) / 2 - e)| ≤ D)
  have complexInProof_21 := abs_le.1 m1
  have complexInProof_20 := abs_le.1 prodEqMul
  simp only [aevalIdentity_4, toNNRealInProof_2, toNNRealInProof_3]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem pairIdentityMax {γ γ' e : ℝ} (he : 0 ≤ e) (N i : ℕ) :
    |pairIdentity_3 γ e N i - pairIdentity_3 γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| := by
  induction N generalizing i with
  | zero => simp [pairIdentityEqZero_2]
  | succ N ih =>
    rw [pairIdentityEqAevalIdentity, pairIdentityEqAevalIdentity]
    refine (aevalIdentityMax ih i).trans (le_of_eq ?_)
    push_cast
    ring

end ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory.BoundCondition
