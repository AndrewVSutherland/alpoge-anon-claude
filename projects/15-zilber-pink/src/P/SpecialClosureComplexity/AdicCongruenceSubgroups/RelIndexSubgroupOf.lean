import Mathlib
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.Val
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.MulAutConj
import P.SpecialClosureComplexity.AdicRootDecompositions.MatrixZMod
import P.SpecialClosureComplexity.AdicRootDecompositions.ToFunMapOne
import P.SpecialClosureComplexity.AdicRootDecompositions.Erase
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.FlipCondition

set_option autoImplicit false

namespace PureShimura.AdicIndexBounds
open Matrix
open L (MvPolynomialIsHomogeneousCondition)

section relIndexSubgroupOf_13
variable {Γ : Type} [Group Γ]

theorem relIndexDistinct (H H₀ L : Subgroup Γ) (s : Finset Γ)
    (hcov : ∀ g ∈ L, ∃ a ∈ s, a⁻¹ * g ∈ H₀) (hH : ∀ g ∈ L, ∀ g' ∈ L, g⁻¹ * g' ∈ H₀ → g⁻¹ * g' ∈ H) :
    H.relIndex L ≠ 0 ∧ H.relIndex L ≤ s.card := by
  classical
  let f : L ⧸ H.subgroupOf L → s := fun q =>
    ⟨(hcov _ (Quotient.out q).2).choose, (hcov _ (Quotient.out q).2).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    have e : (hcov _ (Quotient.out q₁).2).choose = (hcov _ (Quotient.out q₂).2).choose := congrArg Subtype.val h
    have h1 := (hcov _ (Quotient.out q₁).2).choose_spec.2
    have h2 := (hcov _ (Quotient.out q₂).2).choose_spec.2
    rw [e] at h1
    have h3 : ((Quotient.out q₁ : L) : Γ)⁻¹ * (Quotient.out q₂ : L) ∈ H₀ := by
      have := H₀.mul_mem (H₀.inv_mem h1) h2
      simpa [mul_assoc] using this
    have h4 := hH _ (Quotient.out q₁).2 _ (Quotient.out q₂).2 h3
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using h4)
  haveI : Finite (L ⧸ H.subgroupOf L) := Finite.of_injective f hf
  refine ⟨Subgroup.index_ne_zero_of_finite, ?_⟩
  have := Nat.card_le_card_of_injective f hf
  simpa [Subgroup.relIndex, Subgroup.index] using this

theorem ncardLeCard_4 {X ι : Type} (A : Set X) (s : Finset ι) (F : ι → X) (h : ∀ y ∈ A, ∃ a ∈ s, F a = y) :
    A.Finite ∧ A.ncard ≤ s.card := by
  classical
  have sub : A ⊆ F '' (s : Set ι) := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := h y hy
    exact ⟨a, ha, rfl⟩
  have fin : (F '' (s : Set ι)).Finite := s.finite_toSet.image F
  refine ⟨fin.subset sub, ?_⟩
  calc A.ncard ≤ (F '' (s : Set ι)).ncard := Set.ncard_le_ncard sub fin
    _ ≤ (s : Set ι).ncard := Set.ncard_image_le s.finite_toSet
    _ = s.card := Set.ncard_coe_finset s

def relIndexSubgroupOf {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (x : X) : Set X := {y | ∃ q ∈ Q, q • x = y}

theorem ncardEqMulAction {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (x : X) :
    (relIndexSubgroupOf Q x).ncard = (MulAction.stabilizer Γ x).relIndex Q := by
  have e1 : MulAction.stabilizer Q x = (MulAction.stabilizer Γ x).subgroupOf Q := by
    ext q
    simp [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  have e2 : MulAction.orbit Q x = relIndexSubgroupOf Q x := by
    ext y
    simp only [MulAction.mem_orbit_iff, relIndexSubgroupOf, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, q.2, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  rw [← e2, ← MulAction.index_stabilizer, e1]
  rfl

theorem kEqCard_2 {X α : Type} (P : Set α) (Y : Finset X) (φ : α → X) (hφ : ∀ k ∈ P, φ k ∈ Y)
    (R : α → α → Prop) (hrefl : ∀ k ∈ P, R k k) (hsymm : ∀ k ∈ P, ∀ k' ∈ P, R k k' → R k' k)
    (hsep : ∀ k ∈ P, ∀ k' ∈ P, φ k = φ k' → R k k') (N : ℕ)
    (hN : ∀ k' ∈ P, ∃ T : Finset X, T.card ≤ N ∧ ∀ k ∈ P, R k k' → φ k ∈ T)
    (hY : ∀ y ∈ Y, ∃ k ∈ P, φ k = y) :
    ∃ S : Finset α, (∀ k ∈ S, k ∈ P) ∧ (∀ k ∈ S, ∀ k' ∈ S, R k k' → k = k') ∧ Y.card ≤ N * S.card := by
  classical
  let Ind : Finset α → Prop := fun S => (∀ k ∈ S, k ∈ P) ∧ (∀ k ∈ S, ∀ k' ∈ S, R k k' → k = k')
  have bound : ∀ S, Ind S → S.card ≤ Y.card := by
    intro S hS
    refine Finset.card_le_card_of_injOn φ (fun k hk => hφ k (hS.1 k hk)) ?_
    intro k hk k' hk' h
    exact hS.2 k hk k' hk' (hsep k (hS.1 k hk) k' (hS.1 k' hk') h)
  let p : ℕ → Prop := fun m => ∃ S, Ind S ∧ S.card = m
  have p0 : p 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨S, hS, hc⟩ : ∃ S, Ind S ∧ S.card = Nat.findGreatest p Y.card :=
    Nat.findGreatest_spec (P := p) (Nat.zero_le _) p0
  refine ⟨S, hS.1, hS.2, ?_⟩
  have cover : ∀ k ∈ P, ∃ k' ∈ S, R k k' := by
    intro k hk
    by_contra hno
    push_neg at hno
    have hkS : k ∉ S := fun h => hno k h (hrefl k hk)
    have hI : Ind (insert k S) := by
      refine ⟨?_, ?_⟩
      · intro k₁ h₁
        rcases Finset.mem_insert.1 h₁ with rfl | h₁
        · exact hk
        · exact hS.1 k₁ h₁
      · intro k₁ h₁ k₂ h₂ hr
        rcases Finset.mem_insert.1 h₁ with e₁ | m₁ <;> rcases Finset.mem_insert.1 h₂ with e₂ | m₂
        · rw [e₁, e₂]
        · subst e₁; exact absurd hr (hno k₂ m₂)
        · subst e₂; exact absurd (hsymm k₁ (hS.1 k₁ m₁) k₂ hk hr) (hno k₁ m₁)
        · exact hS.2 k₁ m₁ k₂ m₂ hr
    have h1 : (insert k S).card = S.card + 1 := Finset.card_insert_of_notMem hkS
    have h2 : S.card + 1 ≤ Nat.findGreatest p Y.card := by
      apply Nat.le_findGreatest
      · rw [← h1]; exact bound _ hI
      · exact ⟨_, hI, h1⟩
    rw [← hc] at h2
    omega
  let T : α → Finset X := fun k' => if h : k' ∈ P then (hN k' h).choose else ∅
  have hT : ∀ k' ∈ S, (T k').card ≤ N := by
    intro k' hk'
    simp only [T, dif_pos (hS.1 k' hk')]
    exact (hN k' (hS.1 k' hk')).choose_spec.1
  have sub : Y ⊆ S.biUnion T := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := hY y hy
    obtain ⟨k', hk', hr⟩ := cover k hk
    refine Finset.mem_biUnion.2 ⟨k', hk', ?_⟩
    simp only [T, dif_pos (hS.1 k' hk')]
    exact (hN k' (hS.1 k' hk')).choose_spec.2 k hk hr
  calc Y.card ≤ (S.biUnion T).card := Finset.card_le_card sub
    _ ≤ ∑ k' ∈ S, (T k').card := Finset.card_biUnion_le
    _ ≤ ∑ cardCardUniv ∈ S, N := Finset.sum_le_sum hT
    _ = N * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem imageEqCard {X : Type} [DecidableEq X] (W : Finset X) (O : X → Finset X) (hO : ∀ y ∈ W, y ∈ O y ∧ O y ⊆ W)
    (hdis : ∀ y ∈ W, ∀ y' ∈ W, O y = O y' ∨ Disjoint (O y) (O y')) :
    ∑ o ∈ W.image O, o.card = W.card := by
  have e : (W.image O).biUnion id = W := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨o, ⟨y', hy', rfl⟩, hy⟩
      exact (hO y' hy').2 hy
    · intro hy
      exact ⟨O y, ⟨y, hy, rfl⟩, (hO y hy).1⟩
  rw [← Finset.card_biUnion]
  · exact congrArg Finset.card e
  · intro o₁ h₁ o₂ h₂ hNeInProof
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.1 h₂
    rcases hdis y₁ hy₁ y₂ hy₂ with h | h
    · exact absurd h hNeInProof
    · exact h

end relIndexSubgroupOf_13

section relIndexSubgroupOf_14
open Matrix

theorem powLeNorm_10 {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m) : ((l : ℝ) ^ m)⁻¹ ≤ ‖(3 : ℚ_[l])‖ := by
  have hl1Impl : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  by_cases hl : l = 3
  · subst hl
    have hm := h3 rfl
    have e : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
      have := Padic.norm_p (p := 3)
      simpa using this
    rw [e]
    push_cast
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) hm.ne')
  · have hnd : ¬ ((l : ℤ) ∣ 3) := by
      intro hd
      have : l ∣ 3 := by exact_mod_cast hd
      rcases (Nat.dvd_prime Nat.prime_three).1 this with h | h
      · exact (Fact.out : l.Prime).one_lt.ne' h
      · exact hl h
    have h1 : ¬ ‖((3 : ℤ) : ℚ_[l])‖ < 1 := fun h => hnd (Padic.norm_intCast_lt_one_iff.1 h)
    have h2 : (1 : ℝ) ≤ ‖(3 : ℚ_[l])‖ := by
      push_cast at h1
      exact not_lt.1 h1
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hl1Impl)).trans h2

theorem valuePos_102 {n : ℕ} (L : LieLattice n) {l : ℕ} [Fact l.Prime] {c β : ℕ} (h : SubringLamCondition L (subIffIdeal l) c ((l : ℝ) ^ β)) :
    l = 3 → 0 < β := by
  intro hl
  subst hl
  rcases Nat.eq_zero_or_pos β with h0 | h0
  · exfalso
    subst h0
    obtain ⟨hc, h1⟩ := h
    have hDetIdentity_29 : (isKillingDistinct L ℚ_[3]).det =
        Int.castRingHom ℚ_[3] ((Matrix.of fun i j => (L.c i * L.c j).trace : Matrix (Fin n) (Fin n) ℤ).det) := by
      rw [RingHom.map_det]
      congr 1
    have hd : ‖(isKillingDistinct L ℚ_[3]).det‖ ≤ 1 := by
      rw [hDetIdentity_29]
      exact Padic.norm_int_le_one _
    have hRangeNotMem : ((3 : ℕ) : ℤ) ^ 1 ∣ (((2 * c).factorial : ℕ) : ℤ) := by
      rw [pow_one]
      exact_mod_cast Nat.dvd_factorial (by norm_num) (by omega : 3 ≤ 2 * c)
    have hf := (Padic.norm_int_le_pow_iff_dvd (p := 3) (((2 * c).factorial : ℕ) : ℤ) 1).2 hRangeNotMem
    have hf' : ‖(((2 * c).factorial : ℕ) : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ := by
      simpa using hf
    have hvImpl : (subIffIdeal 3).ν (((2 * c).factorial : ℚ_[3]) * (isKillingDistinct L ℚ_[3]).det) ≤ (3 : ℝ)⁻¹ := by
      show ‖(((2 * c).factorial : ℚ_[3]) * (isKillingDistinct L ℚ_[3]).det)‖ ≤ (3 : ℝ)⁻¹
      rw [norm_mul]
      calc _ ≤ (3 : ℝ)⁻¹ * 1 := mul_le_mul hf' hd (norm_nonneg _) (by norm_num)
        _ = _ := mul_one _
    have : (1 : ℝ) ≤ (3 : ℝ)⁻¹ := by
      have h1Impl : (1 : ℝ) ≤ (subIffIdeal 3).ν (((2 * c).factorial : ℚ_[3]) * (isKillingDistinct L ℚ_[3]).det) := by
        simpa using h1
      exact h1Impl.trans hvImpl
    norm_num at this
  · exact h0

theorem matrixInProof_814 {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {A : Matrix (Fin n) (Fin n) K}
    (h : matrixInProof_25 v r A) (hr : r ≤ r') : matrixInProof_25 v r' A := fun i j => (h i j).trans hr

theorem subringInProof_365 {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {x : MatrixMvPolynomialCondition n K}
    (h : subringInProof v r x) (hr : r ≤ r') : subringInProof v r' x := fun i => (h i).trans hr

theorem subringInProof_383 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {x : MatrixMvPolynomialCondition n K}
    (h : subringInProof v r x) : subringInProof v r (-x) := fun i => by rw [Pi.neg_apply, AbsoluteValue.map_neg]; exact h i

theorem subringInProof_338 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {x y : MatrixMvPolynomialCondition n K}
    (h : subringInProof v r x) (h' : subringInProof v r y) : subringInProof v r (x - y) := by
  rw [sub_eq_add_neg]; exact h.add (subringInProof_383 h')

theorem matrixInProof_931 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {A B : Matrix (Fin n) (Fin n) K}
    (h : matrixInProof_25 v r A) (h' : matrixInProof_25 v r B) : matrixInProof_25 v r (A - B) := fun i => subringInProof_338 (h i) (h' i)

theorem subringInProof_436 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} (hr : 0 ≤ r) : subringInProof v r (0 : MatrixMvPolynomialCondition n K) :=
  fun i => by rw [Pi.zero_apply, map_zero]; exact hr

theorem mvPolynomialBound_58 {n : ℕ} (L : LieLattice n) {l : ℕ} [Fact l.Prime] {r r' : ℝ} (h : |r| ≤ |r'|) :
    mvPolynomialInProof_23 L (subIffIdeal l) r ≤ mvPolynomialInProof_23 L (subIffIdeal l) r' := by
  intro g hg
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, a2⟩, ⟨b1Impl, b2Impl⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, matrixInProof_814 a2 h⟩, ⟨b1Impl, matrixInProof_814 b2Impl h⟩⟩⟩

theorem submonoidMemUnitsIffLe {n : ℕ} (L : LieLattice n) {l : ℕ} [Fact l.Prime] (h' : MatrixMvPolynomialCondition n ℚ_[l]) {r r' : ℝ} (h : |r| ≤ |r'|) :
    intermediateFieldAlgebraicClosure L (subIffIdeal l) h' r ≤ intermediateFieldAlgebraicClosure L (subIffIdeal l) h' r' := by
  intro g hg
  obtain ⟨⟨a1, a2⟩, ⟨b1Impl, b2Impl⟩⟩ := (Submonoid.mem_units_iff _ _).1 hg
  refine (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, fun i x m s p q => ?_⟩, ⟨b1Impl, fun i x m s p q => ?_⟩⟩
  · obtain ⟨y, y1Impl, y2, hRLeY⟩ := a2 i x m s p q
    exact ⟨y, y1Impl, y2, subringInProof_365 hRLeY (mul_le_mul_of_nonneg_right h p)⟩
  · obtain ⟨y, y1Impl, y2, hRLeY⟩ := b2Impl i x m s p q
    exact ⟨y, y1Impl, y2, subringInProof_365 hRLeY (mul_le_mul_of_nonneg_right h p)⟩

theorem endMemEigenspaceIffMem {n : ℕ} (L : LieLattice n) {K : Type} [Field K] {g : FlipCondition n K} {h : MatrixMvPolynomialCondition n K}
    (hc : g * ad L K h = ad L K h * g) (i : ℤ) : ∀ x ∈ lo L h i, g *ᵥ x ∈ lo L h i := by
  have hw : ∀ j, ∀ y ∈ wt L h j, g *ᵥ y ∈ wt L h j := by
    intro j y hy
    rw [wt, Module.End.mem_eigenspace_iff] at hy ⊢
    simp only [Matrix.mulVecLin_apply] at hy ⊢
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul]
  intro x hx
  have : lo L h i ≤ (lo L h i).comap g.mulVecLin := by
    refine iSup₂_le fun j hj => ?_
    intro y hy
    exact (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) (hw j y hy)
  exact this hx

theorem relIndexSubgroupOfMem {n : ℕ} (L : LieLattice n) {K : Type} [Field K] {g : FlipCondition n K} (hg : MvPolynomialIsHomogeneousCondition L g) {h : MatrixMvPolynomialCondition n K}
    (hh : g *ᵥ h = h) (i : ℤ) : ∀ x ∈ lo L h i, g *ᵥ x ∈ lo L h i := by
  have hc : g * ad L K h = ad L K h * g := by
    have := hg h
    rwa [hh] at this
  exact endMemEigenspaceIffMem L hc i

theorem gMembership_23 {n : ℕ} (L : LieLattice n) {l : ℕ} [Fact l.Prime] (h : MatrixMvPolynomialCondition n ℚ_[l]) (r : ℝ)
    (g : SubsemiringDepSubringCondition n l) (hG : g ∈ G L ℚ_[l]) (hf : g ∈ rangeIdentity_2 h) (i1Impl : matrixInProof_25 (subIffIdeal l) 1 g.1) (i2Impl : matrixInProof_25 (subIffIdeal l) 1 (g⁻¹).1) :
    g ∈ intermediateFieldAlgebraicClosure L (subIffIdeal l) h r := by
  obtain ⟨hH, _⟩ := Subgroup.mem_inf.1 hG
  obtain ⟨h1, h2⟩ := (Submonoid.mem_units_iff _ _).1 hH
  obtain ⟨f1, f2⟩ := (Submonoid.mem_units_iff _ _).1 hf
  refine (Submonoid.mem_units_iff _ _).2 ⟨⟨i1Impl, fun i x m s p q => ?_⟩, ⟨i2Impl, fun i x m s p q => ?_⟩⟩
  · refine ⟨g.1 *ᵥ x, relIndexSubgroupOfMem L h1 f1 i x m, ?_, ?_⟩
    · simpa using i1Impl.inlIdentity q zero_le_one p
    · rw [sub_self]; exact subringInProof_436 (by positivity)
  · refine ⟨(g⁻¹).1 *ᵥ x, relIndexSubgroupOfMem L h2 f2 i x m, ?_, ?_⟩
    · simpa using i2Impl.inlIdentity q zero_le_one p
    · rw [sub_self]; exact subringInProof_436 (by positivity)

theorem gMembership_18 {n : ℕ} {K : Type} [Field K] {S T : Set (FlipCondition n K)} (hST : T ⊆ S) {g : GL (Fin n) K}
    (hg : g ∈ comapIffValuation_2 S) : g ∈ comapIffValuation_2 T := by
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hg
  exact (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.centralizer_le hST a, Submonoid.centralizer_le hST b⟩

theorem gMembership_32 {n : ℕ} {K : Type} [Field K] {p q : FlipCondition n K} {g : GL (Fin n) K}
    (hp : g ∈ comapIffValuation_2 {p}) (hq : g ∈ comapIffValuation_2 {q}) : g ∈ comapIffValuation_2 {p, q} := by
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hp
  obtain ⟨c, d⟩ := (Submonoid.mem_units_iff _ _).1 hq
  rw [Submonoid.mem_centralizer_iff] at a b c d
  refine (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩ <;> rw [Submonoid.mem_centralizer_iff] <;> intro z hz <;>
    rcases hz with rfl | rfl
  · exact a _ rfl
  · exact c _ rfl
  · exact b _ rfl
  · exact d _ rfl

theorem gMemMatrix_2 {n : ℕ} (L : LieLattice n) {l : ℕ} [Fact l.Prime] {g : SubsemiringDepSubringCondition n l} (hg : g ∈ subgroupInProof_7 L l) :
    g ∈ G L ℚ_[l] ∧ matrixInProof_25 (subIffIdeal l) 1 g.1 ∧ matrixInProof_25 (subIffIdeal l) 1 (g⁻¹).1 := by
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, _⟩, ⟨b1Impl, _⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact ⟨hG, a1, b1Impl⟩

theorem gMembership_33 {n : ℕ} (L : LieLattice n) {l : ℕ} [Fact l.Prime] {r : ℝ} {g : SubsemiringDepSubringCondition n l} (hg : g ∈ mvPolynomialInProof_23 L (subIffIdeal l) r) :
    g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hg).1

variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}

theorem valuePosOutLe (d : subInProof_13 L l c a β B δ w t) (C : ℕ) (hC : 1 ≤ C) : d.P C ≤ d.K' := by
  have hβ := valuePos_102 L d.ok.1
  have hAlgebraMapNeZero : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hl1Impl : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  intro g hg
  obtain ⟨h1, hSubgroupMemInf⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
  obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
  obtain ⟨hKr, _⟩ := Subgroup.mem_inf.1 h3
  refine Subgroup.mem_inf.2 ⟨mvPolynomialBound_58 L ?_ hKr, submonoidMemUnitsIffLe L _ ?_ hSubgroupMemInf⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact powLeNorm_10 _ fun h => Nat.mul_pos (by omega) (hβ h)
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hl1Impl (by omega))

theorem mvPolynomialBound_21 (d : subInProof_13 L l c a β B δ w t) (m : ℕ) (hm : a ≤ m) :
    mvPolynomialInProof_23 L (subIffIdeal l) ((l : ℝ) ^ m)⁻¹ ≤ d.K' := by
  have hAlgebraMapNeZero : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hl1Impl : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have ha := d.ok.2
  have aevalMemSubmodule : |((l : ℝ) ^ m)⁻¹| ≤ |((l : ℝ) ^ a)⁻¹| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hl1Impl hm)
  intro g hg
  refine Subgroup.mem_inf.2 ⟨mvPolynomialBound_58 L ?_ hg, ?_⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact powLeNorm_10 _ fun _ => by omega
  · obtain ⟨_, hu⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨⟨a1, a2⟩, ⟨b1Impl, b2Impl⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
    refine (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, fun i x valuationBound s p q => ⟨x, valuationBound, q, ?_⟩⟩, ⟨b1Impl, fun i x valuationBound s p q => ⟨x, valuationBound, q, ?_⟩⟩⟩
    · have := a2.inlIdentity q (abs_nonneg _) p
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact subringInProof_365 this (mul_le_mul_of_nonneg_right aevalMemSubmodule p)
    · have := b2Impl.inlIdentity q (abs_nonneg _) p
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact subringInProof_365 this (mul_le_mul_of_nonneg_right aevalMemSubmodule p)

theorem kMembership_14 (d : subInProof_13 L l c a β B δ w t) (hB : B) (C : ℕ) (k : SubsemiringDepSubringCondition n l) (hk3 : k ∈ subgroupInProof_7 L l)
    (realInProof_40 : k ∈ comapIffValuation_2 {δ.1, w.1}) (hMulNonneg : k ∈ mvPolynomialInProof_23 L (subIffIdeal l) ((l : ℝ) ^ (C * β))⁻¹) : k ∈ d.P C := by
  obtain ⟨hKMembership_2, i1Impl, i2Impl⟩ := gMemMatrix_2 L hk3
  have hd : k ∈ comapIffValuation_2 {δ.1} := gMembership_18 (by simp) realInProof_40
  have hw : k ∈ comapIffValuation_2 {w.1} := gMembership_18 (by simp) realInProof_40
  obtain ⟨_, hw2Impl, hPowIdentity_11⟩ := d.ww.2.2 k hKMembership_2
  obtain ⟨baseSuppIdentity, hSubgroupMemInf_2⟩ := Subgroup.mem_inf.1 (hw2Impl hd)
  have he : k ∈ comapIffValuation_2 {d.e} := hPowIdentity_11 hB (Subgroup.mem_inf.2 ⟨hw, baseSuppIdentity⟩)
  have hx : d.x - d.e *ᵥ d.x = 0 := by rw [(d.ty.1.two hB).1, sub_self]
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2
    ⟨hMulNonneg, gMembership_32 he hw⟩, ?_⟩, gMembership_23 L _ _ k hKMembership_2 baseSuppIdentity i1Impl i2Impl⟩, gMembership_23 L _ _ k hKMembership_2 hSubgroupMemInf_2 i1Impl i2Impl⟩
  rw [hx]
  exact (Submonoid.mem_units_iff _ _).2 ⟨Matrix.mulVec_zero _, Matrix.mulVec_zero _⟩

end relIndexSubgroupOf_14

section relIndexSubgroupOf_17
open Matrix

theorem aEqB_150 {n : ℕ} {K : Type} [Field K] {A B : FlipCondition n K} (h : ∀ u, A *ᵥ u = B *ᵥ u) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun u => by simpa [Matrix.toLin'_apply] using h u)

theorem subIdentity_343 {n : ℕ} (L : LieLattice n) {K : Type} [Field K] (x y : MatrixMvPolynomialCondition n K) :
    ad L K (x - y) = ad L K x - ad L K y := by
  simp only [ad, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem valueEqZero_1427 {n : ℕ} (L : LieLattice n) {K : Type} [Field K] : ad L K (0 : MatrixMvPolynomialCondition n K) = 0 := by
  simp [ad]

theorem mulIdentity_1474 {n : ℕ} (L : LieLattice n) {K : Type} [Field K] {z : FlipCondition n K} (hz : z ∈ cenImpl L K) (y : MatrixMvPolynomialCondition n K) :
    ad L K (z *ᵥ y) = z * ad L K y := by
  apply aEqB_150
  intro u
  calc ad L K (z *ᵥ y) *ᵥ u = -(ad L K u *ᵥ (z *ᵥ y)) := PureShimura.L.mulVecDotProductEq (L := L) _ _
    _ = -((ad L K u * z) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = -((z * ad L K u) *ᵥ y) := by rw [hz u]
    _ = -(z *ᵥ (ad L K u *ᵥ y)) := by rw [Matrix.mulVec_mulVec]
    _ = -(z *ᵥ (-(ad L K y *ᵥ u))) := by rw [PureShimura.L.mulVecDotProductEq (L := L) u y]
    _ = (z * ad L K y) *ᵥ u := by rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem disjointInProof_17 {n : ℕ} (L : LieLattice n) {l : ℕ} [Fact l.Prime] (h : MatrixMvPolynomialCondition n ℚ_[l]) {i : ℤ} (hi : i < 0) :
    Disjoint (wt L h 0) (lo L h i) := by
  have ind := Module.End.eigenspaces_iSupIndep (ad L ℚ_[l] h).mulVecLin
  have d0 := ind.disjoint_biSup (x := (0 : ℚ_[l])) (y := {μ | μ ≠ 0}) (by simp)
  have e0 : wt L h 0 = Module.End.eigenspace (ad L ℚ_[l] h).mulVecLin (0 : ℚ_[l]) := by
    simp [wt]
  rw [e0]
  refine d0.mono_right (iSup₂_le fun j hj => ?_)
  have hj0 : ((j : ℤ) : ℚ_[l]) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  exact le_iSup₂ (f := fun μ (_ : μ ∈ {μ : ℚ_[l] | μ ≠ 0}) => Module.End.eigenspace (ad L ℚ_[l] h).mulVecLin μ) _ hj0

theorem mulIdentity_1490 {n : ℕ} (L : LieLattice n) {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K)
    {z : FlipCondition n K} (hz : z ∈ cenImpl L K) : g.1 * z = z * g.1 ∧ (g⁻¹).1 * z = z * (g⁻¹).1 := by
  obtain ⟨_, hc⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hc
  rw [Submonoid.mem_centralizer_iff] at a b
  exact ⟨(a z hz).symm, (b z hz).symm⟩

variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}

theorem mulIdentity_1120 (d : subInProof_13 L l c a β B δ w t) :
    ad L ℚ_[l] d.x * (1 - d.e₁) = 0 ∧ ad L ℚ_[l] d.h' * d.e₁ = 0 ∧ d.e₁ * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * d.e₁ := by
  obtain ⟨ce, eeImpl, _, ex, submoduleGt_4⟩ := d.cut
  have c1 : ad L ℚ_[l] d.x = d.e₁ * ad L ℚ_[l] d.x := by
    conv_lhs => rw [← ex]
    exact mulIdentity_1474 L ce _
  have c2 : d.e₁ * ad L ℚ_[l] d.h' = 0 := by
    rw [← mulIdentity_1474 L ce, submoduleGt_4, valueEqZero_1427]
  refine ⟨?_, ?_, ce _⟩
  · rw [c1, ce, mul_assoc, mul_sub, mul_one, eeImpl, sub_self, mul_zero]
  · rw [← ce, c2]

theorem mulIdentity_1101 (d : subInProof_13 L l c a β B δ w t) (hB : B) :
    t.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (t⁻¹).1 * (1 - d.e₁) = 1 - d.e₁ := by
  have h1 : t.1 * (1 - d.e₁) = 1 - d.e₁ := by
    apply aEqB_150
    intro u
    rw [← Matrix.mulVec_mulVec, show (t : FlipCondition n ℚ_[l]) = d.t₀.1 from congrArg Units.val (d.tt.2.1 hB)]
    have hw : (1 - d.e₁) *ᵥ u ∈ wt L d.x 0 := by
      rw [wt, Module.End.mem_eigenspace_iff]
      simp only [Matrix.mulVecLin_apply, Int.cast_zero, zero_smul]
      rw [Matrix.mulVec_mulVec, (mulIdentity_1120 d).1, Matrix.zero_mulVec]
    rw [d.tt.2.2 0 _ hw]
    simp
  refine ⟨h1, ?_⟩
  calc (t⁻¹).1 * (1 - d.e₁) = (t⁻¹).1 * (t.1 * (1 - d.e₁)) := by rw [h1]
    _ = 1 - d.e₁ := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem subringMembership_110 (d : subInProof_13 L l c a β B δ w t) (C : ℕ) (hC : 1 ≤ C) (q p : FlipCondition n ℚ_[l])
    (hpe : p * d.e₁ = d.e₁ * p) (hpq : p * (1 - d.e₁) = q * (1 - d.e₁)) (hp1 : matrixInProof_25 (subIffIdeal l) 1 p)
    (hq : ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → subringInProof (subIffIdeal l) s x →
      ∃ y ∈ lo L d.h' i, subringInProof (subIffIdeal l) s y ∧ subringInProof (subIffIdeal l) (|((l : ℝ) ^ (a + C * β))⁻¹| * s) (q *ᵥ x - y)) :
    ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → subringInProof (subIffIdeal l) s x →
      ∃ y ∈ lo L d.h' i, subringInProof (subIffIdeal l) s y ∧ subringInProof (subIffIdeal l) (|((l : ℝ) ^ a)⁻¹| * s) (p *ᵥ x - y) := by
  intro i x hx s hs hxs
  have hAlgebraMapNeZero : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hl1Impl : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  obtain ⟨_, hMulIdentity_536, ce⟩ := mulIdentity_1120 d
  have E1Impl : matrixInProof_25 (subIffIdeal l) ((l : ℝ) ^ β) (1 - d.e₁) := matrixInProof_931 (matrixInProof_814 matrixMatrix_2 (one_le_pow₀ hl1Impl)) d.valuationLePow.2.2.1
  have c1 : (1 - d.e₁) * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * (1 - d.e₁) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ce]
  have hx₁ : (1 - d.e₁) *ᵥ x ∈ lo L d.h' i := endMemEigenspaceIffMem L c1 i x hx
  have hSubringEqInlIdentity_2 : subringInProof (subIffIdeal l) ((l : ℝ) ^ β * s) ((1 - d.e₁) *ᵥ x) := E1Impl.inlIdentity hxs (by positivity) hs
  obtain ⟨y₁, hy₁, _, hRelIndexSubgroupOf_6⟩ := hq i _ hx₁ _ (by positivity) hSubringEqInlIdentity_2
  have key : |((l : ℝ) ^ (a + C * β))⁻¹| * ((l : ℝ) ^ β * s) ≤ ((l : ℝ) ^ a)⁻¹ * s := by
    rw [abs_of_nonneg (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hs
    rw [pow_add, mul_inv, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact pow_le_pow_right₀ hl1Impl (by nlinarith)
  have hq₁ : q *ᵥ ((1 - d.e₁) *ᵥ x) = p *ᵥ x - d.e₁ *ᵥ (p *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← hpq, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hpe]
  refine ⟨p *ᵥ x - (q *ᵥ ((1 - d.e₁) *ᵥ x) - y₁), ?_, ?_, ?_⟩
  · have e : p *ᵥ x - (q *ᵥ ((1 - d.e₁) *ᵥ x) - y₁) = d.e₁ *ᵥ (p *ᵥ x) + y₁ := by
      rw [hq₁]; abel
    rw [e]
    refine add_mem ?_ hy₁
    have finsuppStrictBound : ∀ z, d.e₁ *ᵥ z ∈ wt L d.h' 0 := by
      intro z
      rw [wt, Module.End.mem_eigenspace_iff]
      simp only [Matrix.mulVecLin_apply, Int.cast_zero, zero_smul]
      rw [Matrix.mulVec_mulVec, hMulIdentity_536, Matrix.zero_mulVec]
    by_cases hi : 0 ≤ i
    · exact (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L d.h' j) 0 hi) (finsuppStrictBound _)
    · have m1 : d.e₁ *ᵥ x ∈ lo L d.h' i := endMemEigenspaceIffMem L ce i x hx
      have h0 : d.e₁ *ᵥ x = 0 :=
        (Submodule.disjoint_def.1 (disjointInProof_17 L d.h' (by omega : i < 0))) _ (finsuppStrictBound x) m1
      have : d.e₁ *ᵥ (p *ᵥ x) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hpe, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rw [this]
      exact zero_mem _
  · refine subringInProof_338 (by simpa using hp1.inlIdentity hxs zero_le_one hs) (subringInProof_365 hRelIndexSubgroupOf_6 (key.trans ?_))
    exact mul_le_of_le_one_left hs (inv_le_one_of_one_le₀ (one_le_pow₀ hl1Impl))
  · rw [sub_sub_cancel]
    refine subringInProof_365 hRelIndexSubgroupOf_6 (key.trans ?_)
    rw [abs_of_nonneg (by positivity)]

theorem mulMembership_22 (d : subInProof_13 L l c a β B δ w t) (hB : B) (C : ℕ) (hC : 1 ≤ C) (q : SubsemiringDepSubringCondition n l) (hq : q ∈ d.P C)
    (h3 : t⁻¹ * q * t ∈ subgroupInProof_7 L l) : t⁻¹ * q * t ∈ d.K' := by
  obtain ⟨resInProof_17, i1Impl, i2Impl⟩ := gMemMatrix_2 L h3
  have realInProof_49 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 d.tt.1).1
  obtain ⟨h1, hKpImpl⟩ := Subgroup.mem_inf.1 hq
  have hQBound_3 : q ∈ G L ℚ_[l] := by
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h3Impl, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨h4, _⟩ := Subgroup.mem_inf.1 h3Impl
    exact gMembership_33 L h4
  obtain ⟨⟨_, q2Impl⟩, ⟨_, q3Impl⟩⟩ := (Submonoid.mem_units_iff _ _).1 hKpImpl
  obtain ⟨hMulIdentity_538, hMulIdentity_537⟩ := mulIdentity_1101 d hB
  obtain ⟨hMulIdentityCut_2, hMulIdentityCut_3⟩ := mulIdentity_1490 L hQBound_3 d.cut.1
  obtain ⟨hMulIdentityCut, valuationLeOne_38⟩ := mulIdentity_1490 L resInProof_17 d.cut.1
  have mvPolynomialNeAeval : ∀ M : FlipCondition n ℚ_[l], M * d.e₁ = d.e₁ * M → M * (1 - d.e₁) = (1 - d.e₁) * M := by
    intro M hM
    rw [mul_sub, sub_mul, mul_one, one_mul, hM]
  refine Subgroup.mem_inf.2 ⟨h3, (Submonoid.mem_units_iff _ _).2 ⟨⟨i1Impl, ?_⟩, ⟨i2Impl, ?_⟩⟩⟩
  · refine subringMembership_110 d C hC q.1 _ hMulIdentityCut ?_ i1Impl q2Impl
    rw [Units.val_mul, Units.val_mul, mul_assoc, hMulIdentity_538, mul_assoc, mvPolynomialNeAeval _ hMulIdentityCut_2, ← mul_assoc, hMulIdentity_537]
  · have e : (t⁻¹ * q * t)⁻¹ = t⁻¹ * q⁻¹ * t := by group
    rw [e] at i2Impl valuationLeOne_38 ⊢
    refine subringMembership_110 d C hC (q⁻¹).1 _ valuationLeOne_38 ?_ i2Impl q3Impl
    rw [Units.val_mul, Units.val_mul, mul_assoc, hMulIdentity_538, mul_assoc, mvPolynomialNeAeval _ hMulIdentityCut_3, ← mul_assoc, hMulIdentity_537]

end relIndexSubgroupOf_17

section relIndexSubgroupOf_10
open Matrix

theorem matrixInProof_533 {n : ℕ} (L : LieLattice n) {l : ℕ} [Fact l.Prime] (x : MatrixMvPolynomialCondition n ℚ_[l]) (hx : Zd L 2 x)
    (M : FlipCondition n ℚ_[l]) (lam : ℤ → ℚ_[l]) (hM : ∀ i, ∀ y ∈ wt L x i, M *ᵥ y = lam i • y)
    (π : ℤ → FlipCondition n ℚ_[l])
    (hπ : ∀ i j, ∀ y ∈ wt L x j, (j ∈ ({i} : Set ℤ) → π i *ᵥ y = y) ∧ (j ∉ ({i} : Set ℤ) → π i *ᵥ y = 0))
    (R B₀ : ℝ) (hR : ∀ i : ℤ, -2 ≤ i → i ≤ 2 → ‖lam i‖ ≤ R) (hB : ∀ i, matrixInProof_25 (subIffIdeal l) B₀ (π i))
    (hR0Impl : 0 ≤ R) (hB0 : 0 ≤ B₀) : matrixInProof_25 (subIffIdeal l) (R * B₀) M := by
  have hx' : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L x i) = ⊤ := hx
  let T : FlipCondition n ℚ_[l] := ∑ i ∈ Finset.Icc (-2 : ℤ) 2, lam i • π i
  have hT : ∀ j ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), ∀ y ∈ wt L x j, T *ᵥ y = lam j • y := by
    intro j hj y hy
    simp only [T, Matrix.sum_mulVec, Matrix.smul_mulVec]
    rw [Finset.sum_eq_single j]
    · rw [(hπ j j y hy).1 rfl]
    · intro i _ hij
      rw [(hπ i j y hy).2 (by simpa using fun h => hij h.symm), smul_zero]
    · intro hj'
      exfalso
      apply hj'
      simp only [Set.mem_Icc] at hj
      simp only [Finset.mem_Icc]
      push_cast at hj
      omega
  have key : ∀ j ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L x j ≤ LinearMap.ker (M.mulVecLin - T.mulVecLin) := by
    intro j hj y hy
    simp [LinearMap.mem_ker, hM j y hy, hT j hj y hy]
  have hle := iSup₂_le key
  rw [hx'] at hle
  have hallImpl : M = T := aEqB_150 fun y => by
    have := hle (Submodule.mem_top (x := y))
    simpa [LinearMap.mem_ker, sub_eq_zero] using this
  rw [hallImpl]
  intro p q
  show (subIffIdeal l).ν ((∑ i ∈ Finset.Icc (-2 : ℤ) 2, lam i • π i) p q) ≤ R * B₀
  rw [Matrix.sum_apply]
  refine logBound_12 _ (mul_nonneg hR0Impl hB0) fun i hi => ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  exact mul_le_mul (hR i h1 h2) (hB i p q) (AbsoluteValue.nonneg _ _) hR0Impl

theorem lamIdentity_42 {n : ℕ} {K : Type} [Field K] {M : GL (Fin n) K} {y : MatrixMvPolynomialCondition n K} {lam : K} (hlam : lam ≠ 0)
    (h : M.1 *ᵥ y = lam • y) : (M⁻¹).1 *ᵥ y = lam⁻¹ • y := by
  have e : (M⁻¹).1 *ᵥ (M.1 *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul] at e
  calc (M⁻¹).1 *ᵥ y = lam⁻¹ • (lam • ((M⁻¹).1 *ᵥ y)) := by rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]
    _ = lam⁻¹ • y := by rw [e]

theorem existsPrime_6 (secInProof_7 : FinrankValuationConditionCondition) (c : ℕ) : ∃ RangeStepCondition_2 : ℕ, ∀ (n : ℕ) (L : LieLattice n) (l : ℕ) [Fact l.Prime] (a β : ℕ) (B : Prop)
    (δ w t : SubsemiringDepSubringCondition n l) (d : subInProof_13 L l c a β B δ w t), B → Bd (subIffIdeal l) ((l : ℝ) ^ (2 * a + RangeStepCondition_2 * β)) t := by
  obtain ⟨RangeStepCondition_2, hG⟩ := secInProof_7 c
  refine ⟨RangeStepCondition_2, fun n L l _ a β B δ w t d hB => ?_⟩
  have hAlgebraMapNeZero : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hl1Impl : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hlq : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hc2Impl : 2 ≤ c := by have := d.ok.1.1; omega
  have hAdjoinMembership_4 := hG n L ℚ_[l] (subIffIdeal l) ((l : ℝ) ^ β) d.ok.1
  have hx2 : Zd L 2 d.x := d.ty.1.cardIdentityEqZero.2.1
  have hxc : Zd L c d.x := by
    have h2 : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L d.x i) = ⊤ := hx2
    show (⨆ i ∈ Set.Icc (-(c : ℤ)) (c : ℤ), wt L d.x i) = ⊤
    refine eq_top_iff.2 (h2.symm.le.trans (biSup_mono fun i hi => ?_))
    simp only [Set.mem_Icc] at hi ⊢
    push_cast at hi
    omega
  have hxb : subringInProof (subIffIdeal l) ((l : ℝ) ^ β) d.x := d.valuationLePow.1 d.x (by simp)
  choose π _ matrixInProof_956 hπ using fun i : ℤ => hAdjoinMembership_4 d.x hxc hxb {i}
  have hB0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ RangeStepCondition_2 := by positivity
  have hR0Impl : (0 : ℝ) ≤ (l : ℝ) ^ (2 * a) := by positivity
  have e2 : ((l : ℝ) ^ (2 * a + RangeStepCondition_2 * β)) = (l : ℝ) ^ (2 * a) * ((l : ℝ) ^ β) ^ RangeStepCondition_2 := by
    rw [← pow_mul, ← pow_add, mul_comm β RangeStepCondition_2]
  rw [d.tt.2.1 hB, e2]
  refine ⟨matrixInProof_533 L d.x hx2 d.t₀.1 (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) d.tt.2.2 π hπ _ _ ?_ matrixInProof_956 hR0Impl hB0,
    matrixInProof_533 L d.x hx2 (d.t₀⁻¹).1 (fun i => ((l : ℚ_[l]) ^ ((a : ℤ) * i))⁻¹) ?_ π hπ _ _ ?_ matrixInProof_956 hR0Impl hB0⟩
  · intro i h1 _
    rw [Padic.norm_p_zpow, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ hl1Impl (by push_cast; nlinarith)
  · intro i y hy
    exact lamIdentity_42 (zpow_ne_zero _ hlq) (d.tt.2.2 i y hy)
  · intro i _ h2
    rw [norm_inv, Padic.norm_p_zpow, ← _root_.zpow_neg, neg_neg, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ hl1Impl (by push_cast; nlinarith)

end relIndexSubgroupOf_10

section relIndexSubgroupOf_9
open Matrix

theorem uMemSubgroup {n : ℕ} (L : LieLattice n) {K : Type} [Field K] [CharZero K] (v : Val K) {c : ℕ}
    {V : Submodule K (MatrixMvPolynomialCondition n K)} {h : MatrixMvPolynomialCondition n K} {r : ℝ} {u : GL (Fin n) K} (hu : subfieldInProof_2 L v c V h r u) : u ∈ subgroupInProof_27 L K := by
  obtain ⟨s, _, rfl, hs⟩ := hu
  refine (subgroupInProof_27 L K).list_prod_mem fun g hg => Subgroup.subset_closure ?_
  obtain ⟨y, _, _, hy⟩ := hs g hg
  exact ⟨y, hy⟩

theorem mulMemSubgroup_2 {n : ℕ} (L : LieLattice n) {K : Type} [Field K] [CharZero K]
    (hE : ∀ y g (k : GL (Fin n) K), matrixInProof_7 L y g → MvPolynomialIsHomogeneousCondition L k.1 → matrixInProof_7 L (k.1 *ᵥ y) (k * g * k⁻¹))
    (m : GL (Fin n) K) (hm : MvPolynomialIsHomogeneousCondition L m.1) : ∀ g ∈ subgroupInProof_27 L K, m * g * m⁻¹ ∈ subgroupInProof_27 L K := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy⟩ := hx
    exact Subgroup.subset_closure ⟨_, hE y x m hy hm⟩
  | one => simp only [mul_one, mul_inv_cancel]; exact one_mem _
  | mul x y _ _ hx hy =>
    have e : m * (x * y) * m⁻¹ = (m * x * m⁻¹) * (m * y * m⁻¹) := by group
    rw [e]
    exact mul_mem hx hy
  | inv x _ hx =>
    have e : m * x⁻¹ * m⁻¹ = (m * x * m⁻¹)⁻¹ := by group
    rw [e]
    exact inv_mem hx

theorem submonoidMemUnitsIff_2 {n : ℕ} (L : LieLattice n) {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K) : MvPolynomialIsHomogeneousCondition L g.1 :=
  ((Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hg).1).1

end relIndexSubgroupOf_9

section relIndexSubgroupOf_11
variable {Γ : Type} [Group Γ]

theorem relIndexIdentity_4 (A BsImpl L : Subgroup Γ) (hL : L ≤ A) : (A ⊓ BsImpl).relIndex L = BsImpl.relIndex L := by
  rw [← Subgroup.relIndex_inf_mul_relIndex A BsImpl L, Subgroup.relIndex_eq_one.2 (inf_le_right.trans hL), one_mul]

theorem iffHqMulMem {X : Type} [MulAction Γ X] (Q : Subgroup Γ) {y z : X} (h : z ∈ relIndexSubgroupOf Q y) :
    ∀ w, w ∈ relIndexSubgroupOf Q z ↔ w ∈ relIndexSubgroupOf Q y := by
  obtain ⟨q, hq, rfl⟩ := h
  intro w
  constructor
  · rintro ⟨q', hq', rfl⟩
    exact ⟨q' * q, Q.mul_mem hq' hq, by rw [mul_smul]⟩
  · rintro ⟨q', hq', rfl⟩
    exact ⟨q' * q⁻¹, Q.mul_mem hq' (Q.inv_mem hq), by rw [mul_smul, inv_smul_smul]⟩

theorem yMembership_30 {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (y : X) : y ∈ relIndexSubgroupOf Q y :=
  ⟨1, Q.one_mem, one_smul _ _⟩

theorem kEqCard (H subgroupInProof_7 ZsImpl subgroupSubgroup_2 P subgroupSubgroup_3 : Subgroup Γ) (t : Γ) (ValuationCondition : Γ → Prop) (R : Γ → Γ → Prop)
    (A GaussianRealDistCondition mulIdentityEqMatrix AlgebraicNumbersIsCMCondition_2 submoduleMatrix : ℕ) (hA : 0 < A)
    (hHK : H ≤ subgroupInProof_7) (coeffInProof_61 : P ≤ H) (hTMembership_3 : t ∈ ZsImpl) (hSubgroupBound : subgroupSubgroup_2 ≤ subgroupInProof_7) (hLe_135 : subgroupSubgroup_2 ≤ ZsImpl)
    (hGMembership : ∀ g ∈ subgroupInProof_7, g ∈ ZsImpl → g ∈ subgroupSubgroup_2)
    (hdec : ∀ k ∈ P, ∃ m ∈ subgroupSubgroup_2, ∃ u, ValuationCondition u ∧ (m * u * t)⁻¹ * (k * t) ∈ H)
    (hgu : ∀ u, ValuationCondition u → u ∈ subgroupSubgroup_3) (hconj : ∀ m ∈ subgroupSubgroup_2, ∀ g ∈ subgroupSubgroup_3, m * g * m⁻¹ ∈ subgroupSubgroup_3)
    (valuationCondition_99 : ∀ u, ValuationCondition u →
      A ≤ GaussianRealDistCondition * subgroupInProof_7.relIndex (ZsImpl ⊓ MulAction.stabilizer Γ ((u * t : Γ) : Γ ⧸ H)) ∧
      (subgroupSubgroup_2.map (MulAut.conj t).toMonoidHom).relIndex (ZsImpl ⊓ MulAction.stabilizer Γ ((u * t : Γ) : Γ ⧸ H)) ≤ mulIdentityEqMatrix)
    (hRelIndexDistinct : ∀ S : Subgroup Γ, S ≤ ZsImpl → subgroupSubgroup_2.relIndex S ≠ 0 → S.relIndex subgroupSubgroup_2 ≠ 0 →
      S.relIndex (subgroupSubgroup_2.map (MulAut.conj t).toMonoidHom) ≠ 0 ∧
      S.relIndex (subgroupSubgroup_2.map (MulAut.conj t).toMonoidHom) * subgroupSubgroup_2.relIndex S =
        S.relIndex subgroupSubgroup_2 * (subgroupSubgroup_2.map (MulAut.conj t).toMonoidHom).relIndex S)
    (Y : Finset (Γ ⧸ H)) (hY : ∀ y, y ∈ Y ↔ ∃ k ∈ P, ((k * t : Γ) : Γ ⧸ H) = y)
    (s4Impl : Finset Γ) (hCardBound_20 : s4Impl.card ≤ AlgebraicNumbersIsCMCondition_2) (hSBound_4 : ∀ a ∈ s4Impl, a ∈ subgroupSubgroup_2) (hMulMembership_4 : ∀ m ∈ subgroupSubgroup_2, ∃ a ∈ s4Impl, a⁻¹ * m ∈ P)
    (hrefl : ∀ k ∈ P, R k k) (hsymm : ∀ k ∈ P, ∀ k' ∈ P, R k k' → R k' k)
    (hsep : ∀ k ∈ P, ∀ k' ∈ P, ((k * t : Γ) : Γ ⧸ H) = ((k' * t : Γ) : Γ ⧸ H) → R k k')
    (hN1 : ∀ k' ∈ P, ∃ T : Finset (Γ ⧸ H), T.card ≤ submoduleMatrix ∧ ∀ k ∈ P, R k k' → ((k * t : Γ) : Γ ⧸ H) ∈ T)
    (hspImpl : ∀ k ∈ P, ∃ g ∈ subgroupSubgroup_3, t⁻¹ * g * k * t ∈ H) :
    ∃ V : Finset (Γ ⧸ H), ∃ S : Finset Γ, (∀ k ∈ subgroupSubgroup_2, ∀ o ∈ V, k • o ∈ V) ∧
      (∀ k ∈ P, ∃ z ∈ ZsImpl, ((z⁻¹ * k * t : Γ) : Γ ⧸ H) ∈ V ∧ ∃ g ∈ subgroupSubgroup_3, z⁻¹ * g * k * t ∈ subgroupInProof_7) ∧
      (∀ k ∈ S, k ∈ P ∧ (∃ g ∈ subgroupSubgroup_3, t⁻¹ * g * k * t ∈ H) ∧ ∀ k' ∈ S, R k k' → k = k') ∧
      V.card * A ≤ GaussianRealDistCondition * mulIdentityEqMatrix * AlgebraicNumbersIsCMCondition_2 * submoduleMatrix * S.card := by
  classical
  obtain ⟨S, hSP, hAlgebraicIndependentSubtype, hRangeIffAeval⟩ := kEqCard_2 (P : Set Γ) Y (fun k => ((k * t : Γ) : Γ ⧸ H))
    (fun k hk => (hY _).2 ⟨k, hk, rfl⟩) R hrefl hsymm hsep submoduleMatrix hN1 (fun y hy => (hY y).1 hy)
  let W : Finset (Γ ⧸ H) := (s4Impl ×ˢ Y).image (fun p => p.1 • p.2)
  have hWcImpl : W.card ≤ AlgebraicNumbersIsCMCondition_2 * Y.card := by
    calc W.card ≤ (s4Impl ×ˢ Y).card := Finset.card_image_le
      _ = s4Impl.card * Y.card := Finset.card_product _ _
      _ ≤ AlgebraicNumbersIsCMCondition_2 * Y.card := Nat.mul_le_mul_right _ hCardBound_20
  have hByIdentity_860 : ∀ m ∈ subgroupSubgroup_2, ∀ y ∈ W, m • y ∈ W := by
    intro m hm y hy
    obtain ⟨⟨a, y₀⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, hy₀⟩ := Finset.mem_product.1 hp
    obtain ⟨k, hk, rfl⟩ := (hY y₀).1 hy₀
    obtain ⟨a', ha', hp'⟩ := hMulMembership_4 (m * a) (subgroupSubgroup_2.mul_mem hm (hSBound_4 a ha))
    refine Finset.mem_image.2 ⟨(a', ((a'⁻¹ * (m * a) * k * t : Γ) : Γ ⧸ H)), Finset.mem_product.2 ⟨ha', ?_⟩, ?_⟩
    · exact (hY _).2 ⟨a'⁻¹ * (m * a) * k, P.mul_mem hp' hk, by rw [mul_assoc]⟩
    · simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
      congr 1
      group
  have hYW : ∀ y ∈ Y, y ∈ W := by
    intro y hy
    obtain ⟨a', ha', hp'⟩ := hMulMembership_4 1 subgroupSubgroup_2.one_mem
    obtain ⟨k, hk, rfl⟩ := (hY y).1 hy
    refine Finset.mem_image.2 ⟨(a', ((a'⁻¹ * 1 * k * t : Γ) : Γ ⧸ H)), Finset.mem_product.2 ⟨ha', ?_⟩, ?_⟩
    · exact (hY _).2 ⟨a'⁻¹ * 1 * k, P.mul_mem hp' hk, by rw [mul_assoc]⟩
    · simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
      congr 1
      group
  let MonoCondition : Γ ⧸ H → Finset (Γ ⧸ H) := fun y => W.filter (· ∈ relIndexSubgroupOf subgroupSubgroup_2 y)
  have hMonoConditionIdentity_6 : ∀ y ∈ W, (MonoCondition y : Set (Γ ⧸ H)) = relIndexSubgroupOf subgroupSubgroup_2 y := by
    intro y hy
    ext z
    rw [Finset.mem_coe, Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨q, hq, rfl⟩ := h
      exact hByIdentity_860 q hq y hy
  have hMonoConditionEqMulAction_2 : ∀ y ∈ W, (MonoCondition y).card = (MulAction.stabilizer Γ y).relIndex subgroupSubgroup_2 := by
    intro y hy
    rw [← ncardEqMulAction, ← hMonoConditionIdentity_6 y hy, Set.ncard_coe_finset]
  have hMonoConditionIdentity_5 : ∀ y ∈ W, y ∈ MonoCondition y ∧ MonoCondition y ⊆ W := fun y hy =>
    ⟨Finset.mem_filter.2 ⟨hy, yMembership_30 subgroupSubgroup_2 y⟩, Finset.filter_subset _ _⟩
  have hMonoConditionIdentity_2 : ∀ y z, z ∈ relIndexSubgroupOf subgroupSubgroup_2 y → MonoCondition z = MonoCondition y := by
    intro y z h
    ext w
    simp only [MonoCondition, Finset.mem_filter, iffHqMulMem subgroupSubgroup_2 h w]
  have hMonoConditionIdentity_4 : ∀ y ∈ W, ∀ y' ∈ W, MonoCondition y = MonoCondition y' ∨ Disjoint (MonoCondition y) (MonoCondition y') := by
    intro y _ y' _
    by_cases h : ∃ z, z ∈ MonoCondition y ∧ z ∈ MonoCondition y'
    · obtain ⟨z, h1, h2⟩ := h
      left
      rw [← hMonoConditionIdentity_2 y z (Finset.mem_filter.1 h1).2, ← hMonoConditionIdentity_2 y' z (Finset.mem_filter.1 h2).2]
    · right
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact h ⟨z, h1, h2⟩
  have hsum := imageEqCard W MonoCondition hMonoConditionIdentity_5 hMonoConditionIdentity_4
  have hY' : ∀ y ∈ Y, ∃ m ∈ subgroupSubgroup_2, ∃ u, ValuationCondition u ∧ ((m * u * t : Γ) : Γ ⧸ H) = y := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := (hY y).1 hy
    obtain ⟨m, hm, u, hu, hmuImpl⟩ := hdec k hk
    exact ⟨m, hm, u, hu, QuotientGroup.eq.2 hmuImpl⟩
  choose! Mf hMf MemToSubringFacToSubringData hUf hMU using hY'
  let rep : Finset (Γ ⧸ H) → Γ ⧸ H := fun o => if h : ∃ y ∈ Y, y ∈ o then h.choose else ((1 : Γ) : Γ ⧸ H)
  have hrep : ∀ y ∈ W, (∃ y₀ ∈ Y, y₀ ∈ MonoCondition y) → rep (MonoCondition y) ∈ Y ∧ rep (MonoCondition y) ∈ MonoCondition y := by
    intro y _ h
    simp only [rep, dif_pos h]
    exact h.choose_spec
  have hMonoConditionEqBy : ∀ y ∈ W, ∃ y₀ ∈ Y, y₀ ∈ MonoCondition y := by
    intro y hy
    obtain ⟨⟨a, y₀⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, hy₀⟩ := Finset.mem_product.1 hp
    refine ⟨y₀, hy₀, Finset.mem_filter.2 ⟨hYW y₀ hy₀, a⁻¹, subgroupSubgroup_2.inv_mem (hSBound_4 a ha), ?_⟩⟩
    simp only [smul_smul, inv_mul_cancel, one_smul]
  let pt : Finset (Γ ⧸ H) → Γ ⧸ H := fun o => ((t⁻¹ * MemToSubringFacToSubringData (rep o) * t : Γ) : Γ ⧸ H)
  let Op : Finset (Γ ⧸ H) → Finset (Γ ⧸ H) := fun o =>
    if h : (relIndexSubgroupOf subgroupSubgroup_2 (pt o)).Finite then h.toFinset else ∅
  set K₂ := subgroupSubgroup_2.map (MulAut.conj t).toMonoidHom with hMinDiscrNatDegree
  have hByIdentity_849 : K₂ ≤ ZsImpl := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ZsImpl.mul_mem (ZsImpl.mul_mem hTMembership_3 (hLe_135 hy)) (ZsImpl.inv_mem hTMembership_3)
  have hColMembership : ∀ y ∈ W, (Op (MonoCondition y)).card * A ≤ GaussianRealDistCondition * mulIdentityEqMatrix * (MonoCondition y).card ∧
      pt (MonoCondition y) ∈ relIndexSubgroupOf subgroupSubgroup_2 (pt (MonoCondition y)) ∧ (Op (MonoCondition y) : Set (Γ ⧸ H)) = relIndexSubgroupOf subgroupSubgroup_2 (pt (MonoCondition y)) := by
    intro y hy
    obtain ⟨hRelIndexSubgroupOf_7, hRelIndexSubgroupOf_8⟩ := hrep y hy (hMonoConditionEqBy y hy)
    set y₀ := rep (MonoCondition y) with hy₀
    set u := MemToSubringFacToSubringData y₀
    have hgood : ValuationCondition u := hUf y₀ hRelIndexSubgroupOf_7
    set y' : Γ ⧸ H := ((u * t : Γ) : Γ ⧸ H)
    have hRelIndexSubgroupOf : y₀ = Mf y₀ • y' := by
      calc y₀ = ((Mf y₀ * u * t : Γ) : Γ ⧸ H) := (hMU y₀ hRelIndexSubgroupOf_7).symm
        _ = Mf y₀ • y' := by simp only [y', MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hByIdentity_488 : y' ∈ relIndexSubgroupOf subgroupSubgroup_2 y := by
      have h1 : y' ∈ relIndexSubgroupOf subgroupSubgroup_2 y₀ :=
        ⟨(Mf y₀)⁻¹, subgroupSubgroup_2.inv_mem (hMf y₀ hRelIndexSubgroupOf_7), (congrArg (fun z => (Mf y₀)⁻¹ • z) hRelIndexSubgroupOf).trans (inv_smul_smul _ _)⟩
      exact (iffHqMulMem subgroupSubgroup_2 (Finset.mem_filter.1 hRelIndexSubgroupOf_8).2 y').1 h1
    have hMonoConditionEqMulAction : (MonoCondition y).card = (MulAction.stabilizer Γ y').relIndex subgroupSubgroup_2 := by
      rw [hMonoConditionEqMulAction_2 y hy, ← ncardEqMulAction, ← ncardEqMulAction]
      congr 1
      ext w
      exact (iffHqMulMem subgroupSubgroup_2 hByIdentity_488 w).symm
    set S : Subgroup Γ := ZsImpl ⊓ MulAction.stabilizer Γ y' with hSdef
    have hSLeZ : S ≤ ZsImpl := inf_le_left
    obtain ⟨hPrimesGt, hCardEqBy_10⟩ := valuationCondition_99 u hgood
    have e3Impl : subgroupInProof_7.relIndex S = subgroupSubgroup_2.relIndex S := by
      have e1 : subgroupInProof_7 ⊓ S = subgroupSubgroup_2 ⊓ S := by
        ext g
        simp only [Subgroup.mem_inf]
        exact ⟨fun h => ⟨hGMembership g h.1 (hSLeZ h.2), h.2⟩, fun h => ⟨hSubgroupBound h.1, h.2⟩⟩
      rw [← Subgroup.inf_relIndex_right subgroupInProof_7 S, ← Subgroup.inf_relIndex_right subgroupSubgroup_2 S, e1]
    have hSK : subgroupSubgroup_2.relIndex S ≠ 0 := by
      intro h0
      rw [e3Impl, h0, mul_zero] at hPrimesGt
      omega
    have derivationInProof_134 : S.relIndex subgroupSubgroup_2 ≠ 0 := by
      rw [relIndexIdentity_4 ZsImpl _ subgroupSubgroup_2 hLe_135, ← hMonoConditionEqMulAction]
      exact Finset.card_ne_zero.2 ⟨y, (hMonoConditionIdentity_5 y hy).1⟩
    obtain ⟨hm1, hm2Impl⟩ := hRelIndexDistinct S hSLeZ hSK derivationInProof_134
    have hptImpl : pt (MonoCondition y) = t⁻¹ • y' := by
      show ((t⁻¹ * u * t : Γ) : Γ ⧸ H) = t⁻¹ • ((u * t : Γ) : Γ ⧸ H)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hstab : (MulAction.stabilizer Γ (pt (MonoCondition y))).relIndex subgroupSubgroup_2 = S.relIndex K₂ := by
      have hidImpl : (MulAut.conj t).toMonoidHom.comp (MulAut.conj t⁻¹).toMonoidHom = MonoidHom.id Γ := by
        ext x
        simp [MulAut.conj_apply, mul_assoc]
      rw [hptImpl, MulAction.stabilizer_smul_eq_stabilizer_map_conj, hSdef, relIndexIdentity_4 ZsImpl _ K₂ hByIdentity_849,
        ← Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj t).toMonoidHom) _ subgroupSubgroup_2 (MulAut.conj t).injective, Subgroup.map_map, hidImpl,
        Subgroup.map_id]
    have hfin : (relIndexSubgroupOf subgroupSubgroup_2 (pt (MonoCondition y))).Finite := by
      apply Set.finite_of_ncard_ne_zero
      rw [ncardEqMulAction, hstab]
      exact hm1
    have hMonoConditionIdentity : (Op (MonoCondition y) : Set (Γ ⧸ H)) = relIndexSubgroupOf subgroupSubgroup_2 (pt (MonoCondition y)) := by
      simp only [Op, dif_pos hfin, Set.Finite.coe_toFinset]
    have hMonoConditionEqRelIndex : (Op (MonoCondition y)).card = S.relIndex K₂ := by
      rw [← hstab, ← ncardEqMulAction, ← hMonoConditionIdentity, Set.ncard_coe_finset]
    refine ⟨?_, yMembership_30 subgroupSubgroup_2 _, hMonoConditionIdentity⟩
    rw [hMonoConditionEqRelIndex, hMonoConditionEqMulAction, ← relIndexIdentity_4 ZsImpl _ subgroupSubgroup_2 hLe_135]
    have hB2 : K₂.relIndex S ≤ mulIdentityEqMatrix := hCardEqBy_10
    calc S.relIndex K₂ * A ≤ S.relIndex K₂ * (GaussianRealDistCondition * subgroupSubgroup_2.relIndex S) := by
          rw [← e3Impl]; exact Nat.mul_le_mul_left _ hPrimesGt
      _ = GaussianRealDistCondition * (S.relIndex K₂ * subgroupSubgroup_2.relIndex S) := by ring
      _ = GaussianRealDistCondition * (S.relIndex subgroupSubgroup_2 * K₂.relIndex S) := by rw [hm2Impl]
      _ ≤ GaussianRealDistCondition * (S.relIndex subgroupSubgroup_2 * mulIdentityEqMatrix) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hB2)
      _ = GaussianRealDistCondition * mulIdentityEqMatrix * S.relIndex subgroupSubgroup_2 := by ring
  let V : Finset (Γ ⧸ H) := (W.image MonoCondition).biUnion Op
  refine ⟨V, S, ?_, ?_, ?_, ?_⟩
  · intro k hk o ho
    obtain ⟨o', ho', hIsOpenIdentity⟩ := Finset.mem_biUnion.1 ho
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho'
    refine Finset.mem_biUnion.2 ⟨MonoCondition y, ho', ?_⟩
    have hO := (hColMembership y hy).2.2
    have h1 : o ∈ relIndexSubgroupOf subgroupSubgroup_2 (pt (MonoCondition y)) := by rw [← hO]; exact hIsOpenIdentity
    have h2 : k • o ∈ relIndexSubgroupOf subgroupSubgroup_2 (pt (MonoCondition y)) := by
      obtain ⟨q, hq, rfl⟩ := h1
      exact ⟨k * q, subgroupSubgroup_2.mul_mem hk hq, mul_smul _ _ _⟩
    rw [← Finset.mem_coe, hO]
    exact h2
  · intro k hk
    have hYEqSingle : ((k * t : Γ) : Γ ⧸ H) ∈ Y := (hY _).2 ⟨k, hk, rfl⟩
    set y : Γ ⧸ H := ((k * t : Γ) : Γ ⧸ H)
    have hy : y ∈ W := hYW y hYEqSingle
    obtain ⟨hRelIndexSubgroupOf_7, hRelIndexSubgroupOf_8⟩ := hrep y hy (hMonoConditionEqBy y hy)
    set y₀ := rep (MonoCondition y) with hy₀
    obtain ⟨a, ha, hay⟩ := (Finset.mem_filter.1 hRelIndexSubgroupOf_8).2
    have hM := hMf y₀ hRelIndexSubgroupOf_7
    have hU := hUf y₀ hRelIndexSubgroupOf_7
    have hRelIndexSubgroupOf_2 := hMU y₀ hRelIndexSubgroupOf_7
    set m := a⁻¹ * Mf y₀
    have hm : m ∈ subgroupSubgroup_2 := subgroupSubgroup_2.mul_mem (subgroupSubgroup_2.inv_mem ha) hM
    have zeroLeCardDistinct : ((k * t : Γ) : Γ ⧸ H) = ((m * MemToSubringFacToSubringData y₀ * t : Γ) : Γ ⧸ H) := by
      have : y = a⁻¹ • y₀ := by rw [← hay, inv_smul_smul]
      calc ((k * t : Γ) : Γ ⧸ H) = a⁻¹ • y₀ := this
        _ = a⁻¹ • ((Mf y₀ * MemToSubringFacToSubringData y₀ * t : Γ) : Γ ⧸ H) := by rw [hRelIndexSubgroupOf_2]
        _ = ((m * MemToSubringFacToSubringData y₀ * t : Γ) : Γ ⧸ H) := by simp only [m, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hH : (m * MemToSubringFacToSubringData y₀ * t)⁻¹ * (k * t) ∈ H := QuotientGroup.eq.1 zeroLeCardDistinct.symm
    refine ⟨m * t, ZsImpl.mul_mem (hLe_135 hm) hTMembership_3, ?_, m * (MemToSubringFacToSubringData y₀)⁻¹ * m⁻¹, hconj m hm _ (subgroupSubgroup_3.inv_mem (hgu _ hU)), ?_⟩
    · refine Finset.mem_biUnion.2 ⟨MonoCondition y, Finset.mem_image.2 ⟨y, hy, rfl⟩, ?_⟩
      rw [← Finset.mem_coe, (hColMembership y hy).2.2]
      have e : (((m * t)⁻¹ * k * t : Γ) : Γ ⧸ H) = pt (MonoCondition y) := by
        show (((m * t)⁻¹ * k * t : Γ) : Γ ⧸ H) = ((t⁻¹ * MemToSubringFacToSubringData y₀ * t : Γ) : Γ ⧸ H)
        apply QuotientGroup.eq.2
        have : ((m * t)⁻¹ * k * t)⁻¹ * (t⁻¹ * MemToSubringFacToSubringData y₀ * t) = ((m * MemToSubringFacToSubringData y₀ * t)⁻¹ * (k * t))⁻¹ := by group
        rw [this]
        exact H.inv_mem hH
      rw [e]
      exact (hColMembership y hy).2.1
    · have : (m * t)⁻¹ * (m * (MemToSubringFacToSubringData y₀)⁻¹ * m⁻¹) * k * t = (m * MemToSubringFacToSubringData y₀ * t)⁻¹ * (k * t) := by group
      rw [this]
      exact hHK hH
  · intro k hk
    exact ⟨hSP k hk, hspImpl k (hSP k hk), fun k' hk' hr => hAlgebraicIndependentSubtype k hk k' hk' hr⟩
  · calc V.card * A ≤ (∑ o ∈ W.image MonoCondition, (Op o).card) * A :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ o ∈ W.image MonoCondition, (Op o).card * A := Finset.sum_mul _ _ _
      _ ≤ ∑ o ∈ W.image MonoCondition, GaussianRealDistCondition * mulIdentityEqMatrix * o.card := by
          refine Finset.sum_le_sum fun o ho => ?_
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho
          exact (hColMembership y hy).1
      _ = GaussianRealDistCondition * mulIdentityEqMatrix * W.card := by rw [← Finset.mul_sum, hsum]
      _ ≤ GaussianRealDistCondition * mulIdentityEqMatrix * (AlgebraicNumbersIsCMCondition_2 * Y.card) := Nat.mul_le_mul_left _ hWcImpl
      _ ≤ GaussianRealDistCondition * mulIdentityEqMatrix * (AlgebraicNumbersIsCMCondition_2 * (submoduleMatrix * S.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hRangeIffAeval)
      _ = GaussianRealDistCondition * mulIdentityEqMatrix * AlgebraicNumbersIsCMCondition_2 * submoduleMatrix * S.card := by ring

end relIndexSubgroupOf_11

section relIndexSubgroupOf_8
variable {Γ : Type} [Group Γ]

theorem subgroupOfEqMulAut (ZsImpl subgroupSubgroup_2 : Subgroup Γ) (hSubgroupBound : subgroupSubgroup_2 ≤ ZsImpl) (z : ZsImpl) :
    (subgroupSubgroup_2.subgroupOf ZsImpl).map (MulAut.conj z).toMonoidHom =
      (subgroupSubgroup_2.map (MulAut.conj (z : Γ)).toMonoidHom).subgroupOf ZsImpl := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨⟨y, hSubgroupBound hy⟩, hy, ?_⟩
    apply Subtype.ext
    simpa using hyx

theorem mulAutBound (ZsImpl subgroupSubgroup_2 : Subgroup Γ) (hSubgroupBound : subgroupSubgroup_2 ≤ ZsImpl) {z : Γ} (hz : z ∈ ZsImpl) :
    subgroupSubgroup_2.map (MulAut.conj z).toMonoidHom ≤ ZsImpl := by
  rintro _ ⟨y, hy, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ZsImpl.mul_mem (ZsImpl.mul_mem hz (hSubgroupBound hy)) (ZsImpl.inv_mem hz)

theorem relIndexDistinct_2 (hM : SubgroupRelIndexCondition) (ZsImpl subgroupSubgroup_2 S : Subgroup Γ) (t s : Γ) (hTMembership_3 : t ∈ ZsImpl) (hsZ : s ∈ ZsImpl)
    (hst : s * t * s⁻¹ = t⁻¹) (hSubgroupBound : subgroupSubgroup_2 ≤ ZsImpl) (hSLeZ : S ≤ ZsImpl)
    (hcomm : ∀ z ∈ ZsImpl, subgroupSubgroup_2.relIndex (subgroupSubgroup_2.map (MulAut.conj z).toMonoidHom) ≠ 0)
    (h1 : subgroupSubgroup_2.relIndex S ≠ 0) (h2 : S.relIndex subgroupSubgroup_2 ≠ 0) :
    S.relIndex (subgroupSubgroup_2.map (MulAut.conj t).toMonoidHom) ≠ 0 ∧
      S.relIndex (subgroupSubgroup_2.map (MulAut.conj t).toMonoidHom) * subgroupSubgroup_2.relIndex S =
        S.relIndex subgroupSubgroup_2 * (subgroupSubgroup_2.map (MulAut.conj t).toMonoidHom).relIndex S := by
  have tr := subgroupOfEqMulAut ZsImpl subgroupSubgroup_2 hSubgroupBound
  have hw : (⟨s, hsZ⟩ : ZsImpl) * ⟨t, hTMembership_3⟩ * (⟨s, hsZ⟩ : ZsImpl)⁻¹ = (⟨t, hTMembership_3⟩ : ZsImpl)⁻¹ :=
    Subtype.ext (by simpa using hst)
  have hc : ∀ z : ZsImpl, (subgroupSubgroup_2.subgroupOf ZsImpl).relIndex ((subgroupSubgroup_2.subgroupOf ZsImpl).map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z
    rw [tr z, Subgroup.relIndex_subgroupOf (mulAutBound ZsImpl subgroupSubgroup_2 hSubgroupBound z.2)]
    exact hcomm z z.2
  have h1Impl : (subgroupSubgroup_2.subgroupOf ZsImpl).relIndex (S.subgroupOf ZsImpl) ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf hSLeZ]; exact h1
  have h2' : (S.subgroupOf ZsImpl).relIndex (subgroupSubgroup_2.subgroupOf ZsImpl) ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf hSubgroupBound]; exact h2
  obtain ⟨a1, a2⟩ := hM ZsImpl (subgroupSubgroup_2.subgroupOf ZsImpl) (S.subgroupOf ZsImpl) ⟨t, hTMembership_3⟩ ⟨s, hsZ⟩ hw hc h1Impl h2'
  have hle : subgroupSubgroup_2.map (MulAut.conj t).toMonoidHom ≤ ZsImpl := mulAutBound ZsImpl subgroupSubgroup_2 hSubgroupBound hTMembership_3
  rw [tr ⟨t, hTMembership_3⟩] at a1 a2
  rw [Subgroup.relIndex_subgroupOf hle] at a1
  rw [Subgroup.relIndex_subgroupOf hle, Subgroup.relIndex_subgroupOf hSLeZ, Subgroup.relIndex_subgroupOf hSubgroupBound,
    Subgroup.relIndex_subgroupOf hSLeZ] at a2
  exact ⟨a1, a2⟩

end relIndexSubgroupOf_8

section relIndexSubgroupOf_15
open Matrix

variable {n : ℕ} {l : ℕ} [Fact l.Prime]

theorem mulMemSubgroup_4 (hC : GeneralPositionCountCondition_2) (L : LieLattice n) (i j : ℕ) (hj : l = 3 → 0 < j) :
    ∃ s : Finset (SubsemiringDepSubringCondition n l), s.card ≤ l ^ ((2 * i + j) * n ^ 2) ∧
      ∀ g ∈ G L ℚ_[l], Bd (subIffIdeal l) ((l : ℝ) ^ i) g → ∃ a ∈ s, a⁻¹ * g ∈ subgroupInProof_7 L l := by
  have hAlgebraMapNeZero : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  obtain ⟨s, hs, h⟩ := hC n L l i j
  refine ⟨s, hs, fun g hg hb => ?_⟩
  obtain ⟨a, ha, h'⟩ := h g hg hb
  refine ⟨a, ha, mvPolynomialBound_58 L ?_ h'⟩
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
  exact powLeNorm_10 j hj

theorem existsOutPrime_4 (z : SubsemiringDepSubringCondition n l) : ∃ N : ℕ, Bd (subIffIdeal l) ((l : ℝ) ^ N) z := by
  let R : ℝ := ∑ i, ∑ j, (‖z.1 i j‖ + ‖(z⁻¹).1 i j‖)
  have hl1Impl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R hl1Impl
  have hle : ∀ i j, ‖z.1 i j‖ + ‖(z⁻¹).1 i j‖ ≤ R := fun i j =>
    (Finset.single_le_sum (f := fun j => ‖z.1 i j‖ + ‖(z⁻¹).1 i j‖) (fun _ _ => by positivity)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, (‖z.1 i j‖ + ‖(z⁻¹).1 i j‖)) (fun _ _ => by positivity)
      (Finset.mem_univ i))
  refine ⟨N, fun i j => ?_, fun i j => ?_⟩
  · show ‖z.1 i j‖ ≤ _
    linarith [hle i j, norm_nonneg ((z⁻¹).1 i j)]
  · show ‖(z⁻¹).1 i j‖ ≤ _
    linarith [hle i j, norm_nonneg (z.1 i j)]

theorem invInv_2 {b : ℝ} {z : SubsemiringDepSubringCondition n l} (h : Bd (subIffIdeal l) b z) : Bd (subIffIdeal l) b z⁻¹ :=
  ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem unitsValMul {N : ℕ} {z k : SubsemiringDepSubringCondition n l} (hz : Bd (subIffIdeal l) ((l : ℝ) ^ N) z) (hk1Impl : matrixInProof_25 (subIffIdeal l) 1 k.1)
    (hk2Impl : matrixInProof_25 (subIffIdeal l) 1 (k⁻¹).1) : Bd (subIffIdeal l) ((l : ℝ) ^ (2 * N)) (z * k * z⁻¹) := by
  have e : ((l : ℝ) ^ (2 * N)) = (l : ℝ) ^ N * 1 * (l : ℝ) ^ N := by ring
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact (hz.1.mul hk1Impl (by positivity) zero_le_one).mul hz.2 (by positivity) (by positivity)
  · rw [show (z * k * z⁻¹)⁻¹ = z * k⁻¹ * z⁻¹ by group, Units.val_mul, Units.val_mul]
    exact (hz.1.mul hk2Impl (by positivity) zero_le_one).mul hz.2 (by positivity) (by positivity)

theorem matrixInProof_590 {b b' : ℝ} {z : SubsemiringDepSubringCondition n l} (h : Bd (subIffIdeal l) b z) (hb : b ≤ b') : Bd (subIffIdeal l) b' z :=
  ⟨matrixInProof_814 h.1 hb, matrixInProof_814 h.2 hb⟩

end relIndexSubgroupOf_15

section relIndexSubgroupOf_16
open Matrix

theorem sublatticeSubEtaleCoordinates_2 (relIndexSubgroupOf_7 : MatrixLieCondition) (relIndexSubgroupOf_4 : MvPolynomialSubgroupCondition_23) (relIndexSubgroupOf_5 : MvPolynomialSubgroupCondition_34) (conjInProof_16 : AddSubgroupRowCondition) (relIndexSubgroupOf_2 : SubgroupRelIndexCondition) (relIndexSubgroupOf_6 : GeneralPositionCountCondition_2)
    (relIndexSubgroupOf_3 : MvPolynomialSubgroupCondition_2) (secInProof_7 : FinrankValuationConditionCondition) : MvPolynomialCondition_6 := by
  intro c
  obtain ⟨InlPolynomialCondition, hD⟩ := relIndexSubgroupOf_7 c
  obtain ⟨TorsionValuationSubringCondition, hT⟩ := relIndexSubgroupOf_4 c
  obtain ⟨FiniteDimensionalStarCondition, hM⟩ := relIndexSubgroupOf_5 c
  obtain ⟨sublatticeSub, hS⟩ := conjInProof_16 c
  obtain ⟨etaleCoordinates, hE⟩ := relIndexSubgroupOf_3 c
  obtain ⟨RangeStepCondition_2, hG⟩ := existsPrime_6 secInProof_7 c
  refine ⟨max (max InlPolynomialCondition TorsionValuationSubringCondition) (max (max FiniteDimensionalStarCondition sublatticeSub) 1), fun C hC => ?_⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨hCD, evalEvalInProof_14⟩, ⟨hValueNonneg_31, hCS⟩, hcomapImpl⟩ := hC
  obtain ⟨CD', hD'⟩ := hD C hCD
  obtain ⟨hHTInProof_4, hT'⟩ := hT C evalEvalInProof_14
  obtain ⟨hHMInProof_2, hM'⟩ := hM C hValueNonneg_31
  obtain ⟨hHS_2, hS'⟩ := hS C hCS
  refine ⟨RangeStepCondition_2 + hHS_2 + (2 * hHS_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * hHMInProof_2 + 1) * c ^ 2, ?_⟩
  intro n L l _ a β B δ w t d hB
  classical
  have hlpImpl : l.Prime := Fact.out
  have hLogEqMulPos : 0 < l := hlpImpl.pos
  have hl1Impl : (1 : ℝ) ≤ l := by exact_mod_cast hlpImpl.one_lt.le
  have hβ := valuePos_102 L d.ok.1
  have hnc : n ≤ c := by have := d.ok.1.1; omega
  have hn2 : n ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hnc 2
  set subgroupSubgroup_2 := subgroupInProof_7 L l ⊓ comapIffValuation_2 {δ.1, w.1} with subgroupInProof_129
  set ZsImpl := G L ℚ_[l] ⊓ comapIffValuation_2 {δ.1, w.1} with relIndexSubgroupOf_12
  have hTMembership_3 : t ∈ ZsImpl := d.tt.1
  have realInProof_49 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hTMembership_3).1
  obtain ⟨hSubgroupEqBy, s, hsZ, hst⟩ := hT' n L l a β B δ w t d hB
  have hE2Impl := (hE n L ℚ_[l] (subIffIdeal l) ((l : ℝ) ^ β) d.ok.1).2.1
  have htbImpl := hG n L l a β B δ w t d hB
  have hLe_135 : subgroupSubgroup_2 ≤ ZsImpl := fun g hg =>
    Subgroup.mem_inf.2 ⟨(gMemMatrix_2 L (Subgroup.mem_inf.1 hg).1).1, (Subgroup.mem_inf.1 hg).2⟩
  have hSubgroupEqInfLeLeft_2 : subgroupSubgroup_2 ≤ subgroupInProof_7 L l := inf_le_left
  have hGMembership : ∀ g ∈ subgroupInProof_7 L l, g ∈ ZsImpl → g ∈ subgroupSubgroup_2 := fun g h1 h2 => Subgroup.mem_inf.2 ⟨h1, (Subgroup.mem_inf.1 h2).2⟩
  have hHcomapIdentity := valuePosOutLe d C hcomapImpl
  have hSubgroupEqInfLeLeft : d.P C ≤ subgroupInProof_7 L l := hHcomapIdentity.trans inf_le_left
  have hPG : ∀ k ∈ d.P C, k ∈ G L ℚ_[l] := fun k hk => (gMemMatrix_2 L (hSubgroupEqInfLeLeft hk)).1
  have hPe : ∀ k ∈ d.P C, k ∈ comapIffValuation_2 {d.e} := fun k hk => by
    obtain ⟨h1, _⟩ := Subgroup.mem_inf.1 hk
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨_, h5⟩ := Subgroup.mem_inf.1 h3
    exact gMembership_18 (by simp) h5
  have hMulIdentity_205 : ∀ x y z : SubsemiringDepSubringCondition n l, x ∈ G L ℚ_[l] → y ∈ G L ℚ_[l] → z ∈ G L ℚ_[l] → x * y * z ∈ G L ℚ_[l] :=
    fun x y z hx hy hz => (G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem hx hy) hz
  have hcomm : ∀ z ∈ ZsImpl, subgroupSubgroup_2.relIndex (subgroupSubgroup_2.map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z hz
    obtain ⟨N, hN⟩ := existsOutPrime_4 z
    obtain ⟨s', _, hs'⟩ := mulMemSubgroup_4 relIndexSubgroupOf_6 L (2 * N) β hβ
    refine (relIndexDistinct subgroupSubgroup_2 (subgroupInProof_7 L l) _ s' ?_ ?_).1
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
      obtain ⟨hKMembership_2, i1Impl, i2Impl⟩ := gMemMatrix_2 L (hSubgroupEqInfLeLeft_2 hk)
      have hzG : z ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hz).1
      have e : (MulAut.conj z).toMonoidHom k = z * k * z⁻¹ := by simp [MulAut.conj_apply]
      rw [e]
      exact hs' _ (hMulIdentity_205 _ _ _ hzG hKMembership_2 ((G L ℚ_[l]).inv_mem hzG)) (unitsValMul hN i1Impl i2Impl)
    · intro g hg g' hg' h3
      have hle := mulAutBound ZsImpl subgroupSubgroup_2 hLe_135 hz
      exact hGMembership _ h3 (ZsImpl.mul_mem (ZsImpl.inv_mem (hle hg)) (hle hg'))
  have hkeyImpl := mulMembership_22 d hB C hcomapImpl
  obtain ⟨sY, _, hsY⟩ := mulMemSubgroup_4 relIndexSubgroupOf_6 L (2 * (2 * a + RangeStepCondition_2 * β)) β hβ
  have hLogBound_71 : {y : SubsemiringDepSubringCondition n l ⧸ d.K' | ∃ k ∈ d.P C, ((k * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K') = y}.Finite := by
    refine (ncardLeCard_4 _ sY (fun a' => if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ subgroupInProof_7 L l then
      ((h.choose * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K') else ((1 : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K')) ?_).1
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨hKMembership_2, i1Impl, i2Impl⟩ := gMemMatrix_2 L (hSubgroupEqInfLeLeft hk)
    have hb : Bd (subIffIdeal l) ((l : ℝ) ^ (2 * (2 * a + RangeStepCondition_2 * β))) (t⁻¹ * k * t) := by
      have := unitsValMul (invInv_2 htbImpl) i1Impl i2Impl
      rwa [inv_inv] at this
    obtain ⟨a', ha', h3⟩ := hsY _ (hMulIdentity_205 _ _ _ ((G L ℚ_[l]).inv_mem realInProof_49) hKMembership_2 realInProof_49) hb
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ subgroupInProof_7 L l := ⟨k, hk, h3⟩
    refine ⟨a', ha', ?_⟩
    simp only [dif_pos hex]
    obtain ⟨hk0Impl, hPowBound_74⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine hkeyImpl _ ((d.P C).mul_mem ((d.P C).inv_mem hk0Impl) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * hex.choose * t))⁻¹ * (a'⁻¹ * (t⁻¹ * k * t)) := by group
    rw [e2]
    exact (subgroupInProof_7 L l).mul_mem ((subgroupInProof_7 L l).inv_mem hPowBound_74) h3
  obtain ⟨s0, hConstantCoeffIdentity, hs0⟩ := relIndexSubgroupOf_6 n L l 0 (C * β)
  let f4 : SubsemiringDepSubringCondition n l → SubsemiringDepSubringCondition n l := fun a' =>
    if h : ∃ m ∈ subgroupSubgroup_2, a'⁻¹ * m ∈ mvPolynomialInProof_23 L (subIffIdeal l) ((l : ℝ) ^ (C * β))⁻¹ then h.choose else 1
  let s4Impl := (s0.filter (fun a' => ∃ m ∈ subgroupSubgroup_2, a'⁻¹ * m ∈ mvPolynomialInProof_23 L (subIffIdeal l) ((l : ℝ) ^ (C * β))⁻¹)).image f4
  have hCardBound_20 : s4Impl.card ≤ l ^ ((2 * 0 + C * β) * n ^ 2) :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hConstantCoeffIdentity
  have hSBound_4 : ∀ a' ∈ s4Impl, a' ∈ subgroupSubgroup_2 := by
    intro a' ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [f4, dif_pos hb']
    exact hb'.choose_spec.1
  have hMulMembership_4 : ∀ m ∈ subgroupSubgroup_2, ∃ a' ∈ s4Impl, a'⁻¹ * m ∈ d.P C := by
    intro m hm
    obtain ⟨realInProof_59, i1Impl, i2Impl⟩ := gMemMatrix_2 L (hSubgroupEqInfLeLeft_2 hm)
    obtain ⟨b, hb, hbmImpl⟩ := hs0 m realInProof_59 ⟨by simpa using i1Impl, by simpa using i2Impl⟩
    have hex : ∃ m ∈ subgroupSubgroup_2, b⁻¹ * m ∈ mvPolynomialInProof_23 L (subIffIdeal l) ((l : ℝ) ^ (C * β))⁻¹ := ⟨m, hm, hbmImpl⟩
    refine ⟨f4 b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hex⟩, rfl⟩, ?_⟩
    simp only [f4, dif_pos hex]
    obtain ⟨hm0, hRelIndexSubgroupOf_3⟩ := hex.choose_spec
    have hmem : hex.choose⁻¹ * m ∈ subgroupSubgroup_2 := subgroupSubgroup_2.mul_mem (subgroupSubgroup_2.inv_mem hm0) hm
    have hMulNonneg : hex.choose⁻¹ * m ∈ mvPolynomialInProof_23 L (subIffIdeal l) ((l : ℝ) ^ (C * β))⁻¹ := by
      have e : hex.choose⁻¹ * m = (b⁻¹ * hex.choose)⁻¹ * (b⁻¹ * m) := by group
      rw [e]
      exact (mvPolynomialInProof_23 L (subIffIdeal l) _).mul_mem ((mvPolynomialInProof_23 L (subIffIdeal l) _).inv_mem hRelIndexSubgroupOf_3) hbmImpl
    exact kMembership_14 d hB C _ (hSubgroupEqInfLeLeft_2 hmem) (Subgroup.mem_inf.1 hmem).2 hMulNonneg
  have hN1 : ∀ k' ∈ d.P C, ∃ T : Finset (SubsemiringDepSubringCondition n l ⧸ d.K'), T.card ≤ l ^ ((2 * (hHMInProof_2 * β) + β) * n ^ 2) ∧
      ∀ k ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ subgroupInProof_7 L l) →
        ((k * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K') ∈ T := by
    intro k' hk'
    obtain ⟨s1, hRelIndexSubgroupOf_5, hs1⟩ := mulMemSubgroup_4 relIndexSubgroupOf_6 L (hHMInProof_2 * β) β hβ
    let F : SubsemiringDepSubringCondition n l → SubsemiringDepSubringCondition n l ⧸ d.K' := fun a' =>
      if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ subgroupInProof_7 L l then
        ((h.choose * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K') else ((1 : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K')
    refine ⟨s1.image F, Finset.card_image_le.trans hRelIndexSubgroupOf_5, ?_⟩
    rintro k hk ⟨g, hg, hgeImpl, h3⟩
    have hq : k'⁻¹ * k ∈ d.P C := (d.P C).mul_mem ((d.P C).inv_mem hk') hk
    have hHkIdentity_4 := hPG k' hk'
    have hg' : k'⁻¹ * g * k' ∈ G L ℚ_[l] := hMulIdentity_205 _ _ _ ((G L ℚ_[l]).inv_mem hHkIdentity_4) hg hHkIdentity_4
    have hAlgebraMapEqNotLt : (k'⁻¹ * g * k').1 * d.e = d.e := by
      obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 (hPe k' hk')
      rw [Submonoid.mem_centralizer_iff] at c1 c2
      have e1 := c1 d.e (Set.mem_singleton _)
      have e2 := c2 d.e (Set.mem_singleton _)
      rw [Units.val_mul, Units.val_mul, mul_assoc, ← e1, ← mul_assoc, mul_assoc ((k'⁻¹ : SubsemiringDepSubringCondition n l) : FlipCondition n ℚ_[l]), hgeImpl,
        ← e2, mul_assoc, Units.inv_mul, mul_one]
    have h3Impl : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t ∈ subgroupInProof_7 L l := by
      have e : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t = (k' * t)⁻¹ * g * (k * t) := by group
      rw [e]
      exact h3
    have hbdImpl := hM' n L l a β B δ w t d hB (k'⁻¹ * k) hq _ hg' hAlgebraMapEqNotLt h3Impl
    have resInProof_17 : t⁻¹ * (k'⁻¹ * k) * t ∈ G L ℚ_[l] := hMulIdentity_205 _ _ _ ((G L ℚ_[l]).inv_mem realInProof_49) (hPG _ hq) realInProof_49
    obtain ⟨a', ha', h4⟩ := hs1 _ resInProof_17 hbdImpl
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ subgroupInProof_7 L l := ⟨k, hk, h4⟩
    refine Finset.mem_image.2 ⟨a', ha', ?_⟩
    simp only [F, dif_pos hex]
    obtain ⟨hk0Impl, hOrderBound⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine hkeyImpl _ ((d.P C).mul_mem ((d.P C).inv_mem hk0Impl) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * (k'⁻¹ * hex.choose) * t))⁻¹ * (a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t)) := by group
    rw [e2]
    exact (subgroupInProof_7 L l).mul_mem ((subgroupInProof_7 L l).inv_mem hOrderBound) h4
  have valuationCondition_99 : ∀ u, subfieldInProof_2 L (subIffIdeal l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u →
      l ^ a ≤ l ^ (hHS_2 * β) * (subgroupInProof_7 L l).relIndex (ZsImpl ⊓ MulAction.stabilizer (SubsemiringDepSubringCondition n l) ((u * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K')) ∧
      (subgroupSubgroup_2.map (MulAut.conj t).toMonoidHom).relIndex
        (ZsImpl ⊓ MulAction.stabilizer (SubsemiringDepSubringCondition n l) ((u * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K')) ≤ l ^ ((2 * (hHS_2 * β) + β) * n ^ 2) := by
    intro u hu
    obtain ⟨intermediateFieldEqSubmodule, leSupLeftLeRflMem⟩ := hS' n L l a β B δ w t d hB u hu
    refine ⟨intermediateFieldEqSubmodule, ?_⟩
    obtain ⟨s2, hRelIndexSubgroupOf_4, hs2Impl⟩ := mulMemSubgroup_4 relIndexSubgroupOf_6 L (hHS_2 * β) β hβ
    refine ((relIndexDistinct (subgroupSubgroup_2.map (MulAut.conj t).toMonoidHom) ((subgroupInProof_7 L l).map (MulAut.conj t).toMonoidHom)
      (ZsImpl ⊓ MulAction.stabilizer (SubsemiringDepSubringCondition n l) ((u * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K')) (s2.image fun a' => t * a' * t⁻¹)
      ?_ ?_).2).trans (Finset.card_image_le.trans hRelIndexSubgroupOf_4)
    · intro g hg
      have hValueEqZero_21 : g ∈ ZsImpl := (Subgroup.mem_inf.1 hg).1
      have hDerivativeIdentity_2 : g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hValueEqZero_21).1
      obtain ⟨a', ha', h4⟩ := hs2Impl _ (hMulIdentity_205 _ _ _ ((G L ℚ_[l]).inv_mem realInProof_49) hDerivativeIdentity_2 realInProof_49) (leSupLeftLeRflMem g hg)
      refine ⟨t * a' * t⁻¹, Finset.mem_image.2 ⟨a', ha', rfl⟩, Subgroup.mem_map.2 ⟨a'⁻¹ * (t⁻¹ * g * t), h4, ?_⟩⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · intro g hg g' hg' h3
      obtain ⟨k, hk, hKLeG⟩ := Subgroup.mem_map.1 h3
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hKLeG
      have hk' : k = t⁻¹ * (g⁻¹ * g') * t := by rw [← hKLeG]; group
      have hRingHomIdentity_3 : k ∈ ZsImpl := by
        rw [hk']
        exact ZsImpl.mul_mem (ZsImpl.mul_mem (ZsImpl.inv_mem hTMembership_3)
          (ZsImpl.mul_mem (ZsImpl.inv_mem (Subgroup.mem_inf.1 hg).1) (Subgroup.mem_inf.1 hg').1)) hTMembership_3
      refine Subgroup.mem_map.2 ⟨k, hGMembership k hk hRingHomIdentity_3, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact hKLeG
  have hspImpl : ∀ k ∈ d.P C, ∃ g ∈ subgroupInProof_27 L ℚ_[l], t⁻¹ * g * k * t ∈ d.K' := by
    intro k hk
    refine ⟨t * (k * t⁻¹ * k⁻¹), (subgroupInProof_27 L ℚ_[l]).mul_mem hSubgroupEqBy
      (mulMemSubgroup_2 L hE2Impl k (submonoidMemUnitsIff_2 L (hPG k hk)) _ ((subgroupInProof_27 L ℚ_[l]).inv_mem hSubgroupEqBy)), ?_⟩
    have e : t⁻¹ * (t * (k * t⁻¹ * k⁻¹)) * k * t = k := by group
    rw [e]
    exact hHcomapIdentity hk
  have hrefl : ∀ k ∈ d.P C, ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k * t) ∈ subgroupInProof_7 L l :=
    fun k _ => ⟨1, (G L ℚ_[l]).one_mem, by simp, by simp⟩
  have hsymm : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ subgroupInProof_7 L l) →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k' * t) ∈ subgroupInProof_7 L l := by
    rintro k _ k' _ ⟨g, hg, hgeImpl, h3⟩
    refine ⟨g⁻¹, (G L ℚ_[l]).inv_mem hg, ?_, ?_⟩
    · calc (g⁻¹).1 * d.e = (g⁻¹).1 * (g.1 * d.e) := by rw [hgeImpl]
        _ = d.e := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · have e : (k * t)⁻¹ * g⁻¹ * (k' * t) = ((k' * t)⁻¹ * g * (k * t))⁻¹ := by group
      rw [e]
      exact (subgroupInProof_7 L l).inv_mem h3
  have hsep : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, ((k * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K') = ((k' * t : SubsemiringDepSubringCondition n l) : SubsemiringDepSubringCondition n l ⧸ d.K') →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ subgroupInProof_7 L l := by
    intro k _ k' _ h
    refine ⟨1, (G L ℚ_[l]).one_mem, by simp, ?_⟩
    rw [mul_one]
    exact (Subgroup.mem_inf.1 (QuotientGroup.eq.1 h.symm)).1
  obtain ⟨V, S, hV1, hV2, extInProof_4, hcnt⟩ := kEqCard d.K' (subgroupInProof_7 L l) ZsImpl subgroupSubgroup_2 (d.P C) (subgroupInProof_27 L ℚ_[l]) t
    (fun u => subfieldInProof_2 L (subIffIdeal l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u)
    (fun k k' => ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ subgroupInProof_7 L l)
    (l ^ a) (l ^ (hHS_2 * β)) (l ^ ((2 * (hHS_2 * β) + β) * n ^ 2)) (l ^ ((2 * 0 + C * β) * n ^ 2))
    (l ^ ((2 * (hHMInProof_2 * β) + β) * n ^ 2))
    (pow_pos hLogEqMulPos a) inf_le_left hHcomapIdentity hTMembership_3 hSubgroupEqInfLeLeft_2 hLe_135 hGMembership
    (hD' n L l a β B δ w t d)
    (fun u hu => uMemSubgroup L (subIffIdeal l) hu)
    (fun m hm g hg => mulMemSubgroup_2 L hE2Impl m (submonoidMemUnitsIff_2 L (gMemMatrix_2 L (hSubgroupEqInfLeLeft_2 hm)).1) g hg)
    valuationCondition_99
    (fun S' hcommInProof_3 h1 h2 => relIndexDistinct_2 relIndexSubgroupOf_2 ZsImpl subgroupSubgroup_2 S' t s hTMembership_3 hsZ hst hLe_135 hcommInProof_3 hcomm h1 h2)
    hLogBound_71.toFinset (fun y => hLogBound_71.mem_toFinset)
    s4Impl hCardBound_20 hSBound_4 hMulMembership_4
    hrefl hsymm hsep hN1 hspImpl
  have inclInProof_2 : RangeStepCondition_2 ≤ RangeStepCondition_2 + hHS_2 + (2 * hHS_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * hHMInProof_2 + 1) * c ^ 2 := by
    simp only [add_assoc]; exact Nat.le_add_right _ _
  refine ⟨V.card, S.card, ⟨⟨inf_le_left, hSubgroupEqInfLeLeft, mvPolynomialBound_21 d _ (by omega), realInProof_49,
    matrixInProof_590 htbImpl (pow_le_pow_right₀ hl1Impl (Nat.add_le_add_left (Nat.mul_le_mul inclInProof_2 le_rfl) _))⟩,
    ⟨V, le_rfl, hV1, hV2⟩,
    ⟨S, rfl, fun k hk => ⟨(extInProof_4 k hk).1, (extInProof_4 k hk).2.1,
      fun k' hk' g hg hgeImpl h3 => (extInProof_4 k hk).2.2 k' hk' ⟨g, hg, hgeImpl, h3⟩⟩⟩⟩, ?_⟩
  have h1 : (2 * (hHS_2 * β) + β) * n ^ 2 ≤ (2 * hHS_2 + 1) * c ^ 2 * β := by
    calc (2 * (hHS_2 * β) + β) * n ^ 2 = ((2 * hHS_2 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * hHS_2 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * hHS_2 + 1) * c ^ 2 * β := by ring
  have h2 : (2 * 0 + C * β) * n ^ 2 ≤ C * c ^ 2 * β := by
    calc (2 * 0 + C * β) * n ^ 2 = (C * β) * n ^ 2 := by ring
      _ ≤ (C * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = C * c ^ 2 * β := by ring
  have h3 : (2 * (hHMInProof_2 * β) + β) * n ^ 2 ≤ (2 * hHMInProof_2 + 1) * c ^ 2 * β := by
    calc (2 * (hHMInProof_2 * β) + β) * n ^ 2 = ((2 * hHMInProof_2 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * hHMInProof_2 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * hHMInProof_2 + 1) * c ^ 2 * β := by ring
  have hexpImpl : hHS_2 * β + (2 * (hHS_2 * β) + β) * n ^ 2 + (2 * 0 + C * β) * n ^ 2 + (2 * (hHMInProof_2 * β) + β) * n ^ 2 ≤
      (RangeStepCondition_2 + hHS_2 + (2 * hHS_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * hHMInProof_2 + 1) * c ^ 2) * β := by
    have e : (RangeStepCondition_2 + hHS_2 + (2 * hHS_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * hHMInProof_2 + 1) * c ^ 2) * β =
        RangeStepCondition_2 * β + (hHS_2 * β + (2 * hHS_2 + 1) * c ^ 2 * β + C * c ^ 2 * β + (2 * hHMInProof_2 + 1) * c ^ 2 * β) := by ring
    rw [e]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h1) h2) h3
  have hpowImpl : l ^ (hHS_2 * β) * l ^ ((2 * (hHS_2 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
      l ^ ((2 * (hHMInProof_2 * β) + β) * n ^ 2) ≤
      l ^ ((RangeStepCondition_2 + hHS_2 + (2 * hHS_2 + 1) * c ^ 2 + C * c ^ 2 + (2 * hHMInProof_2 + 1) * c ^ 2) * β) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right hLogEqMulPos hexpImpl
  calc V.card * l ^ a ≤ l ^ (hHS_2 * β) * l ^ ((2 * (hHS_2 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
        l ^ ((2 * (hHMInProof_2 * β) + β) * n ^ 2) * S.card := hcnt
    _ ≤ _ := Nat.mul_le_mul_right _ hpowImpl

end relIndexSubgroupOf_16

theorem xIdentityPrimeOut (relIndexSubgroupOf_7 : MatrixLieCondition) (relIndexSubgroupOf_5 : MvPolynomialSubgroupCondition_34) (conjInProof_16 : AddSubgroupRowCondition) : MvPolynomialCondition_6 :=
  sublatticeSubEtaleCoordinates_2 relIndexSubgroupOf_7 (xIdentity_82 subgroupClosureLe) relIndexSubgroupOf_5 conjInProof_16 subgroupRelIndexMapMapOfInjective primeOut_7 subgroupClosureLe matrixAeval

end PureShimura.AdicIndexBounds
