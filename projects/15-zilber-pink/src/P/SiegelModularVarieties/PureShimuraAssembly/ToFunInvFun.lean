import Mathlib
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToSubringCondition
set_option autoImplicit false

noncomputable section
namespace PureShimura.PadicFrobenius
open Polynomial
section
variable {p : ℕ} (e : Loc p)

theorem subLeMax_16 (x y : ℂ) : e.v.ν (x - y) ≤ max (e.v.ν x) (e.v.ν y) := by
  have h := e.v.sumLeMul x (-y)
  rwa [← sub_eq_add_neg, AbsoluteValue.map_neg] at h

theorem addIdentity_843 {x y : ℂ} (h : e.v.ν y < e.v.ν x) : e.v.ν (x + y) = e.v.ν x := by
  apply le_antisymm
  · exact (e.v.sumLeMul x y).trans (max_le le_rfl h.le)
  · have h2 : e.v.ν x ≤ max (e.v.ν (x + y)) (e.v.ν y) := by
      have := subLeMax_16 e (x + y) y
      rwa [add_sub_cancel_right] at this
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 h)

theorem addEqMax_7 {x y : ℂ} (h : e.v.ν x ≠ e.v.ν y) :
    e.v.ν (x + y) = max (e.v.ν x) (e.v.ν y) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · rw [add_comm, addIdentity_843 e h1, max_eq_right h1.le]
  · rw [addIdentity_843 e h1, max_eq_left h1.le]

theorem sumLeB_10 {ι : Type} [DecidableEq ι] (t : ι → ℂ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ s : Finset ι, (∀ i ∈ s, e.v.ν (t i) ≤ B) → e.v.ν (∑ i ∈ s, t i) ≤ B := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _; simpa using hB
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (e.v.sumLeMul _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem oneBound_326 (n : ℕ) : e.v.ν (n : ℂ) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (e.v.sumLeMul _ _).trans (max_le ih (by simp))

theorem oneBound_425 (n : ℤ) : e.v.ν (n : ℂ) ≤ 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact_mod_cast oneBound_326 e m
  · push_cast; rw [AbsoluteValue.map_neg]; exact oneBound_326 e m

theorem powerBasisEq_2 : e.v.ν (p : ℂ) = (p : ℝ)⁻¹ := e.v.hp.2

theorem valuePos_227 : 0 < e.v.ν (p : ℂ) := by
  rw [powerBasisEq_2 e]; exact inv_pos.2 (by exact_mod_cast e.v.hp.1.pos)

theorem oneStrictBound_34 : e.v.ν (p : ℂ) < 1 := by
  rw [powerBasisEq_2 e]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt)

theorem oneIdentity_420 (n : ℕ) (h : n.Coprime p) : e.v.ν (n : ℂ) = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 h
  have h1 : ((u : ℂ) * n + (w : ℂ) * p) = 1 := by exact_mod_cast huw
  apply le_antisymm (oneBound_326 e n)
  have h2 := e.v.sumLeMul ((u : ℂ) * n) ((w : ℂ) * p)
  rw [h1, AbsoluteValue.map_one, AbsoluteValue.map_mul, AbsoluteValue.map_mul] at h2
  have h3 : e.v.ν (w : ℂ) * e.v.ν (p : ℂ) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (e.v.ν.nonneg _) (oneBound_425 e w)) (oneStrictBound_34 e)
  rcases le_max_iff.1 h2 with h4 | h4
  · exact le_trans h4 (mul_le_of_le_one_left (e.v.ν.nonneg _) (oneBound_425 e u))
  · exact absurd h4 (not_le.2 h3)

theorem iffUnfoldLoc (a : e.K) : a ∈ e.W ↔ e.v.ν (a : ℂ) ≤ 1 := by
  unfold Loc.W; rw [ValuationSubring.mem_comap]; exact e.valuationLePow_2 _

theorem oneIdentity_209 (b : e.W) (hb : IsUnit b) : e.v.ν ((b : e.K) : ℂ) = 1 := by
  obtain ⟨c, hc⟩ := hb.exists_right_inv
  have h0 : ((b : e.K) : ℂ) * ((c : e.K) : ℂ) = 1 := by
    have := congrArg (fun x : e.W => ((x : e.K) : ℂ)) hc
    simpa using this
  have h1 : e.v.ν ((b : e.K) : ℂ) * e.v.ν ((c : e.K) : ℂ) = 1 := by
    rw [← AbsoluteValue.map_mul, h0, AbsoluteValue.map_one]
  have hb1 := (iffUnfoldLoc e b).1 b.2
  have hc1 := (iffUnfoldLoc e c).1 c.2
  have hb0Impl := e.v.ν.nonneg ((b : e.K) : ℂ)
  have hc0 := e.v.ν.nonneg ((c : e.K) : ℂ)
  apply le_antisymm hb1
  nlinarith

theorem powerBasisEq : ((p : e.W) : e.K) = (p : e.K) := by simp

theorem powIdentity_513 (hW : SubringCountableCondition) (a : e.W) (ha : a ≠ 0) :
    ∃ n : ℕ, e.v.ν ((a : e.K) : ℂ) = e.v.ν (p : ℂ) ^ n := by
  classical
  obtain ⟨⟨_, hϖ, hmax⟩, ⟨_, hc⟩, -⟩ := hW.2 p e
  have hNormEqNormPosIff_4 : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext; rw [powerBasisEq e]; exact e.hϖ
  rw [hNormEqNormPosIff_4] at hmax
  have hmem : ∀ n : ℕ, ∀ x : e.W, x ∈ ((Ideal.span {(p : e.W)}) ^ n • ⊤ : Submodule e.W e.W) ↔
      ∃ b : e.W, b * (p : e.W) ^ n = x := by
    intro n x
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have hex : ∃ n : ℕ, ¬ ∃ b : e.W, b * (p : e.W) ^ n = a := by
    by_contra hNeInProof
    push Not at hNeInProof
    apply ha
    apply hc.toIsHausdorff.haus'
    intro n
    rw [SModEq.zero, hmem]
    exact hNeInProof n
  have hstepImpl : ∃ m, (∃ b : e.W, b * (p : e.W) ^ m = a) ∧ ¬ ∃ b : e.W, b * (p : e.W) ^ (m + 1) = a := by
    by_contra hNeInProof
    push Not at hNeInProof
    obtain ⟨n, hn⟩ := hex
    have hallImpl : ∀ n : ℕ, ∃ b : e.W, b * (p : e.W) ^ n = a := by
      intro n
      induction n with
      | zero => exact ⟨a, by simp⟩
      | succ n ih => exact hNeInProof n ih
    exact hn (hallImpl n)
  obtain ⟨m, ⟨b, hb⟩, hnot⟩ := hstepImpl
  have hbu : IsUnit b := by
    rw [← IsLocalRing.notMem_maximalIdeal, hmax, Ideal.mem_span_singleton']
    rintro ⟨c, hc'⟩
    apply hnot
    refine ⟨c, ?_⟩
    rw [← hb, ← hc', mul_assoc, ← pow_succ']
  subst hb
  refine ⟨m, ?_⟩
  have := oneIdentity_209 e b hbu
  push_cast
  rw [AbsoluteValue.map_mul, this, one_mul, AbsoluteValue.map_pow]

theorem powIdentity_747 (hW : SubringCountableCondition) (a : e.K) (ha : a ≠ 0) :
    ∃ k : ℤ, e.v.ν (a : ℂ) = e.v.ν (p : ℂ) ^ k := by
  rcases e.W.mem_or_inv_mem a with h | h
  · have h0 : (⟨a, h⟩ : e.W) ≠ 0 := fun h0 => ha (by simpa using congrArg Subtype.val h0)
    obtain ⟨n, hn⟩ := powIdentity_513 e hW ⟨a, h⟩ h0
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩
  · have h0 : (⟨a⁻¹, h⟩ : e.W) ≠ 0 := fun h0 => inv_ne_zero ha (by simpa using congrArg Subtype.val h0)
    obtain ⟨n, hn⟩ := powIdentity_513 e hW ⟨a⁻¹, h⟩ h0
    refine ⟨-(n : ℤ), ?_⟩
    have h1 : e.v.ν ((a⁻¹ : e.K) : ℂ) = (e.v.ν (a : ℂ))⁻¹ := by
      rw [Subfield.coe_inv, map_inv₀]
    rw [zpow_neg, zpow_natCast, ← hn]
    change _ = (e.v.ν ((a⁻¹ : e.K) : ℂ))⁻¹
    rw [h1, inv_inv]

theorem valuePos_184 (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ)) :
    0 < e.v.ν w ∧ e.v.ν w < 1 := by
  have hp1 := oneStrictBound_34 e
  have hp0 := valuePos_227 e
  refine ⟨?_, ?_⟩
  · rcases (e.v.ν.nonneg w).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_pow hε.ne'] at hw; linarith
  · by_contra h
    push Not at h
    have : 1 ≤ e.v.ν w ^ ε := one_le_pow₀ h
    linarith

theorem iEqJ_32 (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ))
    (a b : ℂ) (ha : a ∈ e.K) (hb : b ∈ e.K) (ha0 : a ≠ 0) (hb0Impl : b ≠ 0) (i j : ℕ) (hi : i < ε)
    (hj : j < ε) (h : e.v.ν (a * w ^ i) = e.v.ν (b * w ^ j)) : i = j := by
  obtain ⟨k, hk⟩ := powIdentity_747 e hW ⟨a, ha⟩ (fun h0 => ha0 (by simpa using congrArg Subtype.val h0))
  obtain ⟨l, hl⟩ := powIdentity_747 e hW ⟨b, hb⟩ (fun h0 => hb0Impl (by simpa using congrArg Subtype.val h0))
  obtain ⟨h0, h1⟩ := valuePos_184 e ε hε w hw
  change e.v.ν a = _ at hk
  change e.v.ν b = _ at hl
  rw [AbsoluteValue.map_mul, AbsoluteValue.map_mul, AbsoluteValue.map_pow, AbsoluteValue.map_pow,
    hk, hl, ← hw] at h
  have key : ∀ (m : ℤ) (n : ℕ), (e.v.ν w ^ ε) ^ m * e.v.ν w ^ n = e.v.ν w ^ ((ε : ℤ) * m + n) := by
    intro m n
    rw [zpow_add₀ h0.ne', zpow_mul, zpow_natCast, zpow_natCast]
  rw [key, key] at h
  have h2 := zpow_right_injective₀ h0 h1.ne h
  have hi' : (i : ℤ) < ε := by exact_mod_cast hi
  have hj' : (j : ℤ) < ε := by exact_mod_cast hj
  have hi0Impl : (0 : ℤ) ≤ i := by positivity
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have existsDenCast : k = l := by
    rcases lt_trichotomy k l with hlt | heq | hgt
    · exfalso
      have : (ε : ℤ) * k ≤ ε * l - ε := by nlinarith
      linarith
    · exact heq
    · exfalso
      have : (ε : ℤ) * l ≤ ε * k - ε := by nlinarith
      linarith
  subst existsDenCast
  have : (i : ℤ) = j := by linarith
  exact_mod_cast this

theorem sumDistinct_13 {ι : Type} [DecidableEq ι] (t : ι → ℂ) :
    ∀ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → t i ≠ 0 → t j ≠ 0 → e.v.ν (t i) ≠ e.v.ν (t j)) →
      (∀ j ∈ s, e.v.ν (t j) ≤ e.v.ν (∑ i ∈ s, t i)) ∧
        ((∑ i ∈ s, t i) = 0 ∨ ∃ j ∈ s, e.v.ν (∑ i ∈ s, t i) = e.v.ν (t j)) := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro a s ha ih hd
    have ih' := ih (fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert ha]
    by_cases addBoundCls : t a = 0
    · rw [addBoundCls, zero_add]
      refine ⟨?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [addBoundCls, AbsoluteValue.map_zero]; exact e.v.ν.nonneg _
        · exact ih'.1 j hj
      · rcases ih'.2 with h | ⟨j, hj, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j, Finset.mem_insert_of_mem hj, h⟩
    · by_cases hS : (∑ i ∈ s, t i) = 0
      · rw [hS, add_zero]
        refine ⟨?_, Or.inr ⟨a, Finset.mem_insert_self a s, rfl⟩⟩
        intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact le_rfl
        · have := ih'.1 j hj
          rw [hS, AbsoluteValue.map_zero] at this
          exact this.trans (e.v.ν.nonneg _)
      · obtain ⟨j, hj, hjSImpl⟩ := ih'.2.resolve_left hS
        have hj0 : t j ≠ 0 := by
          intro h0
          apply hS
          have : e.v.ν (∑ i ∈ s, t i) = 0 := by rw [hjSImpl, h0, AbsoluteValue.map_zero]
          exact e.v.ν.eq_zero.1 this
        have hjaImpl : a ≠ j := fun h => ha (h ▸ hj)
        have hNeInProof : e.v.ν (t a) ≠ e.v.ν (∑ i ∈ s, t i) := by
          rw [hjSImpl]
          exact hd a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) hjaImpl addBoundCls hj0
        have hmax := addEqMax_7 e hNeInProof
        refine ⟨?_, Or.inr ?_⟩
        · intro i hi
          rw [hmax]
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact le_max_left _ _
          · exact (ih'.1 i hi).trans (le_max_right _ _)
        · rcases le_total (e.v.ν (t a)) (e.v.ν (∑ i ∈ s, t i)) with h | h
          · exact ⟨j, Finset.mem_insert_of_mem hj, by rw [hmax, max_eq_right h, hjSImpl]⟩
          · exact ⟨a, Finset.mem_insert_self a s, by rw [hmax, max_eq_left h]⟩

theorem sumIdentity_822 (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (w : ℂ) (hw : e.v.ν w ^ ε = e.v.ν (p : ℂ))
    {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (c : ι → ℂ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j) (hfl : ∀ i ∈ s, f i < ε) (hc : ∀ i ∈ s, c i ∈ e.K) :
    (∀ j ∈ s, e.v.ν (c j * w ^ f j) ≤ e.v.ν (∑ i ∈ s, c i * w ^ f i)) ∧
      ((∑ i ∈ s, c i * w ^ f i) = 0 ∨
        ∃ j ∈ s, e.v.ν (∑ i ∈ s, c i * w ^ f i) = e.v.ν (c j * w ^ f j)) := by
  apply sumDistinct_13 e (fun i => c i * w ^ f i) s
  intro i hi j hj hij hti htjImpl heq
  have hci : c i ≠ 0 := fun h0 => hti (by simp [h0])
  have hcj : c j ≠ 0 := fun h0 => htjImpl (by simp [h0])
  exact hij (hf i hi j hj (iEqJ_32 e hW ε hε w hw (c i) (c j) (hc i hi) (hc j hj) hci hcj (f i) (f j)
    (hfl i hi) (hfl j hj) heq))

theorem minpolyEqPow (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (A : Type) [Field A] [Algebra A ℂ]
    (hA : ∀ a : A, algebraMap A ℂ a ∈ e.K) (w : ℂ) (hw : w ^ ε = p) :
    minpoly A w = X ^ ε - C (p : A) := by
  have hWiEqLeFloor : e.v.ν w ^ ε = e.v.ν (p : ℂ) := by rw [← AbsoluteValue.map_pow, hw]
  have logHeightLeFinrank : aeval w (X ^ ε - C (p : A)) = 0 := by simp [hw]
  have hmo : (X ^ ε - C (p : A)).Monic := monic_X_pow_sub_C _ hε.ne'
  have hint : IsIntegral A w := ⟨_, hmo, by rw [← aeval_def]; exact logHeightLeFinrank⟩
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmo (minpoly.dvd A w logHeightLeFinrank) ?_).symm
  rw [natDegree_X_pow_sub_C]
  by_contra hlt
  push Not at hlt
  have h0 : aeval w (minpoly A w) = 0 := minpoly.aeval A w
  rw [aeval_eq_sum_range] at h0
  simp_rw [Algebra.smul_def] at h0
  have h3 := (sumIdentity_822 e hW ε hε w hWiEqLeFloor (Finset.range ((minpoly A w).natDegree + 1)) id
    (fun i => algebraMap A ℂ ((minpoly A w).coeff i)) (fun i _ j _ h => h)
    (fun i hi => by rw [Finset.mem_range] at hi; show i < ε; omega) (fun i _ => hA _)).1
    (minpoly A w).natDegree (by simp)
  simp only [id_eq] at h3
  rw [h0] at h3
  have hc : (minpoly A w).coeff (minpoly A w).natDegree = 1 := minpoly.monic hint
  rw [hc, map_one, one_mul, AbsoluteValue.map_zero, AbsoluteValue.map_pow] at h3
  exact absurd h3 (not_le.2 (pow_pos (valuePos_184 e ε hε w hWiEqLeFloor).1 _))

theorem subfieldSubsetClosureMem_5 (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) {ζ : ℂ} (hζ : ζ ^ ε = 1) : ζ ∈ e.K := by
  rw [e.hK.2]
  intro δ hδ
  refine ⟨ζ, Subfield.subset_closure ⟨ε, ?_, hζ⟩, by simpa using hδ⟩
  exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2 (Nat.not_dvd_of_pos_of_lt hε hεp))

end

theorem yEqPow (ε : ℕ) (hε : 0 < ε) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ ε) {v0 c : ℂ}
    (hv0Impl : v0 ^ ε = c) (hp0 : c ≠ 0) (y : ℂ) (hy : y ^ ε = c) : ∃ i < ε, y = ζ ^ i * v0 := by
  have hvImpl : v0 ≠ 0 := by rintro rfl; rw [zero_pow hε.ne'] at hv0Impl; exact hp0 hv0Impl.symm
  have : NeZero ε := ⟨hε.ne'⟩
  obtain ⟨i, hi, h⟩ := hζ.eq_pow_of_pow_eq_one (ξ := y / v0) (by rw [div_pow, hy, hv0Impl, div_self hp0])
  exact ⟨i, hi, by rw [h, div_mul_cancel₀ _ hvImpl]⟩


section
variable {p : ℕ} (e : Loc p)

theorem xMembership_58 (hG : FiniteDimensionalFinrankCondition) (F' : IntermediateField e.K ℂ) [Algebra.IsAlgebraic e.K F'] (x : ℂ)
    (hx : IsAlgebraic F' x) (h : ∀ τ : ℂ ≃+* ℂ, e.subsemiringDep τ → (∀ a ∈ F', τ a = a) → τ x = x) : x ∈ F' := by
  classical
  by_contra hn
  have hi : IsIntegral F' x := hx.isIntegral
  have hsep : (minpoly F' x).Separable := (minpoly.irreducible hi).separable
  have hdegImpl : (minpoly F' x).natDegree ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.1 h1
    apply hn
    rw [← ha]
    exact a.2
  have hpos := minpoly.natDegree_pos hi
  have hcard : Fintype.card ((minpoly F' x).rootSet ℂ) = (minpoly F' x).natDegree :=
    card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hx' : x ∈ (minpoly F' x).rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨minpoly.ne_zero hi, minpoly.aeval F' x⟩
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (α := (minpoly F' x).rootSet ℂ) (by omega) ⟨x, hx'⟩
  have hy' := y.2
  rw [mem_rootSet] at hy'
  obtain ⟨τ, hτ, hFixingSubgroupEqIntermediateField, hInlEqBy⟩ := hG p e F' x y.1 inferInstance hx hy'.2
  apply hy
  apply Subtype.ext
  show y.1 = x
  rw [← hInlEqBy]
  exact h τ hτ hFixingSubgroupEqIntermediateField

theorem xMembership_41 (hG : FiniteDimensionalFinrankCondition) (x : ℂ) (hx : IsAlgebraic e.K x)
    (h : ∀ τ : ℂ ≃+* ℂ, e.subsemiringDep τ → (∀ a : e.K, τ a = a) → τ x = x) : x ∈ e.K := by
  have := xMembership_58 e hG ⊥ x (hx.tower_top (L := (⊥ : IntermediateField e.K ℂ)))
    (fun τ hτ hF => h τ hτ (fun a => hF _ (IntermediateField.algebraMap_mem _ a)))
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 this
  rw [← ha]
  exact a.2

theorem algebraMapMembership_51 (a : (⊥ : IntermediateField e.K ℂ)) :
    algebraMap (⊥ : IntermediateField e.K ℂ) ℂ a ∈ e.K := by
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.1 a.2
  show (a : ℂ) ∈ e.K
  rw [← hb]
  exact b.2

theorem subsemiringDepEqY (hW : SubringCountableCondition) (hG : FiniteDimensionalFinrankCondition) (ε : ℕ) (hε : 0 < ε) (x y : ℂ) (hx : x ^ ε = p)
    (hy : y ^ ε = p) : ∃ τ : ℂ ≃+* ℂ, e.subsemiringDep τ ∧ (∀ a : e.K, τ a = a) ∧ τ x = y := by
  have hm := minpolyEqPow e hW ε hε (⊥ : IntermediateField e.K ℂ) (algebraMapMembership_51 e) x hx
  have hxi : IsAlgebraic (⊥ : IntermediateField e.K ℂ) x := by
    refine ⟨X ^ ε - C (p : (⊥ : IntermediateField e.K ℂ)), (monic_X_pow_sub_C _ hε.ne').ne_zero, ?_⟩
    simp [hx]
  obtain ⟨τ, hτ, hFixingSubgroupEqIntermediateField, hInlEqBy⟩ := hG p e ⊥ x y inferInstance hxi (by rw [hm]; simp [hy])
  exact ⟨τ, hτ, fun a => hFixingSubgroupEqIntermediateField _ (IntermediateField.algebraMap_mem _ a), hInlEqBy⟩

theorem isIntegralInProof_126 (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hv0Impl : v0 ^ ε = p) : IsIntegral e.K v0 := by
  refine ⟨X ^ ε - C (p : e.K), monic_X_pow_sub_C _ hε.ne', ?_⟩
  rw [← aeval_def]
  simp [hv0Impl]

theorem intermediateFieldIdentity_39 (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hv0Impl : v0 ^ ε = p) :
    (IntermediateField.adjoin.powerBasis (isIntegralInProof_126 e ε hε v0 hv0Impl)).dim = ε := by
  show (minpoly e.K v0).natDegree = ε
  rw [minpolyEqPow e hW ε hε e.K (fun a => a.2) v0 hv0Impl, natDegree_X_pow_sub_C]

theorem intermediateFieldIdentity_50 {v0 : ℂ} (hx : IsIntegral e.K v0) (y : IntermediateField.adjoin e.K {v0}) :
    (y : ℂ) = ∑ i : Fin (IntermediateField.adjoin.powerBasis hx).dim,
      (((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ) := by
  conv_lhs => rw [← (IntermediateField.adjoin.powerBasis hx).basis.sum_repr y]
  rw [IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IntermediateField.coe_smul, PowerBasis.coe_basis, IntermediateField.adjoin.powerBasis_gen,
    IntermediateField.coe_pow, IntermediateField.AdjoinSimple.coe_gen, Algebra.smul_def]
  rfl

theorem bMemIntermediateField (v0 b : ℂ) (hb : b ∈ e.K) : b ∈ IntermediateField.adjoin e.K {v0} :=
  IntermediateField.algebraMap_mem _ (⟨b, hb⟩ : e.K)

theorem v0MemIntermediateField (v0 : ℂ) : v0 ∈ IntermediateField.adjoin e.K {v0} :=
  IntermediateField.mem_adjoin_simple_self (F := e.K) (α := v0)

theorem intermediateFieldIdentity_61 (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hVDistinct : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : IntermediateField.adjoin e.K {v0}) :
    (∀ i, e.v.ν ((((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ))
        ≤ e.v.ν (y : ℂ)) ∧
      ((y : ℂ) = 0 ∨ ∃ i, e.v.ν (y : ℂ) =
        e.v.ν ((((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ) * v0 ^ (i : ℕ))) := by
  classical
  have h := sumIdentity_822 e hW ε hε v0 hVDistinct Finset.univ
    (fun i : Fin (IntermediateField.adjoin.powerBasis hx).dim => (i : ℕ))
    (fun i => (((IntermediateField.adjoin.powerBasis hx).basis.repr y i : e.K) : ℂ))
    (fun i _ j _ h => Fin.ext h) (fun i _ => by rw [← hdim]; exact i.2)
    (fun i _ => ((IntermediateField.adjoin.powerBasis hx).basis.repr y i).2)
  rw [intermediateFieldIdentity_50 e hx y]
  refine ⟨fun i => h.1 i (Finset.mem_univ i), ?_⟩
  rcases h.2 with h0 | ⟨j, -, hj⟩
  · exact Or.inl h0
  · exact Or.inr ⟨j, hj⟩

theorem powIdentity_1016 (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hVDistinct : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) (hy0 : y ≠ 0) :
    ∃ k : ℤ, e.v.ν y = e.v.ν v0 ^ k := by
  obtain ⟨-, h2⟩ := intermediateFieldIdentity_61 e hW ε hε v0 hVDistinct hx hdim ⟨y, hy⟩
  rcases h2 with h0 | ⟨i, hi⟩
  · exact absurd h0 hy0
  · have hc0 : ((IntermediateField.adjoin.powerBasis hx).basis.repr ⟨y, hy⟩ i : e.K) ≠ 0 := by
      intro h0
      apply hy0
      have : e.v.ν y = 0 := by
        change e.v.ν ((⟨y, hy⟩ : IntermediateField.adjoin e.K {v0}) : ℂ) = 0
        rw [hi, h0]
        simp
      exact e.v.ν.eq_zero.1 this
    obtain ⟨k, hk⟩ := powIdentity_747 e hW _ hc0
    refine ⟨(ε : ℤ) * k + ((i : ℕ) : ℤ), ?_⟩
    have h0 := (valuePos_184 e ε hε v0 hVDistinct).1
    change e.v.ν ((⟨y, hy⟩ : IntermediateField.adjoin e.K {v0}) : ℂ) = _
    rw [hi, AbsoluteValue.map_mul, AbsoluteValue.map_pow, hk, ← hVDistinct, zpow_add₀ h0.ne', zpow_mul,
      zpow_natCast, zpow_natCast]

theorem absoluteValueMapZeroLe (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hVDistinct : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (hx : IsIntegral e.K v0) (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε)
    (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) (h1 : e.v.ν y < 1) : e.v.ν y ≤ e.v.ν v0 := by
  by_cases hy0 : y = 0
  · rw [hy0, AbsoluteValue.map_zero]
    exact e.v.ν.nonneg _
  obtain ⟨k, hk⟩ := powIdentity_1016 e hW ε hε v0 hVDistinct hx hdim y hy hy0
  obtain ⟨h0, h1Impl⟩ := valuePos_184 e ε hε v0 hVDistinct
  rw [hk] at h1 ⊢
  have hk1Impl : 1 ≤ k := by
    by_contra hlt
    push Not at hlt
    have : (1 : ℝ) ≤ e.v.ν v0 ^ k := one_le_zpow_of_nonpos₀ h0 h1Impl.le (by omega)
    linarith
  calc e.v.ν v0 ^ k ≤ e.v.ν v0 ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ h0 h1Impl.le hk1Impl
    _ = e.v.ν v0 := zpow_one _

theorem subLtOne_28 (hW : SubringCountableCondition) (τ : ℂ ≃+* ℂ) (hτ : e.subsemiringDep τ) (hFixingSubgroupMembership : ∀ a : e.K, τ a = a) (y : ℂ)
    (hy : e.v.ν y ≤ 1) : e.v.ν (τ y - y) < 1 := by
  obtain ⟨a, ha⟩ := (hW.2 p e).2.2.2.2.2.2.1 ⟨y, (e.valuationLePow_2 y).2 hy⟩
  have h1 : e.v.ν (y - ((a : e.K) : ℂ)) < 1 := ha
  have h2 : τ y - y = τ (y - ((a : e.K) : ℂ)) - (y - ((a : e.K) : ℂ)) := by
    rw [map_sub, hFixingSubgroupMembership]
    ring
  rw [h2]
  calc e.v.ν (τ (y - ((a : e.K) : ℂ)) - (y - ((a : e.K) : ℂ)))
      ≤ max (e.v.ν (τ (y - ((a : e.K) : ℂ)))) (e.v.ν (y - ((a : e.K) : ℂ))) := subLeMax_16 e _ _
    _ < 1 := by rw [hτ]; simpa using h1

theorem intermediateFieldMembership_17 (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ) (hv0Impl : v0 ^ ε = p)
    (hx : IsIntegral e.K v0) (g : ℂ →+* ℂ) (hg : ∀ a : e.K, g a ∈ e.K) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) : g y ∈ IntermediateField.adjoin e.K {v0} := by
  have hζ := Complex.isPrimitiveRoot_exp ε hε.ne'
  have hgvImpl : (g v0) ^ ε = p := by rw [← map_pow, hv0Impl, map_natCast]
  obtain ⟨i, -, hi⟩ := yEqPow ε hε hζ hv0Impl (by exact_mod_cast e.v.hp.1.ne_zero) (g v0) hgvImpl
  have hAdjoinMembership_2 := subfieldSubsetClosureMem_5 e ε hε hεp hζ.pow_eq_one
  have hy' := intermediateFieldIdentity_50 e hx ⟨y, hy⟩
  change y = _ at hy'
  rw [hy', map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_mul, map_pow, hi]
  exact mul_mem (bMemIntermediateField e v0 _ (hg _))
    (pow_mem (mul_mem (pow_mem (bMemIntermediateField e v0 _ hAdjoinMembership_2) _) (v0MemIntermediateField e v0)) _)

theorem hyMapSumEq {v0 : ℂ} (hx : IsIntegral e.K v0) (g1 g2 : ℂ →+* ℂ) (h1 : ∀ a : e.K, g1 a = a)
    (h2 : ∀ a : e.K, g2 a = a) (hvImpl : g1 v0 = g2 v0) (y : ℂ) (hy : y ∈ IntermediateField.adjoin e.K {v0}) :
    g1 y = g2 y := by
  have hy' := intermediateFieldIdentity_50 e hx ⟨y, hy⟩
  change y = _ at hy'
  rw [hy', map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, h1, h2, hvImpl]

theorem yMembership_25 (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ)
    (hVDistinct : e.v.ν v0 ^ ε = e.v.ν (p : ℂ)) (hx : IsIntegral e.K v0)
    (hdim : (IntermediateField.adjoin.powerBasis hx).dim = ε) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ ε)
    (τ : ℂ →+* ℂ) (hFixingSubgroupMembership : ∀ a : e.K, τ a = a) (hMulIdentity_12 : τ v0 = ζ * v0) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) (hYIdentity_3 : τ y = y) : y ∈ e.K := by
  classical
  have hy' := intermediateFieldIdentity_50 e hx ⟨y, hy⟩
  change y = _ at hy'
  set pb := IntermediateField.adjoin.powerBasis hx with hpb
  set c : Fin pb.dim → e.K := fun i => pb.basis.repr ⟨y, hy⟩ i with hc
  have hAdjoinMembership_2 := subfieldSubsetClosureMem_5 e ε hε hεp hζ.pow_eq_one
  have hDimIdentity_23 : τ y = ∑ i : Fin pb.dim, (c i : ℂ) * ζ ^ (i : ℕ) * v0 ^ (i : ℕ) := by
    conv_lhs => rw [hy']
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hFixingSubgroupMembership, hMulIdentity_12, mul_pow]
    ring
  have hdiff : ∑ i : Fin pb.dim, (c i : ℂ) * (ζ ^ (i : ℕ) - 1) * v0 ^ (i : ℕ) = 0 := by
    have e1 : ∑ i : Fin pb.dim, (c i : ℂ) * (ζ ^ (i : ℕ) - 1) * v0 ^ (i : ℕ) = τ y - y := by
      rw [hDimIdentity_23]
      conv_rhs => rw [hy']
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, hYIdentity_3, sub_self]
  have hv0Impl : v0 ≠ 0 := by
    intro h0
    have := (valuePos_184 e ε hε v0 hVDistinct).1
    rw [h0, AbsoluteValue.map_zero] at this
    exact lt_irrefl _ this
  have htermImpl : ∀ j : Fin pb.dim, (j : ℕ) ≠ 0 → (c j : ℂ) = 0 := by
    intro j hj
    have hm := (sumIdentity_822 e hW ε hε v0 hVDistinct Finset.univ (fun i : Fin pb.dim => (i : ℕ))
      (fun i => (c i : ℂ) * (ζ ^ (i : ℕ) - 1)) (fun i _ j _ h => Fin.ext h)
      (fun i _ => by rw [← hdim]; exact i.2)
      (fun i _ => mul_mem (c i).2 (sub_mem (pow_mem hAdjoinMembership_2 _) (one_mem _)))).1 j (Finset.mem_univ _)
    beta_reduce at hm
    rw [hdiff, AbsoluteValue.map_zero] at hm
    have h0 : (c j : ℂ) * (ζ ^ (j : ℕ) - 1) * v0 ^ (j : ℕ) = 0 :=
      e.v.ν.eq_zero.1 (le_antisymm hm (e.v.ν.nonneg _))
    have hz : ζ ^ (j : ℕ) - 1 ≠ 0 :=
      sub_ne_zero.2 (hζ.pow_ne_one_of_pos_of_lt hj (by rw [← hdim]; exact j.2))
    rcases mul_eq_zero.1 h0 with h | h
    · exact (mul_eq_zero.1 h).resolve_right hz
    · exact absurd h (pow_ne_zero _ hv0Impl)
  have h0d : 0 < pb.dim := by rw [hdim]; exact hε
  rw [hy', Finset.sum_eq_single ⟨0, h0d⟩]
  · simp only [pow_zero, mul_one]
    exact (c _).2
  · intro j _ hj
    rw [htermImpl j (fun h => hj (Fin.ext h)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end

section
variable {p : ℕ} (e : Loc p)

theorem powIdentity_611 (ε : ℕ) (v0 : ℂ) (hv0Impl : v0 ^ ε = p) : e.v.ν v0 ^ ε = e.v.ν (p : ℂ) := by
  rw [← AbsoluteValue.map_pow, hv0Impl]

include e in
theorem v0NeZero (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hv0Impl : v0 ^ ε = p) : v0 ≠ 0 := by
  rintro rfl
  rw [zero_pow hε.ne'] at hv0Impl
  exact (by exact_mod_cast e.v.hp.1.ne_zero : (p : ℂ) ≠ 0) hv0Impl.symm

theorem powIdentityIsIntegralLe (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hv0Impl : v0 ^ ε = p) (y : ℂ)
    (hy : y ∈ IntermediateField.adjoin e.K {v0}) (h1 : e.v.ν y < 1) : e.v.ν y ≤ e.v.ν v0 :=
  absoluteValueMapZeroLe e hW ε hε v0 (powIdentity_611 e ε v0 hv0Impl) (isIntegralInProof_126 e ε hε v0 hv0Impl)
    (intermediateFieldIdentity_39 e hW ε hε v0 hv0Impl) y hy h1

abbrev subfieldInProof_122 (v0 : ℂ) : Subfield ℂ := (IntermediateField.adjoin e.K {v0}).toSubfield

abbrev valuationSubringSubfield (v0 : ℂ) : ValuationSubring (subfieldInProof_122 e v0) := e.w.V.comap (subfieldInProof_122 e v0).subtype

theorem iffValuationSubringMemComap (v0 : ℂ) (x : subfieldInProof_122 e v0) : x ∈ valuationSubringSubfield e v0 ↔ e.v.ν (x : ℂ) ≤ 1 := by
  rw [ValuationSubring.mem_comap]
  exact e.valuationLePow_2 _

theorem mulIffSubfield (v0 : ℂ) (x z : valuationSubringSubfield e v0) (hz : ((z : subfieldInProof_122 e v0) : ℂ) ≠ 0) :
    (∃ a : valuationSubringSubfield e v0, a * z = x) ↔
      e.v.ν ((x : subfieldInProof_122 e v0) : ℂ) ≤ e.v.ν ((z : subfieldInProof_122 e v0) : ℂ) := by
  constructor
  · rintro ⟨a, rfl⟩
    have ha := (iffValuationSubringMemComap e v0 a).1 a.2
    show e.v.ν (((a : subfieldInProof_122 e v0) : ℂ) * ((z : subfieldInProof_122 e v0) : ℂ)) ≤ _
    rw [AbsoluteValue.map_mul]
    exact mul_le_of_le_one_left (e.v.ν.nonneg _) ha
  · intro h
    have hz' : (z : subfieldInProof_122 e v0) ≠ 0 := fun h0 => hz (by rw [h0]; rfl)
    refine ⟨⟨(x : subfieldInProof_122 e v0) / z, ?_⟩, ?_⟩
    · rw [iffValuationSubringMemComap]
      show e.v.ν (((x : subfieldInProof_122 e v0) : ℂ) / ((z : subfieldInProof_122 e v0) : ℂ)) ≤ 1
      rw [map_div₀]
      exact div_le_one_of_le₀ h (e.v.ν.nonneg _)
    · apply Subtype.ext
      show (x : subfieldInProof_122 e v0) / z * z = x
      exact div_mul_cancel₀ _ hz'

theorem isLocalRingIffSubfield (v0 : ℂ) (x : valuationSubringSubfield e v0) :
    x ∈ IsLocalRing.maximalIdeal (valuationSubringSubfield e v0) ↔ e.v.ν ((x : subfieldInProof_122 e v0) : ℂ) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hx1 := (iffValuationSubringMemComap e v0 x).1 x.2
  constructor
  · intro hnuImpl
    rcases hx1.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hnuImpl
      have hx0 : (x : subfieldInProof_122 e v0) ≠ 0 := by
        intro h0
        rw [h0] at h
        simp at h
      have hinv : (x : subfieldInProof_122 e v0)⁻¹ ∈ valuationSubringSubfield e v0 := by
        rw [iffValuationSubringMemComap]
        show e.v.ν (((x : subfieldInProof_122 e v0) : ℂ))⁻¹ ≤ 1
        rw [map_inv₀, h, inv_one]
      exact IsUnit.of_mul_eq_one (a := x) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hx0))
  · intro h hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have h2 : ((x : subfieldInProof_122 e v0) : ℂ) * ((y : subfieldInProof_122 e v0) : ℂ) = 1 :=
      congrArg (fun t : valuationSubringSubfield e v0 => ((t : subfieldInProof_122 e v0) : ℂ)) hy
    have h3 := congrArg e.v.ν h2
    rw [AbsoluteValue.map_mul, AbsoluteValue.map_one] at h3
    have hy1 := (iffValuationSubringMemComap e v0 y).1 y.2
    have := mul_le_of_le_one_right (e.v.ν.nonneg ((x : subfieldInProof_122 e v0) : ℂ)) hy1
    linarith

theorem isLocalRingIffSubfield_2 (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hv0Impl : v0 ^ ε = p)
    (x : valuationSubringSubfield e v0) :
    x ∈ IsLocalRing.maximalIdeal (valuationSubringSubfield e v0) ↔ e.v.ν ((x : subfieldInProof_122 e v0) : ℂ) ≤ e.v.ν v0 := by
  rw [isLocalRingIffSubfield]
  constructor
  · intro h
    exact powIdentityIsIntegralLe e hW ε hε v0 hv0Impl _ (x : subfieldInProof_122 e v0).2 h
  · intro h
    exact lt_of_le_of_lt h (valuePos_184 e ε hε v0 (powIdentity_611 e ε v0 hv0Impl)).2

theorem isLocalRingEqIdeal (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hv0Impl : v0 ^ ε = p)
    (elimInr_5 : valuationSubringSubfield e v0) (elimInrSubfield : ((elimInr_5 : subfieldInProof_122 e v0) : ℂ) = v0) :
    IsLocalRing.maximalIdeal (valuationSubringSubfield e v0) = Ideal.span {elimInr_5} := by
  ext x
  rw [isLocalRingIffSubfield_2 e hW ε hε v0 hv0Impl, Ideal.mem_span_singleton',
    mulIffSubfield e v0 x elimInr_5 (by rw [elimInrSubfield]; exact v0NeZero e ε hε v0 hv0Impl), elimInrSubfield]

theorem idealIffSubfield (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hv0Impl : v0 ^ ε = p) (elimInr_5 : valuationSubringSubfield e v0)
    (elimInrSubfield : ((elimInr_5 : subfieldInProof_122 e v0) : ℂ) = v0) (n : ℕ) (x : valuationSubringSubfield e v0) :
    x ∈ (Ideal.span {elimInr_5} ^ n • ⊤ : Submodule (valuationSubringSubfield e v0) (valuationSubringSubfield e v0)) ↔
      e.v.ν ((x : subfieldInProof_122 e v0) : ℂ) ≤ e.v.ν v0 ^ n := by
  have hc : (((elimInr_5 ^ n : valuationSubringSubfield e v0) : subfieldInProof_122 e v0) : ℂ) = v0 ^ n := by
    rw [show (((elimInr_5 ^ n : valuationSubringSubfield e v0) : subfieldInProof_122 e v0) : ℂ) = (((elimInr_5 : valuationSubringSubfield e v0) : subfieldInProof_122 e v0) : ℂ) ^ n from rfl, elimInrSubfield]
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton',
    mulIffSubfield e v0 x (elimInr_5 ^ n) (by rw [hc]; exact pow_ne_zero _ (v0NeZero e ε hε v0 hv0Impl)), hc,
    AbsoluteValue.map_pow]

theorem isPrincipalIdealRingInProof_3 (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hv0Impl : v0 ^ ε = p) :
    IsPrincipalIdealRing (valuationSubringSubfield e v0) := by
  classical
  have hVDistinct := powIdentity_611 e ε v0 hv0Impl
  obtain ⟨h0, h1⟩ := valuePos_184 e ε hε v0 hVDistinct
  have hvalImpl : ∀ x : valuationSubringSubfield e v0, ((x : subfieldInProof_122 e v0) : ℂ) ≠ 0 →
      ∃ n : ℕ, e.v.ν ((x : subfieldInProof_122 e v0) : ℂ) = e.v.ν v0 ^ n := by
    intro x hx0
    obtain ⟨k, hk⟩ := powIdentity_1016 e hW ε hε v0 hVDistinct (isIntegralInProof_126 e ε hε v0 hv0Impl)
      (intermediateFieldIdentity_39 e hW ε hε v0 hv0Impl) _ (x : subfieldInProof_122 e v0).2 hx0
    have hk0Impl : 0 ≤ k := by
      by_contra hlt
      push Not at hlt
      have hx1 := (iffValuationSubringMemComap e v0 x).1 x.2
      rw [hk] at hx1
      have := one_lt_zpow_of_neg₀ h0 h1 hlt
      linarith
    exact ⟨k.toNat, by rw [hk, ← zpow_natCast, Int.toNat_of_nonneg hk0Impl]⟩
  refine ⟨fun I => ?_⟩
  by_cases hI : ∃ x ∈ I, ((x : subfieldInProof_122 e v0) : ℂ) ≠ 0
  · have hex : ∃ n : ℕ, ∃ x ∈ I, ((x : subfieldInProof_122 e v0) : ℂ) ≠ 0 ∧
        e.v.ν ((x : subfieldInProof_122 e v0) : ℂ) = e.v.ν v0 ^ n := by
      obtain ⟨x, hxI, hx0⟩ := hI
      obtain ⟨n, hn⟩ := hvalImpl x hx0
      exact ⟨n, x, hxI, hx0, hn⟩
    obtain ⟨x, hxI, hx0, hxn⟩ := Nat.find_spec hex
    refine ⟨⟨x, ?_⟩⟩
    apply le_antisymm
    · intro y hyI
      show y ∈ Ideal.span {x}
      rw [Ideal.mem_span_singleton', mulIffSubfield e v0 y x hx0, hxn]
      by_cases hy0 : ((y : subfieldInProof_122 e v0) : ℂ) = 0
      · rw [hy0, AbsoluteValue.map_zero]
        exact pow_nonneg h0.le _
      · obtain ⟨m, hm⟩ := hvalImpl y hy0
        rw [hm]
        exact pow_le_pow_of_le_one h0.le h1.le (Nat.find_min' hex ⟨y, hyI, hy0, hm⟩)
    · show Ideal.span {x} ≤ I
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact hxI
  · push Not at hI
    refine ⟨⟨0, ?_⟩⟩
    show I = Ideal.span {0}
    rw [Ideal.span_singleton_eq_bot.2 rfl, eq_bot_iff]
    intro y hy
    rw [Ideal.mem_bot]
    exact Subtype.ext (Subtype.ext (hI y hy))

theorem isNoetherianRingInProof_6 (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hv0Impl : v0 ^ ε = p) :
    IsNoetherianRing (valuationSubringSubfield e v0) := by
  have := isPrincipalIdealRingInProof_3 e hW ε hε v0 hv0Impl
  infer_instance

theorem isAdicCompleteIsLocalRing_3 (hW : SubringCountableCondition) : IsAdicComplete (IsLocalRing.maximalIdeal e.W) e.W := by
  obtain ⟨⟨_, hϖ, hmax⟩, ⟨_, hc⟩, -⟩ := hW.2 p e
  have hNormEqNormPosIff_4 : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext
    rw [powerBasisEq e]
    exact e.hϖ
  rw [hmax, hNormEqNormPosIff_4]
  exact hc

def subfieldInProof_120 (v0 : ℂ) : e.K →+* subfieldInProof_122 e v0 :=
  e.K.subtype.codRestrict (subfieldInProof_122 e v0) (fun a => bMemIntermediateField e v0 _ a.2)

def subfieldSubtype (v0 : ℂ) : e.W →+* valuationSubringSubfield e v0 :=
  ((subfieldInProof_120 e v0).comp e.W.subtype).codRestrict (valuationSubringSubfield e v0)
    (fun a => (iffValuationSubringMemComap e v0 _).2 ((iffUnfoldLoc e a).1 a.2))

theorem subfieldEqOne_2 (v0 : ℂ) (x : valuationSubringSubfield e v0) (hx : IsUnit x) :
    e.v.ν ((x : subfieldInProof_122 e v0) : ℂ) = 1 := by
  have h1 := (iffValuationSubringMemComap e v0 x).1 x.2
  have h2 : ¬ e.v.ν ((x : subfieldInProof_122 e v0) : ℂ) < 1 := by
    rw [← isLocalRingIffSubfield]
    exact IsLocalRing.notMem_maximalIdeal.2 hx
  linarith [not_lt.1 h2]

instance instIsLocalHomSubfieldSubtype (v0 : ℂ) : IsLocalHom (subfieldSubtype e v0) := by
  refine ⟨fun a ha => ?_⟩
  have h1 : e.v.ν ((a : e.K) : ℂ) = 1 := subfieldEqOne_2 e v0 _ ha
  have ha0 : (a : e.K) ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
  have hinv : (a : e.K)⁻¹ ∈ e.W := by
    rw [iffUnfoldLoc]
    show e.v.ν (((a : e.K) : ℂ))⁻¹ ≤ 1
    rw [map_inv₀, h1, inv_one]
  exact IsUnit.of_mul_eq_one (a := a) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))

theorem isAlgClosedIsLocalRing_4 (hW : SubringCountableCondition) (v0 : ℂ) : IsAlgClosed (IsLocalRing.ResidueField (valuationSubringSubfield e v0)) := by
  have := (hW.2 p e).2.2.2.2.2.1
  have hsurj : Function.Surjective (IsLocalRing.ResidueField.map (subfieldSubtype e v0)) := by
    intro r
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    have hx1 := (iffValuationSubringMemComap e v0 x).1 x.2
    obtain ⟨a, ha⟩ := (hW.2 p e).2.2.2.2.2.2.1 ⟨((x : subfieldInProof_122 e v0) : ℂ), (e.valuationLePow_2 _).2 hx1⟩
    refine ⟨IsLocalRing.residue e.W a, ?_⟩
    rw [IsLocalRing.ResidueField.map_residue]
    apply Ideal.Quotient.eq.2
    rw [isLocalRingIffSubfield]
    have h : e.v.ν (((x : subfieldInProof_122 e v0) : ℂ) - ((a : e.K) : ℂ)) < 1 := ha
    have h' : e.v.ν ((((subfieldSubtype e v0 a - x : valuationSubringSubfield e v0)) : subfieldInProof_122 e v0) : ℂ) =
        e.v.ν (((x : subfieldInProof_122 e v0) : ℂ) - ((a : e.K) : ℂ)) := by
      rw [← AbsoluteValue.map_neg]
      congr 1
      show -(((a : e.K) : ℂ) - ((x : subfieldInProof_122 e v0) : ℂ)) = ((x : subfieldInProof_122 e v0) : ℂ) - ((a : e.K) : ℂ)
      ring
    rw [h']
    exact h
  exact IsAlgClosed.of_ringEquiv _ _ (RingEquiv.ofBijective _ ⟨RingHom.injective _, hsurj⟩)

end

section
variable {p : ℕ} (e : Loc p)

theorem powBoundInProof_1790 (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hVDistinct : e.v.ν v0 ^ ε = e.v.ν (p : ℂ))
    (c : ℂ) (hc : c ∈ e.K) (i : ℕ) (hi : i < ε) (k : ℤ)
    (h : e.v.ν c * e.v.ν v0 ^ i ≤ e.v.ν (p : ℂ) ^ k) : e.v.ν c ≤ e.v.ν (p : ℂ) ^ k := by
  by_cases hc0 : c = 0
  · rw [hc0, AbsoluteValue.map_zero]
    exact (zpow_pos (valuePos_227 e) _).le
  obtain ⟨j, hj⟩ := powIdentity_747 e hW ⟨c, hc⟩ (fun h0 => hc0 (by simpa using congrArg Subtype.val h0))
  change e.v.ν c = _ at hj
  obtain ⟨h0, h1⟩ := valuePos_184 e ε hε v0 hVDistinct
  rw [hj] at h ⊢
  have key : ∀ m : ℤ, e.v.ν (p : ℂ) ^ m = e.v.ν v0 ^ ((ε : ℤ) * m) := by
    intro m
    rw [← hVDistinct, zpow_mul, zpow_natCast]
  rw [key j, key k, ← zpow_natCast (e.v.ν v0) i, ← zpow_add₀ h0.ne'] at h
  rw [key j, key k]
  have h2 := (zpow_le_zpow_iff_right_of_lt_one₀ h0 h1).1 h
  apply zpow_le_zpow_right_of_le_one₀ h0 h1.le
  have hi' : (i : ℤ) < ε := by exact_mod_cast hi
  have hkj : k ≤ j := by
    by_contra hlt
    push Not at hlt
    have : (ε : ℤ) * (j + 1) ≤ ε * k := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith
  exact mul_le_mul_of_nonneg_left hkj (by positivity)

abbrev intermediateFieldAdjoin_46 (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hv0Impl : v0 ^ ε = p) :=
  IntermediateField.adjoin.powerBasis (isIntegralInProof_126 e ε hε v0 hv0Impl)

theorem basisLePow (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hv0Impl : v0 ^ ε = p)
    (y : IntermediateField.adjoin e.K {v0}) (k : ℤ) (hy : e.v.ν (y : ℂ) ≤ e.v.ν (p : ℂ) ^ k)
    (i : Fin (intermediateFieldAdjoin_46 e ε hε v0 hv0Impl).dim) :
    e.v.ν (((intermediateFieldAdjoin_46 e ε hε v0 hv0Impl).basis.repr y i : e.K) : ℂ) ≤ e.v.ν (p : ℂ) ^ k := by
  have hVDistinct := powIdentity_611 e ε v0 hv0Impl
  have hdim := intermediateFieldIdentity_39 e hW ε hε v0 hv0Impl
  have h := (intermediateFieldIdentity_61 e hW ε hε v0 hVDistinct (isIntegralInProof_126 e ε hε v0 hv0Impl) hdim y).1 i
  rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow] at h
  exact powBoundInProof_1790 e hW ε hε v0 hVDistinct _ (Subtype.prop _) i (lt_of_lt_of_eq i.2 hdim) k (h.trans hy)

theorem isLocalRingIffPow (hW : SubringCountableCondition) (n : ℕ) (a : e.W) :
    a ∈ (IsLocalRing.maximalIdeal e.W ^ n • ⊤ : Submodule e.W e.W) ↔
      e.v.ν ((a : e.K) : ℂ) ≤ e.v.ν (p : ℂ) ^ n := by
  obtain ⟨⟨_, hϖ, hmax⟩, -⟩ := hW.2 p e
  have hNormEqNormPosIff_4 : (⟨e.ϖ.1, hϖ⟩ : e.W) = (p : e.W) := by
    apply Subtype.ext
    rw [powerBasisEq e]
    exact e.hϖ
  rw [hmax, hNormEqNormPosIff_4, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have mulRingNorm : (p : e.K) ≠ 0 := by exact_mod_cast e.v.hp.1.ne_zero
  constructor
  · rintro ⟨b, rfl⟩
    have hb := (iffUnfoldLoc e b).1 b.2
    have hc : (((b * (p : e.W) ^ n : e.W) : e.K) : ℂ) = ((b : e.K) : ℂ) * (p : ℂ) ^ n := by
      push_cast
      rfl
    rw [hc, AbsoluteValue.map_mul, AbsoluteValue.map_pow]
    exact mul_le_of_le_one_left (pow_nonneg (e.v.ν.nonneg _) _) hb
  · intro h
    refine ⟨⟨(a : e.K) / (p : e.K) ^ n, ?_⟩, ?_⟩
    · rw [iffUnfoldLoc]
      have hc : (((a : e.K) / (p : e.K) ^ n : e.K) : ℂ) = ((a : e.K) : ℂ) / (p : ℂ) ^ n := by
        push_cast
        rfl
      rw [hc, map_div₀, AbsoluteValue.map_pow]
      exact div_le_one_of_le₀ h (pow_nonneg (e.v.ν.nonneg _) _)
    · apply Subtype.ext
      show (a : e.K) / (p : e.K) ^ n * (((p : e.W) ^ n : e.W) : e.K) = a
      rw [show (((p : e.W) ^ n : e.W) : e.K) = (p : e.K) ^ n by push_cast; rfl]
      exact div_mul_cancel₀ _ (pow_ne_zero _ mulRingNorm)

theorem isAdicCompleteIsLocalRing_2 (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hv0Impl : v0 ^ ε = p)
    (elimInr_5 : valuationSubringSubfield e v0) (elimInrSubfield : ((elimInr_5 : subfieldInProof_122 e v0) : ℂ) = v0) :
    IsAdicComplete (IsLocalRing.maximalIdeal (valuationSubringSubfield e v0)) (valuationSubringSubfield e v0) := by
  classical
  have hVDistinct := powIdentity_611 e ε v0 hv0Impl
  obtain ⟨h0, h1⟩ := valuePos_184 e ε hε v0 hVDistinct
  have hmem := idealIffSubfield e ε hε v0 hv0Impl elimInr_5 elimInrSubfield
  rw [isLocalRingEqIdeal e hW ε hε v0 hv0Impl elimInr_5 elimInrSubfield]
  have hH : IsHausdorff (Ideal.span {elimInr_5}) (valuationSubringSubfield e v0) := by
    refine ⟨fun x hx => ?_⟩
    have hx' : ∀ n : ℕ, e.v.ν ((x : subfieldInProof_122 e v0) : ℂ) ≤ e.v.ν v0 ^ n := fun n =>
      (hmem n x).1 (SModEq.zero.1 (hx n))
    by_contra hx0
    have hpos : 0 < e.v.ν ((x : subfieldInProof_122 e v0) : ℂ) := by
      rcases (e.v.ν.nonneg ((x : subfieldInProof_122 e v0) : ℂ)).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hx0
        exact Subtype.ext (Subtype.ext (e.v.ν.eq_zero.1 h.symm))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos h1
    exact absurd (hx' n) (not_le.2 hn)
  have primeInProof_32 : IsPrecomplete (Ideal.span {elimInr_5}) (valuationSubringSubfield e v0) := by
    refine ⟨fun f hf => ?_⟩
    have hf' : ∀ m n : ℕ, m ≤ n →
        e.v.ν (((f m : subfieldInProof_122 e v0) : ℂ) - ((f n : subfieldInProof_122 e v0) : ℂ)) ≤ e.v.ν v0 ^ m :=
      fun m n hmn => (hmem m _).1 (SModEq.sub_mem.1 (hf hmn))
    have hpmImpl : ∀ m : ℕ, e.v.ν v0 ^ (ε * m) = e.v.ν (p : ℂ) ^ (m : ℤ) := by
      intro m
      rw [pow_mul, hVDistinct, zpow_natCast]
    let pb := intermediateFieldAdjoin_46 e ε hε v0 hv0Impl
    let y : valuationSubringSubfield e v0 → IntermediateField.adjoin e.K {v0} :=
      fun x => ⟨((x : subfieldInProof_122 e v0) : ℂ), (x : subfieldInProof_122 e v0).2⟩
    have hW1Impl : ∀ (x : valuationSubringSubfield e v0) (i : Fin pb.dim), (pb.basis.repr (y x) i : e.K) ∈ e.W := by
      intro x i
      rw [iffUnfoldLoc]
      have := basisLePow e hW ε hε v0 hv0Impl (y x) 0
        (by rw [zpow_zero]; exact (iffValuationSubringMemComap e v0 x).1 x.2) i
      rwa [zpow_zero] at this
    let g : Fin pb.dim → ℕ → e.W := fun i k => ⟨pb.basis.repr (y (f (ε * k))) i, hW1Impl _ i⟩
    have hCauchySeqEqBy : ∀ (i : Fin pb.dim) {m n : ℕ}, m ≤ n →
        g i m ≡ g i n [SMOD (IsLocalRing.maximalIdeal e.W ^ m • ⊤ : Submodule e.W e.W)] := by
      intro i m n hmn
      rw [SModEq.sub_mem, isLocalRingIffPow e hW]
      have hsub : (((g i m - g i n : e.W) : e.K) : ℂ) =
          ((pb.basis.repr (y (f (ε * m)) - y (f (ε * n))) i : e.K) : ℂ) := by
        rw [map_sub, Finsupp.sub_apply]
        rfl
      rw [hsub]
      have hb := basisLePow e hW ε hε v0 hv0Impl (y (f (ε * m)) - y (f (ε * n))) m ?_ i
      · rwa [zpow_natCast] at hb
      · rw [← hpmImpl]
        exact hf' _ _ (Nat.mul_le_mul_left ε hmn)
    choose L hL using fun i => (isAdicCompleteIsLocalRing_3 e hW).toIsPrecomplete.prec' (g i) (fun {m n} hmn => hCauchySeqEqBy i hmn)
    have hL' : ∀ i n, e.v.ν (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) ≤ e.v.ν (p : ℂ) ^ n := by
      intro i n
      exact (isLocalRingIffPow e hW n _).1 (SModEq.sub_mem.1 (hL i n))
    set IsOpenIsConnectedCondition : ℂ := ∑ i : Fin pb.dim, ((L i : e.K) : ℂ) * v0 ^ (i : ℕ) with hLc
    have hIntermediateFieldIdentity_40 : IsOpenIsConnectedCondition ∈ IntermediateField.adjoin e.K {v0} :=
      sum_mem fun i _ => mul_mem (bMemIntermediateField e v0 _ (L i : e.K).2) (pow_mem (v0MemIntermediateField e v0) _)
    have hByIdentity_626 : e.v.ν IsOpenIsConnectedCondition ≤ 1 := by
      apply sumLeB_10 e _ 1 zero_le_one
      intro i _
      rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow]
      exact mul_le_one₀ ((iffUnfoldLoc e _).1 (L i).2) (pow_nonneg (e.v.ν.nonneg _) _)
        (pow_le_one₀ (e.v.ν.nonneg _) h1.le)
    refine ⟨⟨⟨IsOpenIsConnectedCondition, hIntermediateFieldIdentity_40⟩, (iffValuationSubringMemComap e v0 _).2 hByIdentity_626⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, hmem]
    show e.v.ν (((f n : subfieldInProof_122 e v0) : ℂ) - IsOpenIsConnectedCondition) ≤ e.v.ν v0 ^ n
    have hexpImpl : ((f (ε * n) : subfieldInProof_122 e v0) : ℂ) = ∑ i : Fin pb.dim, ((g i n : e.K) : ℂ) * v0 ^ (i : ℕ) :=
      intermediateFieldIdentity_50 e (isIntegralInProof_126 e ε hε v0 hv0Impl) (y (f (ε * n)))
    have hsplit : ((f n : subfieldInProof_122 e v0) : ℂ) - IsOpenIsConnectedCondition =
        (((f n : subfieldInProof_122 e v0) : ℂ) - ((f (ε * n) : subfieldInProof_122 e v0) : ℂ)) +
          ∑ i : Fin pb.dim, (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) * v0 ^ (i : ℕ) := by
      rw [hLc]
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← hexpImpl]
      ring
    rw [hsplit]
    refine (e.v.sumLeMul _ _).trans (max_le (hf' _ _ (Nat.le_mul_of_pos_left n hε)) ?_)
    apply sumLeB_10 e _ _ (pow_nonneg h0.le _)
    intro i _
    rw [AbsoluteValue.map_mul, AbsoluteValue.map_pow]
    calc e.v.ν (((g i n : e.K) : ℂ) - ((L i : e.K) : ℂ)) * e.v.ν v0 ^ (i : ℕ)
        ≤ e.v.ν (p : ℂ) ^ n * 1 :=
          mul_le_mul (hL' i n) (pow_le_one₀ h0.le h1.le) (pow_nonneg h0.le _)
            (pow_nonneg (valuePos_227 e).le _)
      _ = e.v.ν v0 ^ (ε * n) := by rw [mul_one, pow_mul, hVDistinct]
      _ ≤ e.v.ν v0 ^ n := pow_le_pow_of_le_one h0.le h1.le (Nat.le_mul_of_pos_left n hε)
  exact IsAdicComplete.mk

theorem evalEqX_2 (hW : SubringCountableCondition) (ε : ℕ) (hε : 0 < ε) (v0 : ℂ) (hv0Impl : v0 ^ ε = p)
    (x : subfieldInProof_122 e v0) (hxO : x ∈ valuationSubringSubfield e v0) :
    ∃ P : Polynomial e.W, P.eval₂ ((subfieldInProof_120 e v0).comp e.W.subtype)
      (⟨v0, v0MemIntermediateField e v0⟩ : subfieldInProof_122 e v0) = x := by
  classical
  let pb := intermediateFieldAdjoin_46 e ε hε v0 hv0Impl
  let y : IntermediateField.adjoin e.K {v0} := ⟨(x : ℂ), x.2⟩
  have hW1Impl : ∀ i : Fin pb.dim, (pb.basis.repr y i : e.K) ∈ e.W := by
    intro i
    rw [iffUnfoldLoc]
    have := basisLePow e hW ε hε v0 hv0Impl y 0
      (by rw [zpow_zero]; exact (iffValuationSubringMemComap e v0 x).1 hxO) i
    rwa [zpow_zero] at this
  refine ⟨∑ i : Fin pb.dim, C (⟨pb.basis.repr y i, hW1Impl i⟩ : e.W) * X ^ (i : ℕ), ?_⟩
  apply Subtype.ext
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  have hexpImpl := intermediateFieldIdentity_50 e (isIntegralInProof_126 e ε hε v0 hv0Impl) y
  change _ = (y : ℂ)
  rw [hexpImpl]
  push_cast
  rfl

end

section
variable {p : ℕ} (e : Loc p)

theorem prodIdentity_129 {ι : Type} [DecidableEq ι] (t : ι → ℂ) :
    ∀ s : Finset ι, e.v.ν (∏ i ∈ s, t i) = ∏ i ∈ s, e.v.ν (t i) := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, AbsoluteValue.map_mul, ih]

theorem sumLtB {ι : Type} [DecidableEq ι] (t : ι → ℂ) (B : ℝ) (hB : 0 < B) :
    ∀ s : Finset ι, (∀ i ∈ s, e.v.ν (t i) < B) → e.v.ν (∑ i ∈ s, t i) < B := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using hB
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (e.v.sumLeMul _ _) (max_lt (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

def toRingHomCommutes (τ : ℂ ≃+* ℂ) (hτ : ∀ a : e.K, τ a = a) : ℂ →ₐ[e.K] ℂ :=
  { τ.toRingHom with commutes' := fun a => hτ a }

theorem isAlgebraicInProof_140 (τ : ℂ ≃+* ℂ) (hτ : ∀ a : e.K, τ a = a) (z : ℂ) (hz : IsAlgebraic e.K z) :
    IsAlgebraic e.K (τ z) := by
  have h := (hz.isIntegral.map (toRingHomCommutes e τ hτ)).isAlgebraic
  exact h

theorem cardEqPow_24 (hW : SubringCountableCondition) (hG : FiniteDimensionalFinrankCondition) (Γ : Subgroup (ℂ ≃+* ℂ))
    (hΓ : ∀ τ, τ ∈ Γ ↔ e.subsemiringDep τ ∧ ∀ a ∈ e.K, τ a = a) (Q : Type) [Group Q] [Finite Q] (φ : Γ →* Q)
    (z : ℂ) (hz : IsAlgebraic e.K z) (hfix : ∀ κ : Γ, φ κ = 1 → κ.1 z = z) (hz0Impl : z ≠ 0) :
    ∃ k : ℤ, e.v.ν z ^ Nat.card φ.range = e.v.ν (p : ℂ) ^ k := by
  classical
  have : Fintype φ.range := Fintype.ofFinite _
  choose g hg using fun q : φ.range => MonoidHom.mem_range.1 q.2
  have hToNatIdentity : ∀ q, ∀ a : e.K, (g q).1 a = a := fun q a => ((hΓ _).1 (g q).2).2 a a.2
  have hgIImpl : ∀ q a, e.v.ν ((g q).1 a) = e.v.ν a := fun q => ((hΓ _).1 (g q).2).1
  set P := ∏ q : φ.range, (g q).1 z with hP
  have hPK : P ∈ e.K := by
    apply xMembership_41 e hG
    · have hint : IsIntegral e.K P := by
        rw [hP]
        exact Finset.prod_induction _ (IsIntegral e.K) (fun a b ha hb => ha.mul hb) isIntegral_one
          (fun q _ => (isAlgebraicInProof_140 e _ (hToNatIdentity q) z hz).isIntegral)
      exact hint.isAlgebraic
    · intro τ hτ hFixingSubgroupMembership
      let t : Γ := ⟨τ, (hΓ τ).2 ⟨hτ, fun a ha => hFixingSubgroupMembership ⟨a, ha⟩⟩⟩
      have ht : ∀ q : φ.range, τ ((g q).1 z) =
          (g (⟨φ t, MonoidHom.mem_range.2 ⟨t, rfl⟩⟩ * q)).1 z := by
        intro q
        set q' : φ.range := ⟨φ t, MonoidHom.mem_range.2 ⟨t, rfl⟩⟩ * q with hq'
        have hκ : φ ((g q')⁻¹ * (t * g q)) = 1 := by
          rw [map_mul, map_inv, map_mul, hg, hg]
          show (φ t * (q : Q))⁻¹ * (φ t * q) = 1
          exact inv_mul_cancel _
        have h1 := hfix _ hκ
        have h2 : t * g q = g q' * ((g q')⁻¹ * (t * g q)) := (mul_inv_cancel_left _ _).symm
        calc τ ((g q).1 z) = (t * g q).1 z := rfl
          _ = (g q' * ((g q')⁻¹ * (t * g q))).1 z := by rw [← h2]
          _ = (g q').1 (((g q')⁻¹ * (t * g q)).1 z) := rfl
          _ = (g q').1 z := by rw [h1]
      rw [hP, map_prod]
      simp_rw [ht]
      exact Fintype.prod_equiv (Equiv.mulLeft _) _ _ (fun q => rfl)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ h =>
    hz0Impl ((g q).1.injective (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ := powIdentity_747 e hW ⟨P, hPK⟩ (fun h0 => hP0 (by simpa using congrArg Subtype.val h0))
  refine ⟨k, ?_⟩
  change e.v.ν P = _ at hk
  rw [← hk, hP, prodIdentity_129]
  simp only [hgIImpl]
  rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

theorem powIdentity_1146 (hW : SubringCountableCondition) (hG : FiniteDimensionalFinrankCondition) (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (v0 : ℂ)
    (hv0Impl : v0 ^ ε = p) (d : ℕ) (hd : d ∣ ε) (Γ : Subgroup (ℂ ≃+* ℂ)) (Q : Type) [Group Q] (φ : Γ →* Q)
    (hΓ : ∀ τ, τ ∈ Γ ↔ e.subsemiringDep τ ∧ ∀ a ∈ e.K, τ a = a) (hQ : Nat.card Q ∣ d) (x : ℂ)
    (hx : IsAlgebraic e.K x) (hxf : ∀ τ, φ τ = 1 → τ.1 x = x) :
    x ∈ IntermediateField.adjoin e.K {v0} ∧
      (x ≠ 0 → ∃ r : ℤ, e.v.ν x = e.v.ν v0 ^ ((ε / d : ℕ) * r)) := by
  classical
  have hVDistinct := powIdentity_611 e ε v0 hv0Impl
  obtain ⟨h0, h1⟩ := valuePos_184 e ε hε v0 hVDistinct
  have hd0Impl : 0 < d := Nat.pos_of_dvd_of_pos hd hε
  have hAevalGtElim : Nat.card Q ≠ 0 := by
    intro h
    rw [h] at hQ
    exact hd0Impl.ne' (Nat.eq_zero_of_zero_dvd hQ)
  have : Finite Q := Nat.finite_of_card_ne_zero hAevalGtElim
  have hBoundedDegreeIdentity_3 : Nat.card φ.range ∣ Nat.card Q := Subgroup.card_subgroup_dvd_card _
  have hcd : Nat.card φ.range ∣ d := hBoundedDegreeIdentity_3.trans hQ
  have realInProof_113 : Nat.card φ.range ∣ ε := hcd.trans hd
  have hc0 : 0 < Nat.card φ.range := Nat.pos_of_dvd_of_pos realInProof_113 hε
  have key : ∀ m : ℤ, e.v.ν (p : ℂ) ^ m = e.v.ν v0 ^ ((ε : ℤ) * m) := by
    intro m
    rw [← hVDistinct, zpow_mul, zpow_natCast]
  have hValuationIdentity_33 : ∀ z, IsAlgebraic e.K z → (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → z ≠ 0 →
      ∃ m : ℤ, e.v.ν z = e.v.ν v0 ^ (m * (ε / Nat.card φ.range : ℕ)) := by
    intro z hz hzf hz0Impl
    obtain ⟨k, hk⟩ := cardEqPow_24 e hW hG Γ hΓ Q φ z hz hzf hz0Impl
    refine ⟨k, ?_⟩
    apply (pow_left_inj₀ (e.v.ν.nonneg _) (zpow_pos h0 _).le hc0.ne').1
    rw [hk, key, ← zpow_natCast (e.v.ν v0 ^ (k * (ε / Nat.card φ.range : ℕ) : ℤ)), ← zpow_mul]
    congr 1
    have hε' : (ε : ℤ) = (Nat.card φ.range : ℤ) * ((ε / Nat.card φ.range : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' realInProof_113).symm
    rw [hε']
    ring
  have hres : ∀ τ : ℂ ≃+* ℂ, e.subsemiringDep τ → (∀ a ∈ IntermediateField.adjoin e.K {v0}, τ a = a) →
      ∀ z, IsAlgebraic e.K z → (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → z ≠ 0 → e.v.ν (τ z - z) < e.v.ν z := by
    intro τ hτ hFixingSubgroupEqIntermediateField z hz hzf hz0Impl
    obtain ⟨m, hm⟩ := hValuationIdentity_33 z hz hzf hz0Impl
    have hPowerBasis := v0NeZero e ε hε v0 hv0Impl
    have rEqZero : v0 ^ (m * (ε / Nat.card φ.range : ℕ)) ≠ 0 := zpow_ne_zero _ hPowerBasis
    have hνf : e.v.ν (v0 ^ (m * (ε / Nat.card φ.range : ℕ))) = e.v.ν z := by rw [map_zpow₀, hm]
    have hCardIdentity_10 : τ (v0 ^ (m * (ε / Nat.card φ.range : ℕ))) = v0 ^ (m * (ε / Nat.card φ.range : ℕ)) := by
      rw [map_zpow₀, hFixingSubgroupEqIntermediateField _ (v0MemIntermediateField e v0)]
    have hFixingSubgroupMembership : ∀ a : e.K, τ a = a := fun a => hFixingSubgroupEqIntermediateField _ (bMemIntermediateField e v0 _ a.2)
    have hzpos : 0 < e.v.ν z := e.v.ν.pos hz0Impl
    have hu : e.v.ν (z / v0 ^ (m * (ε / Nat.card φ.range : ℕ))) ≤ 1 := by
      rw [map_div₀, hνf, div_self hzpos.ne']
    have hr := subLtOne_28 e hW τ hτ hFixingSubgroupMembership _ hu
    rw [map_div₀, hCardIdentity_10, ← sub_div, map_div₀, hνf] at hr
    exact (div_lt_one hzpos).1 hr
  have hPowerBasis_3 : ∀ t : Γ, ∀ z, (∀ κ : Γ, φ κ = 1 → κ.1 z = z) → ∀ κ : Γ, φ κ = 1 → κ.1 (t.1 z) = t.1 z := by
    intro t z hz κ hκ
    have h2 : φ (t⁻¹ * κ * t) = 1 := by rw [map_mul, map_mul, hκ, mul_one, map_inv, inv_mul_cancel]
    have h3 := hz _ h2
    calc κ.1 (t.1 z) = (t * (t⁻¹ * κ * t)).1 z := by rw [show t * (t⁻¹ * κ * t) = κ * t by group]; rfl
      _ = t.1 ((t⁻¹ * κ * t).1 z) := rfl
      _ = t.1 z := by rw [h3]
  have hIntermediateFieldIdentity_7 : ∀ τ : ℂ ≃+* ℂ, e.subsemiringDep τ → (∀ a ∈ IntermediateField.adjoin e.K {v0}, τ a = a) →
      τ x = x := by
    intro τ hτ hFixingSubgroupEqIntermediateField
    have hFixingSubgroupMembership : ∀ a : e.K, τ a = a := fun a => hFixingSubgroupEqIntermediateField _ (bMemIntermediateField e v0 _ a.2)
    let t : Γ := ⟨τ, (hΓ τ).2 ⟨hτ, fun a ha => hFixingSubgroupMembership ⟨a, ha⟩⟩⟩
    have hNatDegreeLeN_2 : φ t ^ d = 1 := by
      obtain ⟨r, hr⟩ := hQ
      rw [hr, pow_mul, pow_card_eq_one', one_pow]
    have htd : (τ ^ d) x = x := hxf (t ^ d) (by rw [map_pow, hNatDegreeLeN_2])
    by_contra hNeInProof
    have hy0 : τ x - x ≠ 0 := sub_ne_zero.2 hNeInProof
    have hyA : IsAlgebraic e.K (τ x - x) :=
      ((isAlgebraicInProof_140 e τ hFixingSubgroupMembership x hx).isIntegral.sub hx.isIntegral).isAlgebraic
    have hyf : ∀ κ : Γ, φ κ = 1 → κ.1 (τ x - x) = τ x - x := by
      intro κ hκ
      rw [map_sub, hxf κ hκ, hPowerBasis_3 t x hxf κ hκ]
    have hlt := hres τ hτ hFixingSubgroupEqIntermediateField (τ x - x) hyA hyf hy0
    have hpowImpl : ∀ i : ℕ, e.v.ν ((τ ^ i) (τ x - x) - (τ x - x)) < e.v.ν (τ x - x) := by
      intro i
      induction i with
      | zero =>
        rw [pow_zero]
        show e.v.ν ((τ x - x) - (τ x - x)) < _
        rw [sub_self, AbsoluteValue.map_zero]
        exact e.v.ν.pos hy0
      | succ i ih =>
        have h3 : (τ ^ (i + 1)) (τ x - x) - (τ x - x) =
            τ ((τ ^ i) (τ x - x) - (τ x - x)) + (τ (τ x - x) - (τ x - x)) := by
          rw [pow_succ']
          show τ ((τ ^ i) (τ x - x)) - (τ x - x) = τ ((τ ^ i) (τ x - x) - (τ x - x)) + (τ (τ x - x) - (τ x - x))
          rw [map_sub τ ((τ ^ i) (τ x - x)) (τ x - x)]
          ring
        rw [h3]
        exact lt_of_le_of_lt (e.v.sumLeMul _ _) (max_lt (by rw [hτ]; exact ih) hlt)
    have hsum : ∑ i ∈ Finset.range d, (τ ^ i) (τ x - x) = 0 := by
      have h3 : ∀ i, (τ ^ i) (τ x - x) = (τ ^ (i + 1)) x - (τ ^ i) x := by
        intro i
        rw [map_sub, pow_succ]
        rfl
      rw [Finset.sum_congr rfl (fun i _ => h3 i), Finset.sum_range_sub (fun i => (τ ^ i) x), htd,
        pow_zero]
      exact sub_self x
    have hsplit : ∑ i ∈ Finset.range d, (τ ^ i) (τ x - x) =
        (d : ℂ) * (τ x - x) + ∑ i ∈ Finset.range d, ((τ ^ i) (τ x - x) - (τ x - x)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hDegreeEqAdd : e.v.ν ((d : ℂ) * (τ x - x)) = e.v.ν (τ x - x) := by
      rw [AbsoluteValue.map_mul, oneIdentity_420 e d ?_, one_mul]
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2
        (Nat.not_dvd_of_pos_of_lt hd0Impl (lt_of_le_of_lt (Nat.le_of_dvd hε hd) hεp)))
    have finsuppSingle_53 : e.v.ν (∑ i ∈ Finset.range d, ((τ ^ i) (τ x - x) - (τ x - x))) <
        e.v.ν ((d : ℂ) * (τ x - x)) := by
      rw [hDegreeEqAdd]
      exact sumLtB e _ _ (e.v.ν.pos hy0) _ (fun i _ => hpowImpl i)
    have h4 := addIdentity_843 e finsuppSingle_53
    rw [← hsplit, hsum, AbsoluteValue.map_zero, hDegreeEqAdd] at h4
    exact (e.v.ν.pos hy0).ne' h4.symm
  have isIntegralInProof_186 := isIntegralInProof_126 e ε hε v0 hv0Impl
  have : FiniteDimensional e.K (IntermediateField.adjoin e.K {v0}) :=
    IntermediateField.adjoin.finiteDimensional isIntegralInProof_186
  have : Algebra.IsAlgebraic e.K (IntermediateField.adjoin e.K {v0}) := Algebra.IsAlgebraic.of_finite _ _
  refine ⟨xMembership_58 e hG _ x (hx.tower_top (L := IntermediateField.adjoin e.K {v0})) hIntermediateFieldIdentity_7, fun hx0 => ?_⟩
  obtain ⟨m, hm⟩ := hValuationIdentity_33 x hx hxf hx0
  refine ⟨m * (d / Nat.card φ.range : ℕ), ?_⟩
  rw [hm]
  congr 1
  have h5 : ε / Nat.card φ.range = (ε / d) * (d / Nat.card φ.range) := by
    apply Nat.div_eq_of_eq_mul_left hc0
    rw [mul_assoc, Nat.div_mul_cancel hcd, Nat.div_mul_cancel hd]
  rw [h5]
  push_cast
  ring

end

def toFunInvFun_21 (F : Subfield ℂ) (g : ℂ ≃+* ℂ) (h1 : ∀ x ∈ F, g x ∈ F) (h2 : ∀ x ∈ F, g.symm x ∈ F) :
    F ≃+* F where
  toFun x := ⟨g x, h1 x x.2⟩
  invFun x := ⟨g.symm x, h2 x x.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply (x : ℂ))
  right_inv x := Subtype.ext (g.apply_symm_apply (x : ℂ))
  map_mul' x y := Subtype.ext (map_mul g (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add g (x : ℂ) (y : ℂ))

theorem powIdentity_538 (F : Subfield ℂ) (g : ℂ ≃+* ℂ) (h1 : ∀ x ∈ F, g x ∈ F)
    (h2 : ∀ x ∈ F, g.symm x ∈ F) :
    ∀ (n : ℕ) (x : F), (((toFunInvFun_21 F g h1 h2 ^ n) x : F) : ℂ) = ((g : ℂ →+* ℂ) ^ n) x := by
  intro n
  induction n with
  | zero =>
    intro x
    rw [pow_zero, pow_zero]
    rfl
  | succ n ih =>
    intro x
    rw [pow_succ, pow_succ]
    exact ih _

theorem powIdentity_1140 (τ : ℂ →+* ℂ) (ζ v : ℂ) (hK : τ ζ = ζ) (hvImpl : τ v = ζ * v) :
    ∀ n : ℕ, (τ ^ n) v = ζ ^ n * v := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    show τ ((τ ^ n) v) = _
    rw [ih, map_mul, map_pow, hK, hvImpl]
    ring

theorem powEqA_9 (τ : ℂ →+* ℂ) (a : ℂ) (h : τ a = a) : ∀ n : ℕ, (τ ^ n) a = a := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    show τ ((τ ^ n) a) = a
    rw [ih, h]

section
variable {p : ℕ} (e : Loc p)

theorem subEqOne_19 (ε : ℕ) (hε : 0 < ε) (hεp : ε < p) (η : ℂ) (hη : η ^ ε = 1) (hOneBound_22 : η ≠ 1) :
    e.v.ν (η - 1) = 1 := by
  have hPowerBasis_6 : e.v.ν η = 1 := by
    have h := congrArg e.v.ν hη
    rw [AbsoluteValue.map_pow, AbsoluteValue.map_one] at h
    exact (pow_eq_one_iff_of_nonneg (e.v.ν.nonneg _) hε.ne').1 h
  have hle : e.v.ν (η - 1) ≤ 1 :=
    (subLeMax_16 e η 1).trans (by rw [hPowerBasis_6, AbsoluteValue.map_one, max_self])
  apply le_antisymm hle
  by_contra hlt
  push Not at hlt
  have hk : ∀ k : ℕ, e.v.ν (η ^ k - 1) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h3 : η ^ (k + 1) - 1 = η * (η ^ k - 1) + (η - 1) := by ring
      rw [h3]
      refine lt_of_le_of_lt (e.v.sumLeMul _ _) (max_lt ?_ hlt)
      rw [AbsoluteValue.map_mul, hPowerBasis_6, one_mul]
      exact ih
  have hgeom : ∑ k ∈ Finset.range ε, η ^ k = 0 := by
    rw [geom_sum_eq hOneBound_22, hη, sub_self, zero_div]
  have hsplit : ∑ k ∈ Finset.range ε, η ^ k = (ε : ℂ) + ∑ k ∈ Finset.range ε, (η ^ k - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  have hOneIdentityIdentity_3 : e.v.ν (ε : ℂ) = 1 := oneIdentity_420 e ε (Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd e.v.hp.1).2 (Nat.not_dvd_of_pos_of_lt hε hεp)))
  have hs : e.v.ν (∑ k ∈ Finset.range ε, (η ^ k - 1)) < e.v.ν (ε : ℂ) := by
    rw [hOneIdentityIdentity_3]
    exact sumLtB e _ 1 one_pos _ (fun k _ => hk k)
  have h4 := addIdentity_843 e hs
  rw [← hsplit, hgeom, AbsoluteValue.map_zero, hOneIdentityIdentity_3] at h4
  exact zero_ne_one h4

end

theorem unfoldIsAlgClosed : SubalgebraForAllDataCondition_4 := by
  unfold SubalgebraForAllDataCondition_4 LocSubfieldCondition
  intro hW hG p e ε hε hεp
  obtain ⟨v0, hv0Impl⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) hε
  obtain ⟨naturalInProof_46, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ ε := ⟨_, Complex.isPrimitiveRoot_exp ε hε.ne'⟩
  have hSubfieldIdentity : naturalInProof_46 ∈ e.K := subfieldSubsetClosureMem_5 e ε hε hεp hζ.pow_eq_one
  have hPowerBasis := v0NeZero e ε hε v0 hv0Impl
  have hNeZeroDistinct_5 : naturalInProof_46 ≠ 0 := hζ.ne_zero hε.ne'
  have hVDistinct := powIdentity_611 e ε v0 hv0Impl
  have isIntegralInProof_186 := isIntegralInProof_126 e ε hε v0 hv0Impl
  have hdim := intermediateFieldIdentity_39 e hW ε hε v0 hv0Impl
  obtain ⟨realInProof_32, onePoint_30⟩ := valuePos_184 e ε hε v0 hVDistinct
  obtain ⟨mvPowerSeriesConstantCoeff_5, hSiegelEqBy, hFixingSubgroupMembership, hMulIdentity_12⟩ := subsemiringDepEqY e hW hG ε hε v0 (naturalInProof_46 * v0) hv0Impl
    (by rw [mul_pow, hζ.pow_eq_one, one_mul, hv0Impl])
  have supportedInProof : (e.v.σ v0) ^ ε = p := by rw [← map_pow, hv0Impl, map_natCast]
  obtain ⟨ρ, hMulEqMulMem, hasCompactSupportInProof_7, valuationInProof_90⟩ := subsemiringDepEqY e hW hG ε hε (e.v.σ v0) v0 supportedInProof hv0Impl
  have hRingHomIdentity_4 : ∀ a : e.K, e.v.σ a = ((e.σ a : e.K) : ℂ) := fun a => (e.hK.1 a).symm
  have hPowerBasis_2 : ∀ a : e.K, e.v.σ.symm a = ((e.σ.symm a : e.K) : ℂ) := fun a =>
    e.v.σ.injective (by rw [RingEquiv.apply_symm_apply, hRingHomIdentity_4, RingEquiv.apply_symm_apply])
  have hInjectiveIdentity_45 : ∀ a : e.K, ρ.symm a = a := fun a => ρ.injective (by rw [RingEquiv.apply_symm_apply, hasCompactSupportInProof_7])
  have hInjectiveIdentity_41 : ∀ a : e.K, mvPowerSeriesConstantCoeff_5.symm a = a := fun a => mvPowerSeriesConstantCoeff_5.injective (by rw [RingEquiv.apply_symm_apply, hFixingSubgroupMembership])
  have hPowerBasis_5 : ∀ a : e.K, (e.v.σ.trans ρ) a ∈ e.K := fun a => by
    show ρ (e.v.σ a) ∈ e.K
    rw [hRingHomIdentity_4, hasCompactSupportInProof_7]
    exact (e.σ a).2
  have hPowerBasis_4 : ∀ a : e.K, (e.v.σ.trans ρ).symm a ∈ e.K := fun a => by
    show e.v.σ.symm (ρ.symm a) ∈ e.K
    rw [hInjectiveIdentity_45, hPowerBasis_2]
    exact (e.σ.symm a).2
  have hSubsemiringDepIdentity_4 : e.subsemiringDep (e.v.σ.trans ρ) := fun a => by
    show e.v.ν (ρ (e.v.σ a)) = _
    rw [hMulEqMulMem, (e.v.fr a).1]
  have hst : ∀ g : ℂ ≃+* ℂ, (∀ a : e.K, g a ∈ e.K) → ∀ x ∈ subfieldInProof_122 e v0, g x ∈ subfieldInProof_122 e v0 :=
    fun g hg x hx => intermediateFieldMembership_17 e ε hε hεp v0 hv0Impl isIntegralInProof_186 (g : ℂ →+* ℂ) hg x hx
  have hFInProof_2 : v0 ∈ subfieldInProof_122 e v0 := v0MemIntermediateField e v0
  have hFMembership : naturalInProof_46 ∈ subfieldInProof_122 e v0 := bMemIntermediateField e v0 _ hSubfieldIdentity
  have elimInrSubfield : (⟨v0, hFInProof_2⟩ : subfieldInProof_122 e v0) ∈ valuationSubringSubfield e v0 := (iffValuationSubringMemComap e v0 _).2 onePoint_30.le
  let sF : subfieldInProof_122 e v0 ≃+* subfieldInProof_122 e v0 :=
    toFunInvFun_21 _ (e.v.σ.trans ρ) (hst _ hPowerBasis_5) (hst _ hPowerBasis_4)
  let subfieldInProof_131 : subfieldInProof_122 e v0 ≃+* subfieldInProof_122 e v0 :=
    toFunInvFun_21 _ mvPowerSeriesConstantCoeff_5 (hst mvPowerSeriesConstantCoeff_5 (fun a => by rw [hFixingSubgroupMembership]; exact a.2)) (hst mvPowerSeriesConstantCoeff_5.symm (fun a => by rw [hInjectiveIdentity_41]; exact a.2))
  let zMod_25 : (subfieldInProof_122 e v0)ˣ := Units.mk0 ⟨v0, hFInProof_2⟩ (fun h => hPowerBasis (congrArg Subtype.val h))
  let subfieldUnits : (subfieldInProof_122 e v0)ˣ := Units.mk0 ⟨naturalInProof_46, hFMembership⟩ (fun h => hNeZeroDistinct_5 (congrArg Subtype.val h))
  have hres : ∀ (g : ℂ ≃+* ℂ), e.subsemiringDep g → (∀ a : e.K, g a = a) → ∀ y : subfieldInProof_122 e v0,
      e.v.ν (y : ℂ) ≤ 1 → e.v.ν (g y - y) < 1 := fun g hg hToNatIdentity y hy => subLtOne_28 e hW g hg hToNatIdentity _ hy
  let T : matrixInProof_24 p ε e.K (subfieldInProof_122 e v0) :=
    { ι := subfieldInProof_120 e v0
      W := e.W
      O := valuationSubringSubfield e v0
      ϖ := e.ϖ
      v := zMod_25
      ζ := subfieldUnits
      σ := e.σ
      s := sF
      τ := subfieldInProof_131
      int := fun a => by
        rw [iffValuationSubringMemComap, iffUnfoldLoc]
        rfl
      isDiscreteValuationRingNeTop := ⟨(hW.2 p e).1, ⟨isNoetherianRingInProof_6 e hW ε hε v0 hv0Impl, elimInrSubfield,
              isLocalRingEqIdeal e hW ε hε v0 hv0Impl ⟨_, elimInrSubfield⟩ rfl⟩, e.hϖ,
              Subtype.ext (by show v0 ^ ε = ((p : subfieldInProof_122 e v0) : ℂ); rw [hv0Impl]; exact (map_natCast (subfieldInProof_122 e v0).subtype p).symm), e.v.hp.1, hε⟩
      tendstoGtCompletion := ⟨isAdicCompleteIsLocalRing_3 e hW, isAdicCompleteIsLocalRing_2 e hW ε hε v0 hv0Impl ⟨_, elimInrSubfield⟩ rfl, (hW.2 p e).2.2.2.2.2.1,
              isAlgClosedIsLocalRing_4 e hW v0⟩
      overSpec := by
        refine ⟨fun a => Subtype.ext ?_, Subtype.ext valuationInProof_90, Subtype.ext hMulIdentity_12, Subtype.ext (hFixingSubgroupMembership ⟨naturalInProof_46, hSubfieldIdentity⟩),
          ?_, ?_, ?_, ?_⟩
        · show ρ (e.v.σ a) = ((e.σ a : e.K) : ℂ)
          rw [hRingHomIdentity_4, hasCompactSupportInProof_7]
        · refine RingEquiv.ext fun x => Subtype.ext ?_
          rw [powIdentity_538]
          show ((mvPowerSeriesConstantCoeff_5 : ℂ →+* ℂ) ^ ε) x = (x : ℂ)
          exact hyMapSumEq e isIntegralInProof_186 _ (RingHom.id ℂ)
            (fun a => powEqA_9 _ _ (hFixingSubgroupMembership a) ε) (fun a => rfl)
            (by rw [powIdentity_1140 _ naturalInProof_46 v0 (hFixingSubgroupMembership ⟨naturalInProof_46, hSubfieldIdentity⟩) hMulIdentity_12 ε, hζ.pow_eq_one, one_mul]; rfl) _ x.2
        · apply Units.ext
          apply Subtype.ext
          show naturalInProof_46 ^ ε = 1
          exact hζ.pow_eq_one
        · intro x
          constructor
          · intro h
            exact ⟨⟨x, yMembership_25 e hW ε hε hεp v0 hVDistinct isIntegralInProof_186 hdim naturalInProof_46 hζ mvPowerSeriesConstantCoeff_5 hFixingSubgroupMembership hMulIdentity_12 x x.2
              (congrArg Subtype.val h)⟩, Subtype.ext rfl⟩
          · rintro ⟨a, rfl⟩
            exact Subtype.ext (hFixingSubgroupMembership a)
        · intro i hi
          by_contra hnd
          have hNeInProof : naturalInProof_46 ^ i ≠ 1 := fun h => hnd (hζ.dvd_of_pow_eq_one i h)
          have hη : (naturalInProof_46 ^ i) ^ ε = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
          have h1 := subEqOne_19 e ε hε hεp _ hη hNeInProof
          rw [iffValuationSubringMemComap] at hi
          have hi' : e.v.ν ((naturalInProof_46 ^ i - 1) / v0) ≤ 1 := hi
          rw [map_div₀, h1] at hi'
          have := one_lt_one_div realInProof_32 onePoint_30
          linarith
      iso := by
        intro x
        refine ⟨?_, ?_, fun hx => ⟨?_, ?_, ?_⟩⟩
        · rw [iffValuationSubringMemComap, iffValuationSubringMemComap]
          exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (hSubsemiringDepIdentity_4 x))
        · rw [iffValuationSubringMemComap, iffValuationSubringMemComap]
          exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (hSiegelEqBy x))
        · have hx1 := (iffValuationSubringMemComap e v0 x).1 hx
          rw [iffValuationSubringMemComap]
          show e.v.ν ((ρ (e.v.σ x) - (x : ℂ) ^ p) / v0) ≤ 1
          have hlt : e.v.ν (ρ (e.v.σ x) - (x : ℂ) ^ p) < 1 := by
            have h2 : ρ (e.v.σ x) - (x : ℂ) ^ p = (ρ (e.v.σ x) - e.v.σ x) + (e.v.σ x - (x : ℂ) ^ p) := by ring
            rw [h2]
            refine lt_of_le_of_lt (e.v.sumLeMul _ _) (max_lt ?_ ((e.v.fr x).2 hx1))
            exact subLtOne_28 e hW ρ hMulEqMulMem hasCompactSupportInProof_7 _ (by rw [(e.v.fr x).1]; exact hx1)
          have hmem : ρ (e.v.σ x) - (x : ℂ) ^ p ∈ IntermediateField.adjoin e.K {v0} :=
            sub_mem (hst _ hPowerBasis_5 x x.2) (pow_mem x.2 _)
          have hle := powIdentityIsIntegralLe e hW ε hε v0 hv0Impl _ hmem hlt
          rw [map_div₀]
          exact div_le_one_of_le₀ hle (e.v.ν.nonneg _)
        · have hx1 := (iffValuationSubringMemComap e v0 x).1 hx
          rw [iffValuationSubringMemComap]
          show e.v.ν ((mvPowerSeriesConstantCoeff_5 x - (x : ℂ)) / v0) ≤ 1
          have hlt := subLtOne_28 e hW mvPowerSeriesConstantCoeff_5 hSiegelEqBy hFixingSubgroupMembership _ hx1
          have hmem : mvPowerSeriesConstantCoeff_5 x - (x : ℂ) ∈ IntermediateField.adjoin e.K {v0} :=
            sub_mem (hst mvPowerSeriesConstantCoeff_5 (fun a => by rw [hFixingSubgroupMembership]; exact a.2) x x.2) x.2
          have hle := powIdentityIsIntegralLe e hW ε hε v0 hv0Impl _ hmem hlt
          rw [map_div₀]
          exact div_le_one_of_le₀ hle (e.v.ν.nonneg _)
        · exact evalEqX_2 e hW ε hε v0 hv0Impl x hx }
  refine ⟨subfieldInProof_122 e v0, T, ⟨fun a => rfl, rfl, rfl, rfl, fun x => iffValuationSubringMemComap e v0 x⟩, ?_, ?_⟩
  · intro g hg
    rcases hg with h | h
    · rw [h]
      exact ⟨e.v.σ.trans ρ, hSubsemiringDepIdentity_4, fun x => rfl⟩
    · rw [Set.mem_singleton_iff.1 h]
      exact ⟨mvPowerSeriesConstantCoeff_5, hSiegelEqBy, fun x => rfl⟩
  · intro d hd Γ Q _ φ hΓ hQ x hx hxf
    exact powIdentity_1146 e hW hG ε hε hεp v0 hv0Impl d hd Γ Q φ hΓ hQ x hx hxf


end PureShimura.PadicFrobenius
