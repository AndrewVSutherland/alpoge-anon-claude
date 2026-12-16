import P.DiophantineApplications.FourTermFunctionFields.ArithmeticCondition

noncomputable section

namespace Arithmetic.FourTermFunctionFields

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv

namespace neZeroIffExists_2

theorem aEqB_16 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ') (ho : primrecSucc γ = primrecSucc γ') :
    γ = γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem primrecSuccBound {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ') (hle : γ ≤ γ') :
    primrecSucc γ' ≤ primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe] at hle
  have := Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_le_neg h2

theorem flat {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof p K F D) (g : F) (hg : g ≠ 0) (hle : ∀ d, S.w d g ≤ S.finsuppStrictBound g) :
    ∀ d, S.w d g = S.finsuppStrictBound g := by
  have h0 : ∀ d, 0 ≤ primrecSucc (S.w d g) := fun d => by
    have := primrecSuccBound ((S.w d).ne_zero_iff.mpr hg) (S.finsuppStrictBound.ne_zero_iff.mpr hg) (S.size d g) (hle d)
    rw [S.hPrimrecSuccEqZero] at this
    exact this
  have hz : ∀ d, primrecSucc (S.w d g) = 0 := by
    intro d
    have hs := S.sum g
    have hfin := S.fin g
    rw [finsum_eq_sum _ hfin] at hs
    by_contra hNeInProof
    have hmem : d ∈ hfin.toFinset := by simpa using hNeInProof
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).mp hs d hmem
    exact hNeInProof this
  intro d
  exact aEqB_16 ((S.w d).ne_zero_iff.mpr hg) (S.finsuppStrictBound.ne_zero_iff.mpr hg) (S.size d g)
    (by rw [hz, S.hPrimrecSuccEqZero])

theorem primrecSuccStrictBound {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ') (hlt : γ < γ') :
    primrecSucc γ' < primrecSucc γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_lt_coe] at hlt
  have := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_lt_neg h2

theorem primrecSuccStrictBound_3 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (g : F) (hg1 : S.finsuppStrictBound g ≤ 1)
    (hc : ∀ c : K, ¬ S.finsuppStrictBound (g - algebraMap K F c) < 1) :
    (∃ d, primrecSucc (S.w d g) < 0) ∧ ∃ d, 0 < primrecSucc (S.w d g) := by
  have hg : g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have valuationWithZero_4 : ∃ d, primrecSucc (S.w d g) < 0 := by
    by_contra hno
    push Not at hno
    have hreg : ∀ d, S.w d g ≤ 1 := by
      intro d
      by_contra hgt
      push Not at hgt
      have := primrecSuccStrictBound (S.finsuppStrictBound.ne_zero_iff.mpr hg) ((S.w d).ne_zero_iff.mpr hg)
        (S.size d g).symm (lt_of_le_of_lt hg1 hgt)
      rw [S.hPrimrecSuccEqZero] at this
      exact absurd (hno d) (not_le.mpr this)
    obtain ⟨c, hc'⟩ := S.regular g hreg
    exact hc c hc'
  refine ⟨valuationWithZero_4, ?_⟩
  obtain ⟨d0, hd0Impl⟩ := valuationWithZero_4
  by_contra hno
  push Not at hno
  have hs := S.sum g
  have hfin := S.fin g
  rw [finsum_eq_sum _ hfin] at hs
  have hmem : d0 ∈ hfin.toFinset := by simpa using hd0Impl.ne
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hno i)).mp hs d0 hmem
  exact hd0Impl.ne this

theorem oneStrictBound_63 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (hb : b ≠ 0)
    (h : w a < w b) : w (a / b) < 1 := by
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))]
  exact h

theorem algebraMapLtOne_44 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a b : F} (h : w (a + b) < w a) : w (b / a - algebraMap K F (-1)) < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have e : b / a - algebraMap K F (-1) = (a + b) / a := by
    rw [map_neg, map_one]
    field_simp
    ring
  rw [e]
  exact oneStrictBound_63 w ha h

theorem algebraMapLtOne_29 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a b : F} (ha : a ≠ 0) (h : w b < w a) : w (b / a - algebraMap K F 0) < 1 := by
  rw [map_zero, sub_zero]
  exact oneStrictBound_63 w ha h

theorem algebraMapLtOne_26 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a : F} (ha : a ≠ 0) : w (a / a - algebraMap K F 1) < 1 := by
  rw [map_one, div_self ha, sub_self, map_zero]
  exact zero_lt_one

theorem subLtOne_42 {F : Type} [Field F] (w : Valuation F Γ) {a b A B : F} (ha : w a ≤ 1)
    (hb : w b = 1) (hA : w (a - A) < 1) (hB : w (b - B) < 1) : w (a / b - A / B) < 1 := by
  have hB1 : w B = 1 := by
    have h := Valuation.map_sub_eq_of_lt_left w (x := b) (y := b - B) (by rw [hb]; exact hB)
    rwa [sub_sub_cancel, hb] at h
  have hA1 : w A ≤ 1 := by
    have h := Valuation.map_sub w a (a - A)
    rw [sub_sub_cancel] at h
    exact h.trans (max_le ha hA.le)
  have hb0Impl : b ≠ 0 := by
    rw [← w.ne_zero_iff, hb]
    exact one_ne_zero
  have hB0 : B ≠ 0 := by
    rw [← w.ne_zero_iff, hB1]
    exact one_ne_zero
  have e : a / b - A / B = (B * (a - A) - A * (b - B)) / (b * B) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hb, hB1, mul_one, div_one]
  apply Valuation.map_sub_lt
  · rw [map_mul, hB1, one_mul]
    exact hA
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hA1) hB

theorem algebraMapIdentity_333 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hT : MatrixCondition_34 u S Θ) (hM : MatrixAlgCondition u S) :
    S.finsuppStrictBound (u 1 / u 3) = 1 ∧ (∀ c : K, ¬ S.finsuppStrictBound ((u 1 / u 3) - algebraMap K F c) < 1) ∧
    ∀ d, (S.w d (u 1) < S.w d (u 3) ↔ S.w d (u 1 / u 3) < 1) ∧ (S.w d (u 3) < S.w d (u 1) ↔ 1 < S.w
      d (u 1 / u 3)) := by
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    exact h
  have hle : ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have h01Impl : S.finsuppStrictBound (u 0 + u 1) < maxCoordinateValuation S.finsuppStrictBound u := hN.2.2.2.2.2.1.2.1
  have h23 : S.finsuppStrictBound (u 2 + u 3) < maxCoordinateValuation S.finsuppStrictBound u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact h01Impl
  have h10Impl : S.finsuppStrictBound (u 1 + u 0) < maxCoordinateValuation S.finsuppStrictBound u := by rw [add_comm]; exact h01Impl
  have h32 : S.finsuppStrictBound (u 3 + u 2) < maxCoordinateValuation S.finsuppStrictBound u := by rw [add_comm]; exact h23
  have pair : ∀ a b : F, S.finsuppStrictBound (a + b) < maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound a = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound b = maxCoordinateValuation S.finsuppStrictBound u := by
    intro a b hab ha
    have h := Valuation.map_sub_eq_of_lt_right S.finsuppStrictBound (x := a + b) (y := a) (by rw [ha]; exact hab)
    rwa [add_sub_cancel_left, ha] at h
  have h13 : S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 3) := by
    by_contra hContradiction_6
    have H : (S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 1) < maxCoordinateValuation S.finsuppStrictBound u) ∨
        (S.finsuppStrictBound (u 2) < maxCoordinateValuation S.finsuppStrictBound u ∧ S.finsuppStrictBound (u 3) < maxCoordinateValuation S.finsuppStrictBound u) := by
      rcases (hle 1).lt_or_eq with h1 | h1
      · left
        refine ⟨?_, h1⟩
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ h01Impl h0) h1.ne
      · rcases (hle 3).lt_or_eq with h3 | h3
        · right
          refine ⟨?_, h3⟩
          rcases (hle 2).lt_or_eq with h2 | h2
          · exact h2
          · exact absurd (pair _ _ h23 h2) h3.ne
        · exact absurd (h1.trans h3.symm) hContradiction_6
    obtain ⟨i, j, hi, hj⟩ := hM
    obtain ⟨c, hc⟩ : ∃ c : K, S.finsuppStrictBound (u j / u i - algebraMap K F c) < 1 := by
      rcases H with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hi (ne_of_lt ha)
        | exact absurd hi (ne_of_lt hb)
        | exact ⟨1, algebraMapLtOne_26 S.finsuppStrictBound (hu.ne _)⟩
        | exact ⟨-1, algebraMapLtOne_44 S.finsuppStrictBound (lt_of_lt_of_eq h01Impl hi.symm)⟩
        | exact ⟨-1, algebraMapLtOne_44 S.finsuppStrictBound (lt_of_lt_of_eq h10Impl hi.symm)⟩
        | exact ⟨-1, algebraMapLtOne_44 S.finsuppStrictBound (lt_of_lt_of_eq h23 hi.symm)⟩
        | exact ⟨-1, algebraMapLtOne_44 S.finsuppStrictBound (lt_of_lt_of_eq h32 hi.symm)⟩
        | exact ⟨0, algebraMapLtOne_29 S.finsuppStrictBound (hu.ne _) (lt_of_lt_of_eq ha hi.symm)⟩
        | exact ⟨0, algebraMapLtOne_29 S.finsuppStrictBound (hu.ne _) (lt_of_lt_of_eq hb hi.symm)⟩
    exact hj c hc
  have hpos : ∀ i, S.finsuppStrictBound (u i) ≠ 0 := fun i => (S.finsuppStrictBound.ne_zero_iff).mpr (hu.ne i)
  have h1 : S.finsuppStrictBound (u 1 / u 3) = 1 := by
    rw [map_div₀, h13, div_self (hpos 3)]
  have hPowEqExp : S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u := by
    rcases (hle 3).lt_or_eq with h3 | h3
    · exfalso
      have h1Impl : S.finsuppStrictBound (u 1) < maxCoordinateValuation S.finsuppStrictBound u := h13 ▸ h3
      have h0 : S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u := by
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ h01Impl h0) h1Impl.ne
      have h2 : S.finsuppStrictBound (u 2) < maxCoordinateValuation S.finsuppStrictBound u := by
        rcases (hle 2).lt_or_eq with h2 | h2
        · exact h2
        · exact absurd (pair _ _ h23 h2) h3.ne
      obtain ⟨k, -, hk⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.finsuppStrictBound (u i))
      have hk' : maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u k) := hk
      fin_cases k
      · exact absurd hk' (ne_of_gt h0)
      · exact absurd hk' (ne_of_gt h1Impl)
      · exact absurd hk' (ne_of_gt h2)
      · exact absurd hk' (ne_of_gt h3)
    · exact h3
  have hNpos : 0 < maxCoordinateValuation S.finsuppStrictBound u := by
    rw [← hPowEqExp]
    exact zero_lt_iff.mpr (hpos 3)
  refine ⟨h1, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, j, hi, hj⟩ := hM
    have e0 : S.finsuppStrictBound (u 0 / u 3 - algebraMap K F (-c)) < 1 := by
      have e : u 0 / u 3 - algebraMap K F (-c) =
          (u 0 + u 1) / u 3 - (u 1 / u 3 - algebraMap K F c) := by
        rw [map_neg]
        ring
      rw [e]
      exact Valuation.map_sub_lt S.finsuppStrictBound
        (oneStrictBound_63 S.finsuppStrictBound (hu.ne 3) (lt_of_lt_of_eq h01Impl hPowEqExp.symm)) hc
    have e2 : S.finsuppStrictBound (u 2 / u 3 - algebraMap K F (-1)) < 1 :=
      algebraMapLtOne_44 S.finsuppStrictBound (lt_of_lt_of_eq h32 hPowEqExp.symm)
    have e3Impl : S.finsuppStrictBound (u 3 / u 3 - algebraMap K F 1) < 1 := algebraMapLtOne_26 S.finsuppStrictBound (hu.ne 3)
    have hk : ∀ k, ∃ e : K, S.finsuppStrictBound (u k / u 3 - algebraMap K F e) < 1 := by
      intro k
      fin_cases k
      exacts [⟨-c, e0⟩, ⟨c, hc⟩, ⟨-1, e2⟩, ⟨1, e3Impl⟩]
    obtain ⟨condInr, heiImpl⟩ := hk i
    obtain ⟨argInProof, hej⟩ := hk j
    have ha : S.finsuppStrictBound (u j / u 3) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (hpos 3)), hPowEqExp]
      exact hle j
    have hb : S.finsuppStrictBound (u i / u 3) = 1 := by
      rw [map_div₀, hi, hPowEqExp, div_self hNpos.ne']
    have hq := subLtOne_42 S.finsuppStrictBound ha hb hej heiImpl
    apply hj (argInProof / condInr)
    have e : u j / u i = u j / u 3 / (u i / u 3) := by
      have := hu.ne 3
      have := hu.ne i
      field_simp
    rw [e, map_div₀]
    exact hq
  · intro d
    have hp : 0 < S.w d (u 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr (hu.ne 3))
    rw [map_div₀, div_lt_one₀ hp, one_lt_div₀ hp]
    exact ⟨Iff.rfl, Iff.rfl⟩

theorem oneStrictBound_45 {γ γ' : Γ} (h : γ ≠ 0) (h0 : primrecSucc γ = 0) (hl : logLeNatAbs γ' = logLeNatAbs γ)
    (hlt : γ < 1) : γ' < 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rcases eq_or_ne γ' 0 with rfl | h'
  · exact WithZero.zero_lt_coe 1
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl h0
  rw [← WithZero.coe_one, WithZero.coe_lt_coe] at hlt ⊢
  have ha := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  apply Multiplicative.toAdd_lt.mp
  apply Prod.Lex.lt_iff.mpr
  simp only [toAdd_one] at ha ⊢
  left
  rcases ha with h1 | ⟨h1, h2⟩
  · rw [hl]; exact h1
  · exfalso
    rw [h0] at h2
    exact lt_irrefl _ h2

theorem hbZeroLtIffEq {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (hb : b ≠ 0)
    (h : w ((a + b) / b) < 1) : w a = w b := by
  have hb' : (0 : Γ) < w b := zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)
  rw [Valuation.map_div, div_lt_one₀ hb'] at h
  have e : a = (a + b) + -b := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem uIdentity_34 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h01Impl : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) : sumIdentityUnfoldEq w u = u := by
  simp [sumIdentityUnfoldEq, h01Impl, h23]

theorem maxIdentity_209 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h01Impl : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) : maxCoordinateValuation w u = max (w (u 1)) (w (u 3)) := by
  simp only [maxCoordinateValuation]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by rfl]
  simp [Finset.sup_insert, h01Impl, h23]

theorem powIdentity_535 (a b Y m : Γ) (hb : b ≠ 0) (hm : m ≠ 0) :
    a * a * Y ^ 4 / (b * m) ^ 2 * (a / b) ^ 2 * m ^ 2 = (a / b * Y) ^ 4 := by
  field_simp

theorem powIdentity_680 (b Y m : Γ) (hb : b ≠ 0) (hm : m ≠ 0) :
    b * b * Y ^ 4 / (b * m) ^ 2 * m ^ 2 = Y ^ 4 := by
  field_simp

theorem maxMatrixEqPointSubmodule {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (h3 : u 3 ≠ 0)
    (h01Impl : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) :
    maxMatrix D w δ u * w (u 1 / u 3) ^ 2 * max 1 (w (u 1 / u 3)) ^ 2 =
        w (-(u 1 / u 3 * pointSubmodule_2 D δ u 0)) ^ 4 ∧
      maxMatrix D w δ (existsFrameFlat u) * max 1 (w (u 1 / u 3)) ^ 2 = w (pointSubmodule_2 D δ (existsFrameFlat u) 0) ^ 4 := by
  have hb : w (u 3) ≠ 0 := w.ne_zero_iff.mpr h3
  have hb' : (0 : Γ) < w (u 3) := zero_lt_iff.mpr hb
  have hn : maxCoordinateValuation w u = w (u 3) * max 1 (w (u 1 / u 3)) := by
    rw [maxIdentity_209 w u h01Impl h23, Valuation.map_div]
    rcases le_total (w (u 1)) (w (u 3)) with h | h
    · rw [max_eq_right h, max_eq_left ((div_le_one₀ hb').mpr h), mul_one]
    · rw [max_eq_left h, max_eq_right ((one_le_div₀ hb').mpr h)]
      field_simp
  have hna : maxCoordinateValuation w (existsFrameFlat u) = maxCoordinateValuation w u := by
    rw [maxIdentity_209 w u h01Impl h23,
      maxIdentity_209 w (existsFrameFlat u) (by simpa [existsFrameFlat] using h23) (by simpa [existsFrameFlat] using h01Impl)]
    simp [existsFrameFlat, max_comm]
  have hs' : sumIdentityUnfoldEq w (existsFrameFlat u) = existsFrameFlat u :=
    uIdentity_34 w (existsFrameFlat u) (by simpa [existsFrameFlat] using h23) (by simpa [existsFrameFlat] using h01Impl)
  have hc : ¬ w (existsFrameFlat u 0) < w (existsFrameFlat u 1) := by simp [existsFrameFlat, h23]
  have ha0 : existsFrameFlat u 0 = u 2 := rfl
  have ha1Impl : existsFrameFlat u 1 = u 3 := rfl
  generalize hmdImpl : max 1 (w (u 1 / u 3)) = m at hn
  have hm : m ≠ 0 := by
    rw [← hmdImpl]
    exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  refine ⟨?_, ?_⟩
  · simp only [maxMatrix, maxInProof, uIdentity_34 w u h01Impl h23, h01Impl, lt_irrefl, ite_false, hn]
    simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, Valuation.map_div, h01Impl]
    exact powIdentity_535 _ _ _ _ hb hm
  · simp only [maxMatrix, maxInProof, hs', hc, ite_false, hna, hn]
    rw [ha0, ha1Impl]
    simp only [Valuation.map_mul, Valuation.map_pow, h23]
    exact powIdentity_680 _ _ _ hb hm

theorem maxMatrixEqPointSubmodule_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hT : MatrixCondition_34 u S Θ) (hM : MatrixAlgCondition u S) :
    maxMatrix D S.finsuppStrictBound S.δ0 u = S.finsuppStrictBound (-(u 1 / u 3 * pointSubmodule_2 D S.δ0 u 0)) ^ 4 ∧ maxMatrix D S.finsuppStrictBound S.δ0 (existsFrameFlat u) = S.finsuppStrictBound
      (pointSubmodule_2 D S.δ0 (existsFrameFlat u) 0) ^ 4 ∧
    ∀ d, maxMatrix D (S.w d) (S.δ d) u * S.w d (u 1 / u 3) ^ 2 * max 1 (S.w d (u 1 / u 3)) ^ 2 = S.w d (-(u
      1 / u 3 * pointSubmodule_2 D (S.δ d) u 0)) ^ 4 ∧
      maxMatrix D (S.w d) (S.δ d) (existsFrameFlat u) * max 1 (S.w d (u 1 / u 3)) ^ 2 = S.w d (pointSubmodule_2 D (S.δ d) (existsFrameFlat
        u) 0) ^ 4 := by
  have hA := (algebraMapIdentity_333 hu S hN hZImpl hT hM).1
  have hNeInProof := hu.ne
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hAddEqLinearCombination_3 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
  have hoff : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hlt : S.finsuppStrictBound (u 0 + u 1) < maxCoordinateValuation S.finsuppStrictBound u := hN.2.2.2.2.2.1.2.1
  have h13 : S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 3) := by
    rw [Valuation.map_div, div_eq_one_iff_eq (S.finsuppStrictBound.ne_zero_iff.mpr (hNeInProof 3))] at hA
    exact hA
  have hc0 : S.finsuppStrictBound (u 0 + u 1) < S.finsuppStrictBound (u 1) := by
    by_contra hc
    rw [not_lt] at hc
    have hl1Impl : S.finsuppStrictBound (u 1) < maxCoordinateValuation S.finsuppStrictBound u := lt_of_le_of_lt hc hlt
    have g0Impl : S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u := by
      have e : u 0 = (u 0 + u 1) - u 1 := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.finsuppStrictBound _ _) (max_lt hlt hl1Impl)
    have g2 : S.finsuppStrictBound (u 2) < maxCoordinateValuation S.finsuppStrictBound u := by
      have e : u 2 = -(u 0 + u 1) - u 3 := by linear_combination h4
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.finsuppStrictBound _ _)
        (max_lt (by rwa [Valuation.map_neg]) (h13 ▸ hl1Impl))
    have continuousLinearMapInProof : S.finsuppStrictBound (u 3) < maxCoordinateValuation S.finsuppStrictBound u := h13 ▸ hl1Impl
    have hallImpl : ∀ i, S.finsuppStrictBound (u i) < maxCoordinateValuation S.finsuppStrictBound u := by
      intro i
      fin_cases i
      · exact g0Impl
      · exact hl1Impl
      · exact g2
      · exact continuousLinearMapInProof
    exact lt_irrefl _ ((Finset.sup_lt_iff (lt_of_le_of_lt bot_le hlt)).mpr fun i _ => hallImpl i)
  have hCoeffEqPosOfNeZero : S.finsuppStrictBound ((u 0 + u 1) / u 1) < 1 := by
    rw [Valuation.map_div, div_lt_one₀ (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr (hNeInProof 1)))]
    exact hc0
  have hC2NeNonZeroDivisors : S.finsuppStrictBound ((u 2 + u 3) / u 3) < 1 := by
    rw [hAddEqLinearCombination_3, Valuation.map_div, Valuation.map_neg,
      div_lt_one₀ (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr (hNeInProof 3))), ← h13]
    exact hc0
  have hd : ∀ d, S.w d ((u 0 + u 1) / u 1) < 1 ∧ S.w d ((u 2 + u 3) / u 3) < 1 := fun d =>
    ⟨oneStrictBound_45 (S.finsuppStrictBound.ne_zero_iff.mpr (div_ne_zero hoff (hNeInProof 1))) (S.hPrimrecSuccEqZero _)
        (S.size d _) hCoeffEqPosOfNeZero,
      oneStrictBound_45 (S.finsuppStrictBound.ne_zero_iff.mpr (div_ne_zero (hu.off 2 3 (by decide)) (hNeInProof 3)))
        (S.hPrimrecSuccEqZero _) (S.size d _) hC2NeNonZeroDivisors⟩
  have e0 := maxMatrixEqPointSubmodule (D := D) S.finsuppStrictBound S.δ0 u (hNeInProof 3) (hbZeroLtIffEq S.finsuppStrictBound (hNeInProof 1) hCoeffEqPosOfNeZero)
    (hbZeroLtIffEq S.finsuppStrictBound (hNeInProof 3) hC2NeNonZeroDivisors)
  rw [hA] at e0
  refine ⟨?_, ?_, fun d => maxMatrixEqPointSubmodule (D := D) (S.w d) (S.δ d) u (hNeInProof 3)
    (hbZeroLtIffEq _ (hNeInProof 1) (hd d).1) (hbZeroLtIffEq _ (hNeInProof 3) (hd d).2)⟩
  · simpa using e0.1
  · simpa using e0.2

theorem powStrictBound_101 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ^ 2 < Θ) : w (y + z) ^ 2 < Θ := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add y z) 2) ?_
  rcases max_choice (w y) (w z) with h | h <;> rw [h] <;> assumption

theorem powStrictBound_82 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ^ 2 < Θ) : w (y - z) ^ 2 < Θ := by
  rw [sub_eq_add_neg]
  exact powStrictBound_101 w hy (by rwa [Valuation.map_neg])

theorem powStrictBound_150 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ≤ 1) : w (y * z) ^ 2 < Θ := by
  rw [map_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (mul_le_of_le_one_right zero_le hz) 2) hy

theorem oneStrictBound_123 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y : F}
    (hy : w y ^ 2 < Θ) (hΘ : Θ < 1) : w y < 1 :=
  (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).mp (hy.trans hΘ)

theorem powStrictBound_44 {x Θ t : Γ} (hFrameIdentity_4 : Θ ≠ 0) (hOneStrictBound_2 : Θ < 1) (ht : t < 1)
    (hx : x ^ 7 ≤ max (t ^ 7 * Θ ^ 4) (Θ ^ 7)) : x ^ 2 < Θ := by
  have hpos : 0 < Θ := zero_lt_iff.mpr hFrameIdentity_4
  by_contra hc
  push Not at hc
  have h1 : Θ ^ 7 ≤ max (t ^ 7 * Θ ^ 4) (Θ ^ 7) ^ 2 := by
    calc Θ ^ 7 ≤ (x ^ 2) ^ 7 := pow_le_pow_left₀ zero_le hc 7
      _ = (x ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ zero_le hx 2
  rcases max_choice (t ^ 7 * Θ ^ 4) (Θ ^ 7) with h | h <;> rw [h] at h1
  · have hPowEqOneLePow_32 : t ^ 14 * Θ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right zero_le hOneStrictBound_2.le) (pow_lt_one₀ zero_le ht (by norm_num))
    have e : (t ^ 7 * Θ ^ 4) ^ 2 = (t ^ 14 * Θ) * Θ ^ 7 := by
      rw [mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul]
    rw [e] at h1
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left (pow_pos hpos 7) hPowEqOneLePow_32))
  · rw [← pow_mul] at h1
    exact absurd h1 (not_le.mpr (pow_lt_pow_right_of_lt_one₀ hpos hOneStrictBound_2 (by norm_num)))

theorem nIdentity_65 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {a c : F}
    (hc : w c ≤ N) (hs : w (a + c) < N) : w a = N → w c = N := by
  intro h
  by_contra hc'
  have hlt : w c < w a := h ▸ lt_of_le_of_ne hc hc'
  rw [w.map_add_eq_of_lt_left hlt, h] at hs
  exact lt_irrefl _ hs

theorem addIdentity_994 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b x : F) (hx : x ≠ 0) (hDx : D x ≠ 0) (hbx : b - x ≠ 0) :
    D b / (D x / x) = b + D ((b - x) / x) / ((b - x) / x) / (D x / x) * (b - x) := by
  rw [Derivation.leibniz_div, map_sub, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem addIdentity_1043 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b x t : F) (hx : x ≠ 0) (hDx : D x ≠ 0) (hβ : D b / (D x / x) = b + t * (b - x)) :
    D (D b / (D x / x)) / (D x / x) =
      D b / (D x / x) + D t / (D x / x) * (b - x) + t * (D b / (D x / x) - x) := by
  have e : D (D b / (D x / x)) = D (b + t * (b - x)) := by rw [hβ]
  rw [e, map_add, Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem powLtLam {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hT : MatrixCondition_34 u S Θ) (hM : MatrixAlgCondition u S) :
    S.finsuppStrictBound ((u 0 + u 1) / u 3) ^ 2 < Θ ∧ S.finsuppStrictBound (tA D u) ^ 2 < Θ ∧ S.finsuppStrictBound (D ((u 0 + u 1) / u 3) / lam D
      u) ^ 2 < Θ ∧
    S.finsuppStrictBound (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) ^ 2 < Θ := by
  obtain ⟨hx1, -, -⟩ := algebraMapIdentity_333 hu S hN hZImpl hT hM
  unfold PrimrecSuccOneCondition at hN
  obtain ⟨hL0Impl, -, hFrameIdentity_4, -, hTBound_3, hOne, -⟩ := hN
  unfold LevelSeven.One at hOne
  obtain ⟨hL, hlt, hH, -⟩ := hOne
  have hNeInProof := hu.ne
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hOneStrictBound_2 : Θ < 1 := hTBound_3
  have hpos : 0 < Θ := zero_lt_iff.mpr hFrameIdentity_4
  have hle : ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have h23 : S.finsuppStrictBound (u 2 + u 3) < maxCoordinateValuation S.finsuppStrictBound u := by
    have hs := hu.eq
    rw [Fin.sum_univ_four] at hs
    have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
    rw [this, Valuation.map_neg]
    exact hlt
  have hAddEqValuation : S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq ((S.finsuppStrictBound.ne_zero_iff).mpr (hNeInProof 3))).mp hx1
  have k1Impl : S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (u i))
    have hk' : S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := hk.symm
    fin_cases k
    · exact nIdentity_65 S.finsuppStrictBound (hle 1) hlt hk'
    · exact hk'
    · exact hAddEqValuation.trans (nIdentity_65 S.finsuppStrictBound (hle 3) h23 hk')
    · exact hAddEqValuation.trans hk'
  have mvPolynomialInProof : S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u :=
    nIdentity_65 S.finsuppStrictBound (hle 0) (by rwa [add_comm]) k1Impl
  have k3 : S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u := hAddEqValuation.symm.trans k1Impl
  have k2Impl : S.finsuppStrictBound (u 2) = maxCoordinateValuation S.finsuppStrictBound u :=
    nIdentity_65 S.finsuppStrictBound (hle 2) (by rwa [add_comm]) k3
  have inlInr : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := k1Impl ▸ (S.finsuppStrictBound.ne_zero_iff).mpr (hNeInProof 1)
  have hLtIrreflStrictBound : sumIdentityUnfoldEq S.finsuppStrictBound u = u := by
    unfold sumIdentityUnfoldEq
    simp [mvPolynomialInProof, k1Impl, k2Impl, k3]
  rw [hLtIrreflStrictBound] at hL hH
  unfold SubDegLowFlagData at hH
  obtain ⟨-, hPowEqPowLeOfLeOne_2, hPowLeJ_8, -, -⟩ := hH k3
  have hb : S.finsuppStrictBound ((u 0 + u 1) / u 3) ^ 2 < Θ := powStrictBound_44 hFrameIdentity_4 hOneStrictBound_2 h2 hPowEqPowLeOfLeOne_2
  have hPermIdentity : S.finsuppStrictBound (u 0 / u 1) = 1 := by rw [map_div₀, mvPolynomialInProof, k1Impl, div_self inlInr]
  have htA : S.finsuppStrictBound (tA D u) ^ 2 < Θ := by
    rw [map_mul, hPermIdentity, one_mul, map_pow, hx1, one_pow, div_one] at hPowLeJ_8
    exact powStrictBound_44 hFrameIdentity_4 hOneStrictBound_2 h2 hPowLeJ_8
  have hlam : lam D u = D (u 1 / u 3) / (u 1 / u 3) := rfl
  have hClosedBallMembership : u 1 / u 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hLamNonneg_2 : lam D u ≠ 0 := fun h => hL0Impl (by rw [← hL, h, map_zero])
  have hDX : D (u 1 / u 3) ≠ 0 := by
    intro h
    apply hLamNonneg_2
    rw [hlam, h, zero_div]
  have hb1 : S.finsuppStrictBound ((u 0 + u 1) / u 3) < 1 := oneStrictBound_123 S.finsuppStrictBound hb hOneStrictBound_2
  have hLeOfLtIdentity : S.finsuppStrictBound (tA D u) < 1 := oneStrictBound_123 S.finsuppStrictBound htA hOneStrictBound_2
  have hbx : (u 0 + u 1) / u 3 - u 1 / u 3 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, hx1] at hb1
    exact lt_irrefl _ hb1
  have hAddIdentity_281 : S.finsuppStrictBound ((u 0 + u 1) / u 3 - u 1 / u 3) ≤ 1 :=
    (S.finsuppStrictBound.map_sub _ _).trans (max_le hb1.le hx1.le)
  have hq : u 0 / u 1 = ((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
    field_simp [hNeInProof 1, hNeInProof 3]
    ring
  have hAddIdentity_222 : tA D u = D (((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) /
      (((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) / (D (u 1 / u 3) / (u 1 / u 3)) := by
    unfold tA subringIdentity lam subringIdentity
    rw [hq]
  have effectiveForm_25 : D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) =
      (u 0 + u 1) / u 3 + tA D u * ((u 0 + u 1) / u 3 - u 1 / u 3) := by
    rw [hAddIdentity_222]
    exact addIdentity_994 D _ _ hClosedBallMembership hDX hbx
  have hβ : S.finsuppStrictBound (D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3))) ^ 2 < Θ := by
    rw [effectiveForm_25]
    exact powStrictBound_101 S.finsuppStrictBound hb (powStrictBound_150 S.finsuppStrictBound htA hAddIdentity_281)
  have hAddBound_15 : S.finsuppStrictBound (D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) - u 1 / u 3) ≤ 1 :=
    (S.finsuppStrictBound.map_sub _ _).trans (max_le (oneStrictBound_123 S.finsuppStrictBound hβ hOneStrictBound_2).le hx1.le)
  have hzcImpl : S.finsuppStrictBound (adjoinEqA D u 1) ^ 2 < Θ := by
    have hz := hZImpl.1
    unfold zzImpl at hz
    rw [if_pos (k2Impl.trans k3.symm), hLtIrreflStrictBound] at hz
    unfold finCasesExacts at hz
    rw [if_neg (by rw [mvPolynomialInProof, k1Impl]; exact lt_irrefl _)] at hz
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, mvPolynomialInProof, k1Impl, k2Impl, k3, mul_comm,
      mul_div_assoc, ← pow_three', div_self (pow_ne_zero 3 inlInr), mul_one] at hz
    have hsq : (S.finsuppStrictBound (adjoinEqA D u 1) ^ 2) ^ 2 ≤ (S.finsuppStrictBound 2 ^ 2 * Θ) ^ 2 := by
      rw [← pow_mul, mul_pow, ← pow_mul]
      exact hz
    have := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
    exact lt_of_le_of_lt this (mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le h2 two_ne_zero))
  have hPowIdentity_649 : D (tA D u) / (D (u 1 / u 3) / (u 1 / u 3)) = adjoinEqA D u 1 - tA D u - tA D u ^ 2 := by
    unfold adjoinEqA
    rw [hlam]
    ring
  have hEquivEqPow : S.finsuppStrictBound (D (tA D u) / (D (u 1 / u 3) / (u 1 / u 3))) ^ 2 < Θ := by
    rw [hPowIdentity_649, pow_two (tA D u)]
    exact powStrictBound_82 S.finsuppStrictBound (powStrictBound_82 S.finsuppStrictBound hzcImpl htA) (powStrictBound_150 S.finsuppStrictBound htA hLeOfLtIdentity.le)
  rw [hlam]
  refine ⟨hb, htA, hβ, ?_⟩
  rw [addIdentity_1043 D _ _ _ hClosedBallMembership hDX effectiveForm_25]
  exact powStrictBound_101 S.finsuppStrictBound (powStrictBound_101 S.finsuppStrictBound hβ (powStrictBound_150 S.finsuppStrictBound hEquivEqPow hAddIdentity_281))
    (powStrictBound_150 S.finsuppStrictBound htA hAddBound_15)

theorem powLtY {w2Impl t m Θ Y : Γ} (hw2Impl : w2Impl ≠ 0) (ht : t ≤ w2Impl * m) (hm : m ^ 2 < Θ)
    (hY : w2Impl ^ 4 * Θ ^ 2 ≤ Y) : t ^ 4 < Y := by
  calc t ^ 4 ≤ (w2Impl * m) ^ 4 := pow_le_pow_left₀ zero_le ht 4
    _ = w2Impl ^ 4 * (m ^ 2) ^ 2 := by rw [mul_pow, ← pow_mul]
    _ < w2Impl ^ 4 * Θ ^ 2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hm zero_le two_ne_zero)
          (pow_pos (zero_lt_iff.mpr hw2Impl) 4)
    _ ≤ Y := hY

theorem maxStrictBound {a c Θ : Γ} (ha : a ^ 2 < Θ) (hc : c ^ 2 < Θ) : max a c ^ 2 < Θ := by
  rcases le_total a c with h | h
  · rw [max_eq_right h]; exact hc
  · rw [max_eq_left h]; exact ha

theorem aLtOne_3 {a Θ : Γ} (ha : a ^ 2 < Θ) (hΘ : Θ < 1) : a < 1 := by
  by_contra hc
  push Not at hc
  exact absurd (lt_of_le_of_lt (one_le_pow₀ hc) (ha.trans hΘ)) (lt_irrefl _)

theorem subringIdentityEqSub_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b l β : F) (hx : x ≠ 0) (hbx : b - x ≠ 0) (hl : l ≠ 0) (hDx : D x = l * x)
    (hDb : D b = l * β) : subringIdentity D ((b - x) / x) / l = (β - b) / (b - x) := by
  simp only [subringIdentity, Derivation.leibniz_div, smul_eq_mul, map_sub, hDx, hDb]
  field_simp
  ring

theorem subEqPow_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b l β y : F) (hbx : b - x ≠ 0) (hl : l ≠ 0) (hDx : D x = l * x) (hDb : D b = l * β)
    (hMulIdentity_35 : D β = l * y) :
    D ((β - b) / (b - x)) / l = ((y - β) * (b - x) - (β - b) * (β - x)) / (b - x) ^ 2 := by
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, hDx, hDb, hMulIdentity_35]
  field_simp

theorem pointSubmoduleLtMatrix {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hT : MatrixCondition_34 u S Θ) (hM : MatrixAlgCondition u S) :
    ∀ d, S.finsuppStrictBound ((-(u 1 / u 3 * pointSubmodule_2 D (S.δ d) u 0)) - (-(u 1 / u 3 * pointSubmodule_2 D S.δ0 u 0))) ^ 4 < matrixInProof_43 D S.finsuppStrictBound
      S.δ0 u ∧
    S.finsuppStrictBound ((2 * (u 1 * nonnegativeMaxNonnegative D (S.δ d) u / lam D u)) - (2 * (u 1 * nonnegativeMaxNonnegative D S.δ0 u / lam D u))) ^ 4 < matrixInProof_43 D
      S.finsuppStrictBound S.δ0 u := by
  intro d
  have hNeInProof := hu.ne
  have h1 : u 1 ≠ 0 := hNeInProof 1
  have h3 : u 3 ≠ 0 := hNeInProof 3
  have h01Impl : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  obtain ⟨hx1, -, -⟩ := algebraMapIdentity_333 hu S hN hZImpl hT hM
  obtain ⟨hb, htA, hβ, hy⟩ := powLtLam hu S hN hZImpl hT hM
  obtain ⟨φ, hφ⟩ := S.compat d
  have he : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro g
    have := hφ g
    simpa using this
  have hw2Impl : S.finsuppStrictBound (2 : F) ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact ofMulPow_2
  have hsmImpl : S.finsuppStrictBound (2 : F) < 1 := by
    have := S.small
    simpa using this
  have hOneStrictBound_2 : Θ < 1 := hN.2.2.2.2.1
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hDx : D (u 1 / u 3) = lam D u * (u 1 / u 3) := by
    rw [lam, subringIdentity, div_mul_cancel₀ _ hx0]
  have hm2Impl : max (max (S.finsuppStrictBound ((u 0 + u 1) / u 3)) (S.finsuppStrictBound (tA D u)))
      (max (S.finsuppStrictBound (D ((u 0 + u 1) / u 3) / lam D u))
        (S.finsuppStrictBound (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u))) ^ 2 < Θ :=
    maxStrictBound (maxStrictBound hb htA) (maxStrictBound hβ hy)
  set m := max (max (S.finsuppStrictBound ((u 0 + u 1) / u 3)) (S.finsuppStrictBound (tA D u)))
      (max (S.finsuppStrictBound (D ((u 0 + u 1) / u 3) / lam D u))
        (S.finsuppStrictBound (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u))) with hm
  have hbmImpl : S.finsuppStrictBound ((u 0 + u 1) / u 3) ≤ m := le_max_of_le_left (le_max_left _ _)
  have htm : S.finsuppStrictBound (tA D u) ≤ m := le_max_of_le_left (le_max_right _ _)
  have hMulBound_34 : S.finsuppStrictBound (D ((u 0 + u 1) / u 3) / lam D u) ≤ m := le_max_of_le_right (le_max_left _ _)
  have hymImpl : S.finsuppStrictBound (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) ≤ m :=
    le_max_of_le_right (le_max_right _ _)
  have hb1 := aLtOne_3 hb hOneStrictBound_2
  have hAddBound_15 := aLtOne_3 hβ hOneStrictBound_2
  have hTm : S.finsuppStrictBound (D (tA D u) / lam D u) ≤ m := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have hbx : S.finsuppStrictBound ((u 0 + u 1) / u 3 - u 1 / u 3) = 1 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hx1]; exact hb1)]
      exact hx1
    have hAddDistinct_22 : (u 0 + u 1) / u 3 - u 1 / u 3 ≠ 0 := by
      intro h
      rw [h, map_zero] at hbx
      exact zero_ne_one hbx
    have hDb : D ((u 0 + u 1) / u 3) = lam D u * (D ((u 0 + u 1) / u 3) / lam D u) := by
      rw [mul_div_assoc']
      exact (mul_div_cancel_left₀ _ hl).symm
    have hMulIdentity_35 : D (D ((u 0 + u 1) / u 3) / lam D u) =
        lam D u * (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) := by
      field_simp
    have hq : u 0 / u 1 = ((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
      field_simp
      ring
    have hEquivEqMul : tA D u = (D ((u 0 + u 1) / u 3) / lam D u - (u 0 + u 1) / u 3) /
        ((u 0 + u 1) / u 3 - u 1 / u 3) := by
      rw [tA, hq]
      exact subringIdentityEqSub_6 D _ _ _ _ hx0 hAddDistinct_22 hl hDx hDb
    rw [hEquivEqMul, subEqPow_13 D _ _ _ _ _ hAddDistinct_22 hl hDx hDb hMulIdentity_35, map_div₀, map_pow, hbx, one_pow,
      div_one]
    apply Valuation.map_sub_le
    · rw [map_mul, hbx, mul_one]
      exact Valuation.map_sub_le _ hymImpl hMulBound_34
    · rw [map_mul, ← mul_one m]
      exact mul_le_mul' (Valuation.map_sub_le _ hMulBound_34 hbmImpl)
        (Valuation.map_sub_le _ hAddBound_15.le hx1.le)
  have hK : φ * D (tA D u) = φ * D (u 1 / u 3) / (u 1 / u 3) * (D (tA D u) / lam D u) := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [tA, hl]
    · rw [hDx]
      field_simp
  refine ⟨powLtY hw2Impl ?_ hm2Impl hT.1, powLtY hw2Impl ?_ hm2Impl hT.1⟩
  · have hidImpl : (-(u 1 / u 3 * pointSubmodule_2 D (S.δ d) u 0)) - (-(u 1 / u 3 * pointSubmodule_2 D S.δ0 u 0)) =
        -(u 1 / u 3) * ((S.δ d (tA D u) - S.δ0 (tA D u) - φ * D (tA D u)) -
          (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
            (D (tA D u) / lam D u)) := by
      simp only [pointSubmodule_2, zero_mul, add_zero]
      linear_combination (-(u 1 / u 3)) * hK
    rw [hidImpl, map_mul, Valuation.map_neg, hx1, one_mul]
    apply Valuation.map_sub_le
    · exact (he _).trans (mul_le_mul' le_rfl htm)
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) hTm
  · rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have hidImpl : (2 * (u 1 * nonnegativeMaxNonnegative D (S.δ d) u / lam D u)) - (2 * (u 1 * nonnegativeMaxNonnegative D S.δ0 u / lam D u)) =
        (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
          (D ((u 0 + u 1) / u 3) / lam D u) -
        (S.δ d ((u 0 + u 1) / u 3) - S.δ0 ((u 0 + u 1) / u 3) - φ * D ((u 0 + u 1) / u 3)) := by
      simp only [nonnegativeMaxNonnegative, jjImpl, symbol]
      rw [hDx]
      field_simp
      ring
    rw [hidImpl]
    apply Valuation.map_sub_le
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) hMulBound_34
    · exact (he _).trans (mul_le_mul' le_rfl hbmImpl)

theorem powStrictBound_43 {a b : Γ} (h : a ^ 2 < b) : a ^ 4 < b ^ 2 := by
  have h' : (a ^ 2) ^ 2 < b ^ 2 := pow_lt_pow_left₀ h zero_le two_ne_zero
  rwa [← pow_mul] at h'

theorem lamIdentity_83 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0) : lam D (existsFrameFlat u) = -lam D u := by
  have he : (existsFrameFlat u) 1 / (existsFrameFlat u) 3 = (u 1 / u 3)⁻¹ := by
    simp [existsFrameFlat, inv_div]
  simp only [lam, subringIdentity, he, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem lamIdentity_97 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (hb : 1 + (u 0 + u 1) / u 3 ≠ 0) :
    tA D (existsFrameFlat u) = -(D ((u 0 + u 1) / u 3) / lam D u) / (1 + (u 0 + u 1) / u 3) := by
  have h3 := hu.ne 3
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : (existsFrameFlat u) 0 / (existsFrameFlat u) 1 = -(1 + (u 0 + u 1) / u 3) := by
    simp only [existsFrameFlat]
    simp
    field_simp
    linear_combination hs
  rw [tA, h23, lamIdentity_83 (hu.ne 1) h3]
  have hb' : -(1 + (u 0 + u 1) / u 3) ≠ 0 := neg_ne_zero.mpr hb
  simp only [subringIdentity, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
  by_cases hl : lam D u = 0
  · simp [hl]
  · field_simp

theorem pointSubmoduleLtMatrix_5 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hT : MatrixCondition_34 u S Θ) (hM : MatrixAlgCondition u S) :
    ∀ d, S.finsuppStrictBound ((pointSubmodule_2 D (S.δ d) (existsFrameFlat u) 0) - (pointSubmodule_2 D S.δ0 (existsFrameFlat u) 0)) ^ 4 < matrixInProof_43 D S.finsuppStrictBound S.δ0 u := by
  intro d
  obtain ⟨hPowEqSubfieldIdentity, -, hNeZeroIffExists_11, hNeZeroIffExists_18⟩ := powLtLam hu S hN hZImpl hT hM
  obtain ⟨-, -, hFrameIdentity_4, -, hTBound_3, -⟩ := hN
  have hyyImpl := hT.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hφ' : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro g
    simpa using hφ g
  have hEquivEqBy : S.finsuppStrictBound 2 ≤ 1 := by
    have := S.finsuppStrictBound.map_add 1 1
    rwa [one_add_one_eq_two, S.finsuppStrictBound.map_one, max_self] at this
  have memComplSingletonIff : S.finsuppStrictBound 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have hOneStrictBound_2 : Θ ≤ 1 := hTBound_3.le
  have hlt1 : ∀ a : Γ, a ^ 2 < Θ → a < 1 := by
    intro a ha
    by_contra hc
    push Not at hc
    exact absurd (ha.trans_le hOneStrictBound_2) (not_lt.mpr (one_le_pow₀ hc))
  have hb1 : S.finsuppStrictBound (1 + (u 0 + u 1) / u 3) = 1 := Valuation.map_one_add_of_lt _ (hlt1 _ hPowEqSubfieldIdentity)
  have hb0Impl : 1 + (u 0 + u 1) / u 3 ≠ 0 := fun h => by
    rw [h, map_zero] at hb1
    exact zero_ne_one hb1
  have htBImpl := lamIdentity_97 (K := K) (D := D) hu hb0Impl
  have hlam := lamIdentity_83 (K := K) (D := D) h1 h3
  set bbImpl := (u 0 + u 1) / u 3 with hbbImpl
  set β := D bbImpl / lam D u with hβ
  set γ := D β / lam D u with hγ
  set tB := tA D (existsFrameFlat u) with neZeroIffExists_9
  set x' := (existsFrameFlat u) 1 / (existsFrameFlat u) 3 with hx'
  have hMulNeZeroDistinct : x' ≠ 0 := by simp [x', existsFrameFlat, h1, h3]
  set lInProof_3 := lam D (existsFrameFlat u) with hLDistinct
  set E := D tB / lInProof_3 with hE
  have hEval : E = γ / (1 + bbImpl) - β ^ 2 / (1 + bbImpl) ^ 2 := by
    rw [hE, htBImpl, hlam]
    by_cases hl : lam D u = 0
    · simp [hβ, hγ, hl]
    · have hDb : D bbImpl = β * lam D u := by rw [hβ]; field_simp
      have hMulIdentity_35 : D β = γ * lam D u := by rw     [hγ]; field_simp
      rw [Derivation.leibniz_div, map_neg,          map_add, Derivation.map_one_eq_zero, zero_add, hDb, hMulIdentity_35]
      simp only [smul_eq_mul]
      field_simp
      ring
  have key : D tB = lInProof_3 * E := by
    by_cases hl : lInProof_3 = 0
    · have : tB = 0 := by
        simp only [tB, tA]
        rw [show lam D (existsFrameFlat u) = 0 from hl, div_zero]
      rw [this, D.map_zero, hl, zero_mul]
    · rw [hE]
      field_simp
  have hyc : pointSubmodule_2 D (S.δ d) (existsFrameFlat u) 0 - pointSubmodule_2 D S.δ0 (existsFrameFlat u) 0 =
      (S.δ d tB - S.δ0 tB - φ * D tB) - (S.δ d x' - S.δ0 x' - φ * D x') / x' * E +
        φ * (D tB - D x' / x' * E) := by
    show (S.δ d tB - S.δ d x' / x' * D tB / lInProof_3 + 0 * tB * 2 * mvPolynomialInProof_56 D (S.δ d) (existsFrameFlat u)) -
      (S.δ0 tB - S.δ0 x' / x' * D tB / lInProof_3 + 0 * tB * 2 * mvPolynomialInProof_56 D S.δ0 (existsFrameFlat u)) = _
    rw [hE]
    ring
  have hz : D tB - D x' / x' * E = 0 := sub_eq_zero.mpr key
  rw [hyc, hz, mul_zero, add_zero]
  set M := max (S.finsuppStrictBound β) (max (S.finsuppStrictBound γ) (S.finsuppStrictBound β ^ 2)) with hMdefImpl
  have hNeZeroIffExists_2 : S.finsuppStrictBound tB = S.finsuppStrictBound β := by
    rw [htBImpl, map_div₀, Valuation.map_neg, hb1, div_one]
  have hwE : S.finsuppStrictBound E ≤ max (S.finsuppStrictBound γ) (S.finsuppStrictBound β ^ 2) := by
    rw [hEval]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_div₀, hb1, div_one]
    · rw [map_div₀, map_pow, map_pow, hb1, one_pow, div_one]
  have he2Impl : S.finsuppStrictBound ((S.δ d x' - S.δ0 x' - φ * D x') / x') ≤ S.finsuppStrictBound 2 := by
    have hx0 : S.finsuppStrictBound x' ≠ 0 := (Valuation.ne_zero_iff _).mpr hMulNeZeroDistinct
    rw [map_div₀]
    calc S.finsuppStrictBound (S.δ d x' - S.δ0 x' - φ * D x') / S.finsuppStrictBound x' ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound x' / S.finsuppStrictBound x' := by
          gcongr <;> first | exact hφ' x' | exact zero_le
      _ = S.finsuppStrictBound 2 := by field_simp
  have hdiff : S.finsuppStrictBound ((S.δ d tB - S.δ0 tB - φ * D tB) -
      (S.δ d x' - S.δ0 x' - φ * D x') / x' * E) ≤ S.finsuppStrictBound 2 * M := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine (hφ' tB).trans ?_
      rw [hNeZeroIffExists_2]
      gcongr
      exact le_max_left _ _
    · rw [map_mul]
      calc _ ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound E := by gcongr
        _ ≤ S.finsuppStrictBound 2 * M := by
          gcongr
          exact hwE.trans (le_max_right     _ _)
  have hM2 : M ^ 2 < Θ := by
    have hAddBound_15 : S.finsuppStrictBound β ^ 2 ≤ 1 := (hNeZeroIffExists_11.trans_le hOneStrictBound_2).le
    have hLe_105 : (S.finsuppStrictBound β ^ 2) ^ 2 < Θ :=
      lt_of_le_of_lt (pow_le_of_le_one zero_le hAddBound_15 two_ne_zero) hNeZeroIffExists_11
    rcases max_choice (S.finsuppStrictBound β) (max (S.finsuppStrictBound γ) (S.finsuppStrictBound β ^ 2)) with h | h <;> rw [hMdefImpl, h]
    · exact hNeZeroIffExists_11
    · rcases max_choice (S.finsuppStrictBound γ) (S.finsuppStrictBound β ^ 2) with h' | h' <;> rw [h']
      · exact hNeZeroIffExists_18
      · exact hLe_105
  calc _ ≤ (S.finsuppStrictBound 2 * M) ^ 4 := pow_le_pow_left₀ zero_le hdiff 4
    _ = S.finsuppStrictBound 2 ^ 4 * M ^ 4 := mul_pow _ _ _
    _ < S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 :=
        mul_lt_mul_of_pos_left (powStrictBound_43 hM2) (pow_pos (zero_lt_iff.mpr memComplSingletonIff) 4)
    _ ≤ _ := hyyImpl

theorem withZeroNeZeroIffExistsLt_16 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.toAdd_lt.mp (Prod.Lex.lt_iff.mpr (Or.inl hl))

theorem ltTrichotomyAbsurdLt_4 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = primrecSucc γ')
    (hlt : γ < γ') : logLeNatAbs γ < logLeNatAbs γ' := by
  rcases lt_trichotomy (logLeNatAbs γ) (logLeNatAbs γ') with hl | hl | hl
  · exact hl
  · exact absurd (aEqB_16 h h' hl ho) hlt.ne
  · exact absurd (withZeroNeZeroIffExistsLt_16 h' h hl) (not_lt.mpr hlt.le)

theorem sumUnivFourLinearCombinationEq_2 {F : Type} [Field F] (w : Valuation F Γ) {u : Fin 4 → F}
    (heq : ∑ i, u i = 0) (h01Impl : w (u 0 + u 1) < w (u 1)) (h13 : w (u 1) ≤ w (u 3)) :
    sumIdentityUnfoldEq w u = u ∧ w (u 3) = maxCoordinateValuation w u := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have hMapDivIdentity_3 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have h10Impl : ¬ w (u 1) < w (u 0) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at h01Impl
    exact absurd (h01Impl.trans h) (lt_irrefl _)
  have h32 : ¬ w (u 3) < w (u 2) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at hMapDivIdentity_3
    rw [hMapDivIdentity_3] at h
    exact absurd ((h.trans h01Impl).trans_le h13) (lt_irrefl _)
  have h2' : ¬ w (u 2) < w (u 3) := by
    intro h
    have := w.map_add_eq_of_lt_right h
    rw [this] at hMapDivIdentity_3
    rw [← hMapDivIdentity_3] at h01Impl
    exact absurd (h01Impl.trans_le h13) (lt_irrefl _)
  refine ⟨?_, ?_⟩
  · funext i
    simp [sumIdentityUnfoldEq, h10Impl, h32]
  · refine le_antisymm (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact (not_lt.mp h10Impl).trans h13
    · exact h13
    · exact not_lt.mp h32
    · exact le_rfl

theorem addStrictBound_13 {F : Type} [Field F] (w : Valuation F Γ) {u : Fin 4 → F}
    (heq : ∑ i, u i = 0) (h13 : w (u 1) = w (u 3)) (hlt : w (u 0 + u 1) < maxCoordinateValuation w u) :
    w (u 0 + u 1) < w (u 1) := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have hMapDivIdentity_3 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have hle : w (u 1) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1)
  rcases hle.lt_or_eq with h1 | h1
  · exfalso
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    change maxCoordinateValuation w u = w (u i) at hi
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      rw [hi] at h1 hlt
      rw [w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.mk_one] at hi
      rw [hi] at h1
      exact lt_irrefl _ h1
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      rw [hi, ← hMapDivIdentity_3, w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      exact lt_irrefl _ h1
  · rw [h1]
    exact hlt

theorem lamIdentity_115 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hT : MatrixCondition_34 u S Θ) (hM : MatrixAlgCondition u S) :
    S.finsuppStrictBound (2 * (u 1 * nonnegativeMaxNonnegative D S.δ0 u / lam D u)) ^ 4 ≤ matrixInProof_43 D S.finsuppStrictBound S.δ0 u ∧ ∀ d, S.w d (u 1 / u 3) < 1 →
    S.w d (2 * (u 1 * nonnegativeMaxNonnegative D (S.δ d) u / lam D u)) ^ 2 = S.finsuppStrictBound (2 * (u 1 * nonnegativeMaxNonnegative D S.δ0 u / lam D u)) ^
      2 * S.w d (u 1 / u 3) := by
  have hRootNeValuation : S.finsuppStrictBound 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have hx1 : S.finsuppStrictBound (u 1 / u 3) = 1 := (algebraMapIdentity_333 hu S hN hZImpl hT hM).1
  have hNeZeroIffDistinct_3 : S.finsuppStrictBound (u 3) ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr (hu.ne 3)
  have h13 : S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq hNeZeroIffDistinct_3).mp hx1
  obtain ⟨-, hlt0, hH0, -⟩ := hN.2.2.2.2.2.1
  have h01Impl : S.finsuppStrictBound (u 0 + u 1) < S.finsuppStrictBound (u 1) := addStrictBound_13 S.finsuppStrictBound hu.eq h13 hlt0
  obtain ⟨hNeZeroIffExists_20, hn0Impl⟩ := sumUnivFourLinearCombinationEq_2 S.finsuppStrictBound hu.eq h01Impl h13.le
  rw [hNeZeroIffExists_20] at hH0
  have hJ0Impl := (hH0 hn0Impl).2.2.2.2
  simp only [h01Impl, ↓reduceIte, hx1, mul_one] at hJ0Impl
  refine ⟨?_, ?_⟩
  · rw [map_mul, mul_pow, show S.finsuppStrictBound (u 1 * nonnegativeMaxNonnegative D S.δ0 u / lam D u) ^ 4 =
      (S.finsuppStrictBound (u 1 * nonnegativeMaxNonnegative D S.δ0 u / lam D u) ^ 2) ^ 2 by rw [← pow_mul], hJ0Impl]
    exact hT.1
  · intro d hd
    have hAddNeOff_6 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
    have hlg : logLeNatAbs (S.finsuppStrictBound (u 0 + u 1)) < logLeNatAbs (S.finsuppStrictBound (u 1)) :=
      ltTrichotomyAbsurdLt_4 ((S.finsuppStrictBound.ne_zero_iff).mpr hAddNeOff_6) ((S.finsuppStrictBound.ne_zero_iff).mpr (hu.ne 1))
        (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h01Impl
    have hAddEqBy_42 : S.w d (u 0 + u 1) < S.w d (u 1) := by
      apply withZeroNeZeroIffExistsLt_16 ((S.w d).ne_zero_iff.mpr hAddNeOff_6) ((S.w d).ne_zero_iff.mpr (hu.ne 1))
      rw [S.size, S.size]
      exact hlg
    have hNeZeroIffDistinct_8 : S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (hu.ne 3)
    have hByIdentity_332 : S.w d (u 1) ≤ S.w d (u 3) := by
      rw [map_div₀] at hd
      have := (div_lt_one₀ (zero_lt_iff.mpr hNeZeroIffDistinct_8)).mp hd
      exact this.le
    obtain ⟨-, -, differentiableOnBall_4, -⟩ := hN.2.2.2.2.2.2 d
    obtain ⟨hNeZeroIffExists_15, hnd⟩ := sumUnivFourLinearCombinationEq_2 (S.w d) hu.eq hAddEqBy_42 hByIdentity_332
    rw [hNeZeroIffExists_15] at differentiableOnBall_4
    have hJdImpl := (differentiableOnBall_4 hnd).2.2.2.2
    simp only [hAddEqBy_42, ↓reduceIte] at hJdImpl
    have h2InProof_3 : S.w d 2 = S.finsuppStrictBound 2 := by
      have hNeZeroIffExists_4 : S.w d 2 ≠ 0 := by
        rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
        exact two_ne_zero
      refine aEqB_16 hNeZeroIffExists_4 hRootNeValuation (S.size d 2) ?_
      rw [S.hPrimrecSuccEqZero, ← map_ofNat (algebraMap K F) 2]
      exact S.const d 2
    rw [map_mul, map_mul, mul_pow, mul_pow, hJdImpl, hJ0Impl, h2InProof_3]
    exact (mul_assoc _ _ _).symm

theorem primrecSuccIdentity_152 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof p K F D) (g h : F) (hle : ∀ d, primrecSucc (S.w d h) ≤ 2 * primrecSucc (S.w d g)) :
    ∀ d, primrecSucc (S.w d h) = 2 * primrecSucc (S.w d g) := by
  intro d
  classical
  set T : Finset S.Dir := ((S.fin g).union (S.fin h)).toFinset with hT
  have hg : ∑ᶠ e, primrecSucc (S.w e g) = ∑ e ∈ T, primrecSucc (S.w e g) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inl he
  have hh : ∑ᶠ e, primrecSucc (S.w e h) = ∑ e ∈ T, primrecSucc (S.w e h) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inr he
  have hs : ∑ e ∈ T, (2 * primrecSucc (S.w e g) - primrecSucc (S.w e h)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hg, ← hh, S.sum g, S.sum h]
    simp
  have hnn : ∀ e, 0 ≤ 2 * primrecSucc (S.w e g) - primrecSucc (S.w e h) := fun e => by linarith [hle e]
  by_contra hNeInProof
  have hmem : d ∈ T := by
    simp only [hT, Set.Finite.mem_toFinset, Set.mem_union]
    by_contra hc
    apply hNeInProof
    simp only [not_or, Set.mem_ofPred_eq, not_not] at hc
    rw [hc.1, hc.2]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hs d hmem
  omega

theorem powLtC_2 {F : Type} [Field F] (w : Valuation F Γ) {C : Γ} {a b : F}
    (ha : w a ^ 2 < C) (hb : w b ^ 2 < C) : w (a + b) ^ 2 < C := by
  rcases le_total (w a) (w b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le h le_rfl)) 2) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le le_rfl h)) 2) ha

theorem powLtC {F : Type} [Field F] (w : Valuation F Γ) {C : Γ} {a b : F}
    (ha : w a ^ 2 < C) (hb : w b ^ 2 < C) : w (a - b) ^ 2 < C := by
  rw [sub_eq_add_neg]
  exact powLtC_2 w ha (by rwa [Valuation.map_neg])

theorem powStrictBound_154 {F : Type} [Field F] (w : Valuation F Γ) {e : F} {c m Θ : Γ} (hc : c ≠ 0)
    (he : w e ≤ c * m) (hm : m ^ 2 < Θ) : w e ^ 2 < c ^ 2 * Θ := by
  calc w e ^ 2 ≤ (c * m) ^ 2 := pow_le_pow_left₀ zero_le he 2
    _ = c ^ 2 * m ^ 2 := mul_pow _ _ _
    _ < c ^ 2 * Θ := mul_lt_mul_of_pos_left hm (pow_pos (zero_lt_iff.mpr hc) 2)

theorem maxStrictBound_6 {a b Θ : Γ} (ha : a ^ 2 < Θ) (hb : b ^ 2 < Θ) : max a b ^ 2 < Θ := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem valueEqZero_1488 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 := (Valuation.zero_iff w).mp (le_antisymm h1 zero_le)
  linear_combination -h2

theorem addLeMul_43 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : IsHomogeneousSubalgebraCondition 2 w δ) (g : F) : w (δ (-g) + δ g) ≤ w 2 * w g := by
  have h1 := h.add g (-g)
  rw [add_neg_cancel, valueEqZero_1488 h, Valuation.map_neg, max_self, Nat.cast_ofNat] at h1
  have h2 : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
  rwa [h2, Valuation.map_neg]

theorem addIdentity_1256 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g h : F) :
    (δ (g + h) - δ x * D (g + h) / D x) - (δ g - δ x * D g / D x) - (δ h - δ x * D h / D x) =
      δ (g + h) - δ g - δ h := by
  rw [map_add]; ring

theorem addIdentity_874 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g : F) :
    (δ (-g) - δ x * D (-g) / D x) + (δ g - δ x * D g / D x) = δ (-g) + δ g := by
  rw [map_neg]; ring

theorem mulIdentity_1498 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g h : F) :
    (δ (g * h) - δ x * D (g * h) / D x) - g * (δ h - δ x * D h / D x) -
      h * (δ g - δ x * D g / D x) = δ (g * h) - g * δ h - h * δ g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem pointSubmoduleLtMatrix_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hT : MatrixCondition_34 u S Θ) (hM : MatrixAlgCondition u S) :
    S.finsuppStrictBound ((-(u 1 / u 3 * pointSubmodule_2 D S.δ0 u 0)) - (u 1 / u 3) * ((S.δ0 (D ((u 0 + u 1) / u 3) / lam D u) -
      S.δ0 (u 1 / u 3) * D (D ((u 0 + u 1) / u 3) / lam D u) / D (u 1 / u 3)) - (S.δ0 ((u 0 + u 1) /
      u 3) - S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3))) / ((u 1 / u 3) - ((u 0 + u
      1) / u 3))) ^ 4 < matrixInProof_43 D S.finsuppStrictBound S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := algebraMapIdentity_333 hu S hN hZImpl hT hM
  obtain ⟨hb, htA, hβ, -⟩ := powLtLam hu S hN hZImpl hT hM
  have hTop := hT.1
  obtain ⟨-, -, hFrameIdentity_4, -, hTBound_3, hOne, -⟩ := hN
  obtain ⟨-, hlt, argumentInProof_16, -⟩ := hOne
  have hNeInProof := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hPowIdentity_11 : S.finsuppStrictBound (u 3) ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr (hNeInProof 3)
  have hPowIdentity_321 : S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 3) := by
    have h := hx1; rwa [map_div₀, div_eq_one_iff_eq hPowIdentity_11] at h
  have hle : ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have hM1 : S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u := by
    refine le_antisymm (hle 1) (not_lt.mp fun h => ?_)
    have h3 : S.finsuppStrictBound (u 3) < maxCoordinateValuation S.finsuppStrictBound u := by rw [← hPowIdentity_321]; exact h
    have h23 : S.finsuppStrictBound (u 2 + u 3) < maxCoordinateValuation S.finsuppStrictBound u := by
      have e : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
      rw [e, Valuation.map_neg]; exact hlt
    have h0 : S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u := by
      have e : u 0 = (u 0 + u 1) - u 1 := by ring
      rw [e]; exact S.finsuppStrictBound.map_sub_lt hlt h
    have h2 : S.finsuppStrictBound (u 2) < maxCoordinateValuation S.finsuppStrictBound u := by
      have e : u 2 = (u 2 + u 3) - u 3 := by ring
      rw [e]; exact S.finsuppStrictBound.map_sub_lt h23 h3
    have key : ∀ j, S.finsuppStrictBound (u j) < maxCoordinateValuation S.finsuppStrictBound u := by
      intro j; fin_cases j
      exacts [h0, h, h2, h3]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (u i))
    exact (key i).ne hi.symm
  have hLtOfLeOfLtIdentity_10 : S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u := hPowIdentity_321.symm.trans hM1
  have hlt1 : S.finsuppStrictBound (u 0 + u 1) < S.finsuppStrictBound (u 1) := hlt.trans_eq hM1.symm
  have hLtIrreflStrictBound : sumIdentityUnfoldEq S.finsuppStrictBound u = u := by
    have n1 : ¬ S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0) := not_lt.mpr ((hle 0).trans hM1.ge)
    have n2Impl : ¬ S.finsuppStrictBound (u 3) < S.finsuppStrictBound (u 2) := not_lt.mpr ((hle 2).trans hLtOfLeOfLtIdentity_10.ge)
    unfold sumIdentityUnfoldEq; simp only [n1, n2Impl, ↓reduceIte]; rfl
  rw [hLtIrreflStrictBound] at argumentInProof_16
  have hJImpl := (argumentInProof_16 hLtOfLeOfLtIdentity_10).2.2.2.2
  simp only [hlt1, ↓reduceIte] at hJImpl
  rw [hx1, mul_one] at hJImpl
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hb0Impl : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hne0 := hNeInProof 0
  have hne1 := hNeInProof 1
  have hCoeffNeOneNeZero := hNeInProof 3
  have hDx : D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hl : lam D u = 0 := by simp only [lam, subringIdentity, h0, zero_div]
    rw [hl, div_zero, map_zero, zero_pow two_ne_zero] at hJImpl
    exact hFrameIdentity_4 hJImpl.symm
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have hc2Impl : S.finsuppStrictBound 2 ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mpr ofMulPow_2
  have hSmallIdentity_6 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hMulIdentityEqSqrt : u 1 * nonnegativeMaxNonnegative D S.δ0 u / lam D u = -(S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) / 2 := by
    simp only [nonnegativeMaxNonnegative, jjImpl, symbol, lam, subringIdentity]
    field_simp
    ring
  have hMulIdentityEqLog : S.finsuppStrictBound (S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) ^ 2 = S.finsuppStrictBound 2 ^ 2 * Θ := by
    rw [hMulIdentityEqSqrt, map_div₀, Valuation.map_neg, div_pow, div_eq_iff (pow_ne_zero 2 hc2Impl)] at hJImpl
    rw [hJImpl, mul_comm]
  have hAddIdentity_372 : tA D u * ((u 0 + u 1) / u 3 - u 1 / u 3) =
      D ((u 0 + u 1) / u 3) / lam D u - (u 0 + u 1) / u 3 := by
    have hy : u 0 / u 1 * (u 1 / u 3) = (u 0 + u 1) / u 3 - u 1 / u 3 := by
      field_simp; ring
    have hDy := congrArg D hy
    rw [Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul] at hDy
    have hY : D (u 0 / u 1) = (D ((u 0 + u 1) / u 3) - D (u 1 / u 3) -
        u 0 / u 1 * D (u 1 / u 3)) / (u 1 / u 3) := by
      rw [eq_div_iff hx0]; linear_combination hDy
    simp only [tA, lam, subringIdentity]
    rw [hY]
    field_simp
    ring
  have hyc : pointSubmodule_2 D S.δ0 u 0 = S.δ0 (tA D u) - S.δ0 (u 1 / u 3) * D (tA D u) / D (u 1 / u 3) := by
    simp only [pointSubmodule_2, zero_mul, add_zero]
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl]
    field_simp
  rw [hyc]
  have hOneStrictBound_2 : Θ < 1 := hTBound_3
  have hsq1 : ∀ γ : Γ, γ ^ 2 < Θ → γ < 1 := fun γ h =>
    lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [one_pow]; exact h.trans hOneStrictBound_2)
  set x := u 1 / u 3 with hxd
  set b := (u 0 + u 1) / u 3 with hbdImpl
  set t := tA D u with htd
  set β := D b / lam D u with hSqrtBound_3
  obtain ⟨N, hN⟩ : ∃ N : F → F, N = fun h => S.δ0 h - S.δ0 x * D h / D x := ⟨_, rfl⟩
  have matrixInProof_52 : ∀ h, S.δ0 h - S.δ0 x * D h / D x = N h := fun h => by rw [hN]
  rw [matrixInProof_52 t, matrixInProof_52 β, matrixInProof_52 b]
  rw [matrixInProof_52 b] at hMulIdentityEqLog
  have hb1 : S.finsuppStrictBound b < 1 := hsq1 _ hb
  have hSubEqMapSubEqOfLtLeft_2 : S.finsuppStrictBound (x - b) = 1 := by rw [S.finsuppStrictBound.map_sub_eq_of_lt_left (hb1.trans_eq hx1.symm), hx1]
  have hSubEqMapSubSwap_2 : S.finsuppStrictBound (b - x) = 1 := by rw [S.finsuppStrictBound.map_sub_swap, hSubEqMapSubEqOfLtLeft_2]
  have hTranscendentalDistinct_3 : x - b ≠ 0 := (S.finsuppStrictBound.ne_zero_iff).mp (by rw [hSubEqMapSubEqOfLtLeft_2]; exact one_ne_zero)
  have hMaxEqMaxLe_7 : S.finsuppStrictBound (-x) = 1 := by rw [Valuation.map_neg, hx1]
  have isIntegralInProof_183 : N x = 0 := by rw [hN]; simp only; rw [mul_div_assoc, div_self hDx, mul_one, sub_self]
  have haddImpl : ∀ g h, S.finsuppStrictBound (S.δ0 (g + h) - S.δ0 g - S.δ0 h) ≤ S.finsuppStrictBound 2 * max (S.finsuppStrictBound g) (S.finsuppStrictBound h) :=
    fun g h => by have := S.subgroupEquivIdentity.add g h; rwa [Nat.cast_ofNat] at this
  have hmul : ∀ g h, S.finsuppStrictBound (S.δ0 (g * h) - g * S.δ0 h - h * S.δ0 g) ≤
      S.finsuppStrictBound 2 * (S.finsuppStrictBound g * S.finsuppStrictBound h) :=
    fun g h => by have := S.subgroupEquivIdentity.mul g h; rwa [Nat.cast_ofNat] at this
  have hneg := addLeMul_43 S.subgroupEquivIdentity
  have E1Impl : S.finsuppStrictBound (N (t * (b - x)) - t * N (b - x) - (b - x) * N t) ^ 2 < S.finsuppStrictBound 2 ^ 2 * Θ := by
    have e : N (t * (b - x)) - t * N (b - x) - (b - x) * N t =
        S.δ0 (t * (b - x)) - t * S.δ0 (b - x) - (b - x) * S.δ0 t := by
      rw [hN]; exact mulIdentity_1498 D S.δ0 x t (b - x)
    rw [e]
    refine powStrictBound_154 S.finsuppStrictBound hc2Impl ?_ htA
    have := hmul t (b - x); rwa [hSubEqMapSubSwap_2, mul_one] at this
  have E2 : S.finsuppStrictBound (N (β + -b) - N β - N (-b)) ^ 2 < S.finsuppStrictBound 2 ^ 2 * Θ := by
    have e : N (β + -b) - N β - N (-b) = S.δ0 (β + -b) - S.δ0 β - S.δ0 (-b) := by
      rw [hN]; exact addIdentity_1256 D S.δ0 x β (-b)
    rw [e]
    refine powStrictBound_154 S.finsuppStrictBound hc2Impl (haddImpl β (-b)) (maxStrictBound_6 hβ ?_)
    rwa [Valuation.map_neg]
  have E3 : S.finsuppStrictBound (N (-b) + N b) ^ 2 < S.finsuppStrictBound 2 ^ 2 * Θ := by
    have e : N (-b) + N b = S.δ0 (-b) + S.δ0 b := by
      rw [hN]; exact addIdentity_874 D S.δ0 x b
    rw [e]
    exact powStrictBound_154 S.finsuppStrictBound hc2Impl (hneg b) hb
  have SubPairwiseCondition : S.finsuppStrictBound (t * (N (b + -x) - N b - N (-x))) ^ 2 < S.finsuppStrictBound 2 ^ 2 * Θ := by
    have e : N (b + -x) - N b - N (-x) = S.δ0 (b + -x) - S.δ0 b - S.δ0 (-x) := by
      rw [hN]; exact addIdentity_1256 D S.δ0 x b (-x)
    rw [e]
    refine powStrictBound_154 S.finsuppStrictBound hc2Impl ?_ htA
    have h1 := haddImpl b (-x)
    rw [hMaxEqMaxLe_7, max_eq_right hb1.le, mul_one] at h1
    rw [map_mul, mul_comm (S.finsuppStrictBound 2)]
    exact mul_le_mul' le_rfl h1
  have FullCondition : S.finsuppStrictBound (t * (N (-x) + N x)) ^ 2 < S.finsuppStrictBound 2 ^ 2 * Θ := by
    have e : N (-x) + N x = S.δ0 (-x) + S.δ0 x := by
      rw [hN]; exact addIdentity_874 D S.δ0 x x
    rw [e]
    refine powStrictBound_154 S.finsuppStrictBound hc2Impl ?_ htA
    have h1 := hneg x
    rw [hx1, mul_one] at h1
    rw [map_mul, mul_comm (S.finsuppStrictBound 2)]
    exact mul_le_mul' le_rfl h1
  have E6 : S.finsuppStrictBound (t * N b) ^ 2 < S.finsuppStrictBound 2 ^ 2 * Θ := by
    rw [map_mul, mul_pow, hMulIdentityEqLog]
    refine mul_lt_of_lt_one_left ?_ (htA.trans hOneStrictBound_2)
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 hc2Impl) hFrameIdentity_4)
  have h1 : N (t * (b - x)) = N (β + -b) := by rw [hAddIdentity_372, sub_eq_add_neg]
  have h2 : N (b - x) = N (b + -x) := by rw [sub_eq_add_neg]
  have hMulIdentity_486 : (b - x) * N t - (N β - N b) =
      (N (β + -b) - N β - N (-b)) + (N (-b) + N b) - t * N b - t * (N (-x) + N x) -
        t * (N (b + -x) - N b - N (-x)) - (N (t * (b - x)) - t * N (b - x) - (b - x) * N t) := by
    linear_combination h1 - t * h2 + t * isIntegralInProof_183
  have hR : S.finsuppStrictBound ((b - x) * N t - (N β - N b)) ^ 2 < S.finsuppStrictBound 2 ^ 2 * Θ := by
    rw [hMulIdentity_486]
    exact powLtC _ (powLtC _ (powLtC _ (powLtC _
      (powLtC_2 _ E2 E3) E6) FullCondition) SubPairwiseCondition) E1Impl
  have hgoal : -(x * N t) - x * (N β - N b) / (x - b) =
      x / (x - b) * ((b - x) * N t - (N β - N b)) := by
    field_simp; ring
  rw [hgoal, map_mul, map_div₀, hx1, hSubEqMapSubEqOfLtLeft_2, div_one, one_mul]
  calc S.finsuppStrictBound ((b - x) * N t - (N β - N b)) ^ 4
        = (S.finsuppStrictBound ((b - x) * N t - (N β - N b)) ^ 2) ^ 2 := by rw [← pow_mul]
    _ < (S.finsuppStrictBound 2 ^ 2 * Θ) ^ 2 := pow_lt_pow_left₀ hR zero_le two_ne_zero
    _ = S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 := by rw [mul_pow, ← pow_mul]
    _ ≤ matrixInProof_43 D S.finsuppStrictBound S.δ0 u := hTop

theorem powLtT_3 {F : Type} [Field F] (w : Valuation F Γ) {a c : F} {T : Γ}
    (ha : w a ^ 2 < T) (hc : w c ^ 2 < T) : w (a + c) ^ 2 < T := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add a c) 2) ?_
  rcases max_choice (w a) (w c) with h | h <;> rw [h] <;> assumption

theorem powStrictBound_86 {F : Type} [Field F] (w : Valuation F Γ) {a : F} {e s Θ : Γ}
    (he : e ≠ 0) (ha : w a ≤ e * s) (hs : s ^ 2 < Θ) : w a ^ 2 < e ^ 2 * Θ := by
  calc w a ^ 2 ≤ (e * s) ^ 2 := pow_le_pow_left₀ zero_le ha 2
    _ = e ^ 2 * s ^ 2 := mul_pow e s 2
    _ < e ^ 2 * Θ := mul_lt_mul_of_pos_left hs (zero_lt_iff.mpr (pow_ne_zero 2 he))

theorem eBound_14 {F : Type} [Field F] (w : Valuation F Γ) {A B C : F} {e : Γ}
    (h : w (A - B - C) ≤ e) (hA : w A ≤ e) (hB : w B ≤ e) : w C ≤ e := by
  have : C = A - B - (A - B - C) := by ring
  rw [this]
  exact w.map_sub_le (w.map_sub_le hA hB) h

theorem valueEqZero_1406 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)

theorem oneMulValuationLe {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [one_mul]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  simpa using h

theorem mulBoundInProof_488 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hap : IsHomogeneousSubalgebraCondition 2 w δ) (x : F) (N : F → F)
    (hN : ∀ a, N a = δ a - δ x * D a / D x) (a c : F) :
    w (N (a * c) - a * N c - c * N a) ≤ w 2 * (w a * w c) := by
  have e : N (a * c) - a * N c - c * N a = δ (a * c) - a * δ c - c * δ a := by
    simp only [hN, Derivation.leibniz, smul_eq_mul]; ring
  rw [e]
  simpa using hap.mul a c

theorem addLeMax_58 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hap : IsHomogeneousSubalgebraCondition 2 w δ) (x : F) (N : F → F)
    (hN : ∀ a, N a = δ a - δ x * D a / D x) (a c : F) :
    w (N (a + c) - N a - N c) ≤ w 2 * max (w a) (w c) := by
  have e : N (a + c) - N a - N c = δ (a + c) - δ a - δ c := by
    simp only [hN, map_add]; ring
  rw [e]
  simpa using hap.add a c

theorem subringIdentityIdentity_36 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b : F) (hx : x ≠ 0) (hDx : D x ≠ 0) (hb : 1 + b ≠ 0) :
    subringIdentity D (-(1 + b)) / subringIdentity D x⁻¹ = -(D b / subringIdentity D x) / (1 + b) := by
  have hb' : -(1 + b) ≠ 0 := neg_ne_zero.mpr hb
  simp only [subringIdentity, map_neg, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
    smul_eq_mul]
  field_simp

theorem subringIdentityIdentity_83 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x t j : F) (hx : x ≠ 0) (hDx : D x ≠ 0) :
    δ t - δ x⁻¹ / x⁻¹ * D t / subringIdentity D x⁻¹ + 0 * t * 2 * j =
      (δ t - δ x * D t / D x) + (δ x / x + x * δ x⁻¹) * (D t / subringIdentity D x) := by
  simp only [subringIdentity, Derivation.leibniz_inv, smul_eq_mul, zero_mul, add_zero]
  field_simp
  ring

theorem powIdentity_698 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (β h l : F) (hh : h ≠ 0) (hl : l ≠ 0) (hD : D h = β * l) :
    D (-β / h) / l = -(D β / l) / h + β ^ 2 / h ^ 2 := by
  rw [Derivation.leibniz_div, map_neg, hD]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem powLtT_5 {F : Type} [Field F] (w : Valuation F Γ) {T : Γ}
    (oneLtValuation nb univIdentityBound closedBallMembership n1 hDetFinThree_2 tB h E dt : F) (hh : h ≠ 0) (hw : w h = 1)
    (h1 : w (univIdentityBound - tB * closedBallMembership - h * oneLtValuation) ^ 2 < T) (h2 : w (nb + univIdentityBound) ^ 2 < T)
    (h3 : w (tB * (closedBallMembership - n1 - hDetFinThree_2)) ^ 2 < T) (h4 : w (tB * n1) ^ 2 < T)
    (h5 : w (tB * hDetFinThree_2) ^ 2 < T) (h6Impl : w (E * dt) ^ 2 < T) :
    w (oneLtValuation + E * dt + nb / h) ^ 2 < T := by
  have e : oneLtValuation + E * dt + nb / h = -(univIdentityBound - tB * closedBallMembership - h * oneLtValuation) / h + (nb + univIdentityBound) / h +
      -(tB * (closedBallMembership - n1 - hDetFinThree_2)) / h + -(tB * n1) / h + -(tB * hDetFinThree_2) / h + E * dt := by
    field_simp
    ring
  have hd : ∀ a : F, w (-a / h) = w a := fun a => by
    rw [Valuation.map_div, Valuation.map_neg, hw, div_one]
  have hd' : ∀ a : F, w (a / h) = w a := fun a => by
    rw [Valuation.map_div, hw, div_one]
  rw [e]
  refine powLtT_3 w (powLtT_3 w (powLtT_3 w
    (powLtT_3 w (powLtT_3 w ?_ ?_) ?_) ?_) ?_) h6Impl
  · rwa [hd]
  · rwa [hd']
  · rwa [hd]
  · rwa [hd]
  · rwa [hd]

theorem pointSubmoduleLtMatrix_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hT : MatrixCondition_34 u S Θ) (hM : MatrixAlgCondition u S) :
    S.finsuppStrictBound ((pointSubmodule_2 D S.δ0 (existsFrameFlat u) 0) + (S.δ0 (D ((u 0 + u 1) / u 3) / lam D u) - S.δ0 (u 1 / u 3) * D
      (D ((u 0 + u 1) / u 3) / lam D u) / D (u 1 / u 3)) / (1 + ((u 0 + u 1) / u 3))) ^ 4 < matrixInProof_43 D
      S.finsuppStrictBound S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := algebraMapIdentity_333 hu S hN hZImpl hT hM
  obtain ⟨hb2, -, hBBound_7, hNeZeroIffExists_16⟩ := powLtLam hu S hN hZImpl hT hM
  have hyyImpl := hT.1
  obtain ⟨hL0Impl, -, hFrameIdentity_4, -, hTBound_3, hOne, -⟩ := hN
  have ap := S.subgroupEquivIdentity
  have hsmImpl : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hValuationDistinct_13 : S.finsuppStrictBound 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have hOneStrictBound_2 : Θ ≤ 1 := hTBound_3.le
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hPowIdentity_11 : S.finsuppStrictBound (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr h3
  have hw1 : S.finsuppStrictBound (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hb1 : S.finsuppStrictBound ((u 0 + u 1) / u 3) < 1 := by
    by_contra hc
    push Not at hc
    exact absurd (lt_of_lt_of_le hb2 hOneStrictBound_2) (not_lt.mpr (one_le_pow₀ hc))
  have hMapDivIdentity_7 : S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 3) := by
    have e := hx1
    rw [Valuation.map_div, div_eq_one_iff_eq hPowIdentity_11] at e
    exact e
  have hAddEqBy_146 : S.finsuppStrictBound (u 0 + u 1) < S.finsuppStrictBound (u 3) := by
    have e : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := (div_mul_cancel₀ _ h3).symm
    rw [e, Valuation.map_mul]
    calc _ < 1 * S.finsuppStrictBound (u 3) := mul_lt_mul_of_pos_right hb1 (zero_lt_iff.mpr hPowIdentity_11)
      _ = _ := one_mul _
  have hw0 : S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) := by
    have e : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hMapDivIdentity_7]; exact hAddEqBy_146),
      Valuation.map_neg]
  have hw2Impl : S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) := by
    have e : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact hAddEqBy_146), Valuation.map_neg]
  have hnA : maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (hw0.trans hMapDivIdentity_7).le
      · exact hMapDivIdentity_7.le
      · exact hw2Impl.le
      · exact le_rfl
    · exact Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ 3)
  have hLtIrreflStrictBound : sumIdentityUnfoldEq S.finsuppStrictBound u = u := by
    have c1 : ¬ S.finsuppStrictBound (u 1) < S.finsuppStrictBound (u 0) := by rw [hw0]; exact lt_irrefl _
    have c2 : ¬ S.finsuppStrictBound (u 3) < S.finsuppStrictBound (u 2) := by rw [hw2Impl]; exact lt_irrefl _
    simp only [sumIdentityUnfoldEq, if_neg c1, if_neg c2, Equiv.Perm.coe_one, Function.comp_id]
  obtain ⟨hL, -, argumentInProof_16, -⟩ := hOne
  rw [hLtIrreflStrictBound] at hL argumentInProof_16
  have hlam : lam D u ≠ 0 := fun h => hL0Impl (by rw [← hL, h, map_zero])
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have hDx : D (u 1 / u 3) ≠ 0 := fun h => hlam (by simp only [lam, subringIdentity, h, zero_div])
  have h4 := (argumentInProof_16 (by rw [hnA])).2.2.2.1
  have hValuationIdentity_61 : S.finsuppStrictBound (u 0 / u 1) = 1 := by rw [Valuation.map_div, hw0, div_self hw1]
  rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hValuationIdentity_61, one_pow, one_mul,
    max_eq_right (pow_le_one₀ zero_le hsmImpl.le)] at h4
  have hMvPolynomialLeMax : S.finsuppStrictBound (mvPolynomialInProof_56 D S.δ0 u) ≤ 1 := by
    by_contra hc
    push Not at hc
    exact absurd h4 (not_le.mpr (one_lt_pow₀ hc (by norm_num)))
  obtain ⟨N, hN⟩ : ∃ N : F → F, ∀ a, N a = S.δ0 a - S.δ0 (u 1 / u 3) * D a / D (u 1 / u 3) :=
    ⟨_, fun a => rfl⟩
  have memComplSingletonIff : (2 : F) ≠ 0 := fun h => hValuationDistinct_13 (by rw [h, map_zero])
  have hg0 : u 0 / u 1 ≠ 0 := div_ne_zero h0 h1
  have hUnivGtGood_2 : N (u 0 / u 1) = 2 * (u 0 / u 1) * mvPolynomialInProof_56 D S.δ0 u := by
    rw [hN]
    simp only [mvPolynomialInProof_56, jjImpl, symbol, lam, subringIdentity]
    field_simp
  have hByIdentity_504 : S.finsuppStrictBound (N (u 0 / u 1)) ≤ S.finsuppStrictBound 2 := by
    rw [hUnivGtGood_2, Valuation.map_mul, Valuation.map_mul, hValuationIdentity_61, mul_one]
    exact mul_le_of_le_one_right' hMvPolynomialLeMax
  have hN1 : N 1 = S.δ0 1 := by rw [hN, Derivation.map_one_eq_zero]; simp
  have hNeZeroIffExists_6 : S.finsuppStrictBound (N 1) ≤ S.finsuppStrictBound 2 := hN1 ▸ oneMulValuationLe ap
  have inlInr : N 0 = 0 := by rw [hN, valueEqZero_1406 ap, map_zero]; simp
  have isIntegralInProof_183 : N (u 1 / u 3) = 0 := by rw [hN, mul_div_assoc, div_self hDx, mul_one, sub_self]
  have hX : u 1 / u 3 * (u 3 / u 1) = 1 := by field_simp
  have hValuationIdentity_7 : S.finsuppStrictBound (u 3 / u 1) = 1 := by rw [Valuation.map_div, hMapDivIdentity_7, div_self hPowIdentity_11]
  have hByIdentity_406 : S.finsuppStrictBound (N (u 3 / u 1)) ≤ S.finsuppStrictBound 2 := by
    have hm := mulBoundInProof_488 D ap (u 1 / u 3) N hN (u 1 / u 3) (u 3 / u 1)
    rw [hX, isIntegralInProof_183, mul_zero, sub_zero, hx1, hValuationIdentity_7, mul_one, mul_one] at hm
    have e : u 1 / u 3 * N (u 3 / u 1) = N 1 - (N 1 - u 1 / u 3 * N (u 3 / u 1)) := by ring
    have := S.finsuppStrictBound.map_sub_le hNeZeroIffExists_6 hm
    rw [← e, Valuation.map_mul, hx1, one_mul] at this
    exact this
  have hI0 : u 0 / u 1 + 1 = (u 0 + u 1) / u 3 * (u 3 / u 1) := by field_simp
  have hAddEqBy_97 : S.finsuppStrictBound (N ((u 0 + u 1) / u 3 * (u 3 / u 1))) ≤ S.finsuppStrictBound 2 := by
    have ha := addLeMax_58 D ap (u 1 / u 3) N hN (u 0 / u 1) 1
    rw [hValuationIdentity_61, map_one, max_self, mul_one, hI0] at ha
    have e : N ((u 0 + u 1) / u 3 * (u 3 / u 1)) = (N ((u 0 + u 1) / u 3 * (u 3 / u 1)) -
        N (u 0 / u 1) - N 1) + N (u 0 / u 1) + N 1 := by ring
    rw [e]
    exact S.finsuppStrictBound.map_add_le (S.finsuppStrictBound.map_add_le ha hByIdentity_504) hNeZeroIffExists_6
  have hAddEqBy_191 : S.finsuppStrictBound (N ((u 0 + u 1) / u 3)) ≤ S.finsuppStrictBound 2 := by
    have hm := mulBoundInProof_488 D ap (u 1 / u 3) N hN ((u 0 + u 1) / u 3) (u 3 / u 1)
    rw [hValuationIdentity_7, mul_one] at hm
    have hB : S.finsuppStrictBound ((u 0 + u 1) / u 3 * N (u 3 / u 1)) ≤ S.finsuppStrictBound 2 := by
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' hb1.le).trans hByIdentity_406
    have := eBound_14 S.finsuppStrictBound (hm.trans (mul_le_of_le_one_right' hb1.le)) hAddEqBy_97 hB
    rwa [Valuation.map_mul, hValuationIdentity_7, one_mul] at this
  have hAlgebraMapIdentity_42 : u 3 / u 1 = (u 1 / u 3)⁻¹ := (inv_div _ _).symm
  have derivationInProof_133 : S.finsuppStrictBound (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have hb0Impl : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at derivationInProof_133
    exact zero_ne_one derivationInProof_133
  have hLeAntisymmIdentity_4 : u 2 / u 3 = -(1 + (u 0 + u 1) / u 3) := by
    rw [show u 2 = -(u 0 + u 1 + u 3) by linear_combination hsum]
    field_simp
    ring
  have htBImpl : tA D (existsFrameFlat u) = -(D ((u 0 + u 1) / u 3) / lam D u) / (1 + (u 0 + u 1) / u 3) := by
    have := subringIdentityIdentity_36 D (u 1 / u 3) ((u 0 + u 1) / u 3) hx0 hDx hb0Impl
    rw [← hLeAntisymmIdentity_4, ← hAlgebraMapIdentity_42] at this
    exact this
  have hg : pointSubmodule_2 D S.δ0 (existsFrameFlat u) 0 = N (tA D (existsFrameFlat u)) +
      (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) *
        (D (tA D (existsFrameFlat u)) / lam D u) := by
    have := subringIdentityIdentity_83 D S.δ0 (u 1 / u 3) (tA D (existsFrameFlat u)) (mvPolynomialInProof_56 D S.δ0 (existsFrameFlat u)) hx0 hDx
    rw [← hAlgebraMapIdentity_42, ← hN] at this
    exact this
  have hE : S.finsuppStrictBound (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) ≤ S.finsuppStrictBound 2 := by
    have hm := ap.mul (u 1 / u 3) (u 3 / u 1)
    rw [hX, hx1, hValuationIdentity_7, mul_one, mul_one] at hm
    have e : S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1) = S.δ0 1 -
        (S.δ0 1 - u 1 / u 3 * S.δ0 (u 3 / u 1) - u 3 / u 1 * S.δ0 (u 1 / u 3)) := by
      rw [hAlgebraMapIdentity_42]
      field_simp
      ring
    rw [e]
    exact S.finsuppStrictBound.map_sub_le (oneMulValuationLe ap) (by simpa using hm)
  rw [← hN, hg, htBImpl]
  set b := (u 0 + u 1) / u 3 with hbdImpl
  set β := D b / lam D u with hSqrtBound_3
  set h := 1 + b with hNatDegreeEqPolynomial
  have hValuationIdentity_13 : S.finsuppStrictBound (-β / h) = S.finsuppStrictBound β := by rw [Valuation.map_div, Valuation.map_neg, derivationInProof_133, div_one]
  have hMulEqDivMulCancel_4 : -β / h * h = -β := div_mul_cancel₀ _ hb0Impl
  have hdt := powIdentity_698 D β h (lam D u) hb0Impl hlam
    (by rw [hNatDegreeEqPolynomial, map_add, Derivation.map_one_eq_zero, zero_add, hSqrtBound_3, div_mul_cancel₀ _ hlam])
  have hAddBound_15 : S.finsuppStrictBound β ^ 2 ≤ 1 := hBBound_7.le.trans hOneStrictBound_2
  have hLamEqBy_33 : S.finsuppStrictBound (D (-β / h) / lam D u) ^ 2 < Θ := by
    rw [hdt]
    refine powLtT_3 S.finsuppStrictBound ?_ ?_
    · rwa [Valuation.map_div, Valuation.map_neg, derivationInProof_133, div_one]
    · rw [Valuation.map_div, Valuation.map_pow, Valuation.map_pow, derivationInProof_133, one_pow, div_one]
      exact lt_of_le_of_lt (by rw [sq (S.finsuppStrictBound β ^ 2)]; exact mul_le_of_le_one_right' hAddBound_15) hBBound_7
  have k1Impl : S.finsuppStrictBound (N (-β) - -β / h * N h - h * N (-β / h)) ^ 2 < S.finsuppStrictBound 2 ^ 2 * Θ := by
    have hm := mulBoundInProof_488 D ap (u 1 / u 3) N hN (-β / h) h
    rw [hMulEqDivMulCancel_4, hValuationIdentity_13, derivationInProof_133, mul_one] at hm
    exact powStrictBound_86 S.finsuppStrictBound hValuationDistinct_13 hm hBBound_7
  have k2Impl : S.finsuppStrictBound (N β + N (-β)) ^ 2 < S.finsuppStrictBound 2 ^ 2 * Θ := by
    have ha := addLeMax_58 D ap (u 1 / u 3) N hN β (-β)
    rw [add_neg_cancel, inlInr, Valuation.map_neg, max_self] at ha
    have e : N β + N (-β) = -(0 - N β - N (-β)) := by ring
    rw [e, Valuation.map_neg]
    exact powStrictBound_86 S.finsuppStrictBound hValuationDistinct_13 ha hBBound_7
  have k3 : S.finsuppStrictBound (-β / h * (N h - N 1 - N b)) ^ 2 < S.finsuppStrictBound 2 ^ 2 * Θ := by
    have ha := addLeMax_58 D ap (u 1 / u 3) N hN 1 b
    rw [map_one, max_eq_left hb1.le, mul_one] at ha
    refine powStrictBound_86 S.finsuppStrictBound hValuationDistinct_13 ?_ hBBound_7
    rw [Valuation.map_mul, hValuationIdentity_13, mul_comm]
    exact mul_le_mul_of_nonneg_right ha zero_le
  have k4 : S.finsuppStrictBound (-β / h * N 1) ^ 2 < S.finsuppStrictBound 2 ^ 2 * Θ := by
    refine powStrictBound_86 S.finsuppStrictBound hValuationDistinct_13 ?_ hBBound_7
    rw [Valuation.map_mul, hValuationIdentity_13, mul_comm]
    exact mul_le_mul_of_nonneg_right hNeZeroIffExists_6 zero_le
  have k5 : S.finsuppStrictBound (-β / h * N b) ^ 2 < S.finsuppStrictBound 2 ^ 2 * Θ := by
    refine powStrictBound_86 S.finsuppStrictBound hValuationDistinct_13 ?_ hBBound_7
    rw [Valuation.map_mul, hValuationIdentity_13, mul_comm]
    exact mul_le_mul_of_nonneg_right hAddEqBy_191 zero_le
  have k6 : S.finsuppStrictBound ((S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) *
      (D (-β / h) / lam D u)) ^ 2 < S.finsuppStrictBound 2 ^ 2 * Θ := by
    refine powStrictBound_86 S.finsuppStrictBound hValuationDistinct_13 ?_ hLamEqBy_33
    rw [Valuation.map_mul]
    exact mul_le_mul_of_nonneg_right hE zero_le
  have key := powLtT_5 S.finsuppStrictBound (N (-β / h)) (N β) (N (-β)) (N h) (N 1) (N b) (-β / h) h
    (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) (D (-β / h) / lam D u)
    hb0Impl derivationInProof_133 k1Impl k2Impl k3 k4 k5 k6
  refine lt_of_lt_of_le ?_ hyyImpl
  have e4 : ∀ a : Γ, a ^ 4 = (a ^ 2) ^ 2 := fun a => by rw [← pow_mul]
  rw [e4, e4, ← mul_pow]
  exact pow_lt_pow_left₀ key zero_le two_ne_zero

theorem wittVectorEqMul {F : Type} [Field F] (u0 u1 wittVector hMonomialIdentityIdentity hSubfield_6 rangeNatDegree_2 IsIntegralIsIntegralAlgebraMap : F) (h1 : u1 ≠ 0)
    (h3 : wittVector ≠ 0) (hs : u0 + u1 ≠ 0) (hD : rangeNatDegree_2 ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * (u1 * ((u0 + u1) * ((hMonomialIdentityIdentity * IsIntegralIsIntegralAlgebraMap - hSubfield_6 * rangeNatDegree_2) / (u1 / wittVector * ((u0 + u1) / wittVector)) / 2) / (u1 * wittVector))
      / (rangeNatDegree_2 / (u1 / wittVector))) = -(hSubfield_6 - hMonomialIdentityIdentity * IsIntegralIsIntegralAlgebraMap / rangeNatDegree_2) := by
  field_simp
  ring

theorem powLeY {F : Type} [Field F] (w : Valuation F Γ) (a c : F) (Y : Γ)
    (ha : w a ^ 4 ≤ Y) (hc : w c ^ 4 ≤ Y) : w (a + c) ^ 4 ≤ Y := by
  rcases le_total (w a) (w c) with h | h
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4).trans hc
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4).trans ha

theorem powLtY_3 {F : Type} [Field F] (w : Valuation F Γ) (a c : F) (Y : Γ)
    (ha : w a ^ 4 < Y) (hc : w c ^ 4 < Y) : w (a + c) ^ 4 < Y := by
  rcases le_total (w a) (w c) with h | h
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4) hc
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4) ha

theorem powLtY_2 {F : Type} [Field F] (w : Valuation F Γ) (x b mulIdentity finitePlace_21 f g J : F) (Y : Γ)
    (hY : Y ≠ 0) (hx : w x = 1) (hb : w b < 1) (hJImpl : J = -mulIdentity) (hf : w f ^ 4 ≤ Y)
    (hJY : w J ^ 4 ≤ Y) (hG : w (f - x * (finitePlace_21 - mulIdentity) / (x - b)) ^ 4 < Y)
    (hH : w (g + finitePlace_21 / (1 + b)) ^ 4 < Y) : w (f + g - J) ^ 4 < Y := by
  have hxb : w (x - b) = 1 := by rw [w.map_sub_eq_of_lt_left (by rw [hx]; exact hb), hx]
  have h1b : w (1 + b) = 1 := by
    rw [w.map_add_eq_of_lt_left (by rw [w.map_one]; exact hb), w.map_one]
  have hTranscendentalDistinct_3 : x - b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at hxb
    exact zero_ne_one hxb
  have hAddNeDivNeZero : 1 + b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at h1b
    exact zero_ne_one h1b
  have hE : w (finitePlace_21 - mulIdentity) = w (x * (finitePlace_21 - mulIdentity) / (x - b)) := by
    rw [map_div₀, map_mul, hx, hxb, one_mul, div_one]
  have hMap_7 : w (finitePlace_21 - mulIdentity) ^ 4 ≤ Y := by
    rw [hE]
    have : x * (finitePlace_21 - mulIdentity) / (x - b) = f + -(f - x * (finitePlace_21 - mulIdentity) / (x - b)) := by ring
    rw [this]
    exact powLeY w _ _ Y hf (by rw [w.map_neg]; exact hG.le)
  have hMulIdentityEqSqrt : w mulIdentity ^ 4 ≤ Y := by
    rw [hJImpl, w.map_neg] at hJY
    exact hJY
  have hMulMemO : w finitePlace_21 ^ 4 ≤ Y := by
    have : finitePlace_21 = (finitePlace_21 - mulIdentity) + mulIdentity := by ring
    rw [this]
    exact powLeY w _ _ Y hMap_7 hMulIdentityEqSqrt
  have realInProof_35 : w b ^ 4 < 1 := pow_lt_one₀ zero_le hb (by norm_num)
  have hPowEqPowPos : 0 < Y := zero_lt_iff.mpr hY
  have finsuppSingle_53 : ∀ m : F, w m ^ 4 ≤ Y → (w b * w m) ^ 4 < Y := fun m hm => by
    rw [mul_pow]
    calc w b ^ 4 * w m ^ 4 ≤ w b ^ 4 * Y := mul_le_mul_right hm _
      _ < Y := mul_lt_of_lt_one_left hPowEqPowPos realInProof_35
  have hR : w (b * (finitePlace_21 - mulIdentity) / (x - b) + finitePlace_21 * b / (1 + b)) ^ 4 < Y := by
    apply powLtY_3
    · rw [map_div₀, map_mul, hxb, div_one]
      exact finsuppSingle_53 _ hMap_7
    · rw [map_div₀, map_mul, h1b, div_one, mul_comm]
      exact finsuppSingle_53 _ hMulMemO
  have key : f + g - J = (f - x * (finitePlace_21 - mulIdentity) / (x - b)) + (g + finitePlace_21 / (1 + b)) +
      (b * (finitePlace_21 - mulIdentity) / (x - b) + finitePlace_21 * b / (1 + b)) := by
    rw [hJImpl]
    field_simp
    ring
  rw [key]
  exact powLtY_3 w _ _ Y (powLtY_3 w _ _ Y hG hH) hR

theorem pointSubmoduleLtMatrix_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : Arithmetic.LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) {L Θ : Γ}
    (hN : PrimrecSuccOneCondition u S L Θ) (hZImpl : DirPrimrecSuccCondition u S Θ) (hT : MatrixCondition_34 u S Θ) (hM : MatrixAlgCondition u S) :
    S.finsuppStrictBound ((-(u 1 / u 3 * pointSubmodule_2 D S.δ0 u 0)) + (pointSubmodule_2 D S.δ0 (existsFrameFlat u) 0) - (2 * (u 1 * nonnegativeMaxNonnegative D S.δ0 u / lam
      D u))) ^ 4 < matrixInProof_43 D S.finsuppStrictBound S.δ0 u := by
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have hs : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  obtain ⟨hx1, -, -⟩ := algebraMapIdentity_333 hu S hN hZImpl hT hM
  have hC := (powLtLam hu S hN hZImpl hT hM).1
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hb1 : S.finsuppStrictBound ((u 0 + u 1) / u 3) < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow_of_one_le' h 2
    exact absurd (lt_of_lt_of_le hC hN.2.2.2.2.1.le) (not_lt.mpr this)
  have hPowIdentity_11 : S.finsuppStrictBound (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hu3
  have h13 : S.finsuppStrictBound (u 1) = S.finsuppStrictBound (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq hPowIdentity_11).mp hx1
  have hlt : S.finsuppStrictBound (u 0 + u 1) < S.finsuppStrictBound (u 3) := by
    have : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := by field_simp
    rw [this, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hPowIdentity_11) hb1
  have h01Impl : S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) := by
    have : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [this, S.finsuppStrictBound.map_add_eq_of_lt_left (by rw [S.finsuppStrictBound.map_neg, h13]; exact hlt), S.finsuppStrictBound.map_neg]
  have h23 : S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) := by
    have he := hu.eq
    rw [Fin.sum_univ_four] at he
    have : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination he
    rw [this, S.finsuppStrictBound.map_add_eq_of_lt_left (by rw [S.finsuppStrictBound.map_neg, S.finsuppStrictBound.map_neg]; exact hlt),
      S.finsuppStrictBound.map_neg]
  have hLtIrreflStrictBound : sumIdentityUnfoldEq S.finsuppStrictBound u = u := by simp [sumIdentityUnfoldEq, h01Impl, h23]
  have hDx : D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hL := (hN.2.2.2.2.2.1).1
    rw [hLtIrreflStrictBound, show lam D u = 0 by simp [lam, subringIdentity, h0], map_zero] at hL
    exact hN.1 hL.symm
  have hJImpl : 2 * (u 1 * nonnegativeMaxNonnegative D S.δ0 u / lam D u) = -(S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) := by
    have ofMulPow_2 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2, Ne, map_eq_zero]
      exact two_ne_zero
    simp only [nonnegativeMaxNonnegative, jjImpl, symbol, lam, subringIdentity]
    exact wittVectorEqMul _ _ _ _ _ _ _ hu1 hu3 hs hDx ofMulPow_2
  have hB := (maxMatrixEqPointSubmodule_2 hu S hN hZImpl hT hM).1
  have hF := (lamIdentity_115 hu S hN hZImpl hT hM).1
  have hf : S.finsuppStrictBound (-(u 1 / u 3 * pointSubmodule_2 D S.δ0 u 0)) ^ 4 ≤ matrixInProof_43 D S.finsuppStrictBound S.δ0 u := by
    rw [← hB]
    unfold matrixInProof_43
    exact le_max_left _ _
  have hyyImpl : matrixInProof_43 D S.finsuppStrictBound S.δ0 u ≠ 0 := by
    have h2 : S.finsuppStrictBound 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos : (0 : Γ) < S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  exact powLtY_2 S.finsuppStrictBound (u 1 / u 3) ((u 0 + u 1) / u 3) _ _ _ _ _ _ hyyImpl hx1 hb1 hJImpl hf hF
    (pointSubmoduleLtMatrix_3 hu S hN hZImpl hT hM) (pointSubmoduleLtMatrix_2 hu S hN hZImpl hT hM)

theorem mulEqPrimrecSucc_3 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (γ * γ') = logLeNatAbs γ + logLeNatAbs γ' ∧ primrecSucc (γ * γ') = primrecSucc γ + primrecSucc γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add]
  simp

theorem primrecSuccIdentity_102 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  refine ⟨?_, ?_⟩ <;> simp [logLeNatAbs, primrecSucc] <;> rfl

theorem powEqPrimrecSucc {γ : Γ} (h : γ ≠ 0) (n : ℕ) :
    logLeNatAbs (γ ^ n) = n * logLeNatAbs γ ∧ primrecSucc (γ ^ n) = n * primrecSucc γ := by
  induction n with
  | zero => simpa using primrecSuccIdentity_102
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := mulEqPrimrecSucc_3 (pow_ne_zero n h) h
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem primrecSuccIff_64 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ logLeNatAbs γ < logLeNatAbs γ' ∨ (logLeNatAbs γ = logLeNatAbs γ' ∧ primrecSucc γ' < primrecSucc γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]

theorem mapZeroZeroLtIffLt_2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g h : F} (hg : g ≠ 0) (hlt : S.finsuppStrictBound h < S.finsuppStrictBound g)
    (d : S.Dir) : S.w d h < S.w d g := by
  by_cases hh : h = 0
  · rw [hh, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hg)
  rw [primrecSuccIff_64 (S.finsuppStrictBound.ne_zero_iff.mpr hh) (S.finsuppStrictBound.ne_zero_iff.mpr hg), S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero] at hlt
  rw [primrecSuccIff_64 ((S.w d).ne_zero_iff.mpr hh) ((S.w d).ne_zero_iff.mpr hg), S.size,
    S.size]
  rcases hlt with hlt | ⟨_, hlt⟩
  · exact Or.inl hlt
  · exact absurd hlt (lt_irrefl 0)

theorem maxIdentity_273 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof p K F D) (x pairIdentity g0Impl J0Impl : F) (fd valuationLtOne : S.Dir → F) (a b : S.Dir → Γ) (a0 b0Impl : Γ)
    (hx1 : S.finsuppStrictBound x = 1) (hxc : ∀ c : K, ¬ S.finsuppStrictBound (x - algebraMap K F c) < 1)
    (ha0 : a0 = S.finsuppStrictBound pairIdentity ^ 4) (hb0Impl : b0Impl = S.finsuppStrictBound g0Impl ^ 4) (hM : max a0 b0Impl ≠ 0)
    (hab : ∀ d, a d * S.w d x ^ 2 * max 1 (S.w d x) ^ 2 = S.w d (fd d) ^ 4 ∧
      b d * max 1 (S.w d x) ^ 2 = S.w d (valuationLtOne d) ^ 4)
    (htop : ∀ d, max (a d) (b d) ≤ max a0 b0Impl)
    (aevalInProof_80 : ∀ d, S.finsuppStrictBound (fd d - pairIdentity) ^ 4 < max a0 b0Impl ∧ S.finsuppStrictBound (valuationLtOne d - g0Impl) ^ 4 < max a0 b0Impl)
    (hR : S.finsuppStrictBound (pairIdentity + g0Impl - J0Impl) ^ 4 < max a0 b0Impl)
    (hJImpl : S.finsuppStrictBound J0Impl ^ 4 < max a0 b0Impl) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 b0Impl) ∨ (1 < S.w d x ∧ b d = max a0 b0Impl) := by
  set M := max a0 b0Impl with hMdefImpl
  have hPowEqZeroLe : ∀ γ γ' : Γ, γ ^ 4 < γ' ^ 4 ↔ γ < γ' := fun γ γ' =>
    pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)
  have hsum : S.finsuppStrictBound (pairIdentity + g0Impl) ^ 4 < M := by
    have hle : S.finsuppStrictBound (pairIdentity + g0Impl) ≤ max (S.finsuppStrictBound (pairIdentity + g0Impl - J0Impl)) (S.finsuppStrictBound J0Impl) := by
      have := S.finsuppStrictBound.map_add (pairIdentity + g0Impl - J0Impl) J0Impl
      rwa [sub_add_cancel] at this
    rcases le_total (S.finsuppStrictBound (pairIdentity + g0Impl - J0Impl)) (S.finsuppStrictBound J0Impl) with h | h
    · rw [max_eq_right h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) hJImpl
    · rw [max_eq_left h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) hR
  have hfg : S.finsuppStrictBound pairIdentity = S.finsuppStrictBound g0Impl := by
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hsum
      have e : M = S.finsuppStrictBound g0Impl ^ 4 := by
        rw [hMdefImpl, ha0, hb0Impl]
        exact max_eq_right (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hsum
      have e : M = S.finsuppStrictBound pairIdentity ^ 4 := by
        rw [hMdefImpl, ha0, hb0Impl]
        exact max_eq_left (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
  have hMf : M = S.finsuppStrictBound pairIdentity ^ 4 := by rw [hMdefImpl, ha0, hb0Impl, hfg, max_self]
  have hMg : M = S.finsuppStrictBound g0Impl ^ 4 := by rw [hMf, hfg]
  have rEqZero : pairIdentity ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMf]
    simp
  have hg0 : g0Impl ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMg]
    simp
  have hxneImpl : x ≠ 0 := by
    rintro rfl
    simp at hx1
  have hSizeIdentity_27 : ∀ d, logLeNatAbs (S.w d x) = 0 := fun d => by rw [S.size, hx1, primrecSuccIdentity_102.1]
  have hfd : ∀ d, S.w d (fd d) = S.w d pairIdentity := fun d => by
    have h0 : S.finsuppStrictBound (fd d - pairIdentity) < S.finsuppStrictBound pairIdentity := (hPowEqZeroLe _ _).mp (by rw [← hMf]; exact (aevalInProof_80 d).1)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (mapZeroZeroLtIffLt_2 S rEqZero h0 d)
    rwa [sub_add_cancel] at this
  have hgf : ∀ d, S.w d g0Impl = S.w d pairIdentity := fun d => by
    have h0 : S.finsuppStrictBound (pairIdentity + g0Impl) < S.finsuppStrictBound pairIdentity := (hPowEqZeroLe _ _).mp (by rw [← hMf]; exact hsum)
    have h1 : S.w d (pairIdentity + g0Impl) < S.w d (-pairIdentity) := by
      rw [Valuation.map_neg]
      exact mapZeroZeroLtIffLt_2 S rEqZero h0 d
    have := Valuation.map_add_eq_of_lt_right (S.w d) h1
    have e : pairIdentity + g0Impl + -pairIdentity = g0Impl := by ring
    rwa [e, Valuation.map_neg] at this
  have hgd : ∀ d, S.w d (valuationLtOne d) = S.w d pairIdentity := fun d => by
    have h0 : S.finsuppStrictBound (valuationLtOne d - g0Impl) < S.finsuppStrictBound g0Impl := (hPowEqZeroLe _ _).mp (by rw [← hMg]; exact (aevalInProof_80 d).2)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (mapZeroZeroLtIffLt_2 S hg0 h0 d)
    rwa [sub_add_cancel, hgf] at this
  have hF : ∀ d, S.w d pairIdentity ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr rEqZero
  have hPairIdentityIdentity_7 : logLeNatAbs M = 4 * logLeNatAbs (S.finsuppStrictBound pairIdentity) ∧ primrecSucc M = 0 := by
    have e := powEqPrimrecSucc (S.finsuppStrictBound.ne_zero_iff.mpr rEqZero) 4
    rw [hMf, e.1, e.2, S.hPrimrecSuccEqZero]
    norm_num
  have key : ∀ d, a d ≠ 0 ∧ logLeNatAbs (a d) = logLeNatAbs M ∧
      (S.w d x ≤ 1 → primrecSucc (a d) + 2 * primrecSucc (S.w d x) = 4 * primrecSucc (S.w d pairIdentity)) ∧
      primrecSucc (S.w d x) ≤ 2 * primrecSucc (S.w d pairIdentity) := by
    intro d
    obtain ⟨ha, hb⟩ := hab d
    rw [hfd] at ha
    rw [hgd] at hb
    have hX := (S.w d).ne_zero_iff.mpr hxneImpl
    have hmxImpl : max 1 (S.w d x) ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have sumBound : a d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← ha, h] at this
      simp at this
    have hbdImpl : b d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← hb, h] at this
      simp at this
    have e1 := mulEqPrimrecSucc_3 (mul_ne_zero sumBound (pow_ne_zero 2 hX)) (pow_ne_zero 2 hmxImpl)
    have e2 := mulEqPrimrecSucc_3 sumBound (pow_ne_zero 2 hX)
    have e3Impl := powEqPrimrecSucc hX 2
    have e4 := powEqPrimrecSucc hmxImpl 2
    have e5 := powEqPrimrecSucc (hF d) 4
    have e6 := mulEqPrimrecSucc_3 hbdImpl (pow_ne_zero 2 hmxImpl)
    have la := congrArg logLeNatAbs ha
    have elimSubmodule := congrArg primrecSucc ha
    have lb := congrArg logLeNatAbs hb
    have rangeLeStar := congrArg primrecSucc hb
    rw [e1.1, e2.1, e3Impl.1, e4.1, e5.1] at la
    rw [e1.2, e2.2, e3Impl.2, e4.2, e5.2] at elimSubmodule
    rw [e6.1, e4.1, e5.1] at lb
    rw [e6.2, e4.2, e5.2] at rangeLeStar
    have hlm : logLeNatAbs (max 1 (S.w d x)) = 0 := by
      rcases le_total 1 (S.w d x) with h | h
      · rw [max_eq_right h, hSizeIdentity_27]
      · rw [max_eq_left h, primrecSuccIdentity_102.1]
    rw [hlm, hSizeIdentity_27, S.size] at la
    rw [hlm, S.size] at lb
    have hla : logLeNatAbs (a d) = logLeNatAbs M := by
      rw [hPairIdentityIdentity_7.1]
      push_cast at la
      linarith
    have hlb : logLeNatAbs (b d) = logLeNatAbs M := by
      rw [hPairIdentityIdentity_7.1]
      push_cast at lb
      linarith
    have hPrimrecSuccEqZero_4 : 0 ≤ primrecSucc (a d) := by
      have := primrecSuccBound sumBound hM hla (le_trans (le_max_left _ _) (htop d))
      rwa [hPairIdentityIdentity_7.2] at this
    have hobImpl : 0 ≤ primrecSucc (b d) := by
      have := primrecSuccBound hbdImpl hM hlb (le_trans (le_max_right _ _) (htop d))
      rwa [hPairIdentityIdentity_7.2] at this
    push_cast at elimSubmodule rangeLeStar
    refine ⟨sumBound, hla, fun h => ?_, ?_⟩
    · rw [max_eq_left h, primrecSuccIdentity_102.2] at elimSubmodule
      linarith
    · rcases le_total (S.w d x) 1 with h | h
      · rw [max_eq_left h, primrecSuccIdentity_102.2] at elimSubmodule
        linarith
      · rw [max_eq_right h] at rangeLeStar
        linarith
  have heq := primrecSuccIdentity_152 S pairIdentity x (fun d => (key d).2.2.2)
  obtain ⟨d, hd⟩ := (primrecSuccStrictBound_3 S x hx1.le hxc).2
  have hX := (S.w d).ne_zero_iff.mpr hxneImpl
  have hlt : S.w d x < 1 := by
    rw [primrecSuccIff_64 hX one_ne_zero, hSizeIdentity_27, primrecSuccIdentity_102.1, primrecSuccIdentity_102.2]
    exact Or.inr ⟨rfl, hd⟩
  refine ⟨d, Or.inl ⟨hlt, ?_⟩⟩
  have h1 := (key d).2.2.1 hlt.le
  have h2 := heq d
  have subgroupZMod_3 : primrecSucc (a d) = 0 := by linarith
  exact aEqB_16 (key d).1 hM (key d).2.1 (by rw [subgroupZMod_3, hPairIdentityIdentity_7.2])

theorem withZeroNeZeroIffExistsLe {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    logLeNatAbs γ ≤ logLeNatAbs γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe] at hle
  rcases Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle) with h1 | ⟨h2, _⟩
  · exact h1.le
  · exact h2.le

theorem zeroLtIffAbsurdLt {γ γ' : Γ} (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') : γ < γ' := by
  by_cases h : γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  by_contra hc
  exact absurd (withZeroNeZeroIffExistsLe h' h (not_lt.mp hc)) (not_le.mpr hl)

theorem ltOfLeOfLtZeroLeLt_7 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g h : F} (hlt : S.finsuppStrictBound g < S.finsuppStrictBound h)
    (d : S.Dir) : S.w d g < S.w d h := by
  have listHeightLog : S.finsuppStrictBound h ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hh : h ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mp listHeightLog
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hh)
  have hg0 : S.finsuppStrictBound g ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mpr hg
  have hl : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
    rcases lt_or_eq_of_le (withZeroNeZeroIffExistsLe hg0 listHeightLog hlt.le) with h1 | h1
    · exact h1
    · exact absurd (aEqB_16 hg0 listHeightLog h1 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])) hlt.ne
  apply zeroLtIffAbsurdLt ((S.w d).ne_zero_iff.mpr hh)
  rw [S.size, S.size]
  exact hl

theorem ltOfPowLtPowLeftZeroLeLt {γ γ' : Γ} (h : γ ^ 4 < γ' ^ 4) : γ < γ' :=
  lt_of_pow_lt_pow_left₀ 4 zero_le h

theorem powIdentity_987 (γ : Γ) : γ ^ 4 = (γ ^ 2) ^ 2 := by
  rw [← pow_mul]

theorem powLtM_2 {F : Type} [Field F] (v : Valuation F Γ) {a b : F} {M : Γ}
    (ha : v a ^ 4 < M) (hb : v b ^ 4 < M) : v (a + b) ^ 4 < M := by
  rcases le_total (v a) (v b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le h le_rfl) 4) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le le_rfl h) 4) ha

theorem maxIdentity_166 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof p K F D) (x pairIdentity g0Impl J0Impl : F) (fd valuationLtOne : S.Dir → F) (a b : S.Dir → Γ) (a0 b0Impl : Γ)
    (hx1 : S.finsuppStrictBound x = 1) (hxc : ∀ c : K, ¬ S.finsuppStrictBound (x - algebraMap K F c) < 1)
    (ha0 : a0 = S.finsuppStrictBound pairIdentity ^ 4) (hb0Impl : b0Impl = S.finsuppStrictBound g0Impl ^ 4) (hM : max a0 b0Impl ≠ 0)
    (hab : ∀ d, a d * S.w d x ^ 2 * max 1 (S.w d x) ^ 2 = S.w d (fd d) ^ 4 ∧
      b d * max 1 (S.w d x) ^ 2 = S.w d (valuationLtOne d) ^ 4)
    (htop : ∀ d, max (a d) (b d) ≤ max a0 b0Impl)
    (aevalInProof_80 : ∀ d, S.finsuppStrictBound (fd d - pairIdentity) ^ 4 < max a0 b0Impl ∧ S.finsuppStrictBound (valuationLtOne d - g0Impl) ^ 4 < max a0 b0Impl)
    (hR : S.finsuppStrictBound (pairIdentity + g0Impl - J0Impl) ^ 4 < max a0 b0Impl)
    (JdImpl : S.Dir → F) (hJImpl : S.finsuppStrictBound J0Impl ^ 4 = max a0 b0Impl)
    (hJdImpl : ∀ d, S.w d x < 1 → S.w d (JdImpl d) ^ 2 = S.finsuppStrictBound J0Impl ^ 2 * S.w d x)
    (neZeroIffExists_7 : ∀ d, S.finsuppStrictBound (JdImpl d - J0Impl) ^ 4 < max a0 b0Impl) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 b0Impl) ∨ (1 < S.w d x ∧ b d = max a0 b0Impl) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx1
    exact zero_ne_one hx1
  have hNatDegreeNePowNeZero : ∀ d, S.w d x ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr hx0
  have hNeZeroIffExists_7 : ∀ d, S.finsuppStrictBound (JdImpl d) = S.finsuppStrictBound J0Impl := by
    intro d
    have h1 : S.finsuppStrictBound (JdImpl d - J0Impl) < S.finsuppStrictBound J0Impl := ltOfPowLtPowLeftZeroLeLt (by rw [hJImpl]; exact neZeroIffExists_7 d)
    have h2 := S.finsuppStrictBound.map_add_eq_of_lt_left h1
    rwa [show J0Impl + (JdImpl d - J0Impl) = JdImpl d by ring] at h2
  have hJx : ∀ d, S.w d x < 1 → S.w d (JdImpl d) ^ 4 = max a0 b0Impl * S.w d x ^ 2 := by
    intro d hd
    rw [powIdentity_987, hJdImpl d hd, mul_pow, ← powIdentity_987, hJImpl]
  have finsuppSingle_53 : ∀ d e, S.finsuppStrictBound e ^ 4 < max a0 b0Impl → S.w d e < S.w d (JdImpl d) := by
    intro d e he
    apply ltOfLeOfLtZeroLeLt_7 S _ d
    rw [hNeZeroIffExists_7 d]
    exact ltOfPowLtPowLeftZeroLeLt (by rw [hJImpl]; exact he)
  obtain ⟨⟨dp, hdpImpl⟩, ⟨totalDegreeEqElim, hDistStrictBound⟩⟩ := primrecSuccStrictBound_3 S x hx1.le hxc
  have hxz : S.w totalDegreeEqElim x < 1 := by
    by_contra hc
    have h1 := primrecSuccBound (S.finsuppStrictBound.ne_zero_iff.mpr hx0) (hNatDegreeNePowNeZero totalDegreeEqElim) (S.size totalDegreeEqElim x).symm
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.hPrimrecSuccEqZero] at h1
    omega
  have hxp : 1 < S.w dp x := by
    by_contra hc
    have h1 := primrecSuccBound (hNatDegreeNePowNeZero dp) (S.finsuppStrictBound.ne_zero_iff.mpr hx0) (S.size dp x)
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.hPrimrecSuccEqZero] at h1
    omega
  rcases eq_or_lt_of_le (le_max_right a0 b0Impl) with hbMImpl | hbMImpl
  ·
    have hGLeM : S.finsuppStrictBound g0Impl ^ 4 = max a0 b0Impl := by rw [← hb0Impl]; exact hbMImpl
    have hg0 : S.finsuppStrictBound g0Impl ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num)] at hGLeM
      exact hM hGLeM.symm
    have hDivNeZeroDistinct : g0Impl ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mp hg0
    have hgd : ∀ d, S.w d (valuationLtOne d) = S.w d g0Impl := by
      intro d
      have h1 : S.finsuppStrictBound (valuationLtOne d - g0Impl) < S.finsuppStrictBound g0Impl := ltOfPowLtPowLeftZeroLeLt (by rw [hGLeM]; exact (aevalInProof_80 d).2)
      have h2 := (S.w d).map_add_eq_of_lt_left (ltOfLeOfLtZeroLeLt_7 S h1 d)
      rwa [show g0Impl + (valuationLtOne d - g0Impl) = valuationLtOne d by ring] at h2
    have hP : ∀ d, S.w d g0Impl ^ 4 ≤ max a0 b0Impl * S.w d x ^ 2 := by
      intro d
      rcases lt_or_ge (S.w d x) 1 with hxd | hxd
      · have hfd : S.w d (fd d) ≤ S.w d (JdImpl d) := by
          apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) zero_le
          rw [← (hab d).1, max_eq_left hxd.le, one_pow, mul_one, hJx d hxd]
          exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (htop d)) zero_le
        have hE : S.finsuppStrictBound (fd d + valuationLtOne d - JdImpl d) ^ 4 < max a0 b0Impl := by
          have e : fd d + valuationLtOne d - JdImpl d =
              (fd d - pairIdentity) + ((valuationLtOne d - g0Impl) + ((pairIdentity + g0Impl - J0Impl) + -(JdImpl d - J0Impl))) := by ring
          rw [e]
          exact powLtM_2 _ (aevalInProof_80 d).1 (powLtM_2 _ (aevalInProof_80 d).2
            (powLtM_2 _ hR (by rw [Valuation.map_neg]; exact neZeroIffExists_7 d)))
        have hgleImpl : S.w d (valuationLtOne d) ≤ S.w d (JdImpl d) := by
          have e : valuationLtOne d = (JdImpl d - fd d) + (fd d + valuationLtOne d - JdImpl d) := by ring
          rw [e]
          exact (S.w d).map_add_le ((S.w d).map_sub_le le_rfl hfd) (finsuppSingle_53 d _ hE).le
        rw [← hgd d, ← hJx d hxd]
        exact pow_le_pow_left₀ zero_le hgleImpl 4
      · have h2 := (hab d).2
        rw [max_eq_right hxd, hgd d] at h2
        rw [← h2]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (htop d)) zero_le
    by_contra hno
    have hbdImpl : b dp ≠ max a0 b0Impl := fun h => hno ⟨dp, Or.inr ⟨hxp, h⟩⟩
    have hbd' : b dp < max a0 b0Impl := lt_of_le_of_ne ((le_max_right _ _).trans (htop dp)) hbdImpl
    have hstrict : S.w dp g0Impl ^ 4 < max a0 b0Impl * S.w dp x ^ 2 := by
      have h2 := (hab dp).2
      rw [max_eq_right hxp.le, hgd dp] at h2
      rw [← h2]
      exact mul_lt_mul_of_pos_right hbd' (zero_lt_iff.mpr (pow_ne_zero 2 (hNatDegreeNePowNeZero dp)))
    have hy : g0Impl ^ 2 / x ≠ 0 := div_ne_zero (pow_ne_zero 2 hDivNeZeroDistinct) hx0
    have hconv : ∀ d, S.w d (g0Impl ^ 2 / x) ≤ S.finsuppStrictBound (g0Impl ^ 2 / x) := by
      intro d
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_le_iff₀ (zero_lt_iff.mpr (hNatDegreeNePowNeZero d))]
      apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) zero_le
      rw [← powIdentity_987, mul_pow, ← powIdentity_987, hGLeM]
      exact hP d
    have hflatImpl := flat S _ hy hconv
    have hlt : S.w dp (g0Impl ^ 2 / x) < S.finsuppStrictBound (g0Impl ^ 2 / x) := by
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_lt_iff₀ (zero_lt_iff.mpr (hNatDegreeNePowNeZero dp))]
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [← powIdentity_987, mul_pow, ← powIdentity_987, hGLeM]
      exact hstrict
    exact absurd (hflatImpl dp) hlt.ne
  ·
    refine ⟨totalDegreeEqElim, Or.inl ⟨hxz, ?_⟩⟩
    have hg : S.finsuppStrictBound (-g0Impl) ^ 4 < max a0 b0Impl := by rw [Valuation.map_neg, ← hb0Impl]; exact hbMImpl
    have hE : S.finsuppStrictBound (fd totalDegreeEqElim - JdImpl totalDegreeEqElim) ^ 4 < max a0 b0Impl := by
      have e : fd totalDegreeEqElim - JdImpl totalDegreeEqElim = (fd totalDegreeEqElim - pairIdentity) + ((pairIdentity + g0Impl - J0Impl) + (-g0Impl + -(JdImpl totalDegreeEqElim - J0Impl))) := by
        ring
      rw [e]
      exact powLtM_2 _ (aevalInProof_80 totalDegreeEqElim).1 (powLtM_2 _ hR (powLtM_2 _ hg
        (by rw [Valuation.map_neg]; exact neZeroIffExists_7 totalDegreeEqElim)))
    have hf : S.w totalDegreeEqElim (fd totalDegreeEqElim) = S.w totalDegreeEqElim (JdImpl totalDegreeEqElim) := by
      have h1 := (S.w totalDegreeEqElim).map_add_eq_of_lt_left (finsuppSingle_53 totalDegreeEqElim _ hE)
      rwa [show JdImpl totalDegreeEqElim + (fd totalDegreeEqElim - JdImpl totalDegreeEqElim) = fd totalDegreeEqElim by ring] at h1
    have h2 := (hab totalDegreeEqElim).1
    rw [max_eq_left hxz.le, one_pow, mul_one, hf, hJx totalDegreeEqElim hxz] at h2
    exact mul_right_cancel₀ (pow_ne_zero 2 (hNatDegreeNePowNeZero totalDegreeEqElim)) h2

end neZeroIffExists_2

theorem neZeroIffExists_2 : MaxMatrixMatrixCondition_2 := by
  intro K F _ _ _ _ _ D u hu S L Θ hN hZImpl hT hM
  obtain ⟨hx1, hxc, hdir⟩ := neZeroIffExists_2.algebraMapIdentity_333 hu S hN hZImpl hT hM
  obtain ⟨ha0, hb0Impl, hab⟩ := neZeroIffExists_2.maxMatrixEqPointSubmodule_2 hu S hN hZImpl hT hM
  have hDf := neZeroIffExists_2.pointSubmoduleLtMatrix hu S hN hZImpl hT hM
  have hCastSuccIdentity := neZeroIffExists_2.pointSubmoduleLtMatrix_5 hu S hN hZImpl hT hM
  obtain ⟨hIdealEqBy_2, hJdImpl⟩ := neZeroIffExists_2.lamIdentity_115 hu S hN hZImpl hT hM
  have hR := neZeroIffExists_2.pointSubmoduleLtMatrix_4 hu S hN hZImpl hT hM
  have hyyImpl : matrixInProof_43 D S.finsuppStrictBound S.δ0 u ≠ 0 := by
    have h2 : S.finsuppStrictBound 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos : (0 : Γ) < S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  have key : ∃ d, (S.w d (u 1 / u 3) < 1 ∧ maxMatrix D (S.w d) (S.δ d) u = matrixInProof_43 D S.finsuppStrictBound S.δ0 u) ∨
      (1 < S.w d (u 1 / u 3) ∧ maxMatrix D (S.w d) (S.δ d) (existsFrameFlat u) = matrixInProof_43 D S.finsuppStrictBound S.δ0 u) := by
    rcases lt_or_eq_of_le hIdealEqBy_2 with hlt | heq
    · exact neZeroIffExists_2.maxIdentity_273 S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3 * pointSubmodule_2 D (S.δ d) u 0))
        (fun d => pointSubmodule_2 D (S.δ d) (existsFrameFlat u) 0) (fun d => maxMatrix D (S.w d) (S.δ d) u)
        (fun d => maxMatrix D (S.w d) (S.δ d) (existsFrameFlat u)) _ _ hx1 hxc ha0 hb0Impl hyyImpl hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, hCastSuccIdentity d⟩) hR hlt
    · exact neZeroIffExists_2.maxIdentity_166 S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3 * pointSubmodule_2 D (S.δ d) u 0))
        (fun d => pointSubmodule_2 D (S.δ d) (existsFrameFlat u) 0) (fun d => maxMatrix D (S.w d) (S.δ d) u)
        (fun d => maxMatrix D (S.w d) (S.δ d) (existsFrameFlat u)) _ _ hx1 hxc ha0 hb0Impl hyyImpl hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, hCastSuccIdentity d⟩) hR (fun d => 2 * (u 1 * nonnegativeMaxNonnegative D (S.δ d) u / lam D u)) heq hJdImpl
        (fun d => (hDf d).2)
  obtain ⟨d, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := key
  · exact ⟨u, by simp, d, (hdir d).1.mpr hx, hy⟩
  · refine ⟨existsFrameFlat u, by simp, d, ?_, hy⟩
    simpa [existsFrameFlat] using (hdir d).2.mpr hx

end Arithmetic.FourTermFunctionFields
