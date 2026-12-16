import P.DiophantineApplications.DirectionalValuations.OverOdd

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs
open Classical

namespace charZeroCharZeroOfInjectiveAlgebra_33

theorem primrecSuccIdentity {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

section
variable {F : Type} [Field F] {w : Valuation F Γ}

theorem supportIdentity {t : F} (ht : Odd (primrecSucc (w t))) (a b : F) :
    w (a ^ 2 + t * b ^ 2) = max (w a ^ 2) (w t * w b ^ 2) := by
  have ht0Impl : w t ≠ 0 := by
    intro h; rw [h] at ht; simp [primrecSucc] at ht
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have ha' : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).mpr hb
  rw [Valuation.map_add_of_distinct_val, map_pow, map_mul, map_pow]
  rw [map_pow, map_mul, map_pow]
  intro h
  have h2 := congrArg primrecSucc h
  rw [pow_two, pow_two, primrecSuccIdentity ha' ha', primrecSuccIdentity ht0Impl (mul_ne_zero hb' hb'), primrecSuccIdentity hb' hb'] at h2
  obtain ⟨k, hk⟩ := ht
  omega

theorem ofRealIdentity_4 {x y x' y' : F} (h : w x ≤ w y) (h' : w x' ≤ w y') : w (x * x') ≤ w (y * y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' h h'

theorem finsuppLeN {x y x' y' : F} (h : w x ≤ w y) (hx : x' = x) (hy : y = y') : w x' ≤ w y' := by
  subst hx hy; exact h

theorem heightIffHeight {x y : F} (h : w (x ^ 2) ≤ w (y ^ 2)) : w x ≤ w y := by
  rw [map_pow, map_pow] at h
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h

theorem powBoundInProof_986 {x y : F} (h : w x ≤ w y) : w (x ^ 2) ≤ w (y ^ 2) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h 2

theorem add_memInProof {x y r : F} (hx : w x ≤ w r) (hy : w y ≤ w r) : w (x + y) ≤ w r :=
  Valuation.map_add_le w hx hy

def subringInProof_5 (w : Valuation F Γ) (r T : F) : Prop := w (T ^ 2) ≤ w (2 * r ^ 2)

theorem subringInProof_5.add {r x y : F} (hx : subringInProof_5 w r x) (hy : subringInProof_5 w r y) : subringInProof_5 w r (x + y) := by
  unfold subringInProof_5 at *
  rw [map_pow] at *
  rcases le_total (w x) (w y) with h | h
  · exact (pow_le_pow_left' (Valuation.map_add_le w h le_rfl) 2).trans hy
  · exact (pow_le_pow_left' (Valuation.map_add_le w le_rfl h) 2).trans hx

theorem subringInProof_5.existsCharZeroIsAlgClosed {r x : F} (hx : subringInProof_5 w r x) : subringInProof_5 w r (-x) := by
  unfold subringInProof_5 at *; rwa [neg_sq]

theorem subringInProof_5.intermediateFieldGt {r x y : F} (hx : subringInProof_5 w r x) (hy : subringInProof_5 w r y) : subringInProof_5 w r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.existsCharZeroIsAlgClosed

theorem subringInProof_5.aevalIff {r : F} : subringInProof_5 w r 0 := by
  unfold subringInProof_5; simp

theorem subringInProof_5.congr {r x y : F} (hx : subringInProof_5 w r x) (h : x = y) : subringInProof_5 w r y := h ▸ hx

end
end charZeroCharZeroOfInjectiveAlgebra_33
namespace charZeroCharZeroOfInjectiveAlgebra_33
section
variable {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)

structure OrderReductionHypotheses : Prop where
  two : (2 : F) ≠ 0
  small : w 2 < 1
  add : ∀ x y, w (δ (x + y) - δ x - δ y) ≤ w 2 * max (w x) (w y)
  mul : ∀ x y, w (δ (x * y) - x * δ y - y * δ x) ≤ w 2 * (w x * w y)
  prime : w (δ 2 - 2) ≤ w 2 * w 2

variable (t : F)

def X (g A B C : F) : F := (δ g - 2 * A * δ A - 2 * t * B * δ B - B ^ 2 * δ t) / 2 - C - δ C

def Q (g A B C : F) : F := A ^ 2 * t * B ^ 2 + X δ t g A B C ^ 2

def ProjectiveVarietiesCondition_5 (r g A B C : F) : Prop :=
  g = A ^ 2 + t * B ^ 2 + 2 * C ∧ w (A ^ 2) ≤ w r ∧ w (t * B ^ 2) ≤ w r ∧ w C ≤ w r

variable {w δ t}

theorem OrderReductionHypotheses.logHeightLeLog (H : OrderReductionHypotheses w δ) : w 2 ≤ w 1 := by rw [map_one]; exact H.small.le

theorem OrderReductionHypotheses.evalNeTop (H : OrderReductionHypotheses w δ) {x y : F} (h : w x ≤ w y) : w (2 * x) ≤ w y := by
  rw [map_mul]; exact (mul_le_mul' H.logHeightLeLog h).trans (by rw [map_one, one_mul])

theorem OrderReductionHypotheses.mulMemOfReal (H : OrderReductionHypotheses w δ) {x y : F} (h : w x ≤ w (2 * y)) : w (x / 2) ≤ w y := by
  have h2 : 0 < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr H.two
  rw [Valuation.map_div, div_le_iff₀ h2]; rw [map_mul] at h; rwa [mul_comm]

theorem OrderReductionHypotheses.mulBoundInProof_3 (H : OrderReductionHypotheses w δ) (x y : F) : w (δ (x * y) - x * δ y - y * δ x) ≤ w (2 * (x * y)) := by
  rw [map_mul, map_mul]; exact H.mul x y

theorem OrderReductionHypotheses.powBoundInProof_1816 (H : OrderReductionHypotheses w δ) (x : F) : w (δ (x ^ 2) - 2 * x * δ x) ≤ w (2 * x ^ 2) := by
  have := H.mulBoundInProof_3 x x
  rw [← pow_two] at this
  convert this using 2; ring

theorem OrderReductionHypotheses.submoduleSubfield_2 (H : OrderReductionHypotheses w δ) {x y r : F} (hx : w x ≤ w r) (hy : w y ≤ w r) :
    w (δ (x + y) - δ x - δ y) ≤ w (2 * r) := by
  rw [map_mul]; exact (H.add x y).trans (mul_le_mul' le_rfl (max_le hx hy))

theorem OrderReductionHypotheses.ePImpl (H : OrderReductionHypotheses w δ) : w (δ 2 - 2) ≤ w (2 * 2) := by
  rw [map_mul]; exact H.prime

theorem OrderReductionHypotheses.sizeLePow_4 (H : OrderReductionHypotheses w δ) {r g A B C : F} (hd : ProjectiveVarietiesCondition_5 w t r g A B C) :
    w (X δ t g A B C) ≤ w r := by
  obtain ⟨rfl, hA, hB, hC⟩ := hd
  have h2C : w (2 * C) ≤ w r := H.evalNeTop hC
  have hAB : w (A ^ 2 + t * B ^ 2) ≤ w r := add_memInProof hA hB
  have e : X δ t (A ^ 2 + t * B ^ 2 + 2 * C) A B C =
      (δ (A ^ 2 + t * B ^ 2 + 2 * C) - δ (A ^ 2 + t * B ^ 2) - δ (2 * C)) / 2 +
      (δ (A ^ 2 + t * B ^ 2) - δ (A ^ 2) - δ (t * B ^ 2)) / 2 +
      (δ (A ^ 2) - 2 * A * δ A) / 2 + (δ (t * B ^ 2) - t * δ (B ^ 2) - B ^ 2 * δ t) / 2 +
      t * (δ (B ^ 2) - 2 * B * δ B) / 2 + (δ (2 * C) - 2 * δ C - C * δ 2) / 2 +
      C * (δ 2 - 2) / 2 := by
    unfold X; field_simp [H.two]; ring
  rw [e]
  refine add_memInProof (add_memInProof (add_memInProof (add_memInProof (add_memInProof (add_memInProof ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact H.mulMemOfReal (H.submoduleSubfield_2 hAB h2C)
  · exact H.mulMemOfReal (H.submoduleSubfield_2 hA hB)
  · exact H.mulMemOfReal ((H.powBoundInProof_1816 A).trans (ofRealIdentity_4 le_rfl hA))
  · exact H.mulMemOfReal ((H.mulBoundInProof_3 t (B ^ 2)).trans (ofRealIdentity_4 le_rfl hB))
  · exact H.mulMemOfReal ((ofRealIdentity_4 (le_refl (w t)) (H.powBoundInProof_1816 B)).trans (finsuppLeN (ofRealIdentity_4 le_rfl hB) (by ring) rfl))
  · exact H.mulMemOfReal ((H.mulBoundInProof_3 2 C).trans (ofRealIdentity_4 le_rfl h2C))
  · exact H.mulMemOfReal ((ofRealIdentity_4 (le_refl (w C)) H.ePImpl).trans (finsuppLeN (ofRealIdentity_4 le_rfl h2C) (by ring) rfl))

end
end charZeroCharZeroOfInjectiveAlgebra_33
namespace charZeroCharZeroOfInjectiveAlgebra_33
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem OrderReductionHypotheses.subringInProof_211 (H : OrderReductionHypotheses w δ) {x r : F} (h : w (x ^ 2) ≤ w (r ^ 2)) : subringInProof_5 w r (2 * x) := by
  have := ofRealIdentity_4 (le_refl (w 2)) (H.evalNeTop h)
  unfold subringInProof_5; exact finsuppLeN this (by ring) rfl

theorem subringInProof_374 {x r : F} (h : w (x ^ 2) ≤ w (2 * r ^ 2)) : subringInProof_5 w r x := h

theorem OrderReductionHypotheses.subringInProof_483 (H : OrderReductionHypotheses w δ) {k x y r : F} (h : w ((k * x * y) ^ 2) ≤ w (r ^ 2)) :
    subringInProof_5 w r (k * (δ (x * y) - x * δ y - y * δ x)) := by
  have h1 := powBoundInProof_986 (ofRealIdentity_4 (le_refl (w k)) (H.mulBoundInProof_3 x y))
  have h2 := H.subringInProof_211 h
  unfold subringInProof_5 at *; exact h1.trans (finsuppLeN h2 (by ring) rfl)

theorem OrderReductionHypotheses.subringInProof_341 (H : OrderReductionHypotheses w δ) {k x y r : F} (h : w ((k * x * y) ^ 2) ≤ w (2 * r ^ 2)) :
    subringInProof_5 w r (k * (δ (x * y) - x * δ y - y * δ x) / 2) := by
  have h1 := ofRealIdentity_4 (le_refl (w k)) (H.mulBoundInProof_3 x y)
  have h2 := powBoundInProof_986 (H.mulMemOfReal (finsuppLeN h1 rfl (show k * (2 * (x * y)) = 2 * (k * x * y) by ring)))
  unfold subringInProof_5; exact h2.trans h

theorem OrderReductionHypotheses.subringInProof_346 (H : OrderReductionHypotheses w δ) {k x r : F} (h : w ((k * x ^ 2) ^ 2) ≤ w (2 * r ^ 2)) :
    subringInProof_5 w r (k * (δ (x ^ 2) - 2 * x * δ x) / 2) := by
  have h1 := ofRealIdentity_4 (le_refl (w k)) (H.powBoundInProof_1816 x)
  have h2 := powBoundInProof_986 (H.mulMemOfReal (finsuppLeN h1 rfl (show k * (2 * x ^ 2) = 2 * (k * x ^ 2) by ring)))
  unfold subringInProof_5; exact h2.trans h

theorem OrderReductionHypotheses.subringInProof_442 (H : OrderReductionHypotheses w δ) {k r : F} (h : w (k ^ 2) ≤ w (r ^ 2)) :
    subringInProof_5 w r (k * (δ 2 - 2) / 2) := by
  have h1 := ofRealIdentity_4 (le_refl (w k)) H.ePImpl
  have h2 := powBoundInProof_986 (H.mulMemOfReal (finsuppLeN h1 rfl (show k * (2 * 2) = 2 * (2 * k) by ring)))
  have h3 := H.subringInProof_211 h
  unfold subringInProof_5 at *; exact h2.trans h3

theorem valuationDistinct_3 (x y : F) : ∃ s, w x ≤ w s ∧ w y ≤ w s ∧ (s = x ∨ s = y) := by
  rcases le_total (w x) (w y) with h | h
  · exact ⟨y, h, le_rfl, Or.inr rfl⟩
  · exact ⟨x, le_rfl, h, Or.inl rfl⟩

theorem OrderReductionHypotheses.subringInProof_426 (H : OrderReductionHypotheses w δ) {k x y r : F} (hx : w ((k * x) ^ 2) ≤ w (r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (r ^ 2)) : subringInProof_5 w r (k * (δ (x + y) - δ x - δ y)) := by
  obtain ⟨s, hxs, hysImpl, hs⟩ := valuationDistinct_3 (w := w) x y
  have h1 := powBoundInProof_986 (ofRealIdentity_4 (le_refl (w k)) (H.submoduleSubfield_2 hxs hysImpl))
  have mulIdentity_8 : w ((k * s) ^ 2) ≤ w (r ^ 2) := by rcases hs with rfl | rfl <;> assumption
  have h2 := H.subringInProof_211 mulIdentity_8
  unfold subringInProof_5 at *; exact h1.trans (finsuppLeN h2 (by ring) rfl)

theorem OrderReductionHypotheses.subringInProof_437 (H : OrderReductionHypotheses w δ) {k x y r : F} (hx : w ((k * x) ^ 2) ≤ w (2 * r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (2 * r ^ 2)) : subringInProof_5 w r (k * (δ (x + y) - δ x - δ y) / 2) := by
  obtain ⟨s, hxs, hysImpl, hs⟩ := valuationDistinct_3 (w := w) x y
  have h1 := ofRealIdentity_4 (le_refl (w k)) (H.submoduleSubfield_2 hxs hysImpl)
  have h2 := powBoundInProof_986 (H.mulMemOfReal (finsuppLeN h1 rfl (show k * (2 * s) = 2 * (k * s) by ring)))
  have mulIdentity_8 : w ((k * s) ^ 2) ≤ w (2 * r ^ 2) := by rcases hs with rfl | rfl <;> assumption
  unfold subringInProof_5; exact h2.trans mulIdentity_8

theorem subringInProof_5.le (H : OrderReductionHypotheses w δ) {r x : F} (h : subringInProof_5 w r x) : w x ≤ w r :=
  heightIffHeight (h.trans (H.evalNeTop le_rfl))

end
end charZeroCharZeroOfInjectiveAlgebra_33
namespace charZeroCharZeroOfInjectiveAlgebra_33
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem OrderReductionHypotheses.drop (H : OrderReductionHypotheses w δ) {x y : F} (h : w x ≤ w (2 * y)) : w x ≤ w y :=
  h.trans (H.evalNeTop le_rfl)

theorem OrderReductionHypotheses.fderivEqMul (H : OrderReductionHypotheses w δ) (ht : Odd (primrecSucc (w t))) {r A B α β D : F}
    (he : α ^ 2 + t * β ^ 2 = 2 * D - 2 * (A * α) - 2 * (t * B * β))
    (hA : w (A ^ 2) ≤ w r) (hB : w (t * B ^ 2) ≤ w r) (hD : w D ≤ w r) :
    w (α ^ 2) ≤ w (2 * r) ∧ w (t * β ^ 2) ≤ w (2 * r) := by
  have ho := supportIdentity ht α β
  have hα : w (α ^ 2) ≤ w (α ^ 2 + t * β ^ 2) := by rw [ho, map_pow]; exact le_max_left _ _
  have hβ : w (t * β ^ 2) ≤ w (α ^ 2 + t * β ^ 2) := by
    rw [ho, map_mul, map_pow]; exact le_max_right _ _
  suffices hS : w (α ^ 2 + t * β ^ 2) ≤ w (2 * r) from ⟨hα.trans hS, hβ.trans hS⟩
  have key : ∀ u, w (u ^ 2) ≤ w (r * (α ^ 2 + t * β ^ 2)) →
      w (α ^ 2 + t * β ^ 2) ≤ w (2 * u) → w (α ^ 2 + t * β ^ 2) ≤ w (2 * r) := by
    intro u hu h
    by_cases h0 : w (α ^ 2 + t * β ^ 2) = 0
    · rw [h0]; exact zero_le
    have h1 := (ofRealIdentity_4 h h).trans (finsuppLeN (ofRealIdentity_4 (le_refl (w (2 * 2))) hu) (by ring)
      (show (2 : F) * 2 * (r * (α ^ 2 + t * β ^ 2)) = 2 * 2 * r * (α ^ 2 + t * β ^ 2) by ring))
    have h1Impl : w (α ^ 2 + t * β ^ 2) * w (α ^ 2 + t * β ^ 2) ≤
        w (2 * 2 * r) * w (α ^ 2 + t * β ^ 2) := by
      rw [← map_mul, ← map_mul]; exact h1
    exact (le_of_mul_le_mul_right h1Impl (zero_lt_iff.mpr h0)).trans
      (finsuppLeN (H.evalNeTop (le_refl (w (2 * r)))) (by ring) rfl)
  have hle : w (α ^ 2 + t * β ^ 2) ≤
      max (max (w (2 * D)) (w (2 * (A * α)))) (w (2 * (t * B * β))) := by
    rw [he]; exact (Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl)
  rcases le_max_iff.mp hle with h | h
  · rcases le_max_iff.mp h with h' | h'
    · exact h'.trans (ofRealIdentity_4 le_rfl hD)
    · exact key (A * α) (finsuppLeN (ofRealIdentity_4 hA hα) (by ring) rfl) h'
  · exact key (t * B * β) (finsuppLeN (ofRealIdentity_4 hB hβ) (by ring) rfl) h

theorem OrderReductionHypotheses.toPIdentity [CharZero F] (H : OrderReductionHypotheses w δ) (ht : Odd (primrecSucc (w t))) {r g A B C A' B' C' : F}
    (h1 : ProjectiveVarietiesCondition_5 w t r g A B C) (h2 : ProjectiveVarietiesCondition_5 w t r g A' B' C') :
    w (Q δ t g A' B' C' - Q δ t g A B C) ≤ w (2 * r ^ 2) := by
  obtain ⟨hg1, hA, hB, hC⟩ := h1
  have hd1Impl : ProjectiveVarietiesCondition_5 w t r g A B C := ⟨hg1, hA, hB, hC⟩
  obtain ⟨hg2, hA', hB', hC'⟩ := h2
  obtain ⟨α, rfl⟩ : ∃ α, A' = A + α := ⟨A' - A, by ring⟩
  obtain ⟨β, rfl⟩ : ∃ β, B' = B + β := ⟨B' - B, by ring⟩
  obtain ⟨D, rfl⟩ : ∃ D, C = C' + D := ⟨C - C', by ring⟩
  have hD : w D ≤ w r := by
    have e : D = (C' + D) - C' := by ring
    rw [e]; exact Valuation.map_sub_le w hC hC'
  have he : α ^ 2 + t * β ^ 2 = 2 * D - 2 * (A * α) - 2 * (t * B * β) := by
    linear_combination hg1 - hg2
  obtain ⟨hα, hβ⟩ := H.fderivEqMul ht he hA hB hD
  have hPowEqDrop : w ((A * α) ^ 2) ≤ w (r ^ 2) := H.drop (finsuppLeN (ofRealIdentity_4 hA hα) (by ring) (by ring))
  have indepInProof_46 : w ((t * B * β) ^ 2) ≤ w (r ^ 2) := H.drop (finsuppLeN (ofRealIdentity_4 hB hβ) (by ring) (by ring))
  have hα2 : w ((α ^ 2) ^ 2) ≤ w (2 * r ^ 2) :=
    H.drop (finsuppLeN (powBoundInProof_986 hα) rfl (by ring))
  have hBBound_7 : w ((t * β ^ 2) ^ 2) ≤ w (2 * r ^ 2) :=
    H.drop (finsuppLeN (powBoundInProof_986 hβ) rfl (by ring))
  have hU : subringInProof_5 w r (2 * (A * α) + α ^ 2) := (H.subringInProof_211 hPowEqDrop).add hα2
  have hW : subringInProof_5 w r (t * (2 * (B * β) + β ^ 2)) :=
    ((H.subringInProof_211 indepInProof_46).add hBBound_7).congr (by ring)
  have extInProof : w (2 * (A * α) + α ^ 2) ≤ w (2 * r) := add_memInProof (ofRealIdentity_4 le_rfl (heightIffHeight hPowEqDrop)) hα
  have hW1Impl : w (t * (2 * (B * β) + β ^ 2)) ≤ w (2 * r) :=
    finsuppLeN (add_memInProof (ofRealIdentity_4 le_rfl (heightIffHeight indepInProof_46)) hβ) (by ring) rfl
  have hδ : δ (2 * D) = δ (2 * (A * α) + α ^ 2 + t * (2 * (B * β) + β ^ 2)) :=
    congrArg δ (by linear_combination -he)
  have hX : subringInProof_5 w r (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) := by
    have e : X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D) =
        A * α + t * B * β +
        -(A + α) * (δ (A + α) - δ A - δ α) +
        -(t * (B + β)) * (δ (B + β) - δ B - δ β) +
        1 * (δ (C' + D) - δ C' - δ D) +
        -1 * (δ (2 * D) - 2 * δ D - D * δ 2) / 2 +
        -D * (δ 2 - 2) / 2 +
        1 * (δ (2 * (A * α) + α ^ 2 + t * (2 * (B * β) + β ^ 2)) - δ (2 * (A * α) + α ^ 2) -
          δ (t * (2 * (B * β) + β ^ 2))) / 2 +
        1 * (δ (A * α) - A * δ α - α * δ A) +
        A * α * (δ 2 - 2) / 2 +
        1 * (δ (2 * (A * α)) - 2 * δ (A * α) - A * α * δ 2) / 2 +
        1 * (δ (2 * (A * α) + α ^ 2) - δ (2 * (A * α)) - δ (α ^ 2)) / 2 +
        1 * (δ (α ^ 2) - 2 * α * δ α) / 2 +
        1 * (δ (t * (2 * (B * β) + β ^ 2)) - t * δ (2 * (B * β) + β ^ 2) -
          (2 * (B * β) + β ^ 2) * δ t) / 2 +
        t * (δ (B * β) - B * δ β - β * δ B) +
        t * (B * β) * (δ 2 - 2) / 2 +
        t * (δ (2 * (B * β)) - 2 * δ (B * β) - B * β * δ 2) / 2 +
        t * (δ (2 * (B * β) + β ^ 2) - δ (2 * (B * β)) - δ (β ^ 2)) / 2 +
        t * (δ (β ^ 2) - 2 * β * δ β) / 2 := by
      unfold X; linear_combination (1 / 2 : F) * hδ
    rw [e]
    repeat' refine subringInProof_5.add ?_ ?_
    · exact subringInProof_374 (finsuppLeN (ofRealIdentity_4 hA hα) (by ring) (by ring))
    · exact subringInProof_374 (finsuppLeN (ofRealIdentity_4 hB hβ) (by ring) (by ring))
    · exact H.subringInProof_426 (finsuppLeN (ofRealIdentity_4 hA' hA) (by ring) (by ring))
        (H.drop (finsuppLeN (ofRealIdentity_4 hA' hα) (by ring) (by ring)))
    · exact H.subringInProof_426 (finsuppLeN (ofRealIdentity_4 hB' hB) (by ring) (by ring))
        (H.drop (finsuppLeN (ofRealIdentity_4 hB' hβ) (by ring) (by ring)))
    · exact H.subringInProof_426 (finsuppLeN (powBoundInProof_986 hC') (by ring) rfl) (finsuppLeN (powBoundInProof_986 hD) (by ring) rfl)
    · exact H.subringInProof_341 (finsuppLeN (H.subringInProof_211 (powBoundInProof_986 hD)) (by ring) rfl)
    · exact H.subringInProof_442 (finsuppLeN (powBoundInProof_986 hD) (by ring) rfl)
    · exact H.subringInProof_437 (finsuppLeN hU (by ring) rfl) (finsuppLeN hW (by ring) rfl)
    · exact H.subringInProof_483 (finsuppLeN hPowEqDrop (by ring) rfl)
    · exact H.subringInProof_442 hPowEqDrop
    · exact H.subringInProof_341 (finsuppLeN (H.subringInProof_211 hPowEqDrop) (by ring) rfl)
    · exact H.subringInProof_437 (finsuppLeN (H.subringInProof_211 hPowEqDrop) (by ring) rfl) (finsuppLeN hα2 (by ring) rfl)
    · exact H.subringInProof_346 (finsuppLeN hα2 (by ring) rfl)
    · exact H.subringInProof_341 (finsuppLeN hW (by ring) rfl)
    · exact H.subringInProof_483 (finsuppLeN indepInProof_46 (by ring) rfl)
    · exact H.subringInProof_442 (finsuppLeN indepInProof_46 (by ring) rfl)
    · exact H.subringInProof_341 (finsuppLeN (H.subringInProof_211 indepInProof_46) (by ring) rfl)
    · exact H.subringInProof_437 (finsuppLeN (H.subringInProof_211 indepInProof_46) (by ring) rfl) (finsuppLeN hBBound_7 (by ring) rfl)
    · exact H.subringInProof_346 (finsuppLeN hBBound_7 (by ring) rfl)
  have hX1 := H.sizeLePow_4 hd1Impl
  have e : Q δ t g (A + α) (B + β) C' - Q δ t g A B (C' + D) =
      A ^ 2 * (t * (2 * (B * β) + β ^ 2)) + (2 * (A * α) + α ^ 2) * (t * B ^ 2) +
      (2 * (A * α) + α ^ 2) * (t * (2 * (B * β) + β ^ 2)) +
      (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) ^ 2 +
      2 * X δ t g A B (C' + D) * (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) := by
    unfold Q; ring
  rw [e]
  refine add_memInProof (add_memInProof (add_memInProof (add_memInProof ?_ ?_) ?_) hX) ?_
  · exact finsuppLeN (ofRealIdentity_4 hA hW1Impl) rfl (by ring)
  · exact finsuppLeN (ofRealIdentity_4 extInProof hB) rfl (by ring)
  · exact H.drop (finsuppLeN (ofRealIdentity_4 extInProof hW1Impl) rfl (by ring))
  · exact finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (le_refl (w 2)) hX1) (subringInProof_5.le H hX)) rfl (by ring)

end
end charZeroCharZeroOfInjectiveAlgebra_33
namespace charZeroCharZeroOfInjectiveAlgebra_33
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem ProjectiveVarietiesCondition_5.mono {s r g A B C : F} (h : ProjectiveVarietiesCondition_5 w t s g A B C) (hs : w s ≤ w r) : ProjectiveVarietiesCondition_5 w t r g A B C :=
  ⟨h.1, h.2.1.trans hs, h.2.2.1.trans hs, h.2.2.2.trans hs⟩

theorem OrderReductionHypotheses.subringInProof_358 (H : OrderReductionHypotheses w δ) {k x y r : F} (hx : w ((k * (x - y)) ^ 2) ≤ w (r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (r ^ 2)) : subringInProof_5 w r (k * (δ x - δ (x - y) - δ y)) := by
  have := H.subringInProof_426 hx hy; rwa [sub_add_cancel] at this

theorem OrderReductionHypotheses.haHb_4 (H : OrderReductionHypotheses w δ) {r g h a b c a' b' c' : F} (hg : ProjectiveVarietiesCondition_5 w t r g a b c)
    (hh : ProjectiveVarietiesCondition_5 w t r h a' b' c') :
    ProjectiveVarietiesCondition_5 w t r (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) := by
  obtain ⟨rfl, ha, hb, hc⟩ := hg
  obtain ⟨rfl, ha', hb', hc'⟩ := hh
  have haaImpl : w (a * a') ≤ w r := heightIffHeight (finsuppLeN (ofRealIdentity_4 ha ha') (by ring) (by ring))
  have hbbImpl : w (t * (b * b')) ≤ w r := heightIffHeight (finsuppLeN (ofRealIdentity_4 hb hb') (by ring) (by ring))
  refine ⟨by ring, ?_, ?_, ?_⟩
  · exact finsuppLeN (add_memInProof (add_memInProof ha ha') (H.evalNeTop haaImpl)) (by ring) rfl
  · exact finsuppLeN (add_memInProof (add_memInProof hb hb') (H.evalNeTop hbbImpl)) (by ring) rfl
  · exact Valuation.map_sub_le w (add_memInProof hc hc') (add_memInProof haaImpl hbbImpl)

theorem OrderReductionHypotheses.powBoundInProof_1868 [CharZero F] (H : OrderReductionHypotheses w δ) {r g h a b c a' b' c' : F} (hg : ProjectiveVarietiesCondition_5 w t r g a b c)
    (hh : ProjectiveVarietiesCondition_5 w t r h a' b' c') (hgr : w g ≤ w r) (hLe_88 : w h ≤ w r) :
    w (Q δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) - Q δ t g a b c -
      Q δ t h a' b' c' - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤ w (2 * r ^ 2) := by
  have hs := H.haHb_4 hg hh
  have hGDivisibility := H.sizeLePow_4 hg
  have hMvPolynomialIdentity_7 := H.sizeLePow_4 hh
  have hE : w ((δ (g + h) - δ g - δ h) / 2) ≤ w r := H.mulMemOfReal (H.submoduleSubfield_2 hgr hLe_88)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  have hCs := hs.2.2.2
  have hAs := hs.2.1
  have hBs := hs.2.2.1
  have haaImpl : w (a * a') ≤ w r := heightIffHeight (finsuppLeN (ofRealIdentity_4 ha ha') (by ring) (by ring))
  have hbbImpl : w (t * (b * b')) ≤ w r := heightIffHeight (finsuppLeN (ofRealIdentity_4 hb hb') (by ring) (by ring))
  have hP : w (a * a' + t * (b * b')) ≤ w r := add_memInProof haaImpl hbbImpl
  set elimInProof_4 := X δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b')))
  set valuationCondition_97 := X δ t g a b c
  set ratFuncSubmodule_2 := X δ t h a' b' c'
  have hZImpl : subringInProof_5 w r (elimInProof_4 - (valuationCondition_97 + ratFuncSubmodule_2 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b')))) := by
    have e : elimInProof_4 - (valuationCondition_97 + ratFuncSubmodule_2 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) =
        -(a + a') * (δ (a + a') - δ a - δ a') +
        -(t * (b + b')) * (δ (b + b') - δ b - δ b') +
        -1 * (δ (c + c') - δ c - δ c') +
        1 * (δ (c + c') - δ (c + c' - (a * a' + t * (b * b'))) - δ (a * a' + t * (b * b'))) +
        1 * (δ (a * a' + t * (b * b')) - δ (a * a') - δ (t * (b * b'))) +
        1 * (δ (a * a') - a * δ a' - a' * δ a) +
        t * (δ (b * b') - b * δ b' - b' * δ b) +
        1 * (δ (t * (b * b')) - t * δ (b * b') - b * b' * δ t) := by
      simp only [elimInProof_4, valuationCondition_97, ratFuncSubmodule_2, X]; ring
    rw [e]
    repeat' refine subringInProof_5.add ?_ ?_
    · exact H.subringInProof_426 (finsuppLeN (ofRealIdentity_4 hAs ha) (by ring) (by ring)) (finsuppLeN (ofRealIdentity_4 hAs ha') (by ring) (by ring))
    · exact H.subringInProof_426 (finsuppLeN (ofRealIdentity_4 hBs hb) (by ring) (by ring)) (finsuppLeN (ofRealIdentity_4 hBs hb') (by ring) (by ring))
    · exact H.subringInProof_426 (finsuppLeN (powBoundInProof_986 hc) (by ring) rfl) (finsuppLeN (powBoundInProof_986 hc') (by ring) rfl)
    · exact H.subringInProof_358 (finsuppLeN (powBoundInProof_986 hCs) (by ring) rfl) (finsuppLeN (powBoundInProof_986 hP) (by ring) rfl)
    · exact H.subringInProof_426 (finsuppLeN (powBoundInProof_986 haaImpl) (by ring) rfl) (finsuppLeN (powBoundInProof_986 hbbImpl) (by ring) rfl)
    · exact H.subringInProof_483 (finsuppLeN (powBoundInProof_986 haaImpl) (by ring) rfl)
    · exact H.subringInProof_483 (finsuppLeN (powBoundInProof_986 hbbImpl) (by ring) rfl)
    · exact H.subringInProof_483 (finsuppLeN (powBoundInProof_986 hbbImpl) (by ring) rfl)
  have hY : w (valuationCondition_97 + ratFuncSubmodule_2 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) ≤ w r := add_memInProof
      (add_memInProof (add_memInProof hGDivisibility hMvPolynomialIdentity_7) hE) hP
  have hZ1 := subringInProof_5.le H hZImpl
  have e0 : Q δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) - Q δ t g a b c - Q δ
      t h a' b' c' -
      g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 = ((a + a') ^ 2 * t * (b + b') ^ 2 + elimInProof_4 ^ 2) - (a ^
          2 * t * b ^ 2 + valuationCondition_97 ^ 2) -
      (a' ^ 2 * t * b' ^ 2 + ratFuncSubmodule_2 ^ 2) - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 := rfl
  have e : ((a + a') ^ 2 * t * (b + b') ^ 2 + elimInProof_4 ^ 2) - (a ^ 2 * t * b ^ 2 + valuationCondition_97 ^ 2) -
      (a' ^ 2 * t * b' ^ 2 + ratFuncSubmodule_2 ^ 2) - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 = (elimInProof_4 - (valuationCondition_97 + ratFuncSubmodule_2 +
          ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b')))) ^ 2 +
      2 * ((valuationCondition_97 + ratFuncSubmodule_2 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) * (elimInProof_4 - (valuationCondition_97 + ratFuncSubmodule_2 +
          ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))))) +
      2 * (valuationCondition_97 * ratFuncSubmodule_2 + valuationCondition_97 * ((δ (g + h) - δ g - δ h) / 2) + valuationCondition_97 * (a * a' + t * (b * b')) + ratFuncSubmodule_2 * ((δ (g
          + h) - δ g - δ h) / 2) + ratFuncSubmodule_2 * (a * a' + t * (b * b')) + ((δ (g + h) - δ g - δ h) / 2) * (a
          * a' + t * (b * b'))) +
      2 * (t * a ^ 2 * (b * b') + t * (a * a') * b ^ 2 + 3 * ((a * a') * (t * (b * b'))) +
        t * (a * a') * b' ^ 2 + t * a' ^ 2 * (b * b') - c * (a' ^ 2 + t * b' ^ 2) -
        c' * (a ^ 2 + t * b ^ 2) - 2 * (c * c')) := by
    linear_combination (-h) * hg' + (-(a ^ 2 + t * b ^ 2 + 2 * c)) * hh'
  rw [e0, e]
  have hrrImpl : ∀ {x y : F}, w x ≤ w r → w y ≤ w r → w (x * y) ≤ w (r ^ 2) :=
    fun hx hy => finsuppLeN (ofRealIdentity_4 hx hy) rfl (by ring)
  have hPowEqAddMem_8 : w (a ^ 2 + t * b ^ 2) ≤ w r := add_memInProof ha hb
  have hPowEqAddMem_9 : w (a' ^ 2 + t * b' ^ 2) ≤ w r := add_memInProof ha' hb'
  refine add_memInProof (add_memInProof (add_memInProof hZImpl ?_) ?_) ?_
  · exact ofRealIdentity_4 le_rfl (hrrImpl hY hZ1)
  · refine ofRealIdentity_4 le_rfl ?_
    refine add_memInProof (add_memInProof (add_memInProof (add_memInProof (add_memInProof ?_ ?_) ?_) ?_) ?_) ?_ <;> exact hrrImpl ‹_› ‹_›
  · refine ofRealIdentity_4 le_rfl ?_
    have hPowIdentity_799 : w (t * a ^ 2 * (b * b')) ≤ w (r ^ 2) :=
      heightIffHeight (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 ha ha) (ofRealIdentity_4 hb hb')) (by ring) (by ring))
    have hbb2 : w (t * a' ^ 2 * (b * b')) ≤ w (r ^ 2) :=
      heightIffHeight (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 ha' ha') (ofRealIdentity_4 hb hb')) (by ring) (by ring))
    have hMulEqOneLeMulOfOneLeOfOneLe_2 : w (t * (a * a') * b ^ 2) ≤ w (r ^ 2) := finsuppLeN (hrrImpl haaImpl hb) (by ring) rfl
    have hPowEqHb : w (t * (a * a') * b' ^ 2) ≤ w (r ^ 2) := finsuppLeN (hrrImpl haaImpl hb') (by ring) rfl
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
      (add_memInProof (add_memInProof (add_memInProof (add_memInProof hPowIdentity_799 hMulEqOneLeMulOfOneLeOfOneLe_2) ?_) hPowEqHb) hbb2) (hrrImpl hc hPowEqAddMem_9)) (hrrImpl hc' hPowEqAddMem_8)) ?_
    · have h3 : w (3 : F) ≤ w 1 := by
        rw [show (3 : F) = 2 + 1 by norm_num]; exact add_memInProof H.logHeightLeLog le_rfl
      exact finsuppLeN (ofRealIdentity_4 h3 (hrrImpl haaImpl hbbImpl)) rfl (one_mul _)
    · exact H.evalNeTop (hrrImpl hc hc')

end
end charZeroCharZeroOfInjectiveAlgebra_33
namespace charZeroCharZeroOfInjectiveAlgebra_33
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem sizeLePow_12 {x y : F} (h : w x ≤ w y) : w (-x) ≤ w y := by rwa [Valuation.map_neg]

theorem OrderReductionHypotheses.subringInProof_354 (H : OrderReductionHypotheses w δ) {k x r : F} (h : w ((k * x ^ 2) ^ 2) ≤ w (r ^ 2)) :
    subringInProof_5 w r (k * (δ (x ^ 2) - 2 * x * δ x)) := by
  have h1 := powBoundInProof_986 (ofRealIdentity_4 (le_refl (w k)) (H.powBoundInProof_1816 x))
  have h2 := H.subringInProof_211 h
  unfold subringInProof_5 at *; exact h1.trans (finsuppLeN h2 (by ring) rfl)

theorem OrderReductionHypotheses.subringInProof_411 (H : OrderReductionHypotheses w δ) {k r : F} (h : w (k ^ 2) ≤ w (r ^ 2)) :
    subringInProof_5 w r (k * (δ 2 - 2)) := by
  have h1 := powBoundInProof_986 (ofRealIdentity_4 (le_refl (w k)) H.ePImpl)
  have h2 := H.subringInProof_211 h
  unfold subringInProof_5 at *; exact h1.trans (finsuppLeN (H.evalNeTop (H.evalNeTop h2)) (by ring) rfl)


theorem powBoundInProof_71 {g h a b c a' b' c' : F} (ha : w (a ^ 2) ≤ w g) (hb : w (t * b ^ 2) ≤ w g)
    (hc : w c ≤ w g) (ha' : w (a' ^ 2) ≤ w h) (hb' : w (t * b' ^ 2) ≤ w h) (hc' : w c' ≤ w h) :
    w (t * a ^ 3 * b * a' ^ 3 * b' + t ^ 2 * a ^ 3 * b * a' * b' ^ 3 - t * a ^ 2 * b ^ 2 * a' ^ 2 *
        c' - t * a ^ 2 * b ^ 2 * a' ^ 2 * c' - t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c' - t ^ 2 * a ^ 2 *
        b ^ 2 * b' ^ 2 * c' - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 *
        c * a' ^ 2 * b' ^ 2 - t * a ^ 2 * c * a' ^ 2 * b' ^ 2 + t ^ 2 * a * b ^ 3 * a' ^ 3 * b' + t
        ^ 3 * a * b ^ 3 * a' * b' ^ 3 - t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2 - t ^ 2 * b ^ 2 * c * a'
        ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2)
        := by
  have m0 : w (t * a ^ 3 * b * a' ^ 3 * b') ≤ w ((g * h) ^ 2) :=
    heightIffHeight (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha ha) ha) hb) ha') ha') ha') hb') (by ring) (by ring))
  have m1 : w (t ^ 2 * a ^ 3 * b * a' * b' ^ 3) ≤ w ((g * h) ^ 2) :=
    heightIffHeight (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha ha) ha) hb) ha') hb') hb') hb') (by ring) (by ring))
  have prodEqMul : w (t * a ^ 2 * b ^ 2 * a' ^ 2 * c') ≤ w ((g * h) ^ 2) :=
    heightIffHeight (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha ha) hb) hb) ha') ha') hc') hc') (by ring) (by ring))
  have maxLeMaxRightMap : w (t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c') ≤ w ((g * h) ^ 2) :=
    heightIffHeight (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha ha) hb) hb) hb') hb') hc') hc') (by ring) (by ring))
  have modelInProof : w (t * a ^ 2 * b ^ 2 * c' ^ 2) ≤ w ((g * h) ^ 2) :=
    heightIffHeight (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha ha) hb) hb) hc') hc') hc') hc') (by ring) (by ring))
  have sizeInProof : w (t * a ^ 2 * c * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    heightIffHeight (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha ha) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  have modelInProof_3 : w (t ^ 2 * a * b ^ 3 * a' ^ 3 * b') ≤ w ((g * h) ^ 2) :=
    heightIffHeight (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb) hb) hb) ha') ha') ha') hb') (by ring) (by ring))
  have lieInProof_5 : w (t ^ 3 * a * b ^ 3 * a' * b' ^ 3) ≤ w ((g * h) ^ 2) :=
    heightIffHeight (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb) hb) hb) ha') hb') hb') hb') (by ring) (by ring))
  have modelInProof_4 : w (t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    heightIffHeight (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hb hb) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  have modelInProof_5 : w (t * c ^ 2 * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    heightIffHeight (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  exact finsuppLeN (show w ((t * a ^ 3 * b * a' ^ 3 * b') + (t ^ 2 * a ^ 3 * b * a' * b' ^ 3) + (-(t * a ^
      2 * b ^ 2 * a' ^ 2 * c')) + (-(t * a ^ 2 * b ^ 2 * a' ^ 2 * c')) + (-(t ^ 2 * a ^ 2 * b ^ 2 *
      b' ^ 2 * c')) + (-(t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c')) + (-(t * a ^ 2 * b ^ 2 * c' ^ 2)) +
      (-(t * a ^ 2 * b ^ 2 * c' ^ 2)) + (-(t * a ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t * a ^ 2 * c * a'
      ^ 2 * b' ^ 2)) + (t ^ 2 * a * b ^ 3 * a' ^ 3 * b') + (t ^ 3 * a * b ^ 3 * a' * b' ^ 3) + (-(t
      ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t * c ^ 2
      * a' ^ 2 * b' ^ 2)) + (-(t * c ^ 2 * a' ^ 2 * b' ^ 2))) ≤ w ((g * h) ^ 2) from
    (add_memInProof (add_memInProof (add_memInProof (add_memInProof (add_memInProof (add_memInProof (add_memInProof (add_memInProof (add_memInProof (add_memInProof (add_memInProof (add_memInProof
        (add_memInProof (add_memInProof (add_memInProof m0 m1) (sizeLePow_12 prodEqMul)) (sizeLePow_12 prodEqMul)) (sizeLePow_12 maxLeMaxRightMap)) (sizeLePow_12 maxLeMaxRightMap)) (sizeLePow_12
        modelInProof)) (sizeLePow_12 modelInProof)) (sizeLePow_12 sizeInProof)) (sizeLePow_12 sizeInProof)) modelInProof_3) lieInProof_5) (sizeLePow_12 modelInProof_4)) (sizeLePow_12 modelInProof_4)) (sizeLePow_12 modelInProof_5))
        (sizeLePow_12 modelInProof_5))) (by ring) rfl

theorem OrderReductionHypotheses.powBoundInProof_1507 [CharZero F] (H : OrderReductionHypotheses w δ) {g h a b c a' b' c' : F} (hg : ProjectiveVarietiesCondition_5 w t g g a b c)
    (hh : ProjectiveVarietiesCondition_5 w t h h a' b' c') :
    w (Q δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^ 2)))
        * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b *
        b')))) - g ^ 2 * Q δ t h a' b' c' - h ^ 2 * Q δ t g a b c -
      ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤ w (2 * (g * h) ^ 2) := by
  have hGDivisibility := H.sizeLePow_4 hg
  have hMvPolynomialIdentity_7 := H.sizeLePow_4 hh
  have hE : w ((δ (g * h) - g * δ h - h * δ g) / 2) ≤ w (g * h) := H.mulMemOfReal (H.mulBoundInProof_3 g h)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  set elimInProof_4 := X δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^
      2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b
      * b'))))
  set valuationCondition_97 := X δ t g a b c
  set ratFuncSubmodule_2 := X δ t h a' b' c'
  set matrixInProof_97 := (δ (g * h) - g * δ h - h * δ g) / 2 with rEPred_3
  have hZImpl : subringInProof_5 w (g * h) (elimInProof_4 - (g * ratFuncSubmodule_2 + h * valuationCondition_97 + matrixInProof_97)) := by
    have e : elimInProof_4 - (g * ratFuncSubmodule_2 + h * valuationCondition_97 + matrixInProof_97) =
        2 * (t * a * b * a' * b' + t * a * b * a' * b') +
        (-a * a' + t * b * b') * (δ (a * a') - a * δ a' - a' * δ a) +
        (t * a * a' - t ^ 2 * b * b') * (δ (b * b') - b * δ b' - b' * δ b) +
        (-a * a' - t * b * b') * (δ (t * (b * b')) - t * δ (b * b') - (b * b') * δ t) +
        (-a * a' - t * b * b') * (δ ((a * a') + (t * (b * b'))) - δ (a * a') - δ (t * (b * b'))) +
        (-t * a * b' - t * b * a') * (δ (a * b') - a * δ b' - b' * δ a) +
        (-t * a * b' - t * b * a') * (δ (b * a') - b * δ a' - a' * δ b) +
        (-t * a * b' - t * b * a') * (δ ((a * b') + (b * a')) - δ (a * b') - δ (b * a')) +
        (-c') * (δ (a ^ 2) - 2 * a * δ a) +
        (-t * c') * (δ (b ^ 2) - 2 * b * δ b) +
        (-c') * (δ (t * (b ^ 2)) - t * δ (b ^ 2) - (b ^ 2) * δ t) +
        (-c') * (δ ((a ^ 2) + (t * (b ^ 2))) - δ (a ^ 2) - δ (t * (b ^ 2))) +
        (-1) * (δ (((a ^ 2) + (t * (b ^ 2))) * c') - ((a ^ 2) + (t * (b ^ 2))) * δ c' - c' * δ ((a ^
            2) + (t * (b ^ 2)))) +
        (-c) * (δ (a' ^ 2) - 2 * a' * δ a') +
        (-t * c) * (δ (b' ^ 2) - 2 * b' * δ b') +
        (-c) * (δ (t * (b' ^ 2)) - t * δ (b' ^ 2) - (b' ^ 2) * δ t) +
        (-c) * (δ ((a' ^ 2) + (t * (b' ^ 2))) - δ (a' ^ 2) - δ (t * (b' ^ 2))) +
        (-1) * (δ (c * ((a' ^ 2) + (t * (b' ^ 2)))) - c * δ ((a' ^ 2) + (t * (b' ^ 2))) - ((a' ^ 2)
            + (t * (b' ^ 2))) * δ c) +
        (-1) * (δ ((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) - δ (((a ^
            2) + (t * (b ^ 2))) * c') - δ (c * ((a' ^ 2) + (t * (b' ^ 2))))) +
        (-1 - 1) * (δ (c * c') - c * δ c' - c' * δ c) +
        (t * a * b * a' * b' - c * c') * (δ 2 - 2) +
        (-1) * (δ (2 * (c * c')) - 2 * δ (c * c') - (c * c') * δ 2) +
        (-1) * (δ (((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c
            * c'))) - δ ((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) - δ
            (2 * (c * c'))) +
        (b * b' + b * b') * (δ (t * (a * a')) - t * δ (a * a') - (a * a') * δ t) +
        (1 + 1) * (δ ((t * (a * a')) * (b * b')) - (t * (a * a')) * δ (b * b') - (b * b') * δ (t *
            (a * a'))) +
        (1) * (δ (2 * ((t * (a * a')) * (b * b'))) - 2 * δ ((t * (a * a')) * (b * b')) - ((t * (a *
            a')) * (b * b')) * δ 2) +
        (1) * (δ (((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c *
            c'))) - δ ((((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2
            * (c * c'))) - (2 * ((t * (a * a')) * (b * b')))) - δ (2 * ((t * (a * a')) * (b * b'))))
            := by
      simp only [elimInProof_4, valuationCondition_97, ratFuncSubmodule_2, X, rEPred_3]; rw [hg', hh']; ring
    rw [e]
    repeat' refine subringInProof_5.add ?_ ?_
    · exact H.subringInProof_211 (powBoundInProof_986 (finsuppLeN (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (add_memInProof (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb) ha')
        hb') (by ring) (by ring))) (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.subringInProof_483 (powBoundInProof_986 (finsuppLeN (show w ((-(a ^ 2 * a' ^ 2)) + (t * a * b * a' * b')) ≤ w (g * h)
        from (add_memInProof (sizeLePow_12 (heightIffHeight (x := a ^ 2 * a' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha ha) ha')
        ha') (by ring) (by ring)))) (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.subringInProof_483 (powBoundInProof_986 (finsuppLeN (show w ((t * a * b * a' * b') + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w (g
        * h) from (add_memInProof (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb)
        ha') hb') (by ring) (by ring))) (sizeLePow_12 (heightIffHeight (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g * h)
        (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hb hb) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.subringInProof_483 (powBoundInProof_986 (finsuppLeN (show w ((-(t * a * b * a' * b')) + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w
        (g * h) from (add_memInProof (sizeLePow_12 (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4
        ha hb) ha') hb') (by ring) (by ring)))) (sizeLePow_12 (heightIffHeight (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g
        * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hb hb) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.subringInProof_426 (powBoundInProof_986 (finsuppLeN (show w ((-(a ^ 2 * a' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g * h)
        from (add_memInProof (sizeLePow_12 (heightIffHeight (x := a ^ 2 * a' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha ha) ha')
        ha') (by ring) (by ring)))) (sizeLePow_12 (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4
        (ofRealIdentity_4 (ofRealIdentity_4 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl)) (powBoundInProof_986 (finsuppLeN (show w ((-(t
        * a * b * a' * b')) + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w (g * h) from (add_memInProof (sizeLePow_12 (heightIffHeight
        (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb) ha') hb') (by ring) (by
        ring)))) (sizeLePow_12 (heightIffHeight (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hb hb)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.subringInProof_483 (powBoundInProof_986 (finsuppLeN (show w ((-(t * a ^ 2 * b' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g
        * h) from (add_memInProof (sizeLePow_12 (heightIffHeight (x := t * a ^ 2 * b' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha
        ha) hb') hb') (by ring) (by ring)))) (sizeLePow_12 (heightIffHeight (x := t * a * b * a' * b') (y := g * h)
        (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.subringInProof_483 (powBoundInProof_986 (finsuppLeN (show w ((-(t * a * b * a' * b')) + (-(t * b ^ 2 * a' ^ 2))) ≤ w (g
        * h) from (add_memInProof (sizeLePow_12 (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha
        hb) ha') hb') (by ring) (by ring)))) (sizeLePow_12 (heightIffHeight (x := t * b ^ 2 * a' ^ 2) (y := g * h)
        (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hb hb) ha') ha') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.subringInProof_426 (powBoundInProof_986 (finsuppLeN (show w ((-(t * a ^ 2 * b' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g
        * h) from (add_memInProof (sizeLePow_12 (heightIffHeight (x := t * a ^ 2 * b' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha
        ha) hb') hb') (by ring) (by ring)))) (sizeLePow_12 (heightIffHeight (x := t * a * b * a' * b') (y := g * h)
        (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl)) (powBoundInProof_986 (finsuppLeN (show
        w ((-(t * a * b * a' * b')) + (-(t * b ^ 2 * a' ^ 2))) ≤ w (g * h) from (add_memInProof (sizeLePow_12
        (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb) ha') hb') (by ring)
        (by ring)))) (sizeLePow_12 (heightIffHeight (x := t * b ^ 2 * a' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hb hb)
        ha') ha') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.subringInProof_354 (powBoundInProof_986 (finsuppLeN (show w ((-(a ^ 2 * c'))) ≤ w (g * h) from (sizeLePow_12 (heightIffHeight (x := a ^
        2 * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.subringInProof_354 (powBoundInProof_986 (finsuppLeN (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (sizeLePow_12 (heightIffHeight (x :=
        t * b ^ 2 * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.subringInProof_483 (powBoundInProof_986 (finsuppLeN (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (sizeLePow_12 (heightIffHeight (x :=
        t * b ^ 2 * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.subringInProof_426 (powBoundInProof_986 (finsuppLeN (show w ((-(a ^ 2 * c'))) ≤ w (g * h) from (sizeLePow_12 (heightIffHeight (x := a ^
        2 * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl)) (powBoundInProof_986 (finsuppLeN (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (sizeLePow_12 (heightIffHeight (x := t * b
        ^ 2 * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hb hb) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.subringInProof_483 (powBoundInProof_986 (finsuppLeN (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c'))) ≤ w (g * h) from
        (add_memInProof (sizeLePow_12 (heightIffHeight (x := a ^ 2 * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha ha) hc') hc') (by
        ring) (by ring)))) (sizeLePow_12 (heightIffHeight (x := t * b ^ 2 * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.subringInProof_354 (powBoundInProof_986 (finsuppLeN (show w ((-(c * a' ^ 2))) ≤ w (g * h) from (sizeLePow_12 (heightIffHeight (x := c *
        a' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.subringInProof_354 (powBoundInProof_986 (finsuppLeN (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (sizeLePow_12 (heightIffHeight (x :=
        t * c * b' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.subringInProof_483 (powBoundInProof_986 (finsuppLeN (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (sizeLePow_12 (heightIffHeight (x :=
        t * c * b' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.subringInProof_426 (powBoundInProof_986 (finsuppLeN (show w ((-(c * a' ^ 2))) ≤ w (g * h) from (sizeLePow_12 (heightIffHeight (x := c *
        a' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl)) (powBoundInProof_986 (finsuppLeN (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (sizeLePow_12 (heightIffHeight (x := t * c
        * b' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) hb') hb') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.subringInProof_483 (powBoundInProof_986 (finsuppLeN (show w ((-(c * a' ^ 2)) + (-(t * c * b' ^ 2))) ≤ w (g * h) from
        (add_memInProof (sizeLePow_12 (heightIffHeight (x := c * a' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) ha') ha') (by
        ring) (by ring)))) (sizeLePow_12 (heightIffHeight (x := t * c * b' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.subringInProof_426 (powBoundInProof_986 (finsuppLeN (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c'))) ≤ w (g * h) from
        (add_memInProof (sizeLePow_12 (heightIffHeight (x := a ^ 2 * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha ha) hc') hc') (by
        ring) (by ring)))) (sizeLePow_12 (heightIffHeight (x := t * b ^ 2 * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl)) (powBoundInProof_986 (finsuppLeN (show w ((-(c * a' ^ 2)) +
        (-(t * c * b' ^ 2))) ≤ w (g * h) from (add_memInProof (sizeLePow_12 (heightIffHeight (x := c * a' ^ 2) (y := g * h)
        (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) ha') ha') (by ring) (by ring)))) (sizeLePow_12 (heightIffHeight (x := t * c * b' ^
        2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.subringInProof_483 (powBoundInProof_986 (finsuppLeN (show w ((-(c * c')) + (-(c * c'))) ≤ w (g * h) from (add_memInProof (sizeLePow_12
        (heightIffHeight (x := c * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) hc') hc') (by ring) (by ring))))
        (sizeLePow_12 (heightIffHeight (x := c * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.subringInProof_411 (powBoundInProof_986 (finsuppLeN (show w ((t * a * b * a' * b') + (-(c * c'))) ≤ w (g * h) from
        (add_memInProof (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb) ha') hb') (by
        ring) (by ring))) (sizeLePow_12 (heightIffHeight (x := c * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) hc')
        hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.subringInProof_483 (powBoundInProof_986 (finsuppLeN (show w ((-(c * c')) + (-(c * c'))) ≤ w (g * h) from (add_memInProof (sizeLePow_12
        (heightIffHeight (x := c * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) hc') hc') (by ring) (by ring))))
        (sizeLePow_12 (heightIffHeight (x := c * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.subringInProof_426 (powBoundInProof_986 (finsuppLeN (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c')) + (-(c * a' ^ 2)) +
        (-(t * c * b' ^ 2))) ≤ w (g * h) from (add_memInProof (add_memInProof (add_memInProof (sizeLePow_12 (heightIffHeight (x := a ^ 2 *
        c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha ha) hc') hc') (by ring) (by ring)))) (sizeLePow_12 (heightIffHeight (x
        := t * b ^ 2 * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hb hb) hc') hc') (by ring) (by ring)))))
        (sizeLePow_12 (heightIffHeight (x := c * a' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) ha') ha') (by ring)
        (by ring))))) (sizeLePow_12 (heightIffHeight (x := t * c * b' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc) hb')
        hb') (by ring) (by ring)))))) (by ring) rfl)) (powBoundInProof_986 (finsuppLeN (show w ((-(c * c')) + (-(c *
        c'))) ≤ w (g * h) from (add_memInProof (sizeLePow_12 (heightIffHeight (x := c * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc
        hc) hc') hc') (by ring) (by ring)))) (sizeLePow_12 (heightIffHeight (x := c * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4
        (ofRealIdentity_4 hc hc) hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.subringInProof_483 (powBoundInProof_986 (finsuppLeN (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (add_memInProof (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb) ha')
        hb') (by ring) (by ring))) (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.subringInProof_483 (powBoundInProof_986 (finsuppLeN (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (add_memInProof (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb) ha')
        hb') (by ring) (by ring))) (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.subringInProof_483 (powBoundInProof_986 (finsuppLeN (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (add_memInProof (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb) ha')
        hb') (by ring) (by ring))) (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.subringInProof_358 (powBoundInProof_986 (finsuppLeN (show w ((a ^ 2 * c') + (-(t * a * b * a' * b')) + (-(t * a * b * a'
        * b')) + (t * b ^ 2 * c') + (c * a' ^ 2) + (t * c * b' ^ 2) + (c * c') + (c * c')) ≤ w (g *
        h) from (add_memInProof (add_memInProof (add_memInProof (add_memInProof (add_memInProof (add_memInProof (add_memInProof (heightIffHeight (x := a ^ 2 * c') (y
        := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha ha) hc') hc') (by ring) (by ring))) (sizeLePow_12 (heightIffHeight (x := t * a
        * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb) ha') hb') (by ring) (by ring)))))
        (sizeLePow_12 (heightIffHeight (x := t * a * b * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb) ha') hb') (by
        ring) (by ring))))) (heightIffHeight (x := t * b ^ 2 * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hb hb) hc')
        hc') (by ring) (by ring)))) (heightIffHeight (x := c * a' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 hc hc)
        ha') ha') (by ring) (by ring)))) (heightIffHeight (x := t * c * b' ^ 2) (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4
        hc hc) hb') hb') (by ring) (by ring)))) (heightIffHeight (x := c * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4
        hc hc) hc') hc') (by ring) (by ring)))) (heightIffHeight (x := c * c') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4
        hc hc) hc') hc') (by ring) (by ring))))) (by ring) rfl)) (powBoundInProof_986 (finsuppLeN (show w ((t * a * b *
        a' * b') + (t * a * b * a' * b')) ≤ w (g * h) from (add_memInProof (heightIffHeight (x := t * a * b * a' * b')
        (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb) ha') hb') (by ring) (by ring))) (heightIffHeight (x := t * a * b
        * a' * b') (y := g * h) (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (ofRealIdentity_4 ha hb) ha') hb') (by ring) (by ring))))) (by ring)
        rfl))
  have hY : w (g * ratFuncSubmodule_2 + h * valuationCondition_97 + matrixInProof_97) ≤ w (g * h) :=
    add_memInProof (add_memInProof (ofRealIdentity_4 le_rfl hMvPolynomialIdentity_7) (finsuppLeN (ofRealIdentity_4 (le_refl (w h)) hGDivisibility) rfl (by ring))) hE
  have hZ1 := subringInProof_5.le H hZImpl
  have e0 : Q δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^
      2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b
      * b')))) - g ^ 2 * Q δ t h a' b' c' - h ^ 2 * Q δ t g a b c -
      matrixInProof_97 ^ 2 = (((a * a') + (t * (b * b'))) ^ 2 * t * ((a * b') + (b * a')) ^ 2 + elimInProof_4 ^ 2) - g ^ 2 *
          (a' ^ 2 * t * b' ^ 2 + ratFuncSubmodule_2 ^ 2) -
      h ^ 2 * (a ^ 2 * t * b ^ 2 + valuationCondition_97 ^ 2) - matrixInProof_97 ^ 2 := rfl
  have e : (((a * a') + (t * (b * b'))) ^ 2 * t * ((a * b') + (b * a')) ^ 2 + elimInProof_4 ^ 2) - g ^ 2 * (a'
      ^ 2 * t * b' ^ 2 + ratFuncSubmodule_2 ^ 2) -
      h ^ 2 * (a ^ 2 * t * b ^ 2 + valuationCondition_97 ^ 2) - matrixInProof_97 ^ 2 = (elimInProof_4 - (g * ratFuncSubmodule_2 + h * valuationCondition_97 + matrixInProof_97)) ^ 2 +
      2 * ((g * ratFuncSubmodule_2 + h * valuationCondition_97 + matrixInProof_97) * (elimInProof_4 - (g * ratFuncSubmodule_2 + h * valuationCondition_97 + matrixInProof_97))) + 2 * (g * ratFuncSubmodule_2 * (h * valuationCondition_97) + g * ratFuncSubmodule_2
          * matrixInProof_97 + h * valuationCondition_97 * matrixInProof_97) +
      2 * (t * a ^ 3 * b * a' ^ 3 * b' + t ^ 2 * a ^ 3 * b * a' * b' ^ 3 - t * a ^ 2 * b ^ 2 * a' ^
          2 * c' - t * a ^ 2 * b ^ 2 * a' ^ 2 * c' - t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c' - t ^ 2 * a
          ^ 2 * b ^ 2 * b' ^ 2 * c' - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 * b ^ 2 * c' ^ 2 - t *
          a ^ 2 * c * a' ^ 2 * b' ^ 2 - t * a ^ 2 * c * a' ^ 2 * b' ^ 2 + t ^ 2 * a * b ^ 3 * a' ^ 3
          * b' + t ^ 3 * a * b ^ 3 * a' * b' ^ 3 - t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2 - t ^ 2 * b ^
          2 * c * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2) := by
    linear_combination (-(g + (a ^ 2 + t * b ^ 2 + 2 * c)) * (a' ^ 2 * t * b' ^ 2)) * hg' +
      (-(h + (a' ^ 2 + t * b' ^ 2 + 2 * c')) * (a ^ 2 * t * b ^ 2)) * hh'
  rw [e0, e]
  refine add_memInProof (add_memInProof (add_memInProof hZImpl ?_) ?_) ?_
  · exact ofRealIdentity_4 le_rfl (finsuppLeN (ofRealIdentity_4 hY hZ1) rfl (by ring))
  · refine ofRealIdentity_4 le_rfl (add_memInProof (add_memInProof ?_ ?_) ?_)
    · exact finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (le_refl (w g)) hMvPolynomialIdentity_7) (ofRealIdentity_4 (le_refl (w h)) hGDivisibility)) rfl (by ring)
    · exact finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (le_refl (w g)) hMvPolynomialIdentity_7) hE) rfl (by ring)
    · exact finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 (le_refl (w h)) hGDivisibility) hE) rfl (by ring)
  · exact ofRealIdentity_4 le_rfl (powBoundInProof_71 ha hb hc ha' hb' hc')

end
end charZeroCharZeroOfInjectiveAlgebra_33
namespace charZeroCharZeroOfInjectiveAlgebra_33
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem OrderReductionHypotheses.hgHh (H : OrderReductionHypotheses w δ) {g h a b c a' b' c' : F} (hg : ProjectiveVarietiesCondition_5 w t g g a b c)
    (hh : ProjectiveVarietiesCondition_5 w t h h a' b' c') : ProjectiveVarietiesCondition_5 w t (g * h) (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b
        * a')) ((((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c *
        c'))) - (2 * ((t * (a * a')) * (b * b')))) := by
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  refine ⟨by rw [hg', hh']; ring, ?_, ?_, ?_⟩
  · obtain ⟨s, h1, h2, hs⟩ := valuationDistinct_3 (w := w) (a * a') (t * (b * b'))
    refine (powBoundInProof_986 (add_memInProof h1 h2)).trans ?_
    rcases hs with rfl | rfl
    · exact finsuppLeN (ofRealIdentity_4 ha ha') (by ring) rfl
    · exact finsuppLeN (ofRealIdentity_4 hb hb') (by ring) rfl
  · obtain ⟨s, h1, h2, hs⟩ := valuationDistinct_3 (w := w) (a * b') (b * a')
    refine (ofRealIdentity_4 (le_refl (w t)) (powBoundInProof_986 (add_memInProof h1 h2))).trans ?_
    rcases hs with rfl | rfl
    · exact finsuppLeN (ofRealIdentity_4 ha hb') (by ring) rfl
    · exact finsuppLeN (ofRealIdentity_4 hb ha') (by ring) (by ring)
  · have hK : w ((t * (a * a')) * (b * b')) ≤ w (g * h) :=
      heightIffHeight (finsuppLeN (ofRealIdentity_4 (ofRealIdentity_4 ha ha') (ofRealIdentity_4 hb hb')) (by ring) (by ring))
    exact Valuation.map_sub_le w (add_memInProof (add_memInProof (ofRealIdentity_4 (add_memInProof ha hb) hc')
      (finsuppLeN (ofRealIdentity_4 hc (add_memInProof ha' hb')) rfl rfl)) (H.evalNeTop (ofRealIdentity_4 hc hc'))) (H.evalNeTop hK)

end
end charZeroCharZeroOfInjectiveAlgebra_33

theorem charZeroCharZeroOfInjectiveAlgebra_33 : AevalIdentityCondition_3 := by
  intro K F _ _ _ _ _ w δ t A B C hw hap hodd hdec hSecondIdentity
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : ((2 : ℕ) : F) = 2 := by norm_num
  have H : charZeroCharZeroOfInjectiveAlgebra_33.OrderReductionHypotheses w δ :=
    { two := two_ne_zero
      small := hw
      add := fun x y => by have := hap.add x y; rwa [h2] at this
      mul := fun x y => by have := hap.mul x y; rwa [h2] at this
      prime := by have := hap.prime; rwa [h2] at this }
  have hd : ∀ g, charZeroCharZeroOfInjectiveAlgebra_33.ProjectiveVarietiesCondition_5 w t g g (A g) (B g) (C g) :=
    fun g => ⟨hdec g, (hSecondIdentity g).1, (hSecondIdentity g).2.1, (hSecondIdentity g).2.2⟩
  refine ⟨fun g => ?_, fun g h => ?_, fun g h => ?_⟩
  · rw [← map_pow]
    exact charZeroCharZeroOfInjectiveAlgebra_33.add_memInProof (charZeroCharZeroOfInjectiveAlgebra_33.finsuppLeN (charZeroCharZeroOfInjectiveAlgebra_33.ofRealIdentity_4 (hd g).2.1 (hd g).2.2.1)
      (by ring) (by ring)) (charZeroCharZeroOfInjectiveAlgebra_33.powBoundInProof_986 (H.sizeLePow_4 (hd g)))
  · obtain ⟨r, hgr, hLe_88, hr⟩ := charZeroCharZeroOfInjectiveAlgebra_33.valuationDistinct_3 (w := w) g h
    have hs := H.haHb_4 ((hd g).mono hgr) ((hd h).mono hLe_88)
    have e1 := H.toPIdentity hodd hs ((hd (g + h)).mono (charZeroCharZeroOfInjectiveAlgebra_33.add_memInProof hgr hLe_88))
    have e2 := H.powBoundInProof_1868 ((hd g).mono hgr) ((hd h).mono hLe_88) hgr hLe_88
    have hle : w (2 * r ^ 2) ≤ w 2 * max (w g) (w h) ^ 2 := by
      rw [map_mul, map_pow]
      rcases hr with rfl | rfl
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2))
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2))
    refine le_trans ?_ hle
    refine charZeroCharZeroOfInjectiveAlgebra_33.finsuppLeN (charZeroCharZeroOfInjectiveAlgebra_33.add_memInProof e1 e2) ?_ rfl
    simp only [lift, charZeroCharZeroOfInjectiveAlgebra_33.Q, charZeroCharZeroOfInjectiveAlgebra_33.X]; ring
  · have e1 := H.toPIdentity hodd (H.hgHh (hd g) (hd h)) (hd (g * h))
    have e2 := H.powBoundInProof_1507 (hd g) (hd h)
    have hle : w (2 * (g * h) ^ 2) = w 2 * (w g * w h) ^ 2 := by
      rw [map_mul, map_pow, map_mul]
    rw [← hle]
    refine charZeroCharZeroOfInjectiveAlgebra_33.finsuppLeN (charZeroCharZeroOfInjectiveAlgebra_33.add_memInProof e1 e2) ?_ rfl
    simp only [lift, charZeroCharZeroOfInjectiveAlgebra_33.Q, charZeroCharZeroOfInjectiveAlgebra_33.X]; ring

end Arithmetic.LevelSeven
