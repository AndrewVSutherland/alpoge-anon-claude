import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace smoothHypersurfacesEffectiveForm_2

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F)

theorem comapIffValuation_10 {x y : F} {A : Γ} (e : x = y) (h : w y ≤ A) : w x ≤ A := e ▸ h

theorem valuationLtOne_18 {x y : F} {A B : Γ} (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem mulBoundInProof_388 {x y : F} (h2 : (2 : F) ≠ 0) (hx : w x ≤ w 2) (hy : w y ≤ w 2) :
    w (x * y / 2) ≤ w 2 := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 h2), map_mul]
  exact mul_le_mul' hx hy

theorem subIffIdeal (hF : BoundMaxOfFnData w δ q) {h : F} (hh : h ≠ 0) : w (q h / h ^ 2) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 hh)), map_pow]
  exact hF.bound h

theorem mulOneOneMulLe_11 (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b)) :
    w (δ 1) ≤ w 2 := by
  have := hmul 1 1
  simp only [mul_one, one_mul, map_one] at this
  exact comapIffValuation_10 w (by ring) ((Valuation.map_neg w _).trans_le this)

theorem powBoundInProof_77 (hF : BoundMaxOfFnData w δ q) : w (q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2) ≤ w 2 := by
  have := hF.mul 1 1
  simp only [mul_one, one_mul, one_pow, map_one] at this
  exact this

theorem mulLeMax_4 (h2 : (2 : F) ≠ 0)
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : BoundMaxOfFnData w δ q) {g h g' : F} (hg : g ≠ 0) (hh : h ≠ 0) (hg' : g' ≠ 0) :
    w (natDegreeIdentity D δ q (g * g') h - natDegreeIdentity D δ q g h - natDegreeIdentity D δ q g' h) ≤
      w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2 := by
  set S := max (size D w δ g h) (size D w δ g' h) with hS
  have hs1 : max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h))) ≤ S := le_max_left _ _
  have hs2Impl : max (w (jjImpl D δ g' h)) (max (w (subringIdentity D g')) (w (subringIdentity D h))) ≤ S := le_max_right _ _
  have hJImpl : w (jjImpl D δ g h) ≤ S := (le_max_left _ _).trans hs1
  have hJ' : w (jjImpl D δ g' h) ≤ S := (le_max_left _ _).trans hs2Impl
  have ha : w (subringIdentity D g) ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hs1
  have ha' : w (subringIdentity D g') ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hs2Impl
  have hb : w (subringIdentity D h) ≤ S := ((le_max_right _ _).trans (le_max_right _ _)).trans hs1
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (δ (g * g') - g * δ g' - g' * δ g) / (g * g') := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = (q (g * g') - g ^ 2 * q g' - g' ^ 2 * q g -
      ((δ (g * g') - g * δ g' - g' * δ g) / 2) ^ 2) / (g * g') ^ 2 := ⟨_, rfl⟩
  have key : natDegreeIdentity D δ q (g * g') h - natDegreeIdentity D δ q g h - natDegreeIdentity D δ q g' h =
      2 * (jjImpl D δ g h * jjImpl D δ g' h) + ε * ε / 2 * (subringIdentity D h * subringIdentity D h) +
      ε * ((jjImpl D δ g h + jjImpl D δ g' h) * subringIdentity D h) + R * (subringIdentity D h * subringIdentity D h) +
      2 * (q h / h ^ 2 * (subringIdentity D g * subringIdentity D g')) := by
    subst hε hR
    simp only [natDegreeIdentity, jjImpl, symbol, subringIdentity, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  have hSubMemPow : w ε ≤ w 2 := by
    rw [hε, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hg hg')), map_mul]
    exact hmul g g'
  have hR1 : w R ≤ w 2 := by
    rw [hR, map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (pow_ne_zero 2 (mul_ne_zero hg hg'))),
      map_pow, map_mul]
    exact hF.mul g g'
  rw [key, sq S]
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_) ?_
  · exact valuationLtOne_18 w le_rfl (valuationLtOne_18 w hJImpl hJ')
  · exact valuationLtOne_18 w (mulBoundInProof_388 w h2 hSubMemPow hSubMemPow) (valuationLtOne_18 w hb hb)
  · exact valuationLtOne_18 w hSubMemPow (valuationLtOne_18 w (w.map_add_le hJImpl hJ') hb)
  · exact valuationLtOne_18 w hR1 (valuationLtOne_18 w hb hb)
  · simpa only [one_mul] using valuationLtOne_18 w le_rfl (valuationLtOne_18 w (subIffIdeal w δ q hF hh) (valuationLtOne_18 w ha ha'))

theorem subringIdentityBound_25 (h2 : (2 : F) ≠ 0)
    (haddImpl : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b))
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : BoundMaxOfFnData w δ q) {h : F} (hh : h ≠ 0) :
    w (natDegreeIdentity D δ q (-1) h - subringIdentity D h ^ 2) ≤ w 2 * w (subringIdentity D h) ^ 2 := by
  have hd0Impl : δ 0 = 0 := by
    have := haddImpl 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at this
    have h0 := (Valuation.zero_iff w).1 (le_antisymm this zero_le)
    linear_combination -h0
  have hq0Impl : q 0 = 0 := by
    have := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have hd1Impl := mulOneOneMulLe_11 w δ hmul
  have hdm : w (δ (-1)) ≤ w 2 := by
    have := haddImpl 1 (-1)
    simp only [add_neg_cancel, hd0Impl, Valuation.map_neg, map_one, max_self, mul_one] at this
    exact comapIffValuation_10 w (by ring : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1)
      (w.map_sub_le ((Valuation.map_neg w _).trans_le this) hd1Impl)
  have hA1 := hF.add 1 (-1)
  simp only [add_neg_cancel, hd0Impl, hq0Impl, Valuation.map_neg, map_one, max_self, one_pow, mul_one,
    one_mul] at hA1
  have hE : w ((δ (-1) / 2) ^ 2 + q (-1) - 1) ≤ w 2 :=
    comapIffValuation_10 w (by field_simp; ring : (δ (-1) / 2) ^ 2 + q (-1) - 1 =
      -(0 - q 1    - q (-1) - -1 - ((0 - δ 1 - δ (-1)) / 2) ^ 2) +
        (q 1 -     q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2) - δ 1 * δ (-1) / 2)
      (w.map_sub_le (w.map_add_le ((Valuation.map_neg w _).trans_le hA1) (powBoundInProof_77 w δ q hF))
        (mulBoundInProof_388 w h2 hd1Impl hdm))
  have key : natDegreeIdentity D δ q (-1) h - subringIdentity D h ^ 2 =
      ((δ (-1) / 2) ^ 2 + q (-1) - 1) * subringIdentity D h ^ 2 := by
    simp only [natDegreeIdentity, jjImpl, symbol, subringIdentity, map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    ring
  rw [key, map_mul, map_pow]
  exact mul_le_mul' hE le_rfl

theorem subringIdentityBound_18 (hF : BoundMaxOfFnData w δ q) {h : F} (hh : h ≠ 0) :
    w (natDegreeIdentity D δ q h h - subringIdentity D h ^ 2) ≤ w 2 * w (subringIdentity D h) ^ 2 := by
  have key : natDegreeIdentity D δ q h h - subringIdentity D h ^ 2 = 2 * (q h / h ^ 2) * subringIdentity D h ^ 2 := by
    simp only [natDegreeIdentity, jjImpl, symbol, subringIdentity]
    field_simp
    ring
  rw [key, map_mul, map_mul, map_pow]
  exact mul_le_mul' (mul_le_of_le_one_right' (subIffIdeal w δ q hF hh)) le_rfl

theorem subringIdentityLeMax_9 (h2 : (2 : F) ≠ 0)
    (haddImpl : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b))
    (hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b))
    (hF : BoundMaxOfFnData w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) (hh1Impl : w h ≤ 1)
    (hH : w (1 + h) = 1) :
    w ((1 + h) ^ 2 * natDegreeIdentity D δ q g (1 + h) - h ^ 2 * natDegreeIdentity D δ q g h -
      h * subringIdentity D g * (subringIdentity D h - subringIdentity D g)) ≤
      w 2 * max (w (jjImpl D δ g (1 + h))) (w (subringIdentity D g)) * w (subringIdentity D g) := by
  have hH0 : (1 + h) ≠ 0 := by
    intro e; rw [e, map_zero] at hH; exact zero_ne_one hH
  have hd1Impl := mulOneOneMulLe_11 w δ hmul
  have hmax : max (w 1) (w h) = 1 := by rw [map_one]; exact max_eq_left hh1Impl
  have he : w (δ (1 + h) - δ 1 - δ h) ≤ w 2 := by
    have := haddImpl 1 h; rwa [hmax, mul_one] at this
  have hA := hF.add 1 h
  rw [hmax, one_pow, mul_one, one_mul] at hA
  obtain ⟨e, measurableEquivPiFinSuccAbove⟩ : ∃ e, e = δ (1 + h) - δ 1 - δ h := ⟨_, rfl⟩
  obtain ⟨A, toFinsetInProof_2⟩ : ∃ A, A = q (1 + h) - q 1 - q h - h - ((δ (1 + h) - δ 1 - δ h) / 2) ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨B, maxInProof_117⟩ : ∃ B, B = q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2 := ⟨_, rfl⟩
  have key : (1 + h) ^ 2 * natDegreeIdentity D δ q g (1 + h) - h ^ 2 * natDegreeIdentity D δ q g h -
      h * subringIdentity D g * (subringIdentity D h - subringIdentity D g) =
      -((1 + h) * jjImpl D δ g (1 + h) * (δ 1 + e) * subringIdentity D g) +
        (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) * subringIdentity D g ^ 2 := by
    subst measurableEquivPiFinSuccAbove toFinsetInProof_2 maxInProof_117
    simp only [natDegreeIdentity, jjImpl, symbol, subringIdentity, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hde : w (δ 1 + e) ≤ w 2 := w.map_add_le hd1Impl (measurableEquivPiFinSuccAbove ▸ he)
  have h2h : w (2 * h) ≤ w 2 := by rw [map_mul]; exact mul_le_of_le_one_right' hh1Impl
  have hc : w (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) ≤ w 2 :=
    w.map_sub_le (w.map_add_le (w.map_sub_le (toFinsetInProof_2 ▸ hA) (maxInProof_117 ▸ powBoundInProof_77 w δ q hF)) h2h)
      (mulBoundInProof_388 w h2 hd1Impl hde)
  rw [key]
  refine w.map_add_le ((Valuation.map_neg w _).trans_le ?_) ?_
  · calc _ ≤ 1 * max (w (jjImpl D δ g (1 + h))) (w (subringIdentity D g)) * w 2 * w (subringIdentity D g) :=
          valuationLtOne_18 w (valuationLtOne_18 w (valuationLtOne_18 w hH.le (le_max_left _ _)) hde) le_rfl
      _ = _ := by rw [one_mul, mul_comm (max _ _) (w 2)]
  · calc _ = w (A - B + 2 * h - δ 1 * (δ 1 + e) / 2) * (w (subringIdentity D g) * w (subringIdentity D g)) := by
          rw [map_mul, map_pow, sq]
      _ ≤ w 2 * (max (w (jjImpl D δ g (1 + h))) (w (subringIdentity D g)) * w (subringIdentity D g)) :=
          mul_le_mul' hc (mul_le_mul' (le_max_right _ _) le_rfl)
      _ = _ := (mul_assoc _ _ _).symm

end smoothHypersurfacesEffectiveForm_2

theorem smoothHypersurfacesEffectiveForm_2 : ModelCondition := by
  intro K F _ _ _ _ _ D u _ w δ q _ hA hF g h g' hg hh hg'
  have hRootNeValuation : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero (α := K))
    rwa [map_ofNat] at this
  have haddImpl : ∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b) := fun a b => by
    have := hA.add a b; rwa [Nat.cast_ofNat] at this
  have hmul : ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b) := fun a b => by
    have := hA.mul a b; rwa [Nat.cast_ofNat] at this
  exact ⟨smoothHypersurfacesEffectiveForm_2.mulLeMax_4 D w δ q hRootNeValuation hmul hF hg hh hg',
    smoothHypersurfacesEffectiveForm_2.subringIdentityBound_25 D w δ q hRootNeValuation haddImpl hmul hF hh, smoothHypersurfacesEffectiveForm_2.subringIdentityBound_18 D w δ q hF hh,
    fun hh1Impl hH => smoothHypersurfacesEffectiveForm_2.subringIdentityLeMax_9 D w δ q hRootNeValuation haddImpl hmul hF hg hh hh1Impl hH⟩

end Arithmetic.LevelSeven
