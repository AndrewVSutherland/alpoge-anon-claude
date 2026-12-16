import P.DiophantineApplications.FourTermFunctionFields.ArithmeticCondition2
import P.DiophantineApplications.FourTermFunctionFields.SubringIdentity

namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F}
  {u : Fin 4 → F}

theorem nonnegativeMaxLtIff (hu : ∀ i, u i ≠ 0) (σ : Equiv.Perm (Fin 4)) (h : pairedWronskianRatio D w (u ∘ σ) < maxWronskianRatio D w u) : NonnegativeMaxNonnegativeCondition D w u := by
  rw [pairedWronskianRatio, unfoldValuationEq, unfoldValuationEq, max_lt_iff] at h
  have p : ∀ a b, (a = σ 0 ∧ b = σ 1 ∨ a = σ 1 ∧ b = σ 0) ∨ a = σ 2 ∧ b = σ 3 ∨ a = σ 3 ∧ b = σ 2 →
      pp D w u a b < maxWronskianRatio D w u := by
    rintro a b ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h.1, (unfoldSubringIdentityEq w hu _ _).trans_lt h.1, h.2, (unfoldSubringIdentityEq w hu _ _).trans_lt h.2]
  obtain ⟨i, c⟩ := (by decide : ∀ σ : Equiv.Perm (Fin 4), ∃ i : Fin 3, ∀ a b,
    a = Equiv.swap 1 i.succ 0 ∧ b = Equiv.swap 1 i.succ 1 ∨ a = Equiv.swap 1 i.succ 2 ∧ b = Equiv.swap 1 i.succ 3 →
      (a = σ 0 ∧ b = σ 1 ∨ a = σ 1 ∧ b = σ 0) ∨ a = σ 2 ∧ b = σ 3 ∨ a = σ 3 ∧ b = σ 2) σ
  exact ⟨i, by
    rw [toFunInvFun, pairedWronskianRatio, unfoldValuationEq, unfoldValuationEq]; exact max_lt (p _ _ (c _ _ (.inl ⟨rfl, rfl⟩))) (p _ _ (c _ _ (.inr ⟨rfl, rfl⟩)))⟩

theorem nonnegativeStrictBound_5 (s : SubMatrixRelEqCases D u) (analyticAtInProof : w (u 0) < maxCoordinateValuation w u) (l1 : w (u 1) < maxCoordinateValuation w u) : pairedWronskianRatio D w u < maxWronskianRatio D w u := by
  obtain ⟨-, -, primrecGtUnpair, wittVector⟩ := (maxIdentityTransEqLt s (w.map_add_lt analyticAtInProof l1)).resolve_left fun c => analyticAtInProof.ne c.1
  have v2 := s.ne 2; have v3 := s.ne 3
  obtain ⟨oneMemPow, powBoundInProof⟩ := s.subringIdentityIdentity_17
  obtain ⟨i, j, n, -, e, n0⟩ := existsExistsMemEqSupUniv_3 s w
  have key : ∀ (c x y f : F) k, w x ≤ w y → c * y ^ 7 = f * analyticAtIdentity D u k 3 3 → w f < 1 → w (c * x ^ 7) < maxWronskianRatio D w u :=
    fun c x y f k h1 h2 h3 => calc
      _ ≤ w (c * y ^ 7) := by simp only [map_mul, map_pow]; gcongr
      _ ≤ w f * maxWronskianRatio D w u := by rw [h2, map_mul, ← unfoldMapPowEq wittVector]; exact mul_le_mul_right (leSupMemUnivLe_3 _ _ _ _) _
      _ < _ := mul_lt_of_lt_one_left (zero_lt_iff.2 (by rw [e]; simpa using n0)) h3
  have smImpl : ∀ {a b : F}, w a < maxCoordinateValuation w u → w b = maxCoordinateValuation w u → w (a / b) < 1 := fun h c => by
    rwa [map_div₀, c, div_lt_one₀ (zero_le'.trans_lt h)]
  have synthInstanceCheckSynthOrder : ∀ {a : F}, w a < maxCoordinateValuation w u → w ((a / u 2) ^ 6) < 1 := fun h => by
    rw [map_pow]; exact pow_lt_one₀ zero_le' (smImpl h primrecGtUnpair) (by norm_num)
  rw [pairedWronskianRatio, unfoldMapPowEq wittVector, unfoldMapPowEq wittVector, analyticAtIdentity, analyticAtIdentity, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, oneMemPow,
    show subringIdentity D (u 2 / u 3) = -(u 0 * subringIdentity D (u 0 / u 3) / u 2 + u 1 * subringIdentity D (u 1 / u 3) / u 2) by
      rw [← add_div, ← neg_div, eq_div_iff v2]; linear_combination powBoundInProof]
  refine max_lt ((le_max_iff.1 (w.map_sub _ _)).elim (fun h => key _ _ _ _ 0 h ?_ (smImpl l1 wittVector))
    fun h => key _ _ _ _ 1 h ?_ (smImpl analyticAtInProof wittVector)) ((le_max_iff.1 ((w.map_neg _).trans_le (w.map_add _ _))).elim
      (fun h => key _ _ _ _ 0 h ?_ (synthInstanceCheckSynthOrder analyticAtInProof)) fun h => key _ _ _ _ 1 h ?_ (synthInstanceCheckSynthOrder l1)) <;>
    unfold analyticAtIdentity <;> generalize subringIdentity D _ = x <;> field_simp

theorem subLeL (ap : IsHomogeneousSubalgebraCondition 2 w δ) (n2Impl : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {L : Γ}
    (h2 : w (subringIdentity D g) ≤ L) (h3 : w (subringIdentity D h) ≤ L) : w (jjImpl D δ (-g) (-h) - jjImpl D δ g h) ≤ L := by
  have d0 : δ 0 = 0 := by simpa using ap.add 0 0
  have r : ∀ g, g ≠ 0 → w ((δ g + δ (-g)) / (2 * g)) ≤ 1 := fun g hg => by
    have := ap.add g (-g)
    rw [add_neg_cancel, d0, zero_sub, ← neg_add', w.map_neg, w.map_neg, max_self] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [n2Impl, hg])), map_mul]; simpa using this
  rw [show jjImpl D δ (-g) (-h) - jjImpl D δ g h = (δ h + δ (-h)) / (2 * h) * subringIdentity D g - (δ g + δ (-g)) / (2 * g) * subringIdentity D h by
    simp only [jjImpl, symbol, subringIdentity, map_neg]; field_simp; ring]
  refine w.map_sub_le ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' (r h hh)).trans h2, (mul_le_of_le_one_left' (r g hg)).trans h3]

theorem powIdentity_648 (fr : BoundMaxOfFnData w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) {L : Γ} (h2 : w (subringIdentity D g) ≤ L)
    (h3 : w (subringIdentity D h) ≤ L) (lt : L < w (jjImpl D δ g h)) : w (natDegreeIdentity D δ q g h) = w (jjImpl D δ g h) ^ 2 := by
  have b : ∀ a x, a ≠ 0 → w x ≤ L → w (q a / a ^ 2 * x ^ 2) ≤ L ^ 2 := fun a x ha hx => by
    rw [map_mul, map_pow w x]
    refine (mul_le_of_le_one_left' ?_).trans (pow_le_pow_left₀ zero_le' hx 2)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [ha])), map_pow]; exact fr.bound a
  rw [← map_pow, natDegreeIdentity, add_assoc, add_assoc]
  refine w.map_add_eq_of_lt_left (lt_of_le_of_lt (w.map_add_le (b _ _ hg h3) (w.map_add_le (b _ _ hh h2) ?_)) ?_)
  · rw [map_mul, sq]; exact mul_le_mul' h2 h3
  · rw [map_pow]; exact pow_lt_pow_left₀ lt zero_le' two_ne_zero

theorem peel {a b : F} {Y : Γ} (h : w a ≤ Y) (h' : w (a - b) ≤ Y) : w b ≤ Y := by
  simpa using w.map_sub_le h h'

theorem tNeSubringIdentity [CharZero K] (s : SubMatrixRelEqCases D u) (h2 : w 2 < 1) (ap : IsHomogeneousSubalgebraCondition 2 w δ)
    (fr : BoundMaxOfFnData w δ q) (nz : ¬ NonnegativeMaxNonnegativeCondition D w u) (un : ∀ i, w (u i) = maxCoordinateValuation w u)
    (low : ∀ (σ : Equiv.Perm (Fin 4)) E, GamEquivCondition D w δ q (u ∘ σ) E → isUnitIffEval w (u ∘ σ) E ≤ w 2 ^ 49 * dEqAdd D w δ u) :
    ∃ t : F, t ≠ 0 ∧ w t ^ 98 = dEqAdd D w δ u ∧ (∀ i j, w (subringIdentity D (u i / u j)) ≤ w t) ∧ ∀ σ : Equiv.Perm (Fin 4),
      (w (subringIdentity D (u (σ 0) / u (σ 1))) = w t ∨ w (subringIdentity D (u (σ 2) / u (σ 3))) = w t) ∧
      w (prodMemF D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 ∧ size D w δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)) ≤ w t ∧
      size D w δ (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) ≤ w t := by
  have n2Impl : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have inlInr_2 : maxCoordinateValuation w u ≠ 0 := un 0 ▸ (w.ne_zero_iff.2 (s.ne 0))
  have tendstoGtAtTop := fun i j => div_ne_zero (s.ne i) (s.ne j)
  have P : w (∏ i, u i) = maxCoordinateValuation w u ^ 4 := by simp [un]
  have p : ∀ i j, pp D w u i j = w (subringIdentity D (u i / u j)) ^ 7 := fun i j => by
    rw [pp, map_mul, map_mul, un, un, map_pow, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero _ inlInr_2)]
  obtain ⟨a, b, n, hn, e, n0⟩ := existsExistsMemEqSupUniv_3 s w
  rw [← unfoldMapPowEq hn, p] at e
  have t0 : subringIdentity D (u a / u b) ≠ 0 := fun z => n0 (by simp [analyticAtIdentity, z])
  generalize subringIdentity D (u a / u b) = t at e t0
  have hLNonneg : 0 < w t := zero_lt_iff.2 (by simpa)
  have le : ∀ i j, w (subringIdentity D (u i / u j)) ≤ w t := fun i j =>
    le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le' (by rw [← p, ← e]; exact leSupMemUnivLe_3 _ _ _ _)
  have le' : ∀ i j, w (subringIdentity D (-(u i / u j))) ≤ w t := fun i j => by simpa [subringIdentity, neg_div_neg_eq] using le i j
  have H : ∀ σ : Equiv.Perm (Fin 4), w (prodMemF D δ q (u ∘ σ)) ^ 49 ≤ w 2 ^ 49 * dEqAdd D w δ u := fun σ => by
    have := low σ _ (.inr ⟨fun i c => nz (nonnegativeMaxLtIff s.ne (σ * Equiv.swap 1 i.succ)
      (c.1.trans_eq (unfoldProdCongrEq w u (σ * Equiv.swap 1 i.succ)))), .inl ⟨(un _).trans (maxIdentityEq w u σ).symm, rfl⟩⟩)
    rw [prodIdentity_10, map_div₀, map_div₀, map_pow, P, Function.comp_apply, un] at this
    convert this using 1
    field_simp
  have J : ∀ σ : Equiv.Perm (Fin 4), w t < w (jjImpl D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) →
      w (prodMemF D δ q (u ∘ σ)) = w (jjImpl D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ^ 2 := fun σ c => by
    have k := w.map_eq_of_sub_lt ((subLeL ap n2Impl (tendstoGtAtTop _ _) (tendstoGtAtTop _ _) (le _ _) (le _ _)).trans_lt c)
    rw [← k, ← powIdentity_648 fr (neg_ne_zero.2 (tendstoGtAtTop _ _)) (neg_ne_zero.2 (tendstoGtAtTop _ _)) (le' _ _) (le' _ _) (c.trans_eq k.symm)]
    simp only [prodMemF, neg_div, Function.comp_apply]
  have X : w t ^ 98 = dEqAdd D w δ u := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)
    have h := H (Equiv.swap 0 k)
    have j := J (Equiv.swap 0 k)
    rw [dEqAdd, dif_neg nz, hk, e, matrixIdentityEqToP, maxIdentityEq, show ∏ i, (u ∘ Equiv.swap 0 k) i = ∏ i, u i from Equiv.prod_comp _ u,
      map_mul, P, mul_div_cancel_left₀ _ (pow_ne_zero _ inlInr_2), map_pow] at h ⊢
    simp only [Function.comp_apply] at h ⊢
    generalize w (jjImpl D δ _ _) = y at h j ⊢
    rcases le_or_gt y (w t) with c | c
    · rw [max_eq_left (pow_le_pow_left₀ zero_le' c 7), ← pow_mul]
    · rw [j c, max_eq_right (pow_le_pow_left₀ zero_le' c.le 7), ← pow_mul, ← pow_mul] at h
      exact absurd h (not_le.2 (mul_lt_of_lt_one_left (pow_pos (hLNonneg.trans c) _) (pow_lt_one₀ zero_le' h2 (by norm_num))))
  have H2 : ∀ σ : Equiv.Perm (Fin 4), w (prodMemF D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 := fun σ =>
    le_of_pow_le_pow_left₀ (n := 49) (by norm_num) zero_le' (by rw [mul_pow, ← pow_mul, X]; exact H σ)
  have NumberFieldIsCMCondition : ∀ σ : Equiv.Perm (Fin 4), w (jjImpl D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ≤ w t := fun σ =>
    not_lt.1 fun c => absurd ((J σ c).ge.trans (H2 σ)) (not_le.2 ((mul_le_of_le_one_left' h2.le).trans_lt
      (pow_lt_pow_left₀ c zero_le' two_ne_zero)))
  refine ⟨t, t0, X, le, fun σ => ⟨?_, H2 σ, max_le (NumberFieldIsCMCondition σ) (max_le (le _ _) (le _ _)), ?_⟩⟩
  · have := not_lt.1 fun c => nz (nonnegativeMaxLtIff s.ne σ c)
    rw [pairedWronskianRatio, unfoldValuationEq, unfoldValuationEq, p, p, e, le_max_iff] at this
    exact this.imp (fun c => (le _ _).antisymm (le_of_pow_le_pow_left₀ (by norm_num) zero_le' c))
      fun c => (le _ _).antisymm (le_of_pow_le_pow_left₀ (by norm_num) zero_le' c)
  · have := w.map_add_le (subLeL ap n2Impl (tendstoGtAtTop (σ 1) (σ 3)) (tendstoGtAtTop (σ 2) (σ 3)) (le _ _) (le _ _)) (NumberFieldIsCMCondition σ)
    rw [sub_add_cancel] at this
    rw [neg_div, neg_div]
    exact max_le this (max_le (le' _ _) (le' _ _))

theorem tNeEquiv [IsAlgClosed K] [CharZero K] (hK : CenterInvariant) (s : SubMatrixRelEqCases D u) (h2 : w 2 < 1) (ap : IsHomogeneousSubalgebraCondition 2 w δ)
    (fr : BoundMaxOfFnData w δ q) (nz : ¬ NonnegativeMaxNonnegativeCondition D w u) (un : ∀ i, w (u i) = maxCoordinateValuation w u)
    (low : ∀ (σ : Equiv.Perm (Fin 4)) E, GamEquivCondition D w δ q (u ∘ σ) E → isUnitIffEval w (u ∘ σ) E ≤ w 2 ^ 49 * dEqAdd D w δ u) :
    ∃ t : F, t ≠ 0 ∧ w t ^ 98 = dEqAdd D w δ u ∧ ∀ σ : Equiv.Perm (Fin 4), w (subringIdentity D (u (σ 0) / u (σ 1))) = w t ∧
      w (gam D (u ∘ σ)) ≤ w 2 * w t ∧ w (prodMemF D δ q (u ∘ σ)) ≤ w 2 * w t ^ 2 ∧
      size D w δ (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) ≤ w t := by
  obtain ⟨t, t0, X, le, h⟩ := tNeSubringIdentity s h2 ap fr nz un low
  have inlInr_2 : maxCoordinateValuation w u ≠ 0 := un 0 ▸ (w.ne_zero_iff.2 (s.ne 0))
  have hLNonneg : 0 < w t := zero_lt_iff.2 (by simpa)
  have m : ∀ i (τ : Equiv.Perm (Fin 4)), w (u i ^ 2 * prodMemF D δ q (u ∘ τ)) ≤ w 2 * (maxCoordinateValuation w u * w t) ^ 2 := fun i τ => by
    rw [map_mul, map_pow, un, mul_pow, mul_left_comm]; exact mul_le_mul_right (h τ).2.1 _
  have G : ∀ σ : Equiv.Perm (Fin 4), w (subringIdentity D (u (σ 2) / u (σ 3))) *
      w (subringIdentity D (u (σ 0) / u (σ 1)) + subringIdentity D (u (σ 2) / u (σ 3))) ≤ w t * (w 2 * w t) := fun σ => by
    have k := (hK K F D _ (s.cardLeFactorial σ) w δ q h2 ap fr ((un _).trans (maxIdentityEq w u σ).symm)).2
    obtain ⟨τ, t1, t2, t3Impl, univPiFinset⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 1 = σ 0 ∧ τ 2 = σ 2 ∧ τ 3 = σ 3 ∧
        (u ∘ σ) ∘ Equiv.swap 0 1 = u ∘ τ := ⟨σ * Equiv.swap 0 1, rfl, rfl, rfl, rfl⟩
    have a := (h τ).2.2.1
    rw [t1, t2, t3Impl] at a
    rw [univPiFinset, gam] at k
    simp only [Function.comp_apply, map_mul, un] at k
    have b : max (max (maxCoordinateValuation w u * size D w δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))
        (maxCoordinateValuation w u * size D w δ (u (σ 0) / u (σ 3)) (u (σ 2) / u (σ 3)))) (maxCoordinateValuation w u * w (subringIdentity D (u (σ 2) / u (σ 3)))) ≤
        maxCoordinateValuation w u * w t :=
      max_le (max_le (mul_le_mul_right (h σ).2.2.1 _) (mul_le_mul_right a _)) (mul_le_mul_right (le _ _) _)
    have k2Impl := peel (w.map_add_le (m (σ 1) σ) (m (σ 0) τ))
      (k.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le' b 2) _))
    rw [map_mul, map_mul, map_mul, un, un, mul_assoc,
      show w 2 * (maxCoordinateValuation w u * w t) ^ 2 = maxCoordinateValuation w u * maxCoordinateValuation w u * (w t * (w 2 * w t)) by rw [sq]; ac_rfl] at k2Impl
    exact le_of_mul_le_mul_left k2Impl (zero_lt_iff.2 (mul_ne_zero inlInr_2 inlInr_2))
  refine ⟨t, t0, X, fun σ => ?_⟩
  have g : w (subringIdentity D (u (σ 0) / u (σ 1)) + subringIdentity D (u (σ 2) / u (σ 3))) ≤ w 2 * w t := by
    refine le_of_mul_le_mul_left ?_ hLNonneg
    rcases (h σ).1 with c | c
    · obtain ⟨τ, t0, t1, t2, t3Impl⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = σ 2 ∧ τ 1 = σ 3 ∧ τ 2 = σ 0 ∧ τ 3 = σ 1 :=
        ⟨σ * (Equiv.swap 0 2 * Equiv.swap 1 3), rfl, rfl, rfl, rfl⟩
      have := G τ
      rwa [t0, t1, t2, t3Impl, c, add_comm] at this
    · have := G σ
      rwa [c] at this
  refine ⟨(h σ).1.elim id fun c => (withLpIdentity ?_).trans c, g, (h σ).2.1, (h σ).2.2.2⟩
  rw [add_comm, c]; exact g.trans_lt (mul_lt_of_lt_one_left hLNonneg h2)

theorem levelSeven_3 : FourTermFunctionFields.PlaceMaxCondition_2 := by
  rintro ⟨hL, -, hO, hP, -, -, -, -, -, hE⟩ hQ K F _ _ _ _ _ D u s f B hB C ⟨x0, h0⟩
  obtain ⟨⟨⟨X, hX⟩, ty⟩, cardLeIntermediateField⟩ := hQ K F D u s f B hB C
  have sub : ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, FieldCharZeroCharZeroQuotData (C.S x) t := fun x => have ⟨t, h, _⟩ := C.levelSeven x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (smallDualNumberLt _).1 (C.S x).subgroupEquivIdentity h.1
  choose q0 hq using hq
  have low := fun x => (subIffLeExp hL hE s _ (bs x) (hq x) (C.frob x) (ty x) (C.differentiableOnGtFderiv s hB x).some).1
  have dir : ∀ x, ¬ NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u → ∀ d, ¬ NonnegativeMaxNonnegativeCondition D ((C.S x).w d) u := fun x h => by
    by_cases o : ArithmeticLevelSevenCondition (C.S x).finsuppStrictBound u
    · exact (hP K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1
    · exact ((hO K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1).1
  have out := C.cardBound (fun x => ¬ NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u) (fun e e' he h ⟨i, hi⟩ => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    exact dir _ h _ ⟨i, (nonnegativeIff s.ne (fun g hg => (t g (sub _ _ hg)).2.2) _).2 (nonnegativeStrictBound_2 s.ne _ e'.2 _ hi)⟩) h0
  refine ⟨fun x d m i hm hi => ?_, ?_⟩
  · obtain ⟨σ, rfl, rfl⟩ := (by decide : ∀ m i : Fin 4, i ≠ m → ∃ σ : Equiv.Perm (Fin 4), σ 0 = m ∧ σ 1 = i) m i hi
    refine (Finset.le_sup (f := fun i => (C.S x).w d (u i)) (Finset.mem_univ _)).antisymm (not_lt.1 fun c => ?_)
    exact dir x (out x) d (nonnegativeMaxLtIff s.ne σ ((nonnegativeStrictBound_5 (s.cardLeFactorial σ) (hm.trans_eq (maxIdentityEq _ u σ).symm)
      (c.trans_eq (maxIdentityEq _ u σ).symm)).trans_eq (unfoldProdCongrEq _ u σ)))
  obtain ⟨⟨-, -, hK, hU⟩, hS, hC, hN, hA, -⟩ := hL
  have all := fun x un => tNeEquiv hK s (smallDualNumberLt (C.S x)).1 (C.S x).subgroupEquivIdentity (hq x) (out x) un fun σ E hBoundedDegreeIdentity_2 => by
    obtain ⟨d⟩ := C.differentiableOnGtFderiv s hB x
    have subIsSymm := hS K F D u s _ _ _ (smallDualNumberLt (C.S x)).1 (C.S x).subgroupEquivIdentity (hq x)
    obtain ⟨τ, E', e⟩ := (hN K F D u s _ _ _ ((smallDualNumberLt _).2 d) ((C.S x).ap d) (C.frob x d)).1 (σ 0)
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      GamEquivCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(τ, E'), e⟩
    have y := cardLeIntermediateField x d (σ 0)
    rw [normedFieldEqNorm, dif_pos h', prodIdentity_10, h'.choose_spec.1, ← prodIdentity_10] at y
    refine (maxBound_6 _ u σ E h'.choose.2).trans (max_le (subIsSymm.2.1 σ ▸ hA K F D _ (s.cardLeFactorial σ) _ _ _ (bs x) (hq x) (C.frob x) d
      (σ⁻¹ * h'.choose.1) _ _ (by simp [h'.choose_spec.1]) hBoundedDegreeIdentity_2 (by convert h'.choose_spec.2 using 1; ext; simp)) ?_)
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x).finsuppStrictBound _ (C.S x).δ0 (q0 x)).1 fun _ _ => Iff.rfl
    have tendstoGtAtTop := (hS K F D u s _ _ _ ((smallDualNumberLt _).2 d) ((C.S x).ap d) (C.frob x d)).1
    have mulMemToSubmodule := hC K F D u s _ _ _ (bs x) (hq x) (C.frob x) d
    unfold isUnitIffEval at y ⊢
    rw [← map_pow] at y ⊢
    generalize (_ : F) ^ 7 = G at y ⊢
    rcases eq_or_ne G 0 with rfl | n
    · simp
    have n2Impl : (2 : F) ^ 49 ≠ 0 := fun z => n (by rw [← map_pow, z] at y; simpa using y)
    have l := powLePowLeftSuccLeSuccLe (by simpa) y
    rw [← map_pow, mulBoundInProof_5 (by simpa using n2Impl) tendstoGtAtTop, mulMemToSubmodule, (C.S x).size, (C.S x).size,
      ← mulBoundInProof_5 (by simpa using n2Impl) subIsSymm.1, g1, ← map_mul] at l
    rw [g1, ← map_pow, ← map_mul, multiplicativeIff (by simpa) (by rw [map_mul, ← g1]; exact mul_ne_zero (by simpa using n2Impl) subIsSymm.1),
      (C.S x).hPrimrecSuccEqZero, (C.S x).hPrimrecSuccEqZero]
    exact l.lt_or_eq.imp_right fun c => ⟨c, le_rfl⟩
  by_cases ex : ∃ x, ∀ i, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u
  swap
  · exact ⟨1, one_ne_zero, normRightCongrRight, fun x un => absurd ⟨x, un⟩ ex⟩
  obtain ⟨x1, rangeIdentity_18⟩ := ex
  obtain ⟨t1, n1, e1, -⟩ := all x1 rangeIdentity_18
  refine ⟨(C.S x1).finsuppStrictBound t1, by simpa, (C.S x1).hPrimrecSuccEqZero _, fun x un => ?_⟩
  obtain ⟨t, n, e, h⟩ := all x un
  rw [← (pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 (e.trans ((hX x).trans ((hX x1).symm.trans e1.symm)))]
  refine ⟨fun i j c => ?_, (h 1).2.1, fun d i j k c1 c2 c3Impl => ?_⟩
  · obtain ⟨σ, rfl, rfl⟩ := (by decide : ∀ i j : Fin 4, i ≠ j → ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j) i j c
    exact (h σ).1
  · obtain ⟨σ, rfl, rfl, rfl⟩ := (by decide : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ∃ σ : Equiv.Perm (Fin 4), σ 1 = i ∧ σ 2 = j ∧ σ 3 = k) i j k c1 c2 c3Impl
    have a := (hU K F D u s _ _ _ (bs x) (hq x) (C.frob x) d _ _ (div_ne_zero (neg_ne_zero.2 (s.ne (σ 1))) (s.ne (σ 3)))
      (div_ne_zero (neg_ne_zero.2 (s.ne (σ 2))) (s.ne (σ 3)))).trans
      (mul_le_mul_right (pow_le_pow_left₀ zero_le' (h σ).2.2.2 2) _)
    rw [Valuation.map_sub_swap] at a
    exact (peel (h σ).2.2.1 a).trans_lt (mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.2 (by simpa)) 2) (smallDualNumberLt _).1)

end Arithmetic.LevelSeven
