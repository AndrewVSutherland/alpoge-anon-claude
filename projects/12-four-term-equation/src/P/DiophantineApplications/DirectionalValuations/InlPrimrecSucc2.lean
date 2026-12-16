import P.DiophantineApplications.DirectionalValuations.EdgeDir

namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Classical

theorem aLtB {a b c : Γ} (h : (c * a ^ 7) ^ 7 < (c * b ^ 7) ^ 7) : a < b := by
  by_contra hn
  exact absurd h (not_lt.2 (by have := not_lt.1 hn; gcongr))

theorem inlPrimrecSucc : PlaceMaxPermConditionCondition := by
  rintro ⟨⟨⟨hF, -⟩, hS, hC, hN, hA, -⟩, -, -, -, -, hL, transcendentalAlgebraMap_9, hend, hnuImpl, hE⟩ K F _ _ _ _ _ D u s f B hB C
  have n2Impl : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have s0 : ∀ x, (C.S x).finsuppStrictBound 2 < 1 := fun x => by simpa using (C.S x).small
  have s2 : ∀ x d, (C.S x).w d 2 < 1 := fun x d => by
    simpa using DualNumberInProof.eqOrNeZeroLtIffLt (C.S x) d (g := 2) (h := 1) (by simpa using s0 x)
  have bs : ∀ x, ∃ t, FieldCharZeroCharZeroQuotData (C.S x) t := fun x => have ⟨t, h, _⟩ := C.levelSeven x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, BoundMaxOfFnData (C.S x).finsuppStrictBound (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hF K F D u s _ _ t (s0 x) (C.S x).subgroupEquivIdentity h.1
  choose q0 hq using hq
  have sub : ∀ δ q, algebraMapIff D δ u ⊆ univImageUniv D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  obtain ⟨d0⟩ := C.differentiableOnGtFderiv s hB C.root
  have powBoundInProof : ∀ x d, primrecSucc ((C.S x).w d 2) = 0 := fun x d => by simpa [map_ofNat] using (C.S x).const d 2
  obtain ⟨Z, SubalgebraAddBoundMatrixIdentityData, hImageMonoIdentity_2, hZImpl⟩ := C.max (fun e => (C.S e.1).w e.2 2) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨by simpa using n2Impl, by simp only [(C.S x).size]⟩, fun _ => powBoundInProof x⟩)
    (fun e e' he n => C.subLtOne_2 he (sub _ _ (mMemUnivImage (by norm_num) (by simp [rangeEqTop]))) n)
    (fun e => .inr (powBoundInProof _ _).ge) (e0 := ⟨_, d0⟩) (by simpa using n2Impl) trivial
  have tendstoGtAtTop := fun x d => (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1
  have rc := fun x => hC K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
  obtain ⟨X, xNeZeroIsHomogeneousXNotMem, hImageMonoIdentity, hX⟩ := C.max (fun e => dEqAdd D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) u) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨tendstoGtAtTop x d', (rc x d').trans (rc x d).symm⟩, fun h d' => by
      obtain ⟨g, g1, g2, continuousLinearMapInProof⟩ := hL K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
      exact le_antisymm (valueEqZero_106 g1 (fun i => (h i).trans (g2 i)) continuousLinearMapInProof d' ▸ g2 d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨a, -, l, -, h⟩ := C.edge e e' he
      obtain ⟨g, hg, g1, g2⟩ := (hE K F D u s _ _ _ (C.q e.1 e.2)).1 fun g hg => (h g (sub _ _ hg)).2.2
      rw [← a, g1, g2]; exact C.subLtOne_2 he (sub _ _ hg) (g1 ▸ n))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      rintro (⟨R, h1, h2⟩ | ⟨v, idealSpan, normedFieldEqNorm, h1, h2, h3⟩)
      · exact (transcendentalAlgebraMap_9 K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).1
          ⟨R, h1, fun g hg => ⟨(h2 g hg).1, (h2 g hg).2.1, (h2 g hg).2.2.2⟩⟩
      · simpa using hend K F D u s _ _ v 0 1 7 idealSpan (by norm_num) (by norm_num) (by simpa using h1)
          (fun g => (h2 g).1) (f v idealSpan normedFieldEqNorm) fun g hg => h3 g (sub _ _ hg))
    (e0 := ⟨_, d0⟩) (tendstoGtAtTop _ _) trivial
  have subIsSymm := fun x => hS K F D u s _ _ _ (s0 x) (C.S x).subgroupEquivIdentity (hq x)
  have hClosedBallMembership : ∀ x, dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 u = X := fun x => by
    obtain ⟨d⟩ := C.differentiableOnGtFderiv s hB x
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x).finsuppStrictBound _ (C.S x).δ0 (q0 x)).1 fun _ _ => Iff.rfl
    exact aEqB_8 (subIsSymm x).1 xNeZeroIsHomogeneousXNotMem ((rc x d).symm.trans (congrArg logLeNatAbs (hX ⟨x, d⟩))) (by rw [g1, (C.S x).hPrimrecSuccEqZero, hImageMonoIdentity])
  have hZ0 : ∀ x, (C.S x).finsuppStrictBound 2 = Z := fun x => by
    obtain ⟨d⟩ := C.differentiableOnGtFderiv s hB x
    exact aEqB_8 (by simpa using n2Impl) SubalgebraAddBoundMatrixIdentityData (((C.S x).size d 2).symm.trans (congrArg logLeNatAbs (hZImpl ⟨x, d⟩)))
      (by rw [(C.S x).hPrimrecSuccEqZero, hImageMonoIdentity_2])
  set τ := Z ^ 49 * X with hτ
  have mvPowerSeriesConstantCoeff_5 : τ ≠ 0 := mul_ne_zero (pow_ne_zero _ SubalgebraAddBoundMatrixIdentityData) xNeZeroIsHomogeneousXNotMem
  have isBigOInProof_2 : primrecSucc τ = 0 := by rw [primrecSuccIdentity (pow_ne_zero _ SubalgebraAddBoundMatrixIdentityData) xNeZeroIsHomogeneousXNotMem, primrecSuccIdentity_2 SubalgebraAddBoundMatrixIdentityData, hImageMonoIdentity_2, hImageMonoIdentity]; simp
  have hByIdentity_752 : logLeNatAbs τ < logLeNatAbs X := by
    have := s0 C.root
    rw [hZ0, primrecSuccIff SubalgebraAddBoundMatrixIdentityData one_ne_zero, hImageMonoIdentity_2, normRightCongrRight, valueEqZero_15] at this
    rw [mulBoundInProof_5 (pow_ne_zero _ SubalgebraAddBoundMatrixIdentityData) xNeZeroIsHomogeneousXNotMem, subEqCard_2 SubalgebraAddBoundMatrixIdentityData]
    rcases this with h | h
    · push_cast; linarith
    · exact absurd h.2 (lt_irrefl _)
  let val := fun k (e : Σ x, (C.S x).Dir) => normedFieldEqNorm D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) (C.q e.1 e.2) u k
  have form : ∀ k x d, ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧
      GamEquivCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ σ) E ∧ val k ⟨x, d⟩ = isUnitIffEval ((C.S x).w d) (u ∘ σ) E := by
    intro k x d
    obtain ⟨σ, E, h⟩ := (hN K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1 k
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧
      GamEquivCondition D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), h⟩
    exact ⟨_, _, h'.choose_spec.1, h'.choose_spec.2, dif_pos h'⟩
  have vle : ∀ k e, val k e ≤ X := fun k ⟨x, d⟩ => by
    obtain ⟨σ, E, -, h, e⟩ := form k x d
    rw [e, ← hX ⟨x, d⟩, ← (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2.1 σ]
    exact ((hN K F D _ (s.cardLeFactorial σ) _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2 E h).1
  have v2 : ∀ k e e', C.Edge e e' → val k e ≠ 0 →
      val k e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ logLeNatAbs (val k e') = logLeNatAbs (val k e) - l * primrecSucc (val k e) := fun k e e' he n => by
    obtain ⟨a, a', l, -, h⟩ := C.edge e e' he
    rcases (hE K F D u s _ _ _ _).2.2 (fun g hg => (h g hg).2.2) k with z | ⟨g, hg, g1, g2⟩
    · exact absurd z.1 n
    · simp only [val] at n ⊢
      rw [← a, ← a', g1, g2]; exact C.subLtOne_2 he hg (g1 ▸ n)
  have v3 : ∀ k e, (∃ e', C.Edge e e') ∨ 0 ≤ primrecSucc (val k e) := fun k e => (C.kinds e.1 e.2).imp_right <| by
    rintro (h | h)
    · exact (transcendentalAlgebraMap_9 K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).2 h k
    · rcases eq_or_ne (val k e) 0 with z | n
      · rw [z]; simp [primrecSucc]
      · exact (hnuImpl K F D u s _ _ _ (bs _) (hq _) (C.frob _) f e.2 k h n).1
  have factorialBound : ∀ k e, val k e ≠ 0 → logLeNatAbs τ < logLeNatAbs (val k e) → ∃ Y, Y ≠ 0 ∧ primrecSucc Y = 0 ∧ ∀ e, val k e = Y := by
    intro k e n c
    refine C.max (val k) (logLeNatAbs τ < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n c => ?_) (v2 k) (v3 k) n c
    obtain ⟨hValueNonneg_29, subalgebraInProof_4, mvPolynomialInProof, h0⟩ := (hN K F D u s _ _ _ (s0 x) (C.S x).subgroupEquivIdentity (hq x)).1 k
    set a := (∏ i, u i) ^ 2 / u k
    have elimMono : ∀ d, ∃ E, val k ⟨x, d⟩ = (C.S x).w d ((a * E ^ 7) ^ 7) ∧
        ((C.S x).finsuppStrictBound a * (C.S x).finsuppStrictBound (subalgebraInProof_4 - E) ^ 7) ^ 7 ≤ τ := fun d => by
      obtain ⟨σ, E, k1Impl, h, e⟩ := form k x d
      have := hA K F D _ (s.cardLeFactorial hValueNonneg_29) _ _ _ (bs x) (hq x) (C.frob x) d (hValueNonneg_29⁻¹ * σ) subalgebraInProof_4 E (by simp [k1Impl, ← mvPolynomialInProof]) h0
        (by convert h using 1; ext; simp)
      rw [prodIdentity_10, mvPolynomialInProof, (subIsSymm x).2.1, hZ0, hClosedBallMembership] at this
      exact ⟨E, by rw [e, prodIdentity_10, k1Impl]; simp [a], this⟩
    obtain ⟨E, e, le⟩ := elimMono d
    have lt : τ < ((C.S x).finsuppStrictBound a * (C.S x).finsuppStrictBound E ^ 7) ^ 7 := by
      rw [e] at n c
      rw [← map_pow, ← map_mul, ← map_pow, primrecSuccIff mvPowerSeriesConstantCoeff_5 (by simpa using n)]
      exact .inl ((C.S x).size d _ ▸ c)
    rw [← (C.S x).finsuppStrictBound.map_eq_of_sub_lt (aLtB (le.trans_lt lt))] at lt
    have all : ∀ d', val k ⟨x, d'⟩ = (C.S x).w d' ((a * subalgebraInProof_4 ^ 7) ^ 7) := fun d' => by
      obtain ⟨E', e', le'⟩ := elimMono d'
      have := DualNumberInProof.eqOrNeZeroLtIffLt (C.S x) d' (aLtB (le'.trans_lt lt))
      rw [Valuation.map_sub_swap] at this
      rw [e']; simp only [map_pow, map_mul, ((C.S x).w d').map_eq_of_sub_lt this]
    simp only [all] at n ⊢
    exact ⟨fun d' => ⟨by simpa using n, by simp only [(C.S x).size]⟩,
      fun h => valueEqZero_106 ((C.S x).fin _) h ((C.S x).sum _).le⟩
  have low : ∀ k, (∀ e, val k e ≠ 0 → logLeNatAbs (val k e) ≤ logLeNatAbs τ) → ∀ e, val k e ≤ τ := fun k h e => by
    rcases eq_or_ne (val k e) 0 with z | n
    · rw [z]; exact zero_le'
    rw [multiplicativeIff n mvPowerSeriesConstantCoeff_5, isBigOInProof_2]
    refine (h e n).lt_or_eq.imp_right fun c => ⟨c, (v3 k e).elim (fun ⟨e', he⟩ => ?_) id⟩
    obtain ⟨n', l, hl, el⟩ := v2 k e e' he n
    have := h e' n'
    have : (0 : ℝ) ≤ primrecSucc (val k e) := by nlinarith
    exact_mod_cast this
  refine ⟨⟨{k | ∀ e, val k e = X}, ⟨X, hClosedBallMembership⟩, fun x => ⟨fun d => (congrArg primrecSucc (hX ⟨x, d⟩)).trans hImageMonoIdentity, fun k d =>
    ⟨fun h => (h ⟨x, d⟩).trans (hClosedBallMembership x).symm, fun h => ?_⟩⟩⟩, ?_⟩
  · rw [hClosedBallMembership]
    by_cases c : ∀ e, val k e ≠ 0 → logLeNatAbs (val k e) ≤ logLeNatAbs τ
    · exact ⟨τ, isBigOInProof_2, low k c ⟨x, d⟩, (primrecSuccIff mvPowerSeriesConstantCoeff_5 xNeZeroIsHomogeneousXNotMem).2 (.inl hByIdentity_752)⟩
    · push_neg at c
      obtain ⟨e, n, c⟩ := c
      obtain ⟨Y, -, hRatFuncIdentity, hY⟩ := factorialBound k e n c
      exact ⟨Y, hRatFuncIdentity, (hY ⟨x, d⟩).le, lt_of_le_of_ne (hY e ▸ vle k e) fun z => h fun e => (hY e).trans z⟩
  · by_cases c : ∀ k e, val k e ≠ 0 → logLeNatAbs (val k e) ≤ logLeNatAbs τ
    · refine .inr fun x d k => ?_
      rw [show (C.S x).w d 2 = Z from hZImpl ⟨x, d⟩, show dEqAdd D ((C.S x).w d) ((C.S x).δ d) u = X from hX ⟨x, d⟩]
      exact low k (c k) ⟨x, d⟩
    · push_neg at c
      obtain ⟨k, e, n, c⟩ := c
      obtain ⟨Y, ContainsSpecialLinearPtsCondition, hRatFuncIdentity, hY⟩ := factorialBound k e n c
      exact .inl fun x d h => (hnuImpl K F D u s _ _ _ (bs _) (hq _) (C.frob _) f d k h
        (fun z => ContainsSpecialLinearPtsCondition ((hY ⟨x, d⟩).symm.trans z))).2 ((congrArg primrecSucc (hY ⟨x, d⟩)).trans hRatFuncIdentity)

end Arithmetic.LevelSeven
