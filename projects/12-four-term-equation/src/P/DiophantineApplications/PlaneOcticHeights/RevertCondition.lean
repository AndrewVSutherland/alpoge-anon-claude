import P.DiophantineApplications.PlaneOcticHeights.ExpInjWithZero
import P.DiophantineApplications.PlaneOcticHeights.ArithmeticCondition

noncomputable section

namespace Arithmetic.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

namespace revertInProof

theorem mapSubMapMulGt {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (u : Fin 4 → R) :
    f (planeOctic u) = planeOctic (f ∘ u) := by
  simp only [planeOctic, octicQuartic, Function.comp_apply, map_sub, map_mul, map_add, map_pow, map_ofNat]

theorem powIdentity_174 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    planeOctic (c • u) = c ^ 8 * planeOctic u := by
  simp only [planeOctic, octicQuartic, Pi.smul_apply, smul_eq_mul]
  ring

theorem conjIdentityIdentity_19 {F : Type} [Field F] [CharZero F] (j : Fin 3) :
    {r : F | planeOctic ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ pairSwap j) = 0}.Finite := by
  let V : Fin 4 → Polynomial F := ![Polynomial.C 2, -1, Polynomial.X, -1 - Polynomial.X]
  let p : Polynomial F := planeOctic (V ∘ pairSwap j)
  have logHeightLeFinrank : ∀ r : F, p.eval r = planeOctic ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ pairSwap j) := by
    intro r
    have h := mapSubMapMulGt (Polynomial.evalRingHom r) (V ∘ pairSwap j)
    rw [Polynomial.coe_evalRingHom] at h
    rw [h]
    congr 1
    funext i
    simp only [Function.comp_apply]
    generalize pairSwap j i = k
    fin_cases k <;> simp [V]
  have hp : p ≠ 0 := by
    intro h0
    have h1 := logHeightLeFinrank 1
    rw [h0, Polynomial.eval_zero] at h1
    fin_cases j <;> norm_num [planeOctic, octicQuartic, pairSwap, Equiv.swap_apply_def] at h1
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun r hr => ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, logHeightLeFinrank] at hr ⊢
  exact hr

theorem ptsLeEval {α : Type} (s : Set α) (hs : s.Finite) (f : α → ℝ) :
    ∃ M : ℝ, ∀ x ∈ s, f x ≤ M := by
  obtain ⟨M, hM⟩ := (hs.image f).bddAbove
  exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩

theorem logHeightBound_3 {F : Type} [Field F] [NumberField F] (a : Fin 4 → F) (i j : Fin 4) :
    logHeight₁ (a i / a j) ≤ logHeight a := by
  rw [logHeight₁_div_eq_logHeight]
  have h : ![a i, a j] = a ∘ ![i, j] := by
    funext k
    fin_cases k <;> rfl
  rw [h]
  exact logHeight_comp_le _ _

theorem numberFieldFiniteSetOfPredLog {F : Type} [Field F] [NumberField F]
    (T : Set (Projectivization F (Fin 4 → F))) (B : ℝ)
    (h : ∀ P ∈ T, ∀ i j, logHeight₁ ((P.rep i / P.rep j) ^ 8) ≤ B) : T.Finite := by
  have hR := NumberField.finite_setOfPred_logHeight₁_le F (B / 8)
  have hI : Set.InjOn (fun P : Projectivization F (Fin 4 → F) => fun i j => P.rep i / P.rep j)
      T := by
    intro P _ Q _ hPQ
    obtain ⟨k, hk⟩ : ∃ k, P.rep k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact P.rep_nonzero (funext hc)
    have e : ∀ i, P.rep i / P.rep k = Q.rep i / Q.rep k := fun i => congrFun (congrFun hPQ i) k
    have hk' : Q.rep k ≠ 0 := by
      intro h0
      have h1 := e k
      rw [div_self hk, h0, div_zero] at h1
      exact one_ne_zero h1
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep k / Q.rep k, funext fun i => ?_⟩
    have h1 := e i
    rw [div_eq_div_iff hk hk'] at h1
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hk']
    linear_combination -h1
  have hfin : (Set.pi Set.univ fun _ : Fin 4 => Set.pi Set.univ fun _ : Fin 4 =>
      {x : F | logHeight₁ x ≤ B / 8}).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => hR
  refine Set.Finite.of_finite_image (hfin.subset ?_) hI
  rintro _ ⟨P, hP, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, forall_const]
  intro i j
  have h1 := h P hP i j
  rw [logHeight₁_pow] at h1
  push_cast at h1
  linarith


def NumberFieldIndepConditionCondition_3 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (w : F) : Prop :=
  ∃ n : ℤ, v.valuation F w = WithZero.exp (8 * n)

def RevertCondition {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (w : F) :
    Prop :=
  ∀ v ∉ S, w = 0 ∨ NumberFieldIndepConditionCondition_3 v w

theorem arithmeticLevelSeven_12 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {x : F}
    (hx : x ≠ 0) : NumberFieldIndepConditionCondition_3 v (x ^ 8) := by
  obtain ⟨k, hk⟩ := Arithmetic.LevelSeven.Field.equivIdentityAlgebraMap.valuationEqWithZero_2 v hx
  refine ⟨k, ?_⟩
  rw [map_pow, hk, ← WithZero.exp_nsmul, nsmul_eq_mul]
  norm_cast

theorem valuationMapNeg {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {w : F}
    (h : NumberFieldIndepConditionCondition_3 v w) : NumberFieldIndepConditionCondition_3 v (-w) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [Valuation.map_neg, hn]⟩

theorem mapDivWithZero {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {w w' : F}
    (h : NumberFieldIndepConditionCondition_3 v w) (h' : NumberFieldIndepConditionCondition_3 v w') : NumberFieldIndepConditionCondition_3 v (w / w') := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := h'
  refine ⟨n - m, ?_⟩
  rw [map_div₀, hn, hm, ← WithZero.exp_sub]
  congr 1
  ring

theorem inrInProof_32 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (x : F) :
    RevertCondition S (x ^ 8) := by
  intro v _
  by_cases hx : x = 0
  · left
    rw [hx]
    ring
  · exact Or.inr (arithmeticLevelSeven_12 v hx)

theorem negZeroInr {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} {w : F}
    (h : RevertCondition S w) : RevertCondition S (-w) := by
  intro v hvImpl
  rcases h v hvImpl with h0 | h0
  · left
    rw [h0, neg_zero]
  · exact Or.inr (valuationMapNeg h0)

theorem mulZeroInr {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) {w : F} (h : RevertCondition S w) : RevertCondition S (2 * w) := by
  intro v hvImpl
  rcases h v hvImpl with h0 | ⟨n, hn⟩
  · left
    rw [h0, mul_zero]
  · exact Or.inr ⟨n, by rw [map_mul, h2 v hvImpl, one_mul, hn]⟩

theorem fullInProof_2 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (a : Fin 4 → F) (h : ∀ i, RevertCondition S (a i)) : IsSevenFullOutside S a := by
  intro v hvImpl k hk i
  rw [map_div₀]
  rcases h i v hvImpl with h0 | ⟨n, hn⟩
  · right
    rw [h0, map_zero, zero_div]
    exact zero_le
  rcases h k v hvImpl with h0 | ⟨m, hm⟩
  · right
    rw [h0, map_zero, div_zero]
    exact zero_le
  have hle := hk i
  rw [hn, hm, WithZero.exp_le_exp] at hle
  rw [hn, hm, ← WithZero.exp_sub]
  rcases eq_or_lt_of_le hle with he | hlt
  · left
    rw [he, sub_self, WithZero.exp_zero]
  · right
    rw [WithZero.exp_le_exp]
    omega

theorem arithmeticLevelSeven_33 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (hvImpl : v.valuation F 2 = WithZero.exp (-1 : ℤ)) (g q : F) (hg : g ≠ 0) (hq : NumberFieldIndepConditionCondition_3 v q)
    (h : g ^ 2 = -32 * q) : False := by
  obtain ⟨m, hm⟩ := Arithmetic.LevelSeven.Field.equivIdentityAlgebraMap.valuationEqWithZero_2 v hg
  obtain ⟨n, hn⟩ := hq
  have h32 : (-32 : F) = -(2 ^ 5) := by norm_num
  have h1 := congrArg (fun w => v.valuation F w) h
  rw [map_pow, map_mul, h32, Valuation.map_neg, map_pow, hvImpl, hm, hn, ← WithZero.exp_nsmul,
    ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_inj] at h1
  simp only [nsmul_eq_mul] at h1
  push_cast at h1
  omega

theorem powEqDet {F : Type} [Field F] [NumberField F] (b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (h1 : logHeight₁ (c / b) ≤ B) (h2 : logHeight₁ (d / b) ≤ B) (x y : F)
    (hx : x = b ∨ x = c ∨ x = d) (hy : y = b ∨ y = c ∨ y = d) : logHeight₁ (x / y) ≤ 2 * B := by
  have hinv : ∀ s t : F, logHeight₁ (s / t) = logHeight₁ (t / s) := fun s t => by
    rw [← inv_div, logHeight₁_inv]
  have hcd : logHeight₁ (c / d) ≤ 2 * B := by
    have e : c / d = (c / b) * (d / b)⁻¹ := by field_simp
    rw [e]
    have := logHeight₁_mul_le (c / b) (d / b)⁻¹
    rw [logHeight₁_inv] at this
    linarith
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals first
    | (rw [div_self (by assumption), logHeight₁_one]; linarith)
    | linarith
    | (rw [hinv]; linarith)


theorem powMemAddSubmonoid {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) (B : ℝ)
    (hA : ∀ a : Fin 4 → F, IsNondegenerateZeroSum a → IsSevenFullOutside S a → IsOnOctic a ∨ logHeight a ≤ B)
    (hR : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, planeOctic ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ pairSwap j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B)
    (b c d : F) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hs : b + c + d = 0) (hAddNeZero_7 : b + c ≠ 0)
    (hAddNeZero_6 : b + d ≠ 0) (wbImpl : RevertCondition S b) (analyticAtEqDet : RevertCondition S c) (wd : RevertCondition S d) :
    logHeight₁ (c / b) ≤ B ∧ logHeight₁ (d / b) ≤ B := by
  have hdb : d / b = -1 - c / b := by
    field_simp
    linear_combination hs
  rw [hdb]
  by_cases hq : c = -2 * b ∨ c = b ∨ d = -2 * b ∨ d = b
  · apply hR
    rcases hq with h | h | h | h
    · right; left
      rw [h]
      field_simp
    · left
      rw [h, div_self hb]
    · left
      have e : c = b := by linear_combination hs - h
      rw [e, div_self hb]
    · right; left
      have e : c = -2 * b := by linear_combination hs - h
      rw [e]
      field_simp
  push Not at hq
  obtain ⟨q1Impl, q2Impl, q3Impl, q4Impl⟩ := hq
  let a : Fin 4 → F := ![2 * b, -b, c, d]
  have hP : IsNondegenerateZeroSum a := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.sum_univ_four]
      show 2 * b + -b + c + d = 0
      linear_combination hs
    · intro i
      fin_cases i
      exacts [mul_ne_zero two_ne_zero hb, neg_ne_zero.2 hb, hc, hd]
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd rfl hij
        | (intro h
           simp [a] at h
           first
             | exact hb (by linear_combination h)
             | exact q1Impl (by linear_combination h)
             | exact q2Impl (by linear_combination h)
             | exact q3Impl (by linear_combination h)
             | exact q4Impl (by linear_combination h)
             | exact hb (by linear_combination -h)
             | exact q1Impl (by linear_combination -h)
             | exact q2Impl (by linear_combination -h)
             | exact q3Impl (by linear_combination -h)
             | exact q4Impl (by linear_combination -h)
             | exact hb (by linear_combination hs - h)
)
  have hF : IsSevenFullOutside S a := by
    refine fullInProof_2 S a fun i => ?_
    fin_cases i
    exacts [mulZeroInr h2 wbImpl, negZeroInr wbImpl, analyticAtEqDet, wd]
  rcases hA a hP hF with ⟨j, hj⟩ | hh
  · apply hR
    right; right
    refine ⟨j, ?_⟩
    let V : Fin 4 → F := ![2, -1, c / b, -1 - c / b]
    have hav : a = b • V := by
      funext i
      fin_cases i
      · show 2 * b = b * 2
        ring
      · show -b = b * -1
        ring
      · show c = b * (c / b)
        field_simp
      · show d = b * (-1 - c / b)
        field_simp
        linear_combination hs
    rw [hav] at hj
    have e : planeOctic ((b • V) ∘ pairSwap j) = b ^ 8 * planeOctic (V ∘ pairSwap j) :=
      powIdentity_174 b (V ∘ pairSwap j)
    rw [e] at hj
    exact (mul_eq_zero.1 hj).resolve_left (pow_ne_zero 8 hb)
  · rw [← hdb]
    have e1 : logHeight₁ (c / b) = logHeight₁ (a 2 / a 1) := by
      show _ = logHeight₁ (c / -b)
      rw [div_neg, logHeight₁_neg]
    have e2 : logHeight₁ (d / b) = logHeight₁ (a 3 / a 1) := by
      show _ = logHeight₁ (d / -b)
      rw [div_neg, logHeight₁_neg]
    rw [e1, e2]
    exact ⟨(logHeightBound_3 a 2 1).trans hh, (logHeightBound_3 a 3 1).trans hh⟩

theorem logHeightLeMul {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (h2 : ∀ v ∉ S, v.valuation F 2 = 1) (B : ℝ) (hB : 0 ≤ B)
    (hA : ∀ a : Fin 4 → F, IsNondegenerateZeroSum a → IsSevenFullOutside S a → IsOnOctic a ∨ logHeight a ≤ B)
    (hR : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, planeOctic ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ pairSwap j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B)
    (a : Fin 4 → F) (z : Fin 4) (hz : a z = 0) (hs : ∑ i, a i = 0)
    (hp : ∀ i j, i ≠ j → a i + a j ≠ 0) (hw : ∀ i, RevertCondition S (a i)) :
    ∀ i j, logHeight₁ (a i / a j) ≤ 2 * B := by
  have hNeInProof : ∀ k, k ≠ z → a k ≠ 0 := fun k hk h => hp z k (Ne.symm hk) (by rw [hz, h, add_zero])
  rw [Fin.sum_univ_four] at hs
  have key : ∀ b c d : Fin 4, b ≠ z → c ≠ z → d ≠ z → a b + a c + a d = 0 → b ≠ c → b ≠ d →
      ∀ i j, (i = z ∨ i = b ∨ i = c ∨ i = d) → (j = z ∨ j = b ∨ j = c ∨ j = d) →
      logHeight₁ (a i / a j) ≤ 2 * B := by
    intro b c d hb hc hd hEquivIdentity hbc hbdImpl i j hi hj
    obtain ⟨h1, h1Impl⟩ := powMemAddSubmonoid S h2 B hA hR (a b) (a c) (a d) (hNeInProof b hb) (hNeInProof c hc) (hNeInProof d hd) hEquivIdentity
      (hp b c hbc) (hp b d hbdImpl) (hw b) (hw c) (hw d)
    rcases hi with rfl | hi
    · rw [hz, zero_div, logHeight₁_zero]
      linarith
    rcases hj with rfl | hj
    · rw [hz, div_zero, logHeight₁_zero]
      linarith
    exact powEqDet (a b) (a c) (a d) (hNeInProof b hb) (hNeInProof c hc) (hNeInProof d hd) B hB h1 h1Impl (a i) (a j)
      (by rcases hi with rfl | rfl | rfl <;> simp) (by rcases hj with rfl | rfl | rfl <;> simp)
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j
  obtain rfl | rfl | rfl | rfl := h4 z
  · exact key 1 2 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 2 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 1 3 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)
  · exact key 0 1 2 (by decide) (by decide) (by decide) (by linear_combination hs - hz)
      (by decide) (by decide) i j (by revert i; decide) (by revert j; decide)

theorem sumEqConjIdentity_2 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (hvImpl : v.valuation F 2 = WithZero.exp (-1 : ℤ)) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hE : ∀ i, NumberFieldIndepConditionCondition_3 v (a i)) (hs : ∑ i, a i = 0) (j : Fin 3) (hj : planeOctic (a ∘ pairSwap j) = 0) :
    ∃ u : Fin 4 → F, (u 3 = -32 ∧ ∑ i, u i = 0 ∧ planeOctic u = 0 ∧ u ∉ octicParam '' ellipticAffinePoints F) ∧
      ∀ i k, a i / a k = u (pairSwap j i) / u (pairSwap j k) := by
  have hσ : ∀ i, pairSwap j (pairSwap j i) = i := fun i => Equiv.swap_apply_self _ _ _
  set σ := pairSwap j
  set c : F := -32 / a (σ 3) with hCEqAdd
  have hc : c ≠ 0 := div_ne_zero (by norm_num) (ha _)
  have hu : ∀ i, (c • (a ∘ σ)) i = c * a (σ i) := fun i => rfl
  refine ⟨c • (a ∘ σ), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hu, hCEqAdd]
    field_simp [ha (σ 3)]
  · simp only [hu, ← Finset.mul_sum]
    rw [Equiv.sum_comp σ a, hs, mul_zero]
  · rw [powIdentity_174, hj, mul_zero]
  · rintro ⟨P, -, hP⟩
    have h0 := congrFun hP 0
    have h3 := congrFun hP 3
    rw [hu] at h0 h3
    simp [octicParam] at h0 h3
    have hg : (P.1 ^ 2 + 3 - 2 * P.2) ^ 2 = -32 * (a (σ 0) / a (σ 3)) := by
      rw [h0, hCEqAdd]
      ring
    refine arithmeticLevelSeven_33 v hvImpl (P.1 ^ 2 + 3 - 2 * P.2) (a (σ 0) / a (σ 3)) ?_ (mapDivWithZero (hE _) (hE _)) hg
    intro h
    apply mul_ne_zero hc (ha (σ 0))
    rw [← h0, h]
    ring
  · intro i k
    rw [hu, hu, hσ, hσ, mul_div_mul_left _ _ hc]


theorem logHeightInProof_5 {F : Type} [Field F] [NumberField F] (x : Fin 4 → F) (i j : Fin 4) :
    logHeight₁ ((x i / x j) ^ 8) =
      logHeight₁ ((![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] : Fin 4 → F) i /
        (![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] : Fin 4 → F) j) := by
  rw [div_pow]
  fin_cases i <;> fin_cases j <;> simp [neg_div, div_neg, logHeight₁_neg]

theorem rangeEqIdeal : ArithmeticCondition_280 := by
  intro hPowerSeriesIdentity_14 wittVector_117 F _ _ hvImpl
  obtain ⟨v0, hv0Impl⟩ := hvImpl
  set S : Set (HeightOneSpectrum (𝓞 F)) := {v | v.valuation F 2 ≠ 1} with hSdef
  have hS : S.Finite := Arithmetic.LevelSeven.Field.equivIdentityAlgebraMap.heightOneSpectrumDistinct_6 (2 : F) two_ne_zero
  have h2 : ∀ v ∉ S, v.valuation F 2 = 1 := fun v hvImpl => by simpa [hSdef] using hvImpl
  obtain ⟨B1Impl, hA⟩ : ∃ B1Impl : ℝ, ∀ a : Fin 4 → F, IsNondegenerateZeroSum a → IsSevenFullOutside S a →
      IsOnOctic a ∨ logHeight a ≤ B1Impl :=
    ⟨_, fun a hp hf => hPowerSeriesIdentity_14 F S hS a hp hf⟩
  have htermImpl : ∀ (u : Fin 4 → F) (i k : Fin 4),
      logHeight₁ (u i / u k) ≤ ∑ i', ∑ k', logHeight₁ (u i' / u k') := by
    intro u i k
    calc logHeight₁ (u i / u k) ≤ ∑ k', logHeight₁ (u i / u k') :=
          Finset.single_le_sum (f := fun k' => logHeight₁ (u i / u k'))
            (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ k)
      _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ k', logHeight₁ (u i' / u k'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ i)
  obtain ⟨B2Impl, hB2⟩ := ptsLeEval _ (wittVector_117 F) fun u => ∑ i', ∑ k', logHeight₁ (u i' / u k')
  have hFinitePlaceIdentity_4 : {r : F | r = 1 ∨ r = -2 ∨
      ∃ j, planeOctic ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ pairSwap j) = 0}.Finite := by
    refine ((Set.finite_singleton (1 : F)).union ((Set.finite_singleton (-2 : F)).union
      (Set.finite_iUnion fun j => conjIdentityIdentity_19 (F := F) j))).subset ?_
    rintro r (h | h | ⟨j, hj⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩))
  obtain ⟨MatrixDetCondition, frameInProof_3⟩ := ptsLeEval _ hFinitePlaceIdentity_4 fun r => logHeight₁ r + logHeight₁ (-1 - r)
  set B := |B1Impl| + |B2Impl| + |MatrixDetCondition| with hBdefImpl
  have hB0 : 0 ≤ B := by positivity
  have hA' : ∀ a : Fin 4 → F, IsNondegenerateZeroSum a → IsSevenFullOutside S a → IsOnOctic a ∨ logHeight a ≤ B := by
    intro a hp hf
    rcases hA a hp hf with h | h
    · exact Or.inl h
    · right
      have := le_abs_self B1Impl
      have := abs_nonneg B2Impl
      have := abs_nonneg MatrixDetCondition
      linarith
  have hR' : ∀ r : F, (r = 1 ∨ r = -2 ∨
      ∃ j, planeOctic ((![2, -1, r, -1 - r] : Fin 4 → F) ∘ pairSwap j) = 0) →
      logHeight₁ r ≤ B ∧ logHeight₁ (-1 - r) ≤ B := by
    intro r hr
    have h := frameInProof_3 r hr
    have := zero_le_logHeight₁ r
    have := zero_le_logHeight₁ (-1 - r)
    have := le_abs_self MatrixDetCondition
    have := abs_nonneg B1Impl
    have := abs_nonneg B2Impl
    constructor <;> linarith
  apply numberFieldFiniteSetOfPredLog _ (2 * B)
  rintro P ⟨heq, hNeInProof, hAddSubgroupBound, hAddNeZero_2⟩ i j
  rw [logHeightInProof_5]
  set x := P.rep
  set a : Fin 4 → F := ![x 0 ^ 8, x 1 ^ 8, -x 2 ^ 8, -x 3 ^ 8] with hAEqAdd_2
  have hsum : ∑ i, a i = 0 := by
    rw [Fin.sum_univ_four]
    show x 0 ^ 8 + x 1 ^ 8 + -x 2 ^ 8 + -x 3 ^ 8 = 0
    linear_combination heq
  have pairInProof_27 : ∀ i j, i ≠ j → a i + a j ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | (intro h
         simp [a] at h
         first
           | exact hNeInProof (by linear_combination h)
           | exact hNeInProof (by linear_combination -h)
           | exact hAddSubgroupBound (by linear_combination h)
           | exact hAddSubgroupBound (by linear_combination -h)
           | exact hAddNeZero_2 (by linear_combination h)
           | exact hAddNeZero_2 (by linear_combination -h)
           | exact hNeInProof (by linear_combination h + heq)
           | exact hNeInProof (by linear_combination -h + heq)
           | exact hNeInProof (by linear_combination h - heq)
           | exact hNeInProof (by linear_combination -h - heq)
           | exact hAddSubgroupBound (by linear_combination h + heq)
           | exact hAddSubgroupBound (by linear_combination -h + heq)
           | exact hAddSubgroupBound (by linear_combination h - heq)
           | exact hAddSubgroupBound (by linear_combination -h - heq)
           | exact hAddNeZero_2 (by linear_combination h + heq)
           | exact hAddNeZero_2 (by linear_combination -h + heq)
)
  have hpowImpl : ∀ i, RevertCondition S (a i) := by
    intro i
    fin_cases i
    exacts [inrInProof_32 S _, inrInProof_32 S _, negZeroInr (inrInProof_32 S _),
      negZeroInr (inrInProof_32 S _)]
  revert i j
  by_cases hz : ∃ z, a z = 0
  · obtain ⟨z, hz⟩ := hz
    exact logHeightLeMul S h2 B hB0 hA' hR' a z hz hsum pairInProof_27 hpowImpl
  push Not at hz
  have e0 : ∀ i, a i = 0 ↔ x i = 0 := by
    intro i
    fin_cases i <;> simp [a]
  have hx : ∀ i, x i ≠ 0 := fun i h => hz i ((e0 i).2 h)
  have hE : ∀ i, NumberFieldIndepConditionCondition_3 v0 (a i) := by
    intro i
    fin_cases i
    exacts [arithmeticLevelSeven_12 v0 (hx 0), arithmeticLevelSeven_12 v0 (hx 1), valuationMapNeg (arithmeticLevelSeven_12 v0 (hx 2)),
      valuationMapNeg (arithmeticLevelSeven_12 v0 (hx 3))]
  intro i j
  rcases hA' a ⟨hsum, hz, pairInProof_27⟩ (fullInProof_2 S a hpowImpl) with ⟨jjImpl, hjj⟩ | hh
  · obtain ⟨u, hu, logHeightLeNum⟩ := sumEqConjIdentity_2 v0 hv0Impl a hz hE hsum jjImpl hjj
    rw [logHeightLeNum]
    have h1 := (htermImpl u (pairSwap jjImpl i) (pairSwap jjImpl j)).trans (hB2 u hu)
    have := le_abs_self B2Impl
    have := abs_nonneg B1Impl
    have := abs_nonneg MatrixDetCondition
    linarith
  · have := logHeightBound_3 a i j
    linarith

end revertInProof

theorem revertInProof : ArithmeticCondition_280 := by
  exact revertInProof.rangeEqIdeal

end Arithmetic.PlaneOctic
