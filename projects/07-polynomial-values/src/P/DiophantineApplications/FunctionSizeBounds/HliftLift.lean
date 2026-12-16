module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition4

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

section Bounds
variable {G : ℕ → ℕ}

private theorem powBoundInProof_1207 (hB : ValuationConditionJumpCondition) (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  (hB G hG).2.2.2.1 i j b b' hij hb

private theorem xLePow_52 (hB : ValuationConditionJumpCondition) (hG : ValuationCondition G) {x i j b : ℕ} (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (powBoundInProof_1207 hB hG hij le_rfl)

private theorem bLePow_8 (hB : ValuationConditionJumpCondition) (hG : ValuationCondition G) (i b : ℕ) : b ≤ G^[i] b :=
  powBoundInProof_1207 hB hG (Nat.zero_le i) le_rfl

private theorem cLePow_2 (hB : ValuationConditionJumpCondition) (hG : ValuationCondition G) {c i : ℕ} (b : ℕ) (hc : c ≤ 10 ^ 9)
    (hi : 3 ≤ i) : c ≤ G^[i] b :=
  xLePow_52 hB hG (hc.trans ((hB G hG).2.2.2.2.2.1 b)) hi

private theorem addLePow_233 (hB : ValuationConditionJumpCondition) (hG : ValuationCondition G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).1

private theorem mulLePow_148 (hB : ValuationConditionJumpCondition) (hG : ValuationCondition G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).2.1

private theorem powBoundInProof_1390 (hB : ValuationConditionJumpCondition) (hG : ValuationCondition G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x ^ y ≤ G^[i + 1] b :=
  ((hB G hG).2.2.2.2.1 i b x y hx hy).2.2.1

private theorem powBoundInProof_1657 (hB : ValuationConditionJumpCondition) (hG : ValuationCondition G) {x i b : ℕ} (k : ℕ)
    (hx : x ≤ G^[i] b) : G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact powBoundInProof_1207 hB hG le_rfl hx

private theorem addLePow_167 (hB : ValuationConditionJumpCondition) (hG : ValuationCondition G) {x i b : ℕ} (hx : x ≤ G^[i] b)
    (hi : 3 ≤ i) : 1 + x ≤ G^[i + 1] b :=
  addLePow_233 hB hG (cLePow_2 hB hG b (by norm_num) hi) hx

private theorem oneLePow_44 (hB : ValuationConditionJumpCondition) (hG : ValuationCondition G) {i : ℕ} (b : ℕ) (hi : 0 < i) :
    1 ≤ G^[i] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [Function.iterate_succ_apply']
  exact (Nat.zero_le _).trans_lt ((hB G hG).1 _)

end Bounds

private theorem addNonneg_13 {c : ℕ} {X : ℝ} (hX : 0 ≤ X) : 0 ≤ (c : ℝ) * (1 + X) :=
  mul_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem sLeStep {c : ℕ} {X : ℝ} (hc : 1 ≤ c) (hX : 0 ≤ X) : X ≤ (c : ℝ) * (1 + X) := by
  have : (1 : ℝ) ≤ c := by exact_mod_cast hc
  nlinarith

private theorem coeffLeCard {c c' : ℕ} {X H : ℝ} (hH : 0 ≤ H) (hX : X ≤ (c' : ℝ) * (1 + H)) :
    (c : ℝ) * (1 + X) ≤ ((c * (1 + c') : ℕ) : ℝ) * (1 + H) := by
  have h1 : 1 + X ≤ (1 + (c' : ℝ)) * (1 + H) := by nlinarith
  push_cast
  calc (c : ℝ) * (1 + X) ≤ c * ((1 + c') * (1 + H)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = c * (1 + c') * (1 + H) := by ring

private theorem monotonePolynomialIdentity {c c' : ℕ} {X X' : ℝ} (hc : c ≤ c') (hX : X ≤ X') (hClosedBallMembership : 0 ≤ X) :
    (c : ℝ) * (1 + X) ≤ (c' : ℝ) * (1 + X') :=
  mul_le_mul (by exact_mod_cast hc) (by linarith) (by linarith) (Nat.cast_nonneg _)

section PairFilterLogUpdateCommData
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem inlCondition {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : InlCondition F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB0, hA, hBd, hasCompactSupportInProof_5, hBc, heq⟩ := h
  exact ⟨A, B, hB0, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBd.trans hg,
    fun i j => (hasCompactSupportInProof_5 i j).trans hH, fun j => (hBc j).trans hH, heq⟩

private theorem repEqOne {t y : K} {g : ℕ} {H : ℝ} (hH : 0 ≤ H) : InlCondition F t y g H 1 := by
  refine ⟨1, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [Polynomial.coeff_one]
    split_ifs <;> simp
  · rw [Polynomial.coeff_one]
    split_ifs
    · rw [Polynomial.coeff_one]
      split_ifs <;> simp [AbcStatement.ht, hH]
    · simp [AbcStatement.ht, hH]
  · rw [Polynomial.coeff_one]
    split_ifs <;> simp [AbcStatement.ht, hH]

end PairFilterLogUpdateCommData

private theorem degreeLe {k : Type} [Field k] {P : k[X][X]} {g g' : ℕ} (h : DegreeLe P g)
    (hg : g ≤ g') : DegreeLe P g' :=
  ⟨h.1.trans hg, fun i => (h.2 i).trans hg⟩

theorem hliftLift : LiftConditionCondition_12 := by
  intro hquotInProof hLoc interCondition_6 hEvenInProof_4 realInProof_89 spanInProof_20 hRed hRS hB hRE conjInProof_3 G hG injectiveAlgebraMap_25 F K _ _ _ _ t y P e g H
    hK hM hmonImpl hdegImpl hFinrankIdentity he hH hinf hrep
  have hlift : Lift G G^[99] := ⟨hG, fun _ => le_rfl⟩
  have htrImpl : Transcendental F t := hM.transcendental
  have ht0Impl : t ≠ 0 := fun h => htrImpl (h ▸ isAlgebraic_zero)
  have hH₁ : (0 : ℝ) ≤ (G^[3] g : ℕ) * (1 + H) := addNonneg_13 hH
  obtain ⟨hΔ, hTotalDegreeLePow_2, hHlift_15, r, hHlift_17, mulLeMulOfNonnegRight_10, hCardIdentity_36, hHlift_22⟩ :=
    hquotInProof G G^[99] hlift F K P t y (G^[3] g) _ hM hmonImpl hdegImpl hFinrankIdentity
  have hAevalNeDiscr : aeval t P.discr ≠ 0 := fun h0 => htrImpl ⟨P.discr, hΔ, h0⟩
  obtain ⟨hHlift_14, hHlift_20, -, -⟩ := hRE F K hK t htrImpl
  have hDt : hHlift_14.D t = 1 := hHlift_20 ▸ hHlift_14.hOneIdentity
  have hderivLift := hLoc conjInProof_3
  have hInt := interCondition_6 hderivLift F K P t y r hHlift_14.D P.discr.natDegree (P.natDegree * P.discr.natDegree)
    hK hM hmonImpl hDt hHlift_17 hCardIdentity_36 le_rfl
  have hClosureMembership := hEvenInProof_4 hderivLift F K P t y r hHlift_14.D P.discr.natDegree (P.natDegree * P.discr.natDegree)
    hK hM hmonImpl hDt hHlift_17 hCardIdentity_36 le_rfl
  have hn : P.natDegree ≤ G^[3] g := hdegImpl.1
  have hδ : P.discr.natDegree ≤ G^[5] g := hTotalDegreeLePow_2.trans
    (mulLePow_148 hB hG (cLePow_2 hB hG g (by norm_num) (by norm_num))
      (powBoundInProof_1390 hB hG le_rfl (cLePow_2 hB hG g (by norm_num) le_rfl)))
  have hNatDegreeIdentity_20 : P.natDegree * P.discr.natDegree ≤ G^[6] g :=
    mulLePow_148 hB hG (xLePow_52 hB hG hn (by norm_num)) hδ
  have hr : r.natDegree ≤ P.discr.natDegree := natDegree_le_of_dvd mulLeMulOfNonnegRight_10 hΔ
  have pointsInProof_13 : G^[3] g ≤ G^[6] g := powBoundInProof_1207 hB hG (by norm_num) le_rfl
  have hPowEqLeTrans_6 : G^[5] g ≤ G^[6] g := powBoundInProof_1207 hB hG (by norm_num) le_rfl
  obtain ⟨H₂, hH₂⟩ : ∃ X : ℝ, X = (G^[99] (G^[3] g) : ℕ) * (1 + (G^[3] g : ℕ) * (1 + H)) :=
    ⟨_, rfl⟩
  rw [← hH₂] at hHlift_15 hHlift_22
  have hValueNonneg_116 : 0 ≤ H₂ := hH₂ ▸ addNonneg_13 hH₁
  have hHeightIdentity_12 : height P ≤ H₂ := hH₂ ▸ hFinrankIdentity.trans (sLeStep (oneLePow_44 hB hG _ (by norm_num)) hH₁)
  have hunitInProof_6 := realInProof_89 G hG injectiveAlgebraMap_25 F K P t y r hHlift_14.D (G^[6] g) (P.natDegree * P.discr.natDegree) H₂ hM
    hDt (degreeLe hdegImpl pointsInProof_13) hHeightIdentity_12 hValueNonneg_116 hΔ (hδ.trans hPowEqLeTrans_6) (hr.trans (hδ.trans hPowEqLeTrans_6)) hNatDegreeIdentity_20 hHlift_15 hHlift_22
  obtain ⟨a, ha⟩ : ∃ a, a = (G^[6] g + 2) ^ 9 + 6 := ⟨_, rfl⟩
  obtain ⟨g₃, hg₃⟩ : ∃ x, x = G^[(G^[6] g + 2) ^ 9] (G^[6] g) := ⟨_, rfl⟩
  rw [← hg₃] at hunitInProof_6
  have hIterateAddApplyIdentity : g₃ = G^[a] g := by rw [hg₃, ha, Function.iterate_add_apply]
  have hPowIdentity_713 : a ≤ G^[9] g := ha ▸ addLePow_233 hB hG
    (powBoundInProof_1390 hB hG
      (addLePow_233 hB hG le_rfl (cLePow_2 hB hG g (by norm_num) (by norm_num)))
      (cLePow_2 hB hG g (by norm_num) (by norm_num)))
    (cLePow_2 hB hG g (by norm_num) (by norm_num))
  have hPowEqPowSucc_2 : 7 ≤ a := by
    have : 1 ≤ (G^[6] g + 2) ^ 9 := Nat.one_le_pow _ _ (by omega)
    omega
  have hPowEqLeRfl_10 : G^[7] g ≤ g₃ := hIterateAddApplyIdentity ▸ powBoundInProof_1207 hB hG hPowEqPowSucc_2 le_rfl
  obtain ⟨H₃, hAlgebraMapSubalgebraEnd⟩ : ∃ X : ℝ, X = (g₃ : ℝ) * (1 + H₂) := ⟨_, rfl⟩
  rw [← hAlgebraMapSubalgebraEnd] at hunitInProof_6
  have hAlgebraMapNonneg_2 : 0 ≤ H₃ := hAlgebraMapSubalgebraEnd ▸ addNonneg_13 hValueNonneg_116
  have hHlift_4 : 1 ≤ g₃ := (oneLePow_44 hB hG g (by norm_num : 0 < 7)).trans hPowEqLeRfl_10
  have hHeightIdentity_11 : height P ≤ H₃ := hAlgebraMapSubalgebraEnd ▸ hHeightIdentity_12.trans (sLeStep hHlift_4 hValueNonneg_116)
  have hPowEqLeRfl_18 : G^[3] g ≤ g₃ := (powBoundInProof_1207 hB hG (by norm_num) le_rfl).trans hPowEqLeRfl_10
  have hSp := spanInProof_20 G G^[99] hlift F K P t y e g₃ H₃ (Fin P.natDegree × Fin (2 * P.discr.natDegree))
    (fun p => aevalDerivative_2 hHlift_14.D t r P.natDegree (P.natDegree * P.discr.natDegree)
      (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / aeval t P.discr)) hK hM hmonImpl (degreeLe hdegImpl hPowEqLeRfl_18) hHeightIdentity_11
    (he.trans hPowEqLeRfl_18) (by
      simp only [Fintype.card_prod, Fintype.card_fin]
      exact (mulLePow_148 hB hG (xLePow_52 hB hG hn (by norm_num))
        (mulLePow_148 hB hG (cLePow_2 hB hG g (by norm_num) (by norm_num)) hδ)).trans hPowEqLeRfl_10)
    hinf hrep (fun p => ⟨hInt _ (C (X ^ (p.2 : ℕ)) * X ^ (p.1 : ℕ)) (by
        rw [mul_div_cancel₀ _ hAevalNeDiscr, eval₂_mul, eval₂_C, eval₂_X_pow]
        simp), hunitInProof_6 _ _ p.2.2 p.1.2⟩)
    (fun x hx => by
      obtain ⟨A, c, hx⟩ := hClosureMembership x hx
      refine ⟨A, fun p => c p.1 p.2, ?_⟩
      rw [hx, Fintype.sum_prod_type]
      congr 1
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_range])
  choose s hs using hSp
  have hpowImpl : ∀ j < P.natDegree,
      IsIntegral (Algebra.adjoin F {t⁻¹}) (y ^ j / t ^ (e * P.natDegree)) := by
    intro j hj
    obtain ⟨k, hk⟩ : ∃ k, e * P.natDegree = e * j + k :=
      ⟨_, (Nat.add_sub_cancel' (Nat.mul_le_mul_left e hj.le)).symm⟩
    have hinv : IsIntegral (Algebra.adjoin F {t⁻¹}) t⁻¹ :=
      isIntegral_algebraMap (R := Algebra.adjoin F {t⁻¹}) (A := K)
        (x := ⟨t⁻¹, Algebra.self_mem_adjoin_singleton F _⟩)
    have heq : y ^ j / t ^ (e * P.natDegree) = (y / t ^ e) ^ j * t⁻¹ ^ k := by
      rw [hk, pow_add, pow_mul, div_pow, inv_pow]
      field_simp
    rw [heq]
    exact (hinf.pow j).mul (hinv.pow k)
  obtain ⟨𝓑, hcoverHstep_2, hint, hHlift_24, hdl, hValueNeZero_18, hHlift_11⟩ :=
    hRed hRE F K P t y (e * P.natDegree) s hK hM hmonImpl hpowImpl
      (fun d _ => ⟨fun b hb => ((hs d).2.1 b hb).1, (hs d).2.2⟩)
  subst hcoverHstep_2
  have hDd : e * P.natDegree ≤ G^[4] g :=
    mulLePow_148 hB hG he hn
  obtain ⟨g₄, hg₄⟩ : ∃ x, x = G^[99] (g₃ + e * P.natDegree) := ⟨_, rfl⟩
  have hNatDegreeIdentity_36 : g₃ + e * P.natDegree ≤ g₄ := hg₄ ▸ bLePow_8 hB hG _ _
  obtain ⟨H₄, hOneBoundIdentity_5⟩ : ∃ X : ℝ, X = (g₄ : ℝ) * (1 + H₃) := ⟨_, rfl⟩
  have hHeightLe_2 : 0 ≤ H₄ := hOneBoundIdentity_5 ▸ addNonneg_13 hAlgebraMapNonneg_2
  have hLeOfAddLeLeftIdentity : 1 ≤ g₄ := hHlift_4.trans (le_of_add_le_left hNatDegreeIdentity_36)
  have hHeightIdentity_9 : height P ≤ H₄ := hOneBoundIdentity_5 ▸ hHeightIdentity_11.trans (sLeStep hLeOfAddLeLeftIdentity hAlgebraMapNonneg_2)
  have hPowEqLeOfAddLeLeft_2 : G^[3] g ≤ g₄ := hPowEqLeRfl_18.trans (le_of_add_le_left hNatDegreeIdentity_36)
  have hHliftIdentity_2 := (hRS G G^[99] hlift F K 𝓑 P y g₄ H₄ hK hM hmonImpl (degreeLe hdegImpl hPowEqLeOfAddLeLeft_2) hHeightIdentity_9
    (fun l => (hdl l).trans (le_of_add_le_right hNatDegreeIdentity_36))).1
  obtain ⟨zMod_276, hPowIdentity_186⟩ : ∃ x, x = G^[99] g₄ := ⟨_, rfl⟩
  obtain ⟨hHlift_8, hHlift_23⟩ : ∃ X : ℝ, X = (zMod_276 : ℝ) * (1 + H₄) := ⟨_, rfl⟩
  rw [← hPowIdentity_186, ← hHlift_23] at hHliftIdentity_2
  have hHlift_6 : g₄ ≤ zMod_276 := hPowIdentity_186 ▸ bLePow_8 hB hG _ _
  have hAddNonnegIdentity_5 : 0 ≤ hHlift_8 := hHlift_23 ▸ addNonneg_13 hHeightLe_2
  have hHlift_2 : 1 ≤ zMod_276 := hLeOfAddLeLeftIdentity.trans hHlift_6
  have hHeightIdentity_13 : height P ≤ hHlift_8 := hHlift_23 ▸ hHeightIdentity_9.trans (sLeStep hHlift_2 hHeightLe_2)
  have hInlConditionEqBy : ∀ l, InlCondition F 𝓑.t y zMod_276 hHlift_8 (𝓑.ω l) := by
    intro l
    by_cases hl : l = 0
    · rw [hl, hValueNeZero_18]
      exact repEqOne hAddNonnegIdentity_5
    · obtain ⟨b, hb, heq⟩ := hHlift_11 l hl
      rw [heq]
      have hgleImpl : G^[99] (g₃ + 𝓑.d l) ≤ g₄ :=
        hg₄ ▸ powBoundInProof_1207 hB hG le_rfl (Nat.add_le_add_left (hdl l) _)
      exact hHliftIdentity_2 b (inlCondition ((hs _).2.1 b hb).2 hgleImpl (hOneBoundIdentity_5 ▸ monotonePolynomialIdentity hgleImpl le_rfl hAlgebraMapNonneg_2))
  have hHliftIdentity_3 := (hRS G G^[99] hlift F K 𝓑 P y zMod_276 hHlift_8 hK hM hmonImpl
    (degreeLe hdegImpl (hPowEqLeOfAddLeLeft_2.trans hHlift_6)) hHeightIdentity_13
    (fun l => ((hdl l).trans (le_of_add_le_right hNatDegreeIdentity_36)).trans hHlift_6)).2 hInlConditionEqBy
  obtain ⟨realInProof_135, hPowIdentity_277⟩ : ∃ x, x = G^[99] zMod_276 := ⟨_, rfl⟩
  obtain ⟨hHlift_7, hHlift_18⟩ : ∃ X : ℝ, X = (realInProof_135 : ℝ) * (1 + hHlift_8) := ⟨_, rfl⟩
  rw [← hPowIdentity_277, ← hHlift_18] at hHliftIdentity_3
  have hHlift_5 : zMod_276 ≤ realInProof_135 := hPowIdentity_277 ▸ bLePow_8 hB hG _ _
  have hHlift : hHlift_8 ≤ hHlift_7 := hHlift_18 ▸ sLeStep (hHlift_2.trans hHlift_5) hAddNonnegIdentity_5
  have hJImpl : ∀ x k, x ≤ G^[a + k] g → k ≤ 307 → x ≤ jump G g := by
    intro x k hx hk
    have hk' : k ≤ G^[9] g := cLePow_2 hB hG g (hk.trans (by norm_num)) (by norm_num)
    have hak : a + k ≤ G^[99] g :=
      xLePow_52 hB hG (addLePow_233 hB hG hPowIdentity_713 hk') (by norm_num)
    exact hx.trans (powBoundInProof_1207 hB hG hak le_rfl)
  have hc₁ : G^[3] g ≤ G^[a] g := powBoundInProof_1207 hB hG (by omega) le_rfl
  have hc₂ : G^[99] (G^[3] g) * (1 + G^[3] g) ≤ G^[a + 103] g :=
    mulLePow_148 hB hG (xLePow_52 hB hG (powBoundInProof_1657 hB hG 99 (le_refl (G^[3] g)))
      (by omega)) (xLePow_52 hB hG (addLePow_167 hB hG hc₁ (by omega)) (by omega))
  have hc₃ : g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g)) ≤ G^[a + 105] g :=
    mulLePow_148 hB hG (xLePow_52 hB hG hIterateAddApplyIdentity.le (by omega))
      (addLePow_167 hB hG hc₂ (by omega))
  have hPowEqBy_735 : g₄ ≤ G^[a + 106] g := by
    rw [hg₄]
    refine xLePow_52 hB hG (powBoundInProof_1657 hB hG 99 (addLePow_233 hB hG hIterateAddApplyIdentity.le
      (xLePow_52 hB hG hDd (by omega)))) (by omega)
  have hc₄ : g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))) ≤ G^[a + 107] g :=
    mulLePow_148 hB hG hPowEqBy_735 (xLePow_52 hB hG (addLePow_167 hB hG hc₃ (by omega)) (by omega))
  have hPowEqBy_774 : zMod_276 ≤ G^[a + 206] g := by
    rw [hPowIdentity_186]
    exact xLePow_52 hB hG (powBoundInProof_1657 hB hG 99 hPowEqBy_735) (by omega)
  have hAddIdentity_14 : zMod_276 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g)))) ≤ G^[a + 207] g :=
    mulLePow_148 hB hG hPowEqBy_774 (xLePow_52 hB hG (addLePow_167 hB hG hc₄ (by omega)) (by omega))
  have hPowEqBy_349 : realInProof_135 ≤ G^[a + 306] g := by
    rw [hPowIdentity_277]
    exact xLePow_52 hB hG (powBoundInProof_1657 hB hG 99 hPowEqBy_774) (by omega)
  have hValueNeZero_19 : realInProof_135 * (1 + zMod_276 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))))) ≤
      G^[a + 307] g :=
    mulLePow_148 hB hG hPowEqBy_349 (xLePow_52 hB hG (addLePow_167 hB hG hAddIdentity_14 (by omega)) (by omega))
  have hHc : hHlift_7 ≤ ((realInProof_135 * (1 + zMod_276 * (1 + g₄ * (1 + g₃ * (1 + G^[99] (G^[3] g) * (1 + G^[3] g))))) :
      ℕ) : ℝ) * (1 + H) := by
    rw [hHlift_18]; refine coeffLeCard hH ?_
    rw [hHlift_23]; refine coeffLeCard hH ?_
    rw [hOneBoundIdentity_5]; refine coeffLeCard hH ?_
    rw [hAlgebraMapSubalgebraEnd]; refine coeffLeCard hH ?_
    rw [hH₂]; exact coeffLeCard hH le_rfl
  have hHJ : hHlift_7 ≤ (jump G g : ℝ) * (1 + H) :=
    hHc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hJImpl _ _ hValueNeZero_19 le_rfl) (by linarith))
  have hgJ : realInProof_135 ≤ jump G g := hJImpl _ _ hPowEqBy_349 (by norm_num)
  have hcard : Fintype.card 𝓑.CardCarrier ≤ P.natDegree * (e * P.natDegree) := by
    have hm : 𝓑.m + 1 = P.natDegree := by
      rw [hM.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
    rw [Fintype.card_sigma]
    calc ∑ l, Fintype.card (Fin (𝓑.d l - 1)) ≤ ∑ _l : Fin (𝓑.m + 1), e * P.natDegree :=
          Finset.sum_le_sum fun l _ => by
            rw [Fintype.card_fin]
            exact (Nat.sub_le _ _).trans (hdl l)
      _ = (𝓑.m + 1) * (e * P.natDegree) := by simp
      _ = P.natDegree * (e * P.natDegree) := by rw [hm]
  refine ⟨𝓑, rfl, hint, hHlift_24, hcard.trans (hJImpl _ 0 ?_ (by norm_num)),
    fun l => (hdl l).trans (hJImpl _ 0 (xLePow_52 hB hG hDd (by omega)) (by norm_num)),
    fun l => ⟨inlCondition (hInlConditionEqBy l) ((hHlift_5.trans hgJ)) (hHlift.trans hHJ),
      inlCondition (hHliftIdentity_3.1 l) hgJ hHJ⟩, fun l l' b j => (hHliftIdentity_3.2 l l' b j).trans hHJ⟩
  exact xLePow_52 hB hG
    (mulLePow_148 hB hG (xLePow_52 hB hG hn (by norm_num)) hDd) (by omega)

end Corollaries.Curves
