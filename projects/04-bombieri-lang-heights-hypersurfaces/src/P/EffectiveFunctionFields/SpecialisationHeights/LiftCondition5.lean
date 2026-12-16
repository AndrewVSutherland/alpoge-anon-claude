import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open MvPolynomial NumberField Height Module Real Arithmetic.V.EffectiveForm TupleHeightInequality CoversAndRothBounds

private theorem exceptionalInProof {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem algOfSize {g g' : ℕ} {ι K : Type} [CommRing K] {y : ι → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  exceptionalInProof h hx

private theorem filterCondition_2 {n : ℕ} {X : submoduleInProof_4 n} {E : Type} [Field E] {z : FieldPointAbsoluteValueStrictData X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.FilterCondition z e') : X.FilterCondition z e :=
  fun f hf => hz f (algOfSize h hf)

private theorem addLeMul_28 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + b + 2 ≤ G b ∧ b * b ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ G b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)
  constructor <;> nlinarith

private theorem oneIdentity_179 {K F : Type} [Field K] [Field F] (z : FieldPointAbsoluteValueStrictData K F) : z.val 1 = 1 := by
  unfold FieldPointAbsoluteValueStrictData.val
  split_ifs with h
  · exact z.φ.map_one
  · exact absurd z.A.one_mem h

private theorem normEqOne_13 {E : Type} [Field E] [NumberField E] (w : Place E) : w.norm 1 = 1 := by
  cases w <;> simp [Place.norm]

private theorem logBound_696 (hP : NumberFieldPlaceCondition) {E : Type} [Field E] [NumberField E] (w : Place E)
    {a b : ℕ} (h : a ≤ b) : log (w.bound (factorial a)) ≤ log (w.bound (factorial b)) := by
  have hk : 0 < b.factorial / a.factorial := Nat.div_pos (Nat.factorial_le h) a.factorial_pos
  have he : factorial b = factorial a * ⟨_, hk⟩ := by
    apply PNat.eq
    simp only [PNat.mk_coe, factorial]
    exact (Nat.mul_div_cancel' (Nat.factorial_dvd_factorial h)).symm
  obtain ⟨h1, hm, -⟩ := (hP E).2.1 w (factorial a) ⟨_, hk⟩
  obtain ⟨h2, -⟩ := (hP E).2.1 w ⟨_, hk⟩ 1
  rw [he, hm]
  apply Real.log_le_log (by linarith)
  nlinarith

theorem liftCondition_142 : LiftCondition_171 := by
  intro hP hSpaceHchart_2 G G' hL hV logHeightInProof_8 hF s n X E _ _ z hS hd hz ℓ hℓ hfr
  have hG := hL.1
  obtain ⟨d, y, T, hinj, hy0, hy1, hgen, hyT, nonnegativeGt⟩ := (hSpaceHchart_2 n X).2 s hS
  set contDiffAtInProof := finrank ℚ E with hSubmoduleIdentity_3
  set s₀ := (s + 1) * G (2 * s + 2) with hs₀
  have hb := addLeMul_28 hG
  have b1Impl : 2 * s + 2 ≤ G s := by have := hb s; omega
  have b2Impl : G (2 * s + 2) ≤ G (G s) := hG.1 b1Impl
  have hAB : G s ≤ G (G s) := by have := hb (G s); omega
  have hBC : G (G s) ≤ G (G (G s)) := by have := hb (G (G s)); omega
  have b3Impl : s₀ ≤ G (G (G s)) :=
    (Nat.mul_le_mul (show s + 1 ≤ G (G s) by omega) b2Impl).trans (hb (G (G s))).2
  have b4Impl : s₀ + contDiffAtInProof ≤ G (G (G (G s))) := by have := hb (G (G (G s))); omega
  have pointSubmoduleLePow : G (s₀ + contDiffAtInProof) ≤ G (G (G (G (G s)))) := hG.1 b4Impl
  have phiInProof : G (G (s₀ + contDiffAtInProof)) ≤ G^[6] s := hG.1 pointSubmoduleLePow
  have hPowEqBy_359 : contDiffAtInProof + G (s₀ + contDiffAtInProof) ≤ G^[6] s := by
    change _ ≤ G (G (G (G (G (G s)))))
    have := hb s; have := hb (G (G (G s))); have := hb (G (G (G (G s)))); have := hb (G (G (G (G (G s))))); omega
  have h6Impl : G^[6] s ≤ G' s :=
    (hG.1.monotone_iterate_of_le_map (by have := hb s; omega) (by norm_num : 6 ≤ 99)).trans (hL.2 s)
  have hPowIdentity_265 : G (s₀ + contDiffAtInProof) ≤ G^[6] s := by have := hb (G (G (G (G (G s))))); change _ ≤ G _; omega
  have hZModIdentity_8 : G (2 * s + 2) ≤ G^[6] s := by
    have := hb (G (G (G (G (G s))))); have := hb (G (G (G (G s)))); have := hb (G (G (G s)))
    change _ ≤ G _; omega
  have hMatrixIdentity_2 : 2 * s + 2 < G (2 * s + 2) := by have := hb (2 * s + 2); omega
  have hss : 2 * s + 2 ≤ s₀ := by
    have : G (2 * s + 2) ≤ s₀ := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
    omega
  have hz1Impl : X.FilterCondition z (G (s₀ + contDiffAtInProof)) := filterCondition_2 (hPowIdentity_265.trans h6Impl) hz
  have hz2 : X.FilterCondition z (G (G (s₀ + contDiffAtInProof))) := filterCondition_2 (phiInProof.trans h6Impl) hz
  have hz3 : X.FilterCondition z (G (2 * s + 2)) := filterCondition_2 (hZModIdentity_8.trans h6Impl) hz
  let x : Fin (d + 1) → X.K := fun b => y b.succ
  have hx0 : x 0 = 1 := by simp [x, ← hy1, Fin.succ_zero_eq_one]
  have hxneImpl : ∀ b, x b ≠ 0 := fun b h => Fin.succ_ne_zero b (hinj (h.trans hy0.symm))
  have hGenEqBy_4 : gen x = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    cases i using Fin.cases with
    | zero => rw [hy0]; exact zero_mem _
    | succ b => exact IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩
  have hτ : ∀ l, ∃ b, x b = X.τ l := by
    intro l
    have hT : T l ≠ 0 := by
      intro h
      apply hS.1.ne_zero l
      rw [← hyT]
      simp [h, hy0]
    exact ⟨(T l).pred hT, by simp [x, ← hyT]⟩
  have hxF : X.FamImpl s₀ x := ⟨by have := nonnegativeGt.1; omega, fun b => algOfSize hss (nonnegativeGt.2 b.succ)⟩
  have hn : n ≤ G (s₀ + contDiffAtInProof) := by have := hS.2.1; have := hb (s₀ + contDiffAtInProof); omega
  have hmainImpl := (hF s₀ n d X x hx0 hxneImpl hGenEqBy_4 hτ hxF E z hz1Impl).resolve_left (hV _ n X E z hn hz2).1 ℓ hℓ
    (fun w => by
      obtain ⟨u, ⟨hu1, hu2⟩, hw⟩ := hfr w
      exact ⟨u, ⟨fun l => algOfSize (by omega) (hu1 l), hu2⟩,
        hw.trans (by linarith [logBound_696 hP w (show s ≤ s₀ by omega)])⟩)
  obtain ⟨c, hSupportGtLog, logInProof_168, hc⟩ := logHeightInProof_8 (2 * s + 2) n X E z (by have := hS.2.1; omega) hz3
  have hx1 : (z.val ∘ x) ≠ 0 := fun h => by
    have := congrFun h 0
    simp [hx0, oneIdentity_179] at this
  have htermImpl : ∀ w : Place E, 0 ≤ log (⨆ i, w.norm ((z.val ∘ x) i)) ∧
      log (⨆ i, w.norm ((z.val ∘ x) i)) ≤ c w := by
    intro w
    have h1 : 1 ≤ ⨆ i, w.norm ((z.val ∘ x) i) := by
      have h0 : w.norm ((z.val ∘ x) 0) = 1 := by simp [hx0, oneIdentity_179, normEqOne_13]
      exact h0 ▸ le_ciSup (f := fun i => w.norm ((z.val ∘ x) i)) (Set.finite_range _).bddAbove 0
    refine ⟨Real.log_nonneg h1, ?_⟩
    rw [Real.log_le_iff_le_exp (by linarith)]
    refine ciSup_le fun i => ?_
    rcases ((hP E).1 w ((z.val ∘ x) i) 0).2.2.1.eq_or_lt with h0 | hpos
    · rw [← h0]; exact (Real.exp_pos _).le
    · rw [← Real.log_le_iff_le_exp hpos]
      exact (hc w).2 _ (nonnegativeGt.2 i.succ)
  have logDiscr_22 : logHeight (z.val ∘ x) ≤ ∑ᶠ w, c w := by
    rw [(hP E).2.2.2.2 (Fin (d + 1)) (z.val ∘ x) hx1]
    refine finsum_le_finsum (hSupportGtLog.subset fun w hw => ?_) hSupportGtLog fun w => (htermImpl w).2
    simp only [Function.mem_support] at hw ⊢
    intro algebraMapInProof_149
    exact hw (le_antisymm (algebraMapInProof_149 ▸ (htermImpl w).2) (htermImpl w).1)
  have hSumEqFinsumNonneg : 0 ≤ ∑ᶠ w, c w := finsum_nonneg fun w => (hc w).1
  have hOneLeMul_4 : (0 : ℝ) < G (2 * s + 2) := by exact_mod_cast (Nat.zero_lt_of_lt hMatrixIdentity_2)
  have hdr : (contDiffAtInProof : ℝ) ≤ s := by exact_mod_cast hd
  have isHomogeneousTotalDegree_4 : 0 ≤ (contDiffAtInProof : ℝ) + X.heightImpl z := by
    by_contra hneg
    have hneg := not_le.mp hneg
    have : (G (2 * s + 2) : ℝ) * (contDiffAtInProof + X.heightImpl z) < 0 := mul_neg_of_pos_of_neg hOneLeMul_4 hneg
    linarith
  have hSigInProof : ((s₀ : ℕ) : ℝ) = (s + 1) * G (2 * s + 2) := by simp [hs₀]
  have hkeyImpl : 1 / ((s₀ : ℝ) + 1) * logHeight (z.val ∘ x) ≤ X.heightImpl z / (s + 1) + contDiffAtInProof := by
    have hpos : (0 : ℝ) < (s + 1) * G (2 * s + 2) := by positivity
    calc 1 / ((s₀ : ℝ) + 1) * logHeight (z.val ∘ x)
        ≤ 1 / ((s₀ : ℝ) + 1) * (G (2 * s + 2) * (contDiffAtInProof + X.heightImpl z)) := by
          apply mul_le_mul_of_nonneg_left (logDiscr_22.trans logInProof_168) (by positivity)
      _ ≤ 1 / ((s + 1) * G (2 * s + 2)) * (G (2 * s + 2) * (contDiffAtInProof + X.heightImpl z)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [hSigInProof]
          exact one_div_le_one_div_of_le hpos (by linarith)
      _ = (contDiffAtInProof + X.heightImpl z) / (s + 1) := by field_simp
      _ ≤ X.heightImpl z / (s + 1) + contDiffAtInProof := by
          rw [add_div, add_comm]
          have : (contDiffAtInProof : ℝ) / (s + 1) ≤ contDiffAtInProof :=
            div_le_self (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
          linarith
  have hconst : (contDiffAtInProof : ℝ) + G (s₀ + contDiffAtInProof) ≤ G' s := by exact_mod_cast hPowEqBy_359.trans h6Impl
  linarith
