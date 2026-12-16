module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Height Module depthInProof

private lemma logLeLogHeight_4 (q : ℚ) :
    Real.log q.den ≤ logHeight ![(1 : ℚ), q] ∧
      Real.log (max 1 |(q.num : ℝ)|) ≤ logHeight ![(1 : ℚ), q] := by
  have h : logHeight ![(1 : ℚ), q] = Real.log (max (q.num.natAbs : ℝ) q.den) := by
    rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
    push_cast
    rfl
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [h]
  constructor
  · exact Real.log_le_log (by linarith) (le_max_right _ _)
  · have habs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hmax : max 1 |(q.num : ℝ)| ≤ max (q.num.natAbs : ℝ) q.den := by
      rw [habs]
      exact max_le (hden.trans (le_max_right _ _)) (le_max_left _ _)
    exact Real.log_le_log (by positivity) hmax

private lemma arithmeticBound (a b : ℤ) : Arithmetic.intLogHeight (a * b) ≤ Arithmetic.intLogHeight a + Arithmetic.intLogHeight b := by
  unfold Arithmetic.intLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  rw [abs_mul]
  refine max_le ?_ ?_
  · nlinarith [le_max_left (1 : ℝ) |(a : ℝ)|, le_max_left (1 : ℝ) |(b : ℝ)|]
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

private lemma mvPolynomialEqAlgebraMap {ι : Type} [Fintype ι] (c : ι → ℚ) (B : ℝ)
    (hc : ∀ i, logHeight ![(1 : ℚ), c i] ≤ B) :
    ∃ (n : ℤ) (N : ι → ℤ), 0 < n ∧ (∀ i, c i = (N i : ℚ) / n) ∧
      Arithmetic.intLogHeight n ≤ Fintype.card ι * B ∧ ∀ i, Arithmetic.intLogHeight (N i) ≤ (Fintype.card ι + 1) * B := by
  set n : ℤ := ∏ i, ((c i).den : ℤ) with denInProof_13
  have hn : 0 < n := Finset.prod_pos fun i _ => by exact_mod_cast (c i).den_pos
  have hdvd : ∀ i, ((c i).den : ℤ) ∣ n := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hLogLeAdd_2 : Arithmetic.intLogHeight n ≤ Fintype.card ι * B := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    unfold Arithmetic.intLogHeight
    rw [abs_of_pos (by exact_mod_cast hn), max_eq_right hn1, denInProof_13]
    push_cast
    rw [Real.log_prod (fun i _ => by have := (c i).den_pos; positivity)]
    calc ∑ i, Real.log ((c i).den : ℝ) ≤ ∑ _i : ι, B :=
          Finset.sum_le_sum fun i _ => (logLeLogHeight_4 (c i)).1.trans (hc i)
      _ = Fintype.card ι * B := by simp
  refine ⟨n, fun i => (c i).num * (n / (c i).den), hn, fun i => ?_, hLogLeAdd_2, fun i => ?_⟩
  · have hden0Impl : (((c i).den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (c i).den_nz
    have hn0Impl : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Int.cast_mul, Int.cast_div (hdvd i) hden0Impl]
    conv_lhs => rw [← Rat.num_div_den (c i)]
    field_simp
    push_cast
    ring
  · have hq : 0 < (n / (c i).den : ℤ) :=
      Int.ediv_pos_of_pos_of_dvd hn (by exact_mod_cast (c i).den_pos.le) (hdvd i)
    have hle : Arithmetic.intLogHeight (n / (c i).den) ≤ Arithmetic.intLogHeight n := by
      unfold Arithmetic.intLogHeight
      refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
      rw [abs_of_pos (by exact_mod_cast hq), abs_of_pos (by exact_mod_cast hn)]
      exact_mod_cast Int.ediv_le_self _ hn.le
    calc Arithmetic.intLogHeight ((c i).num * (n / (c i).den))
        ≤ Arithmetic.intLogHeight (c i).num + Arithmetic.intLogHeight (n / (c i).den) := arithmeticBound _ _
      _ ≤ B + Fintype.card ι * B :=
          add_le_add ((logLeLogHeight_4 (c i)).2.trans (hc i)) (hle.trans hLogLeAdd_2)
      _ = (Fintype.card ι + 1) * B := by ring

private lemma unfoldSumCongr {K : Type} [Field K] [CharZero K] {m : ℕ} {θ α : K} {n : ℤ}
    {N : Fin m → ℤ} {c : Fin m → ℚ} (hα : α = ∑ k, (c k : K) * θ ^ (k : ℕ))
    (hc : ∀ k, c k = (N k : ℚ) / n) : PadicValNatCondition θ n N α := by
  unfold PadicValNatCondition
  rw [hα]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc k]
  push_cast
  rfl

private def inrInl_27 {𝒞 : Cone} {d₀ d' : ℕ} (n : ℤ)
    (N : Fin d' ⊕ Fin d' ⊕ Fin d₀ → ℤ) : depthInProof 𝒞 d₀ d' → ℤ
  | Sum.inr (Sum.inl (Sum.inl _)) => n
  | Sum.inr (Sum.inl (Sum.inr i)) => N i
  | _ => 0

private lemma finrankBound_32 (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] : finrank ℚ L ≤ finrank ℚ L' :=
  LinearMap.finrank_le_finrank_of_injective (f := (algebraMap L L').toRatAlgHom.toLinearMap)
    (algebraMap L L').injective

private lemma logHeightLeMax {F : Type} [Field F] [NumberField F] {d : ℕ} {C₀ J : ℝ}
    (hJImpl : 0 ≤ J) (hF : finrank ℚ F ≤ d) (x : F)
    (hx : logHeight ![(1 : F), x] / finrank ℚ F ≤ C₀ * (J + 1)) :
    logHeight ![(1 : F), x] ≤ d * max C₀ 0 * (J + 1) := by
  have hpos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hpos] at hx
  have h1 : C₀ * (J + 1) ≤ max C₀ 0 * (J + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h2 : (0 : ℝ) ≤ max C₀ 0 * (J + 1) := mul_nonneg (le_max_right _ _) (by linarith)
  have hd : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hF
  calc logHeight ![(1 : F), x] ≤ C₀ * (J + 1) * finrank ℚ F := hx
    _ ≤ max C₀ 0 * (J + 1) * finrank ℚ F := mul_le_mul_of_nonneg_right h1 hpos.le
    _ ≤ max C₀ 0 * (J + 1) * d := mul_le_mul_of_nonneg_left hd h2
    _ = d * max C₀ 0 * (J + 1) := by ring

private lemma logHeightIdentity_16 {d : ℕ} {C₀ C₁ J : ℝ} (hJImpl : 0 ≤ J)
    (hC₁ : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
      ∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ →
        (∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤
          C₁ * (logHeight ![(1 : L), θ] + 1)) ∧
        ∀ α : L, ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
          ∀ k, logHeight ![(1 : ℚ), c k] ≤
            C₁ * (logHeight ![(1 : L), θ] + logHeight ![(1 : L), α] + 1))
    {F : Type} [Field F] [NumberField F] (hF : finrank ℚ F ≤ d) (θ α : F)
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    (logHeightInProof_14 : logHeight ![(1 : F), θ] / finrank ℚ F ≤ C₀ * (J + 1))
    (logHeightInProof_15 : logHeight ![(1 : F), α] / finrank ℚ F ≤ C₀ * (J + 1)) :
    ∃ c : Fin (finrank ℚ F) → ℚ, α = ∑ k, (c k : F) * θ ^ (k : ℕ) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤ max C₁ 0 * (2 * d * max C₀ 0 + 1) * (J + 1) := by
  obtain ⟨c, hc, hk⟩ := (hC₁ F hF θ hθ).2 α
  refine ⟨c, hc, fun k => (hk k).trans ?_⟩
  have e1 := logHeightLeMax hJImpl hF θ logHeightInProof_14
  have e2 := logHeightLeMax hJImpl hF α logHeightInProof_15
  have n1 := logHeight_nonneg ![(1 : F), θ]
  have n2Impl := logHeight_nonneg ![(1 : F), α]
  have hM : (0 : ℝ) ≤ d * max C₀ 0 := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  have hX : logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1 ≤
      (2 * d * max C₀ 0 + 1) * (J + 1) := by nlinarith
  calc C₁ * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1)
      ≤ max C₁ 0 * (logHeight ![(1 : F), θ] + logHeight ![(1 : F), α] + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    _ ≤ max C₁ 0 * ((2 * d * max C₀ 0 + 1) * (J + 1)) :=
        mul_le_mul_of_nonneg_left hX (le_max_right _ _)
    _ = max C₁ 0 * (2 * d * max C₀ 0 + 1) * (J + 1) := by ring

private lemma xLeAdd_5 {x J : ℝ} {C₀ N : ℕ} (hJImpl : 0 ≤ J) (hC : C₀ ≤ N)
    (hx : x ≤ C₀ * (J + 1)) : x ≤ N * (J + 1) :=
  hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by linarith))

private lemma computableGtAdd_19 {F₁ : ℕ → ℕ} (hF₁ : Computable F₁) :
    Computable fun N : ℕ => (3 * N + 1) * (F₁ N * (2 * N * N + 1)) := by
  have h3 : Computable fun N : ℕ => 3 * N + 1 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
      (Primrec.const 1)).to_comp
  have h2 : Computable fun N : ℕ => 2 * N * N + 1 :=
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2)
      Primrec.id) Primrec.id) (Primrec.const 1)).to_comp
  exact Primrec.nat_mul.to_comp.comp h3 (Primrec.nat_mul.to_comp.comp hF₁ h2)

theorem hgoodDivNonneg : ComputableConditionCondition_13 := by
  rintro ⟨F₁, primrecInProof_98, hF₁⟩
  refine ⟨fun N => (3 * N + 1) * (F₁ N * (2 * N * N + 1)), computableGtAdd_19 primrecInProof_98, ?_⟩
  intro 𝒞 N g d K C₀ a₀ α _ _ hDLeN _ hgood_5 L L' _ _ _ _ _ t y D subringMvPowerSeries hgood hD hDS h1 h2 h3 h4
  have hJImpl : 0 ≤ logHeightFinrank t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hFinrankEqFinrankPos_2 : finrank ℚ L' ≤ N := hgood.1.trans hDLeN
  have algebraMapInProof_150 : finrank ℚ L ≤ N := (finrankBound_32 L L').trans hFinrankEqFinrankPos_2
  have h1Impl := xLeAdd_5 hJImpl hgood_5 h1
  have h2' := xLeAdd_5 hJImpl hgood_5 h2
  have h3Impl := xLeAdd_5 hJImpl hgood_5 h3
  have h4Impl := xLeAdd_5 hJImpl hgood_5 h4
  have hC₁ := hF₁ N N le_rfl
  set B := max (F₁ N : ℝ) 0 * (2 * N * max (N : ℝ) 0 + 1) * (logHeightFinrank t + 1) with maxInProof_117
  have hB : 0 ≤ B := by
    have : (0 : ℝ) ≤ N * max (N : ℝ) 0 := mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) (by linarith)
  obtain ⟨c₁, hc₁, hk₁⟩ := logHeightIdentity_16 hJImpl hC₁ hFinrankEqFinrankPos_2 D.padicValNatInProof subringMvPowerSeries.padicValNatInProof hD.1 h1Impl h2'
  obtain ⟨c₂, hc₂, hk₂⟩ := logHeightIdentity_16 hJImpl hC₁ hFinrankEqFinrankPos_2 subringMvPowerSeries.padicValNatInProof D.padicValNatInProof hDS.1 h2' h1Impl
  obtain ⟨c₃, hc₃, hk₃⟩ := logHeightIdentity_16 hJImpl hC₁ algebraMapInProof_150 D.polynomialMvPolynomial (subringMvPowerSeries.s / D.s) hD.2.1 h3Impl h4Impl
  obtain ⟨n, M, hn, hcM, hArithmeticEqLog, hNormBound_4⟩ :=
    mvPolynomialEqAlgebraMap (Sum.elim c₁ (Sum.elim c₂ c₃)) B
      (by rintro (k | k | k); exacts [hk₁ k, hk₂ k, hk₃ k])
  have hcard :
      (Fintype.card (Fin (finrank ℚ L') ⊕ Fin (finrank ℚ L') ⊕ Fin (finrank ℚ L)) : ℝ) + 1 ≤
        3 * N + 1 := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    have a1 : (finrank ℚ L' : ℝ) ≤ N := by exact_mod_cast hFinrankEqFinrankPos_2
    have a2 : (finrank ℚ L : ℝ) ≤ N := by exact_mod_cast algebraMapInProof_150
    linarith
  refine ⟨inrInl_27 n M, ⟨hn, ?_, ?_, ?_⟩, ?_⟩
  · exact unfoldSumCongr hc₁ fun k => hcM (Sum.inl k)
  · exact unfoldSumCongr hc₂ fun k => hcM (Sum.inr (Sum.inl k))
  · exact unfoldSumCongr hc₃ fun k => hcM (Sum.inr (Sum.inr k))
  · have hfin : (3 * N + 1 : ℝ) * B =
        (((3 * N + 1) * (F₁ N * (2 * N * N + 1)) : ℕ) : ℝ) * (logHeightFinrank t + 1) := by
      rw [maxInProof_117, max_eq_left (Nat.cast_nonneg _), max_eq_left (Nat.cast_nonneg _)]
      push_cast
      ring
    rintro (u | i)
    · calc Arithmetic.intLogHeight n ≤ _ := hArithmeticEqLog
        _ ≤ (3 * N + 1) * B := mul_le_mul_of_nonneg_right (by linarith) hB
        _ = _ := hfin
    · calc Arithmetic.intLogHeight (M i) ≤ _ := hNormBound_4 i
        _ ≤ (3 * N + 1) * B := mul_le_mul_of_nonneg_right hcard hB
        _ = _ := hfin

end Arithmetic.AbelianHeights
