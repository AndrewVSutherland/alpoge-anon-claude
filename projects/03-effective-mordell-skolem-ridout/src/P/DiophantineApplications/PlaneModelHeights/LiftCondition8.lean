module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData

namespace LiftCondition_97

private theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (by positivity)

private theorem heightNonneg {F : Type} [Field F] [NumberField F] (P : F[X][X]) :
    0 ≤ height P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_2 _

private theorem degreeLeLeMax {F : Type} [Field F] [NumberField F] {K : Type} [Field K]
    [Algebra F K] (n : ℕ) (h : ∃ (P : F[X][X]) (t y : K), IsModel P t y ∧ DegreeLe P n) :
    ∃ (P : F[X][X]) (t y : K), IsModel P t y ∧ DegreeLe P n ∧
      ∀ (P' : F[X][X]) (t' y' : K), IsModel P' t' y' → DegreeLe P' n →
        height P ≤ max 0 (height P' + 1) := by
  classical
  have hP : ∃ k : ℕ, ∃ (P : F[X][X]) (t y : K), IsModel P t y ∧ DegreeLe P n ∧
      height P ≤ k := by
    obtain ⟨P, t, y, hm, hd⟩ := h
    obtain ⟨k, hk⟩ := exists_nat_ge (height P)
    exact ⟨k, P, t, y, hm, hd, hk⟩
  obtain ⟨P, t, y, hm, hd, hk⟩ := Nat.find_spec hP
  refine ⟨P, t, y, hm, hd, fun P' t' y' hm' hd' => ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | hpos
  · rw [h0, Nat.cast_zero] at hk
    exact le_max_of_le_left hk
  · have hlt := Nat.find_min hP (show Nat.find hP - 1 < Nat.find hP by omega)
    have hgt : ¬ height P' ≤ ((Nat.find hP - 1 : ℕ) : ℝ) := fun hle =>
      hlt ⟨P', t', y', hm', hd', hle⟩
    rw [Nat.cast_sub (show 1 ≤ Nat.find hP by omega), Nat.cast_one, not_le] at hgt
    exact le_max_of_le_right (by linarith)

private theorem logNonneg_2 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    rw [← Int.cast_abs]
    exact_mod_cast this
  exact Real.log_nonneg h1

private theorem bStrictBound_2 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := le_self_pow (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (bStrictBound_2 hG b).le hij

private theorem bLePow {G : ℕ → ℕ} (hG : ValuationCondition G) {x i j b : ℕ} (hx : x ≤ G^[i] b)
    (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (powBoundInProof_6 hG hij)

private theorem addLeMax {G : ℕ → ℕ} (hG : ValuationCondition G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ G (G^[i] b) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)
  nlinarith

private theorem mulLeMax_2 {G : ℕ → ℕ} (hG : ValuationCondition G) {x y i b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h2 : (G^[i] b + 2) ^ 2 ≤ G (G^[i] b) :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)
  nlinarith [Nat.mul_le_mul hx hy]

private theorem powBoundInProof_131 {G : ℕ → ℕ} (hG : ValuationCondition G) {x i b : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem hspanFinrankBound_2 {G : ℕ → ℕ} (hG : ValuationCondition G) {g : ℕ} (hg : 2 ≤ g) :
    hspanFinrank g ≤ G g := by
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h : 12 * g ^ 3 ≤ (g + 2) ^ 4 := by
    nlinarith [Nat.mul_le_mul hg hg, sq_nonneg (g * g)]
  exact (h.trans h4).trans (hG.2 g)

private theorem addLePow_68 {G : ℕ → ℕ} (hG : ValuationCondition G) {n b : ℕ} (hn : n ≤ G b) :
    G (n + G (G n)) + G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G^[99] b := by
  have h1 : n ≤ G^[1] b := hn
  have h2 : G n ≤ G^[2] b := powBoundInProof_131 hG h1
  have h3 : 2 * G n ≤ G^[3] b := by rw [two_mul]; exact addLeMax hG h2 h2
  have h4 : n + 2 * G n ≤ G^[4] b := addLeMax hG (bLePow hG h1 (by norm_num)) h3
  have h5 : G (n + 2 * G n) ≤ G^[5] b := powBoundInProof_131 hG h4
  have h6Impl : G (G (n + 2 * G n)) ≤ G^[6] b := powBoundInProof_131 hG h5
  have h7 : n + 2 * G n + G (G (n + 2 * G n)) ≤ G^[7] b :=
    addLeMax hG (bLePow hG h4 (by norm_num)) h6Impl
  have h8Impl : G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G^[8] b := powBoundInProof_131 hG h7
  have h3Impl : G (G n) ≤ G^[3] b := powBoundInProof_131 hG h2
  have h4Impl : n + G (G n) ≤ G^[4] b := addLeMax hG (bLePow hG h1 (by norm_num)) h3Impl
  have h5' : G (n + G (G n)) ≤ G^[5] b := powBoundInProof_131 hG h4Impl
  exact bLePow hG (addLeMax hG (bLePow hG h5' (by norm_num)) h8Impl) (by norm_num)

private theorem logBound_5 {G : ℕ → ℕ} (hG : ValuationCondition G) {n b d : ℕ} (hn : n ≤ G b) (hd : d ≤ b)
    (hb : 2 ≤ b) :
    2 + G (G n + d) + 2 * (G n * G (G (n + 2 * G n) + d)) + 2 * G (n + 2 * G n) ≤
      G^[99] b := by
  have h0 : d ≤ G^[0] b := hd
  have h1 : n ≤ G^[1] b := hn
  have h2 : G n ≤ G^[2] b := powBoundInProof_131 hG h1
  have h3 : 2 * G n ≤ G^[3] b := by rw [two_mul]; exact addLeMax hG h2 h2
  have h4 : n + 2 * G n ≤ G^[4] b := addLeMax hG (bLePow hG h1 (by norm_num)) h3
  have h5 : G (n + 2 * G n) ≤ G^[5] b := powBoundInProof_131 hG h4
  have h6Impl : G (n + 2 * G n) + d ≤ G^[6] b :=
    addLeMax hG h5 (bLePow hG h0 (by norm_num))
  have h7 : G (G (n + 2 * G n) + d) ≤ G^[7] b := powBoundInProof_131 hG h6Impl
  have h8Impl : G n * G (G (n + 2 * G n) + d) ≤ G^[8] b :=
    mulLeMax_2 hG (bLePow hG h2 (by norm_num)) h7
  have h9Impl : 2 * (G n * G (G (n + 2 * G n) + d)) ≤ G^[9] b := by
    rw [two_mul]; exact addLeMax hG h8Impl h8Impl
  have h3Impl : G n + d ≤ G^[3] b := addLeMax hG h2 (bLePow hG h0 (by norm_num))
  have h4Impl : G (G n + d) ≤ G^[4] b := powBoundInProof_131 hG h3Impl
  have h5' : 2 + G (G n + d) ≤ G^[5] b :=
    addLeMax hG (bLePow hG (show 2 ≤ G^[0] b from hb) (by norm_num)) h4Impl
  have hMulLeOne_2 : 2 * G (n + 2 * G n) ≤ G^[6] b := by rw [two_mul]; exact addLeMax hG h5 h5
  have h10Impl := addLeMax hG (bLePow hG h5' (by norm_num)) h9Impl
  exact bLePow hG (addLeMax hG h10Impl (bLePow hG hMulLeOne_2 (by norm_num))) (by norm_num)

end LiftCondition_97

open LiftCondition_97 in
theorem liftCondition_171 : LiftCondition_97 := by
  intro coeApply G G' liftInProof_39 hL hK hF F _ _ K _ _ hPolynomialMembership hg2 hN
  obtain ⟨hG, hGG'⟩ := liftInProof_39
  have hL0Impl := logNonneg_2 F
  obtain ⟨P₁, t₁, y₁, hm₁, hd₁⟩ := coeApply F K hPolynomialMembership hg2
  obtain ⟨P, t, y, hm, hdP, hminImpl⟩ := degreeLeLeMax (K := K) _ ⟨P₁, t₁, y₁, hm₁, hd₁⟩
  have hP0 := heightNonneg P
  set n := hspanFinrank (functionFieldGenus F K) with hn
  set d := finrank ℚ F with hd
  set L := Real.log |(discr F : ℝ)| with hLdef
  set e₁ : ℝ := max 0 ((G (G n + d) : ℝ) * (1 + L)) with he₁
  have hUnivGtGood := hL G (fun _ _ => True) (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n
    (G n) hPolynomialMembership hg2 hm hdP le_rfl trivial
  set DenEqvCondition : ℝ := (G n : ℝ) * (1 + height P + e₁) with hLinearMapEqInfEqRight
  set T : Set (pointsImpl F K) := {O | ht (valueImpl O t) ≤ DenEqvCondition} with hT
  have hcnt : G (n + G (G n)) + G (n + 2 * G n + G (G (n + 2 * G n))) ≤ G' (functionFieldGenus F K) :=
    (addLePow_68 hG (hspanFinrankBound_2 hG hg2)).trans (hGG' _)
  have hcountImpl : ((G (n + 2 * G n + G (G (n + 2 * G n))) : ℕ) : ℕ∞) < T.encard := by
    by_contra hle
    rw [not_lt] at hle
    have hsub : (Set.univ : Set (pointsImpl F K)) ⊆
        T ∪ {O | (G n : ℝ) * (1 + height P + e₁) < ht (valueImpl O t) + ht (valueImpl O y)} := by
      intro O _
      by_cases hO : ht (valueImpl O t) ≤ DenEqvCondition
      · exact Or.inl hO
      · right
        have := valueNonneg_2 (valueImpl O y)
        change (G n : ℝ) * (1 + height P + e₁) < ht (valueImpl O t) + ht (valueImpl O y)
        rw [not_le] at hO
        linarith
    have h1 := (Set.encard_le_encard hsub).trans (Set.encard_union_le _ _)
    have huniv : (Set.univ : Set (pointsImpl F K)).encard = (pointsImpl F K).encard := by
      rw [← Subtype.val_injective.encard_image]
      simp
    rw [huniv] at h1
    have hle' : (pointsImpl F K).encard ≤ (G' (functionFieldGenus F K) : ℕ∞) := by
      calc (pointsImpl F K).encard ≤ _ := h1
        _ ≤ ((G (n + 2 * G n + G (G (n + 2 * G n))) : ℕ) : ℕ∞) + ((G (n + G (G n)) : ℕ) : ℕ∞) :=
          add_le_add hle hUnivGtGood
        _ ≤ (G' (functionFieldGenus F K) : ℕ∞) := by
          have hsum : G (n + 2 * G n + G (G (n + 2 * G n))) + G (n + G (G n)) ≤
              G' (functionFieldGenus F K) := by omega
          exact_mod_cast hsum
    exact absurd hN (not_lt.mpr hle')
  have hPolynomialDvdG : (1 : ℝ) ≤ G n := by
    have := bStrictBound_2 hG n
    exact_mod_cast (show 1 ≤ G n by omega)
  have hLeTransIdentity_2 : 0 ≤ e₁ := le_max_left _ _
  have hHeightIdentity_6 : height P ≤ DenEqvCondition := by rw [hLinearMapEqInfEqRight]; nlinarith
  obtain ⟨⟨P', t', y', hm', hd', hh'⟩, -⟩ := hK G (fun _ _ => True)
    (fun g d L => (G (g + d) : ℝ) * (1 + L)) hF F K P t y n (2 * G n) (G (n + 2 * G n)) DenEqvCondition _ T
    hPolynomialMembership hg2 hm hdP hHeightIdentity_6 (fun O hO => hO) le_rfl trivial hcountImpl le_rfl
  have hPolynomialDistinct := heightNonneg P'
  have hmn : height P ≤ height P' + 1 :=
    (hminImpl P' t' y' hm' hd').trans (max_le (by linarith) le_rfl)
  have hGenusIdentity_2 : n ≤ G' (functionFieldGenus F K) :=
    (hspanFinrankBound_2 hG hg2).trans ((powBoundInProof_6 hG (b := functionFieldGenus F K) (i := 1) (j := 99)
      (by norm_num)).trans (hGG' _))
  have hC := (logBound_5 hG ((hspanFinrankBound_2 hG hg2).trans (hG.1 (Nat.le_add_right _ d)))
    (Nat.le_add_left d (functionFieldGenus F K)) (by omega)).trans (hGG' _)
  have hCr : (2 : ℝ) + G (G n + d) + 2 * ((G n : ℝ) * G (G (n + 2 * G n) + d)) +
      2 * (G (n + 2 * G n) : ℝ) ≤ G' (functionFieldGenus F K + d) := by exact_mod_cast hC
  obtain ⟨hHdIdentity_2, hVecMulVecApply_3⟩ := hd'
  refine ⟨P', t', y', hm', ⟨hHdIdentity_2.trans hGenusIdentity_2, fun i => (hVecMulVecApply_3 i).trans hGenusIdentity_2⟩, ?_⟩
  have hB : (0 : ℝ) ≤ G (G (n + 2 * G n) + d) := Nat.cast_nonneg _
  have hg₂ : (0 : ℝ) ≤ G (n + 2 * G n) := Nat.cast_nonneg _
  have hTMemRange_2 : e₁ = (G (G n + d) : ℝ) * (1 + L) := max_eq_right (by positivity)
  have he₂ : max 0 ((G (G (n + 2 * G n) + d) : ℝ) * (1 + L)) =
      (G (G (n + 2 * G n) + d) : ℝ) * (1 + L) := max_eq_right (by positivity)
  rw [he₂] at hh'
  have hdivImpl : DenEqvCondition / (((2 * G n : ℕ) : ℝ) + 1) ≤ (1 + height P + e₁) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), hLinearMapEqInfEqRight]
    push_cast
    nlinarith
  have hkeyImpl : height P' ≤ 2 + (G (G n + d) : ℝ) * (1 + L) +
      2 * ((G n : ℝ) * ((G (G (n + 2 * G n) + d) : ℝ) * (1 + L))) +
      2 * (G (n + 2 * G n) : ℝ) := by
    rw [hTMemRange_2] at hdivImpl
    linarith
  calc height P' ≤ ((2 : ℝ) + G (G n + d) + 2 * ((G n : ℝ) * G (G (n + 2 * G n) + d)) +
        2 * (G (n + 2 * G n) : ℝ)) * (1 + L) := by
        nlinarith [mul_nonneg hg₂ hL0Impl, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ G n) hB) hL0Impl]
    _ ≤ G' (functionFieldGenus F K + d) * (1 + L) := mul_le_mul_of_nonneg_right hCr (by linarith)

end Corollaries.Curves
