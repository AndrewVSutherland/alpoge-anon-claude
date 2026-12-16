import P.PointedCurveHeights.PointedCurveCells.CellsTrunc

noncomputable section

open MvPolynomial Arithmetic.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.NthLtOfLtCountAndIffRightIffImpTheory
open NormalForms
open HahnSeries (single)

variable {carrierInProof_21 : Type} [CommRing carrierInProof_21] {g : ℕ}

theorem addBound_464 (n : ℕ) : 8 * n + 2 ≤ ex n := by
  unfold ex
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num
  · have h3 : (n + 2) ^ 3 ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) := by ring
    have h5 : 8 * n + 2 ≤ (n + 2) * (n + 2) * (n + 2) := by nlinarith
    omega

theorem idLeEx : id ≤ ex := fun n => by
  have := addBound_464 n
  simp only [id]
  omega

theorem powLeMul_15 {a b : ℕ} (h : a ≤ b) (n : ℕ) : ex^[a] n ≤ ex^[b] n :=
  Function.monotone_iterate_of_id_le idLeEx h n

theorem monotoneInProof_60 : Monotone ex := fun a b h => by
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem smallLePow_3 (g : ℕ) : small g ≤ ex^[3] g := by
  have hX := addBound_464 g
  have hm : (4 * g + 2) ^ 4 ≤ ex (ex g) := by
    unfold ex at *
    calc (4 * g + 2) ^ 4 ≤ ((g + 2) ^ (g + 2) + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((g + 2) ^ (g + 2) + 2) ^ ((g + 2) ^ (g + 2) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : small g ≤ ex ((4 * g + 2) ^ 4) := by
    unfold small ex
    calc ((4 * g + 2) ^ 4).factorial ≤ ((4 * g + 2) ^ 4) ^ ((4 * g + 2) ^ 4) := Nat.factorial_le_pow _
      _ ≤ ((4 * g + 2) ^ 4 + 2) ^ ((4 * g + 2) ^ 4) := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((4 * g + 2) ^ 4 + 2) ^ ((4 * g + 2) ^ 4 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc small g ≤ ex ((4 * g + 2) ^ 4) := h1
    _ ≤ ex (ex (ex g)) := monotoneInProof_60 hm
    _ = ex^[3] g := rfl

theorem nBound_18 {T : Type} [CommRing T] (ν : RingSeminorm T) (h1 : ν 1 ≤ 1) (n : ℕ) :
    ν (n : T) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc ν ((n : T) + 1) ≤ ν n + ν 1 := map_add_le_add ν _ _
      _ ≤ n + 1 := add_le_add ih h1

theorem countEqG_2 {G : Finset ℕ} (hG : CardCondition_8 g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

theorem nthLtMul_2 {G : Finset ℕ} (hG : CardCondition_8 g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [countEqG_2 hG]; exact a.2)

theorem matrixNthLePow (hbdImpl : SmoothHypersurfacesEffectiveForm) (oneLeExpExp : RingSeminormCoeffConditionCondition) (C : MvPolynomialPolynomialConstBallData carrierInProof_21 g) (hg : 0 < g)
    (hC : C.IsAdmissibleImpl) (submoduleInProof_36 : carrierInProof_21) (ht : (small g : carrierInProof_21) * submoduleInProof_36 = 1) {N : ℕ} (co : Fin N → ℕ × ℤ)
    (hbound : ∀ (R' : Type) [CommRing R'] (ρ : carrierInProof_21 →+* R') (ν : RingSeminorm R'), ν 1 ≤ 1 → ν (ρ submoduleInProof_36) ≤ 2 →
      (∀ p, ν (ρ (C.imLmEqReLm co p)) ≤ 2) → ∀ j, Bd ν (ex^[20 * (g + j + 1)] g) ((C.map ρ).f j))
    {T : Type} [CommRing T] (κ : carrierInProof_21 →+* T) (b : Fin (2 * g) → T) (ν : RingSeminorm T)
    (Φ : T⸨X⸩ ≃ₐ[T] T⸨X⸩) (h1 : ν 1 ≤ 1) (htbImpl : ν (κ submoduleInProof_36) ≤ 2) (hcb : ∀ p, ν (κ (C.imLmEqReLm co p)) ≤ 2)
    (hbbImpl : ∀ h, ν (b h) ≤ 2) (hΦ : CoeffCondition_4 1 Φ)
    (hSingleIdentity : Φ ((C.map κ).instMulIdentityCard b) = single (-(2 * g : ℕ) : ℤ) 1) (S : Finset ℕ) :
    (∀ j ≤ 4 * g + 1, Bd ν (ex^[20 * (5 * g + 2) + 8] g) (Φ ((C.map κ).f j))) ∧
      ν ((C.map κ).matrixNth Φ S) ≤ 2 ^ ex^[20 * (5 * g + 2) + 10] g := by
  classical
  have L := hbdImpl T ν h1
  have mono : ∀ {s s' : ℕ} {y : T⸨X⸩}, Bd ν s y → s ≤ s' → Bd ν s' y := fun hy hss => (L.2.1 _ _ hy).1 _ hss
  set k₀ := 20 * (5 * g + 2) with hk₀
  set s₀ := ex^[k₀] g with hs₀
  have hByIdentity_364 : g ≤ s₀ := by
    have := powLeMul_15 (show 0 ≤ k₀ by omega) g
    simpa using this
  have hSmallIdentity_5 : small g ≤ s₀ := (smallLePow_3 g).trans (powLeMul_15 (by omega) g)
  have hf : ∀ j ≤ 4 * g + 1, Bd ν s₀ ((C.map κ).f j) := fun j hj =>
    mono (hbound T κ ν h1 htbImpl hcb j) (powLeMul_15 (by omega) g)
  have two_le : ∀ {s : ℕ}, 1 ≤ s → (2 : ℝ) ≤ 2 ^ s := fun hs => by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ _ := pow_le_pow_right₀ (by norm_num) hs
  have hRingSeminorm : 1 ≤ s₀ := by omega
  have hsmImpl : ∀ h : Fin (2 * g), Bd ν (2 * s₀) (b h • (C.map κ).f h) := fun h =>
    (L.2.1 _ _ (hf h (by omega))).2.2.2.1 _ ((hbbImpl h).trans (two_le hRingSeminorm))
  have hsum : Bd ν (2 * (2 * s₀)) (∑ h, b h • (C.map κ).f h) := by
    refine L.2.2.1 (Fin (2 * g)) Finset.univ _ (2 * s₀) ?_ fun h _ => hsmImpl h
    rw [Finset.card_univ, Fintype.card_fin]
    calc 2 * g ≤ 2 * s₀ := by omega
      _ ≤ 2 ^ (2 * s₀) := (Nat.lt_two_pow_self).le
  have hfnImpl : Bd ν (2 * (2 * (2 * s₀))) ((C.map κ).instMulIdentityCard b) := by
    have e : (C.map κ).instMulIdentityCard b = ∑ i : Fin 2, ![(C.map κ).f (2 * g), ∑ h, b h • (C.map κ).f h] i := by
      simp [MvPolynomialPolynomialConstBallData.instMulIdentityCard, Fin.sum_univ_two]
    rw [e]
    refine L.2.2.1 (Fin 2) Finset.univ _ (2 * (2 * s₀)) ?_ fun i _ => ?_
    · rw [Finset.card_univ, Fintype.card_fin]
      calc 2 ≤ 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * (2 * s₀)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · fin_cases i
      · exact mono (hf _ (by omega)) (by omega)
      · exact hsum
  set s₁ := ex s₀ with hs₁
  have hAddBoundIdentity_13 := addBound_464 s₀
  have hMonoIdentity_55 : Bd ν s₁ ((C.map κ).instMulIdentityCard b) := mono hfnImpl (by omega)
  have hf₁ : ∀ j ≤ 4 * g + 1, Bd ν s₁ ((C.map κ).f j) := fun j hj => mono (hf j hj) (by omega)
  have hdvd : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
    ((show 2 * g ≤ 4 * g + 2 by omega).trans (Nat.le_self_pow (by norm_num) _))
  set t : T := ((small g / (2 * g) : ℕ) : T) * κ submoduleInProof_36 with adicAbvAddLeMax_2
  have hat : ((2 * g : ℕ) : T) * t = 1 := by
    rw [adicAbvAddLeMax_2, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    have := congrArg κ ht
    simpa using this
  have hPowBound_97 : ν t ≤ 2 ^ s₁ := by
    have e1 : ν t ≤ ((small g / (2 * g) : ℕ) : ℝ) * 2 :=
      (map_mul_le_mul ν _ _).trans (mul_le_mul (nBound_18 ν h1 _) htbImpl (by positivity) (by positivity))
    have e2 : ((small g / (2 * g) : ℕ) : ℝ) * 2 ≤ ((2 * s₀ : ℕ) : ℝ) := by
      have : small g / (2 * g) ≤ s₀ := (Nat.div_le_self _ _).trans hSmallIdentity_5
      have : ((small g / (2 * g) : ℕ) : ℝ) ≤ s₀ := by exact_mod_cast this
      push_cast
      linarith
    have e3Impl : ((2 * s₀ : ℕ) : ℝ) ≤ 2 ^ s₁ := by
      have : 2 * s₀ < 2 ^ s₁ := lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
      exact_mod_cast this.le
    exact e1.trans (e2.trans e3Impl)
  have hCoeffIdentity_2 : ∀ j ≤ 4 * g + 1, Bd ν (ex^[k₀ + 8] g) (Φ ((C.map κ).f j)) := fun j hj => by
    have h := oneLeExpExp T ν (2 * g) s₁ t ((C.map κ).instMulIdentityCard b) ((C.map κ).f j) Φ (by omega) (by omega) hat h1 hPowBound_97 hΦ
      hSingleIdentity hMonoIdentity_55 (hf₁ j hj)
    refine mono h ?_
    have e : ex^[6] s₁ = ex^[k₀ + 7] g := by
      rw [show k₀ + 7 = 6 + (k₀ + 1) by omega, Function.iterate_add_apply, Function.iterate_succ_apply' ex k₀ g]
    rw [e]
    exact powLeMul_15 (by omega) g
  refine ⟨hCoeffIdentity_2, ?_⟩
  set s₂ := ex^[k₀ + 8] g with hs₂
  have hcell : CardCondition_8 g C.cardLeDistBound := ⟨hC.card, hC.range⟩
  have hNormLeX : ∀ a c : Fin g, ν ((Matrix.of fun a b : Fin g => (Φ ((C.map κ).f (Nat.nth (· ∉ (C.map κ).cardLeDistBound) a))).coeff
      (-(Nat.nth (· ∉ S) b : ℤ))) a c) ≤ 2 ^ ex s₂ := fun a c => by
    have hlt : Nat.nth (· ∉ C.cardLeDistBound) a < 2 * g := nthLtMul_2 hcell a
    simp only [Matrix.of_apply]
    exact (L.2.1 _ _ (hCoeffIdentity_2 _ (by change Nat.nth (· ∉ C.cardLeDistBound) a ≤ 4 * g + 1; omega))).2.2.2.2.2 _ (by omega)
  have hg₂ : Fintype.card (Fin g) ≤ ex s₂ := by
    rw [Fintype.card_fin]
    have := addBound_464 s₂
    have := powLeMul_15 (show 0 ≤ k₀ + 8 by omega) g
    simp only [Function.iterate_zero, id] at this
    omega
  have hdetImpl := (L.2.2.2.2 (Fin g) _ (ex s₂) hg₂ hNormLeX).1
  have e : ex (ex s₂) = ex^[k₀ + 10] g := by
    rw [show k₀ + 10 = k₀ + 8 + 1 + 1 by omega, Function.iterate_succ_apply' ex (k₀ + 8 + 1) g,
      Function.iterate_succ_apply' ex (k₀ + 8) g]
  rw [← e]
  exact hdetImpl

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.NthLtOfLtCountAndIffRightIffImpTheory
