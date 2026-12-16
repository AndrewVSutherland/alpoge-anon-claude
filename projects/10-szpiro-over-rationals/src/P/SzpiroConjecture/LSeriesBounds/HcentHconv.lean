module
public import P.SzpiroConjecture.LSeriesBounds.SizeRoot
public import P.SzpiroConjecture.LSeriesBounds.MulNonnegRpowNonneg
public import P.SzpiroConjecture.LSeriesBounds.HboundWBound
public import P.SzpiroConjecture.LSeriesBounds.HCoeffIcoIci

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem divisorsLeMul (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * √(n : ℝ) := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n.sqrt ∪ (Finset.Icc 1 n.sqrt).image (n / ·) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨e, he⟩, hn⟩ := hd
    have hd0Impl : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; exact hn (by simpa using he))
    rcases Nat.le_sqrt_of_eq_mul he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨hd0Impl, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_Icc.2 ⟨he0, h⟩, ?_⟩)
      rw [he, Nat.mul_div_cancel _ he0]
  have hcard : n.divisors.card ≤ 2 * n.sqrt := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_image_le (s := Finset.Icc 1 n.sqrt) (f := (n / ·))
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1 h2
    omega
  calc (n.divisors.card : ℝ) ≤ ((2 * n.sqrt : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * √(n : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

private theorem lSeriesLePow (a : ℕ → ℤ) (ha : DivisorsCardCondition a) {s : ℂ}
    (hs : 4 ≤ s.re) (n : ℕ) :
    ‖LSeries.term (fun n => (a n : ℂ)) s n‖ ≤ 2 / ((n : ℝ) ^ 3) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    have hn0Impl : (0 : ℝ) < n := by linarith
    have h1 : ‖(a n : ℂ)‖ ≤ 2 * n := by
      rw [Complex.norm_intCast]
      calc |(a n : ℝ)| ≤ n.divisors.card * √(n : ℝ) := ha n
        _ ≤ 2 * √(n : ℝ) * √(n : ℝ) := by
          gcongr; exact divisorsLeMul   n
        _ = 2 * n := by rw [mul_assoc, Real.mul_self_sqrt hn0Impl.le]
    have h2 : (n : ℝ) ^ (4 : ℝ) ≤ (n : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hn1 hs
    have h3 : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (4 : ℕ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ‖(a n : ℂ)‖ * (n : ℝ) ^ 3 ≤ 2 * n * n ^ 3 := by gcongr
      _ = 2 * (n : ℝ) ^ (4 : ℝ) := by rw [h3]; ring
      _ ≤ 2 * (n : ℝ) ^ s.re := by gcongr

private theorem sumBound_44 : ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) ≤ 1 / 2 := by
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, 2 / (((i : ℝ) + 2) ^ 3) ≤
      1 / 2 - 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hx : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have he : 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) - 1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) =
          2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        field_simp; ring
      have hb : 2 / (((N : ℝ) + 2) ^ 3) ≤ 2 / (((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        nlinarith
      have hc : 1 / ((((N + 1 : ℕ) : ℝ) + 1) * (((N + 1 : ℕ) : ℝ) + 2)) =
          1 / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
        push_cast; ring_nf
      rw [hc]
      linarith
  exact Real.tsum_le_of_sum_range_le (fun n => by positivity)
    fun N => (key N).trans (sub_le_self _ (by positivity))

private theorem normBoundInProof_18 (a : ℕ → ℤ) (G : ℂ → ℂ) (h1 : a 1 = 1) (ha : DivisorsCardCondition a)
    (hG : DifferentiableLSeriesCondition a G) (s : ℂ) (hs : 4 ≤ s.re) : ‖G s - 1‖ ≤ 1 / 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ, T = LSeries.term (fun n => (a n : ℂ)) s := ⟨_, rfl⟩
  have hb : ∀ n : ℕ, ‖T (n + 2)‖ ≤ 2 / (((n : ℝ) + 2) ^ 3) := fun n => by
    have := lSeriesLePow a ha hs (n + 2)
    rw [hT]; push_cast at this; exact this
  have hsum : Summable fun n : ℕ => 2 / (((n : ℝ) + 2) ^ 3) := by
    have h := (summable_nat_add_iff 2).2 ((Real.summable_one_div_nat_pow (p := 3)).2 (by norm_num))
    refine (h.mul_left 2).congr fun n => ?_
    push_cast; ring
  have hsTImpl : Summable fun n => ‖T (n + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  have hT' : Summable T := (summable_nat_add_iff 2).1 (Summable.of_norm hsTImpl)
  have hMvPolynomialEqZero : G s = 1 + ∑' n, T (n + 2) := by
    rw [hG.2 s (by linarith), LSeries, ← hT, ← hT'.sum_add_tsum_nat_add 2]
    simp [Finset.sum_range_succ, hT, h1]
  rw [hMvPolynomialEqZero, add_sub_cancel_left]
  calc ‖∑' n, T (n + 2)‖ ≤ ∑' n, ‖T (n + 2)‖ := norm_tsum_le_tsum_norm hsTImpl
    _ ≤ ∑' n : ℕ, 2 / (((n : ℝ) + 2) ^ 3) := hsTImpl.tsum_le_tsum hb hsum
    _ ≤ 1 / 2 := sumBound_44

private theorem iteratedDerivLeB (hconv : CuspFormIteratedDerivCondition)
    (hBornologyLeLog : CuspFormExpCondition) (valuationInProof_86 : DifferentiableExpCondition_6) {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (G : ℂ → ℂ) (r : ℕ) (B : ℝ) (hM : 1 ≤ M) (hf : QExpansionCoeffCondition f a) (h1 : a 1 = 1)
    (ha : DivisorsCardCondition a) (hG : DifferentiableLSeriesCondition a G) (hB : FactorialLogCondition f G r B) :
    ‖iteratedDeriv r G 1‖ ≤ B := by
  rcases hB with ⟨hfe, rfl⟩ | ⟨hnz, n, rfl⟩
  · exact hconv r M f a G hM hf ha hG hfe
  · have hM0Impl : (0 : ℝ) < M := by exact_mod_cast hM
    have differentiableOnEqExp : 0 ≤ log (M : ℝ) := log_nonneg (by exact_mod_cast hM)
    have h := valuationInProof_86 r n G (log M) differentiableOnEqExp hG.1 hnz (normBoundInProof_18 a G h1 ha hG)
      (hBornologyLeLog M f a G hM hf ha hG)
    have he : exp (log (M : ℝ) / ((n  : ℝ) + 1)) = (M : ℝ) ^ (1 / ((n : ℝ) + 1)) := by
      rw [rpow_def_of_pos hM0Impl, mul_one_div]
    rwa [he] at h

private theorem oneLeSizeRoot_2 {ε K : ℝ} (hε : 0 < ε)
    (hLtInProof_11 : ε < 1 / 5) (hK : 1 ≤ K) (naturalInequalityAt_7 : NaturalInequalityAt ε K) (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (hminImpl : IsGloballyMinimal W) :
    1 ≤ 3 * sizeRoot ε K (corollariesInProof_3 W) * twoCubicInProof (W.map (Int.castRingHom ℝ)) := by
  set X : ℝ := max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) with hAlgebraMapEqEval
  have hMaxIdentity_46 : maxInProof_4 (W.map (Int.castRingHom ℂ)) = X := by
    simp [hAlgebraMapEqEval, maxInProof_4, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆,
      Complex.norm_intCast]
  have hAevalEqInr : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ
  have hR := hcontContinuous_2 _ hAevalEqInr
  have hXR : max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) =
      X := by
    simp [hAlgebraMapEqEval, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, sq_abs]
  have hX1 : 0 < X := by
    rcases eq_or_ne (W.c₄ : ℝ) 0 with h4 | h4
    · have h6Impl : (W.c₆ : ℝ) ≠ 0 := by
        intro h6Impl
        have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
          exact_mod_cast W.c_relation
        rw [h4, h6Impl] at hrel
        exact hΔ (by exact_mod_cast (show (W.Δ : ℝ) = 0 by linarith))
      exact lt_max_of_lt_right (pow_pos (abs_pos.2 h6Impl) 2)
    · exact lt_max_of_lt_left (pow_pos (abs_pos.2 h4) 3)
  have hp : 0 < X ^ (1 / 12 : ℝ) := rpow_pos_of_pos hX1 _
  have hle : X ^ (1 / 12 : ℝ) ≤ sizeRoot ε K (corollariesInProof_3 W) := by
    rw [← hMaxIdentity_46]
    exact mulNonnegRpowNonneg ε K hε hLtInProof_11 hK naturalInequalityAt_7 W hΔ hminImpl
  rw [hXR, rpow_neg hX1.le] at hR
  have honeImpl : 1 ≤ sizeRoot ε K (corollariesInProof_3 W) * (X ^ (1 / 12 : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hp]
    exact hle
  calc (1 : ℝ) ≤ sizeRoot ε K (corollariesInProof_3 W) * (X ^ (1 / 12 : ℝ))⁻¹ := honeImpl
    _ = 3 * sizeRoot ε K (corollariesInProof_3 W) * (1 / 3 * (X ^ (1 / 12 : ℝ))⁻¹) := by ring
    _ ≤ 3 * sizeRoot ε K (corollariesInProof_3 W) * twoCubicInProof (W.map (Int.castRingHom ℝ)) :=
        mul_le_mul_of_nonneg_left hR (by linarith [hp.trans_le hle])

private theorem nBound_4 (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ ShortWeierstrassPoint A B) (N : ℕ)
    (hN : ∀ s : Finset (ShortWeierstrassPoint A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    cardTorsion W ≤ N := by
  unfold cardTorsion
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

section Pairing

variable {G : Type*} [AddCommGroup G] {h : G → ℝ}

private lemma valueEqZero_404
    (hparImpl : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) : h 0 = 0 := by
  have := hparImpl 0 0
  simp only [add_zero, sub_zero] at this
  linarith

private lemma addIdentity_291
    (hparImpl : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) (x y z : G) :
    h (x + y + z) = h (x + y) + h (y + z) + h (x + z) - h x - h y - h z := by
  have p2 := hparImpl (x + y) z
  have p3Impl := hparImpl (x + z) y
  have primrecGtPair := hparImpl x (y - z)
  have primrecGt := hparImpl y z
  rw [show x + z + y = x + y + z by abel, show x + z - y = x - y + z by abel] at p3Impl
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x - y + z by abel] at primrecGtPair
  linarith

private lemma sumIdentity_199
    (hparImpl : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) (z : G) :
    h ((∑ i, v i • P i) + z) - h (∑ i, v i • P i) - h z =
      ∑ i, (v i : ℝ) * (h (P i + z) - h (P i) - h z) := by
  let φ : G →+ ℝ := AddMonoidHom.mk' (fun x => h (x + z) - h x - h z) fun x y => by
    have := addIdentity_291 hparImpl x y z
    linarith
  have := map_sum φ (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at this
  exact this

private lemma sumIdentity_201
    (hparImpl : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) :
    h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) := by
  have h0 := valueEqZero_404 hparImpl
  have extInProof_4 := hparImpl (∑ i, v i • P i) (∑ i, v i • P i)
  rw [sub_self, h0] at extInProof_4
  have e1 := sumIdentity_199 hparImpl v P (∑ i, v i • P i)
  have e2 : ∀ i, h (P i + ∑ i, v i • P i) - h (P i) - h (∑ i, v i • P i) =
      ∑ j, (v j : ℝ) * (h (P j + P i) - h (P j) - h (P i)) := by
    intro i
    have := sumIdentity_199 hparImpl v P (P i)
    rw [add_comm (P i)]
    linarith
  have logbInProof_3 : 2 * h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ) := by
    rw [show 2 * h (∑ i, v i • P i) = h ((∑ i, v i • P i) + ∑ i, v i • P i) -
      h (∑ i, v i • P i) - h (∑ i, v i • P i) by linarith, e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (P j) (P i)]
    ring
  have hExpBound_9 : ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) =
      (∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hExpBound_9]
  linarith

end Pairing

private lemma powLeProd {k : ℕ} (a : Fin k → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (ha : ∀ l, μ ≤ a l) (l : Fin k) : a l * μ ^ (k - 1) ≤ ∏ m, a m := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ l)]
  have hcard : (Finset.univ.erase l).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (hμ.trans (ha l))
  rw [← hcard, ← Finset.prod_const]
  gcongr with m hm
  all_goals first | exact hμ | exact ha _

private lemma notIsOfFinAddOrder {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (hvImpl : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro ht
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  have hsum : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp_rw [mul_smul, ← Finset.smul_sum, natCast_zsmul]
    exact hnx
  have hzeroImpl := Fintype.linearIndependent_iff.mp hP _ hsum
  refine hvImpl (funext fun i => ?_)
  rcases mul_eq_zero.mp (hzeroImpl i) with h | h
  · exact absurd h (by exact_mod_cast hn.ne')
  · exact h

private lemma powBoundInProof_1240 (k : ℕ) : (4 / 3 : ℝ) ^ (k * (k - 1) / 2) ≤ (4 / 3) ^ (k * k) :=
  pow_le_pow_right₀ (by norm_num)
    ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1)))

private theorem baseChangeEqSubmodule {c : ℝ} (hc : 0 < c)
    (primeCondition_27 : ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → IsScalingMinimal A B → ∀ P : ShortWeierstrassPoint A B,
      ¬ IsOfFinAddOrder P → c * logCurveHeight A B ≤ filterLimUnder P)
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) (hminImpl : IsGloballyMinimal W) {k : ℕ}
    (P : Fin k → (W.baseChange ℚ).toAffine.Point) (hP : LinearIndependent ℤ P) :
    1 ≤ (4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ k * canonicalHeightsPoly (W.baseChange ℚ) P ∧
      ∃ Q : Fin k → (W.baseChange ℚ).toAffine.Point,
        Submodule.span ℤ (Set.range Q) = Submodule.span ℤ (Set.range P) ∧ ∀ i,
          limUnderAtTop_3 (W.baseChange ℚ) (Q i) ≤
            (4 / 3) ^ (k * k) * (2 / c) ^ (k - 1) * canonicalHeightsPoly (W.baseChange ℚ) P := by
  obtain ⟨A₀, B₀, e, hdisc, hred, -, carrierInProof_15⟩ :=
    hboundWBound cRelationKey powIdentityAddIdentity.1 W hΔ hminImpl
  have hparImpl := powIdentityAddIdentity.2.2.1
  have hBaseChange_2 : ∀ x y,
      limUnderAtTop_3 (W.baseChange ℚ) (x + y) + limUnderAtTop_3 (W.baseChange ℚ) (x - y) =
      2 * limUnderAtTop_3 (W.baseChange ℚ) x + 2 * limUnderAtTop_3 (W.baseChange ℚ) y := by
    intro x y
    simp only [carrierInProof_15, map_add, map_sub]
    exact hparImpl A₀ B₀ hdisc (e x) (e y)
  have hμ₀ : 0 < c / 2 := half_pos hc
  have hsize : log 2 ≤ logCurveHeight A₀ B₀ := by
    unfold logCurveHeight
    exact log_le_log two_pos (le_max_right _ _)
  have hμ : c / 2 ≤ c * logCurveHeight A₀ B₀ := by
    have := Real.log_two_gt_d9
    nlinarith
  have hBaseChange : ∀ v : Fin k → ℤ, v ≠ 0 →
      c * logCurveHeight A₀ B₀ ≤ limUnderAtTop_3 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v hvImpl
    rw [carrierInProof_15]
    refine primeCondition_27 A₀ B₀ hdisc hred _ fun ht => notIsOfFinAddOrder hP hvImpl ?_
    have ht' : IsOfFinAddOrder (e (∑ i, v i • P i)) := ht
    exact (Function.Injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom) e.injective).mp ht'
  let matrixInProof_20 : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    (limUnderAtTop_3 (W.baseChange ℚ) (P i + P j) - limUnderAtTop_3 (W.baseChange ℚ) (P i) -
      limUnderAtTop_3 (W.baseChange ℚ) (P j)) / 2
  have hform : ∀ v : Fin k → ℤ, ∑ i, ∑ j, matrixInProof_20 i j * (v i : ℝ) * (v j : ℝ) =
      limUnderAtTop_3 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v
    rw [sumIdentity_201 hBaseChange_2 v P]
    rfl
  have hsymm : matrixInProof_20.IsSymm := by
    ext i j
    simp only [matrixInProof_20, Matrix.transpose_apply, Matrix.of_apply, add_comm (P i) (P j)]
    ring
  obtain ⟨U, hU⟩ := sumIdentity_160 k matrixInProof_20 (c * logCurveHeight A₀ B₀) hsymm (hμ₀.trans_le hμ)
    fun v hvImpl => (hBaseChange v hvImpl).trans_eq (hform v).symm
  let Q : Fin k → (W.baseChange ℚ).toAffine.Point := fun l =>
    ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have mulLeAdd : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have hz : ∀ i, (U : Matrix (Fin k) (Fin k) ℤ) l i = 0 := fun i => congrFun hl i
    have h1 : ((U : Matrix (Fin k) (Fin k) ℤ) *
        ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)) l l = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    simp [hz] at h1
  have hQ : ∀ l, c / 2 ≤ limUnderAtTop_3 (W.baseChange ℚ) (Q l) :=
    fun l => hμ.trans (hBaseChange _ (mulLeAdd l))
  have hOfRealHom : ∏ m, limUnderAtTop_3 (W.baseChange ℚ) (Q m) ≤
      (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * matrixInProof_20.det :=
    (Finset.prod_congr rfl fun m _ => (hform _).symm).trans_le hU
  have hlowImpl : (c / 2) ^ k ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * matrixInProof_20.det := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin k => c / 2)
      (fun _ _ => hμ₀.le) (fun l _ => hQ l)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this.trans hOfRealHom
  have hdetImpl : 0 ≤ matrixInProof_20.det := by
    have h1 : 0 < (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * matrixInProof_20.det := (pow_pos hμ₀ k).trans_le hlowImpl
    exact (pos_of_mul_pos_right h1 (by positivity)).le
  have hreg : canonicalHeightsPoly (W.baseChange ℚ) P = matrixInProof_20.det := rfl
  have hinv : ∀ j : ℕ, (c / 2) ^ j * (2 / c) ^ j = 1 := by
    intro j
    rw [← mul_pow, show c / 2 * (2 / c) = 1 by field_simp, one_pow]
  have hback : ∀ i,
      P i = ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l • Q l := by
    intro i
    have hMatrix_9 : ∀ m, ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l *
        (U : Matrix (Fin k) (Fin k) ℤ) l m = if i = m then 1 else 0 := by
      intro m
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
    simp only [Q, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hMatrix_9, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine ⟨?_, Q, le_antisymm ?_ ?_, fun l => ?_⟩
  · rw [hreg]
    calc (1 : ℝ) = (c / 2) ^ k * (2 / c) ^ k := (hinv k).symm
      _ ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * matrixInProof_20.det * (2 / c) ^ k :=
          mul_le_mul_of_nonneg_right hlowImpl (by positivity)
      _ ≤ (4 / 3 : ℝ) ^ (k * k) * matrixInProof_20.det * (2 / c) ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (powBoundInProof_1240 k) hdetImpl)
            (by positivity)
      _ = (4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ k * matrixInProof_20.det := by ring
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [hback i]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have listHeightLog : 0 ≤ limUnderAtTop_3 (W.baseChange ℚ) (Q l) := hμ₀.le.trans (hQ l)
    have hstepImpl : limUnderAtTop_3 (W.baseChange ℚ) (Q l) * (c / 2) ^ (k - 1) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * matrixInProof_20.det :=
      (powLeProd (fun m => limUnderAtTop_3 (W.baseChange ℚ) (Q m)) hμ₀.le hQ l).trans
        hOfRealHom
    rw [hreg]
    calc limUnderAtTop_3 (W.baseChange ℚ) (Q l)
        = limUnderAtTop_3 (W.baseChange ℚ) (Q l) * (c / 2) ^ (k - 1) * (2 / c) ^ (k - 1) := by
          rw [mul_assoc, hinv, mul_one]
      _ ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * matrixInProof_20.det * (2 / c) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right hstepImpl (by positivity)
      _ ≤ (4 / 3 : ℝ) ^ (k * k) * matrixInProof_20.det * (2 / c) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (powBoundInProof_1240 k) hdetImpl)
            (by positivity)
      _ = (4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ (k - 1) * matrixInProof_20.det := by ring

theorem hcentHconv (hconv : CuspFormIteratedDerivCondition) (hBornologyLeLog : CuspFormExpCondition) (valuationInProof_86 : DifferentiableExpCondition_6) :
    NaturalInequalityAtPrimeCondition := by
  intro ε K c t hε hLtInProof_11 hK naturalInequalityAt_7 hc primeCondition_27 isOfFinAddOrderInProof_6 W L M f G r k B hCoeffInProof_9 hG hB P hP
  obtain ⟨hΔ, hminImpl, -, hM, hf⟩ := hCoeffInProof_9
  have hE := baseChangeLFunction W hΔ hminImpl
  have hcent := iteratedDerivLeB hconv hBornologyLeLog valuationInProof_86 f _ G r B hM hf
    hE.2.1 (corollariesCorollariesPrime W _ hE) hG hB
  obtain ⟨A₀, B₀, e, hdisc, -, -, -⟩ :=
    hboundWBound cRelationKey powIdentityAddIdentity.1 W hΔ hminImpl
  have hT : cardTorsion (W.baseChange ℚ) ≤ t := nBound_4 _ e t (isOfFinAddOrderInProof_6 A₀ B₀ hdisc)
  have mvPowerSeriesPderiv := oneLeSizeRoot_2 hε hLtInProof_11 hK naturalInequalityAt_7 W hΔ hminImpl
  obtain ⟨hreg, Q, hspanImpl, hQ⟩ := baseChangeEqSubmodule hc primeCondition_27 W hΔ hminImpl P hP
  refine ⟨?_, Q, hspanImpl, hQ⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hcent
  have h2 : (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hx : 0 ≤ B * (t : ℝ) ^ 2 := by positivity
  calc ‖iteratedDeriv r G 1‖ * (cardTorsion (W.baseChange ℚ) : ℝ) ^ 2 ≤ B * (t : ℝ) ^ 2 :=
        mul_le_mul hcent h2 (by positivity) hB0
    _ ≤ B * (t : ℝ) ^ 2 * ((3 * sizeRoot ε K (corollariesInProof_3 W) *
          twoCubicInProof (W.map (Int.castRingHom ℝ))) *
          ((4 / 3 : ℝ) ^ (k * k) * (2 / c) ^ k * canonicalHeightsPoly (W.baseChange ℚ) P)) :=
        le_mul_of_one_le_right hx (one_le_mul_of_one_le_of_one_le mvPowerSeriesPderiv hreg)
    _ = _ := by ring

end Corollaries
