import P.DiophantineApplications.TwoAdicResidueFields.InjectiveEqAlgebraMap

noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven TwoAdicEighthPowers

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {E : Derivation K F F} {u θ η : Fin 4 → F} {δ : F → F}
variable (E u θ η δ) in
def tendstoGtCoeff : List F := [1, germFilter u 0, germFilter u 1, germFilter u 2, subalgebraInProof_6 E u, germFilter u 0 * adjugateEqDet E u ^ 7, inrEqPow u * colIdentity_3 E u ^ 4, inrEqPow u * ZcImpl E u θ ^ 4,
  submoduleInProof_19 E u θ η δ, submoduleSubfield E u θ η δ 1, germFilter u 0 * Yc E u θ η δ ^ 4, germFilter u 0 * subringIdentityColIdentity E u 0 3 ^ 8, germFilter u 0 * NumberFieldIsCMCondition E u δ ^ 8,
  subringIdentityColIdentity E u 1 3 * subringIdentityColIdentity E u 0 3 ^ 2 / 56, ZcImpl E u θ - subringIdentityColIdentity E u 1 3 * subringIdentityColIdentity E u 0 3 ^ 2 / 56,
  -submoduleSubfieldGermFilter E u θ η δ * subringIdentityColIdentity E u 0 3 ^ 2 / 56, Yc E u θ η δ - -submoduleSubfieldGermFilter E u θ η δ * subringIdentityColIdentity E u 0 3 ^ 2 / 56,
  δ (germFilter u 0) / germFilter u 0 * subringIdentityColIdentity E u 1 3, δ (germFilter u 1) / germFilter u 1 * subringIdentityColIdentity E u 0 3, δ (germFilter u 1) / germFilter u 1,
  submoduleSubfieldGermFilter E u θ η δ / subalgebraInProof_6 E u * subringIdentityColIdentity E u 1 3, subringIdentityColIdentity E u 1 3]
section
variable {σ : Type} [SetLike σ F] [SubringClass σ F] {O : σ}
variable (E u θ η δ O) in
structure CoeffEvalCondition : Prop extends Dt E u θ η where
  contDiffAtInProof : ∀ g ∈ O, E g ∈ O
  ddImpl : ∀ g ∈ O, δ g ∈ O
  g : ∀ i, i ≠ 0 → germFilter u i ∈ O ∧ (germFilter u i)⁻¹ ∈ O
  c : ∀ i, θ i ∈ O ∧ η i ∈ O
  valuationSubringMembership : (7 : F)⁻¹ ∈ O
variable (h : CoeffEvalCondition E u θ η δ O)
include h
omit [CharZero F] in
theorem CoeffEvalCondition.all : ∀ i, i ≠ 0 → subringIdentityColIdentity E u i 3 ∈ O ∧ E (subringIdentityColIdentity E u i 3) ∈ O ∧ morSubalgebraEndGt E u θ η δ i 3 ∈ O ∧ δ (germFilter u i) / germFilter u i ∈ O :=
  fun i hi => by
    have a : subringIdentityColIdentity E u i 3 ∈ O := by
      rw [← h.toDt.existsIsIntegralStar, subringIdentity, div_eq_mul_inv]; exact mul_mem (h.contDiffAtInProof _ (h.g i hi).1) (h.g i hi).2
    exact ⟨a, h.contDiffAtInProof _ a, add_mem (sub_mem (h.c i).2 (h.c 3).2) (h.ddImpl _ (sub_mem a (sub_mem (h.c i).1 (h.c 3).1))),
      by rw [div_eq_mul_inv]; exact mul_mem (h.ddImpl _ (h.g i hi).1) (h.g i hi).2⟩
omit [CharZero F] in
theorem CoeffEvalCondition.inrEqPow : ∃ r ∈ O, inrEqPow u = germFilter u 0 * r :=
  ⟨_, mul_mem (h.g 1 (by decide)).1 (pow_mem (h.g 2 (by decide)).2 3), by rw [FourTermFunctionFields.inrEqPow]; ring⟩
theorem CoeffEvalCondition.adjoinEqA : ∃ β ∈ O, ∃ β' ∈ O, ZcImpl E u θ = subringIdentityColIdentity E u 1 3 * (E (subringIdentityColIdentity E u 0 3) + subringIdentityColIdentity E u 0 3 ^ 2 / 7) + β * subringIdentityColIdentity E u 0 3 + β' := by
  obtain ⟨_, _, -⟩ := h.all 1 (by decide)
  have := (h.c 0).1; have := (h.c 3).1; have := h.valuationSubringMembership
  exact ⟨12 * 7⁻¹ * subringIdentityColIdentity E u 1 3 * (θ 0 - θ 3) - E (subringIdentityColIdentity E u 1 3) - subringIdentityColIdentity E u 1 3 ^ 2, by vr,
    -(6 * 7⁻¹ * subringIdentityColIdentity E u 1 3 * (θ 0 - θ 3) ^ 2), by vr, by simp only [ZcImpl, colIdentity_3, colIdentity, psImpl]; ring⟩
omit [CharZero F] in
theorem CoeffEvalCondition.rangeInclusion : subalgebraInProof_6 E u ∈ O ∧ submoduleSubfieldGermFilter E u θ η δ ∈ O ∧ ((subalgebraInProof_6 E u)⁻¹ ∈ O → submoduleSubfield E u θ η δ 1 ∈ O) := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  have : submoduleSubfieldGermFilter E u θ η δ ∈ O := by rw [submoduleSubfieldGermFilter]; vr
  exact ⟨by rw [subalgebraInProof_6, colIdentity]; vr, this, fun _ => by rw [submoduleSubfield, div_eq_mul_inv (submoduleSubfieldGermFilter E u θ η δ)]; vr⟩
theorem CoeffEvalCondition.pointSubmodule_2 (M0 : subalgebraInProof_6 E u ≠ 0) {r r' : F} (hr : r ∈ O) (hr' : r' ∈ O) (e : δ (adjugateEqDet E u) = adjugateEqDet E u * r + r')
    (h0 : δ (germFilter u 0) / germFilter u 0 ∈ O) : ∃ β ∈ O, ∃ β' ∈ O,
      Yc E u θ η δ = -submoduleSubfieldGermFilter E u θ η δ * (E (subringIdentityColIdentity E u 0 3) + subringIdentityColIdentity E u 0 3 ^ 2 / 7) + β * subringIdentityColIdentity E u 0 3 + β' := by
  obtain ⟨_, _, _, -⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.rangeInclusion
  have := h.valuationSubringMembership
  obtain ⟨n, hn⟩ : ∃ n, n = r * subalgebraInProof_6 E u - (morSubalgebraEndGt E u θ η δ 1 3 * E (subringIdentityColIdentity E u 2 3) - morSubalgebraEndGt E u θ η δ 2 3 * E (subringIdentityColIdentity E u 1 3)) +
    subalgebraInProof_6 E u * (δ (germFilter u 0) / germFilter u 0) * 7⁻¹ := ⟨_, rfl⟩
  have : n ∈ O := by rw [hn]; vr
  refine ⟨n - submoduleSubfieldGermFilter E u θ η δ * (subringIdentityColIdentity E u 2 3 - subringIdentityColIdentity E u 1 3) * 7⁻¹, by vr, (subringIdentityColIdentity E u 2 3 - subringIdentityColIdentity E u 1 3) * n +
    submoduleSubfieldGermFilter E u θ η δ * (E (subringIdentityColIdentity E u 1 3) - E (subringIdentityColIdentity E u 2 3)) + r' * subalgebraInProof_6 E u, by vr, ?_⟩
  have e1 := mul_div_cancel₀ (submoduleSubfieldGermFilter E u θ η δ) M0
  rw [Yc, submoduleSubfield, submoduleInProof_19, e, hn]
  generalize submoduleSubfieldGermFilter E u θ η δ / subalgebraInProof_6 E u = ρ at e1
  simp only [submoduleSubfieldGermFilter, colIdentity, adjugateEqDet, map_add, map_sub] at e1 ⊢
  linear_combination -(subringIdentityColIdentity E u 0 3 - subringIdentityColIdentity E u 1 3 + subringIdentityColIdentity E u 2 3) * subringIdentityColIdentity E u 0 3 / 7 * e1
theorem CoeffEvalCondition.vEqAlgebraicIndependent (h0 : germFilter u 0 ∈ O ∧ (germFilter u 0)⁻¹ ∈ O) : germFilter u 0 * adjugateEqDet E u ^ 7 ∈ O ∧ FourTermFunctionFields.inrEqPow u * colIdentity_3 E u ^ 4 ∈ O ∧
    FourTermFunctionFields.inrEqPow u * ZcImpl E u θ ^ 4 ∈ O ∧ submoduleInProof_19 E u θ η δ ∈ O ∧ (subalgebraInProof_6 E u ≠ 0 → germFilter u 0 * Yc E u θ η δ ^ 4 ∈ O) ∧
    germFilter u 0 * subringIdentityColIdentity E u 0 3 ^ 8 ∈ O ∧ germFilter u 0 * NumberFieldIsCMCondition E u δ ^ 8 ∈ O := by
  obtain ⟨_, _, _, _⟩ := h.all 1 (by decide)
  obtain ⟨_, _, _, -⟩ := h.all 2 (by decide)
  obtain ⟨_, _, -⟩ := h.rangeInclusion
  obtain ⟨r, _, e⟩ := h.inrEqPow
  obtain ⟨b, _, b', _, e'⟩ := h.adjoinEqA
  have := h.valuationSubringMembership; have := h0.1
  have c : subringIdentityColIdentity E u 0 3 ∈ O := by rw [← h.toDt.existsIsIntegralStar, subringIdentity, div_eq_mul_inv]; exact mul_mem (h.contDiffAtInProof _ h0.1) h0.2
  have x : δ (germFilter u 0) / germFilter u 0 ∈ O := by rw [div_eq_mul_inv]; exact mul_mem (h.ddImpl _ h0.1) h0.2
  have g : adjugateEqDet E u ∈ O := by rw [adjugateEqDet]; vr
  have := h.contDiffAtInProof _ c; have := h.contDiffAtInProof _ g; have dg := h.ddImpl _ g
  refine ⟨by vr, by rw [e, colIdentity_3, colIdentity]; vr, by rw [e, e', div_eq_mul_inv]; vr, by rw [submoduleInProof_19, colIdentity, colIdentity]; vr, fun M0 => ?_, by vr,
    by rw [NumberFieldIsCMCondition]; vr⟩
  obtain ⟨b, _, b', _, e⟩ := h.pointSubmodule_2 M0 (zero_mem _) dg (by ring) x
  rw [e, div_eq_mul_inv]; vr
end

theorem algebraMapMemEval {w v : Valuation F Γ} {t : F} {Y : Γ} (hvImpl : PlaceImpl K v) (ht : primrecSucc (v t) = 1)
    (h : CoeffEvalCondition E u θ η δ v.valuationSubring) (hd : ∀ g, v (δ g) ≤ v g) (hm : primrecSucc (v (germFilter u 0)) = (8 : ℕ))
    (subringEqOne : ∀ x ∈ tendstoGtCoeff E u θ η δ, ∀ y ∈ tendstoGtCoeff E u θ η δ, v y < v x → w y < w x) (valuationInProof_88 : v (subalgebraInProof_6 E u) = 1) (va : v (subringIdentityColIdentity E u 1 3) = 1)
    (valuationLePow_5 : v (germFilter u 0 * Yc E u θ η δ ^ 4) = 1) (h2 : w 2 < 1) (subalgebraIdentity_20 : w (subalgebraInProof_6 E u) = 1) (expInProof_15 : w (subringIdentityColIdentity E u 1 3) = 1)
    (hY : w 2 ≤ Y) (hz : w (germFilter u 0 * ZcImpl E u θ ^ 4) ≤ w 2 ^ 12) (hA : w (submoduleSubfield E u θ η δ 1) ≤ Y)
    (hJImpl : w (germFilter u 0 * NumberFieldIsCMCondition E u δ ^ 8) < w 2 ^ 8) : w (germFilter u 0 * Yc E u θ η δ ^ 4) < Y ^ 4 := by
  have g0Impl := h.toDt.g0Impl 0
  have M0 : subalgebraInProof_6 E u ≠ 0 := fun z => by simpa [z] using valuationInProof_88
  have x0 : δ (germFilter u 0) / germFilter u 0 ∈ v.valuationSubring := by
    show v _ ≤ 1
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 g0Impl))]; exact hd _
  obtain ⟨r, hr, e⟩ := polynomialDvdP (hd (adjugateEqDet E u))
  obtain ⟨b, b1Impl, b', b2Impl, e1⟩ := h.pointSubmodule_2 M0 hr (zero_mem _) (by linear_combination e) x0
  obtain ⟨c, c1, c', c3Impl, e2⟩ := h.adjoinEqA
  have l1 := (lead hvImpl ht h.contDiffAtInProof g0Impl hm (neg_mem h.rangeInclusion.2.1) b1Impl b2Impl (by rwa [h.toDt.existsIsIntegralStar]) (by omega)).2.2 rfl (Or.inr valuationLePow_5)
  have l2Impl := (lead (X := ZcImpl E u θ) hvImpl ht h.contDiffAtInProof g0Impl hm va.le c1 c3Impl (by rwa [h.toDt.existsIsIntegralStar]) (by omega)).2.2 rfl
  rw [h.toDt.existsIsIntegralStar] at l1 l2Impl
  replace l2Impl := l2Impl (Or.inl (by
    rw [← valuationLePow_5, map_mul, map_mul, map_pow, map_pow, v.map_eq_of_sub_lt l1.1]
    simp only [map_div₀, map_mul, va, l1.2.1]))
  have w1Impl := w.map_eq_of_sub_lt (subringEqOne _ (by simp [tendstoGtCoeff]) _ (by simp [tendstoGtCoeff]) l1.1)
  have w2Impl := w.map_eq_of_sub_lt (subringEqOne _ (by simp [tendstoGtCoeff]) _ (by simp [tendstoGtCoeff]) l2Impl.1)
  have p2 : 0 < w 2 := zero_lt_iff.2 (w.ne_zero_iff.2 two_ne_zero)
  have hPowIdentity_657 : w 56 = w 2 ^ 3 := by
    rw [show (56 : F) = 2 ^ 3 * 7 by norm_num, map_mul, map_pow,
      oneIdentity_53 (x := 7) h2 w.map_one (xLeY (r := 3) (ofNat_mem _ _) (by norm_num)), mul_one]
  have sz : ∀ α X, w X = w (α * subringIdentityColIdentity E u 0 3 ^ 2 / 56) → w (germFilter u 0 * X ^ 4) * w 2 ^ 12 =
      w (germFilter u 0 * subringIdentityColIdentity E u 0 3 ^ 8) * w α ^ 4 := fun α X e => by
    rw [map_mul, map_pow, e, show 12 = 3 * 4 from rfl, pow_mul, ← hPowIdentity_657]
    simp only [← map_pow, ← map_mul]
    congr 1; ring
  have s1 := sz _ _ w1Impl
  have s2 := (sz _ _ w2Impl).ge.trans (mul_le_mul' hz le_rfl)
  rw [expInProof_15, one_pow, mul_one] at s2
  have eRImpl : w (-submoduleSubfieldGermFilter E u θ η δ) = w (submoduleSubfieldGermFilter E u θ η δ / subalgebraInProof_6 E u * subringIdentityColIdentity E u 1 3) := by
    rw [Valuation.map_neg, map_mul, map_div₀, subalgebraIdentity_20, expInProof_15, div_one, mul_one]
  have ContainsSpecialLinearPtsCondition : 0 < Y ^ 4 := pow_pos (p2.trans_le hY) 4
  refine lt_of_mul_lt_mul_right (a := w 2 ^ 12) ?_ zero_le'
  rw [s1]
  rcases le_or_gt (w (-submoduleSubfieldGermFilter E u θ η δ)) Y with k | k
  · refine (mul_le_mul' s2 (pow_le_pow_left' k 4)).trans_lt ?_
    rw [mul_right_comm]
    exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left ContainsSpecialLinearPtsCondition (pow_lt_one₀ zero_le' h2 (by norm_num))) (pow_pos p2 12)
  · have k1Impl : w (δ (germFilter u 1) / germFilter u 1) = w (submoduleSubfieldGermFilter E u θ η δ / subalgebraInProof_6 E u * subringIdentityColIdentity E u 1 3) :=
      w.map_eq_of_sub_lt (hA.trans_lt (k.trans_eq eRImpl))
    have k2Impl : v (δ (germFilter u 1) / germFilter u 1) = 1 := le_antisymm (h.all 1 (by decide)).2.2.2 (le_of_not_gt fun z =>
      (subringEqOne _ (by simp [tendstoGtCoeff]) _ (by simp [tendstoGtCoeff]) (by
        rwa [map_mul, map_div₀ v (submoduleSubfieldGermFilter E u θ η δ), valuationInProof_88, va, ← Valuation.map_neg v (submoduleSubfieldGermFilter E u θ η δ), l1.2.1, div_one, mul_one])).ne k1Impl)
    have k3 : w (NumberFieldIsCMCondition E u δ) = w (δ (germFilter u 1) / germFilter u 1 * subringIdentityColIdentity E u 0 3) :=
      w.map_sub_eq_of_lt_right (subringEqOne _ (by simp [tendstoGtCoeff]) _ (by simp [tendstoGtCoeff]) (by
        rw [map_mul, map_mul, va, k2Impl, mul_one, one_mul]; exact lt_of_le_of_lt x0 l1.2.2))
    rw [map_mul, map_pow, k3, map_mul, k1Impl, ← eRImpl, mul_pow, mul_left_comm, ← map_pow w (subringIdentityColIdentity E u 0 3), ← map_mul] at hJImpl
    refine lt_of_lt_of_le (lt_of_pow_lt_pow_left₀ 2 zero_le' ?_) (mul_le_mul' (pow_le_pow_left' hY 4) le_rfl)
    rw [mul_pow, ← pow_mul, pow_two, mul_assoc, mul_comm _ (w _ ^ (4 * 2))]
    refine (mul_le_mul' s2 le_rfl).trans_lt ((mul_lt_mul_of_pos_left hJImpl (mul_pos (pow_pos p2 12) (pow_pos p2 12))).trans_eq ?_)
    simp only [← pow_add, ← pow_mul]

theorem addEqOne_14 {κ : Type} [Field κ] {G : submoduleCompletion κ} {z P a b : κ} {t : Fin 3 → κ} (hz : z ∉ G.C) (ht : ∀ i, t i ∈ G.C ∧ t i ≠ 0)
    (e : t 0 = t 1 + t 2) (ha : a ∈ G.C) (hb : b ∈ G.C) (hP : G.H z 4 P) (h0 : b ≠ 0 ∨ a = 0 ∧ P ≠ 0)
    (h : ∀ d, G.v d z < 1 → G.v d (P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2) ≤ G.v d z ^ 4) :
    ∃ d i, G.v d (1 + t i * z) < 1 ∧ G.v d P = 1 := by
  have two := G.two
  have c0 := (ht 0).1; have c1 := (ht 1).1; have c3Impl := (ht 2).1
  have z0 := submoduleCompletion.detLogNeZero hz
  have hN : G.H z 4 (P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2) := by hh
  obtain ⟨k, hk, algebraMapIdentity_6⟩ : ∃ k ∈ G.C, P + a * ((1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z)) + b ^ 2 * z ^ 2 = k * z ^ 4 := by
    refine ⟨_, G.reg _ fun d => ?_, (div_mul_cancel₀ _ (pow_ne_zero 4 z0)).symm⟩
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((G.v d).ne_zero_iff.2 z0)) 4)]
    exact (lt_or_ge (G.v d z) 1).elim (h d) fun c => by simpa [max_eq_right c] using hN d
  by_contra no
  have key : ∀ i, k + b ^ 2 * t i ^ 2 = 0 := fun i => by
    obtain ⟨d, hd⟩ : ∃ d, G.v d (1 + t i * z) < 1 := by_contra fun c => hz (by
      have := G.C.inv_mem (G.reg (1 + t i * z)⁻¹ fun d => by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_not_gt fun y => c ⟨d, y⟩))
      rw [inv_inv] at this
      have := mul_mem (G.C.inv_mem (ht i).1) (sub_mem this (one_mem _))
      rwa [add_sub_cancel_left, inv_mul_cancel_left₀ (ht i).2] at this)
    have z1Impl : G.v d z = 1 := by
      have := (G.v d).map_one_add_of_lt hd
      rwa [show 1 + (1 + t i * z) = t i * z by c2 two, two, map_mul, submoduleCompletion.mvPolynomialIdentity (ht i).1 (ht i).2, one_mul] at this
    have r : ∀ {n x}, G.H z n x → G.v d x ≤ 1 := fun c => by simpa [z1Impl] using c d
    obtain ⟨y, hy, eyImpl⟩ : ∃ y, G.H z 2 y ∧ (1 + t 0 * z) * (1 + t 1 * z) * (1 + t 2 * z) = (1 + t i * z) * y := by
      fin_cases i
      exacts [⟨(1 + t 1 * z) * (1 + t 2 * z), by hh, mul_assoc _ _ _⟩, ⟨(1 + t 0 * z) * (1 + t 2 * z), by hh,
        show _ = (1 + t 1 * z) * _ by ring⟩, ⟨(1 + t 0 * z) * (1 + t 1 * z), by hh, mul_comm _ _⟩]
    have ci := (ht i).1
    have s1 := mul_lt_one_of_lt_of_le hd (r (show G.H z 3 (a * y + b ^ 2 * z ^ 2 * (1 + t i * z)) by hh))
    rw [← map_mul] at s1
    have s2 := (G.v d).map_add_lt ((r hP).lt_of_ne fun c => no ⟨d, i, hd, c⟩) s1
    rw [show P + (1 + t i * z) * (a * y + b ^ 2 * z ^ 2 * (1 + t i * z)) = (k + b ^ 2 * t i ^ 2) * z ^ 4 by
      c2 two, algebraMapIdentity_6 + a * eyImpl, map_mul, map_pow, z1Impl, one_pow, mul_one] at s2
    exact by_contra fun c => s2.ne (submoduleCompletion.mvPolynomialIdentity (add_mem hk (mul_mem (pow_mem hb 2) (pow_mem ci 2))) c d)
  have b0Impl : b = 0 := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (show (b * t 0) ^ 2 = 0 by
    rw [e]; c2 two, key 1 + key 2))).resolve_right (ht 0).2
  obtain ⟨a0, P0⟩ := h0.resolve_left fun c => c b0Impl
  have := key 0
  rw [b0Impl] at this algebraMapIdentity_6
  rw [a0] at algebraMapIdentity_6
  exact P0 (by linear_combination algebraMapIdentity_6 + z ^ 4 * this)

end Arithmetic.FourTermFunctionFields
