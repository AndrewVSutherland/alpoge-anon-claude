import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace unfoldAevalIdentity

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem aevalIdentity_16 (hclImpl : IsAlgClosed Ω) (hs : ∃ c : Ω, c ≠ 0 ∧ b c < 1) (r s : ℝ≥0) (h : r < s) :
    ∃ c : Ω, r < b c ∧ b c < s := by
  obtain ⟨t, ht0Impl, ht1Impl⟩ := hs
  have hs0 : 0 < s := zero_le.trans_lt h
  have hbt : 0 < b t := pos_iff_ne_zero.2 ((map_ne_zero b).2 ht0Impl)
  rcases eq_zero_or_pos r with rfl | hr
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hs0 ht1Impl
    exact ⟨t ^ n, by rw [map_pow]; exact pow_pos hbt n, by rwa [map_pow]⟩
  · have hq : r / s < 1 := (div_lt_iff₀ hs0).2 (by rwa [one_mul])
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hbt hq
    have hn0Impl : n ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hn
      exact lt_asymm hn ht1Impl
    obtain ⟨ρ, hρ⟩ := @IsAlgClosed.exists_pow_nat_eq Ω _ hclImpl t n (Nat.pos_of_ne_zero hn0Impl)
    have hb : b ρ ^ n = b t := by rw [← map_pow, hρ]
    have h1 : r / s < b ρ := lt_of_pow_lt_pow_left₀ n zero_le (hb ▸ hn)
    have h2 : b ρ < 1 := (pow_lt_one_iff_of_nonneg zero_le hn0Impl).1 (hb ▸ ht1Impl)
    have kInProof : 0 < b ρ := zero_le.trans_lt h1
    have hu : 1 < (b ρ)⁻¹ := (one_lt_inv₀ kInProof).2 h2
    obtain ⟨m, hm1, hm2Impl⟩ := NNReal.exists_mem_Ico_zpow hr.ne' hu
    refine ⟨ρ⁻¹ ^ (m + 1), ?_, ?_⟩
    · rw [map_zpow₀, map_inv₀]; exact hm2Impl
    · rw [map_zpow₀, map_inv₀, zpow_add_one₀ (inv_ne_zero kInProof.ne')]
      calc (b ρ)⁻¹ ^ m * (b ρ)⁻¹ ≤ r * (b ρ)⁻¹ := mul_le_mul_of_nonneg_right hm1 zero_le
        _ < s := by rw [mul_inv_lt_iff₀ kInProof, mul_comm]; exact (div_lt_iff₀ hs0).1 h1

def sqrtBound (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) (f : F) : Set ℝ≥0 :=
  {x | ∃ c : Ω, c ≠ 0 ∧ b c = x ∧ f / algebraMap Ω F c ∈ V}

def size (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) (f : F) : ℝ≥0 := sInf (sqrtBound b V f)

theorem cardLePow {V : ValuationSubring F} {f : F} {c : Ω} (hc : c ≠ 0)
    (hf : f / algebraMap Ω F c ∈ V) : size b V f ≤ b c :=
  csInf_le (OrderBot.bddBelow _) ⟨c, hc, rfl, hf⟩

theorem nonempty_of_isPushforward {V : ValuationSubring F} (hF : ∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V) (f : F) :
    (sqrtBound b V f).Nonempty := by
  obtain ⟨c, hc, h⟩ := hF f
  refine ⟨b c⁻¹, c⁻¹, inv_ne_zero hc, rfl, ?_⟩
  rwa [map_inv₀, div_inv_eq_mul, ← Algebra.commutes, ← Algebra.smul_def]

section

variable {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V ↔ b a ≤ 1)
  (hF : ∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V)
  (hd : ∀ r s : ℝ≥0, r < s → ∃ c : Ω, r < b c ∧ b c < s)

omit [Field F] [Algebra Ω F] in
theorem yLeX (hd : ∀ r s : ℝ≥0, r < s → ∃ c : Ω, r < b c ∧ b c < s) {x y : ℝ≥0}
    (h : ∀ c : Ω, x < b c → y ≤ b c) : y ≤ x := by
  by_contra hxy
  obtain ⟨c, h1, h2⟩ := hd x y (not_le.1 hxy)
  exact absurd (h c h1) (not_le.2 h2)

include hV in
theorem mono {f : F} {c c' : Ω} (hc : c ≠ 0) (hc' : c' ≠ 0) (hf : f / algebraMap Ω F c ∈ V)
    (h : b c ≤ b c') : f / algebraMap Ω F c' ∈ V := by
  have hA : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  have hA' : algebraMap Ω F c' ≠ 0 := (map_ne_zero _).2 hc'
  have h1 : algebraMap Ω F (c / c') ∈ V := (hV _).2 (by
    rw [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero b).2 hc'))]; exact h)
  have e : f / algebraMap Ω F c' = f / algebraMap Ω F c * algebraMap Ω F (c / c') := by
    rw [map_div₀]; field_simp
  rw [e]; exact mul_mem hf h1

include hV hF in
theorem algebraMapMemV_2 {f : F} {c : Ω} (h : size b V f < b c) : f / algebraMap Ω F c ∈ V := by
  obtain ⟨x, ⟨d, hd0Impl, rfl, hfd⟩, hx⟩ := exists_lt_of_csInf_lt (nonempty_of_isPushforward hF f) h
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hx
  exact mono hV hd0Impl hc hfd hx.le

theorem detDistinct {f : F} {c : Ω} (hc : c ≠ 0) (h : b c < size b V f) :
    algebraMap Ω F c / f ∈ V := by
  rcases V.mem_or_inv_mem (f / algebraMap Ω F c) with h' | h'
  · exact absurd (cardLePow hc h') (not_le.2 h)
  · rwa [inv_div] at h'

include hV hF hd in
theorem sizeIdentity_14 (a : Ω) : size b V (algebraMap Ω F a) = b a := by
  apply le_antisymm
  · refine yLeX hd fun c hc => ?_
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    refine cardLePow hc0 ?_
    rw [← map_div₀]
    refine (hV _).2 ?_
    rw [map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero b).2 hc0))]
    exact hc.le
  · refine le_csInf (nonempty_of_isPushforward hF _) fun x ⟨d, hd0Impl, hx, hm⟩ => ?_
    rw [← hx]
    rw [← map_div₀, hV, map_div₀, div_le_one (pos_iff_ne_zero.2 ((map_ne_zero b).2 hd0Impl))] at hm
    exact hm

include hV hF hd in
theorem sizeEqZero : size b V (0 : F) = 0 := by
  simpa using sizeIdentity_14 hV hF hd (0 : Ω)

include hV hF hd in
theorem sizeLeMax (f g : F) : size b V (f + g) ≤ max (size b V f) (size b V g) :=
  yLeX hd fun c hc => by
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    refine cardLePow hc0 ?_
    rw [add_div]
    exact add_mem (algebraMapMemV_2 hV hF (lt_of_le_of_lt (le_max_left _ _) hc))
      (algebraMapMemV_2 hV hF (lt_of_le_of_lt (le_max_right _ _) hc))

include hV hF hd in
theorem sizeBound_46 (f g : F) : size b V (f * g) ≤ size b V f * size b V g :=
  yLeX hd fun c hc => by
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have hpc : 0 < b c := pos_iff_ne_zero.2 ((map_ne_zero b).2 hc0)
    obtain ⟨c1, h1, h2⟩ : ∃ c1 : Ω, size b V f < b c1 ∧ b c1 * size b V g < b c := by
      rcases eq_zero_or_pos (size b V g) with h0 | h0
      · obtain ⟨c1, h1, -⟩ := hd (size b V f) (size b V f + 1) (lt_add_one _)
        exact ⟨c1, h1, by rw [h0, mul_zero]; exact hpc⟩
      · obtain ⟨c1, h1, h2⟩ := hd (size b V f) (b c / size b V g) (by rwa [lt_div_iff₀ h0])
        exact ⟨c1, h1, by rwa [lt_div_iff₀ h0] at h2⟩
    have hc1 : c1 ≠ 0 := by
      rintro rfl
      simp at h1
    have hp1 : 0 < b c1 := pos_iff_ne_zero.2 ((map_ne_zero b).2 hc1)
    have h3 : size b V g < b (c / c1) := by
      rw [map_div₀, lt_div_iff₀ hp1, mul_comm]; exact h2
    have hA : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc0
    have hA1 : algebraMap Ω F c1 ≠ 0 := (map_ne_zero _).2 hc1
    have e : f * g / algebraMap Ω F c =
        f / algebraMap Ω F c1 * (g / algebraMap Ω F (c / c1)) := by
      rw [map_div₀]; field_simp
    refine cardLePow hc0 ?_
    rw [e]
    exact mul_mem (algebraMapMemV_2 hV hF h1) (algebraMapMemV_2 hV hF h3)

include hV hF hd in
theorem sizeBound_32 (f g : F) : size b V f * size b V g ≤ size b V (f * g) := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [sizeEqZero hV hF hd, zero_mul]; exact zero_le
  refine yLeX hd fun c hc => ?_
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hfg := algebraMapMemV_2 hV hF hc
  by_contra hlt'
  have hlt := not_le.1 hlt'
  have hg0 : 0 < size b V g := by
    rcases eq_zero_or_pos (size b V g) with h0 | h0
    · rw [h0, mul_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le)
    · exact h0
  obtain ⟨d, hd1Impl, hd2Impl⟩ := hd (b c / size b V g) (size b V f) (by rwa [div_lt_iff₀ hg0])
  have hd0Impl : d ≠ 0 := by
    rintro rfl
    simp at hd1Impl
  have hpd : 0 < b d := pos_iff_ne_zero.2 ((map_ne_zero b).2 hd0Impl)
  have hA : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc0
  have gam_3 : algebraMap Ω F d ≠ 0 := (map_ne_zero _).2 hd0Impl
  have e : g / algebraMap Ω F (c / d) =
      f * g / algebraMap Ω F c * (algebraMap Ω F d / f) := by
    rw [map_div₀]; field_simp
  have hm : g / algebraMap Ω F (c / d) ∈ V := by
    rw [e]; exact mul_mem hfg (detDistinct hd0Impl hd2Impl)
  have h4 := cardLePow (b := b) (div_ne_zero hc0 hd0Impl) hm
  rw [map_div₀, le_div_iff₀ hpd] at h4
  rw [div_lt_iff₀ hg0] at hd1Impl
  exact absurd (lt_of_lt_of_le hd1Impl (by rw [mul_comm]; exact h4)) (lt_irrefl _)

def val : Valuation F ℝ≥0 where
  toFun := size b V
  map_zero' := sizeEqZero hV hF hd
  map_one' := by simpa using sizeIdentity_14 hV hF hd (1 : Ω)
  map_mul' f g := le_antisymm (sizeBound_46 hV hF hd f g) (sizeBound_32 hV hF hd f g)
  map_add_le_max' := sizeLeMax hV hF hd

end

end unfoldAevalIdentity

theorem unfoldAevalIdentity : IdealConditionCondition_4 := by
  intro _
  unfold ValuationSubringAlgebraMapCondition_15 ValuationCondition_24
  intro L Ω F _ _ _ _ _ b hb V hV hF
  have hd := unfoldAevalIdentity.aevalIdentity_16 (b := b) hb.closed hb.small
  refine ⟨unfoldAevalIdentity.val hV hF hd, fun c => unfoldAevalIdentity.sizeIdentity_14 hV hF hd c, fun f => ⟨?_, ?_⟩⟩
  · intro h
    change unfoldAevalIdentity.size b V f < 1 at h
    have := unfoldAevalIdentity.algebraMapMemV_2 hV hF (f := f) (c := (1 : Ω)) (by simpa using h)
    simpa using this
  · intro h
    change unfoldAevalIdentity.size b V f ≤ 1
    exact (unfoldAevalIdentity.cardLePow (b := b) (c := (1 : Ω)) one_ne_zero (by simpa using h)).trans
      (by simp)

end Arithmetic.Parshin.NodalReduction
