module
public import P.SmallPlaneModels.SectionLatticeNorms.OneLeDiscr
public import P.SmallPlaneModels.SectionLatticeNorms.PowBound

@[expose] public section

noncomputable section

open NumberField Module
open Arithmetic.V.EffectiveForm

namespace Arithmetic.CurveReduction.MatrixPosDefCondition_2

def NumberFieldFinrankCondition_281 (m d c : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E],
      finrank K E = m → ∀ (N : NumberFieldToFunInfinitePlaceData K E) (M : Submodule (𝓞 K) E), M.FG → Submodule.span K (M : Set E) = ⊤ →
      ∃ (ι : Type) (_ : Fintype ι) (u : Basis ι K E) (lam : ι → ℝ) (N₀ : ℕ) (C : ℝ),
        SubmoduleInfinitePlaceLamNormLeData N M u lam N₀ C ∧ 1 ≤ C ∧
        (N₀ : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c ∧ C ≤ c * ((discr K).natAbs : ℝ) ^ c

theorem NumberFieldFinrankCondition_281.succImpl {G : ℕ → ℕ} (hG : ValuationCondition G) {m d c : ℕ} (hm : m ≤ c) (hd : d ≤ c)
    (h : NumberFieldFinrankCondition_281 m d c) : NumberFieldFinrankCondition_281 (m + 1) d (G^[18] c) := by
  have hdc := hd
  have hmcImpl := hm
  have hc' := h
  have hPowEqPowBound_3 : d ≤ G^[6] c := hG.lamInProof_2 6 hdc
  have realInProof_44 : m ≤ G^[6] c := hG.lamInProof_2 6 hmcImpl
  have hc6Impl : c ≤ G^[6] c := hG.lamInProof_2 6 le_rfl
  unfold NumberFieldFinrankCondition_281 at hc' ⊢
  intro K _ _ hd E _ _ _ _ _ hE N M hFG hspanImpl
  have hD := discrBound_3 K
  set D : ℝ := ((discr K).natAbs : ℝ) with denInProof_12
  have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hE]; omega)
  obtain ⟨f, hfM, rEqZero, lam, hlam, hfleImpl, hminImpl⟩ := 
    hspanFinBasis biUnionRepr K E N M hFG hspanImpl hnt
  obtain ⟨I, I₁, hHnorm_3, hI₁, hnorm, hint⟩ := fractionalIdealMultipliers biUnionRepr K E M f hFG hfM rEqZero
  obtain ⟨hCInProof_12, hbal_2⟩ := 
    lamDiscr infinitePlaceToNNReal K E N M f lam I I₁ rEqZero hlam hHnorm_3 hnorm hfleImpl hminImpl
  obtain ⟨N', hq1Impl, hq2Impl⟩ := submoduleSpanYBound K E N f
  have hEImpl : finrank K (E ⧸ Submodule.span K {f}) = m := by
    have h1 := Submodule.finrank_quotient_add_finrank (Submodule.span K {f})
    rw [finrank_span_singleton rEqZero, hE] at h1
    omega
  have hIsMaxOrderIndexSetEqHbest : (submoduleSpanInProof_6 M f).FG := hFG.map _
  have hspan' :
      Submodule.span K (submoduleSpanInProof_6 M f : Set (E ⧸ Submodule.span K {f})) = ⊤ := by
    have hcoe : (submoduleSpanInProof_6 M f : Set (E ⧸ Submodule.span K {f})) =
        (Submodule.span K {f}).mkQ '' (M : Set E) := by
      simp [submoduleSpanInProof_6]
    rw [hcoe, Submodule.span_image, hspanImpl, Submodule.map_top, Submodule.range_mkQ]
  obtain ⟨ι, hι, b', mvPolynomialInProof_1020, I', C', primeCondition_25, hHCIdentity, hIndexIdentity, hCInProof_13⟩ :=
    hc' K hd (E ⧸ Submodule.span K {f}) hEImpl N' (submoduleSpanInProof_6 M f) hIsMaxOrderIndexSetEqHbest hspan'
  obtain ⟨hHint_4, expInProof_154, hHint_6, hint', hHint_7, hHint_5⟩ := primeCondition_25
  obtain ⟨κ, hOneStrictBound_3, hLogFactorial, schemeInProof_21, hProjectiveVarietiesBound⟩ := oneLeDiscr_3 hG (i := 0) (b := c) K (by rw [hd]; exact hdc)
  rw [hd] at hProjectiveVarietiesBound
  have hcard : Fintype.card ι = m := by
    rw [← hEImpl, Module.finrank_eq_card_basis b']
  obtain ⟨b, hb0Impl, hHbHlift, hbMImpl, hNormIdentity_11⟩ := hbHlift K E N M f κ N' b' schemeInProof_21 hfM rEqZero hq2Impl hHint_4
  set Q : ℕ := ⌈8 * κ⌉₊ ^ d with hQ
  have hlowImpl : ∀ a, lam ≤ 8 * Q * C' * mvPolynomialInProof_1020 a := by
    intro a
    have hOneLeSM : b (some a) ∈ M := hbMImpl _
    have hsn : b (some a) ∉ Submodule.span K {f} := by
      intro hmem
      have : (Submodule.span K {f}).mkQ (b (some a)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hmem
      rw [hHbHlift a] at this
      exact b'.ne_zero a this
    choose t ht using fun w => hq2Impl w (b (some a))
    obtain ⟨w, hw⟩ := lamSubMem K E N M Q f lam hProjectiveVarietiesBound hfM hfleImpl hminImpl (b (some a)) hOneLeSM hsn t
    have ht := ht w
    rw [hHbHlift a] at ht
    have hupImpl := (hHint_7 a w).2
    have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    nlinarith
  have hMaxEqLeMaxRight_5 : (0 : ℝ) ≤ C' := by linarith
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := by linarith
  set C'' : ℝ := (2 + 8 * (Q : ℝ) * κ) * C' with hC''
  have hCEqBy_2 : 1 ≤ C'' := by
    have : (0 : ℝ) ≤ 8 * (Q : ℝ) * κ := by positivity
    nlinarith
  have hlift : ∀ a w, N.toFun w (b (some a)) ≤ C'' * mvPolynomialInProof_1020 a := by
    intro a w
    have h1 := hNormIdentity_11 a w
    have h2 := (hHint_7 a w).2
    have h3 := hfleImpl w
    have h4 := hlowImpl a
    have hla := expInProof_154 a
    calc N.toFun w (b (some a)) ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f := h1
      _ ≤ 2 * (C' * mvPolynomialInProof_1020 a) + κ * lam := by gcongr
      _ ≤ 2 * (C' * mvPolynomialInProof_1020 a) + κ * (8 * Q * C' * mvPolynomialInProof_1020 a) := by gcongr
      _ = C'' * mvPolynomialInProof_1020 a := by rw [hC'']; ring
  set δ : ℝ := 2 ^ d * D with hδ
  have hδ1 : 1 ≤ δ := by
    have : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  rw [hd] at hCInProof_12 hbal_2
  subst hb0Impl
  have hSpanGtWithLp := lamC K E N b N' b' mvPolynomialInProof_1020 lam δ C' C'' hq1Impl hHbHlift expInProof_154 hlam hMaxEqLeMaxRight_5 (by linarith)
    hHint_5 hbal_2 hlift
  have hHintIdentity_2 := isIntegralRepr K E M b b' I₁ I' hbMImpl hHbHlift (fun a ha => hint a ((hHnorm_3 a).2 ha)) hint'
  rw [hcard] at hSpanGtWithLp
  set C : ℝ := δ * (1 + (m : ℝ) * C' * C'') with hCdef
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hByIdentity_133 : δ ≤ C := by
    have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
    nlinarith
  have hcomapImpl : 1 ≤ C := le_trans hδ1 hByIdentity_133
  have hCEqBy_3 : ∀ a : ι, C' * C'' ≤ C := by
    intro a
    have hm1 : (1 : ℝ) ≤ m := by
      have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
      rw [hcard] at this
      exact_mod_cast this
    have h1 : C' * C'' ≤ (m : ℝ) * C' * C'' := by
      have : 0 ≤ C' * C'' := by positivity
      nlinarith
    have h2 : (m : ℝ) * C' * C'' ≤ C := by
      have : 0 ≤ (m : ℝ) * C' * C'' := by positivity
      nlinarith
    linarith
  have hCInProof_7 : ∀ a : ι, C' ≤ C := fun a => by nlinarith [hCEqBy_3 a]
  have hCIdentity_5 : ∀ a : ι, C'' ≤ C := fun a => by nlinarith [hCEqBy_3 a]
  have hN := N.valueNonneg_3
  have hcs := powBoundInProof_863 hG (i := 6) (hCardLeR_2 := G^[6] c) hPowEqPowBound_3 realInProof_44 le_rfl hc6Impl
    (Int.natAbs_pos.mpr (discr_ne_zero K)) hOneStrictBound_3 hLogFactorial hHCIdentity hCInProof_13
  refine ⟨Option ι, inferInstance, b, fun o => o.elim lam mvPolynomialInProof_1020, I₁ * I', C,
    ⟨hbMImpl, ?_, ?_, ?_, ?_, ?_⟩, hcomapImpl, ?_, ?_⟩
  · rintro (_ | a)
    · exact hlam
    · exact expInProof_154 a
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · exact hHintIdentity_2
  · rintro (_ | a) w
    · refine ⟨?_, ?_⟩
      · change lam / C ≤ N.toFun w (b none)
        rw [div_le_iff₀ (by linarith)]
        have h1 := hbal_2 w
        have h2 : δ * N.toFun w (b none) ≤ C * N.toFun w (b none) :=
          mul_le_mul_of_nonneg_right hByIdentity_133 (hN _ _)
        linarith
      · change N.toFun w (b none) ≤ C * lam
        have h1 := hfleImpl w
        have h2 : lam ≤ C * lam := le_mul_of_one_le_left hlam.le hcomapImpl
        linarith
    · refine ⟨?_, ?_⟩
      · change mvPolynomialInProof_1020 a / C ≤ N.toFun w (b (some a))
        have h1 := (hHint_7 a w).1
        have h2 := hq1Impl w (b (some a))
        rw [hHbHlift a] at h2
        have h3 : mvPolynomialInProof_1020 a / C ≤ mvPolynomialInProof_1020 a / C' :=
          div_le_div_of_nonneg_left (expInProof_154 a).le (by linarith) (hCInProof_7 a)
        linarith
      · change N.toFun w (b (some a)) ≤ C * mvPolynomialInProof_1020 a
        exact le_trans (hlift a w) (mul_le_mul_of_nonneg_right (hCIdentity_5 a) (expInProof_154 a).le)
  · rintro (_ | a) w s
    · exact (hSpanGtWithLp w s).1
    · change w (b.repr s (some a)) ≤ C * N.toFun w s / mvPolynomialInProof_1020 a
      have h1 := (hSpanGtWithLp w s).2 a
      have h2 : C' * N.toFun w s / mvPolynomialInProof_1020 a ≤ C * N.toFun w s / mvPolynomialInProof_1020 a :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hCInProof_7 a) (hN w s)) (expInProof_154 a).le
      linarith
  · have h := hcs.2
    have hCastNonnegIdentity_11 : (0 : ℝ) ≤ I₁ := Nat.cast_nonneg _
    have hCastNonnegIdentity_14 : (0 : ℝ) ≤ I' := Nat.cast_nonneg _
    rw [Nat.cast_mul]
    exact le_trans (mul_le_mul hCInProof_12 hIndexIdentity hCastNonnegIdentity_14 (by positivity)) h
  · have h := hcs.1
    exact h

end Arithmetic.CurveReduction.MatrixPosDefCondition_2
