module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition4
public import P.DiophantineApplications.CurveDerivativeSizes.IsAlgebraicZeroHcomapEq

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

namespace LiftConditionLiftCondition_2
open ArithmeticCondition_170

section Regular
variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem smoothInProof_22 [CharZero k] (hSpanGtWithLp : NumberFieldIsIntegralCondition) (𝓑 : MatrixIsSymmHermiteHermiteData k K)
    (hfin : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l)
    (hinf : ∀ f : K, IsIntegral (Algebra.adjoin k {𝓑.t⁻¹}) f →
      ∃ c : Fin (𝓑.m + 1) → k[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    𝓑.SmoothImpl := by
  intro a
  have ht : Transcendental k 𝓑.t := 𝓑.transcendental
  obtain ⟨l₀, j⟩ := a
  have ht0Impl : 𝓑.t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hcomapEq : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hj : (j : ℕ) + 2 ≤ 𝓑.d l₀ := by omega
  simp only [MatrixIsSymmHermiteHermiteData.s]
  apply kaehlerDifferentialDerivation ht0Impl
  · refine (hSpanGtWithLp k K 𝓑.t _ ht hcomapEq).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hfin f hf
    have h := traceIdentity_48 𝓑 (fun l => ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
      mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aevalMemAdjoin _ _)⟩) l₀
    have he : 𝓑.t ^ (j : ℕ) * 𝓑.dual l₀ * ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l),
          mul_mem (pow_mem (mem_adjoin_simple_self k _) _) (aevalMemAdjoin _ _)⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [he, h]
    show 𝓑.t ^ (j : ℕ) * aeval 𝓑.t (c l₀) ∈ Algebra.adjoin k {𝓑.t}
    exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k 𝓑.t) _) (aeval_mem_adjoin_singleton k _)
  · have hFiniteDimensionalEqHcomapEq : FiniteDimensional k⟮𝓑.t⁻¹⟯ K := by rw [intermediateFieldIdentity_8]; exact hcomapEq
    have hti : Transcendental k 𝓑.t⁻¹ := fun h => ht   (IsAlgebraic.inv_iff.1 h)
    refine (hSpanGtWithLp k K 𝓑.t⁻¹ _ hti hFiniteDimensionalEqHcomapEq).2 fun f hf => ?_
    obtain ⟨c, rfl⟩ := hinf f hf
    have hmem : ∀ l, -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l) / 𝓑.t ^ 𝓑.d l) ∈ k⟮𝓑.t⟯ := fun l =>
      have ht' : 𝓑.t ∈ k⟮𝓑.t⟯ := mem_adjoin_simple_self k _
      neg_mem (div_mem (mul_mem (mul_mem (pow_mem ht' _) (pow_mem ht' _))
        (intermediateFieldIdentity_8 (k := k) 𝓑.t ▸ aevalMemAdjoin _ _)) (pow_mem ht' _))
    have h := traceIdentity_48 𝓑 (fun l => ⟨_, hmem l⟩) l₀
    have he : -(𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l₀)) * ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) =
        (∑ l, algebraMap k⟮𝓑.t⟯ K ⟨_, hmem l⟩ * 𝓑.ω l) * 𝓑.dual l₀ := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [IntermediateField.algebraMap_apply]
      ring
    rw [intermediateFieldIdentity_8, he, h]
    show -(𝓑.t ^ 2 * 𝓑.t ^ (j : ℕ) * aeval 𝓑.t⁻¹ (c l₀) / 𝓑.t ^ 𝓑.d l₀) ∈ Algebra.adjoin k {𝓑.t⁻¹}
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hj
    have hx := powIdentity_218 ht0Impl (aeval 𝓑.t⁻¹ (c l₀)) (j : ℕ) n
    rw [← hn] at hx
    rw [hx]
    exact neg_mem (mul_mem (aeval_mem_adjoin_singleton k _)
      (pow_mem (Algebra.self_mem_adjoin_singleton k _) _))

end Regular

section PairFilterLogUpdateCommData
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem valueNonneg_2 (c : F) : 0 ≤ ht c :=
  div_nonneg (Height.zero_le_logHeight₁ c) (Nat.cast_nonneg _)

private theorem heightNonneg (P : F[X][X]) : 0 ≤ height P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_2 _

omit [NumberField F] in
private theorem degreeLe {P : F[X][X]} {n n' : ℕ} (h : DegreeLe P n) (hn : n ≤ n') : DegreeLe P n' :=
  ⟨h.1.trans hn, fun i => (h.2 i).trans hn⟩

private theorem inlCondition {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : InlCondition F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := h
  exact ⟨A, B, hB, degreeLe hA hg, hBd.trans hg, fun i j => (coeffInProof_56 i j).trans hH,
    fun j => (coeffInProof_57 j).trans hH, he⟩

private theorem addBound_138 {b b' : ℕ} {H : ℝ} (hH : 0 ≤ H) (hb : b ≤ b') :
    (b : ℝ) * (1 + H) ≤ b' * (1 + H) :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by linarith)

end PairFilterLogUpdateCommData

end LiftConditionLiftCondition_2

open LiftConditionLiftCondition_2

theorem valuationConditionJump : CorollariesCurvesCondition_17 := by
  intro hBaseChangeIdentity_3 finsuppSingle_53 hframesInProof hred hSpanGtWithLp _ G G' hJImpl hrep F K _ _ _ _ P₀ t₀ y₀ g H hK hP₀ hdegImpl hH
  have hG : ValuationCondition G := hJImpl.1
  have lamTop : jump G g ≤ G' g := by simpa using hJImpl.2 g
  obtain ⟨-, -, -, hmono, -, -, -, -, hpowImpl, -, -⟩ := hframesInProof G hG
  have h3 : G^[3] g ≤ jump G g :=
    (hmono 3 99 g g (by norm_num) le_rfl).trans (by simpa using hpowImpl 1 (by norm_num) g)
  have hH0 : 0 ≤ H := (heightNonneg P₀).trans hH
  obtain ⟨t, y, P, e, hP, hmonImpl, hCastRingHomEqTotalDegree, hLeadingCoeff, he, ht₀, hy₀, hIsIntegralIdentity_2, hinf⟩ :=
    hBaseChangeIdentity_3 G hG F K P₀ t₀ y₀ g H hK hP₀ hdegImpl hH
  obtain ⟨𝓑, rfl, hfin, hLogEqBy_8, hcard, hd, hbasis, htable⟩ :=
    finsuppSingle_53 hframesInProof hred hSpanGtWithLp G hG hrep F K t y P e g H hK hP hmonImpl hCastRingHomEqTotalDegree hLeadingCoeff he hH0 hIsIntegralIdentity_2 hinf
  have liftInProof_38 : G^[3] g ≤ G' g := h3.trans lamTop
  have hHImpl : ∀ {b : ℕ}, b ≤ G' g → (b : ℝ) * (1 + H) ≤ G' g * (1 + H) :=
    fun hb => addBound_138 hH0 hb
  refine ⟨𝓑, P, y, ⟨hK, hP, degreeLe hCastRingHomEqTotalDegree liftInProof_38, hLeadingCoeff.trans (hHImpl liftInProof_38),
    smoothInProof_22 hSpanGtWithLp 𝓑 hfin hLogEqBy_8, hfin, hLogEqBy_8, hcard.trans lamTop, fun l => (hd l).trans lamTop,
    fun l => ⟨inlCondition (hbasis l).1 lamTop (hHImpl lamTop), inlCondition (hbasis l).2 lamTop (hHImpl lamTop)⟩,
    fun l l' a j => (htable l l' a j).trans (hHImpl lamTop)⟩,
    inlCondition ht₀ liftInProof_38 (hHImpl liftInProof_38), inlCondition hy₀ liftInProof_38 (hHImpl liftInProof_38)⟩

end Corollaries.Curves
