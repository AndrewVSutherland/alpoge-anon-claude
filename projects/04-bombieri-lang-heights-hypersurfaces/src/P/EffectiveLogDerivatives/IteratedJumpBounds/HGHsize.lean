module
public import P.ArithmeticVariants.EtaleCoordinateSystems.EtaleCoordinates
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives
open AbcStatement NumberField MvPolynomial Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field

private theorem valueNonneg_18 (x : ℚ) : 0 ≤ ht x := by
  unfold ht; positivity

private theorem boundedDegree {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded e P) :
    Bounded e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, boundedDegree h hb, hz⟩

private theorem algOfSize {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  exceptionalInProof h hx

private theorem arithmeticOne {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (he : e ≤ e') (hr : r ≤ r') (h : Arithmetic.V.MvPolynomialAevalCondition_2 e r t) : Arithmetic.V.MvPolynomialAevalCondition_2 e' r' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hr, hz⟩

namespace EtaleCoordinates
variable (X : EtaleCoordinates)

private theorem sizeBound_2 {g g₁ : ℕ} (h : g ≤ g₁) (hX : X.CardNatAbsCondition g) : X.CardNatAbsCondition g₁ := by
  obtain ⟨hi, hb, ht, hc, ⟨h1, h2, h3⟩⟩ := hX
  exact ⟨hi, hb, ht, hc.trans h, fun j => algOfSize h (h1 j), fun l => algOfSize h (h2 l),
    fun i => algOfSize h (h3 i)⟩

private theorem mulLeMulOfNonnegRight_2 {g g₁ : ℕ} {J : ℝ} (h : g ≤ g₁) (hJImpl : 0 ≤ J) (hX : X.EtaleCoordinatesCondition_2 g J) : X.EtaleCoordinatesCondition_2 g₁ J := by
  have hm : (g : ℝ) * J ≤ g₁ * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hJImpl
  exact ⟨fun l => (hX.1 l).trans hm, fun i => (hX.2 i).trans hm⟩

private theorem arithmeticInProof_80 {N N₁ : ℕ} {J : ℝ} (h : N₁ ≤ N) (hX : X.CharZeroCondition N J) : X.CharZeroCondition N₁ J := by
  refine ⟨(Nat.cast_le.mpr h).trans hX.1, fun k => ?_⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (valueNonneg_18 _)).trans (hX.2 k)

private theorem inlExceptional {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (hX : X.SystemLeadCondition_3 e r) : X.SystemLeadCondition_3 e' r' :=
  hX.imp (exceptionalInProof he) (arithmeticOne he hr)

end EtaleCoordinates

theorem hGHsize : EtaleCoordinatesValuationCondition := by
  intro G G' X g g₁ k J hG hg hg₁ hG' ⟨hsize, hLogIdentity_43, g', hg', toNatInProof_17, hswapInProof⟩
  have hJImpl : 0 ≤ J := (Nat.cast_nonneg _).trans toNatInProof_17.1
  have h₁ : g₁ ≤ G^[k] g' := hg₁.trans (hG.powLeSize le_rfl hg')
  have h₂ : G (g' + g₁) ≤ G' g' := by
    have hs : g' + g₁ ≤ G^[k + 1] g' := hG.add_memInProof (hG.bLePow k g') h₁
    exact ((hG.powBoundInProof_4 hs).trans (hG.powLeSize (by omega) le_rfl)).trans (hG' g' hg')
  have h₃ : G g₁ ≤ G' g :=
    ((hG.powBoundInProof_4 hg₁).trans (hG.powLeSize (by omega) le_rfl)).trans (hG' g le_rfl)
  have h₄ : J / ((g' + g₁ : ℕ) + 1 : ℝ) ≤ J / (g' + 1 : ℝ) :=
    div_le_div_of_nonneg_left hJImpl (by positivity) (by push_cast; linarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)])
  refine ⟨X.sizeBound_2 hg hsize, X.mulLeMulOfNonnegRight_2 hg hJImpl hLogIdentity_43, g' + g₁, by omega, X.arithmeticInProof_80 h₂ toNatInProof_17,
    fun hx => hswapInProof (X.inlExceptional h₃ h₄ hx)⟩
