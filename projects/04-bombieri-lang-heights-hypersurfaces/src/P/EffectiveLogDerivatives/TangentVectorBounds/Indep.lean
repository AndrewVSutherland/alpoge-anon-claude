module
public import P.EffectiveVojtaInequality.IteratedDerivatives.MvPolynomialIdentity
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory
open AbcStatement NumberField MvPolynomial Module Matrix Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.EffectiveLogDerivatives

theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional e t) (he : e ≤ e') :
    Exceptional e' t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  exact ⟨H, h0, boundedDegree hb he, hz⟩

theorem algOfSize {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x :=
  exceptionalInProof h hg

theorem arithmeticOne {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : MvPolynomialAevalCondition_2 e r t) (he : e ≤ e') (hr : r ≤ r') : MvPolynomialAevalCondition_2 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

theorem unfoldInProof_3 {τ K : Type} [Field K] {g g' : ℕ} {y : τ → K} {S : Finset K} (h : FormsNcardCondition g y S) (hg : g ≤ g') :
    FormsNcardCondition g' y S :=
  ⟨h.1.trans hg, fun x hx => algOfSize (h.2 x hx) hg⟩

theorem arithmeticLangCondition {τ K F : Type} [Field K] [Field F] {e e' : ℕ} {y : τ → K} {z : PointImpl K F}
    (h : AlgOfSizeCondition e y z) (he : e' ≤ e) : AlgOfSizeCondition e' y z :=
  fun f hf => h f (algOfSize hf he)

namespace EtaleCoordinates
variable (X : EtaleCoordinates)

theorem sizeBound_2 {g g' : ℕ} (h : X.CardNatAbsCondition g) (hg : g ≤ g') : X.CardNatAbsCondition g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg,
    ⟨fun j => algOfSize (h.size.1 j) hg, fun l => algOfSize (h.size.2.1 l) hg,
      fun i => algOfSize (h.size.2.2 i) hg⟩⟩

theorem jNonneg {N : ℕ} {J : ℝ} (h : X.CharZeroCondition N J) : 0 ≤ J :=
  (Nat.cast_nonneg N).trans h.1

theorem mulLeMulOfNonnegRight_2 {g g' : ℕ} {J : ℝ} (h : X.EtaleCoordinatesCondition_2 g J) (hg : g ≤ g') (hJImpl : 0 ≤ J) : X.EtaleCoordinatesCondition_2 g' J := by
  have hm : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hJImpl
  exact ⟨fun l => (h.1 l).trans hm, fun i => (h.2 i).trans hm⟩

theorem arithmeticInProof_80 {N N' : ℕ} {J : ℝ} (h : X.CharZeroCondition N J) (hN : N' ≤ N) : X.CharZeroCondition N' J := by
  refine ⟨(Nat.cast_le.mpr hN).trans h.1, fun k => le_trans ?_ (h.2 k)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (valueNonneg_2 _)

theorem sizeDim {g g' e e' : ℕ} {J : ℝ} (h : X.IntermediateFieldValMaskMaskData g e J) (hg : g ≤ g') (he : e' ≤ e) :
    X.IntermediateFieldValMaskMaskData g' e' J :=
  ⟨sizeBound_2 X h.1 hg, mulLeMulOfNonnegRight_2 X h.2.1 hg (jNonneg X h.2.2.1), arithmeticInProof_80 X h.2.2.1 he,
    arithmeticLangCondition h.2.2.2 he⟩

theorem unfoldInProof_2 {g g' : ℕ} {Φ : Finset X.K} (h : X.CharZeroCondition_2 g Φ) (hg : g ≤ g') : X.CharZeroCondition_2 g' Φ :=
  ⟨unfoldInProof_3 h.1 hg, h.2⟩

theorem arithmeticInProof_55 {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K} (h : X.LinearIndependentCondition g v) (hg : g ≤ g') :
    X.LinearIndependentCondition g' v :=
  ⟨h.1, h.2.1, fun a i => algOfSize (h.2.2 a i) hg⟩

theorem arithmeticInProof_225 {g g' r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (h : X.SubmoduleSpanCondition_7 g v)
    (hg : g ≤ g') : X.SubmoduleSpanCondition_7 g' v :=
  ⟨arithmeticInProof_55 X h.1 hg, h.2⟩

theorem inlExceptional {e e' : ℕ} {r r' : ℝ} (h : X.SystemLeadCondition_3 e r) (he : e ≤ e') (hr : r ≤ r') : X.SystemLeadCondition_3 e' r' :=
  h.imp (fun h => exceptionalInProof h he) fun h => arithmeticOne h he hr

theorem logBound_43 {Λ Λ' : ℝ} (h : Λ ≤ Λ') (w : Option Nat.Primes) : bound Λ w ≤ bound Λ' w := by
  cases w with
  | none => exact Real.exp_le_exp.mpr h
  | some q => exact le_rfl

theorem logBound_226 {E : Finset Nat.Primes} {Φ : Finset X.K} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    {Λ Λ' : ℝ} (h : X.MatrixDetCondition_6 E Φ v Λ) (hΛ : Λ ≤ Λ') : X.MatrixDetCondition_6 E Φ v Λ' := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun w f hf ha a => (hb w f hf ha a).trans (logBound_43 hΛ w)⟩

theorem valuationConditionHk (mono : EtaleCoordinatesValuationCondition) {G G' : ℕ → ℕ} (values : DerivationValuationCondition G) (hG : ValuationCondition G) {g g₁ k : ℕ}
    {J : ℝ} (hg₁ : g ≤ g₁) (hk : g₁ ≤ G^[k] g) (hG' : ∀ b ≥ g, G^[k + 1 + 3] b ≤ G' b) (h : X.DisjointSubgroupEquivCondition G' g J) :
    X.IntermediateFieldValMaskMaskData g₁ (G g₁) J := by
  have hle : g₁ ≤ G g₁ := (ValuationCondition.valuationStrictBound_2 hG g₁).le
  have hk' : G g₁ ≤ G^[k + 1] g := by
    rw [Function.iterate_succ_apply']; exact hG.1 hk
  have hd := mono G G' X g (G g₁) (k + 1) J hG (hg₁.trans hle) hk' hG' h
  have hr := (values X (G g₁) J).1 hd
  exact ⟨sizeBound_2 X h.1 hg₁, mulLeMulOfNonnegRight_2 X h.2.1 hg₁ (jNonneg X hr.2.2.1), hr.2.2.1, hr.2.2.2⟩

def indepInProof_4 (hy : AlgebraicIndependent ℚ X.y) : FieldCharZeroCharZeroQuotData := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hy⟩

def indepInProof_24 {g : ℕ} (h : X.CardNatAbsCondition g) : FieldCharZeroCharZeroQuotData := indepInProof_4 X h.indep

end EtaleCoordinates
end Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory
