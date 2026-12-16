module
public import P.BombieriLangHeights.IdealSheafHeights.ArithmeticCondition
public import P.BombieriLangHeights.IdealSheafHeights.MatrixDetMemO2

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights.LiftLiftConditionCondition
open AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl

variable {G : ℕ → ℕ}

theorem powBoundInProof_6 (hG : ValuationCondition G) (b : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG.valuationStrictBound_2 _).le

def arithmeticInProof_169 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    FieldCharZeroCharZeroQuotData :=
  ⟨P.K, Fin P.n, P.x ∘ T, h⟩

theorem dimBound {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : AlgebraicIndependentAlgOfSize g P T) :
    P.n ≤ g ∧ P.M + 1 ≤ g := by
  obtain ⟨j₀, -⟩ := P.proper
  have hr : 1 ≤ P.r := Fin.pos j₀
  have hM : P.M + 1 ≤ g := by have := hP.1; omega
  have hinj : Function.Injective T := fun a c h => hP.2.1.injective (by simp [h])
  have := Fintype.card_le_of_injective T hinj
  simp only [Fintype.card_fin] at this
  exact ⟨by omega, hM⟩

theorem algOfSizeAeval_2 (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G) (E : FieldCharZeroCharZeroQuotData) {g : ℕ} {a b : E.K}
    (ha : AlgOfSize g E.y a) (hb : AlgOfSize g E.y b) : AlgOfSize (G (G g)) E.y (a / b) := by
  have hb' := (bGt.1 E g b b hb hb).2.2.2.1
  have ha' := CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSize ha (hG.valuationStrictBound_2 g).le
  rw [div_eq_mul_inv]
  exact (bGt.1 E (G g) a b⁻¹ ha' hb').2.1

theorem algOfSize_7 (bGt : SizeCalculus.ModelCondition G) (E : FieldCharZeroCharZeroQuotData) {g : ℕ} {a : E.K} (ha : AlgOfSize g E.y a) :
    AlgOfSize (G g) E.y a⁻¹ :=
  (bGt.1 E g a a ha ha).2.2.2.1

theorem algOfSize_23 (bGt : SizeCalculus.ModelCondition G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : AlgebraicIndependentAlgOfSize g P T) (c : Fin P.n) :
    AlgOfSize (G g) (P.x ∘ T) (P.x (T c)) ∧ AlgOfSize (G (G g)) (P.x ∘ T) (P.x (T c))⁻¹ := by
  set E := arithmeticInProof_169 P T hP.2.1
  have h : AlgOfSize (G g) E.y (P.x (T c)) :=
    (bGt.1 E g (P.x 0) (P.x 0) (hP.2.2.1 0) (hP.2.2.1 0)).2.2.2.2.1 c
  exact ⟨h, algOfSize_7 bGt E h⟩

theorem algOfSize_15 (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : AlgebraicIndependentAlgOfSize g P T) {e : ℕ} (he : e ≤ g) {a : P.K}
    (ha : AlgOfSize g (P.x ∘ T) a) :
    AlgOfSize (G (G (G g))) (P.x ∘ T) (a * (∏ c, (P.x (T c))⁻¹) ^ e) := by
  classical
  set E := arithmeticInProof_169 P T hP.2.1
  let d : Option (Fin P.n × Fin e) → P.K := fun o => o.elim a fun p => (P.x (T p.1))⁻¹
  have hdetImpl : (Matrix.diagonal d).det = a * (∏ c, (P.x (T c))⁻¹) ^ e := by
    rw [Matrix.det_diagonal, Fintype.prod_option, Fintype.prod_prod_type, ← Finset.prod_pow]
    simp [d]
  have hg₁ : g ≤ G g := (hG.valuationStrictBound_2 g).le
  have ha₁ : AlgOfSize (G g) E.y a := CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSize ha hg₁
  have ha₂ : AlgOfSize (G (G g)) E.y a := CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSize ha₁ (hG.valuationStrictBound_2 _).le
  have hzeroImpl : AlgOfSize (G (G g)) E.y 0 := by
    simpa using (bGt.1 E (G g) a a ha₁ ha₁).2.2.2.2.2 0 (by simp)
  have hentry : ∀ i j, AlgOfSize (G (G g)) E.y (Matrix.diagonal d i j) := by
    intro i j
    show AlgOfSize (G (G g)) (P.x ∘ T) (Matrix.diagonal d i j)
    rw [Matrix.diagonal_apply]
    split_ifs
    · rcases i with _ | p
      · exact ha₂
      · exact (algOfSize_23 bGt hP p.1).2
    · exact hzeroImpl
  have hcard : Fintype.card (Option (Fin P.n × Fin e)) ≤ G (G g) := by
    have hn := (dimBound hP).1
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have h₁ : P.n * e + 1 ≤ (g + 2) ^ 2 := by nlinarith
    have h₂ : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact h₁.trans (h₂.trans ((hG.2 g).trans (hG.valuationStrictBound_2 _).le))
  rw [← hdetImpl]
  exact (bGt.2.1 E (G (G g)) _).2 (Matrix.diagonal d) hcard hentry

end Arithmetic.CompleteVarieties.IdealSheafHeights.LiftLiftConditionCondition
