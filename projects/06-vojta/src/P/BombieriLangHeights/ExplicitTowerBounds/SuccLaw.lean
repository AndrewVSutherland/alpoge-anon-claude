module
public import P.BombieriLangHeights.ExplicitTowerBounds.DerivIdealSheafIteratePowLe
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff
public import P.ArithmeticVariants.EffectiveNumberFieldBounds.HeightBound

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition
open Arithmetic.ExplicitHeights.LiftLangCondition (algOfSize pointEq algebraMapInProof_2 mvPolynomialIdentity_16)

namespace CardCarrierCondition

theorem optionEquivLeftEqAeval_4 {σ F : Type} [Field F] (w : σ → F) (y : F) (P : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y = aeval (fun o => o.elim y w) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem mvPolynomialNeZero {K τ : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hc
  have h₀ : MvPolynomial.map (algebraMap ℤ ℚ) c = 0 := hy (h.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h₀.trans (map_zero _).symm)

theorem logLePow_2 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatrixTranslateIsSymmPhaseCases a G G') {g M n : ℕ} (hn : n ≤ a) (hM : M + 1 ≤ a) :
    (M + 1) * G^[4] g * (n + 1) ≤ G' g := by
  have hG := hS.1
  have a1 : 4 * ((M + 1) * G^[4] g + (M + 1) + G^[4] g + 1) ≤ G^[5] g :=
    hG.addLeMax_3 (by omega) (Nat.le_add_left _ _)
  have hSumLeSumIdentity : (M + 1) * G^[4] g ≤ G^[5] g := by omega
  have h5 : n + 1 ≤ a + G^[5] g := by have := hG.addLeMax 5 g; omega
  have a2 : 4 * ((M + 1) * G^[4] g * (n + 1) + (M + 1) * G^[4] g + (n + 1) + 1) ≤ G^[6] g :=
    hG.addLeMax_3 (hSumLeSumIdentity.trans (Nat.le_add_left _ _)) h5
  have a2' : (M + 1) * G^[4] g * (n + 1) ≤ G^[6] g := by omega
  exact a2'.trans (hS.le (by norm_num) le_rfl)

end CardCarrierCondition

open CardCarrierCondition in
theorem succLaw : TowerFactorials.CardCarrierCondition := by
  intro a G G' hS g P T f hT hP hf hind F _ _ z hz
  classical
  have hG := hS.1
  set r : Fin P.n → P.K := fun i => f i.succ / f 0 with maxInProof_116
  have law := hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have am := hG.algOfSizeNatAbs ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi => hS.le hi le_rfl
  have hgi : ∀ i, g ≤ G^[i] g := fun i => hG.bLePow i g
  have hDerivativeIdentity_2 : g ≤ G g := by simpa using hgi 1
  have hmem : ∀ i, i ≤ 99 → ∀ x, AlgOfSize (G^[i] g) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz _ (algOfSize (hle i hi) hx)
  have hDivPosIdentity : AlgOfSize (G g) (P.x ∘ T) (f 0)⁻¹ := (am g (f 0) (f 0) (hf 0) (hf 0)).2.2.2.1
  have hr : ∀ l, AlgOfSize (G^[2] g) (P.x ∘ T) (r l) := fun l => by
    have := (am (G g) (f l.succ) (f 0)⁻¹ (algOfSize hDerivativeIdentity_2 (hf l.succ)) hDivPosIdentity).2.1
    simpa [maxInProof_116, div_eq_mul_inv] using this
  have hbasis : IsTranscendenceBasis ℚ r :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite hT.1.cardinalMk_eq_trdeg.symm.le
  have halg : ∀ x : P.K, IsAlgebraic (Algebra.adjoin ℚ (Set.range r)) x := fun x => by
    haveI := hbasis.isAlgebraic
    exact Algebra.IsAlgebraic.isAlgebraic x
  have hcard : Fintype.card (Fin P.n) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.1
    exact (by omega : P.n ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _)
  have hDetDistinct : z.val 0 = 0 := by rw [pointEq z z.A.zero_mem]; exact map_zero z.φ
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  set w : Fin P.n → F := z.val ∘ r with starInProof_8
  have hcoord : ∀ b, logHeight₁ (z.val (P.x b)) ≤ G^[4] g * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    intro b
    have hxb : AlgOfSize (G^[3] g) r (P.x b) :=
      law.base (G^[2] g) (Fin P.n) r (P.x b) hind hr (algOfSize (hgi 2) (hP.2.2.1 b)) (halg _)
    obtain ⟨H, hH0, boundedDegree_138, hHe⟩ := hxb
    set R := optionEquivLeft ℤ (Fin P.n) H with hSubmoduleConditionEqMaxSubmodule
    have hRb : NatDegreeBoundedDegreeCondition (G^[3] g) R := optionEquivLeftInProof boundedDegree_138
    have hR0Impl : R ≠ 0 := fun h => hH0 ((optionEquivLeft ℤ (Fin P.n)).injective (h.trans (map_zero _).symm))
    obtain ⟨k, hk⟩ : ∃ k, R.coeff k ≠ 0 := by
      by_contra hallImpl
      push_neg at hallImpl
      exact hR0Impl (Polynomial.ext fun k => by simp [hallImpl k])
    have hq : QuotOfSize (G^[3] g) r (aeval r (R.coeff k)) := by
      have honeImpl : Bounded (G^[3] g) (1 : MvPolynomial (Fin P.n) ℤ) := by
        have := boundedDegreeMvPolynomial_4 (σ := Fin P.n) (g := G^[3] g) (m := 1) (by simpa using Nat.one_le_two_pow)
        simpa using this
      exact ⟨R.coeff k, 1, hRb.2 k, honeImpl, by simp, by simp⟩
    have hCNotMemAdjoin : AlgOfSize (G^[4] g) (P.x ∘ T) (aeval r (R.coeff k)) :=
      law.quot (G^[3] g) (Fin P.n) r _ hcard (fun l => algOfSize (hG.powBoundInProof_6 (by norm_num) le_rfl)
        (hr l)) hq
    have hc0 := mvPolynomialNeZero hind hk
    have hcz := hG.valuationNeZero hT.1.1 (hle 5 (by norm_num)) hz hCNotMemAdjoin hc0
    have hABound_2 : ∀ l, r l ∈ z.A := fun l => hmem 2 (by norm_num) _ (hr l)
    obtain ⟨-, hcvImpl⟩ := mvPolynomialIdentity_16 z r hABound_2 (R.coeff k)
    have hcoefImpl : ∃ k, aeval w (R.coeff k) ≠ 0 := by
      refine ⟨k, ?_⟩
      intro h0
      have : z.val (aeval r (R.coeff k)) = 0 := by rw [hcvImpl]; exact h0
      rw [this, zero_mul] at hcz
      exact zero_ne_one hcz
    have hElimEqBy_11 : ∀ o : Option (Fin P.n), o.elim (P.x b) r ∈ z.A := by
      rintro (_ | l)
      · exact hmem 0 (by norm_num) _ (hP.2.2.1 b)
      · exact hABound_2 l
    have hfunImpl : (fun o : Option (Fin P.n) => z.val (o.elim (P.x b) r)) = fun o => o.elim (z.val (P.x b)) w := by
      funext o
      cases o <;> rfl
    have oneLeExpExp : R.eval₂ (aeval w).toRingHom (z.val (P.x b)) = 0 := by
      rw [optionEquivLeftEqAeval_4, ← hfunImpl]
      obtain ⟨-, hvImpl⟩ := mvPolynomialIdentity_16 z (fun o : Option (Fin P.n) => o.elim (P.x b) r) hElimEqBy_11 H
      rw [← hvImpl, hHe, hDetDistinct]
    have h := hG.root (G^[3] g) F (Fin P.n) w (z.val (P.x b)) R hRb hcoefImpl oneLeExpExp
    have subgroupInProof_13 : (0 : ℝ) ≤ G^[4] g := Nat.cast_nonneg _
    simp only [AbcStatement.ht, ← Finset.sum_div] at h
    have h2 := mul_le_mul_of_nonneg_right h hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    calc logHeight₁ (z.val (P.x b)) ≤ G (G^[3] g) * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F := h2
      _ = G^[4] g * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
        rw [show G (G^[3] g) = G^[4] g from rfl]
        field_simp
  have hw : ∀ l, logHeight₁ (w l) ≤ logHeight (z.val ∘ f) := fun l => by
    by_cases h0 : f 0 = 0
    · have : w l = 0 := by simp [starInProof_8, maxInProof_116, h0, hDetDistinct]
      rw [this, logHeight₁_zero]
      exact logHeight_nonneg _
    · have rEqZero := hG.valuationNeZero hT.1.1 (hle 1 (by norm_num)) hz (hf 0) h0
      have hfA : ∀ i, f i ∈ z.A := fun i => hmem 0 (by norm_num) _ (hf i)
      have hMulEqMatrix : (f 0)⁻¹ ∈ z.A := hmem 1 (by norm_num) _ hDivPosIdentity
      have hq : w l = z.val (f l.succ) / z.val (f 0) := by
        simp only [starInProof_8, maxInProof_116, Function.comp_apply, div_eq_mul_inv]
        rw [algebraMapInProof_2 z (hfA l.succ) hMulEqMatrix, eq_inv_of_mul_eq_one_right rEqZero]
      rw [hq, logHeight₁_div_eq_logHeight]
      have he : ![z.val (f l.succ), z.val (f 0)] = (z.val ∘ f) ∘ ![l.succ, 0] := by
        funext k
        fin_cases k <;> rfl
      rw [he]
      exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (w l) ≤ P.n * logHeight (z.val ∘ f) := by
    calc ∑ l, logHeight₁ (w l) ≤ ∑ _l : Fin P.n, logHeight (z.val ∘ f) := Finset.sum_le_sum fun l _ => hw l
      _ = P.n * logHeight (z.val ∘ f) := by simp
  set rangeInProof_4 := logHeight (z.val ∘ f)
  set d : ℝ := (finrank ℚ F : ℝ)
  have hRankLtAleph0IffIdentity : 0 ≤ rangeInProof_4 := logHeight_nonneg _
  have subgroupInProof_13 : (0 : ℝ) ≤ G^[4] g := Nat.cast_nonneg _
  have honeImpl : ∀ b, logHeight₁ (z.val (P.x b)) ≤ G^[4] g * (d + P.n * rangeInProof_4) := fun b =>
    (hcoord b).trans (mul_le_mul_of_nonneg_left (by linarith) subgroupInProof_13)
  have coeffInProof_52 : logHeight (z.val ∘ P.x) ≤ (P.M + 1) * (G^[4] g * (d + P.n * rangeInProof_4)) := by
    calc logHeight (z.val ∘ P.x) ≤ ∑ b, logHeight₁ (z.val (P.x b)) := Arithmetic.V.BoundedDegreeImpl.heightBound_2 _
      _ ≤ ∑ _b : Fin (P.M + 1), G^[4] g * (d + P.n * rangeInProof_4) := Finset.sum_le_sum fun b _ => honeImpl b
      _ = (P.M + 1) * (G^[4] g * (d + P.n * rangeInProof_4)) := by simp
  have shortInProof_3 := logLePow_2 hS hT.2.1 hT.2.2 (g := g)
  have hC : ((P.M : ℝ) + 1) * G^[4] g * (P.n + 1) ≤ G' g := by exact_mod_cast shortInProof_3
  have hn0Impl : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
  have hM0Impl : (0 : ℝ) ≤ P.M + 1 := by positivity
  have isIntegralInProof_187 : 0 ≤ d + rangeInProof_4 := by linarith
  calc logHeight (z.val ∘ P.x) ≤ (P.M + 1) * (G^[4] g * (d + P.n * rangeInProof_4)) := coeffInProof_52
    _ ≤ ((P.M : ℝ) + 1) * G^[4] g * (P.n + 1) * (d + rangeInProof_4) := by
      have : d + P.n * rangeInProof_4 ≤ (P.n + 1) * (d + rangeInProof_4) := by nlinarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hM0Impl subgroupInProof_13)
      nlinarith
    _ ≤ G' g * (d + rangeInProof_4) := mul_le_mul_of_nonneg_right hC isIntegralInProof_187

end Arithmetic.TowerFactorials
