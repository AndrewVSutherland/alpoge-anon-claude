import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition2
import P.ArithmeticVariants.ExplicitTowerBounds.Arithmetic

noncomputable section
namespace Arithmetic.PointsImpl
open NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.HeightBounds
open Arithmetic.V.valuationInProof IsWeightedHomogeneousLogHeightTheory
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open System
open Arithmetic.V.GrowthSteps.PderivOneImpFalseTheory
open Fintype (card)

private def chartImpl {n : ℕ} : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (Sum.inr ()) Sum.inl

private theorem injectiveChart {n : ℕ} : Function.Injective (chartImpl (n := n)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [chartImpl]

private def idealEqZero {n : ℕ} {F : Type} (y : Option (Fin n) → F) : Fin n ⊕ Unit → F :=
  Sum.elim (y ∘ some) fun _ => y none

private theorem chartEqY {n : ℕ} {F : Type} (y : Option (Fin n) → F) :
    idealEqZero y ∘ chartImpl = y := by
  funext o
  cases o <;> rfl

private theorem logHeightIdentity_40 {n : ℕ} {F : Type} [Field F] [NumberField F]
    (y : Option (Fin n) → F) :
    logHeight (idealEqZero y) = logHeight y := by
  refine le_antisymm ?_ ?_
  · have : idealEqZero y = y ∘ Sum.elim some fun _ => none := by
      funext l
      cases l <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  · conv_lhs => rw [← chartEqY y]
    exact logHeight_comp_le _ _

private theorem isWeightedHomogeneousIffIs {ι : Type} (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun _ => Pi.single () 1) k ↔ P.IsHomogeneous (k ()) := by
  have hw : ∀ d : ι →₀ ℕ,
      Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d = fun _ => Finsupp.weight 1 d := by
    intro d; ext u; simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · have := congrFun ((hw d).symm.trans (h hd)) ()
    simpa using this
  · rw [hw d, h hd]

private def systemInProof_9 {n N : ℕ} (Φ : MvPolynomial (Option (Fin n)) ℤ)
    (hΦ : Φ.IsHomogeneous N) : System where
  σ := Fin n
  ν := Unit
  B := Unit
  β := fun _ => ()
  ρ := fun _ => rename chartImpl Φ
  homogeneous := fun _ =>
    ⟨fun _ => N, (isWeightedHomogeneousIffIs _ _).mpr hΦ.rename_isHomogeneous⟩

private def elimInProof_97 {n : ℕ} {F : Type} [Field F] (w : Fin n → F) (s : Fin n) :
    Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

private def elimInl_14 {n : ℕ} : Option (Fin n) → Fin n → Fin n ⊕ Unit :=
  fun o => o.elim Sum.inl fun s => Function.update Sum.inl s (Sum.inr ())

private theorem matrixEqElim {n : ℕ} {F : Type} [Field F] (w : Fin n → F)
    (o : Option (Fin n)) :
    (Matrix.of fun s t => elimInProof_97 w s (elimInl_14 o t)).det = o.elim 1 w := by
  classical
  cases o with
  | none =>
    have : (Matrix.of fun s t => elimInProof_97 w s (elimInl_14 none t)) = 1 := by
      ext s t; simp [elimInProof_97, elimInl_14, Matrix.one_apply]
    simp [this]
  | some s =>
    have : (Matrix.of fun s' t => elimInProof_97 w s' (elimInl_14 (some s) t)) =
        1 + Matrix.replicateCol Unit (w - Pi.single s (1 : F)) *
          Matrix.replicateRow Unit (Pi.single s (1 : F)) := by
      ext s' t
      by_cases ht : t = s
      · subst ht
        simp [elimInProof_97, elimInl_14, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply]
      · simp [elimInProof_97, elimInl_14, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply,
          Function.update_apply, ht]
    rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp

private theorem systemGtAeval {n N : ℕ} {F : Type} [Field F]
    {Φ : MvPolynomial (Option (Fin n)) ℤ}
    (hΦ : Φ.IsHomogeneous N) (y : Option (Fin n) → F) (hy : aeval y Φ = 0)
    (h0 : aeval y (pderiv none Φ) ≠ 0) :
    (systemInProof_9 Φ hΦ).OrderReductionHypotheses (idealEqZero y)
      (elimInProof_97 fun s => -aeval y (pderiv (some s) Φ) / aeval y (pderiv none Φ)) := by
  have hderImpl : ∀ o, aeval (idealEqZero y) (pderiv (chartImpl o) (rename chartImpl Φ)) =
      aeval y (pderiv o Φ) := by
    intro o
    rw [pderiv_rename injectiveChart, aeval_rename, chartEqY]
  refine ⟨fun _ => ?_, ?_, fun _ _ => rfl, fun (s : Fin n) _ => ?_⟩
  · change aeval (idealEqZero y) (rename chartImpl Φ) = 0
    rw [aeval_rename, chartEqY, hy]
  · change (Matrix.of fun (_ _ : Unit) =>
      aeval (idealEqZero y) (pderiv (Sum.inr ()) (rename chartImpl Φ))).det ≠ 0
    rw [Matrix.det_unique, Matrix.of_apply]
    exact (hderImpl none).trans_ne h0
  · change ∑ l : Fin n ⊕ Unit, elimInProof_97 _ s l *
      aeval (idealEqZero y) (pderiv l (rename chartImpl Φ)) = 0
    rw [Fintype.sum_sum_type]
    simp only [elimInProof_97, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    rw [show (Sum.inl s : Fin n ⊕ Unit) = chartImpl (some s) from rfl, hderImpl,
      show (Sum.inr default : Fin n ⊕ Unit) = chartImpl none from rfl, hderImpl]
    field_simp
    ring

private theorem logHeightEqZero_6 {n : ℕ} {F : Type} [Field F] [NumberField F] :
    logHeight (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) = 0 := by
  have h := logHeight_pow (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) 2
  have hsq : (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) ^ 2 = 1 := by
    funext o
    cases o <;> simp
  rw [hsq, logHeight_one] at h
  push_cast at h
  linarith

private theorem aevalIdentity_781 {ι F : Type} [Field F] {φ : MvPolynomial ι ℤ}
    {D : ℕ} (hφ : φ.IsHomogeneous D) (t : F) (z : ι → F) : aeval (t • z) φ = t ^ D * aeval z φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hφ.degree_eq_sum_deg_support hα, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

private theorem valueNonneg_154 (bGt : NumberFieldLogFinrankCondition) (B : ℕ) (F : Type) [Field F]
    [NumberField F] : 0 ≤ sizeMvPolynomial B F := by
  obtain ⟨h1, h2, -⟩ := (bGt F).2 B
  rw [h2]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem addBound_761 (bGt : NumberFieldLogFinrankCondition) (A B : ℕ) (F : Type) [Field F]
    [NumberField F] : sizeMvPolynomial A F + B ≤ sizeMvPolynomial (A + B + 1) F := by
  obtain ⟨hA1, hA, isCoprimeAlgebraMap_2⟩ := (bGt F).2 A
  obtain ⟨hcomapImpl, hC, -⟩ := (bGt F).2 (A + B + 1)
  have hmono := isCoprimeAlgebraMap_2 (A + B + 1) (by omega)
  rw [hA, hC]
  push_cast
  have h1 : (A : ℝ) * logFinrank A F ≤ A * logFinrank (A + B + 1) F :=
    mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
  have h2 : ((B : ℝ) + 1) * 1 ≤ (B + 1) * logFinrank (A + B + 1) F :=
    mul_le_mul_of_nonneg_left hcomapImpl (by positivity)
  nlinarith

theorem bGtQuot : MonotoneMonotoneConditionCondition := by
  intro bGt E G hG maximalIdealEqLog quot g n N Φ hn hΦ hb F _ _ x hx h0
  classical
  change (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
      Bounded (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) H ∧ aeval (x ∘ some) H = 0) ∨
    logHeight (fun i => aeval x (pderiv i Φ)) ≤
      (n + 1 / 2) * logHeight x + finrank ℚ F * sizeMvPolynomial (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) F
  set g' := 4 * (g + 1) ^ 2 with hg'
  have listHeightLog := logHeight_nonneg x
  have hC0Impl : (0 : ℝ) ≤ finrank ℚ F * sizeMvPolynomial (E g' + G (g + 1) + 1) F :=
    mul_nonneg (Nat.cast_nonneg _) (valueNonneg_154 bGt _ F)
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · right
    have : Subsingleton (Option (Fin 0)) :=
      ⟨by rintro (_ | ⟨⟨_, h⟩⟩) (_ | ⟨⟨_, h'⟩⟩) <;> first | rfl | omega⟩
    rw [logHeight_eq_zero_of_subsingleton]
    push_cast at hC0Impl ⊢
    nlinarith
  by_cases hz : ∃ s, x (some s) = 0
  · obtain ⟨s, hs⟩ := hz
    left
    exact ⟨X s, 1, X_ne_zero s, isHomogeneous_X ℤ s, boundedDegreeMvPolynomial (by omega) s, by simp [hs]⟩
  push Not at hz
  set s₀ : Fin n := ⟨0, hnpos⟩ with hs₀
  set t : F := (x (some s₀))⁻¹ with ht
  have ht0Impl : t ≠ 0 := inv_ne_zero (hz s₀)
  set y : Option (Fin n) → F := t • x with hy
  have hyΦ : aeval y Φ = 0 := by rw [hy, aevalIdentity_781 hΦ, hx, mul_zero]
  have hAevalIdentity_215 : ∀ i, aeval y (pderiv i Φ) = t ^ (N - 1) * aeval x (pderiv i Φ) := fun i =>
    aevalIdentity_781 hΦ.pderiv t x
  have hPrimrecSuccEqZero_9 : aeval y (pderiv none Φ) ≠ 0 := by
    rw [hAevalIdentity_215]
    exact mul_ne_zero (pow_ne_zero _ ht0Impl) h0
  have hy1 : y (some s₀) = 1 := by
    simp only [hy, Pi.smul_apply, smul_eq_mul, ht]
    exact inv_mul_cancel₀ (hz s₀)
  have hyz : ∀ s, y (some s) ≠ 0 := fun s => by
    simp only [hy, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero ht0Impl (hz s)
  have evalPderiv_4 : logHeight (fun i => aeval x (pderiv i Φ)) =
      logHeight (fun i => aeval y (pderiv i Φ)) := by
    have : (fun i => aeval y (pderiv i Φ)) = t ^ (N - 1) • fun i => aeval x (pderiv i Φ) := by
      funext i
      rw [hAevalIdentity_215, Pi.smul_apply, smul_eq_mul]
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ ht0Impl)]
  have hLogEqBy_9 : logHeight y = logHeight x := logHeight_smul_eq_logHeight x ht0Impl
  set c := aeval y (pderiv none Φ) with hc
  set w : Fin n → F := fun s => -aeval y (pderiv (some s) Φ) / c with hw
  set S := systemInProof_9 Φ hΦ with hS
  set x' := idealEqZero y with hx'
  let lead : S.B → S.σ := fun _ => s₀
  have hl : S.InlLeadCondition_2 lead := fun _ => rfl
  have hyp : S.OrderReductionHypotheses x' (elimInProof_97 w) := systemGtAeval hΦ y hyΦ hPrimrecSuccEqZero_9
  have hN : S.InlLeadCondition lead x' := ⟨fun s => hyz s, fun _ => hy1⟩
  have hcardS : card (S.σ ⊕ S.ν) = n + 1 := by
    change card (Fin n ⊕ Unit) = n + 1
    simp
  obtain ⟨a, b, ha, hb', hplImpl⟩ := maximalIdealEqLog S lead hl F x' (elimInProof_97 w) hyp hN
  have hupImpl : logHeight (fun i => aeval y (pderiv i Φ)) ≤
      logHeight (S.inlInProof_3 (elimInProof_97 w)) := by
    have hgy : (fun i => aeval y (pderiv i Φ)) = c • ((fun o : Option (Fin n) =>
        o.elim (1 : F) fun _ => -1) * fun o =>
          (Matrix.of fun s t => elimInProof_97 w s (elimInl_14 o t)).det) := by
      funext o
      cases o with
      | none => simp [matrixEqElim, hc]
      | some s =>
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, matrixEqElim, Option.elim_some,
          hw]
        field_simp
    rw [hgy, logHeight_smul_eq_logHeight _ hPrimrecSuccEqZero_9]
    refine (logHeight_mul_le _ _).trans ?_
    rw [logHeightEqZero_6, zero_add]
    exact logHeight_comp_le (fun o => (⟨elimInl_14 o, rfl⟩ :
      {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl})) (S.inlInProof_3 (elimInProof_97 w))
  have hSumEqZero : ∀ β', logHeightInProof S.β x' β' = logHeight x' := fun β' =>
    logHeight_comp_equiv (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim (α := Unit) _ _) x'
  have honeImpl : ∀ l, logHeight₁ (x' l) ≤ logHeight x' := fun l => by
    rw [logHeight₁_eq_logHeight]
    have : (![x' l, 1] : Fin 2 → F) = x' ∘ ![l, Sum.inl s₀] := by
      funext i
      fin_cases i
      · rfl
      · exact hy1.symm
    rw [this]
    exact logHeight_comp_le _ _
  have hLogHeightIdentity_11 : logHeight x' = logHeight x := (logHeightIdentity_40 y).trans hLogEqBy_9
  set e := leadInProof_4 S lead with he
  have hg2 : 2 ≤ g' := by nlinarith
  have hcard : card (S.LeadInlCarrier lead ⊕ (LeadInlCarrier_2 S lead ⊕ S.ν)) +
      card ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3) ≤ g' := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hcardS]
    nlinarith
  have hgg : g ≤ 2 ^ 2 ^ g' :=
    (show g ≤ g' by nlinarith).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le))
  have hρ : ∀ i, Bounded (2 ^ 2 ^ g') (leadMvPolynomial S lead i) := by
    rintro (s | i)
    · exact boundedDegreeMvPolynomial_21 Nat.one_le_two_pow _
    · exact boundedDegreeRename e.injective (boundedDegreeRename injectiveChart (boundedDegree hb hgg))
  rcases quot g' (S.LeadInlCarrier lead) (LeadInlCarrier_2 S lead ⊕ S.ν) ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3)
    (leadMvPolynomial S lead) (mvPolynomialInProof_442 e x') (mvPolynomialInProof_299 e x') hcard hρ (boundedDegreeFieldIdentity hg2 e x') F
    (x' ∘ e.symm) (fun s => elimInProof_97 w s.1 ∘ e.symm) (arithmeticInProof_179 x')
    (arithmeticInProof_137 x' fun s => elimInProof_97 w s.1)
    (tangentGtLead S lead x' (elimInProof_97 w) hyp hN) (aevalDistinct_11 e x')
    (fun s => aevalIdentity_183 e x' _ s) with hex | hfr
  ·
    left
    obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := hex
    have hE : E g' ≤ E g' + G (g + 1) + 1 := by omega
    let H' : MvPolynomial {s : Fin n // s₀ ≠ s} ℤ := H
    set P : MvPolynomial (Fin n) ℤ := rename Subtype.val H' with hP
    have houseInProof_7 := mvPolynomialIsHomogeneous_9 s₀ P
    refine ⟨mvPolynomialInProof_187 s₀ P, P.totalDegree,
      mvPolynomialNeZero_31 s₀ (fun s hs h => hs h.symm) hH0, houseInProof_7, ?_, ?_⟩
    · refine ⟨houseInProof_7.totalDegree_le.trans ((totalDegree_rename_le _ _).trans (boundedDegree_138.1.trans hE)), ?_⟩
      exact (mvPolynomialLeSupport_4 s₀ P).trans
        ((renameEqSupport Subtype.val_injective H').le.trans
          (boundedDegree_138.2.trans (Nat.pow_le_pow_right (by norm_num) hE)))
    · have hyv : aeval (y ∘ some) (mvPolynomialInProof_187 s₀ P) = 0 := by
        rw [aevalIdentity_177 s₀ P _ hy1, hP, aeval_rename]
        have transcendentalAlgebraMap_9 : (y ∘ some) ∘ (Subtype.val : {s : Fin n // s₀ ≠ s} → Fin n) =
            (x' ∘ e.symm) ∘ Sum.inl := by
          funext s
          exact (congrArg x' (leadEqInl S lead s)).symm
        rw [transcendentalAlgebraMap_9]
        exact hAevalIdentity_5
      have hscImpl := aevalIdentity_781 houseInProof_7 t (x ∘ some)
      rw [show t • (x ∘ some) = y ∘ some from rfl, hyv] at hscImpl
      exact (mul_eq_zero.mp hscImpl.symm).resolve_left (pow_ne_zero _ ht0Impl)
  · right
    let idx : S.Frame → S.LeadInlCarrier lead → (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3 :=
      fun k t => (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)
    have hfsImpl : infinitePlaceMult (S.matrixLead lead x' (elimInProof_97 w)) (S.inlInProof_8 lead x') a b ≤
        (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) + finrank ℚ F * sizeMvPolynomial (E g') F :=
      hfr (fun v => idx (a v)) (fun v => idx (b v)) ha hb'
    have hsum : ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ (n + 1 : ℝ) * logHeight x' := by
      calc ∑ l, logHeight₁ ((x' ∘ e.symm) l) = ∑ l, logHeight₁ (x' l) :=
            Equiv.sum_comp e.symm fun l => logHeight₁ (x' l)
        _ ≤ ∑ _l : S.σ ⊕ S.ν, logHeight x' := Finset.sum_le_sum fun l _ => honeImpl l
        _ = (n + 1 : ℝ) * logHeight x' := by
            rw [Finset.sum_const, Finset.card_univ, hcardS, nsmul_eq_mul]
            push_cast
            ring
    have hMulNeZeroDistinct : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε : (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ 1 / 2 * logHeight x' := by
      have hgn : (2 * (n + 1) : ℝ) ≤ g' + 1 := by
        exact_mod_cast (by nlinarith : 2 * (n + 1) ≤ g' + 1)
      calc (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l)
          ≤ 1 / (g' + 1) * ((n + 1 : ℝ) * logHeight x') :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (n + 1) / (g' + 1) * logHeight x' := by ring
        _ ≤ 1 / 2 * logHeight x' := by
            refine mul_le_mul_of_nonneg_right ?_ hMulNeZeroDistinct
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have hMatrixGtElim : ∑ s, logHeightInProof S.β x' (S.β (.inl s)) = n * logHeight x' := by
      simp only [hSumEqZero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      exact_mod_cast Fintype.card_fin n
    have hG1Impl : (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤ G (g + 1) * finrank ℚ F := by
      rw [hcardS]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG (by omega)) (Nat.cast_nonneg _)
    have hFieldTermLeMul : (finrank ℚ F : ℝ) * sizeMvPolynomial (E g') F + G (g + 1) * finrank ℚ F ≤
        finrank ℚ F * sizeMvPolynomial (E g' + G (g + 1) + 1) F := by
      have := mul_le_mul_of_nonneg_left (addBound_761 bGt (E g') (G (g + 1)) F)
        (Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ finrank ℚ F)
      nlinarith
    rw [evalPderiv_4]
    rw [hMatrixGtElim, hLogHeightIdentity_11] at hplImpl
    rw [hLogHeightIdentity_11] at hε
    linarith

end Arithmetic.PointsImpl
