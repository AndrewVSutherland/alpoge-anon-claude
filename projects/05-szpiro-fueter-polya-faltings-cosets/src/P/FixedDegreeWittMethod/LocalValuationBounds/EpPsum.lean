module
public import P.FixedDegreeWittMethod.LocalValuationBounds.LogHeight2
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticSubmoduleMatrix3

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Loc.EqFalseOrEqTrueEpTheory
open Polynomial NumberField IsDedekindDomain Arithmetic.WittVectorMethod.Core

variable {L : Type} [Field L] [NumberField L] {w : PrImpl L} {q : ℕ}

def ValuationCondition_34 (w : PrImpl L) (q : ℕ) (N : ℤ) (y : L) : Prop := w.valuation L (q : L) ^ N ≤ w.valuation L y

theorem valuationBound_66 (hq : Over w q) {M N : ℤ} (h : M ≤ N) : w.valuation L (q : L) ^ N ≤ w.valuation L (q : L) ^ M :=
  powBoundInProof_678 (valuationNeZero_2 hq) (valuationLtOne_27 hq).le h

theorem ValuationCondition_34.mono (hq : Over w q) {M N : ℤ} (h : M ≤ N) {y : L} (hy : ValuationCondition_34 w q M y) : ValuationCondition_34 w q N y :=
  (valuationBound_66 hq h).trans hy

theorem ValuationCondition_34.lamNeZero (hq : Over w q) {N : ℤ} {y : L} (hy : ValuationCondition_34 w q N y) : y ≠ 0 := by
  rintro rfl
  rw [ValuationCondition_34, map_zero, le_zero_iff] at hy
  exact zpow_ne_zero _ (valuationNeZero_2 hq) hy

theorem ValuationCondition_34.mul (hq : Over w q) {M N : ℤ} {x y : L} (hx : ValuationCondition_34 w q M x) (hy : ValuationCondition_34 w q N y) :
    ValuationCondition_34 w q (M + N) (x * y) := by
  rw [ValuationCondition_34, zpow_add₀ (valuationNeZero_2 hq), map_mul]
  exact mul_le_mul' hx hy

theorem valuationLeOne_97 (hq : Over w q) {K M N : ℤ} {e x c d : L} (h : x * c = d) (hc : ValuationCondition_34 w q K c)
    (hd : WithTopCondition w q M d) (he : WithTopCondition w q N e) (hK : K ≤ N + M) : w.valuation L (e * x) ≤ 1 := by
  refine valuationLeOne_43 w (hc.lamNeZero hq) h ?_
  rw [← map_mul]
  exact (valuationIff_3.1 ((he.mul hq hd).mono hq hK)).trans hc

theorem valuationLeOne_74 (hq : Over w q) {M N : ℤ} {e x : L} (he : WithTopCondition w q N e) (hx : WithTopCondition w q M x) (h : 0 ≤ N + M) :
    w.valuation L (e * x) ≤ 1 :=
  valuationIff_10.1 ((he.mul hq hx).mono hq h)

theorem valuationLeOne_25 {η ζ A : Type} {E : ζ → Type} [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (T : MatrixInProof L η ζ A E) (hq : Over w q) {k₁ k₂ a B G N : ℕ} {m : ℤ} (hT : T.SubringLamCondition k₁ k₂)
    (isOpenMemTarget : A → Prop) (valuationIff_2 : ∀ i, E i → Prop) (valuationAlgebraMap_5 : ∀ i x, isOpenMemTarget x → valuationIff_2 i (T.s i x))
    (hN : G + 2 * B + 1 ≤ N) (hm : m ≤ B) (intermediateFieldAdjoin_53 : ∀ i σ, WithTopCondition w q 0 (T.polynomialMvPolynomial i σ))
    (valuationEp : ∀ i σ, (valuationIff_2 i σ → w.valuation L (T.ep' i σ) = 1) ∧
      (¬ valuationIff_2 i σ → w.valuation L (T.ep' i σ) = w.valuation L (q : L) ^ (B + 1)))
    (hz : ∀ i σ, (valuationIff_2 i σ → WithTopCondition w q 0 (T.z i σ)) ∧ WithTopCondition w q (-B) (T.z i σ))
    (hg : ∀ i σ, (valuationIff_2 i σ → ValuationCondition_34 w q a (T.g' i σ)) ∧ ValuationCondition_34 w q G (T.g' i σ))
    (hep : ∀ x, WithTopCondition w q 0 (T.epImpl x) ∧ (¬ isOpenMemTarget x → WithTopCondition w q N (T.epImpl x)))
    (hy : ∀ j x, (isOpenMemTarget x → WithTopCondition w q 0 (T.y j x)) ∧ WithTopCondition w q (-B) (T.y j x))
    (hbe : ∀ x, (isOpenMemTarget x → WithTopCondition w q m (T.be x)) ∧ WithTopCondition w q (-B) (T.be x))
    (hvp : WithTopCondition w q a T.vp) (hβ : ValuationCondition_34 w q m (T.β * T.vp ^ (k₁ + 1))) (hsum : ValuationCondition_34 w q a (∑ x, T.epImpl x ^ k₂)) :
    ∀ t ∈ T.formsImpl, WithTopCondition w q 0 t := by
  have one : WithTopCondition w q 0 1 := valuationIff_10.2 (map_one _).le
  have signIdentity : ∀ i σ, ¬ valuationIff_2 i σ → WithTopCondition w q (B + 1 : ℕ) (T.ep' i σ) := fun i σ h =>
    valuationIff_3.2 (by rw [(valuationEp i σ).2 h, zpow_natCast])
  have unit : ∀ i σ, valuationIff_2 i σ → ValuationCondition_34 w q 0 (T.ep' i σ) := fun i σ h => by rw [ValuationCondition_34, (valuationEp i σ).1 h, zpow_zero]
  have upper : ∀ i σ, ValuationCondition_34 w q (B + 1 : ℕ) (T.ep' i σ) := fun i σ => by
    by_cases h : valuationIff_2 i σ
    · exact (unit i σ h).mono hq (by positivity)
    · rw [ValuationCondition_34, (valuationEp i σ).2 h, zpow_natCast]
  refine fun t ht => valuationIff_10.2 (T.valuationLeOne_25 w (fun i σ => valuationIff_10.1 (intermediateFieldAdjoin_53 i σ)) (fun i σ => ?_)
    (fun i σ => ?_) (fun j x => ?_) ?_ t ht)
  · by_cases h : valuationIff_2 i σ
    · exact ((valuationEp i σ).1 h).le
    · exact valuationIff_10.1 ((signIdentity i σ h).mono hq (by positivity))
  · by_cases h : valuationIff_2 i σ
    · exact valuationLeOne_74 hq (valuationIff_10.2 ((valuationEp i σ).1 h).le) ((hz i σ).1 h) le_rfl
    · exact valuationLeOne_74 hq (signIdentity i σ h) (hz i σ).2 (by omega)
  · have hLogBound_46 : T.aLePow x * (T.β * T.vp ^ (k₁ + 1)) = T.be x := by rw [← mul_assoc, hT.2.1]
    rcases j with j | j | ⟨j, i⟩
    · fin_cases j
      · exact valuationLeOne_74 hq (hep x).1 one le_rfl
      · exact valuationLeOne_74 hq (hep x).1 hvp (by omega)
      · by_cases h : isOpenMemTarget x
        · exact valuationLeOne_97 hq hLogBound_46 hβ ((hbe x).1 h) (hep x).1            (by omega)
        · exact valuationLeOne_97 hq hLogBound_46 hβ (hbe x).2 ((hep x).2               h) (by omega)
    · by_cases h : isOpenMemTarget x
      · exact valuationLeOne_74 hq (hep x).1 ((hy j x).1 h) le_rfl
      · exact valuationLeOne_74 hq ((hep x).2 h) (hy j x).2 (by omega)
    · fin_cases j
      · exact valuationLeOne_74 hq (hep x).1 (intermediateFieldAdjoin_53 _ _) le_rfl
      · by_cases h : isOpenMemTarget x
        · exact valuationLeOne_97 hq (hT.1 i x).1 ((hg _ _).1 (valuationAlgebraMap_5             i x h)) hvp (hep x).1 (by omega)
        · exact valuationLeOne_97 hq (hT.1 i x).1 (hg _ _).2 hvp                   ((hep x).2 h) (by omega)
      · by_cases h : isOpenMemTarget x
        · exact valuationLeOne_97 hq (hT.1 i x).2 ((unit _ _ (valuationAlgebraMap_5              i x h)).mul hq ((hg _ _).1 (valuationAlgebraMap_5 i x h))) hvp
            (hep x).1 (by omega)
        · exact valuationLeOne_97 hq (hT.1 i x).2 ((upper _ _).mul                 hq (hg _ _).2) hvp ((hep x).2 h) (by omega)
  · simpa using valuationLeOne_97 hq hT.2.2 hsum hvp one (by omega)

theorem valuationCondition_31 (hq : Over w q) {A : Type} [Fintype A] (e : A → L) (isOpenMemTarget : A → Prop) {a₀ : A} (h₀ : isOpenMemTarget a₀)
    {δ a N k : ℕ} (hA : Fintype.card A ≤ δ) (hN : δ < N) (ha : δ ≤ a ∨ δ < q) (hk : 0 < k)
    (he : ∀ x, WithTopCondition w q 0 (e x) ∧ (isOpenMemTarget x → WithTopCondition w q N (e x - 1)) ∧ (¬ isOpenMemTarget x → WithTopCondition w q N (e x))) :
    ValuationCondition_34 w q a (∑ x, e x ^ k) := by
  classical
  set c := (Finset.univ.filter isOpenMemTarget).card with hc
  have hc0 : 0 < c := Finset.card_pos.2 ⟨a₀, by simpa using h₀⟩
  have hSumLeMul : c ≤ δ := (Finset.card_filter_le _ _).trans hA
  have hdvd : q ^ padicValNat q c ≤ c := Nat.le_of_dvd hc0 pow_padicValNat_dvd
  have hvImpl : padicValNat q c < c := (Nat.lt_pow_self hq.1.one_lt).trans_le hdvd
  have hva : padicValNat q c ≤ a := by
    rcases ha with ha | ha
    · omega
    · by_contra h
      have := Nat.le_self_pow (n := padicValNat q c) (by omega) q
      omega
  have hvalImpl : ValuationCondition_34 w q (padicValNat q c) (c : L) := by
    rw [ValuationCondition_34, valuationIdentity_31 hq hc0.ne', zpow_natCast]
  have hrestImpl : WithTopCondition w q N (∑ x, (e x ^ k - if isOpenMemTarget x then 1 else 0)) := WithTopCondition.mprInProof _ _ fun x _ => by
    split_ifs with h
    · exact WithTopCondition.coeffCondition_19 hq (he x).1 ((he x).2.1 h) k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hp : WithTopCondition w q 0 (e x ^ k) := valuationIff_10.2 (by
        rw [map_pow]
        exact pow_le_one' (valuationIff_10.1 (he x).1) k)
      simpa [pow_succ] using hp.mul hq ((he x).2.2 h)
  have hsum : ∑ x, e x ^ k = (c : L) + ∑ x, (e x ^ k - if isOpenMemTarget x then 1 else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole, hc]
    ring
  rw [ValuationCondition_34, hsum, valuationIdentity_75 hq (by omega) hvalImpl hrestImpl]
  exact hvalImpl.mono hq (by omega)

theorem aevalInProof_22 {ι : Type} (Φ : ZModTailDistSigData L ι) {i : ι} (h : Φ.CondSuccCondition w i) {N : ℤ} (P : ℚ[X]) (D : ℚ)
    (h₀ : WithTopCondition w q N (aeval (Φ.ρ Φ.i₀) P / (D : L))) : WithTopCondition w q N (aeval (Φ.ρ i) P / (D : L)) := by
  obtain ⟨γ, hγ, hi⟩ := h
  rw [← hi, aevalIdentity_266, ← mapDivMapRatCastEq]
  exact (WithTopCondition.map hγ).2 h₀

theorem valuationConditionAeval {ι : Type} (Φ : ZModTailDistSigData L ι) {i j : ι} (h : Φ.CondSuccCondition w i) (hj : j ≠ i) {N : ℤ} (P : ℚ[X])
    (h₀ : ∀ i, i ≠ Φ.i₀ → ValuationCondition_34 w q N (aeval (Φ.ρ Φ.i₀) P - aeval (Φ.ρ i) P)) :
    ValuationCondition_34 w q N (aeval (Φ.ρ i) P - aeval (Φ.ρ j) P) := by
  obtain ⟨γ, hγ, hi⟩ := h
  obtain ⟨l, hl⟩ := Φ.adjoinLeSubmodule γ.symm j
  have hl' : γ (Φ.ρ l) = Φ.ρ j := by rw [← hl, AlgEquiv.apply_symm_apply]
  have hNeInProof : l ≠ Φ.i₀ := fun e => hj (Φ.inj (by rw [← hl', e, hi]))
  rw [ValuationCondition_34, ← hi, ← hl', aevalIdentity_266, aevalIdentity_266, ← map_sub, hγ]
  exact h₀ l hNeInProof

theorem valuationConditionMemUniv (hq : Over w q) {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → L) (i : ι) {K δ G : ℕ}
    (hδ : Fintype.card ι ≤ δ) (hG : δ * K ≤ G) (h : ∀ j, j ≠ i → ValuationCondition_34 w q K (f j)) :
    ValuationCondition_34 w q G (∏ j ∈ Finset.univ.erase i, f j) := by
  refine ValuationCondition_34.mono hq ?_ (cardLeValuation w _ f _ K fun j hj => h j (Finset.ne_of_mem_erase hj))
  have : K * (Finset.univ.erase i).card ≤ G :=
    (Nat.mul_le_mul_left K (Finset.card_erase_le.trans hδ)).trans (mul_comm δ K ▸ hG)
  exact_mod_cast this

theorem valuationIdentity_97 {Ps : Finset ℕ} (hs : ∀ q ∈ Ps, q.Prime) (n : ℕ → ℤ) (hq : Over w q) (hP : q ∈ Ps) :
    w.valuation L (algebraMap ℚ L (idealInProof_20 Ps n)) = w.valuation L (q : L) ^ n q := by
  rw [eq_ratCast, valuationIdentity_95 hq (idealNeZero_4 (fun q hq => (hs q hq).ne_zero) n),
    padicValRatIdentity hs n hP]

theorem logBound_653 {Ps : Finset ℕ} {B : ℕ → ℕ} {f : ℕ → ℝ} {K : ℝ} (h : ∀ q ∈ Ps, f q ≤ K * (B q + 1)) :
    ∑ q ∈ Ps, f q * Real.log q ≤ K * ∑ q ∈ Ps, (B q + 1) * Real.log q := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun q hq => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h q hq) (Real.log_natCast_nonneg q)

theorem logHeightLeNatDegree {Ps : Finset ℕ} {B N : ℕ → ℕ} {δ c : ℕ} (k₁ : ℕ) (hc : c ≤ δ)
    (hN : ∀ q, N q ≤ arithmeticSubmoduleMatrix_43 δ (B q)) {b : ℚ[X]}
    (hb : matrixInProof_38 b (∑ q ∈ Ps, ((N q : ℝ) + 4 * c * B q) * Real.log q + 2 * c + 2)) (k : ℕ) :
    Height.logHeight₁ (b.coeff k) ≤ arithmeticSubmoduleMatrix_26 δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q) := by
  have h1 := logBound_653 (Ps := Ps) (B := B) (f := fun q => (N q : ℝ) + 4 * c * B q)
    (K := (8 * (δ + 1) ^ 5 : ℕ)) fun q _ => by
      have : N q + 4 * c * B q ≤ 8 * (δ + 1) ^ 5 * (B q + 1) :=
        (Nat.add_le_add (hN q) (by gcongr)).trans (addLePow_105 δ (B q))
      exact_mod_cast this
  have h2 : 2 * c + 2 ≤ 8 * (δ + 1) ^ 5 := by
    have := Nat.le_self_pow (n := 5) (by norm_num) (δ + 1)
    omega
  have h3 : 2 * (8 * (δ + 1) ^ 5) ≤ arithmeticSubmoduleMatrix_26 δ k₁ := by
    rw [arithmeticSubmoduleMatrix_26]
    nlinarith [Nat.zero_le ((δ + 1) ^ 5 * k₁), Nat.zero_le ((δ + 1) ^ 5)]
  have h2' : (2 * c + 2 : ℝ) ≤ (8 * (δ + 1) ^ 5 : ℕ) := by exact_mod_cast h2
  have h3Impl : (2 * (8 * (δ + 1) ^ 5 : ℕ) : ℝ) ≤ arithmeticSubmoduleMatrix_26 δ k₁ := by exact_mod_cast h3
  have h4 : 0 ≤ 1 + ∑ q ∈ Ps, ((B q : ℝ) + 1) * Real.log q := by positivity
  have h5 := mul_le_mul_of_nonneg_right h3Impl h4
  linarith [heightLeMul_5 hb k]

theorem heightLeLog_2 {Ps : Finset ℕ} (hs : ∀ q ∈ Ps, q.Prime) {B : ℕ → ℕ} {n : ℕ → ℤ} {K : ℕ}
    (h : ∀ q ∈ Ps, |n q| ≤ K * (B q + 1)) :
    Height.logHeight₁ (idealInProof_20 Ps n) ≤ K * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q) := by
  have h1 := logBound_653 (Ps := Ps) (B := B) (f := fun q => |(n q : ℝ)|) (K := K) fun q hq => by
    exact_mod_cast h q hq
  linarith [heightLeLog (fun q hq => (hs q hq).ne_zero) n, Nat.cast_nonneg (α := ℝ) K]

theorem addBound_263 (δ k₁ : ℕ) (multiplicityLeMul : Bool) : ofRealIdentity_2 δ multiplicityLeMul * (k₁ + 1) + 1 ≤ arithmeticSubmoduleMatrix_26 δ k₁ := by
  have h1 : ofRealIdentity_2 δ multiplicityLeMul ≤ (δ + 1) ^ 5 := by
    rw [ofRealIdentity_2, pow_succ' _ 4]
    split_ifs
    exacts [Nat.mul_le_mul_right _ (Nat.le_succ δ), Nat.zero_le _]
  have h2 : 0 < (δ + 1) ^ 5 := by positivity
  rw [arithmeticSubmoduleMatrix_26]
  nlinarith [Nat.mul_le_mul_right (k₁ + 1) h1, Nat.zero_le ((δ + 1) ^ 5 * k₁)]

end Arithmetic.WittVectorMethod.Loc.EqFalseOrEqTrueEpTheory

open Polynomial NumberField Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.Loc.EqFalseOrEqTrueEpTheory in
theorem Arithmetic.WittVectorMethod.Loc.arithmeticSubmoduleMatrix_73 : Arithmetic.WittVectorMethod.Loc.ArithmeticSubmoduleMatrixCondition_31 := by
  intro _ _ _ _ psumInProof iSupConstZero psumInProof_3 psumInProof_2 δ k₁ k₂ hk₂
  refine ⟨arithmeticSubmoduleMatrix_26 δ k₁, ?_⟩
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ multiplicityLeMul Ps w B hn hA hE hD v h
  have hδ : 0 < δ := (Fintype.card_pos_iff.2 ⟨a₀⟩).trans_le hA
  have hs : ∀ q ∈ Ps, q.Prime := fun q hq => (h q hq).1.1
  have hDL : algebraMap ℚ L 𝒞.D ≠ 0 := (_root_.map_ne_zero _).2 hD
  obtain ⟨C₀, hC, hC₁, hC₂⟩ : ∃ C₀ : ℕ, (C₀ = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨ C₀ = 0 ∧ multiplicityLeMul = false) ∧
      C₀ ≤ (δ + 1) ^ 4 ∧ δ * C₀ ≤ ofRealIdentity_2 δ multiplicityLeMul := by
    cases multiplicityLeMul
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨_, Or.inl rfl, by gcongr, by rw [ofRealIdentity_2, if_pos rfl]; gcongr⟩
  have ha : ∀ q ∈ Ps, δ ≤ ofRealIdentity_2 δ multiplicityLeMul ∨ δ < q := fun q hq => by
    rcases Bool.eq_false_or_eq_true multiplicityLeMul with hc | hc
    · exact Or.inl (by rw [ofRealIdentity_2, if_pos hc]; exact Nat.le_mul_of_pos_right _ (by positivity))
    · exact Or.inr ((h q hq).2.2.2.2.2.2.2.2 hc).1
  have hsep : ∀ i q, C₀ + 1 + Fintype.card (E i) ^ 2 * (2 * B q + 1) ≤ arithmeticSubmoduleMatrix_46 δ (B q) := fun i q => by
    have := hE i
    rw [arithmeticSubmoduleMatrix_46]
    gcongr
  choose θ hDifferentiableAtEqDifferentiable logHeightInProof_14 _ hIsIntegralEqPolynomial_2 hθ using fun i => cardNeValuation iSupConstZero psumInProof psumInProof_2 (S.injInProof_3 i (S.s i a₀)) Ps w B
    (fun _ => C₀) fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i, hC.imp_right fun hc =>
      ⟨hc.1, hn.trans_lt ((h q hq).2.2.2.2.2.2.2.2 hc.2).1, ((h q hq).2.2.2.2.2.2.2.2 hc.2).2 i⟩⟩
  choose e' hed formHeightInProof_11 he0 heImpl using fun i => valuationIdentity_61 psumInProof_3 psumInProof_2 (S.injInProof_3 i (S.s i a₀)) Ps w B
    fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i⟩
  have psum := fun (e : ℚ[X]) q hq => valuationCondition_31 (h q hq).1 (fun a => aeval (S.Θ a) e)
    ((S.injInProof a₀).CondSuccCondition (w q)) (a₀ := a₀) ⟨AlgEquiv.refl, fun _ => rfl, rfl⟩ (N := arithmeticSubmoduleMatrix_43 δ (B q)) hA
    (by rw [arithmeticSubmoduleMatrix_43]; omega) (ha q hq) hk₂
  obtain ⟨e, hd, hh, hNeInProof, he⟩ : ∃ e : ℚ[X], e.degree < δ ∧
      (∀ k, Height.logHeight₁ (e.coeff k) ≤ arithmeticSubmoduleMatrix_26 δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q)) ∧
      ∑ a, aeval (S.Θ a) e ^ k₂ ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, WithTopCondition (w q) q 0 (aeval (S.Θ a) e) ∧
        ((S.injInProof a₀).CondSuccCondition (w q) a → WithTopCondition (w q) q (arithmeticSubmoduleMatrix_43 δ (B q)) (aeval (S.Θ a) e - 1)) ∧
        (¬ (S.injInProof a₀).CondSuccCondition (w q) a → WithTopCondition (w q) q (arithmeticSubmoduleMatrix_43 δ (B q)) (aeval (S.Θ a) e)) := by
    rcases Ps.eq_empty_or_nonempty with hP | ⟨q, hq⟩
    · refine ⟨1, by rw [degree_one]; exact_mod_cast hδ, fun k => ?_, ?_, by simp [hP]⟩
      · rw [coeff_one, hP]
        split_ifs <;> simp
      · simpa using (Fintype.card_pos_iff.2 ⟨a₀⟩).ne'
    · obtain ⟨e, hd, hh, he⟩ := existsDegreeCard psumInProof_3 psumInProof_2 (S.injInProof a₀) Ps w B (fun q => arithmeticSubmoduleMatrix_43 δ (B q))
        fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩
      exact ⟨e, hd.trans_le (by exact_mod_cast hA), logHeightLeNatDegree k₁ hA (fun _ => le_rfl) hh,
        (psum e q hq (he q hq)).lamNeZero (h q hq).1, he⟩
  let m : ℕ → ℤ := fun q => ⌊pMemIdeal (w q) q (v 𝒞.be (S.Θ a₀))⌋
  have hm : ∀ q ∈ Ps, WithTopCondition (w q) q (m q) (v 𝒞.be (S.Θ a₀)) ∧ -(B q : ℤ) ≤ m q ∧ m q ≤ B q := fun q hq => by
    have h1 : ValuationCondition_34 (w q) q (B q) (v 𝒞.be (S.Θ a₀)) := by
      rw [ValuationCondition_34, zpow_natCast, ← map_pow]
      exact (h q hq).2.2.2.2.2.2.2.1
    have h2 := valuationBound_61 (h q hq).1 (h1.lamNeZero (h q hq).1)
    refine ⟨valuationIff_3.2 h2, nBound_14 (h q hq).1 (h1.lamNeZero (h q hq).1) ((h q hq).2.2.2.1 a₀).1, ?_⟩
    by_contra hlt
    exact (powStrictBound_10 (valuationNeZero_2 (h q hq).1) (valuationLtOne_27 (h q hq).1)
      (not_le.1 hlt)).not_ge (le_trans h1 h2)
  have hK : (ofRealIdentity_2 δ multiplicityLeMul : ℤ) * (k₁ + 1) + 1 ≤ arithmeticSubmoduleMatrix_26 δ k₁ := by exact_mod_cast addBound_263 δ k₁ multiplicityLeMul
  have ha0 : (0 : ℤ) ≤ ofRealIdentity_2 δ multiplicityLeMul := Int.natCast_nonneg _
  have hak : (0 : ℤ) ≤ ofRealIdentity_2 δ multiplicityLeMul * k₁ := by positivity
  have depInProof_135 : ∀ q, (B q : ℤ) ≤ arithmeticSubmoduleMatrix_26 δ k₁ * B q := fun q =>
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by linarith)
  have hP0 := fun n => (_root_.map_ne_zero (algebraMap ℚ L)).2 (idealNeZero_4 (fun q hq => (hs q hq).ne_zero) n)
  refine ⟨θ, e', e, idealInProof_20 Ps fun _ => ofRealIdentity_2 δ multiplicityLeMul, idealInProof_20 Ps fun q => m q - ofRealIdentity_2 δ multiplicityLeMul * (k₁ + 1),
    ⟨?_, heightLeLog_2 hs fun q _ => ?_, heightLeLog_2 hs fun q hq => ?_⟩,
    ⟨hDL, hP0 _, hP0 _, hIsIntegralEqPolynomial_2, he0, hNeInProof⟩, fun q hq => ⟨fun T hF hT => ?_, ?_⟩⟩
  · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · exact ⟨(hDifferentiableAtEqDifferentiable i).trans_le (by exact_mod_cast hE i), logHeightLeNatDegree k₁ (hE i) (fun q => (hsep i q).trans (by
        have := Nat.le_mul_of_pos_left (arithmeticSubmoduleMatrix_46 δ (B q)) hδ
        rw [arithmeticSubmoduleMatrix_43]
        omega)) (logHeightInProof_14 i)⟩
    · exact ⟨(hed i).trans_le (by exact_mod_cast hE i), logHeightLeNatDegree k₁ (hE i) (fun q => by
        rw [arithmeticSubmoduleMatrix_43]
        omega) (formHeightInProof_11 i)⟩
    · exact ⟨hd, hh⟩
  · rw [abs_of_nonneg ha0]
    linarith [depInProof_135 q, Int.natCast_nonneg (B q)]
  · obtain ⟨-, h1, h2⟩ := hm q hq
    rw [abs_le]
    constructor <;> linarith [depInProof_135 q]
  · obtain ⟨hq', -, -, hb, hzzImpl, hy₀, hz₀, -⟩ := h q hq
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := hF
    have div : ∀ {x y : L}, algebraMap ℚ L 𝒞.D * x = y → x = y / (𝒞.D : L) := fun hxy => by
      rw [← hxy, ← eq_ratCast (algebraMap ℚ L), mul_div_cancel_left₀ _ hDL]
    have hAevalIdentity_67 : ∀ i σ, T.polynomialMvPolynomial i σ = aeval (S.ρ i σ) (θ i) := fun i σ => (f₄ i σ).1
    have hEpEqAeval : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => (f₄ i σ).2.1
    have ez : ∀ i σ, T.z i σ = v (𝒞.zzImpl i) (S.ρ i σ) := fun i σ => div (f₄ i σ).2.2
    have hAevalIdentity_95 : ∀ a, T.epImpl a = aeval (S.Θ a) e := fun a => (f₅ a).1
    have hDivIdentity : ∀ a, T.be a = v 𝒞.be (S.Θ a) := fun a => div (f₅ a).2.1
    have eyImpl : ∀ j a, T.y j a = v (𝒞.y j) (S.Θ a) := fun j a => div ((f₅ a).2.2 j)
    have evalIdentity_62 : (w q).valuation L T.vp = (w q).valuation L (q : L) ^ (ofRealIdentity_2 δ multiplicityLeMul : ℤ) :=
      f₂ ▸ valuationIdentity_97 hs _ hq' hq
    have eβ : (w q).valuation L T.β = (w q).valuation L (q : L) ^ (m q - ofRealIdentity_2 δ multiplicityLeMul * (k₁ + 1)) :=
      f₃ ▸ valuationIdentity_97 hs _ hq' hq
    refine valuationLeOne_25 T hq' hT (a := ofRealIdentity_2 δ multiplicityLeMul) (B := B q) (G := δ * arithmeticSubmoduleMatrix_46 δ (B q))
      (N := arithmeticSubmoduleMatrix_43 δ (B q)) (m := m q) ((S.injInProof a₀).CondSuccCondition (w q)) (fun i => (S.injInProof_3 i (S.s i a₀)).CondSuccCondition (w q))
      (fun i a ha => by rw [f₁]; exact S.injInProof_2 ha i) (by rw [arithmeticSubmoduleMatrix_43]; omega) (hm q hq).2.2
      (fun i σ => hAevalIdentity_67 i σ ▸ (hθ i q hq).1 σ) (fun i σ => hEpEqAeval i σ ▸ heImpl i q hq σ)
      (fun i σ => ez i σ ▸ ⟨fun hn => aevalInProof_22 _ hn _ _ (hz₀ i), hzzImpl i σ⟩) (fun i σ => ⟨fun hn => ?_, ?_⟩)
      (fun a => hAevalIdentity_95 a ▸ ⟨(he q hq a).1, (he q hq a).2.2⟩)
      (fun j a => eyImpl j a ▸ ⟨fun hn => aevalInProof_22 _ hn _ _ (hy₀ j), (hb a).2 j⟩)
      (fun a => hDivIdentity a ▸ ⟨fun hn => aevalInProof_22 _ hn _ _ (hm q hq).1, (hb a).1⟩) (valuationIff_3.2 evalIdentity_62.le) ?_ ?_
    · refine valuationConditionMemUniv hq' _ σ (hE i) hC₂ fun j hj => ?_
      rw [hAevalIdentity_67, hAevalIdentity_67]
      exact valuationConditionAeval _ hn hj _ (hθ i q hq).2.2
    · refine valuationConditionMemUniv hq' _ σ (hE i) (Nat.mul_le_mul_left δ (hsep i q)) fun j hj => ?_
      rw [hAevalIdentity_67, hAevalIdentity_67]
      exact (not_le.1 (mt valuationIff_3.2 ((hθ i q hq).2.1 σ j hj.symm))).le
    · rw [ValuationCondition_34, map_mul, map_pow, evalIdentity_62, eβ, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (valuationNeZero_2 hq')]
      exact valuationBound_66 hq' (by push_cast; omega)
    · simp only [hAevalIdentity_95]
      exact psum e q hq (he q hq)
  · rw [padicValRatIdentity hs _ hq]
    push_cast
    linarith [Int.sub_one_lt_floor (pMemIdeal (w q) q (v 𝒞.be (S.Θ a₀)))]
