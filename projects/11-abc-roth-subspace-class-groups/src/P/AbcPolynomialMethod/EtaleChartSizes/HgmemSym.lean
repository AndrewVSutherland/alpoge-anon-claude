import P.AbcPolynomialMethod.EtaleChartSizes.ArithmeticVariantsCondition2

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.ChartSizes
open Arithmetic MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm NumberFieldAbc.GrowthSteps NumberFieldAbc.FinalStage
open Fintype (card)

namespace ArithmeticVariantsCondition_2

private theorem boundedDegree {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : Bounded g P)
    (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem derivationEqAeval {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    mvPolynomialInProof_13 c x P = aeval (Sum.elim c x) P := by
  simp [mvPolynomialInProof_13, aeval_def, algebraMap_int_eq]

private theorem aevalIdentity_15 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P) = mvPolynomialInProof_13 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* ℚ) = mvPolynomialInProof_13 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [mvPolynomialInProof_13]
    · rintro (k | l) <;> simp [mvPolynomialInProof_13]
  exact RingHom.congr_fun h P

private theorem pderivEqAeval_2 {γ ι : Type} (c : γ → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c P) = JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (pderiv (Sum.inr l)
        P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst]
  | add p q hp hq =>
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : pderiv l (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (X i)) =
        JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (pderiv (Sum.inr l) (X i : MvPolynomial (γ ⊕ ι) ℤ)) := by
      rcases i with k | m
      · simp [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, pderiv_X]
      · by_cases h : m = l
        · subst h
          simp [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, pderiv_X]
        · simp [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst, pderiv_X, h]
    simp only [JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst] at hp hX ⊢
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX]

private theorem matrixNeZero_20 {σ γ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} (c : γ → ℚ)
    (e : Fin s ↪ σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (y : σ → ℚ)
    (h : AevalPderivCondition (Finset.univ.map e) (fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (R i)) y) :
    (Matrix.of fun i j => if i ∈ Finset.univ.map e then (if i = j then (1 : ℚ) else 0)
      else mvPolynomialInProof_13 c y (pderiv (.inr j) (R i))).det ≠ 0 := by
  intro h0
  obtain ⟨v, hvImpl, hZInProof⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hvImpl
  apply h.2 v
  · intro l hl
    have hl' : ∃ a, e a = l := by simpa using hl
    have := congrFun hZInProof l
    simpa [Matrix.mulVec, dotProduct, hl'] using this
  · intro i hi
    have := congrFun hZInProof i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [pderivEqAeval_2, aevalIdentity_15, mul_comm]

private theorem matrixNeZero_15 {σ ι : Type} [Fintype σ] [DecidableEq σ] {s s' r' : ℕ} (ε : Fin s → σ)
    (x : σ ⊕ ι → ℚ) (hx : ∀ l, x l ≠ 0) (V : Matrix σ (σ ⊕ ι) ℚ) (A : Matrix (Fin s') (σ ⊕ ι) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ ι) ℚ) (span : σ → Fin s' ⊕ Fin r')
    (h : (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i))
        (span j)).det ≠ 0) :
    (Matrix.of fun i j => Sum.elim ((arithmeticRelativeForm ε x V A ν).A (.inl i))
      ((arithmeticRelativeForm ε x V A ν).ν (.inl i)) (span j)).det ≠ 0 := by
  have hM : (Matrix.of fun i j => Sum.elim ((arithmeticRelativeForm ε x V A ν).A (.inl i))
      ((arithmeticRelativeForm ε x V A ν).ν (.inl i)) (span j)) = Matrix.of fun i j => (x (.inl i))⁻¹ *
        Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j) := by
    ext i j
    simp only [Matrix.of_apply]
    rcases span j with a | b <;> simp [arithmeticRelativeForm, div_eq_inv_mul]
  have hd := Matrix.det_mul_column (fun i => (x (.inl i))⁻¹)
    (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j))
  simp only [Matrix.of_apply] at hd
  rw [hM, hd]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)) h

private theorem matrixConditionEq {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : PrimeSubfieldCondition ι s s' r' S)
    (k : ArithmeticHyperbolicCarrier ι s s' r') : evalEqUniv (z.map f) k = f (evalEqUniv z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem zIdentity_20 {ι S : Type} {s s' r' : ℕ} (f : S → S) (z : PrimeSubfieldCondition ι s s' r' S)
    (hf : ∀ k, f (evalEqUniv z k) = evalEqUniv z k) : z.map f = z := by
  cases z
  simp only [PrimeSubfieldCondition.map, PrimeSubfieldCondition.mk.injEq]
  exact ⟨funext fun l => hf (.inl l), funext fun l => funext fun a => hf (.inr (.inl (l, a))),
    funext fun l => funext fun a => hf (.inr (.inr (.inl (l, a)))),
    funext fun l => funext fun a => hf (.inr (.inr (.inr (l, a))))⟩

section EtaleCoordinates
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : EtaleCoordinates σ s s' r)

omit [Fintype σ] [DecidableEq σ] in
private theorem polyIdentity (i : ℕ) : κ.polyInProof_2 i = 0 ∨ κ.polyInProof_2 i = 1 := by
  unfold EtaleCoordinates.polyInProof_2
  split_ifs <;> simp

omit [Fintype σ] in
private theorem evalIdentityNeZero_5 {W : ℕ} (z : PrimeSubfieldCondition (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.RegularImpl z W) (i : LeadCarrier (σ ⊕ Fin r) r' r) : (κ.evalIdentity_2 z i).2.1 ≠ 0 := by
  obtain ⟨-, hb, hp⟩ := hκ
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
    simp [EtaleCoordinates.evalIdentity_2, hx, hb.ne_zero, (hp _).ne_zero]
  split_ifs <;> simp [(hp _).ne_zero]

private theorem prodNeZero_2 {D W l' : ℕ} (z : PrimeSubfieldCondition (σ ⊕ Fin r) s s' r' ℚ) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.RegularImpl z W) : (κ.mvPolynomialInProof_4 z D W l').1 ≠ 0 ∧ (κ.mvPolynomialInProof_4 z D W l').2.1 ≠ 0 := by
  obtain ⟨-, -, hp⟩ := hκ
  simp [EtaleCoordinates.mvPolynomialInProof_4, Finset.prod_ne_zero_iff, hx, (hp _).ne_zero]

omit [Fintype σ] in
private theorem evalIdentityLeAdd {W : ℕ} {S : Type} [CommRing S] (z : PrimeSubfieldCondition (σ ⊕ Fin r) s s' r' S)
    (hL : κ.ShiftCondition W) (i : LeadCarrier (σ ⊕ Fin r) r' r) :
    (κ.evalIdentity_2 z i).2.2.1.natAbs + (κ.evalIdentity_2 z i).2.2.2.natAbs ≤ W + 2 := by
  have he := hL.1
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
      simp only [EtaleCoordinates.evalIdentity_2, EtaleCoordinates.polyInProof_2] <;>
    (try have := he l) <;> (try split_ifs) <;> (try simp) <;> omega

private theorem mvPolynomialLeCard_3 {D W l' : ℕ} {S : Type} [CommRing S] (z : PrimeSubfieldCondition (σ ⊕ Fin r) s s' r' S)
    (hL : κ.ShiftCondition W) (hD : D ≤ W) :
    (κ.mvPolynomialInProof_4 z D W l').2.2.1.natAbs + (κ.mvPolynomialInProof_4 z D W l').2.2.2.natAbs ≤
        4 * (W + 1) * (D + l' + (card σ + r) + 2) := by
  have hS : ∑ l, (κ.e l).natAbs ≤ (card σ + r) * W := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun l => (κ.e l).natAbs) W fun l _ => hL.1 l
    simpa [Fintype.card_sum] using this
  have valuationWithZero_4 : κ.valuationEqOne_2 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
    unfold EtaleCoordinates.valuationEqOne_2
    generalize κ.kind = k
    fin_cases k <;> simp; omega
  have hDW : (card σ + r) * D ≤ (card σ + r) * W := Nat.mul_le_mul_left _ hD
  have h1 : (κ.mvPolynomialInProof_4 z D W l').2.2.1.natAbs ≤ l' + κ.valuationEqOne_2 D W := by
    simp only [EtaleCoordinates.mvPolynomialInProof_4]
    rcases polyIdentity κ (s + r) with h | h <;> rcases polyIdentity κ s with h' | h' <;>
        simp [h, h'] <;> omega
  have h2 : (κ.mvPolynomialInProof_4 z D W l').2.2.2.natAbs = (card σ + r) * (D + 1) := by
    simp only [EtaleCoordinates.mvPolynomialInProof_4, Int.natAbs_neg, Int.natAbs_natCast, Fintype.card_sum, Fintype.card_fin]
  rw [h2]
  nlinarith
end EtaleCoordinates

private theorem cardBound_99 {σ : Type} [Fintype σ] {r r' : ℕ} (hr' : r' ≤ card σ) :
    card (LeadCarrier (σ ⊕ Fin r) r' r) ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [LeadCarrier, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith

private theorem addLePow_5 {K K' g : ℕ} {h S Λ Y : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hY : 0 ≤ Y)
    (hS : S ≤ g * Λ)
    (hK : K * (g + 1) ≤ K') : (K : ℝ) * (h + S + Y) ≤ K' * (h + Λ + Y) := by
  have hK' : (K : ℝ) * (g + 1) ≤ K' := by exact_mod_cast hK
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : h + S + Y ≤ (g + 1) * (h + Λ + Y) := by nlinarith
  calc (K : ℝ) * (h + S + Y) ≤ K * ((g + 1) * (h + Λ + Y)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
    _ = K * (g + 1) * (h + Λ + Y) := by ring
    _ ≤ K' * (h + Λ + Y) := mul_le_mul_of_nonneg_right hK' (by linarith)

private theorem rankLePow (hF : MonotoneConditionCondition) {a : ℕ} {G G' : ℕ → ℕ}
    (hS : NumberFieldAbc.GrowthSteps.MatrixTranslateIsSymmPhaseCases a G G') {g g₀ : ℕ}
    (h₀ : g₀ ≤ arithmeticInProof a g) : g₀ ≤ G' g ∧ G g₀ ≤ G' g ∧ G g₀ * (g + 1) ≤ G' g := by
  obtain ⟨hcastInProof, h9Impl⟩ := hS
  obtain ⟨-, -, hPowEqMatrix⟩ := hF a
  obtain ⟨hmono, -, hsum, -⟩ := hPowEqMatrix G hcastInProof
  have h1 : g₀ ≤ G^[1] g := h₀.trans (hcastInProof.2 g)
  have h2 : G g₀ ≤ G^[2] g := (hsum 1 g g₀ g₀ h1 h1).2
  have hg : g ≤ G^[2] g := hmono 0 2 g g (by norm_num) le_rfl
  have h3 := (hsum 2 g (G g₀) g h2 hg).1
  have hto : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi => (hmono i 9 g g hi le_rfl).trans (h9Impl g)
  refine ⟨h1.trans (hto 1 (by norm_num)), h2.trans (hto 2 (by norm_num)), ?_⟩
  refine le_trans ?_ (h3.trans (hto 3 (by norm_num)))
  nlinarith

private theorem isAdmissibleInProof_4 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ
    s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : IsAdmissibleImpl g 𝓜 I) (hg : g ≤ g') : IsAdmissibleImpl g' 𝓜 I := by
  obtain ⟨h1, h2, hc, hdl, hW, hOneIdentity_13, hP⟩ := h
  exact ⟨h1, h2, hc.trans hg, boundedDegree hdl hg,
    ⟨hW.1.trans hg, fun k => boundedDegree (hW.2 k) hg⟩, fun f => ⟨(hOneIdentity_13 f).1.trans hg, fun k =>
        boundedDegree ((hOneIdentity_13 f).2 k) hg⟩, fun β => boundedDegree (hP β) hg⟩

private theorem arithmeticOne {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ}
    {t : σ → F}
    (h : MvPolynomialTotalDegreeCondition_4 e r t) (he : e ≤ e') (hr : r ≤ r') : MvPolynomialTotalDegreeCondition_4 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem natAbsBound_8 (p q : Bool × Bool) (a c : ℤ) (j : Bool × Bool) :
    ((Pi.single p a + Pi.single q c : Bool × Bool → ℤ) j).natAbs ≤ a.natAbs + c.natAbs := by
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> (try simp); omega

private theorem addBound_183 (W D l' N : ℕ) : W + 2 ≤ 4 * (W + 1) * (D + l' + N + 2) := by
  nlinarith

end ArithmeticVariantsCondition_2

open ArithmeticVariantsCondition_2 in
theorem hrHl : ArithmeticVariantsCondition_2 := by
  intro hC hIntermediateFieldIdentity hSB locInProof_62 hFLeM_2 branchInProof_26 hB hF a G G' stepsInProof hM σ γ' _ _ _ s r r' δ g D W l' 𝓛 ε c' x V A ν Λ
      h0 hsr hr'
    hl' hD hW hsize hγ' hc' hdegImpl isIntegralInProof_181 hN hν
  classical
  have hσ : card σ = s := by simpa using (Fintype.card_congr ε).symm
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hb1, hb2, coeffInProof_53, realInProof_35, hBernoulliEqBernoulli'EqZeroOfOdd, hVAddEqB⟩ :=
      branchInProof_26 a g (card σ + r) 𝓛.s W D l' (by omega) (by omega) hW hD hl'
  set g₀ := arithmeticVariants_6 a g
  obtain ⟨hg₀, hLeRflIdentity_5, hHgmem_4⟩ := rankLePow hF stepsInProof hVAddEqB
  have hΛ : 0 ≤ Λ := by
    obtain ⟨m₀, m₁, hm₀, hm₁, differentiableOnEqExp, -⟩ := hN.2.2
    refine le_trans (Real.log_nonneg ?_) differentiableOnEqExp
    have h₀ : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
    have h₁ : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁
    have h₂ : (1 : ℝ) ≤ (m₀ : ℝ) * m₁ := one_le_mul_of_one_le_of_one_le h₀ h₁
    exact_mod_cast h₂
  have hFinrankIdentity : ∀ y : ℚ, 0 ≤ AbcStatement.ht y := fun y =>
    div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
  have carrierInProof_15 : 0 ≤ 𝓛.heightImpl := by
    unfold IsAlgClosedCharZeroCondition_2.heightImpl
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hFinrankIdentity (𝓛.c k)
    linarith
  have hsum : 1 + ∑ k, AbcStatement.ht (Sum.elim 𝓛.c c' k) = 𝓛.heightImpl + ∑ k, AbcStatement.ht (c' k) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, IsAlgClosedCharZeroCondition_2.heightImpl]
    ring
  have hAbcStatementIdentity : ∑ k, AbcStatement.ht (c' k) ≤ g * Λ :=
    calc ∑ k, AbcStatement.ht (c' k) ≤ (Finset.univ : Finset γ').card • Λ :=
          Finset.sum_le_card_nsmul _ _ _ fun k _ => hc' k
      _ = card γ' * Λ := by rw [Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ') hΛ
  obtain ⟨span, hspanImpl⟩ := hSB σ 𝓛.s r' (fun a i => A a (.inl i))
      (fun b i => ν b (.inl i)) fun w => by
    obtain ⟨y, y', h⟩ := hN.2.1 w
    exact ⟨y, y', funext h⟩
  obtain ⟨hFinitePlaceIdentity_5, hCardEqCardFilterLe, hHgmem_3⟩ :=
    hIntermediateFieldIdentity hB σ γ' s r r' g D W l' 𝓛 ε c' x V A ν span hsize isIntegralInProof_181 (by omega) hν
  set P := aevalMatrixDependent 𝓛 ε W D l' x V A ν span
  let hEvalDistinctEqPull : Fintype P := hFinitePlaceIdentity_5.fintype
  have hCardIdentity_6 : card P ≤ arithmeticVariants_5 (card σ + r) 𝓛.s W := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact hCardEqCardFilterLe
  have hq : ∀ f : P, ∃ n d : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ,
      Bounded (arithmeticVariants_4 (card σ + r) g W D l') n ∧ Bounded (arithmeticVariants_4 (card σ + r) g W D l') d ∧
        mvPolynomialInProof_13 (Sum.elim 𝓛.c c') x d ≠ 0 ∧
          mvPolynomialInProof_13 (Sum.elim 𝓛.c c') x d * f = mvPolynomialInProof_13 (Sum.elim 𝓛.c c') x n := by
    intro f
    obtain ⟨n, d, hn, hd, hd0Impl, hnd⟩ := hHgmem_3 f.1 f.2
    exact ⟨n, d, hn, hd, by rwa [derivationEqAeval], by
        rw [derivationEqAeval, derivationEqAeval]; exact hnd⟩
  choose num den hnum hden hden0Impl hnd using hq
  have hNumNeRatFunc : ∀ f : P, mvPolynomialInProof_13 (Sum.elim 𝓛.c c') x (num f) ≠ 0 := fun f => by
    rw [← hnd f]
    exact mul_ne_zero (hden0Impl f) f.2.1
  have hCombIdentity := hC σ γ' r g 𝓛 c' x V A hsize isIntegralInProof_181
  have hMLeP := hM g₀ 𝓛.s ℚ (𝓛.γ ⊕ γ') (σ ⊕ Fin r) P (Sum.elim 𝓛.c c')
      (𝓛.e.trans Function.Embedding.inl)
    (mvPolynomialInProof_104 𝓛 γ') num den x h0 (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by have := hsize.1; simp only [Fintype.card_sum]; omega)
        (fun i => boundedDegree (hCombIdentity.1 i) (by omega))
    hCombIdentity.2 isIntegralInProof_181.ne_zero (fun f => ⟨boundedDegree (hnum f) hb2, boundedDegree (hden f) hb2, hNumNeRatFunc f,
        hden0Impl f⟩)
  rcases hMLeP with hrel | ⟨hSym_4, Φ, rootChainTop, hSubalgebraEqDen, 𝓜, countableMvPolynomial, hMMembership_2, ϑ, v, co, sym, hAddBound_21, hVal, hEvalGtElim, hcoImpl, hSym_5, hallImpl⟩
  · left
    refine arithmeticOne hrel hLeRflIdentity_5 ?_
    rw [hsum]
    simpa only [add_zero] using addLePow_5 (K := G g₀) (K' := G' g)
        (Y := 0) carrierInProof_15 hΛ le_rfl hAbcStatementIdentity hHgmem_4
  right
  have hsatImpl : AevalCondition_3 (ExplicitBounds.MvPolynomialPolynomialRootClsData.evalEqZero_4 countableMvPolynomial) countableMvPolynomial :=
      fun p hp => RingHom.mem_ker.1 hp
  obtain ⟨-, hquot, -⟩ := hallImpl ℚ countableMvPolynomial _ ϑ v hsatImpl hEvalGtElim
  have hvImpl : ∀ f : P, v (sym f) = f := by
    intro f
    have h := (hquot f).2
    rw [hAddBound_21.1, hcoImpl] at h
    apply mul_left_cancel₀ (hden0Impl f)
    rw [mul_comm, h, hnd f]
  let z := arithmeticRelativeForm ε x V A ν
  have hx : ∀ l, z.x l ≠ 0 := isIntegralInProof_181.ne_zero
  let matrixInProof_57 : ℚ → Option Φ := fun y => if h : y ∈ P then some (sym ⟨y, h⟩) else none
  have submoduleZMod_127 : ∀ k, (matrixInProof_57 (evalEqUniv z k)).elim 0 v = evalEqUniv z k := by
    intro k
    by_cases hk : evalEqUniv z k ∈ P
    · simp only [matrixInProof_57, dite_eq_left hk, Option.elim_some]
      exact hvImpl ⟨_, hk⟩
    · simp only [matrixInProof_57, dite_eq_right hk, Option.elim_none]
      by_contra hNeInProof
      exact hk ⟨Ne.symm hNeInProof, Or.inl ⟨k, rfl⟩⟩
  have hmem : ∀ κ : EtaleCoordinates σ s 𝓛.s r, κ.RegularImpl z W → ∀ y : ℚ, y ≠ 0 →
      (y = κ.algebraMapIdentity z ∨ (∃ i, y = κ.mvPolynomialInProof_31 z i) ∨ y = (κ.mvPolynomialInProof_4 z D W l').1 / (κ.mvPolynomialInProof_4 z D W l').2.1 ∨
        ∃ i, y = (κ.evalIdentity_2 z i).1 / (κ.evalIdentity_2 z i).2.1) → y ∈ P :=
    fun κ hκ y hy h => ⟨hy, Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, hκ, h⟩)))⟩
  have hEtaleCoordinatesIdentity : {κ : EtaleCoordinates σ s 𝓛.s r | κ.RegularImpl z W}.Finite :=
    (locInProof_62 σ s 𝓛.s r W).1.subset fun κ hκ => hκ.1
  let ψ := ↥{κ : EtaleCoordinates σ s 𝓛.s r | κ.RegularImpl z W}
  let hIsIntegralEqSubtype : Fintype ψ := hEtaleCoordinatesIdentity.fintype
  have hgmem : ∀ κ : ψ, (κ.1.mvPolynomialInProof_4 z D W l').1 / (κ.1.mvPolynomialInProof_4 z D W l').2.1 ∈ P := fun κ =>
    hmem κ.1 κ.2 _ (div_ne_zero (prodNeZero_2 (D := D) (l' := l') κ.1 z hx κ.2).1
      (prodNeZero_2 (D := D) (l' := l') κ.1 z hx κ.2).2) (Or.inr (Or.inr (Or.inl rfl)))
  have hSubmoduleIdentity_11 : ∀ (κ : ψ) i, (κ.1.evalIdentity_2 z i).1 ≠ 0 → (κ.1.evalIdentity_2 z i).1 / (κ.1.evalIdentity_2 z i).2.1 ∈ P :=
    fun κ i h => hmem κ.1 κ.2 _ (div_ne_zero h (evalIdentityNeZero_5 κ.1 z hx κ.2 i))
        (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  let 𝒞 : WittVectorData Φ (Bool × Bool) ψ (LeadCarrier (σ ⊕ Fin r) r' r) :=
    ⟨fun κ => (sym ⟨_, hgmem κ⟩, Pi.single (false, κ.1.real) (κ.1.mvPolynomialInProof_4 z D W l').2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.mvPolynomialInProof_4 z D W l').2.2.2),
      fun κ i => if h : (κ.1.evalIdentity_2 z i).1 = 0 then none else
        some (sym ⟨_, hSubmoduleIdentity_11 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.evalIdentity_2 z i).2.2.1 +
          Pi.single (true, κ.1.real) (κ.1.evalIdentity_2 z i).2.2.2)⟩
  let 𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ := ⟨ε, z.map matrixInProof_57, span, fun κ => κ.1, 𝒞⟩
  have hz : ∀ (κ : ψ) i, (κ.1.evalIdentity_2 z i).1 = 0 → 𝒩.classes.z κ i = none :=
      fun κ i h => dite_eq_left h
  have hz' : ∀ (κ : ψ) i (h : (κ.1.evalIdentity_2 z i).1 ≠ 0), 𝒩.classes.z κ i =
      some (sym ⟨_, hSubmoduleIdentity_11 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.evalIdentity_2 z i).2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.evalIdentity_2 z i).2.2.2) := fun κ i h => dite_eq_right h
  have hCardEqStep : 𝒩.name.map (fun o => o.elim 0 v) = arithmeticRelativeForm ε x V A ν :=
    zIdentity_20 (fun y => (matrixInProof_57 y).elim 0 v) z submoduleZMod_127
  have hElimIdentity_2 : MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν v (Sum.elim co sym) :=
    { size := hsize
      degree := hdegImpl
      point := isIntegralInProof_181
      normal := hN.1
      names := hCardEqStep
      named := by
        intro k φ hk
        have hk' : matrixInProof_57 (evalEqUniv z k) = some φ := (matrixConditionEq matrixInProof_57 z k).symm.trans hk
        by_cases h : evalEqUniv z k ∈ P
        · rw [show matrixInProof_57 (evalEqUniv z k) = some (sym ⟨_, h⟩) from dite_eq_left h] at hk'
          obtain rfl := Option.some.inj hk'
          exact ⟨.inr _, rfl⟩
        · rw [show matrixInProof_57 (evalEqUniv z k) = none from dite_eq_right h] at hk'
          cases hk'
      jacobian := ⟨.inr ⟨_, isIntegralInProof_181.hAevalNeZero, Or.inr (Or.inl rfl)⟩, hvImpl _⟩
      etale := ⟨.inr ⟨_, matrixNeZero_20 𝓛.c 𝓛.e 𝓛.R _ isIntegralInProof_181.etale, Or.inr (Or.inr (Or.inl rfl))⟩, hvImpl _⟩
      span := ⟨.inr ⟨_, matrixNeZero_15 ε x isIntegralInProof_181.ne_zero V A ν span hspanImpl,
        Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, hvImpl _⟩
      chartShiftCondition := fun κ => κ.2.1
      matrixGt := fun κ => ⟨⟨.inr ⟨_, hmem κ.1 κ.2 _ κ.2.2.1.ne_zero (Or.inl rfl)⟩, hvImpl _⟩,
        fun i => ⟨.inr ⟨_, hmem κ.1 κ.2 _ (κ.2.2.2 i).ne_zero (Or.inr (Or.inl ⟨i, rfl⟩))⟩, hvImpl _⟩⟩
      classes := by
        intro κ
        refine ⟨⟨.inr _, rfl⟩, fun i μ hμ => ?_⟩
        by_cases h : (κ.1.evalIdentity_2 z i).1 = 0
        · rw [hz κ i h] at hμ
          cases hμ
        · rw [hz' κ i h] at hμ
          obtain rfl := Option.some.inj hμ
          exact ⟨.inr _, rfl⟩
      addSubgroupInProof_4 := by
        intro κ
        have hg := prodNeZero_2 (D := D) (l' := l') κ.1 z hx κ.2
        refine ⟨⟨?_, rfl⟩, fun i => ?_⟩
        · change (κ.1.mvPolynomialInProof_4 z D W l').2.1 * v (sym ⟨_, hgmem κ⟩) = (κ.1.mvPolynomialInProof_4 z D W l').1
          rw [hvImpl]
          exact mul_div_cancel₀ _ hg.2
        · by_cases h : (κ.1.evalIdentity_2 z i).1 = 0
          · rw [hz κ i h]
            exact h
          · rw [hz' κ i h]
            refine ⟨?_, rfl⟩
            change (κ.1.evalIdentity_2 z i).2.1 * v (sym ⟨_, hSubmoduleIdentity_11 κ i h⟩) = (κ.1.evalIdentity_2 z i).1
            rw [hvImpl]
            exact mul_div_cancel₀ _ (evalIdentityNeZero_5 κ.1 z hx κ.2 i) }
  refine ⟨hSym_4, Φ, ψ, rootChainTop, hSubalgebraEqDen, hIsIntegralEqSubtype, 𝓜, ExplicitBounds.MvPolynomialPolynomialRootClsData.evalEqZero_4 countableMvPolynomial, countableMvPolynomial, hMMembership_2 ∘ Sum.inl, 𝒩, ϑ, v,
      isAdmissibleInProof_4 hVal hLeRflIdentity_5,
    ?_, hsatImpl, ?_, ?_, hEvalGtElim, ?_, hCardEqStep, fun κ hκ => ⟨⟨κ, hκ⟩, rfl⟩⟩
  ·
    refine ⟨?_, fun κ j => ⟨?_, fun i μ hμ => ?_⟩⟩
    · have hψ : card ψ ≤ arithmeticVariants_3 (card σ + r) 𝓛.s W := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        exact (Set.ncard_le_ncard (fun κ hκ => hκ.1) (locInProof_62 σ s 𝓛.s r W).1).trans (locInProof_62 σ s 𝓛.s r W).2
      have hE := cardBound_99 (σ := σ) (r := r) (r' := r') (by omega)
      simp only [Fintype.card_prod, Fintype.card_bool]
      linarith only [hψ, hE, realInProof_35, hg₀]
    · exact (natAbsBound_8 _ _ _ _ j).trans ((mvPolynomialLeCard_3 κ.1 z κ.2.1 hD).trans (hBernoulliEqBernoulli'EqZeroOfOdd.trans hg₀))
    · by_cases h : (κ.1.evalIdentity_2 z i).1 = 0
      · rw [hz κ i h] at hμ
        cases hμ
      · rw [hz' κ i h] at hμ
        obtain rfl := Option.some.inj hμ
        exact (natAbsBound_8 _ _ _ _ j).trans ((evalIdentityLeAdd κ.1 z κ.2.1 i).trans
          ((addBound_183 W D l' (card σ + r)).trans (hBernoulliEqBernoulli'EqZeroOfOdd.trans hg₀)))
  ·
    intro k
    refine (hAddBound_21.2.2 k).trans ?_
    rw [hsum]
    simpa only [add_zero] using addLePow_5 (K := G g₀) (K' := G' g)
        (Y := 0) carrierInProof_15 hΛ le_rfl hAbcStatementIdentity hHgmem_4
  ·
    intro S _ c'' T Θ v' hAevalConditionIdentity hpt'
    obtain ⟨hT, hq', cardInProof_136⟩ := hallImpl S c'' T Θ v' hAevalConditionIdentity hpt'
    have hbound : 2 * (arithmeticVariants (card σ + r) g W D l' + 1) *
        (card P * arithmeticVariants_4 (card σ + r) g W D l' + 1) ≤ g₀ :=
      le_trans (by gcongr) coeffInProof_53
    exact hFLeM_2 σ γ' hSym_4 Φ ψ P s r r' δ g (arithmeticVariants_4 (card σ + r) g W D l') W D l' 𝓛 𝒩 𝓜
        (ExplicitBounds.MvPolynomialPolynomialRootClsData.evalEqZero_4 countableMvPolynomial) c' hMMembership_2 x V A ν
      v num den co sym hVal.1 hcoImpl hElimIdentity_2 (fun f =>
          ⟨hnum f, hden f, hden0Impl f, by rw [hvImpl]; exact hnd f⟩)
      S c'' T Θ v' hAevalConditionIdentity hpt' (fun i => congrFun hT i) hq'
          (fun h hh h0 => cardInProof_136 h (boundedDegree hh hbound) h0)
  ·
    intro f
    refine (hSym_5 f).trans ?_
    rw [hsum]
    exact addLePow_5 carrierInProof_15 hΛ (Finset.sum_nonneg fun l _ => hFinrankIdentity (x l)) hAbcStatementIdentity hHgmem_4
end ExplicitBounds.NumberFieldAbc.ChartSizes
