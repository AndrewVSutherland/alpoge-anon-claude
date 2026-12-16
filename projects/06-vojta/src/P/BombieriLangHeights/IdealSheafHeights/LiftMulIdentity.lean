module
public import P.BombieriLangHeights.ExplicitTowerBounds.DerivIdealSheafIteratePowLe
public import P.BombieriLangHeights.IdealSheafHeights.IsIntegralDet
public import P.BombieriLangHeights.IdealSheafHeights.IntermediateFieldGen
public import P.BombieriLangHeights.IdealSheafHeights.DualHcard

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Arithmetic.DivisorialModels
open Arithmetic.ExplicitHeights.LiftLangCondition Arithmetic.CompleteVarieties.IdealSheafHeights.LiftLiftConditionCondition

namespace ArithmeticCondition_261

theorem boundedDegree_120 {σ : Type} {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ}
    (hm : p = monomial m 1) {g : ℕ} (hg : p.totalDegree ≤ g) : Bounded g p := by
  classical
  refine ⟨hg, ?_⟩
  rw [hm, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem boundedDegreeMvPolynomial {σ : Type} (i : σ) {g : ℕ} (hg : 1 ≤ g) : Bounded g (X i : MvPolynomial σ ℤ) :=
  boundedDegree_120 (p := X i) rfl (by rw [totalDegree_X]; exact hg)

theorem boundedDegreeMvPolynomial_2 {σ : Type} {g : ℕ} : Bounded g (1 : MvPolynomial σ ℤ) :=
  boundedDegree_120 (p := 1) (m := 0) (by rw [← C_1, C_apply]) (by rw [totalDegree_one]; exact Nat.zero_le _)

theorem boundedDegreeMemMvPolynomial {ι σ : Type} (s : Finset ι) (f : ι → σ) (e : ℕ) {g : ℕ}
    (hg : s.card * e ≤ g) : Bounded g (∏ c ∈ s, (X (f c) : MvPolynomial σ ℤ) ^ e) := by
  refine boundedDegree_120 (m := ∑ c ∈ s, Finsupp.single (f c) e) ?_ ?_
  · rw [monomial_sum_one]
    exact Finset.prod_congr rfl fun c _ => X_pow_eq_monomial
  · refine (totalDegree_finset_prod _ _).trans ?_
    simp only [totalDegree_X_pow, Finset.sum_const, smul_eq_mul]
    exact hg

section
variable {M : Type} [Field M] [CharZero M] {n : ℕ}

theorem matrixDetEqProd_3 (d : Fin n → Derivation ℚ M M) (w : Fin n → M) :
    DerivationCharZeroTheory.matrixDet d w = arithmeticEqMvPolynomial d w * ∏ i, (w i)⁻¹ := by
  have h : (Matrix.of fun i j => d j (w i) / w i) =
      Matrix.diagonal (fun i => (w i)⁻¹) * Matrix.of fun i j => d j (w i) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul, div_eq_inv_mul]
  simp only [DerivationCharZeroTheory.matrixDet, arithmeticEqMvPolynomial]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  ring

theorem matrixDetIdentity_15 (c : Fin n → M) (d : Fin n → Derivation ℚ M M) (w : Fin n → M) :
    DerivationCharZeroTheory.matrixDet (fun j => c j • d j) w = (∏ j, c j) * DerivationCharZeroTheory.matrixDet d w := by
  have h : (Matrix.of fun i j => (c j • d j) (w i) / w i) =
      (Matrix.of fun i j => d j (w i) / w i) * Matrix.diagonal c := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Derivation.smul_apply, smul_eq_mul]
    ring
  simp only [DerivationCharZeroTheory.matrixDet]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  ring

theorem matrixDetIdentity_14 (d D' : Fin n → Derivation ℚ M M) (ξ : Fin n → M) (hξ : ∀ j, ξ j ≠ 0)
    (chain : ∀ u', arithmeticEqMvPolynomial d u' = arithmeticEqMvPolynomial D' u' * arithmeticEqMvPolynomial d ξ) (w : Fin n → M) :
    DerivationCharZeroTheory.matrixDet d w =
      DerivationCharZeroTheory.matrixDet (fun j => ξ j • D' j) w * DerivationCharZeroTheory.matrixDet d ξ := by
  rw [matrixDetIdentity_15, matrixDetEqProd_3, matrixDetEqProd_3, matrixDetEqProd_3,
    chain w]
  have h : (∏ j, ξ j) * ∏ j, (ξ j)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hξ j)
  linear_combination (-(arithmeticEqMvPolynomial D' w * arithmeticEqMvPolynomial d ξ * ∏ i, (w i)⁻¹)) * h

end

theorem matrixDetEqAlgebraMap {P : Pair} {L : Type} [Field L] [CharZero L] [Algebra P.K L]
    (D : Fin P.n → Derivation ℚ L L)
    (hD : ∀ j a, D j (algebraMap P.K L a) = algebraMap P.K L (P.aevalEqPolynomial j a)) (u : Fin P.n → P.K) :
    DerivationCharZeroTheory.matrixDet D (fun i => algebraMap P.K L (u i)) = algebraMap P.K L (P.matrixDet u) := by
  simp only [DerivationCharZeroTheory.matrixDet, Pair.matrixDet]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hD, map_div₀]

theorem aevalIdentity_43 {σ K L : Type} [Field K] [Field L] (φ : K →+* L) (x : σ → K)
    (q : MvPolynomial σ ℤ) : aeval (φ ∘ x) q = φ (aeval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem powIdentity_722 {L : Type} [Field L] (x l j : L) (e : ℕ) (hx : x ≠ 0) (hj : j ≠ 0) :
    x * (l * j) ^ e * (x * j ^ e)⁻¹ = l ^ e := by
  calc x * (l * j) ^ e * (x * j ^ e)⁻¹ = l ^ e * (x * x⁻¹) * (j ^ e * (j ^ e)⁻¹) := by ring
    _ = l ^ e := by rw [mul_inv_cancel₀ hx, mul_inv_cancel₀ (pow_ne_zero e hj), mul_one, mul_one]

theorem powIdentity_245 {L : Type} [Field L] (x x' l j : L) (e : ℕ) (hx' : x' ≠ 0) (hl : l ^ e ≠ 0) :
    (x * j ^ e)⁻¹ = x' / x * l ^ e * (x' * (l * j) ^ e)⁻¹ := by
  calc (x * j ^ e)⁻¹ = (x * j ^ e)⁻¹ * (x' * x'⁻¹) * (l ^ e * (l ^ e)⁻¹) := by
        rw [mul_inv_cancel₀ hx', mul_inv_cancel₀ hl, mul_one, mul_one]
    _ = x' / x * l ^ e * (x' * (l * j) ^ e)⁻¹ := by ring

theorem powIdentity_968 {L : Type} [Field L] (x m j : L) (e : ℕ) (hj : j ≠ 0) :
    (x * m ^ e)⁻¹ = (x * j ^ e)⁻¹ * (j / m) ^ e := by
  calc (x * m ^ e)⁻¹ = (x * m ^ e)⁻¹ * (j ^ e * (j ^ e)⁻¹) := by
        rw [mul_inv_cancel₀ (pow_ne_zero e hj), mul_one]
    _ = (x * j ^ e)⁻¹ * (j / m) ^ e := by ring

theorem algOfSize_15 {a : ℕ} {G : ℕ → ℕ} (hG : lamInProof a G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hT : IsTranscendenceBasisCondition a P T) {g e : ℕ} (he : e ≤ g) {x : P.K}
    (hx : AlgOfSize g (P.x ∘ T) x) :
    AlgOfSize (G (G g)) (P.x ∘ T) (x * (∏ c, (P.x (T c))⁻¹) ^ e) := by
  classical
  let E₀ : FieldCharZeroCharZeroQuotData := ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have hτ : ∀ c, AlgOfSize (G g) (P.x ∘ T) (P.x (T c)) := fun c =>
    ((hG.algOfSizeNatAbs E₀) g x x hx hx).2.2.2.2.1 c
  let w : Option (Fin P.n) → P.K := fun o => o.elim x (P.x ∘ T)
  have hw : ∀ l, AlgOfSize (G g) (P.x ∘ T) (w l) := by
    rintro (_ | c)
    · exact algOfSize (hG.bLePow 1 g) hx
    · exact hτ c
  have hn := hT.2.1
  have hcard : Fintype.card (Option (Fin P.n)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)
  have hdegImpl : (Finset.univ : Finset (Fin P.n)).card * e ≤ G g := by
    rw [Finset.card_univ, Fintype.card_fin]
    calc P.n * e ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (a + g + 2) ^ 4 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G g := hG.matrixEqFinitePlace g
  have h1 : 1 ≤ G g := le_trans (by omega) (hG.add_memInProof g)
  have hq : (∏ c, P.x (T c)) ^ e ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => P.x_ne _)
  refine (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot (G g) (Option (Fin P.n)) w _ hcard hw
    ⟨X none, ∏ c, X (some c) ^ e, boundedDegreeMvPolynomial none h1, boundedDegreeMemMvPolynomial _ some e hdegImpl, ?_, ?_⟩
  · simp only [map_prod, map_pow, aeval_X, w, Option.elim, Function.comp_apply]
    rw [Finset.prod_pow]
    exact hq
  · simp only [map_prod, map_pow, aeval_X, w, Option.elim, Function.comp_apply]
    rw [Finset.prod_pow, Finset.prod_inv_distrib, inv_pow, mul_left_comm, mul_inv_cancel₀ hq, mul_one]

end ArithmeticCondition_261

open ArithmeticCondition_261 in
theorem liftMulIdentity : TowerFactorials.ArithmeticCondition_261 := by
  classical
  intro lift mulIdentity_31 pole taylor a G G' hS model g P T e s nb t b hT hL O hO
  obtain ⟨logHeightInProof_8, hbalanced, he, ht, hb, ⟨i₀, hi₀⟩, hdivImpl⟩ := hL
  have hG := hS.1
  let E₀ : FieldCharZeroCharZeroQuotData := ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have am := hG.algOfSizeNatAbs E₀
  have hg1 : g ≤ G g := hG.bLePow 1 g
  have hg2 : G g ≤ G (G g) := hG.bLePow 1 (G g)
  have hτ : ∀ c, AlgOfSize (G g) (P.x ∘ T) (P.x (T c)) := fun c =>
    (am g _ _ (hb i₀) (hb i₀)).2.2.2.2.1 c
  have hτi : ∀ c, AlgOfSize (G (G g)) (P.x ∘ T) (P.x (T c))⁻¹ := fun c =>
    (am _ _ _ (hτ c) (hτ c)).2.2.2.1
  have hquot : ∀ i i', AlgOfSize (G (G g)) (P.x ∘ T) (b i' / b i) := fun i i' => by
    rw [div_eq_mul_inv]
    exact (am (G g) _ _ (algOfSize hg1 (hb i')) (am g _ _ (hb i) (hb i)).2.2.2.1).2.1
  have : Nonempty (Fin nb) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (b i)
  have hbiImpl : b i ≠ 0 := by
    intro h0
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hi₀ h₁
  set DenEqvCondition := b i * P.matrixDet (P.x ∘ T) ^ e with hLinearMapEqInfEqRight
  have hAlgOfSizeEqBy_6 : AlgOfSize (G (G g)) (P.x ∘ T) DenEqvCondition := by
    rw [hLinearMapEqInfEqRight, matrixDetEqProd hbalanced]
    exact algOfSize_15 hG hT he (hb i)
  have hMvPolynomialNeZero_2 : P.matrixDet (P.x ∘ T) ≠ 0 := by
    rw [matrixDetEqProd hbalanced]
    exact Finset.prod_ne_zero_iff.2 fun c _ => inv_ne_zero (P.x_ne _)
  have hMulNeZeroDistinct_6 : DenEqvCondition ≠ 0 := mul_ne_zero hbiImpl (pow_ne_zero _ hMvPolynomialNeZero_2)
  obtain ⟨O', hO'⟩ := CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algebraMapIff_7 O
  have hTB := CharZeroIntermediateFieldCondition_4.TagMatrixIccData.isTranscendenceBasisAlgebraMap logHeightInProof_8
  choose D hD using fun j => lift P.K (P.aevalEqPolynomial j)
  set φ := algebraMap P.K (AlgebraicClosure P.K)
  set y := φ ∘ P.x ∘ T
  have hQ' : ∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O' := fun q => by
    rw [show (q : AlgebraicClosure P.K) = φ q from (map_ratCast φ q).symm, hO']
    exact hO.1 q
  have hSpanGtWithLp : ArithmeticCondition_11 D y := fun k j => by
    show D k (φ (P.x (T j))) = _
    rw [hD, hbalanced j k]
    by_cases h : k = j
    · subst h; simp
    · simp [h, Ne.symm h]
  obtain ⟨α, R, htriImpl, succAboveInProof_3, hAintInProof, hNsmulMemIdentity, hOneLeValIff_2⟩ :=
    model (AlgebraicClosure P.K) O' P.n (G (G g)) y hQ' hTB hT.2.1
  obtain ⟨hAdjoinToSubfield, p, hp, hvImpl⟩ := taylor (AlgebraicClosure P.K) O' P.n (G (G (G g))) y α D hQ' hTB.1 hSpanGtWithLp htriImpl
  set ξ := y - α
  set u : Fin P.n → P.K := fun l => aeval (P.x ∘ T) (p l)
  replace hvImpl : O'.valuation (DerivationCharZeroTheory.matrixDet D ξ) ≤ O'.valuation (φ (P.matrixDet u)) :=
    hvImpl.trans_eq (congrArg _ ((congrArg (DerivationCharZeroTheory.matrixDet D)
      (funext fun l => aevalIdentity_43 φ (P.x ∘ T) (p l))).trans (matrixDetEqAlgebraMap D hD u)))
  have hjacImpl : arithmeticEqMvPolynomial D ξ ≠ 0 := fun h => hAdjoinToSubfield (by rw [matrixDetEqProd_3, h, zero_mul])
  obtain ⟨hHDHchain, D', hD', hchain⟩ := (mulIdentity_31 _ P.n D ξ).2 hjacImpl
  set E : Fin P.n → Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K) :=
    fun j => ξ j • D' j
  have hMatrixDetIdentity_11 : ∀ w, DerivationCharZeroTheory.matrixDet D w = DerivationCharZeroTheory.matrixDet E w * DerivationCharZeroTheory.matrixDet D ξ :=
    matrixDetIdentity_14 D D' ξ hHDHchain.ne_zero hchain
  have xRepInProof_5 : ∀ j k, ∃ c : ℚ, E j (ξ k) = c • ξ k := fun j k => by
    refine ⟨if j = k then 1 else 0, ?_⟩
    show (ξ j • D' j) (ξ k) = _
    rw [Derivation.smul_apply, smul_eq_mul, hD' j k]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  have hRE := fun j => hOneLeValIff_2 (E j) (xRepInProof_5 j)
  have hAlgOfSize : ∀ (x : P.K) (m : ℕ), m ≤ G (G g) → AlgOfSize m (P.x ∘ T) x → φ x ∈ O' → φ x ∈ R :=
    fun x m hm hx hmem => hNsmulMemIdentity _ ((CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSizeIff_3
      (L := AlgebraicClosure P.K) _ _ _).2 (algOfSize hm hx)) hmem
  have hAlgOfSize_5 : ∀ j (x : P.K) (m : ℕ), m ≤ G (G g) → AlgOfSize m (P.x ∘ T) x →
      IsIntegral R (E j (φ x) / φ x) :=
    fun j x m hm hx => (hRE j).2 _ ((CharZeroIntermediateFieldCondition_4.TagMatrixIccData.algOfSizeIff_3
      (L := AlgebraicClosure P.K) _ _ _).2 (algOfSize hm hx))
  set Lt := DerivationCharZeroTheory.matrixDet E y with hBlockTriangularEqBy
  have hIsIntegralEqBy_34 : IsIntegral R Lt := by
    rw [hBlockTriangularEqBy]
    unfold DerivationCharZeroTheory.matrixDet
    exact isIntegralDet_2 R _ fun k j => hAlgOfSize_5 j (P.x (T k)) (G g) hg2 (hτ k)
  have hMvPolynomialEqBy : DerivationCharZeroTheory.matrixDet D y = φ (P.matrixDet (P.x ∘ T)) :=
    matrixDetEqAlgebraMap D hD (P.x ∘ T)
  set matrixDet_36 := DerivationCharZeroTheory.matrixDet D ξ
  have startInProof : φ (b i) ≠ 0 := (map_ne_zero φ).2 hbiImpl
  have cardInProof_141 : φ DenEqvCondition ≠ 0 := (map_ne_zero φ).2 hMulNeZeroDistinct_6
  set ρ := (φ (b i) * matrixDet_36 ^ e)⁻¹ with hρ
  have isIntegralInProof_189 : φ DenEqvCondition * ρ = Lt ^ e := by
    rw [hρ, hLinearMapEqInfEqRight, map_mul, map_pow, ← hMvPolynomialEqBy, hMatrixDetIdentity_11 y]
    exact powIdentity_722 _ _ _ e startInProof hAdjoinToSubfield
  have hByIdentity_196 : ρ ∈ O' := by
    by_cases hψ : DenEqvCondition⁻¹ ∈ O
    · have h : ρ = φ DenEqvCondition⁻¹ * Lt ^ e := by
        rw [map_inv₀, ← isIntegralInProof_189, ← mul_assoc, inv_mul_cancel₀ cardInProof_141, one_mul]
      rw [h]
      exact O'.mul_mem _ _ ((hO' _).2 hψ)
        (O'.pow_mem (CharZeroIntermediateFieldCondition_4.OverValuationIdentityCondition.xMemO_2 O' R hAintInProof hIsIntegralEqBy_34) e)
    have hMemOrInvMemIdentity_2 : DenEqvCondition ∈ O := by simpa using (O.mem_or_inv_mem DenEqvCondition⁻¹).resolve_left hψ
    have computableInProof_142 : φ DenEqvCondition ∈ R := hAlgOfSize DenEqvCondition _ le_rfl hAlgOfSizeEqBy_6 ((hO' _).2 hMemOrInvMemIdentity_2)
    by_cases hint : IsIntegral R ρ
    · exact CharZeroIntermediateFieldCondition_4.OverValuationIdentityCondition.xMemO_2 O' R hAintInProof hint
    exfalso
    have hAlgebraMapIdentity_56 : ∀ x : AlgebraicClosure P.K, IsAlgebraic R x :=
      isAlgebraicInProof_24 hTB R fun c => by
        show φ (P.x (T c)) ∈ R ∨ (φ (P.x (T c)))⁻¹ ∈ R
        rcases O'.mem_or_inv_mem (φ (P.x (T c))) with h | h
        · exact Or.inl (hAlgOfSize _ (G g) hg2 (hτ c) h)
        · rw [← map_inv₀] at h ⊢
          exact Or.inr (hAlgOfSize _ (G (G g)) le_rfl (hτi c) h)
    obtain ⟨O₁, hPoleAlgebraicClosure_2, hPoleAlgebraicClosure_3, hPoleAlgebraicClosure, hCoeffMemExpBound⟩ := pole P.K (AlgebraicClosure P.K) (Fin P.n) P.n (P.x ∘ T) R E
      (φ DenEqvCondition) ρ hT.1 (intermediateFieldGen P) inferInstance hAlgebraMapIdentity_56 succAboveInProof_3 (fun j => (hRE j).1) computableInProof_142 cardInProof_141
      (fun j => hAlgOfSize_5 j DenEqvCondition _ le_rfl hAlgOfSizeEqBy_6) (by rw [isIntegralInProof_189]; exact hIsIntegralEqBy_34.pow e) hint
    have hcont : ArithmeticCondition_2 (O₁.comap φ) t := by
      refine ⟨fun q => ?_, fun j => ?_⟩
      · rw [ValuationSubring.mem_comap, map_ratCast]
        exact hPoleAlgebraicClosure_3 _ (by simpa using R.algebraMap_mem q)
      · rw [ValuationSubring.mem_comap]
        exact hPoleAlgebraicClosure_3 _ (hAlgOfSize _ g (hg1.trans hg2) (ht j) ((hO' _).2 (hO.2 j)))
    obtain ⟨u', i', hu'⟩ := hdivImpl _ hPoleAlgebraicClosure_2 hcont
    set a' := b i' * P.matrixDet u' ^ e with ha'
    have hSubtypeDistinct : a' ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu'
      exact absurd hu' (by simp)
    have hByIdentity_337 : φ a'⁻¹ ∈ O₁ := by
      rw [Valuation.one_le_val_iff _ hSubtypeDistinct, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.mem_comap] at hu'
      exact hu'
    have infinitePlaceInProof_41 : φ (b i' / b i) ∈ O₁ := by
      refine hPoleAlgebraicClosure_3 _ (hAlgOfSize _ _ le_rfl (hquot i i') ((hO' _).2 ?_))
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi i') zero_le
    have cardInProof_133 : DerivationCharZeroTheory.matrixDet E (fun l => φ (u' l)) ∈ O₁ := by
      unfold DerivationCharZeroTheory.matrixDet
      exact univMembership O₁ _ fun k j => hCoeffMemExpBound j (u' k)
    have h1 : φ (P.matrixDet u') = DerivationCharZeroTheory.matrixDet E (fun l => φ (u' l)) * matrixDet_36 := by
      rw [← hMatrixDetIdentity_11]
      exact (matrixDetEqAlgebraMap D hD u').symm
    have hCastLEEqLeIffValLeVal : φ (b i') ≠ 0 := (map_ne_zero φ).2 (left_ne_zero_of_mul hSubtypeDistinct)
    have hValueNonneg_68 : DerivationCharZeroTheory.matrixDet E (fun l => φ (u' l)) ^ e ≠ 0 := by
      have h2 : φ (P.matrixDet u' ^ e) ≠ 0 := (map_ne_zero φ).2 (right_ne_zero_of_mul hSubtypeDistinct)
      rw [map_pow, h1, mul_pow] at h2
      exact left_ne_zero_of_mul h2
    have key : ρ = φ (b i' / b i) * DerivationCharZeroTheory.matrixDet E (fun l => φ (u' l)) ^ e * φ a'⁻¹ := by
      rw [hρ, map_inv₀ φ a', ha', map_mul, map_pow, h1, map_div₀]
      exact powIdentity_245 _ _ _ _ e hCastLEEqLeIffValLeVal hValueNonneg_68
    exact hPoleAlgebraicClosure (key ▸ O₁.mul_mem _ _ (O₁.mul_mem _ _ infinitePlaceInProof_41 (O₁.pow_mem cardInProof_133 e)) hByIdentity_337)
  have hMatrixDetDistinct_3 : P.matrixDet u ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.map_zero, le_zero_iff, Valuation.zero_iff] at hvImpl
    exact hAdjoinToSubfield hvImpl
  have heightLeFinrank : ∀ l, AlgOfSize (G' g) (P.x ∘ T) (u l) := by
    intro l
    set spanToList := G (G (G g))
    have h4 : spanToList * spanToList + spanToList ≤ G^[4] g := by
      have h := hG.addLeMax_3 (x := spanToList) (y := spanToList) (i := 3) (b := g) (Nat.le_add_left _ _)
        (Nat.le_add_left _ _)
      exact le_trans (by nlinarith) h
    have hAddEqLeTrans : G g ≤ spanToList * spanToList + spanToList := le_trans (hG.bLePow 2 (G g)) (Nat.le_add_left _ _)
    have hcard : Fintype.card (Fin P.n) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by have := hT.2.1; omega) (Nat.le_self_pow two_ne_zero _)
    have hq := (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot (spanToList * spanToList + spanToList) (Fin P.n) (P.x ∘ T)
      (u l) hcard (fun c => algOfSize hAddEqLeTrans (hτ c))
      ⟨p l, 1, hp l, boundedDegreeMvPolynomial_2, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
    exact algOfSize ((hG.mono h4).trans (hS.le (i := 5) (b := g) (b' := g) (by norm_num) le_rfl)) hq
  refine ⟨u, i, ⟨heightLeFinrank, hMatrixDetDistinct_3⟩, ?_⟩
  have hNeInProof : b i * P.matrixDet u ^ e ≠ 0 := mul_ne_zero hbiImpl (pow_ne_zero _ hMatrixDetDistinct_3)
  have hToNNRealEqBy : matrixDet_36 / φ (P.matrixDet u) ∈ O' := by
    rw [← O'.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hvImpl zero_le
  rw [Valuation.one_le_val_iff _ hNeInProof, O.valuation_le_one_iff, ← hO', map_inv₀, map_mul, map_pow,
    powIdentity_968 _ _ matrixDet_36 e hAdjoinToSubfield]
  exact O'.mul_mem _ _ hByIdentity_196 (O'.pow_mem hToNNRealEqBy e)

end Arithmetic.TowerFactorials
