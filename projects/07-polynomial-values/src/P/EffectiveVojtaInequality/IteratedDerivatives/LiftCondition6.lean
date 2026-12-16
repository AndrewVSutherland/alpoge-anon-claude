module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
import P.EffectiveFunctionFields.PlaceDeterminants.LiftCondition3
import P.EffectiveVojtaInequality.IteratedDerivatives.LogMax
import P.EffectiveVojtaInequality.IteratedDerivatives.MvPolynomialIdentity
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open AbcStatement Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants Arithmetic.Variants.LogDerivativeLemmas
open Arithmetic.V.UltrafilterLogDerivatives (elimPadicNorm evalNeTop)
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants (NumberFieldPlaceCondition surjectiveIffValuation)
open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData (matrixNeNatAbs existsSubalgebraAlgebraicIndependent)
open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.Order (orderInProof_24 mvPolynomialInProof_403)

private theorem boundedDegree {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded a P)
    (hab : a ≤ b) : Bounded b P :=
  ⟨hP.1.trans hab, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (hx : AlgOfSize a y x) (hab : a ≤ b) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree hb hab, hz⟩

private theorem sizeBound_2 (X : EtaleCoordinates) {a b : ℕ} (hX : X.CardNatAbsCondition a) (hab : a ≤ b) : X.CardNatAbsCondition b := by
  have h : SizedImpl a X.toFieldCharZeroCharZeroContractionData X.y X.c X.w := hX
  exact ⟨h.indep, h.base, h.top, h.card_le.trans hab, fun j => algOfSize (h.size.1 j) hab,
    fun l => algOfSize (h.size.2.1 l) hab, fun i => algOfSize (h.size.2.2 i) hab⟩

private theorem valueNonneg_2 (x : ℚ) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem sizeDim (X : EtaleCoordinates) {g g' e e' : ℕ} {J : ℝ} (hX : X.IntermediateFieldValMaskMaskData g e J) (hg : g ≤ g')
    (he : e' ≤ e) : X.IntermediateFieldValMaskMaskData g' e' J := by
  obtain ⟨hs, ⟨ht₁, ht₂⟩, ⟨hJImpl, hc⟩, hgen⟩ := hX
  have hJ0Impl : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg e) hJImpl
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have heImpl : (e' : ℝ) ≤ e := by exact_mod_cast he
  exact ⟨sizeBound_2 X hs hg, ⟨fun l => (ht₁ l).trans (mul_le_mul_of_nonneg_right hg' hJ0Impl),
    fun i => (ht₂ i).trans (mul_le_mul_of_nonneg_right hg' hJ0Impl)⟩, ⟨heImpl.trans hJImpl,
    fun k => le_trans (mul_le_mul_of_nonneg_right heImpl (valueNonneg_2 _)) (hc k)⟩,
    fun f hf => hgen f (algOfSize hf he)⟩

private theorem unfoldInProof_2 (X : EtaleCoordinates) {a b : ℕ} {Φ : Finset X.K} (hΦ : X.CharZeroCondition_2 a Φ)
    (hab : a ≤ b) : X.CharZeroCondition_2 b Φ :=
  ⟨⟨hΦ.1.1.trans hab, fun x hx => algOfSize (hΦ.1.2 x hx) hab⟩, hΦ.2⟩

private theorem arithmeticInProof_55 (X : EtaleCoordinates) {a b : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (hvImpl : X.LinearIndependentCondition a v) (hab : a ≤ b) : X.LinearIndependentCondition b v :=
  ⟨hvImpl.1, hvImpl.2.1, fun c i => algOfSize (hvImpl.2.2 c i) hab⟩

private def indepInProof_26 (X : EtaleCoordinates) (hind : AlgebraicIndependent ℚ X.y) : FieldCharZeroCharZeroQuotData where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hind

private theorem algOfSize_102 {G : ℕ → ℕ} (hs : SizeCalculus.ModelCondition G) (X : EtaleCoordinates)
    (hind : AlgebraicIndependent ℚ X.y) {d : ℕ} {a b : X.K} (ha : AlgOfSize d X.y a)
    (hb : AlgOfSize d X.y b) :
    AlgOfSize (G d) X.y (a * b) ∧ AlgOfSize (G d) X.y a⁻¹ ∧
      AlgOfSize (G d) X.y 0 ∧ AlgOfSize (G d) X.y 1 := by
  obtain ⟨-, hmul, -, hinv, -, hint⟩ := hs.1 (indepInProof_26 X hind) d a b ha hb
  have h0 := hint 0 (by simp)
  have h1 := hint 1 (by simpa using Nat.one_le_two_pow)
  simp only [Int.cast_zero, Int.cast_one] at h0 h1
  exact ⟨hmul, hinv, h0, h1⟩

private theorem algOfSize_24 {G : ℕ → ℕ} (hs : SizeCalculus.ModelCondition G) (filterInProof_55 : ValuationCondition G) (X : EtaleCoordinates)
    (hind : AlgebraicIndependent ℚ X.y) {d : ℕ} {a b : X.K} (ha : AlgOfSize d X.y a)
    (hb : AlgOfSize d X.y b) : AlgOfSize (G (G d)) X.y (a / b) := by
  have hi := (algOfSize_102 hs X hind hb hb).2.1
  rw [div_eq_mul_inv]
  exact (algOfSize_102 hs X hind (algOfSize ha (filterInProof_55.valuationStrictBound_2 d).le) hi).1

private theorem algOfSizeDet {G : ℕ → ℕ} (hs : SizeCalculus.ModelCondition G) (X : EtaleCoordinates)
    (hind : AlgebraicIndependent ℚ X.y) {d r : ℕ} (hr : r ≤ d) (M : Matrix (Fin r) (Fin r) X.K)
    (hM : ∀ a b, AlgOfSize d X.y (M a b)) : AlgOfSize (G d) X.y M.det :=
  (hs.2.1 (indepInProof_26 X hind) d (Fin r)).2 M (by simpa using hr) hM

private theorem algOfSize_56 {G : ℕ → ℕ} (hs : SizeCalculus.ModelCondition G) (filterInProof_55 : ValuationCondition G) (X : EtaleCoordinates)
    (hind : AlgebraicIndependent ℚ X.y) {d r : ℕ} (hr : r ≤ d) (M : Matrix (Fin r) (Fin r) X.K)
    (hM : ∀ a b, AlgOfSize d X.y (M a b)) (a b : Fin r) : AlgOfSize (G^[4] d) X.y (M⁻¹ a b) := by
  have hd : d ≤ G d := (filterInProof_55.valuationStrictBound_2 d).le
  obtain ⟨-, -, h0, h1⟩ := algOfSize_102 hs X hind (hM a a) (hM a a)
  have hM' : ∀ p q, AlgOfSize (G d) X.y (M p q) := fun p q => algOfSize (hM p q) hd
  have mulLeAdd : ∀ p q, AlgOfSize (G d) X.y (M.updateRow b (Pi.single a 1) p q) := by
    intro p q
    rw [Matrix.updateRow_apply]
    split_ifs
    · rcases eq_or_ne q a with rfl | hq
      · simpa using h1
      · simpa [Pi.single_apply, hq] using h0
    · exact hM' p q
  have hadj := algOfSizeDet hs X hind (hr.trans hd) _ mulLeAdd
  have hdetImpl := algOfSizeDet hs X hind (hr.trans hd) M hM'
  have hinv := (algOfSize_102 hs X hind hdetImpl hdetImpl).2.1
  have := (algOfSize_102 hs X hind hinv (algOfSize hadj (filterInProof_55.valuationStrictBound_2 _).le)).1
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  exact this

private theorem boundedDegreeMemMvPolynomial {σ ι : Type} (s : Finset ι) (l : ι → σ) (p : ι → ℕ) {d : ℕ}
    (hd : ∑ j ∈ s, p j ≤ d) :
    Bounded d (∏ j ∈ s, (MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j) := by
  classical
  have e : (∏ j ∈ s, (MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j) =
      MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (l j) (p j)) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    exact Finset.prod_congr rfl fun j _ => MvPolynomial.X_pow_eq_monomial
  refine ⟨?_, ?_⟩
  · calc _ ≤ ∑ j ∈ s, ((MvPolynomial.X (l j) : MvPolynomial σ ℤ) ^ p j).totalDegree :=
          MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ j ∈ s, p j := Finset.sum_le_sum fun j _ =>
          (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
      _ ≤ d := hd
  · rw [e, MvPolynomial.support_monomial]
    simpa [MvPolynomial.coeff_monomial] using Nat.one_le_two_pow

private theorem algOfSize_61 {G : ℕ → ℕ} (hs : SizeCalculus.ModelCondition G) (E : FieldCharZeroCharZeroQuotData) {n d : ℕ}
    (t : Fin n → E.K) (ht0Impl : ∀ j, t j ≠ 0) (htd : ∀ j, AlgOfSize d E.y (t j)) (p q : Fin n → ℕ)
    (hp : ∑ j, p j ≤ d) (hq : ∑ j, q j ≤ d) :
    AlgOfSize (G d) E.y ((∏ j, t j ^ p j) / ∏ j, t j ^ q j) := by
  have hNeInProof : (∏ j, t j ^ q j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (ht0Impl j)
  refine (hs.2.1 E d (Fin n)).1 t _ htd
    ⟨_, _, boundedDegreeMemMvPolynomial Finset.univ id p hp, boundedDegreeMemMvPolynomial Finset.univ id q hq, ?_, ?_⟩
  · simpa only [map_prod, map_pow, MvPolynomial.aeval_X, id] using hNeInProof
  · simp only [map_prod, map_pow, MvPolynomial.aeval_X, id]
    field_simp

private theorem aMembership_15 {G : ℕ → ℕ} (injectiveWord : EtaleCoordinatesDerivationCondition_5 G) (X : EtaleCoordinates) {L e r m : ℕ}
    (heightLeFinrank : X.CardNatAbsCondition L) (hLogLeL : m ≤ L) (logMax_19 : G L ≤ e) (hgen : AlgOfSizeCondition e X.y X.z)
    (v : Fin r → Derivation ℚ X.K X.K) (hvImpl : X.LinearIndependentCondition L v) {x : X.K} (hx : AlgOfSize L X.y x) :
    ∀ n ≤ m, ∀ a : Fin n → Fin r, matrixNeNatAbs (v ∘ a) x ∈ X.z.A := fun n hn a =>
  hgen _ (algOfSize (injectiveWord X L n (v ∘ a) x heightLeFinrank (hn.trans hLogLeL)
    (fun b => ⟨hvImpl.1 (a b), fun i => hvImpl.2.2 (a b) i⟩) hx) logMax_19)

private theorem prodIdentity_107 {K : Type} [Field K] (z : PointImpl K ℚ) {n : ℕ} (t : Fin n → K)
    (ht : ∀ j, t j ∈ z.A) (k : ℕ) (T : Finset (Fin n)) :
    orderInProof_24 t k T ∈ z.A ∧
      z.val (orderInProof_24 t k T) = ∏ j, if j ∈ T then z.val (t j) ^ k else 1 := by
  unfold orderInProof_24
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)), (if j ∈ T then t j ^ k else 1) ∈ z.A :=
    fun j _ => by
      split_ifs
      · exact z.A.pow_mem (ht j) k
      · exact z.A.one_mem
  refine ⟨z.A.prod_mem hmem, ?_⟩
  rw [WronskianSimpleTheory.prodIdentity_4 z _ _ hmem]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · exact WronskianSimpleTheory.valuationEqUnder z (ht j) k
  · exact WronskianSimpleTheory.valuationEqOne z

private theorem mvPolynomialEqProd_7 {K : Type} [Field K] (z : PointImpl K ℚ) (hz : SubmonoidEtaleCoordinatesIsOpenData z)
    {n : ℕ} (t : Fin n → K) (ht : ∀ j, t j ∈ z.A) (h0 : ∀ j, z.val (t j) ≠ 0) (k : ℕ)
    (T : Finset (Fin n)) (b : Fin n → Fin k) :
    mvPolynomialInProof_403 t k T b ∈ z.A ∧ z.val (mvPolynomialInProof_403 t k T b) =
      ∏ j, if j ∈ T then (z.val (t j))⁻¹ ^ (k - (b j : ℕ)) else z.val (t j) ^ (b j : ℕ) := by
  unfold mvPolynomialInProof_403
  have hinv := fun j => WronskianSimpleTheory.eqOrNeInvZeroEq z hz (ht j) (h0 j)
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (if j ∈ T then (t j)⁻¹ ^ (k - (b j : ℕ)) else t j ^ (b j : ℕ)) ∈ z.A := fun j _ => by
    split_ifs
    · exact z.A.pow_mem (hinv j).1 _
    · exact z.A.pow_mem (ht j) _
  refine ⟨z.A.prod_mem hmem, ?_⟩
  rw [WronskianSimpleTheory.prodIdentity_4 z _ _ hmem]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · rw [WronskianSimpleTheory.valuationEqUnder z (hinv j).1, (hinv j).2]
  · exact WronskianSimpleTheory.valuationEqUnder z (ht j) _

private theorem mulIdentity_399 {K : Type} [Field K] (z : PointImpl K ℚ) {r : ℕ}
    (A B : Matrix (Fin r) (Fin r) K) (hA : ∀ i j, A i j ∈ z.A) (hB : ∀ i j, B i j ∈ z.A) :
    (A * B).map z.val = A.map z.val * B.map z.val := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [WronskianSimpleTheory.algebraMapEqSum z _ _ fun l _ => z.A.mul_mem (hA i l) (hB l j)]
  exact Finset.sum_congr rfl fun l _ => WronskianSimpleTheory.algebraMapInProof_2 z (hA i l) (hB l j)

private theorem boundPos_2 (μ : ℝ) (w : Option Nat.Primes) : 0 < EffectiveLogDerivatives.bound μ w := by
  cases w <;> simp [EffectiveLogDerivatives.bound, Real.exp_pos]

private theorem boundIdentity_6 (Λ μ : ℝ) (m : ℕ) (w : Option Nat.Primes) :
    EffectiveLogDerivatives.bound (-Λ) w ^ m * EffectiveLogDerivatives.bound μ w = EffectiveLogDerivatives.bound (μ - m * Λ) w ^ 1 := by
  cases w with
  | none =>
    simp only [EffectiveLogDerivatives.bound, Option.elim, pow_one]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  | some q => simp [EffectiveLogDerivatives.bound]

private theorem supportBound_19 (maximalIdealEqLog : NumberFieldPlaceCondition) {x : ℚ} (hx : x ≠ 0) :
    (Function.support fun w => Real.log (max 1 (elimPadicNorm w x))).Finite ∧
      ∑ᶠ w, Real.log (max 1 (elimPadicNorm w x)) ≤ ht x := by
  obtain ⟨hvalImpl, -, hprodImpl⟩ := maximalIdealEqLog
  obtain ⟨hfin, hsum, hle⟩ := hprodImpl x hx
  have hpos : ∀ w, 0 < elimPadicNorm w x := fun w => by rw [← hvalImpl]; exact (surjectiveIffValuation w).pos hx
  have key : ∀ w, Real.log (max 1 (elimPadicNorm w x)) =
      (Real.log (elimPadicNorm w x) + |Real.log (elimPadicNorm w x)|) / 2 := by
    intro w
    rcases le_total (elimPadicNorm w x) 1 with h1 | h1
    · rw [max_eq_left h1, Real.log_one, abs_of_nonpos (Real.log_nonpos (hpos w).le h1)]
      ring
    · rw [max_eq_right h1, abs_of_nonneg (Real.log_nonneg h1)]
      ring
  have h1 : (Function.support fun w => Real.log (max 1 (elimPadicNorm w x))) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Function.mem_support, Set.Finite.coe_toFinset] at hw ⊢
    intro h0
    apply hw
    rw [key, h0]
    simp
  have h2 : (Function.support fun w => |Real.log (elimPadicNorm w x)|) ⊆ hfin.toFinset := by
    intro w hw
    simpa [Function.mem_support] using hw
  have h3 : (Function.support fun w => Real.log (elimPadicNorm w x)) ⊆ hfin.toFinset := by
    rw [Set.Finite.coe_toFinset]
  refine ⟨hfin.toFinset.finite_toSet.subset h1, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ h1]
  rw [finsum_eq_sum_of_support_subset _ h3] at hsum
  rw [finsum_eq_sum_of_support_subset _ h2] at hle
  simp_rw [key]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hsum]
  linarith

theorem liftCondition_127 : LiftCondition_102 := by
  intro maximalIdealEqLog leading G G' hG hs hvalImpl hderImpl hvol injectiveWord valuationWithZero_4 X E Φ r n k m g v i y Λ η J pNat_3 hΦ
    transcendentalAlgebraMap_9 hFindEqBy orderInProof_44 hEqInProof_42 hy hlowImpl hNeInProof
  classical
  have filterInProof_55 : ValuationCondition G := hG.1
  have hlev : ∀ j ≤ 99, G^[j] g ≤ G' g := fun j hj => hG.le le_rfl hj
  have hmono : ∀ {j j' : ℕ}, j ≤ j' → G^[j] g ≤ G^[j'] g := fun h => filterInProof_55.powLeSize h le_rfl
  have heightLeFinrank : X.CardNatAbsCondition g := pNat_3.1
  have hind : AlgebraicIndependent ℚ X.y := (heightLeFinrank : SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w).indep
  have hsg : X.s ≤ g := by have := (heightLeFinrank : SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w).card_le; omega
  have hgen : AlgOfSizeCondition (G' g) X.y X.z := pNat_3.2.2.2
  have hPowIdentity_881 : ∀ j ≤ 98, X.IntermediateFieldValMaskMaskData (G^[j] g) (G (G^[j] g)) J := fun j hj =>
    sizeDim X pNat_3 (filterInProof_55.bLePow j g)
      (by rw [← Function.iterate_succ_apply' G j g]; exact hlev _ (by omega))
  have hOrder_7 : X.IntermediateFieldValMaskMaskData g (G g) J := hPowIdentity_881 0 (by omega)
  have hPolynomialDistinct_5 := hderImpl X g (Fin r) v heightLeFinrank transcendentalAlgebraMap_9
  have hrs : r ≤ X.s := by simpa using hPolynomialDistinct_5.1
  set t : Fin n → X.K := X.T ∘ i with htdef
  have hMvPolynomialIdentity_64 : ∀ j, t j ∈ Φ := fun j => (hΦ.2.2 (i j)).1
  have ht0Impl : ∀ j, t j ≠ 0 := fun j => hΦ.2.1 _ (hMvPolynomialIdentity_64 j)
  have eqnCutSubIff : ∀ j, AlgOfSize g X.y (t j) := fun j => hΦ.1.2 _ (hMvPolynomialIdentity_64 j)
  have htA : ∀ j, t j ∈ X.z.A := fun j => X.mem.2.2 (i j)
  have hValuationDistinct_18 : ∀ j, X.z.val (t j) ≠ 0 := fun j => ((hvalImpl X g J).2 hOrder_7 (t j) (eqnCutSubIff j)).1 (ht0Impl j)
  have hnk : n * k ≤ G^[1] g := filterInProof_55.mulLeMax (i := 0) (by simp; omega) (by simp; omega)
  have hsum : ∀ p : Fin n → ℕ, (∀ j, p j ≤ k) → ∑ j, p j ≤ G^[1] g := fun p hp =>
    le_trans (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hp j) hnk
  have hAlgOfSizeIdentity_51 : ∀ j, AlgOfSize (G^[1] g) X.y (t j) := fun j =>
    algOfSize (eqnCutSubIff j) (filterInProof_55.bLePow 1 g)
  have hOrder_11 : ∀ p q : Fin n → ℕ, (∀ j, p j ≤ k) → (∀ j, q j ≤ k) →
      AlgOfSize (G^[7] g) X.y ((∏ j, t j ^ p j) / ∏ j, t j ^ q j) := fun p q hp hq =>
    algOfSize (algOfSize_61 hs (indepInProof_26 X hind) t ht0Impl hAlgOfSizeIdentity_51 p q (hsum p hp) (hsum q hq))
      (by rw [← Function.iterate_succ_apply' G 1 g]; exact hmono (by norm_num))
  have hPowEqBy_114 : ∀ b : Fin n → Fin k, AlgOfSize (G^[7] g) X.y (existsSubalgebraAlgebraicIndependent t b) := fun b => by
    have := hOrder_11 (fun j => b j) (fun _ => 0) (fun j => (b j).isLt.le) (fun _ => Nat.zero_le _)
    simpa [existsSubalgebraAlgebraicIndependent] using this
  have hAlgOfSizeIdentity_54 : ∀ T : Finset (Fin n), AlgOfSize (G^[7] g) X.y (orderInProof_24 t k T)⁻¹ := fun T => by
    have := hOrder_11 (fun _ => 0) (fun j => if j ∈ T then k else 0) (fun _ => Nat.zero_le _)
      (fun j => by split_ifs <;> omega)
    have e : (∏ j, t j ^ (if j ∈ T then k else 0)) = orderInProof_24 t k T := by
      unfold orderInProof_24
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp
    rw [e] at this
    simpa using this
  have hOrder_14 : ∀ (T : Finset (Fin n)) (b : Fin n → Fin k),
      AlgOfSize (G^[7] g) X.y (mvPolynomialInProof_403 t k T b) := fun T b => by
    have := hOrder_11 (fun j => if j ∈ T then 0 else b j) (fun j => if j ∈ T then k - b j else 0)
      (fun j => by have := (b j).isLt; split_ifs <;> omega) (fun j => by split_ifs <;> omega)
    have e : (∏ j, t j ^ (if j ∈ T then 0 else (b j : ℕ))) /
        (∏ j, t j ^ (if j ∈ T then k - (b j : ℕ) else 0)) = mvPolynomialInProof_403 t k T b := by
      unfold mvPolynomialInProof_403
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp [inv_pow]
    rwa [e] at this
  have hMf : ∀ f : X.K, f ∈ Φ → ∀ a, AlgOfSize (G^[3] g) X.y (v a f / f) := fun f hf a =>
    algOfSize_24 hs filterInProof_55 X hind (hPolynomialDistinct_5.2.1 a f (hΦ.1.2 f hf))
      (algOfSize (hΦ.1.2 f hf) (filterInProof_55.valuationStrictBound_2 g).le)
  have frameInProof_24 : G^[7] g ≤ G' g := hlev 7 (by norm_num)
  have hGLeSize : g ≤ G^[7] g := filterInProof_55.bLePow 7 g
  have hValuation_3 : ∀ x, AlgOfSize (G^[7] g) X.y x → x ∈ X.z.A := fun x hx =>
    hgen x (algOfSize hx frameInProof_24)
  have hPowEqSizeBound : X.CardNatAbsCondition (G^[7] g) := sizeBound_2 X heightLeFinrank hGLeSize
  have hPowEqArithmetic : X.LinearIndependentCondition (G^[7] g) v := arithmeticInProof_55 X transcendentalAlgebraMap_9 hGLeSize
  have hMap_15 : G (G^[7] g) = G^[8] g := (Function.iterate_succ_apply' G 7 g).symm
  have hAlgOfSize_6 : ∀ {x : X.K}, AlgOfSize (G^[7] g) X.y x → ∀ n' ≤ m, ∀ a : Fin n' → Fin r,
      matrixNeNatAbs (v ∘ a) x ∈ X.z.A := fun hx =>
    aMembership_15 injectiveWord X hPowEqSizeBound (by omega) (by rw [hMap_15]; exact hlev 8 (by norm_num)) hgen v hPowEqArithmetic hx
  obtain ⟨e, he, hsh⟩ := hEqInProof_42
  obtain ⟨I, hI⟩ := Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.Order.reduceNeZero e he
    (fun a : Fin m → Fin r => ∑ b, y b * X.z.val (matrixNeNatAbs (v ∘ a) (existsSubalgebraAlgebraicIndependent t b))) hNeInProof
  set θ : ℚ :=
    ∑ a : Fin m → Fin r, (∏ j, e (I j) (a j)) * ∑ b, y b * X.z.val (matrixNeNatAbs (v ∘ a) (existsSubalgebraAlgebraicIndependent t b))
    with hθ
  have hValuePos_26 : θ ≠ 0 := hI
  let S : Finset X.K :=
    Finset.univ.image fun p : Finset (Fin n) × (Fin n → Fin k) => mvPolynomialInProof_403 t k p.1 p.2
  have hcardS : S.card ≤ G^[7] g := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    exact (filterInProof_55.mulLeMax (i := 1) (filterInProof_55.powLeExp (i := 0) (by simp; omega))
      (filterInProof_55.derivIdealSheafIterate_pow_le (i := 0) (by simp; omega) (by simp; omega))).trans (hmono (by norm_num))
  obtain ⟨Φ', latticeInProof_18, hsub, hAevalEqPow⟩ := valuationWithZero_4 X E Φ S r m (G^[7] g) v J (hPowIdentity_881 7 (by norm_num))
    (unfoldInProof_2 X hΦ hGLeSize) hPowEqArithmetic ⟨hcardS, fun x hx => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      exact hOrder_14 p.1 p.2⟩ (by omega)
  obtain ⟨hv₁, hSupportEqBy, -, -⟩ := hvol X E Φ g (Fin r) v J hOrder_7 hΦ transcendentalAlgebraMap_9
  obtain ⟨hv', hfin', -, -⟩ := hvol X E Φ' (G (G^[7] g)) (Fin r) v J
    (by rw [hMap_15]; exact hPowIdentity_881 8 (by norm_num)) latticeInProof_18
    (arithmeticInProof_55 X transcendentalAlgebraMap_9 (by rw [hMap_15]; exact filterInProof_55.bLePow 8 g))
  refine ⟨Φ', unfoldInProof_2 X latticeInProof_18 (by rw [hMap_15]; exact hlev 8 (by norm_num)), hsub, ?_⟩
  have hOverBound : ∀ w x, surjectiveIffValuation w x = elimPadicNorm w x := maximalIdealEqLog.1
  have quotientGroup : ∀ w x, 0 ≤ elimPadicNorm w x := fun w x => by rw [← hOverBound]; exact (surjectiveIffValuation w).nonneg _
  let subringInProof_25 : Option Nat.Primes → ℝ := fun w => X.matrixDet_6 E Φ v w ^ 2 ^ m
  let primesInProof_26 : Option Nat.Primes → ℝ := fun w =>
    X.matrixDet_6 E Φ' v w ^ 2 ^ m * ∏ j, max 1 (elimPadicNorm w (X.z.val (t j))) ^ k
  have hM : ∀ w, 0 < ∏ j, max 1 (elimPadicNorm w (X.z.val (t j))) ^ k :=
    fun w => Finset.prod_pos fun j _ => pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hloc : ∀ w, 0 < subringInProof_25 w ∧ 0 < primesInProof_26 w ∧ elimPadicNorm w θ * subringInProof_25 w ≤
      evalNeTop (surjectiveIffValuation w) ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) *
        EffectiveLogDerivatives.bound (k * J - m * Λ) w ^ 1 * primesInProof_26 w := by
    intro w
    have hV₁ := (hv₁ w).1
    have hV' := (hv' w).1
    refine ⟨pow_pos hV₁ _, mul_pos (pow_pos hV' _) (hM w), ?_⟩
    obtain ⟨f, C, hf, hValueNonneg_31, hW⟩ := hAevalEqPow w
    set Mf : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a q => v a (f q) / f q with matrixInProof_1008
    have hAlgOfSizeIdentity_71 : ∀ p q, AlgOfSize (G^[3] g) X.y (Mf p q) := fun p q => hMf (f q) (hf q).1 p
    have hMatrixIdentity_37 : Mf⁻¹ = C := Matrix.inv_eq_left_inv hValueNonneg_31
    have hAlgOfSizeIdentity_23 : ∀ p q, AlgOfSize (G^[7] g) X.y (C p q) := fun p q => by
      rw [← hMatrixIdentity_37]
      have := algOfSize_56 hs filterInProof_55 X hind (d := G^[3] g)
        ((hrs.trans hsg).trans (filterInProof_55.bLePow 3 g)) Mf hAlgOfSizeIdentity_71 p q
      rwa [← Function.iterate_add_apply] at this
    have hCoeffEqMulPos : ∀ p q, Mf p q ∈ X.z.A := fun p q =>
      hValuation_3 _ (algOfSize (hAlgOfSizeIdentity_71 p q) (hmono (by norm_num)))
    have hCA : ∀ p q, C p q ∈ X.z.A := fun p q => hValuation_3 _ (hAlgOfSizeIdentity_23 p q)
    set s : Matrix (Fin r) (Fin r) ℚ := e * Mf.map X.z.val with hs_defImpl
    have hsq : ∀ I' q, s I' q = Matrix.mulVec e (X.row v (f q)) I' := by
      intro I' q
      simp [hs_defImpl, matrixInProof_1008, Matrix.mul_apply, Matrix.mulVec, dotProduct, EtaleCoordinates.row]
    have uniformPoints : e = s * C.map X.z.val := by
      rw [hs_defImpl, Matrix.mul_assoc, ← mulIdentity_399 X.z Mf C hCoeffEqMulPos hCA, mul_eq_one_comm.1 hValueNonneg_31,
        Matrix.map_one _ (WronskianSimpleTheory.valueEqZero_2 X.z) (WronskianSimpleTheory.valuationEqOne X.z), Matrix.mul_one]
    let T : Finset (Fin n) := Finset.univ.filter fun j => 1 < elimPadicNorm w (X.z.val (t j))
    have hTj : ∀ j, j ∈ T ↔ 1 < elimPadicNorm w (X.z.val (t j)) := fun j => by simp [T]
    have hZModDistinct_5 := prodIdentity_107 X.z t htA k T
    have hOrder_6 : X.z.val (orderInProof_24 t k T) ≠ 0 := by
      rw [hZModDistinct_5.2]
      exact Finset.prod_ne_zero_iff.2 fun j _ => by
        split_ifs
        · exact pow_ne_zero _ (hValuationDistinct_18 j)
        · exact one_ne_zero
    have hIsLocalIdentity := WronskianSimpleTheory.eqOrNeInvZeroEq X.z X.isLocal hZModDistinct_5.1 hOrder_6
    have hclImpl : ∀ b, (orderInProof_24 t k T)⁻¹ * existsSubalgebraAlgebraicIndependent t b = mvPolynomialInProof_403 t k T b := fun b => by
      rw [Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.Order.mvPolynomialIdentity_276 t ht0Impl T b,
        inv_mul_cancel_left₀ (Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.Order.valueNeZero_296 t ht0Impl k T)]
    have hkeyImpl : ∀ κ : Fin m → Fin r, ∑ α : Fin m → Fin r, (∏ j, C.map X.z.val (κ j) (α j)) *
        ∑ b, y b * X.z.val (matrixNeNatAbs (v ∘ α) (existsSubalgebraAlgebraicIndependent t b)) = X.z.val (orderInProof_24 t k T) *
          ∑ b, y b * X.z.val (matrixNeNatAbs (fun j => ∑ q, C (κ j) q • v q) (mvPolynomialInProof_403 t k T b)) := by
      intro κ
      have hmem : ∀ n' ≤ m, ∀ α : Fin n' → Fin r, matrixNeNatAbs (v ∘ α) (orderInProof_24 t k T)⁻¹ ∈ X.z.A ∧
          (∀ j q, matrixNeNatAbs (v ∘ α) (C (κ j) q) ∈ X.z.A) ∧ ∀ b, matrixNeNatAbs (v ∘ α) (existsSubalgebraAlgebraicIndependent t b) ∈ X.z.A :=
        fun n' hn' α => ⟨hAlgOfSize_6 (hAlgOfSizeIdentity_54 T) n' hn' α, fun j q => hAlgOfSize_6 (hAlgOfSizeIdentity_23 _ _) n' hn' α,
          fun b => hAlgOfSize_6 (hPowEqBy_114 b) n' hn' α⟩
      have hlead := leading X.K (Fin n → Fin k) X.z r m v (fun j q => C (κ j) q)
        (orderInProof_24 t k T)⁻¹ (fun b => existsSubalgebraAlgebraicIndependent t b) y hmem hlowImpl
      simp only [hclImpl, hIsLocalIdentity.2] at hlead
      simp only [Matrix.map_apply]
      rw [hlead, mul_inv_cancel_left₀ hOrder_6]
    have hexpImpl : θ = ∑ κ : Fin m → Fin r, (∏ j, s (I j) (κ j)) * (X.z.val (orderInProof_24 t k T) *
        ∑ b, y b * X.z.val (matrixNeNatAbs (fun j => ∑ q, C (κ j) q • v q) (mvPolynomialInProof_403 t k T b))) := by
      rw [hθ, uniformPoints]
      refine (Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.Order.matrixMulApplyEq s (C.map X.z.val)
        (fun α => ∑ b, y b * X.z.val (matrixNeNatAbs (v ∘ α) (existsSubalgebraAlgebraicIndependent t b))) I).trans ?_
      exact Finset.sum_congr rfl fun κ _ => congrArg ((∏ j, s (I j) (κ j)) * ·) (hkeyImpl κ)
    have hLamIdentity_2 : ∀ b, elimPadicNorm w (X.z.val (mvPolynomialInProof_403 t k T b)) ≤ 1 := by
      intro b
      rw [(mvPolynomialEqProd_7 X.z X.isLocal t htA hValuationDistinct_18 k T b).2, ← hOverBound, map_prod]
      refine Finset.prod_le_one₀ (fun j _ => (surjectiveIffValuation w).nonneg _) fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, map_inv₀, hOverBound]
        exact pow_le_one₀ (inv_nonneg.2 (quotientGroup _ _)) (inv_le_one_of_one_le₀ ((hTj j).1 hj).le)
      · rw [map_pow, hOverBound]
        exact pow_le_one₀ (quotientGroup _ _) (not_lt.1 fun h1 => hj ((hTj j).2 h1))
    have hG : surjectiveIffValuation w (X.z.val (orderInProof_24 t k T)) =
        ∏ j, max 1 (elimPadicNorm w (X.z.val (t j))) ^ k := by
      rw [hZModDistinct_5.2, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, hOverBound, max_eq_right ((hTj j).1 hj).le]
      · rw [map_one, max_eq_left (not_lt.1 fun h1 => hj ((hTj j).2 h1)), one_pow]
    have hWleImpl : ∀ (κ : Fin m → Fin r) (b : Fin n → Fin k),
        surjectiveIffValuation w (X.z.val (matrixNeNatAbs (fun j => ∑ q, C (κ j) q • v q) (mvPolynomialInProof_403 t k T b))) ≤
          X.matrixDet_6 E Φ' v w ^ 2 ^ m / X.matrixDet_6 E Φ v w ^ 2 ^ m := by
      intro κ b
      rw [le_div_iff₀ (pow_pos hV₁ _), hOverBound]
      exact hW _ (Finset.mem_image.2 ⟨(T, b), Finset.mem_univ _, rfl⟩) (hLamIdentity_2 b) κ
    have hP : ∀ (κ : Fin m → Fin r) j, surjectiveIffValuation w (s (I j) (κ j)) ≤ EffectiveLogDerivatives.bound (-Λ) w :=
      fun κ j => by
        rw [hsq, hOverBound]
        exact hsh w (f (κ j)) (hf _).1 (hf _).2 (I j)
    have hY : ∀ b, surjectiveIffValuation w (y b) ≤ EffectiveLogDerivatives.bound (k * J) w := fun b => by
      rw [hOverBound]
      exact hy w b
    have hb := Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.Order.cardInProof_73 (surjectiveIffValuation w) (fun κ j => s (I j) (κ j))
      (X.z.val (orderInProof_24 t k T)) y
      (fun κ b => X.z.val (matrixNeNatAbs (fun j => ∑ q, C (κ j) q • v q) (mvPolynomialInProof_403 t k T b)))
      _ _ _ (boundPos_2 _ w).le (boundPos_2 _ w).le
      (div_nonneg (pow_nonneg hV'.le _) (pow_nonneg hV₁.le _)) hP hY hWleImpl
    rw [hG] at hb
    have hV0 : X.matrixDet_6 E Φ v w ^ 2 ^ m ≠ 0 := (pow_pos hV₁ _).ne'
    show elimPadicNorm w θ * X.matrixDet_6 E Φ v w ^ 2 ^ m ≤
      evalNeTop (surjectiveIffValuation w) ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) *
        EffectiveLogDerivatives.bound (k * J - m * Λ) w ^ 1 *
          (X.matrixDet_6 E Φ' v w ^ 2 ^ m * ∏ j, max 1 (elimPadicNorm w (X.z.val (t j))) ^ k)
    rw [← hOverBound, hexpImpl, ← boundIdentity_6]
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hb (pow_nonneg hV₁.le _)
      _ = _ := by
        field_simp
  have hSupportEqSubset : (Function.support fun w => Real.log (subringInProof_25 w)).Finite := hSupportEqBy.subset fun w hw => by
    simp only [Function.mem_support, subringInProof_25, Real.log_pow] at hw ⊢
    exact fun h0 => hw (by rw [h0, mul_zero])
  have logDiscr_22 := fun j => supportBound_19 maximalIdealEqLog (hValuationDistinct_18 j)
  have hfunImpl : (fun w => Real.log (primesInProof_26 w)) = fun w =>
      ((2 ^ m : ℕ) : ℝ) * Real.log (X.matrixDet_6 E Φ' v w) +
        (k : ℝ) * ∑ j, Real.log (max 1 (elimPadicNorm w (X.z.val (t j)))) := by
    funext w
    simp only [primesInProof_26]
    rw [Real.log_mul (pow_ne_zero _ (hv' w).1.ne') (hM w).ne', Real.log_pow,
      Real.log_prod fun j _ => (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne']
    simp only [Real.log_pow, Finset.mul_sum]
  obtain ⟨hArithmeticOrder, hArithmeticOrder_3⟩ := Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.Order.supportEqSum _ _ (((2 ^ m : ℕ) : ℝ))
    (k : ℝ) hfin' fun j => (logDiscr_22 j).1
  rw [← hfunImpl] at hArithmeticOrder hArithmeticOrder_3
  have hRangeEqInfinitePlace_2 : ∑ᶠ w, Real.log (subringInProof_25 w) = ((2 ^ m : ℕ) : ℝ) * X.integralIdentity E Φ v := by
    simp only [subringInProof_25, Real.log_pow]
    rw [EtaleCoordinates.integralIdentity, mul_finsum]
  have key := liftCondition_72 maximalIdealEqLog subringInProof_25 primesInProof_26 _ _ 1 θ hValuePos_26 hSupportEqSubset hArithmeticOrder hloc
  rw [hRangeEqInfinitePlace_2, hArithmeticOrder_3] at key
  have hLogEqBy_216 : ∑ j, ∑ᶠ w, Real.log (max 1 (elimPadicNorm w (X.z.val (t j)))) ≤ n * (η * J) := by
    calc _ ≤ ∑ _j : Fin n, η * J := Finset.sum_le_sum fun j _ => (logDiscr_22 j).2.trans (orderInProof_44 (i j))
      _ = n * (η * J) := by simp
  have hN : ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) ≤ G' g := by
    have h1 : r ^ m * k ^ n ≤ G' g :=
      (filterInProof_55.mulLeMax (i := 1) (filterInProof_55.derivIdealSheafIterate_pow_le (i := 0) (by simp; omega) (by simp; omega))
        (filterInProof_55.derivIdealSheafIterate_pow_le (i := 0) (by simp; omega) (by simp; omega))).trans (hlev 2 (by norm_num))
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast h1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e1 : (k : ℝ) * (1 + n * η) * J = k * J + k * (n * (η * J)) := by ring
  have hIntegralIdentityEqVleft : ∑ᶠ w, Real.log (X.matrixDet_6 E Φ' v w) = X.integralIdentity E Φ' v := rfl
  rw [hIntegralIdentityEqVleft] at key
  rw [e1, mul_sub]
  push_cast at key
  linarith [mul_le_mul_of_nonneg_left hLogEqBy_216 hk]

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
