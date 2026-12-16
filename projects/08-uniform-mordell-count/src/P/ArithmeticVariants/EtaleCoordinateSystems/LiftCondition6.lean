module
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition
public import P.EffectiveVojtaInequality.UltrafilterFrames.Valuation
public import P.EffectiveVojtaInequality.UltrafilterFrames.Trans
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Arithmetic.V.EffectiveForm Arithmetic.V.SpaceAnalyticAtCondition Arithmetic.V.SpaceAnalyticAtCondition.MatrixTranslateIsSymmPhaseCases Arithmetic.V.DerivationCharZeroTheory MvPolynomial MvPolynomialBoundedDegreeCondition
open Fintype (card)

namespace IsAlgClosedValuationSubringCondition_4

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, he⟩

variable {G : ℕ → ℕ} {E : FieldCharZeroCharZeroQuotData} {g : ℕ}

theorem algOfSize_22 (hG : ValuationCondition G) {i j : ℕ} {x : E.K} (hx : AlgOfSize (G^[i] g) E.y x) (hij : i ≤ j) :
    AlgOfSize (G^[j] g) E.y x :=
  algOfSize (hG.powLeSize hij le_rfl) hx

theorem sizeLeMax (hA : SizeCalculus.AlgOfSizeNatAbsCondition G) {i : ℕ} {a b : E.K} (ha : AlgOfSize (G^[i] g) E.y a)
    (hb : AlgOfSize (G^[i] g) E.y b) : AlgOfSize (G^[i + 1] g) E.y (a + b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).1

theorem sizeIdentity (hA : SizeCalculus.AlgOfSizeNatAbsCondition G) {i : ℕ} {a b : E.K} (ha : AlgOfSize (G^[i] g) E.y a)
    (hb : AlgOfSize (G^[i] g) E.y b) : AlgOfSize (G^[i + 1] g) E.y (a * b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).2.1

theorem sizeIdentity_2 (hA : SizeCalculus.AlgOfSizeNatAbsCondition G) {i : ℕ} {a : E.K} (ha : AlgOfSize (G^[i] g) E.y a) :
    AlgOfSize (G^[i + 1] g) E.y (-a) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.1

theorem algOfSize_80 (hA : SizeCalculus.AlgOfSizeNatAbsCondition G) {i : ℕ} {a : E.K} (ha : AlgOfSize (G^[i] g) E.y a) :
    AlgOfSize (G^[i + 1] g) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.2.1

theorem sizeIdentity_3 (hG : ValuationCondition G) (hA : SizeCalculus.AlgOfSizeNatAbsCondition G) {i : ℕ} {a b : E.K} (ha : AlgOfSize (G^[i] g) E.y a)
    (hb : AlgOfSize (G^[i] g) E.y b) : AlgOfSize (G^[i + 2] g) E.y (a - b) := by
  rw [sub_eq_add_neg]
  exact sizeLeMax hA (algOfSize_22 hG ha (Nat.le_succ i)) (sizeIdentity_2 hA hb)

theorem sizeEqValuationIdentity (hG : ValuationCondition G) (hA : SizeCalculus.AlgOfSizeNatAbsCondition G) {i : ℕ} {a b : E.K} (ha : AlgOfSize (G^[i] g) E.y a)
    (hb : AlgOfSize (G^[i] g) E.y b) : AlgOfSize (G^[i + 2] g) E.y (a / b) := by
  rw [div_eq_mul_inv]
  exact sizeIdentity hA (algOfSize_22 hG ha (Nat.le_succ i)) (algOfSize_80 hA hb)

theorem powEqToNat_5 {K : Type} [Field K] (u : K) (m : ℤ) : u ^ m = u ^ m.toNat / u ^ (-m).toNat := by
  rcases le_or_gt 0 m with hm | hm
  · have h1 : (-m).toNat = 0 := by omega
    rw [h1, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg hm]
  · have h1 : m.toNat = 0 := by omega
    rw [h1, pow_zero, one_div, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

theorem bindEqProd_2 {K : Type} [CommMonoid K] (R : Finset K) (e : K → ℕ) (h : K → K) :
    ((R.val.bind fun β => Multiset.replicate (e β) β).map h).prod = ∏ β ∈ R, h β ^ e β := by
  rw [Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  rw [Multiset.map_replicate, Multiset.prod_replicate]

theorem multisetLeCard {K : Type} (R : Finset K) (e : K → ℕ) (B : ℕ) (he : ∀ β ∈ R, e β ≤ B) :
    Multiset.card (R.val.bind fun β => Multiset.replicate (e β) β) ≤ R.card * B := by
  rw [Multiset.card_bind]
  simp only [Function.comp_def, Multiset.card_replicate]
  rw [← Finset.sum_eq_multiset_sum]
  simpa using Finset.sum_le_card_nsmul R e B he

theorem rMembership_24 {K : Type} {R : Finset K} {e : K → ℕ} {β : K}
    (h : β ∈ R.val.bind fun β => Multiset.replicate (e β) β) : β ∈ R := by
  obtain ⟨γ, hγ, hβ⟩ := Multiset.mem_bind.1 h
  rw [Multiset.eq_of_mem_replicate hβ]
  exact hγ

theorem algOfSizeMemToNat (hG : ValuationCondition G) (toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) {i : ℕ} (hi : 3 ≤ i) (a : E.K) (w : E.K → E.K)
    (R : Finset E.K) (n : E.K → ℤ) (ha : AlgOfSize (G^[i] g) E.y a) (h1 : AlgOfSize (G^[i] g) E.y 1)
    (hw : ∀ β ∈ R, AlgOfSize (G^[i] g) E.y (w β) ∧ w β ≠ 0) (hR : R.card ≤ G g)
    (hn : ∀ β ∈ R, (n β).natAbs ≤ G g) :
    AlgOfSize (G^[i + 1] g) E.y (a * (∏ β ∈ R, w β ^ (n β).toNat) / ∏ β ∈ R, w β ^ (-n β).toNat) := by
  classical
  let W : Option E.K → E.K := fun o => o.elim a fun z => if z ∈ R then w z else 1
  have hW : ∀ l, AlgOfSize (G^[i] g) E.y (W l) := by
    rintro (_ | z)
    · exact ha
    · by_cases hz : z ∈ R
      · simpa [W, hz] using (hw z hz).1
      · simpa [W, hz] using h1
  have hRLeG : R.card * G g ≤ G^[2] g := hG.mulLeMax (i := 1) hR le_rfl
  have hprodImpl : ∀ e : E.K → ℕ, (∀ β ∈ R, e β ≤ G g) →
      Bounded (G^[2] g) (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) := by
    intro e he
    refine boundedDegree hRLeG (boundedDegreeMembership_3 R _ fun β hβ => boundedDegree ?_ (boundedDegree_4 (boundedDegreeMvPolynomial (some β)) (e β)))
    simpa using he β hβ
  have hpos : ∀ β ∈ R, (n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have hneg : ∀ β ∈ R, (-n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have h3 : 1 + G^[2] g ≤ G^[i] g := by
    have h2 : 1 ≤ G^[2] g := by have := hG.addLeMax 2 g; omega
    exact (hG.add_memInProof h2 le_rfl).trans (hG.powLeSize hi le_rfl)
  have hnum : Bounded (G^[i] g) (X none * ∏ β ∈ R, X (some β) ^ (n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    boundedDegree h3 (boundedDegree_3 (boundedDegreeMvPolynomial none) (hprodImpl _ hpos))
  have hden : Bounded (G^[i] g) (∏ β ∈ R, X (some β) ^ (-n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    boundedDegree ((Nat.le_add_left _ 1).trans h3) (hprodImpl _ hneg)
  have hden0Impl : ∏ β ∈ R, w β ^ (-n β).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun β hβ => pow_ne_zero _ (hw β hβ).2
  have extInProof_6 : ∀ (e : E.K → ℕ), aeval W (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) =
      ∏ β ∈ R, w β ^ e β := by
    intro e
    rw [map_prod]
    refine Finset.prod_congr rfl fun β hβ => ?_
    simp [W, hβ]
  rw [Function.iterate_succ_apply']
  refine (toSInProof E (G^[i] g) (Option E.K)).1 W _ hW ⟨_, _, hnum, hden, ?_, ?_⟩
  · rw [extInProof_6]
    exact hden0Impl
  · rw [extInProof_6, map_mul, extInProof_6, aeval_X]
    simp only [W, Option.elim]
    field_simp

section Valuation
variable {M : Type} [Field M] {O : ValuationSubring M} {x a₀ : M}

theorem valuationIdentity_132 (s : Multiset M)
    (valuationAlgebraMap_5 : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    ∃ n ≤ Multiset.card s, O.valuation (s.map (x - ·)).prod =
      O.valuation (s.map (valuationInProof_42 O x a₀ 1)).prod * O.valuation (x - a₀) ^ n := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨n, hns, hn⟩ := ih fun c hc => valuationAlgebraMap_5 c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, hn, Multiset.card_cons]
    by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
    · refine ⟨n, hns.trans (Nat.le_succ _), ?_⟩
      rw [valuationEqSub_2 h, valuationIdentity_92 h]
      ac_rfl
    · refine ⟨n + 1, Nat.succ_le_succ hns, ?_⟩
      rw [valuationEqB h, valuationIdentity_83 (valuationAlgebraMap_5 a (Multiset.mem_cons_self a s)) h, map_one,
        one_mul, pow_succ]
      ac_rfl

end Valuation

theorem yEqOne_2 {Γ : Type*} [CommGroupWithZero Γ] {y δ : Γ} {n m B : ℕ} (hδ : δ ≠ 0)
    (hn : n ≤ B) (hm : m ≤ B) (h : y * δ ^ n = δ ^ m)
    (hNeInProof : ∀ k : ℕ, 0 < k → k ≤ B → δ ^ k ≠ y ∧ δ ^ k ≠ y⁻¹) : y = 1 := by
  rcases le_or_gt n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_comm (δ ^ n)] at h
    have hy : y = δ ^ k := mul_right_cancel₀ (pow_ne_zero n hδ) h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hy, hk, pow_zero]
    · exact absurd hy.symm (hNeInProof k hk (by omega)).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h' : y * δ ^ (k + 1) * δ ^ m = 1 * δ ^ m := by
      rw [one_mul, mul_assoc, ← pow_add]
      convert h using 3
      omega
    have h1 : y * δ ^ (k + 1) = 1 := mul_right_cancel₀ (pow_ne_zero m hδ) h'
    exact absurd (eq_inv_of_mul_eq_one_right h1) (hNeInProof (k + 1) k.succ_pos (by omega)).2

theorem powNeValuation (hG : ValuationCondition G) (hA : SizeCalculus.AlgOfSizeNatAbsCondition G) (hRoot : PolynomialCardCondition G) [IsAlgClosed E.K]
    (O : ValuationSubring E.K) (K₀ : IntermediateField ℚ E.K) [IsAlgClosed K₀] (hτ : card E.τ ≤ g)
    (h0 : AlgOfSize (G^[1] g) E.y 0) (h1 : AlgOfSize (G^[1] g) E.y 1) {f : E.K} (hfK : f ∈ K₀)
    (hfsImpl : AlgOfSize (G^[4] g) E.y f) {δ : O.ValueGroup}
    (hnone : ∀ z ∈ K₀, AlgOfSize (G^[7] g) E.y z → O.valuation z ≠ δ) (k : ℕ) (hk : 0 < k) (hKLePow : k ≤ G^[2] g) :
    δ ^ k ≠ O.valuation f ∧ δ ^ k ≠ (O.valuation f)⁻¹ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (⟨f, hfK⟩ : K₀) hk
  have hr' : (r : E.K) ^ k = f := by simpa using congrArg (fun t : K₀ => (t : E.K)) hr
  have hfnImpl : AlgOfSize (G^[5] g) E.y (-f) := sizeIdentity_2 hA hfsImpl
  have hrs : AlgOfSize (G^[6] g) E.y (r : E.K) := by
    rw [Function.iterate_succ_apply']
    refine hRoot E (G^[5] g) (Polynomial.X ^ k - Polynomial.C f) r ?_ (Polynomial.X_pow_sub_C_ne_zero hk f) ?_ ?_ ?_
    · exact hτ.trans (hG.bLePow 5 g)
    · rw [Polynomial.natDegree_X_pow_sub_C]
      exact hKLePow.trans (hG.powLeSize (by norm_num) le_rfl)
    · intro j
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with hjk hj0 hj0
      · omega
      · simpa using algOfSize_22 hG h1 (by norm_num : 1 ≤ 5)
      · simpa using hfnImpl
      · simpa using algOfSize_22 hG h0 (by norm_num : 1 ≤ 5)
    · simp [hr']
  constructor
  · intro heq
    refine hnone r r.2 (algOfSize_22 hG hrs (by norm_num)) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, hr', heq]
  · intro heq
    refine hnone (r : E.K)⁻¹ (inv_mem r.2) (algOfSize_80 hA hrs) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, inv_pow, hr', map_inv₀, heq]

end IsAlgClosedValuationSubringCondition_4

open IsAlgClosedValuationSubringCondition_4

theorem liftCondition_56 : LiftCondition_123 := by
  intro dual G G' hL logHeightInProof_12 hcardToFinset hRoot factor E _ O g γ _ c hc htrImpl strict D hD
  classical
  obtain ⟨hA, toSInProof, -⟩ := logHeightInProof_12
  have hG : ValuationCondition G := hL.1
  let K₀ : IntermediateField ℚ E.K := intermediateFieldInProof_56 (gen (c ∘ some))
  have : IsAlgClosed K₀ := isAlgClosedIntermediateField _
  have hτ : card E.τ ≤ g := hc.1
  have hxs : AlgOfSize g E.y (c none) := hc.2.2 none
  have h0 : AlgOfSize (G^[1] g) E.y 0 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 0 (by simp)
  have h1 : AlgOfSize (G^[1] g) E.y 1 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  have hxK : c none ∉ K₀ := fun h => htrImpl (intermediateFieldIffIsAlgebraic_3.1 h)
  obtain ⟨IsHomogeneousCondition, hAddMulLeftLeft, hOneIdentityDual⟩ := oneIdentity_46 dual K₀ fun h => hxK (fMemW K₀ h)
  have hxa : ∀ a ∈ K₀, c none - a ≠ 0 := fun a ha h => hxK (sub_eq_zero.1 h ▸ ha)
  have hfin : {z | z ∈ K₀ ∧ AlgOfSize (G^[1] g) E.y z}.Finite :=
    (hcardToFinset E (G g) (hτ.trans (hG.bLePow 1 g))).1.subset fun z hz => hz.2
  obtain ⟨a₀, ⟨hHnone_5, hHnone_4⟩, ha₀⟩ :=
    Set.exists_min_image _ (fun z => O.valuation (c none - z)) hfin ⟨0, zero_mem _, h0⟩
  have hOneLeMul_7 : O.valuation (c none - a₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (hxa a₀ hHnone_5)
  obtain ⟨b, hValueEqZero_18, hbs, hb0Impl, hnoneInProof_2⟩ : ∃ b ∈ K₀, AlgOfSize (G^[7] g) E.y b ∧ b ≠ 0 ∧
      (O.valuation b = O.valuation (c none - a₀) ∨
        (b = 1 ∧ ∀ z ∈ K₀, AlgOfSize (G^[7] g) E.y z → O.valuation z ≠ O.valuation (c none - a₀))) := by
    by_cases hex : ∃ z ∈ K₀, AlgOfSize (G^[7] g) E.y z ∧ O.valuation z = O.valuation (c none - a₀)
    · obtain ⟨z, hAdjoinMembership_2, hzs, hzvImpl⟩ := hex
      refine ⟨z, hAdjoinMembership_2, hzs, fun h => hOneLeMul_7 ?_, Or.inl hzvImpl⟩
      rw [← hzvImpl, h, map_zero]
    · push Not at hex
      exact ⟨1, one_mem _, algOfSize_22 hG h1 (by norm_num), one_ne_zero, Or.inr ⟨rfl, hex⟩⟩
  obtain ⟨D', hOrder_2, hPowEqPowBound_5⟩ : ∃ D' : Derivation ℚ E.K E.K, (∀ z ∈ K₀, D' z = D z) ∧
      D' (c none) = D a₀ + (c none - a₀) * (D b / b) :=
    ⟨D + (D a₀ + (c none - a₀) * (D b / b) - D (c none)) • IsHomogeneousCondition, fun z hz => by simp [hAddMulLeftLeft z hz],
      by simp [hOneIdentityDual]⟩
  rw [← hOrder_2 a₀ hHnone_5, ← hOrder_2 b hValueEqZero_18] at hPowEqPowBound_5
  have hMonoIdentity_24 : ∀ z ∈ K₀, AlgOfSize (G^[9] g) E.y z → ValuationStrictCondition O strict D' z := by
    intro z hz hzs
    unfold ValuationStrictCondition
    rw [hOrder_2 z hz]
    exact hD z (intermediateFieldIffIsAlgebraic_3.1 hz) (algOfSize (hL.le le_rfl (by norm_num)) hzs)
  refine ⟨D', fun z hz => hOrder_2 z (kLeIntermediateField _ hz), fun f hf hfsImpl => ?_⟩
  by_cases rEqZero : f = 0
  · subst rEqZero
    simp [ValuationStrictCondition]
  obtain ⟨a, R, n, hfac, hFactor_6, hasImpl, haK, hRK⟩ := factor E g γ c f hc hf rEqZero hfsImpl
  have hHnone_2 : a ∈ K₀ := intermediateFieldIffIsAlgebraic_3.2 haK
  have hHnone_3 : ∀ β ∈ R, β ∈ K₀ := fun β hβ => intermediateFieldIffIsAlgebraic_3.2 (hRK β hβ).1
  have hn : ∀ β ∈ R, (n β).natAbs ≤ G g := fun β hβ => (hRK β hβ).2
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact rEqZero (by rw [hfac, zero_mul])
  have hAlgOfSizeEqSizeIdentity : ∀ β ∈ R, AlgOfSize (G^[3] g) E.y (a₀ - β) := fun β hβ => sizeIdentity_3 hG hA hHnone_4 (hFactor_6.2 β hβ)
  let P : Multiset E.K := R.val.bind fun β => Multiset.replicate (n β).toNat β
  let Q : Multiset E.K := R.val.bind fun β => Multiset.replicate (-n β).toNat β
  have hPR : ∀ β ∈ P + Q, β ∈ R := fun β hβ => (Multiset.mem_add.1 hβ).elim rMembership_24 rMembership_24
  have hprodImpl : ∀ h : E.K → E.K, a * (P.map h).prod / (Q.map h).prod =
      a * (∏ β ∈ R, h β ^ (n β).toNat) / ∏ β ∈ R, h β ^ (-n β).toNat := fun h => by
    rw [bindEqProd_2, bindEqProd_2]
  have hCardIdentity_6 : Multiset.card P ≤ G^[2] g :=
    (multisetLeCard R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.mulLeMax (i := 1) hFactor_6.1 le_rfl)
  have hCardEqBy_21 : Multiset.card Q ≤ G^[2] g :=
    (multisetLeCard R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.mulLeMax (i := 1) hFactor_6.1 le_rfl)
  have hf' : f = a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod := by
    rw [hprodImpl, hfac, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl fun β _ => powEqToNat_5 _ _
  have valuationAlgebraMap_5 : ∀ β ∈ P + Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) := fun β hβ =>
    ha₀ β ⟨hHnone_3 β (hPR β hβ), hFactor_6.2 β (hPR β hβ)⟩
  have hnPImpl : ∀ β ∈ P, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => valuationAlgebraMap_5 β (Multiset.mem_add.2 (Or.inl hβ))
  have hNLeQ : ∀ β ∈ Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => valuationAlgebraMap_5 β (Multiset.mem_add.2 (Or.inr hβ))
  have hValuationEqBy_33 : ∀ β ∈ R, valuationInProof_42 O (c none) a₀ b β ∈ K₀ := by
    intro β hβ
    unfold valuationInProof_42
    split_ifs
    · exact sub_mem hHnone_5 (hHnone_3 β hβ)
    · exact hValueEqZero_18
  have hProdMembership_3 : a * (P.map (valuationInProof_42 O (c none) a₀ b)).prod / (Q.map (valuationInProof_42 O (c none) a₀ b)).prod ∈
      K₀ := by
    rw [hprodImpl]
    exact div_mem (mul_mem hHnone_2 (prod_mem fun β hβ => pow_mem (hValuationEqBy_33 β hβ) _))
      (prod_mem fun β hβ => pow_mem (hValuationEqBy_33 β hβ) _)
  have submoduleSpanInProof_56 : AlgOfSize (G^[8] g) E.y
      (a * (P.map (valuationInProof_42 O (c none) a₀ b)).prod / (Q.map (valuationInProof_42 O (c none) a₀ b)).prod) := by
    rw [hprodImpl]
    refine algOfSizeMemToNat hG toSInProof (i := 7) (by norm_num) a _ R n (algOfSize_22 (i := 1) hG hasImpl (by norm_num))
      (algOfSize_22 hG h1 (by norm_num)) (fun β hβ => ⟨?_, valuationNeZero_3 hb0Impl β⟩) hFactor_6.1 hn
    unfold valuationInProof_42
    split_ifs
    · exact algOfSize_22 hG (hAlgOfSizeEqSizeIdentity β hβ) (by norm_num)
    · exact hbs
  rw [hf']
  refine strictProd strict D' hb0Impl ha0 hPowEqPowBound_5 (fun β hβ => hxa β (hHnone_3 β (hPR β hβ))) valuationAlgebraMap_5
    (fun β hβ => hMonoIdentity_24 _ (div_mem (sub_mem hHnone_5 (hHnone_3 β (hPR β hβ))) hValueEqZero_18)
      (sizeEqValuationIdentity hG hA (algOfSize_22 hG (hAlgOfSizeEqSizeIdentity β (hPR β hβ)) (by norm_num)) hbs)) ?_ ?_
    (hMonoIdentity_24 _ hProdMembership_3 (algOfSize_22 hG submoduleSpanInProof_56 (by norm_num)))
  · intro β hβ heq
    rcases hnoneInProof_2 with hvb | ⟨rfl, hnone⟩
    · rw [map_div₀, heq, hvb, div_self hOneLeMul_7]
    · exact absurd heq (hnone _ (sub_mem hHnone_5 (hHnone_3 β (hPR β hβ)))
        (algOfSize_22 hG (hAlgOfSizeEqSizeIdentity β (hPR β hβ)) (by norm_num)))
  · rcases hnoneInProof_2 with hvb | ⟨rfl, hnone⟩
    · have hvImpl : O.valuation (a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod) =
          O.valuation (a * (P.map (valuationInProof_42 O (c none) a₀ b)).prod /
            (Q.map (valuationInProof_42 O (c none) a₀ b)).prod) := by
        rw [map_div₀, map_mul, map_div₀, map_mul, valuationIdentity_86 hvb _ hnPImpl, valuationIdentity_86 hvb _ hNLeQ]
      exact fun h => hvImpl ▸ h
    · intro hv1
      obtain ⟨m₁, hm₁, hn₁⟩ := valuationIdentity_132 P hnPImpl
      obtain ⟨m₂, hm₂, hn₂⟩ := valuationIdentity_132 Q hNLeQ
      have hWLePow : O.valuation (Q.map (valuationInProof_42 O (c none) a₀ 1)).prod ≠ 0 := by
        refine (Valuation.ne_zero_iff _).2 fun h => ?_
        obtain ⟨β, -, h0Impl⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
        exact valuationNeZero_3 one_ne_zero β h0Impl
      have hSBound_4 : AlgOfSize (G^[4] g) E.y
          (a * (P.map (valuationInProof_42 O (c none) a₀ 1)).prod / (Q.map (valuationInProof_42 O (c none) a₀ 1)).prod) := by
        rw [hprodImpl]
        refine algOfSizeMemToNat hG toSInProof (i := 3) le_rfl a _ R n (algOfSize_22 (i := 1) hG hasImpl (by norm_num))
          (algOfSize_22 hG h1 (by norm_num)) (fun β hβ => ⟨?_, valuationNeZero_3 one_ne_zero β⟩) hFactor_6.1 hn
        unfold valuationInProof_42
        split_ifs
        · exact hAlgOfSizeEqSizeIdentity β hβ
        · exact algOfSize_22 hG h1 (by norm_num)
      refine yEqOne_2 (B := G^[2] g) hOneLeMul_7 (hm₁.trans hCardIdentity_6) (hm₂.trans hCardEqBy_21) ?_
        fun k hk hKLePow => powNeValuation hG hA hRoot O K₀ hτ h0 h1 hProdMembership_3 hSBound_4 hnone k hk hKLePow
      rw [map_div₀, map_mul, hn₁, hn₂, div_eq_one_iff_eq (mul_ne_zero hWLePow (pow_ne_zero _ hOneLeMul_7))] at hv1
      rw [map_div₀, map_mul, div_mul_eq_mul_div, div_eq_iff hWLePow, mul_assoc, hv1, mul_comm]

end Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
