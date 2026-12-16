module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionCondition
public import P.EffectiveVojtaInequality.UltrafilterFrames.FinsetSumDerivationApply
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section

namespace Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix.EtaleCoordinatesPrimesCondition
open AbcStatement MvPolynomial Matrix Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix.NumNatCastDvdOfOneLePadicValNatTheory
open Fintype (card)

section Values
variable {K : Type} [Field K] (z : PointImpl K ℚ)

theorem pointEq {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [PointImpl.val, hx]

theorem addNePadicValRat {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (add_mem hx hy), ← map_add]
  rfl

theorem algebraMapInProof_2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (mul_mem hx hy), ← map_mul]
  rfl

theorem valuationBound_11 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (sub_mem hx hy), ← map_sub]
  rfl

theorem padicValIntIdentity (k : ℤ) : z.val (k : K) = k := by
  rw [pointEq z (intCast_mem _ k)]
  have h : (⟨(k : K), intCast_mem _ k⟩ : z.A) = (k : z.A) := Subtype.ext (by simp)
  rw [h, map_intCast]

theorem valueEqZero_2 : z.val (0 : K) = 0 := by simpa using padicValIntIdentity z 0

theorem valuationEqOne : z.val (1 : K) = 1 := by simpa using padicValIntIdentity z 1

theorem eqOrNeInvZeroEq (hl : SubmonoidEtaleCoordinatesIsOpenData z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) :
    x⁻¹ ∈ z.A ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hi := hl x hx h
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h (valueEqZero_2 z)
  refine ⟨hi, eq_inv_of_mul_eq_one_right ?_⟩
  rw [← algebraMapInProof_2 z hx hi, mul_inv_cancel₀ hx0, valuationEqOne]

theorem mvPolynomialIdentity_17 (hl : SubmonoidEtaleCoordinatesIsOpenData z) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    x / y ∈ z.A ∧ z.val (x / y) = z.val x / z.val y := by
  obtain ⟨hi, hvImpl⟩ := eqOrNeInvZeroEq z hl hy h
  rw [div_eq_mul_inv, div_eq_mul_inv, ← hvImpl]
  exact ⟨mul_mem hx hi, algebraMapInProof_2 z hx hi⟩

theorem valuationIdentity_22 (hl : SubmonoidEtaleCoordinatesIsOpenData z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) (k : ℤ) :
    x ^ k ∈ z.A ∧ z.val (x ^ k) = z.val x ^ k := by
  have hpowImpl : ∀ n : ℕ, x ^ n ∈ z.A ∧ z.val (x ^ n) = z.val x ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by simp, by simpa using valuationEqOne z⟩
    | succ n ih => exact ⟨by simpa [pow_succ] using mul_mem ih.1 hx,
          by rw [pow_succ, algebraMapInProof_2 z ih.1 hx, ih.2, pow_succ]⟩
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hpowImpl n
  · have hn : z.val (x ^ n) ≠ 0 := by rw [(hpowImpl n).2]; exact pow_ne_zero n h
    obtain ⟨hi, hvImpl⟩ := eqOrNeInvZeroEq z hl (hpowImpl n).1 hn
    rw [_root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_natCast, ← (hpowImpl n).2]
    exact ⟨hi, hvImpl⟩

end Values

section PairFilterLogUpdateCommData
variable {G : ℕ → ℕ}

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨P, hP, hb, he⟩ := h
  exact ⟨P, hP, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

theorem sizeBound_2 {X : EtaleCoordinates} {g g' : ℕ} (h : X.CardNatAbsCondition g) (hg : g ≤ g') : X.CardNatAbsCondition g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => algOfSize (h.size.1 j) hg,
    fun l => algOfSize (h.size.2.1 l) hg, fun i => algOfSize (h.size.2.2 i) hg⟩

def indepInProof_4 (X : EtaleCoordinates) (h : AlgebraicIndependent ℚ X.y) : FieldCharZeroCharZeroQuotData :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := h }

theorem algOfSize_98 (sz : SizeCalculus.ModelCondition G) {X : EtaleCoordinates} {g : ℕ} (hX : X.CardNatAbsCondition g) {x : X.K} (hx : AlgOfSize g X.y x)
    (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : AlgOfSize (G g) X.y (m : X.K) :=
  (sz.1 (indepInProof_4 X hX.indep) g x x hx hx).2.2.2.2.2 m hm

theorem algOfSize_24 (sz : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) {X : EtaleCoordinates} {g : ℕ} (hX : X.CardNatAbsCondition g) {a b : X.K}
    (ha : AlgOfSize g X.y a) (hb : AlgOfSize g X.y b) : AlgOfSize (G (G g)) X.y (a / b) := by
  have hi := (sz.1 (indepInProof_4 X hX.indep) g b b hb hb).2.2.2.1
  have ha' := algOfSize ha (hG.valuationStrictBound_2 g).le
  rw [div_eq_mul_inv]
  exact (sz.1 (indepInProof_4 X (hX.indep)) (G g) a b⁻¹ ha' hi).2.1

theorem algOfSize_77 (sz : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) {X : EtaleCoordinates} {g : ℕ} (hX : X.CardNatAbsCondition g) {a : X.K}
    (ha : AlgOfSize g X.y a) : AlgOfSize (G (G g)) X.y (1 + a) := by
  have h1 := algOfSize_98 sz hX ha 1 (by simpa using Nat.one_le_two_pow)
  have ha' := algOfSize ha (hG.valuationStrictBound_2 g).le
  have h := (sz.1 (indepInProof_4 X hX.indep) (G g) _ a h1 ha').1
  rw [Int.cast_one] at h
  exact h

theorem algOfSize_13 (sz : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) {X : EtaleCoordinates} {g : ℕ} (hX : X.CardNatAbsCondition g) (a : Fin X.s) {x : X.K}
    (hx : AlgOfSize g X.y x) : AlgOfSize (G (G g)) X.y (X.D a x) := by
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g := by
    have := hX.card_le
    omega
  have hDerivativeIdentity_2 := (hG.valuationStrictBound_2 g).le
  refine (sz.2.2.2.2.2.2.2.1 (indepInProof_4 X hX.indep) (G g) (X.D a) x ⟨hcard.trans hDerivativeIdentity_2, hcard.trans hDerivativeIdentity_2, fun i => ?_⟩
    (algOfSize hx hDerivativeIdentity_2))
  rcases i with k | t
  · have hc : X.c (X.j k) ∈ X.κ := by
      rw [hX.base]
      exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩
    have h0 : X.D a (X.y (.inl k)) = ((0 : ℤ) : X.K) := by
      simpa [EtaleCoordinates.y] using X.vertical a _ hc
    show AlgOfSize (G g) X.y (X.D a (X.y (.inl k)))
    rw [h0]
    exact algOfSize_98 sz hX hx 0 (by simp)
  · have h1 : X.D a (X.y (.inr t)) = ((if a = t then 1 else 0 : ℤ) : X.K) := by
      simp only [EtaleCoordinates.y, Sum.elim_inr, X.dual]
      split_ifs <;> simp
    show AlgOfSize (G g) X.y (X.D a (X.y (.inr t)))
    rw [h1]
    exact algOfSize_98 sz hX hx _ (by split_ifs <;> simp [Nat.one_le_two_pow])

theorem algOfSize_20 (sz : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) {X : EtaleCoordinates} {g : ℕ} (hX : X.CardNatAbsCondition g) (a : Fin X.s) {x : X.K}
    (hx : AlgOfSize g X.y x) : AlgOfSize (G^[4] g) X.y (X.D a x / x) :=
  algOfSize_24 sz hG (sizeBound_2 hX ((hG.valuationStrictBound_2 g).le.trans (hG.valuationStrictBound_2 (G g)).le)) (algOfSize_13 sz hG hX a hx)
    (algOfSize hx ((hG.valuationStrictBound_2 g).le.trans (hG.valuationStrictBound_2 (G g)).le))

theorem boundedDegreeDegree {σ : Type} {g : ℕ} (s : σ →₀ ℕ) (hs : (monomial s (1 : ℤ)).totalDegree ≤ g) :
    Bounded g (monomial s (1 : ℤ)) :=
  ⟨hs, by
    classical
    simp [support_monomial, coeff_monomial, Nat.one_le_two_pow]⟩

theorem algOfSize_63 (sz : SizeCalculus.ModelCondition G) {X : EtaleCoordinates} {g : ℕ} (hX : X.CardNatAbsCondition g) {f y : X.K} (hf : AlgOfSize g X.y f)
    (hy : AlgOfSize g X.y y) (hy0 : y ≠ 0) (k : ℤ) (hk : k.natAbs + 1 ≤ g) : AlgOfSize (G g) X.y (f / y ^ k) := by
  have hq : QuotOfSize g ![f, y] (f / y ^ k) := by
    refine ⟨MvPolynomial.X 0 * MvPolynomial.X 1 ^ (-k).toNat, MvPolynomial.X 1 ^ k.toNat, ?_, ?_,
      ?_, ?_⟩
    · rw [X_pow_eq_monomial, MvPolynomial.X, monomial_mul_monomial, one_mul]
      refine boundedDegreeDegree _ ?_
      rw [← one_mul (1 : ℤ), ← monomial_mul_monomial, ← MvPolynomial.X, ← X_pow_eq_monomial]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X_pow]
      omega
    · rw [X_pow_eq_monomial]
      refine boundedDegreeDegree _ ?_
      rw [← X_pow_eq_monomial, totalDegree_X_pow]
      omega
    · show aeval ![f, y] (MvPolynomial.X 1 ^ k.toNat) ≠ 0
      rw [map_pow, aeval_X]
      exact pow_ne_zero _ hy0
    · have hk' : y ^ k = y ^ k.toNat / y ^ (-k).toNat := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hy0]
        congr 1
        omega
      have he : aeval ![f, y] (MvPolynomial.X 1 ^ k.toNat : MvPolynomial (Fin 2) ℤ) * (f / y ^ k) =
          aeval ![f, y] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (-k).toNat : MvPolynomial (Fin 2) ℤ) := by
        rw [map_mul, map_pow, map_pow, aeval_X, aeval_X]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hk']
        field_simp
      exact he
  exact (sz.2.1 (indepInProof_4 X hX.indep) g (Fin 2)).1 ![f, y] _ (Fin.forall_fin_two.2 ⟨hf, hy⟩) hq

end PairFilterLogUpdateCommData

section TruncCarrier

def surjectiveIffValuation {s s' : ℕ} (e : Fin s ↪ Fin s') : Matrix (Fin s') (Fin s) ℚ := Matrix.of fun b a => if b = e a then 1 else 0

theorem mulEqOne_94 {s s' : ℕ} (e : Fin s ↪ Fin s') : (surjectiveIffValuation e)ᵀ * surjectiveIffValuation e = 1 := by
  ext a c
  simp [surjectiveIffValuation, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]
  split_ifs <;> simp_all

theorem rowIdentity_15 (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) {X X' : EtaleCoordinates} (ε : X.EtaleCoordinatesCoordConstPrimesData X') (f : X.K)
    (hf : ∀ a, X.D a f / f ∈ X.z.A) : X'.row X'.D (ε.j f) = surjectiveIffValuation ε.e *ᵥ X.row X.D f := by
  funext b
  have chain := coeffIdentity_100 ext X.κ X'.κ X.T X.basis X.D X.vertical X.dual ε.j ε.const (X'.D b) (X'.vertical b) f
  simp only [← ε.coord, X'.dual] at chain
  simp only [EtaleCoordinates.row, mulVec, dotProduct, surjectiveIffValuation, Matrix.of_apply]
  by_cases hb : ∃ a, b = ε.e a
  · obtain ⟨a, rfl⟩ := hb
    have hs : ∀ {M : Type} [Semiring M] (v : Fin X.s → M), ∑ a', (if ε.e a = ε.e a' then (1 : M) else 0) * v a' = v a :=
      fun v => by simp [ε.e.injective.eq_iff]
    rw [hs, chain, hs, ← map_div₀, (ε.val _ (hf a)).2]
  · simp only [not_exists] at hb
    have hs : ∀ {M : Type} [Semiring M] (v : Fin X.s → M), ∑ a', (if b = ε.e a' then (1 : M) else 0) * v a' = 0 :=
      fun v => Finset.sum_eq_zero fun a' _ => by simp [hb a']
    rw [hs, chain, hs, zero_div, valueEqZero_2]

theorem powerSeriesIdentity_2 {s s' : ℕ} (ι : Fin s ↪ Fin s') (e' : Matrix (Fin s') (Fin s') ℚ) (heImpl : e'.det ≠ 0) :
    ∃ (e : Matrix (Fin s) (Fin s) ℚ) (σ : Fin s → Fin s'), e.det ≠ 0 ∧
      ∀ v : Fin s → ℚ, ∀ a, (e *ᵥ v) a = (e' *ᵥ (surjectiveIffValuation ι *ᵥ v)) (σ a) := by
  obtain ⟨σ, hσ⟩ := injectiveNeZero (e' * surjectiveIffValuation ι) ((surjectiveIffValuation ι)ᵀ * e'⁻¹) (by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 heImpl), mulEqOne_94])
  exact ⟨_, σ, hσ, fun v a => by rw [Matrix.mulVec_mulVec]; rfl⟩

end TruncCarrier

section Bounds
variable {G G₁ H G' : ℕ → ℕ}

theorem powBoundInProof_974 (hA : LiftCondition_17 G G₁ H G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  ((hA.1.1.powLeSize hi le_rfl).trans ((hA.1.2 b).trans (hA.2.1 b))).trans
    (Lift.le hA.2.2 (i := 1) le_rfl (by norm_num))

theorem logBound_6 (hA : LiftCondition_17 G G₁ H G') (g : ℕ) : 4 * g * (g + 1) * G g + 1 + 1 ≤ H^[7] g := by
  have hH := hA.2.2.1
  have hGH : G g ≤ H^[2] g := ((hA.1.1.powLeSize (i := 1) (j := 99) (by norm_num) le_rfl).trans
    ((hA.1.2 g).trans (hA.2.1 g))).trans (hH.powLeSize (i := 1) (j := 2) (by norm_num) le_rfl)
  have h4 : 4 ≤ H^[2] g := (by norm_num : 4 ≤ 1000).trans (hH.powBoundInProof_7 g)
  have hg1 : g + 1 ≤ H^[2] g := (hH.valuationStrictBound_2 g).trans_le (hH.powLeSize (i := 1) (j := 2) (by norm_num) le_rfl)
  have one : ∀ i, 1 ≤ i → 1 ≤ H^[i] g := fun i hi => le_trans (by omega) (hH.addLeMax i g)
  have a1 := hH.mulLeMax h4 (hH.up (i := 0) (j := 2) le_rfl (by norm_num))
  have a2 := hH.mulLeMax a1 (hH.up hg1 (by norm_num : 2 ≤ 3))
  have a3 := hH.mulLeMax a2 (hH.up hGH (by norm_num : 2 ≤ 4))
  exact hH.add_memInProof (hH.add_memInProof a3 (one 5 (by norm_num))) (one 6 (by norm_num))

theorem finsuppLeCard (hG : ValuationCondition G) {c R b : ℕ} (hc : c ≤ b) (hR : R ≤ b) : 1 + c * (R + R + 1) ≤ G^[4] b := by
  have one : ∀ i, 1 ≤ i → 1 ≤ G^[i] b := fun i hi => le_trans (by omega) (hG.addLeMax i b)
  have a1 := hG.add_memInProof (i := 0) hR hR
  have a2 := hG.add_memInProof a1 (one 1 le_rfl)
  have a3 := hG.mulLeMax (hG.up (i := 0) (j := 2) hc (by norm_num)) a2
  exact hG.add_memInProof (one 3 (by norm_num)) a3

end Bounds

end Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix.EtaleCoordinatesPrimesCondition

namespace Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
open AbcStatement Matrix Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix
open Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix.NumNatCastDvdOfOneLePadicValNatTheory EtaleCoordinatesPrimesCondition

theorem liftCondition_65 : LiftCondition_43 := by
  intro mono ext _ level G G₁ H G' hA sz values free adj X E Φ g J hD hΦ h0
  classical
  have hG : ValuationCondition G := hA.1.1
  have hH : ValuationCondition H := hA.2.2.1
  have hJImpl : 0 ≤ J := by
    obtain ⟨g', -, hs, -⟩ := hD.2.2
    exact (Nat.cast_nonneg _).trans hs.1
  have hMvPolynomialEqDegree : X.DisjointSubgroupEquivCondition G (G g) J := mono G G' X g (G g) 1 J hG (hG.valuationStrictBound_2 g).le le_rfl
        (fun b _ => powBoundInProof_974 hA (by norm_num) b) hD
  have hMulLeMulLeftIdentity : X.DisjointSubgroupEquivCondition G (G^[4] g) J :=
    mono G G' X g (G^[4] g) 4 J hG (hG.bLePow 4 g) le_rfl (fun b _ => powBoundInProof_974 hA (by norm_num) b) hD
  have isOfFinAddOrderInProof_5 := (values X (G g) J).1 hMvPolynomialEqDegree
  have hvalImpl := (values X g J).2 ⟨hD.1, hD.2.1, isOfFinAddOrderInProof_5.2.2.1, isOfFinAddOrderInProof_5.2.2.2⟩
  have modInProof : ∀ x, AlgOfSize (G^[4] g) X.y x → x ∈ X.z.A := ((values X (G^[4] g) J).1 hMulLeMulLeftIdentity).2.2.2
  have heightLeFinrank : ∀ f ∈ Φ, AlgOfSize g X.y f := hΦ.2
  have hByIdentity_34 : ∀ f ∈ Φ, f ∈ X.z.A := fun f hf => modInProof f (algOfSize (heightLeFinrank f hf) (hG.bLePow 4 g))
  have hValues_3 : ∀ f ∈ Φ, ∀ a, X.D a f / f ∈ X.z.A := fun f hf a => modInProof _ (algOfSize_20 sz hG hD.1 a (heightLeFinrank f hf))
  have hNeInProof : ∀ f : Φ, X.z.val f ≠ 0 := fun f => (hvalImpl f (heightLeFinrank f f.2)).1 (h0 f f.2)
  have hFinrankIdentity : ∑ f : Φ, ht (X.z.val f) ≤ g * G g * J := by
    calc ∑ f : Φ, ht (X.z.val f) ≤ ∑ _f : Φ, (G g * J : ℝ) := Finset.sum_le_sum fun f _ => (hvalImpl f (heightLeFinrank f f.2)).2.1
      _ = Φ.card * (G g * J) := by simp
      _ ≤ g * (G g * J) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hΦ.1) (mul_nonneg (Nat.cast_nonneg _) hJImpl)
      _ = g * G g * J := by ring
  obtain ⟨u, B, hu, hB⟩ := logBound_196 (4 * g * (g + 1) * G g + 1) fun f : Φ => X.z.val f
  obtain ⟨logNumberField_4, hHgood_9, hgood⟩ := hB hNeInProof
  have hB2 : 2 * (g + 1) * eNNRealLeMetric B ≤ J := by
    have hm0 : 0 ≤ eNNRealLeMetric B := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
    have h1 : ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * eNNRealLeMetric B ≤ 2 * (g * G g * J) := hHgood_9.trans (by linarith)
    push_cast at h1
    have h2 : ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * (2 * (g + 1) * eNNRealLeMetric B) ≤
        ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * J := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (g + 1))]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have factorialInProof_189 := logBound_6 hA g
  have hMvPolynomialNeMulNeZero_2 : X.DisjointSubgroupEquivCondition H (H^[7] g) J :=
    mono H G' X g (H^[7] g) 7 J hH (hH.bLePow 7 g) le_rfl (fun b _ => Lift.le hA.2.2 le_rfl (by norm_num)) hD
  have hut : ht ((u : ℕ) : ℚ) ≤ (H^[7] g : ℕ) * J := by
    rw [logBound_29 hu]
    have h2 : 2 * g * G g ≤ 4 * g * (g + 1) * G g := by nlinarith [Nat.zero_le (g * G g)]
    have h4 : 4 * g * (g + 1) * G g ≤ H^[7] g := by omega
    have h3 : ((2 * g * G g : ℕ) : ℝ) ≤ (H^[7] g : ℕ) := by exact_mod_cast h2.trans h4
    push_cast at h3
    nlinarith [mul_le_mul_of_nonneg_right h3 hJImpl]
  obtain ⟨X', ε, g₂, ⟨a₀, hva, -⟩, hAddBoundIdentity_3, -, hD'⟩ :=
    adj X (H^[7] g) J Unit (fun _ => ((u : ℕ) : ℚ)) (by rw [Fintype.card_unit]; omega) (fun _ => hut) hMvPolynomialNeMulNeZero_2
  have hAddEqBy_12 : g ≤ g₂ := (hH.bLePow 7 g).trans hAddBoundIdentity_3
  have hX' : X'.CardNatAbsCondition g₂ := hD'.1
  have hAlgOfSizeEqHX : AlgOfSize g₂ X'.y (X'.w (a₀ ())) := hX'.size.2.1 _
  have hyv : X'.z.val (X'.w (a₀ ())) = u := hva ()
  have hu0 : ((u : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have hy0 : X'.w (a₀ ()) ≠ 0 := fun h => by rw [h, valueEqZero_2] at hyv; exact hu0 hyv.symm
  have hAlgOfSizeEqSize_3 : ∀ f ∈ Φ, AlgOfSize g₂ X'.y (ε.j f) := fun f hf => algOfSize (ε.size g f (heightLeFinrank f hf)) hAddEqBy_12
  set y := X'.w (a₀ ()) with hy
  set R := 4 * g * (g + 1) * G g + 1 with hR
  set S : Finset X'.K := insert (1 + y)
    ((Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R).image fun p : Φ × ℤ => ε.j p.1 / y ^ p.2) with hS
  have naturalInProof_44 : FormsNcardCondition (G^[6] g₂) X'.y S := by
    refine ⟨?_, fun x hx => ?_⟩
    · have hc : (Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R : Finset (Φ × ℤ)).card = Φ.card * (R + R + 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_coe, Int.card_Icc]
        congr 1
        omega
      have hcnt := finsuppLeCard hG (hΦ.1.trans hAddEqBy_12) (by omega : R ≤ g₂)
      calc S.card ≤ _ + 1 := Finset.card_insert_le _ _
        _ ≤ Φ.card * (R + R + 1) + 1 := by rw [← hc]; exact Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ G^[4] g₂ := by omega
        _ ≤ G^[6] g₂ := hG.powLeSize (by norm_num) le_rfl
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact algOfSize (algOfSize_77 sz hG hX' hAlgOfSizeEqHX) (hG.powLeSize (i := 2) (j := 6) (by norm_num) le_rfl)
      · obtain ⟨⟨f, k⟩, hk, rfl⟩ := Finset.mem_image.1 hx
        have hk' := Finset.mem_Icc.1 (Finset.mem_product.1 hk).2
        exact algOfSize (algOfSize_63 sz hX' (hAlgOfSizeEqSize_3 f f.2) hAlgOfSizeEqHX hy0 k (by omega))
          (hG.powLeSize (i := 1) (j := 6) (by norm_num) le_rfl)
  have hg₃ : 4 * G^[6] g₂ + 2 ≤ G^[9] g₂ := by
    have h4 : 4 ≤ G^[7] g₂ := (by norm_num : 4 ≤ 1000).trans
      ((hG.powBoundInProof_7 g₂).trans (hG.powLeSize (by norm_num) le_rfl))
    have a1 := hG.mulLeMax h4 (hG.up (i := 6) (j := 7) le_rfl (by norm_num))
    exact hG.add_memInProof a1 (le_trans (by norm_num) (hG.addLeMax 8 g₂))
  have hD'' : X'.DisjointSubgroupEquivCondition G (4 * G^[6] g₂ + 2) J := mono G G₁ X' g₂ _ 9 J hG
    ((hG.bLePow 6 g₂).trans (by omega)) hg₃ (fun b _ => (hG.powLeSize (by norm_num) le_rfl).trans (hA.1.2 b)) hD'
  obtain ⟨Φ', hlev, hsub⟩ := level X' (G^[6] g₂) S (sizeBound_2 hX' (hG.bLePow 6 g₂)) naturalInProof_44
  obtain ⟨e', heImpl, hEqInProof_42⟩ := free X' (E ∪ B) Φ' _ J trivial hD'' hlev
  have hA' : ∀ x, AlgOfSize (4 * G^[6] g₂ + 2) X'.y x → x ∈ X'.z.A := ((values X' _ J).1 hD'').2.2.2
  have hle : ∀ x, AlgOfSize (G^[6] g₂) X'.y x → x ∈ X'.z.A := fun x hx => hA' x (algOfSize hx (by omega))
  have hyA : y ∈ X'.z.A := hle y (algOfSize hAlgOfSizeEqHX (hG.bLePow 6 g₂))
  have hMvPolynomialLeMax : ∀ f ∈ Φ, ε.j f ∈ X'.z.A ∧ X'.z.val (ε.j f) = X.z.val f := fun f hf => ε.val f (hByIdentity_34 f hf)
  have hAddEqAddMem : 1 + y ∈ X'.z.A := add_mem (one_mem _) hyA
  have hAddEqOneMem : X'.z.val (1 + y) = 1 + u := by rw [addNePadicValRat _ (one_mem _) hyA, valuationEqOne, hyv]
  have hy1 : 1 + y ≠ 0 := fun h => by
    rw [h, valueEqZero_2] at hAddEqOneMem
    have : (0 : ℚ) < 1 + u := by positivity
    exact this.ne hAddEqOneMem
  have hq := mvPolynomialIdentity_17 _ X'.isLocal hAddEqAddMem hyA (by rw [hyv]; exact hu0)
  rw [hAddEqOneMem, hyv] at hq
  have hLogLeAdd_3 : ∀ b, X'.D b (1 + y) / (1 + y) ∈ X'.z.A := fun b =>
    hle _ (algOfSize_20 sz hG (sizeBound_2 hX' ((hG.valuationStrictBound_2 g₂).le.trans (hG.valuationStrictBound_2 (G g₂)).le)) b (algOfSize_77 sz hG hX' hAlgOfSizeEqHX))
  have hLamMembership_4 : ∀ f ∈ Φ, ∀ b, X'.D b (ε.j f) / ε.j f ∈ X'.z.A := fun f hf b =>
    hle _ (algOfSize (algOfSize_20 sz hG hX' b (hAlgOfSizeEqSize_3 f hf)) (hG.powLeSize (by norm_num) le_rfl))
  have hdivImpl : ∀ f ∈ Φ, ∀ k : ℤ, X'.z.val (ε.j f / y ^ k) = X.z.val f / u ^ k := fun f hf k => by
    obtain ⟨hCoeffMemComap, hpvImpl⟩ := valuationIdentity_22 _ X'.isLocal hyA (by rw [hyv]; exact hu0) k
    rw [(mvPolynomialIdentity_17 _ X'.isLocal (hMvPolynomialLeMax f hf).1 hCoeffMemComap (by rw [hpvImpl, hyv]; exact zpow_ne_zero _ hu0)).2, hpvImpl, hyv, (hMvPolynomialLeMax f hf).2]
  have hsplit : ∀ f ∈ Φ, ∀ k : ℤ, X'.row X'.D (ε.j f / y ^ k) =
      X'.row X'.D (ε.j f) - ((k : ℚ) * ((1 + u) / u)) • X'.row X'.D (1 + y) := fun f hf k => by
    funext b
    have hHahnSeriesDistinct_2 : ε.j f ≠ 0 := (map_ne_zero ε.j).2 (h0 f hf)
    have hm := mul_mem hq.1 (hLogLeAdd_3 b)
    simp only [EtaleCoordinates.row, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [powEqMul_31 _ hHahnSeriesDistinct_2 hy0, addIdentity_594 _ hy0 hy1, valuationBound_11 _ (hLamMembership_4 f hf b)
      (mul_mem (intCast_mem _ k) hm), algebraMapInProof_2 _ (intCast_mem _ k) hm, padicValIntIdentity, algebraMapInProof_2 _ hq.1 (hLogLeAdd_3 b), hq.2]
    ring
  obtain ⟨e, σ, he, hrestImpl⟩ := powerSeriesIdentity_2 ε.e e' heImpl
  have hm : ∀ f ∈ Φ, ∀ a, (e *ᵥ X.row X.D f) a = (e' *ᵥ X'.row X'.D (ε.j f)) (σ a) := fun f hf a => by
    rw [rowIdentity_15 ext ε f (hValues_3 f hf)]
    exact hrestImpl _ a
  have hjSImpl : ∀ f ∈ Φ, ε.j f ∈ Φ' := fun f hf => hsub _ (Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨(⟨f, hf⟩, 0), by simp, by simp⟩)) ((map_ne_zero ε.j).2 (h0 f hf))
  have hΛ : eNNRealLeMetric (E ∪ B) + J / ((4 * G^[6] g₂ + 2 : ℕ) + 1) ≤ eNNRealLeMetric E + J / (g + 1) := by
    have algebraMapInProof_155 : eNNRealLeMetric (E ∪ B) ≤ eNNRealLeMetric E + eNNRealLeMetric B := by
      have h := Finset.sum_union_inter (s₁ := E) (s₂ := B) (f := fun q : Nat.Primes => Real.log (q : ℕ))
      have h0Impl : 0 ≤ ∑ q ∈ E ∩ B, Real.log (q : ℕ) := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
      simp only [eNNRealLeMetric]
      linarith
    have hPowIdentity_277 : g ≤ G^[6] g₂ := hAddEqBy_12.trans (hG.bLePow 6 g₂)
    have hPowIdentity_584 : (g : ℝ) ≤ G^[6] g₂ := by exact_mod_cast hPowIdentity_277
    have hd : J / ((4 * G^[6] g₂ + 2 : ℕ) + 1) ≤ J / (2 * (g + 1)) :=
      div_le_div_of_nonneg_left hJImpl (by positivity) (by push_cast; linarith)
    have hb : eNNRealLeMetric B ≤ J / (2 * (g + 1)) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hh : J / (2 * (g + 1)) + J / (2 * (g + 1)) = J / (g + 1) := by field_simp; ring
    linarith
  refine ⟨e, he, archHaveI (B := B) (R := R) (u := (u : ℚ))
    (m₁ := fun a => (e' *ᵥ X'.row X'.D (1 + y)) (σ a)) (fun f a => ?_) (fun q hq f a => ?_)
    (fun q f k hk hunit a => ?_) (fun q hq a => ?_) hgood⟩
  · rw [hm f f.2 a]
    have h := hEqInProof_42 none (ε.j f) (hjSImpl f f.2) (fun q h => by cases h) (σ a)
    simp only [elimPadicNorm, bound, Option.elim] at h
    exact h.trans (Real.exp_le_exp.2 hΛ)
  · rw [hm f f.2 a]
    have h := hEqInProof_42 (some q) (ε.j f) (hjSImpl f f.2) (fun q' h h' => by
      obtain rfl := Option.some.inj h
      exact absurd (Finset.mem_union.2 hq) h') (σ a)
    simp only [elimPadicNorm, bound, Option.elim] at h
    exact_mod_cast h
  · have hIccEqMemIcc : k ∈ Finset.Icc (-(R : ℤ)) R := Finset.mem_Icc.2 (abs_le.1 hk)
    have hmem : ε.j f / y ^ k ∈ Φ' := hsub _ (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨(f, k), Finset.mem_product.2 ⟨Finset.mem_univ _, hIccEqMemIcc⟩, rfl⟩))
      (div_ne_zero ((map_ne_zero ε.j).2 (h0 f f.2)) (zpow_ne_zero _ hy0))
    have h := hEqInProof_42 (some q) _ hmem (fun q' h _ => by
      obtain rfl := Option.some.inj h
      simp only [elimPadicNorm, Option.elim]
      rw [hdivImpl f f.2 k, hunit, Rat.cast_one]) (σ a)
    rw [hsplit f f.2 k, Matrix.mulVec_sub, Matrix.mulVec_smul] at h
    simp only [elimPadicNorm, bound, Option.elim, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] at h
    rw [hm f f.2 a]
    exact_mod_cast h
  · have h := hEqInProof_42 (some q) _ (hsub _ (Finset.mem_insert_self _ _) hy1) (fun q' h _ => by
      obtain rfl := Option.some.inj h
      simp only [elimPadicNorm, Option.elim]
      rw [hAddEqOneMem, hq, Rat.cast_one]) (σ a)
    simp only [elimPadicNorm, bound, Option.elim] at h
    exact_mod_cast h

end Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
