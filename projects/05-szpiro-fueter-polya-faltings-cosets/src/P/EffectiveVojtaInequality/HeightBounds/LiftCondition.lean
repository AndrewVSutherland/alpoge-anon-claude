module
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition
public import P.EffectiveVojtaInequality.HeightBounds.LeadCard
public import P.EffectiveVojtaInequality.UltrafilterFrames.LogMax
public import P.EffectiveVojtaInequality.HeightBounds.CastSuccSuccLast
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open NumberField Height Module MvPolynomial Finset

variable {n : ℕ}

section UnivGcdCondition

variable {R : Type} [CommRing R]

private def algebraMapIff (x : Fin n → R) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 1 x) (-(1 + ∑ i, x i))

private def elimInProof_33 (s : Fin n) : Fin (n + 2) → R :=
  Fin.snoc (α := fun _ => R) (Fin.cons 0 fun i => if i = s then 1 else 0) (-1)

@[simp] private theorem oneIdentity_288 (x : Fin n → R) : algebraMapIff x 0 = 1 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem castSuccIdentity_9 (x : Fin n → R) (i : Fin n) :
    algebraMapIff x i.castSucc.succ = x i := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem lastEqSum (x : Fin n → R) : algebraMapIff x (Fin.last _) = -(1 + ∑ i, x i) :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem elimInProof_128 (s : Fin n) : elimInProof_33 (R := R) s 0 = 0 := by
  change Fin.snoc (α := fun _ => R) _ _ (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc, Fin.cons_zero]

@[simp] private theorem elimInProof_167 (s i : Fin n) :
    elimInProof_33 (R := R) s i.castSucc.succ = if i = s then 1 else 0 := by
  change Fin.snoc (α := fun _ => R) _ _ i.succ.castSucc = _
  rw [Fin.snoc_castSucc, Fin.cons_succ]

@[simp] private theorem elimInProof_161 (s : Fin n) : elimInProof_33 (R := R) s (Fin.last _) = -1 :=
  Fin.snoc_last (α := fun _ => R) _ _

@[simp] private theorem castSuccNeLast (i : Fin n) :
    i.castSucc.succ ≠ Fin.last (n + 1) := by
  rw [Ne, Fin.ext_iff]
  simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]
  omega

@[simp] private theorem addNeLast : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
  simp [Fin.ext_iff]

private theorem schemeSetting_5 {P : Fin (n + 2) → Prop} (h0 : P 0)
    (h : ∀ i : Fin n, P i.castSucc.succ) (hl : P (Fin.last _)) (j : Fin (n + 2)) : P j := by
  induction j using Fin.lastCases with
  | last => exact hl
  | cast j =>
    induction j using Fin.cases with
    | zero => exact h0
    | succ i => exact h i

private theorem mapSumEq {S : Type} [CommRing S] (f : R →+* S) (y : Fin n → R)
    (j : Fin (n + 2)) :
    f (algebraMapIff y j) = algebraMapIff (f ∘ y) j := by
  induction j using schemeSetting_5 <;> simp [map_sum]

end UnivGcdCondition

private def mvPolynomialEmpty_2 (n : ℕ) : Fin (n + 2) → MvPolynomial (Fin n ⊕ Empty) ℤ :=
  algebraMapIff fun i => X (.inl i)

private theorem aevalIdentity_671 {F : Type} [Field F] (x : Fin n → F) (j : Fin (n + 2)) :
    aeval (Sum.elim x Empty.elim) (mvPolynomialEmpty_2 n j) = algebraMapIff x j := by
  rw [mvPolynomialEmpty_2, ← AlgHom.coe_toRingHom, mapSumEq]
  congr 1
  funext i
  simp

private theorem aevalEqElim_4 {F : Type} [Field F] (x : Fin n → F) (s : Fin n)
    (j : Fin (n + 2)) : aeval (Sum.elim x Empty.elim) (pderiv (.inl s) (mvPolynomialEmpty_2 n j)) =
      elimInProof_33 s j := by
  unfold mvPolynomialEmpty_2
  induction j using schemeSetting_5 <;> simp [map_sum, pderiv_X, Pi.single_apply]

section Jacobian

variable {F : Type} [Field F]

private def fieldIdentity (o : Fin (n + 2)) (c : Fin n) : Fin (n + 2) × Fin (n + 2) :=
  (if c.castSucc.succ = o then Fin.last _ else c.castSucc.succ, if o = 0 then Fin.last _ else 0)

private def elimInProof_153 (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  elimInProof_33 s k.1 / algebraMapIff x k.1 - elimInProof_33 s k.2 / algebraMapIff x k.2

private theorem matrixEqLast (x : Fin n → F) (hx : ∀ j, algebraMapIff x j ≠ 0)
    (o : Fin (n + 2)) :
    (Matrix.of fun s c => elimInProof_153 x s (fieldIdentity o c)).det * ∏ j, algebraMapIff x j =
      (if o = Fin.last _ then 1 else -1) * algebraMapIff x o := by
  have hxi : ∀ i, x i ≠ 0 := fun i => by simpa using hx i.castSucc.succ
  have hY : 1 + ∑ i, x i ≠ 0 := fun h => hx (Fin.last _) (by simp [h])
  have hP : ∏ j, algebraMapIff x j = (∏ i, x i) * -(1 + ∑ i, x i) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp
  have hOneIdentity_12 : -1 - ∑ i, x i ≠ 0 := fun h => hY (by linear_combination -h)
  have hLamIdentity_3 : -∑ i, x i + -1 ≠ 0 := fun h => hY (by linear_combination -h)
  have hd : ∀ i, (x i)⁻¹ ≠ 0 := fun i => inv_ne_zero (hxi i)
  have hx0 : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hxi i
  rw [hP]
  induction o using schemeSetting_5 with
  | h0 =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false addNeLast)]
    have hM : (Matrix.of fun s c => elimInProof_153 x s (fieldIdentity 0 c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (-(1 + ∑ i, x i)⁻¹) * 1 := by
      ext s c
      simp only [elimInProof_153, fieldIdentity, Matrix.of_apply]
      by_cases h : c = s
      · subst h
        simp
        field_simp
        ring
      · simp [h, Ne.symm h]
        field_simp
        ring
    have h := LastSumUnivCastSuccTheory.matrixEqSum_17 n (fun s => (x s)⁻¹)
      (fun _ => -(1 + ∑ i, x i)⁻¹) (fun _ => 1) hd
    rw [hM, h]
    simp only [one_mul, div_inv_eq_mul, Finset.prod_inv_distrib, ← Finset.mul_sum, oneIdentity_288]
    field_simp
    ring
  | h i =>
    have hM : (Matrix.of fun s c => elimInProof_153 x s (fieldIdentity i.castSucc.succ c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) +
          ((1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0) * (if c = i then 1 else 0) := by
      ext s c
      simp only [elimInProof_153, fieldIdentity, Matrix.of_apply]
      by_cases hc : c = i
      · subst hc
        by_cases hs : s = c
        · subst hs
          simp
          field_simp
          ring
        · simp [hs]
          field_simp
          ring
      · by_cases hs : s = c
        · subst hs
          simp [hc]
        · simp [hc, hs, Ne.symm hs]
    have h := LastSumUnivCastSuccTheory.matrixEqSum_17 n (fun s => (x s)⁻¹)
      (fun s => (1 + ∑ i, x i)⁻¹ - if s = i then (x i)⁻¹ else 0)
      (fun c => if c = i then 1 else 0) hd
    rw [hM, h]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.prod_inv_distrib, castSuccIdentity_9]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (castSuccNeLast i))]
    have := hxi i
    field_simp
    ring
  | hl =>
    have hM : (Matrix.of fun s c => elimInProof_153 x s (fieldIdentity (Fin.last _) c)) =
        Matrix.of fun s c => (if s = c then (x s)⁻¹ else 0) + (0 : F) * 0 := by
      ext s c
      simp only [elimInProof_153, fieldIdentity, Matrix.of_apply]
      by_cases hs : s = c
      · subst hs
        simp
      · simp [hs, show ¬c = s from Ne.symm hs]
    have h := LastSumUnivCastSuccTheory.matrixEqSum_17 n (fun s => (x s)⁻¹) (fun _ => (0 : F))
      (fun _ => 0) hd
    rw [hM, h]
    simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one,
      Finset.prod_inv_distrib, lastEqSum, ite_true]
    field_simp

end Jacobian

section Bounds

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F}
    (h : e ≤ e') (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, boundedDegree h hb, hz⟩

private theorem boundedDegreeMvPolynomial {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    Bounded g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem boundedDegreeMvPolynomial_11 {σ ι : Type} [Fintype ι] (f : ι → σ) {g : ℕ}
    (h : Fintype.card ι + 1 ≤ g) : Bounded g (1 + ∑ i, X (f i) : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_add _ _).trans (max_le (by rw [totalDegree_one]; omega) ?_), ?_⟩
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun i _ => by rw [totalDegree_X]; omega)
  · have hX : ∀ i, WittVectorMethod.NumberFieldSide.supportCoeff (X (f i) : MvPolynomial σ ℤ) = 1 := fun i =>
      WittVectorMethod.NumberFieldSide.supportCoeffLeNatAbs _ _
    change WittVectorMethod.NumberFieldSide.supportCoeff _ ≤ _
    calc WittVectorMethod.NumberFieldSide.supportCoeff (1 + ∑ i, X (f i) : MvPolynomial σ ℤ)
        ≤ WittVectorMethod.NumberFieldSide.supportCoeff (1 : MvPolynomial σ ℤ) +
            ∑ i, WittVectorMethod.NumberFieldSide.supportCoeff (X (f i) : MvPolynomial σ ℤ) :=
          (WittVectorMethod.NumberFieldSide.supportCoeffBound_3 _ _).trans (Nat.add_le_add_left (WittVectorMethod.NumberFieldSide.supportCoeffBound _ _) _)
      _ = 1 + Fintype.card ι := by simp [hX, WittVectorMethod.NumberFieldSide.supportCoeffEqOne]
      _ ≤ 2 ^ g := by have := Nat.lt_two_pow_self (n := g); omega

private theorem boundedDegree_118 {g : ℕ} (h : n + 1 ≤ g) (j : Fin (n + 2)) :
    Bounded g (mvPolynomialEmpty_2 n j) := by
  unfold mvPolynomialEmpty_2
  induction j using schemeSetting_5 with
  | h0 => exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  | h i => simpa using boundedDegreeMvPolynomial (by omega) (Sum.inl i : Fin n ⊕ Empty)
  | hl =>
    have hb := boundedDegreeMvPolynomial_11 (fun i : Fin n => (Sum.inl i : Fin n ⊕ Empty)) (g := g)
      (by simpa using h)
    rw [lastEqSum]
    refine ⟨by rw [totalDegree_neg]; exact hb.1, ?_⟩
    change WittVectorMethod.NumberFieldSide.supportCoeff _ ≤ _
    rw [WittVectorMethod.NumberFieldSide.supportCoeffIdentity]
    exact hb.2

private theorem exceptionalInProof_20 {F : Type} [Field F] {e : ℕ} (he : n + 1 ≤ e)
    (x : Fin n → F) {j : Fin (n + 2)} (hj : algebraMapIff x j = 0) : Exceptional e x := by
  revert hj
  induction j using schemeSetting_5 with
  | h0 => simp
  | h i => exact fun hj => ⟨X i, X_ne_zero i, boundedDegreeMvPolynomial (by omega) i, by simpa using hj⟩
  | hl =>
    intro hj
    refine ⟨1 + ∑ i, X i, fun h => ?_, boundedDegreeMvPolynomial_11 id (by simpa using he), ?_⟩
    · have := congrArg constantCoeff h
      simp [map_sum, constantCoeff_X] at this
    · rw [lastEqSum, neg_eq_zero] at hj
      simpa [map_sum] using hj

private theorem bStrictBound {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by have := Nat.le_self_pow (n := b + 2) (by omega) (b + 2); omega) (hG.2 b)

private theorem powBoundInProof_49 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem mulBoundInProof_35 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : 2 * b ≤ G b := by
  have := powBoundInProof_49 hG b
  nlinarith

private theorem powLeAdd_26 {G : ℕ → ℕ} (hG : ValuationCondition G) (g d : ℕ) :
    (g + 3) ^ 2 + d ≤ G (G (g + d)) := by
  have h1 := bStrictBound hG (g + d)
  have h2 := powBoundInProof_49 hG (G (g + d))
  nlinarith

private theorem powBoundInProof_95 {G G' : ℕ → ℕ} (hL : Lift G G') {k : ℕ} (hk : k ≤ 99)
    (b : ℕ) :
    G^[k] b ≤ G' b :=
  ((Function.monotone_iterate_of_id_le (fun b => (bStrictBound hL.1 b).le) hk) b).trans (hL.2 b)

private theorem hLeAdd_4 {H B C S : ℝ} {g n : ℕ} (hn : n ≤ g) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hS : S ≤ n * H) (h : H - B ≤ 1 / ((((g + 3) ^ 2 : ℕ) : ℝ) + 1) * S + C) :
    H ≤ (1 + 1 / (g + 1) : ℝ) * B + 2 * C := by
  have hn' : (n : ℝ) ≤ g := by exact_mod_cast hn
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  push_cast at h
  have hq : (0 : ℝ) < (g + 3) ^ 2 + 1 := by positivity
  have he : 1 / (((g : ℝ) + 3) ^ 2 + 1) * S ≤ H / (g + 2) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hq (by positivity)]
    have h1 : S * (g + 2) ≤ n * H * (g + 2) := mul_le_mul_of_nonneg_right hS (by positivity)
    have h2 : (n : ℝ) * (g + 2) ≤ (g + 3) ^ 2 + 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hH]
  have h3 : H / (g + 2) * (g + 2) = H := div_mul_cancel₀ H (by positivity)
  have h4 : H * (g + 1) ≤ (B + C) * (g + 2) := by nlinarith
  rw [show (1 + 1 / (g + 1) : ℝ) * B + 2 * C = ((g + 2) * B + 2 * C * (g + 1)) / (g + 1) by
    field_simp; ring, le_div_iff₀ (by positivity)]
  nlinarith

end Bounds

section Frames

variable {F : Type} [Field F]

private def matrixIdentity_3 (x : Fin n → F) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  algebraMapIff x k.1 / algebraMapIff x k.2

private def elimMatrixIdentity_2 (x : Fin n → F) (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)) : F :=
  (elimInProof_33 s k.1 - elimInProof_33 s k.2 * matrixIdentity_3 x k) / algebraMapIff x k.2

private theorem matrixDetEqMatrix_6 (x : Fin n → F) (hx : ∀ j, algebraMapIff x j ≠ 0) (o : Fin (n + 2)) :
    matrixDet_3 (matrixIdentity_3 x) (elimMatrixIdentity_2 x) (fieldIdentity o) =
      (Matrix.of fun s c => elimInProof_153 x s (fieldIdentity o c)).det := by
  unfold matrixDet_3
  congr 1
  ext s c
  have h1 := hx (fieldIdentity o c).1
  have h2 := hx (fieldIdentity o c).2
  simp only [Matrix.of_apply, elimMatrixIdentity_2, matrixIdentity_3, elimInProof_153]
  field_simp

private theorem logIdentity_151 (abv : AbsoluteValue F ℝ) (x : Fin n → F)
    (hx : ∀ j, algebraMapIff x j ≠ 0) (o : Fin (n + 2)) :
    Real.log (abv (matrixDet_3 (matrixIdentity_3 x) (elimMatrixIdentity_2 x) (fieldIdentity o))) =
      Real.log (abv (algebraMapIff x o)) - ∑ j, Real.log (abv (algebraMapIff x j)) := by
  have h := congrArg abv (matrixEqLast x hx o)
  rw [map_mul, map_mul, map_prod] at h
  have hp : 0 < ∏ j, abv (algebraMapIff x j) := Finset.prod_pos fun j _ => abv.pos (hx j)
  have hJImpl : abv (matrixDet_3 (matrixIdentity_3 x) (elimMatrixIdentity_2 x) (fieldIdentity o)) =
      abv (algebraMapIff x o) / ∏ j, abv (algebraMapIff x j) := by
    rw [matrixDetEqMatrix_6 x hx, eq_div_iff hp.ne', h]
    split_ifs <;> simp
  rw [hJImpl, Real.log_div (abv.pos (hx o)).ne' hp.ne', Real.log_prod fun j _ => (abv.pos (hx j)).ne']

private def valuationDistinct_8 (x : Fin n → F) (f : F → ℝ) : Fin (n + 2) :=
  (Finite.exists_max fun j => f (algebraMapIff x j)).choose

private theorem valuationDistinctIdentity (x : Fin n → F) (f : F → ℝ) :
    (⨆ j, f (algebraMapIff x j)) = f (algebraMapIff x (valuationDistinct_8 x f)) :=
  le_antisymm (ciSup_le (Finite.exists_max fun j => f (algebraMapIff x j)).choose_spec)
    (le_ciSup (f := fun j => f (algebraMapIff x j)) (Finite.bddAbove_range _) (valuationDistinct_8 x f))

end Frames

section primeAlgebraicNumbers

variable {F : Type} [Field F] [NumberField F]

private theorem sumDistinct_15 (x : Fin n → F) (w : FinitePlace F) {j : Fin (n + 2)}
    (hj : w (algebraMapIff x j) ≠ 1) : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 := by
  revert hj
  induction j using schemeSetting_5 with
  | h0 => simp
  | h i => exact fun hj => Or.inr ⟨i, by simpa using hj⟩
  | hl => exact fun hj => Or.inl fun h => hj (by rw [lastEqSum, map_neg_eq_map, h])

private theorem logHeightLeMatrixDet (x : Fin n → F) (hx : ∀ j, algebraMapIff x j ≠ 0) :
    logHeight (algebraMapIff x) -
        ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
          PairForm.normFinrank w ≤
      infinitePlaceMult (matrixDet_3 (matrixIdentity_3 x) (elimMatrixIdentity_2 x)) (fun I s => matrixIdentity_3 x (I s))
        (fun v => fieldIdentity (valuationDistinct_8 x v)) (fun w => fieldIdentity (valuationDistinct_8 x w)) := by
  classical
  obtain ⟨T, hT⟩ := valuationInProof.FinprodEqProdOfMulSupportSubsetLogTheory.oneIdentity_39 (algebraMapIff x)
  have hunit : ∀ w ∉ T, ∀ j, w (algebraMapIff x j) = 1 := fun w hw j => hT w hw j (hx j)
  have hJvImpl : ∀ (v : InfinitePlace F) o,
      Real.log (v (matrixDet_3 (matrixIdentity_3 x) (elimMatrixIdentity_2 x) (fieldIdentity o))) =
        Real.log (v (algebraMapIff x o)) - ∑ j, Real.log (v (algebraMapIff x j)) :=
    fun v o => logIdentity_151 v.1 x hx o
  have hValuePos_35 : ∀ (w : FinitePlace F) o,
      Real.log (w (matrixDet_3 (matrixIdentity_3 x) (elimMatrixIdentity_2 x) (fieldIdentity o))) =
        Real.log (w (algebraMapIff x o)) - ∑ j, Real.log (w (algebraMapIff x j)) :=
    fun w o => logIdentity_151 w.1 x hx o
  have hprodImpl : ∀ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (algebraMapIff x j)) +
      ∑ w ∈ T, Real.log (w (algebraMapIff x j)) = 0 :=
    fun j => CharZeroCondition.infinitePlaceEqZero_3 _ (hx j) T fun w hw => hunit w hw j
  have hSumDistinct_3 : ∀ w : FinitePlace F, (w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1) →
      w ∈ T := by
    intro w hw
    by_contra hwTImpl
    rcases hw with h | ⟨i, h⟩
    · have := hunit w hwTImpl (Fin.last _)
      rw [lastEqSum, map_neg_eq_map] at this
      exact h this
    · exact h (by simpa using hunit w hwTImpl i.castSucc.succ)
  have hBad : ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      PairForm.normFinrank w =
        ∑ w ∈ T, if w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1 then PairForm.normFinrank w else 0 := by
    rw [← Finset.sum_filter]
    exact finsum_mem_eq_sum_of_subset
      (s := {w : FinitePlace F | w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1}) _
      (fun w hw => Finset.mem_filter.2 ⟨hSumDistinct_3 w hw.1, hw.1⟩)
      (fun w hw => (Finset.mem_filter.1 hw).2)
  have hH : logHeight (algebraMapIff x) = ∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log (v (matrixDet_3 (matrixIdentity_3 x) (elimMatrixIdentity_2 x) (fieldIdentity (valuationDistinct_8 x v)))) +
      ∑ w ∈ T, Real.log (w (matrixDet_3 (matrixIdentity_3 x) (elimMatrixIdentity_2 x) (fieldIdentity (valuationDistinct_8 x w)))) := by
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * ∑ j, Real.log (v (algebraMapIff x j)) =
        ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (algebraMapIff x j)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have h2 : ∑ w ∈ T, ∑ j, Real.log (w (algebraMapIff x j)) =
        ∑ j, ∑ w ∈ T, Real.log (w (algebraMapIff x j)) :=
      Finset.sum_comm
    have hP : ∑ j, ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (algebraMapIff x j)) +
        ∑ j, ∑ w ∈ T, Real.log (w (algebraMapIff x j)) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ => hprodImpl j
    rw [valuationInProof.FinprodEqProdOfMulSupportSubsetLogTheory.heightEqInfinitePlace (algebraMapIff x) 0 (oneIdentity_288 x) T hT]
    simp only [hJvImpl, hValuePos_35, mul_sub, Finset.sum_sub_distrib, valuationDistinctIdentity]
    linarith
  unfold infinitePlaceMult
  rw [hBad, finsum_eq_sum_of_support_subset _ (s := T) ?_]
  · beta_reduce
    rw [Finset.sum_sub_distrib, hH, add_sub_assoc]
    gcongr with w
    · split_ifs with h1 h2 h2
      · exact le_rfl
      · obtain ⟨s, hs⟩ := h1
        simp only [matrixIdentity_3, map_div₀] at hs
        by_cases ha : w (algebraMapIff x (fieldIdentity (valuationDistinct_8 x w) s).1) = 1
        · refine absurd (sumDistinct_15 x w (j := (fieldIdentity (valuationDistinct_8 x w) s).2) fun hb => hs ?_) h2
          rw [ha, hb, div_one]
        · exact absurd (sumDistinct_15 x w ha) h2
      · exact Real.log_natCast_nonneg _
      · exact le_rfl
  · intro w hw
    by_contra hwTImpl
    apply hw
    have hnot : ¬∃ s, w (matrixIdentity_3 x (fieldIdentity (valuationDistinct_8 x w) s)) ≠ 1 := by
      simp only [not_exists, not_not]
      intro s
      simp only [matrixIdentity_3, map_div₀, hunit w hwTImpl, div_one]
    simp only [hValuePos_35, hunit w hwTImpl, Real.log_one, Finset.sum_const_zero, sub_zero]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), sub_zero]

end primeAlgebraicNumbers

theorem liftCondition_21 : LiftCondition_22 := by
  intro G G' hL hQ g n hn F _ _ x
  have hg3 : G (G (G g)) ≤ G' g := powBoundInProof_95 hL (k := 3) (by norm_num) g
  by_cases hz : ∃ j, algebraMapIff x j = 0
  · obtain ⟨j, hj⟩ := hz
    have h1 := bStrictBound hL.1 g
    have h2 := bStrictBound hL.1 (G g)
    have h3 := bStrictBound hL.1 (G (G g))
    exact Or.inl (exceptionalInProof_20 (by omega) x hj)
  simp only [not_exists] at hz
  have hcard : Fintype.card (Fin n ⊕ Empty) + Fintype.card (Fin (n + 2) × Fin (n + 2)) ≤
      (g + 3) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty, Fintype.card_prod]
    nlinarith
  have hbdImpl : ∀ j, Bounded ((g + 3) ^ 2)
      (mvPolynomialEmpty_2 n j) :=
    boundedDegree_118 (by nlinarith)
  have htan : TangentImpl (fun i : Empty => (i.elim : MvPolynomial (Fin n ⊕ Empty) ℤ))
      (Sum.elim x Empty.elim) fun s l => if l = .inl s then 1 else 0 :=
    ⟨fun i => i.elim, by rw [Matrix.det_isEmpty]; exact one_ne_zero, fun s t => by simp [eq_comm],
      fun _ i => i.elim⟩
  have hquot : ∀ k : Fin (n + 2) × Fin (n + 2),
      aeval (Sum.elim x Empty.elim) (mvPolynomialEmpty_2 n k.2) ≠ 0 ∧
        aeval (Sum.elim x Empty.elim) (mvPolynomialEmpty_2 n k.2) * matrixIdentity_3 x k =
          aeval (Sum.elim x Empty.elim) (mvPolynomialEmpty_2 n k.1) := by
    intro k
    rw [aevalIdentity_671, aevalIdentity_671]
    have := hz k.2
    exact ⟨this, by rw [matrixIdentity_3]; field_simp⟩
  have hderiv : ∀ (s : Fin n) (k : Fin (n + 2) × Fin (n + 2)),
      aeval (Sum.elim x Empty.elim) (mvPolynomialEmpty_2 n k.2) *
          elimMatrixIdentity_2 x s k =
        ∑ l, (if l = .inl s then 1 else 0) *
          (aeval (Sum.elim x Empty.elim) (pderiv l (mvPolynomialEmpty_2 n k.1)) -
            aeval (Sum.elim x Empty.elim) (pderiv l (mvPolynomialEmpty_2 n k.2)) * matrixIdentity_3 x k) := by
    intro s k
    rw [Fintype.sum_sum_type]
    simp only [Sum.inl.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.univ_eq_empty, Finset.sum_empty, add_zero, aevalEqElim_4, aevalIdentity_671]
    have := hz k.2
    unfold elimMatrixIdentity_2
    field_simp
  rcases hQ ((g + 3) ^ 2) (Fin n) Empty (Fin (n + 2) × Fin (n + 2)) (fun i => i.elim)
      (fun k => mvPolynomialEmpty_2 n k.1)
      (fun k => mvPolynomialEmpty_2 n k.2) hcard
      (fun i => i.elim) (fun k => ⟨hbdImpl k.1, hbdImpl k.2⟩) F (Sum.elim x Empty.elim) _ (matrixIdentity_3 x)
      (elimMatrixIdentity_2 x) htan hquot hderiv with hE | hF
  · have h1 : (g + 3) ^ 2 ≤ G (G g) := by simpa using powLeAdd_26 hL.1 g 0
    exact Or.inl (exceptionalInProof ((hL.1.1         h1).trans hg3) hE)
  right
  have hJImpl : ∀ o, matrixDet_3 (matrixIdentity_3 x) (elimMatrixIdentity_2 x) (fieldIdentity o) ≠ 0 := fun o h => by
    have := matrixEqLast x hz o
    rw [← matrixDetEqMatrix_6 x hz, h, zero_mul] at this
    split_ifs at this
    · exact hz o (by linear_combination -this)
    · exact hz o (by linear_combination this)
  have hF' := hF (fun v => fieldIdentity (valuationDistinct_8 x v)) (fun w => fieldIdentity (valuationDistinct_8 x w)) (fun _ => hJImpl _)
    (fun _ => hJImpl _)
  have hHt : logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ logHeight (algebraMapIff x) := by
    have : algebraMapIff x ∘ Fin.castSucc = Fin.cons 1 x := by
      funext j
      exact Fin.snoc_castSucc (α := fun _ => F) _ _ _
    rw [← this]
    exact logHeight_comp_le _ _
  have hS : ∑ l, logHeight₁ (Sum.elim x Empty.elim l) ≤
      n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    calc ∑ i, logHeight₁ (x i)
        ≤ ∑ _i : Fin n, logHeight (Fin.cons 1 x : Fin (n + 1) → F) :=
          Finset.sum_le_sum fun i _ => ?_
      _ = n * logHeight (Fin.cons 1 x : Fin (n + 1) → F) := by simp
    rw [logHeight₁_eq_logHeight]
    have : ![x i, 1] = (Fin.cons 1 x : Fin (n + 1) → F) ∘ ![i.succ, 0] := by
      funext j
      fin_cases j <;> simp
    rw [this]
    exact logHeight_comp_le _ _
  have hBad : 0 ≤ ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
      PairForm.normFinrank w :=
    finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hD : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hC : 0 ≤ (G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) :=
    mul_nonneg (Nat.cast_nonneg _) hD
  have key := hLeAdd_4
    (B := ∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), PairForm.normFinrank w)
    hn (logHeight_nonneg _) hC hS
    (by linarith [logHeightLeMatrixDet x hz])
  have hG2Impl : 2 * G ((g + 3) ^ 2 + finrank ℚ F) ≤ G' (g + finrank ℚ F) := by
    have h1 := hL.1.1 (powLeAdd_26 hL.1 g (finrank ℚ F))
    have h2 := mulBoundInProof_35 hL.1 (G (G (G (g + finrank ℚ F))))
    have h3 : G (G (G (G (g + finrank ℚ F)))) ≤ G' (g + finrank ℚ F) :=
      powBoundInProof_95 hL (k := 4) (by norm_num) _
    omega
  have hFinrankEqBy_3 : (2 * G ((g + 3) ^ 2 + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
    exact_mod_cast hG2Impl
  unfold atSum
  nlinarith [mul_le_mul_of_nonneg_right hFinrankEqBy_3 hD]

end Arithmetic.V.EffectiveForm.HeightBounds
