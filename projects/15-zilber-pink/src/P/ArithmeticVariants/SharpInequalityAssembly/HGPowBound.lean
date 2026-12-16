module
public import P.ArithmeticVariants.SharpInequalityAssembly.DualConditionCondition
public import P.ArithmeticVariants.SharpInequalityAssembly.ProdBound
public import P.EffectiveVojtaInequality.SizeArithmetic.PowLePowRightTotalDegreeNeg

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open AbcStatement NumberField MvPolynomial Arithmetic.V.PairForm Arithmetic.V.PairForm.PosMatrixSubData Arithmetic.V.EffectiveForm
  Arithmetic.V.EffectiveForm.HeightBounds
open Arithmetic.WittVectorMethod.NumberFieldSide (supportCoeff supportCoeffBound_3 supportCoeffIdentity supportCoeffLeNatAbs supportCoeffBound supportCoeffBound_5
  supportCoeffBound_2 supportCoeffBound_7 supportCoeffEqOne sumBound_20)

section PairFilterLogUpdateCommData

private theorem boundedDegree {σ : Type} {g h : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded g p)
    (hgh : g ≤ h) : Bounded h p :=
  ⟨hp.1.trans hgh, hp.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem boundedDegreeMvPolynomial_3 {σ : Type} (h : ℕ) : Bounded h (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (h : ℕ) : Bounded h (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  change supportCoeff (1 : MvPolynomial σ ℤ) ≤ 2 ^ h
  rw [supportCoeffEqOne]
  exact Nat.one_le_two_pow

private theorem boundedDegreeMvPolynomial {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X _).le, ?_⟩
  change supportCoeff (X i : MvPolynomial σ ℤ) ≤ 2 ^ 1
  rw [X, supportCoeffLeNatAbs, Int.natAbs_one]
  norm_num

private theorem supportCoeffBound_9 {σ τ : Type} (e : σ → τ) (p : MvPolynomial σ ℤ) :
    supportCoeff (rename e p) ≤ supportCoeff p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (supportCoeffBound _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rename_monomial, supportCoeffLeNatAbs]

private theorem boundedDegreeRename {σ τ : Type} (e : σ → τ) {g : ℕ} {p : MvPolynomial σ ℤ}
    (hp : Bounded g p) : Bounded g (rename e p) :=
  ⟨(totalDegree_rename_le e p).trans hp.1, (supportCoeffBound_9 e p).trans hp.2⟩

private theorem aevalLeSupport_3 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    {σ : Type} (ξ : σ → F) (hξ : ∀ i, w (ξ i) ≤ 1) (p : MvPolynomial σ ℤ) :
    w (aeval ξ p) ≤ supportCoeff p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (w.1.sum_le _ _).trans ?_
  rw [supportCoeff, Nat.cast_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  change w (aeval ξ (monomial s (p.coeff s))) ≤ _
  rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast, infinitePlaceNormEmbeddingEqEq,
    Nat.cast_natAbs, Int.cast_abs]
  have hprodImpl : w (s.prod fun i k => ξ i ^ k) ≤ 1 := by
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_le_one₀ (fun i _ => apply_nonneg _ _) fun i _ => by
      rw [map_pow]; exact pow_le_one₀ (apply_nonneg _ _) (hξ i)
  exact (mul_le_mul_of_nonneg_left hprodImpl (abs_nonneg _)).trans (mul_one _).le

end PairFilterLogUpdateCommData

section Quotients
variable {K τ : Type} [Field K] {y : τ → K}

private theorem quotOfSize {x : K} {g h : ℕ} (hx : QuotOfSize g y x) (hgh : g ≤ h) :
    QuotOfSize h y x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, boundedDegree ha hgh, boundedDegree hb hgh, h0, he⟩

private theorem quotOfSizeAeval {h : ℕ} {p : MvPolynomial τ ℤ} (hp : Bounded h p) :
    QuotOfSize h y (aeval y p) :=
  ⟨p, 1, hp, boundedDegreeMvPolynomial_2 h, by simp, by simp⟩

private theorem quotOfSize_13 {h : ℕ} {x : K} (hx : QuotOfSize h y x) : QuotOfSize h y x⁻¹ := by
  obtain ⟨a, b, ha, hb, hb0Impl, hab⟩ := hx
  by_cases h0 : x = 0
  · exact ⟨0, 1, boundedDegreeMvPolynomial_3 h, boundedDegreeMvPolynomial_2 h, by simp, by simp [h0]⟩
  · refine ⟨b, a, hb, ha, ?_, ?_⟩
    · rw [← hab]; exact mul_ne_zero hb0Impl h0
    · rw [← hab, mul_assoc, mul_inv_cancel₀ h0, mul_one]

private theorem aevalIdentity_49 {ι : Type} [Fintype ι] {h' : ℕ} (a b : ι → MvPolynomial τ ℤ)
    (ha : ∀ l, Bounded h' (a l)) (hb : ∀ l, Bounded h' (b l)) {w : ι → K}
    (hw : ∀ l, aeval y (b l) * w l = aeval y (a l)) {h : ℕ} (p : MvPolynomial ι ℤ)
    (hp : Bounded h p) : ∃ q : MvPolynomial τ ℤ, Bounded (h + Fintype.card ι * h * h') q ∧
      aeval y q = aeval w p * aeval y (∏ l, b l ^ h) := by
  classical
  have hs : ∀ s ∈ p.support, ∀ l, s l ≤ h := fun s hs l =>
    (sumBound_20 s l).trans ((le_totalDegree hs).trans hp.1)
  have hfac : ∀ s ∈ p.support, ∀ l, Bounded (h * h') (a l ^ s l * b l ^ (h - s l)) := by
    intro s hspImpl l
    have hslImpl : s l + (h - s l) = h := by have := hs s hspImpl l; omega
    refine ⟨(totalDegree_mul _ _).trans ?_, ?_⟩
    · calc (a l ^ s l).totalDegree + (b l ^ (h - s l)).totalDegree
          ≤ s l * h' + (h - s l) * h' :=
            add_le_add ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (ha l).1))
              ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hb l).1))
        _ = h * h' := by rw [← add_mul, hslImpl]
    · change supportCoeff _ ≤ _
      refine (supportCoeffBound_2 _ _).trans ?_
      calc supportCoeff (a l ^ s l) * supportCoeff (b l ^ (h - s l))
          ≤ (2 ^ h') ^ s l * (2 ^ h') ^ (h - s l) :=
            Nat.mul_le_mul ((supportCoeffBound_7 _ _).trans (Nat.pow_le_pow_left (ha l).2 _))
              ((supportCoeffBound_7 _ _).trans (Nat.pow_le_pow_left (hb l).2 _))
        _ = 2 ^ (h * h') := by rw [← pow_add, ← pow_mul, hslImpl, mul_comm]
  have hprodImpl : ∀ s ∈ p.support,
      Bounded (Fintype.card ι * (h * h')) (∏ l, (a l ^ s l * b l ^ (h - s l))) := by
    intro s hspImpl
    refine ⟨(totalDegree_finsetProd _ _).trans ?_, ?_⟩
    · refine (Finset.sum_le_sum fun l _ => (hfac s hspImpl l).1).trans ?_
      simp
    · change supportCoeff _ ≤ _
      refine (supportCoeffBound_5 _ _).trans ?_
      refine (Finset.prod_le_prod fun l _ => (hfac s hspImpl l).2).trans ?_
      rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
  refine ⟨∑ s ∈ p.support, C (p.coeff s) * ∏ l, (a l ^ s l * b l ^ (h - s l)), ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hspImpl => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hprodImpl s hspImpl).1.trans (by rw [mul_assoc]; omega)
  · change supportCoeff _ ≤ _
    refine (supportCoeffBound _ _).trans ?_
    calc ∑ s ∈ p.support, supportCoeff (C (p.coeff s) * ∏ l, (a l ^ s l * b l ^ (h - s l)))
        ≤ ∑ s ∈ p.support, (p.coeff s).natAbs * 2 ^ (Fintype.card ι * (h * h')) := by
          refine Finset.sum_le_sum fun s hspImpl => (supportCoeffBound_2 _ _).trans ?_
          rw [C_apply, supportCoeffLeNatAbs]
          exact Nat.mul_le_mul_left _ (hprodImpl s hspImpl).2
      _ = (∑ s ∈ p.support, (p.coeff s).natAbs) * 2 ^ (Fintype.card ι * (h * h')) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ h * 2 ^ (Fintype.card ι * (h * h')) := Nat.mul_le_mul_right _ hp.2
      _ = 2 ^ (h + Fintype.card ι * h * h') := by rw [← pow_add, mul_assoc]
  · have logHeightLeFinrank : aeval w p = ∑ s ∈ p.support, algebraMap ℤ K (p.coeff s) * ∏ l, w l ^ s l := by
      rw [aeval_def]
      exact eval₂_eq' _ _ _
    rw [logHeightLeFinrank, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun s hspImpl => ?_
    simp only [map_mul, aeval_C, map_prod, map_pow]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    have hslImpl : s l + (h - s l) = h := by have := hs s hspImpl l; omega
    rw [← hw l, show aeval y (b l) ^ h = aeval y (b l) ^ s l * aeval y (b l) ^ (h - s l) by
      rw [← pow_add, hslImpl]]
    ring

private theorem quotOfSizeCard {ι : Type} [Fintype ι] {w : ι → K} {h h' : ℕ}
    (hw : ∀ l, QuotOfSize h' y (w l)) {x : K} (hx : QuotOfSize h w x) :
    QuotOfSize (h + Fintype.card ι * h * h') y x := by
  choose a b ha hb hb0Impl hab using hw
  obtain ⟨p, q, hp, hq, hq0Impl, hpq⟩ := hx
  obtain ⟨p', hp', hpe⟩ := aevalIdentity_49 a b ha hb hab p hp
  obtain ⟨q', hq', hqe⟩ := aevalIdentity_49 a b ha hb hab q hq
  have hB : aeval y (∏ l, b l ^ h) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => by rw [map_pow]; exact pow_ne_zero _ (hb0Impl l)
  refine ⟨p', q', hp', hq', by rw [hqe]; exact mul_ne_zero hq0Impl hB, ?_⟩
  rw [hqe, hpe, ← hpq]
  ring

end Quotients

section Pair
variable (P : Pair)

private theorem quotOfSize_28 (b : Fin (P.M + 1)) : QuotOfSize 1 P.x (P.x b) :=
  ⟨X b, 1, boundedDegreeMvPolynomial b, boundedDegreeMvPolynomial_2 1, by simp, by simp⟩

private theorem quotOfSize_25 (j b : Fin (P.M + 1)) :
    QuotOfSize 1 P.x (P.x j / P.x b) := by
  refine ⟨X j, X b, boundedDegreeMvPolynomial j, boundedDegreeMvPolynomial b, by simpa using P.x_ne b, ?_⟩
  have := P.x_ne b
  rw [aeval_X, aeval_X]
  field_simp

end Pair

section CoeffCondition
variable {G : ℕ → ℕ}

private theorem powBoundInProof_1762 (a b : ℕ) : (b + 2) ^ 100 ≤ arithmeticInProof a b := by
  unfold arithmeticInProof
  have h : 100 ≤ (a + 10) ^ 2 :=
    calc 100 = 10 ^ 2 := by norm_num
      _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact (Nat.pow_le_pow_left (by omega) 100).trans (Nat.pow_le_pow_right (by omega) h)

private theorem addBound_481 (hbig : ∀ b, (b + 2) ^ 100 ≤ G b) (b : ℕ) :
    b * b + 4 * b + 4 ≤ G b := by
  have h := (Nat.pow_le_pow_right (show 0 < b + 2 by omega) (show 2 ≤ 100 by norm_num)).trans
    (hbig b)
  have : (b + 2) ^ 2 = b * b + 4 * b + 4 := by ring
  omega

end CoeffCondition

section Sections
variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem quotOfSize_22 (hbig : ∀ b, (b + 2) ^ 100 ≤ G b) {g : ℕ}
    (hP : AlgebraicIndependentAlgOfSize g P T) {m k N : ℕ} {f : Fin N → P.K} (C : PairForm.UniformlyEncardCondition P m k f)
    (hC : DenBoundedDegreeCondition g C) (hJImpl : ∀ t a l, QuotOfSize (G g) P.x (P.matrixDet (C.u t a l)))
    (i : Fin N) : QuotOfSize (G (G g)) P.x (f i) := by
  classical
  obtain ⟨t, ht, hst⟩ : ∃ t ∈ Finset.univ.filter (fun t => C.chartImpl t = 0),
      specIdentity_3 P 0 (C.r t * C.s t) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [C.partition 0]; exact Nat.cast_ne_zero.2 C.den_pos.ne')
  have hs : specIdentity_3 P (C.chartImpl t) (C.s t) ≠ 0 := by
    rw [(Finset.mem_filter.1 ht).2]
    unfold specIdentity_3 at hst ⊢
    rw [map_mul] at hst
    exact right_ne_zero_of_mul hst
  have hsq := addBound_481 hbig g
  have hgg := Nat.zero_le (g * g)
  have h1 : 1 ≤ G g := by linarith
  have hAckIdentity_2 : 4 * g ≤ G g := by linarith
  let W : Option (Fin (P.M + 1)) ⊕ (Fin C.algebraMapIff × Fin m) → P.K :=
    Sum.elim (fun o => o.elim (P.x (C.chartImpl t)) fun j => P.x j / P.x (C.chartImpl t))
      fun q => P.matrixDet (C.u t q.1 q.2)
  have hW : ∀ l, QuotOfSize (G g) P.x (W l) := by
    rintro ((_ | j) | ⟨a, l⟩)
    · exact quotOfSize (quotOfSize_28 P (C.chartImpl t)) h1
    · change QuotOfSize _ _ (P.x j / P.x (C.chartImpl t))
      exact quotOfSize (quotOfSize_25 P j (C.chartImpl t)) h1
    · exact hJImpl t a l
  have hX : ∀ q,
      supportCoeff (X q : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.algebraMapIff × Fin m)) ℤ) = 1 :=
    fun q => by rw [X, supportCoeffLeNatAbs, Int.natAbs_one]
  have hdegImpl : (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.algebraMapIff × Fin m)) ℤ)
        ).totalDegree ≤ k + (g + m) := by
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
      refine (totalDegree_mul _ _).trans (add_le_add
        ((totalDegree_rename_le _ _).trans (hC.2.2.1 t i a).1) ?_)
      refine (totalDegree_finsetProd _ _).trans ?_
      simp [totalDegree_X]
  have hl1Impl : supportCoeff (X (Sum.inl none) ^ k * ∑ a, rename (Sum.inl ∘ some) (C.c t i a) *
      ∏ l, (X (Sum.inr (a, l)) : MvPolynomial (Option (Fin (P.M + 1)) ⊕ (Fin C.algebraMapIff × Fin m)) ℤ))
        ≤ C.algebraMapIff * 2 ^ g := by
    refine (supportCoeffBound_2 _ _).trans ?_
    refine (Nat.mul_le_mul ((supportCoeffBound_7 _ _).trans (by rw [hX, one_pow]))
      ((supportCoeffBound _ _).trans (Finset.sum_le_sum (g := fun _ => 2 ^ g) fun a _ => ?_))).trans
      (by simp)
    refine (supportCoeffBound_2 _ _).trans ?_
    refine (Nat.mul_le_mul ((supportCoeffBound_9 _ _).trans (hC.2.2.1 t i a).2)
      ((supportCoeffBound_5 _ _).trans (Finset.prod_le_one fun l _ => (hX _).le))).trans (mul_one _).le
  have hRangeEqBy_2 : C.algebraMapIff ≤ 2 ^ g :=
    (show C.algebraMapIff ≤ g by have := hC.1; omega).trans Nat.lt_two_pow_self.le
  have hquot : QuotOfSize (G g) W (f i) := by
    refine ⟨_, _,
      boundedDegree (⟨hdegImpl.trans (by have := hC.1; omega), hl1Impl.trans ?_⟩ : Bounded (4 * g) _) hAckIdentity_2,
      boundedDegree (boundedDegreeRename (Sum.inl ∘ some) (hC.2.1 t).1) (by linarith), ?_, ?_⟩
    · calc C.algebraMapIff * 2 ^ g ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ hRangeEqBy_2
        _ = 2 ^ (2 * g) := by ring
        _ ≤ 2 ^ (4 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · rwa [aeval_rename]
    · have he := C.expand t i
      unfold specIdentity_3 at he
      simp only [map_mul, map_pow, map_sum, map_prod, aeval_X, aeval_rename]
      change aeval (fun j => P.x j / P.x (C.chartImpl t)) (C.s t) * f i =
        P.x (C.chartImpl t) ^ k * ∑ a, aeval (fun j => P.x j / P.x (C.chartImpl t)) (C.c t i a) *
          ∏ l, P.matrixDet (C.u t a l)
      rw [← he]
      have := pow_ne_zero k (P.x_ne (C.chartImpl t))
      field_simp
  have hcard : Fintype.card (Option (Fin (P.M + 1)) ⊕ (Fin C.algebraMapIff × Fin m)) ≤ G g := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have hM := hP.1
    have hc := hC.1
    have htm : C.algebraMapIff * m ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    linarith
  refine quotOfSize (quotOfSizeCard hW hquot) ?_
  have hh := hbig (G g)
  calc G g + Fintype.card (Option (Fin (P.M + 1)) ⊕ (Fin C.algebraMapIff × Fin m)) * G g * G g
      ≤ G g + G g * G g * G g := by gcongr
    _ ≤ (G g + 2) ^ 3 := by nlinarith
    _ ≤ (G g + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G (G g) := hh

end Sections

theorem hGPowBound : MonotoneConditionCondition_8 := by
  classical
  intro a₀ G G' stepsInProof placeCarrier_2 g P T m k N f C hf hP hD hC
  obtain ⟨⟨-, hcastInProof⟩, hG'⟩ := stepsInProof
  have hbig : ∀ b, (b + 2) ^ 100 ≤ G b := fun b => (powBoundInProof_1762 a₀ b).trans (hcastInProof b)
  have hidImpl : id ≤ G := fun b => by
    have := addBound_481 hbig b
    have := Nat.zero_le (b * b)
    simp only [id]
    linarith
  have hlev : ∀ {i : ℕ}, i ≤ 9 → G^[i] g ≤ G' g := fun hi =>
    (Function.monotone_iterate_of_id_le hidImpl hi g).trans (hG' g)
  have hsq := addBound_481 hbig g
  have hgg := Nat.le_mul_self g
  have liftInProof_38 : G (G g) ≤ G' g := hlev (i := 2) (by norm_num)
  have hG1Impl : G g ≤ G' g := hlev (i := 1) (by norm_num)
  have hDerivativeIdentity_2 : g ≤ G' g := le_trans (by linarith) hG1Impl
  have honeImpl : 1 ≤ G' g := le_trans (by linarith) hG1Impl
  have hJImpl : ∀ t a l, QuotOfSize (G g) P.x (P.matrixDet (C.u t a l)) :=
    fun t a l => ((placeCarrier_2 g P T hP).2 hD).2 _ fun i => hC.2.2.2 t a l i
  have hsecImpl : ∀ i, QuotOfSize (G (G g)) P.x (f i) := quotOfSize_22 hbig hP C hC hJImpl
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by simpa using Function.ne_iff.1 hf
  obtain ⟨j₀, hMulLeAdd⟩ := P.proper
  have hcb := hC.1
  let e := (Fintype.equivFin
    {q : Fin C.measurableSetLeVolume × Fin C.algebraMapIff × Fin m // P.matrixDet (C.u q.1 q.2.1 q.2.2) ≠ 0}).symm
  refine ⟨_, C.den * (C.measurableSetLeVolume * C.algebraMapIff * 2 ^ g * 2 ^ g + 1),
    fun a => C.u (e a).1.1 (e a).1.2.1 (e a).1.2.2, ?_, ?_, fun i => quotOfSize (hsecImpl i) liftInProof_38,
    Nat.mul_pos C.den_pos (Nat.succ_pos _), fun a i => hC.2.2.2 _ _ _ i, fun a => (e a).2, ?_⟩
  ·
    refine (Fintype.card_subtype_le _).trans ?_
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc C.measurableSetLeVolume * (C.algebraMapIff * m) ≤ g * (g * g) := by gcongr <;> omega
      _ = g ^ 3 := by ring
  ·
    have hlt : g < 2 ^ g := Nat.lt_two_pow_self
    have hX1 : 1 ≤ 2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 5 * g + 1 ≤ G' g := le_trans (by linarith) hG1Impl
    calc C.den * (C.measurableSetLeVolume * C.algebraMapIff * 2 ^ g * 2 ^ g + 1)
        ≤ 2 ^ g * (2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g + 2 ^ g * 2 ^ g * 2 ^ g * 2 ^ g) := by
          gcongr <;> omega
      _ = 2 ^ (5 * g + 1) := by ring
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) h5
  ·
    intro F _ _ z hz
    have hmem : ∀ {s : ℕ} {y : P.K}, QuotOfSize s P.x y → s ≤ G' g → y ∈ z.A :=
      fun hy hs => hz _ (quotOfSize hy hs)
    have hx : ∀ b, P.x b ∈ z.A := fun b => hmem (quotOfSize_28 P b) honeImpl
    have hxi : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => hmem (quotOfSize_13 (quotOfSize_28 P b)) honeImpl
    have hf : ∀ i, f i ∈ z.A := fun i => hmem (hsecImpl i) liftInProof_38
    have hfi : (f i₀)⁻¹ ∈ z.A := hmem (quotOfSize_13 (hsecImpl i₀)) liftInProof_38
    have hgi : (aeval P.x (P.g j₀))⁻¹ ∈ z.A :=
      hmem (quotOfSize_13 (quotOfSizeAeval (hP.2.2.2 j₀))) hDerivativeIdentity_2
    have hJLeIsLocalRing : ∀ t a l, P.matrixDet (C.u t a l) ∈ z.A := fun t a l => hmem (hJImpl t a l) hG1Impl
    have hJi : ∀ t a l, (P.matrixDet (C.u t a l))⁻¹ ∈ z.A :=
      fun t a l => hmem (quotOfSize_13 (hJImpl t a l)) hG1Impl
    have hum : ∀ t a l i, C.u t a l i ∈ z.A := fun t a l i => hmem (hC.2.2.2 t a l i) hDerivativeIdentity_2
    have hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A :=
      fun t a l i => hmem (quotOfSize_13 (hC.2.2.2 t a l i)) hDerivativeIdentity_2
    have hy : z.val (f i₀) ≠ 0 := (eqOrNeInvZeroEq z (hf i₀) hfi hi₀).2
    choose tFImpl relIntermediateField constantHImpl hbF huF using fun w : FinitePlace F =>
      existsExistsMaxImageUniv P C z hx hxi hf hJLeIsLocalRing hum hui hy
        (R := C.den * (C.measurableSetLeVolume * C.algebraMapIff * 2 ^ g * 2 ^ g + 1)) (Dvd.intro _ rfl) w
    choose addBoundGt aI hgIImpl hbIImpl using fun w : InfinitePlace F =>
      prodBound_3 P C z hx hxi hf hJLeIsLocalRing hy
        (R := C.den * (C.measurableSetLeVolume * C.algebraMapIff * 2 ^ g * 2 ^ g + 1))
        (Lr := 2 ^ g) (IsOpenIsConnectedCondition := 2 ^ g) w
        (fun t ξ hξ => (aevalLeSupport_3 w ξ hξ _).trans (Nat.cast_le.2 (hC.2.1 t).2.2))
        (fun t i a ξ hξ =>
          (aevalLeSupport_3 w ξ hξ _).trans (Nat.cast_le.2 (hC.2.2.1 t i a).2))
        (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ C.den_pos))
    refine ⟨fun h => hy (congrFun h i₀), fun a => (eqOrNeInvZeroEq z (hJLeIsLocalRing _ _ _) (hJi _ _ _) (e a).2).2,
      fun a i => (eqOrNeInvZeroEq z (hum _ _ _ _) (hui _ _ _ _) (C.unit _ _ _ i).1).2, ⟨j₀, ?_⟩,
      fun l w => e.symm ⟨(addBoundGt w, aI w, l), hgIImpl w l⟩, fun l w => e.symm ⟨(tFImpl w, relIntermediateField w, l), constantHImpl w l⟩,
      ?_, ?_, ?_⟩
    · rw [← (mvPolynomialIdentity_3 z P.x hx (P.g j₀)).2]
      exact (eqOrNeInvZeroEq z (mvPolynomialIdentity_3 z P.x hx (P.g j₀)).1 hgi hMulLeAdd).2
    · intro w i
      simpa only [Equiv.apply_symm_apply] using hbIImpl w i
    · intro w i
      simpa only [Equiv.apply_symm_apply] using hbF w i
    · intro w hR hM l i
      simpa only [Equiv.apply_symm_apply] using huF w hR hM l i

end Arithmetic.V.GrowthSteps
