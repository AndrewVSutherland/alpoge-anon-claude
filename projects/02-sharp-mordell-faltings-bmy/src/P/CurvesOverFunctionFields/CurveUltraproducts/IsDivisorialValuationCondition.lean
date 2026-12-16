import P.CurvesOverFunctionFields.CurveUltraproducts.Frames
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.Parshin.UnivFilterCondition.OrdXSubCDvdSubCEvalTheory

open FunctionFieldCurves Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section Ord

variable [IrreducibleSubmoduleCondition k K]

theorem fNeValuationIdentity_3 (hL : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl k K) {f : K} {a : k} (ha : a ≠ 0)
    (h : Q.oneLeFinrank 1 (f - algebraMap k K a)) : f ≠ 0 ∧ Q.valuationIdentity f = 0 := by
  have rEqZero : Q.oneLeFinrank 0 f := by
    have h2 : f = (f - algebraMap k K a) + algebraMap k K a := by ring
    rw [h2]
    exact hL.addValuationWithTop k K Q 0 _ _ (Q.leTransInProof (by norm_num) h) (Q.algebraMapInProof_4 hL.ratFunc a)
  have hNeInProof : f ≠ 0 := by
    intro hf
    rw [hf, zero_sub] at h
    have h3 := Q.unfoldMapNeg hL.unfoldVAdd h
    rw [neg_neg] at h3
    exact ha (Q.cEqZero_2 hL.ratFunc h3)
  refine ⟨hNeInProof, ?_⟩
  have h0 : 0 ≤ Q.valuationIdentity f := (Q.valuationIdentityIff hNeInProof).mp rEqZero
  by_contra h1
  have h1Impl : Q.oneLeFinrank 1 f := (Q.valuationIdentityIff hNeInProof).mpr (by omega)
  have h3 := Q.subEqAddNeg hL.unfoldVAdd hL.addValuationWithTop h1Impl h
  rw [sub_sub_cancel] at h3
  exact ha (Q.cEqZero_2 hL.ratFunc h3)

theorem mvPolynomialAeval_22 (hL : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl k K) {x : K} (hx : Q.oneLeFinrank 0 x) (p : k[X]) :
    Q.oneLeFinrank 0 (aeval x p) := by
  induction p using Polynomial.induction_on with
  | C a => simpa [aeval_C] using Q.algebraMapInProof_4 hL.ratFunc a
  | add p q hp hq => rw [map_add]; exact hL.addValuationWithTop k K Q 0 _ _ hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    simpa using Q.algebraMapInProof_3 hL.unfoldVAdd ih hx

theorem mvPolynomialAeval_30 (hL : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl k K) {x : K} {c : k} (hx : Q.oneLeFinrank 0 x)
    (ht : Q.oneLeFinrank 1 (x - algebraMap k K c)) (q : k[X]) :
    Q.oneLeFinrank 1 (aeval x q - algebraMap k K (q.eval c)) := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := c)
  have h2 : aeval x q - algebraMap k K (q.eval c) = (x - algebraMap k K c) * aeval x s := by
    have h3 := congrArg (aeval x) hs
    simpa [map_sub, aeval_C, aeval_X, map_mul] using h3
  rw [h2]
  simpa using Q.algebraMapInProof_3 hL.unfoldVAdd ht (mvPolynomialAeval_22 hL Q hx s)

end Ord

def IsDivisorialValuationCondition (x : K) (c : k) (r : K) : Prop :=
  ∃ p q : k[X], q.eval c ≠ 0 ∧ r = aeval x p / aeval x q

section CoeffEvalCondition

variable {x : K} {c : k}

theorem aevalInProof_75 (p : k[X]) : IsDivisorialValuationCondition x c (aeval x p) :=
  ⟨p, 1, by simp, by simp⟩

theorem hqEvalMul (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) {r s : K} (hr : IsDivisorialValuationCondition x c r) (hs : IsDivisorialValuationCondition x c s) : IsDivisorialValuationCondition x c (r + s) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨p', q', hq', rfl⟩ := hs
  refine ⟨p * q' + p' * q, q * q', by simp [eval_mul, hq, hq'], ?_⟩
  rw [div_add_div _ _ (hU q hq) (hU q' hq')]
  simp only [map_add, map_mul]
  ring

theorem hqEvalMul_2 {r s : K} (hr : IsDivisorialValuationCondition x c r) (hs : IsDivisorialValuationCondition x c s) : IsDivisorialValuationCondition x c (r * s) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨p', q', hq', rfl⟩ := hs
  refine ⟨p * p', q * q', by simp [eval_mul, hq, hq'], ?_⟩
  rw [div_mul_div_comm]
  simp [map_mul]

theorem sumMembership_68 (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsDivisorialValuationCondition x c (f i)) :
    IsDivisorialValuationCondition x c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aevalInProof_75 (x := x) (c := c) 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact hqEvalMul hU (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem derivativeEvalPow (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0) (D : Derivation k K K) (hD : D x = 1) {r : K} (hr : IsDivisorialValuationCondition x c r) :
    IsDivisorialValuationCondition x c (D r) := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  refine ⟨q * derivative p - p * derivative q, q ^ 2, by simp [eval_pow, hq], ?_⟩
  have h0 := hU q hq
  rw [Derivation.leibniz_div, D.map_aeval, D.map_aeval, hD]
  simp only [smul_eq_mul, mul_one, map_sub, map_mul, map_pow]
  field_simp

theorem valuationEqAlgebraMap (x : K) (c : k) {q : k[X]} (hq : q ≠ 0) :
    ∃ (m : ℕ) (q₁ : k[X]), q₁.eval c ≠ 0 ∧ aeval x q = (x - algebraMap k K c) ^ m * aeval x q₁ := by
  obtain ⟨q₁, h, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq c
  refine ⟨q.rootMultiplicity c, q₁, fun h0 => hn (dvd_iff_isRoot.mpr h0), ?_⟩
  conv_lhs => rw [h]
  simp [map_mul, map_pow, map_sub, aeval_X, aeval_C]

theorem ratioEqZero (hU : ∀ q : k[X], q.eval c ≠ 0 → aeval x q ≠ 0)
    (ht0Impl : x - algebraMap k K c ≠ 0) {r : K} (hr : r ∈ k⟮x⟯) :
    ∃ m : ℕ, IsDivisorialValuationCondition x c ((x - algebraMap k K c) ^ m * r) := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k r).mp hr
  by_cases hq : aeval x q = 0
  · exact ⟨0, by simpa [hq] using aevalInProof_75 (x := x) (c := c) 0⟩
  have hq0Impl : q ≠ 0 := by rintro rfl; simp at hq
  obtain ⟨m, q₁, hq₁, he⟩ := valuationEqAlgebraMap x c hq0Impl
  refine ⟨m, p, q₁, hq₁, ?_⟩
  rw [he]
  have h1 := hU q₁ hq₁
  field_simp

end CoeffEvalCondition

section ordInProof_12

variable [IrreducibleSubmoduleCondition k K] {x : K} {c : k}

theorem aevalNeValuationIdentity (hL : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl k K) (hx : Q.oneLeFinrank 0 x)
    (ht : Q.oneLeFinrank 1 (x - algebraMap k K c)) {q : k[X]} (hq : q.eval c ≠ 0) :
    aeval x q ≠ 0 ∧ Q.valuationIdentity (aeval x q) = 0 :=
  fNeValuationIdentity_3 hL Q hq (mvPolynomialAeval_30 hL Q hx ht q)

theorem divEqMulInvAeval (hL : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl k K) (hx : Q.oneLeFinrank 0 x)
    (ht : Q.oneLeFinrank 1 (x - algebraMap k K c)) {r : K} (hr : IsDivisorialValuationCondition x c r) : Q.oneLeFinrank 0 r := by
  obtain ⟨p, q, hq, rfl⟩ := hr
  obtain ⟨h0, hordImpl⟩ := aevalNeValuationIdentity hL Q hx ht hq
  rw [div_eq_mul_inv]
  have hi : Q.oneLeFinrank 0 (aeval x q)⁻¹ := Or.inr (by rw [Q.orderIdentity hL.unfoldVAdd h0, hordImpl]; simp)
  simpa using Q.algebraMapInProof_3 hL.unfoldVAdd (mvPolynomialAeval_22 hL Q hx p) hi

theorem valuationIdentityAlgebraMap_2 (hL : CardInjectiveSupportMonomialPrimes) (Q : PlaceImpl k K) (hx : Q.oneLeFinrank 0 x)
    (ht : Q.oneLeFinrank 1 (x - algebraMap k K c)) (ht0Impl : x - algebraMap k K c ≠ 0) {r : K}
    (hr : r ∈ k⟮x⟯) (hr0 : Q.oneLeFinrank 0 r) : IsDivisorialValuationCondition x c r := by
  have he : 1 ≤ Q.valuationIdentity (x - algebraMap k K c) := (Q.valuationIdentityIff ht0Impl).mp ht
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k r).mp hr
  by_cases hq : aeval x q = 0
  · simpa [hq] using aevalInProof_75 (x := x) (c := c) 0
  by_cases hp : aeval x p = 0
  · simpa [hp] using aevalInProof_75 (x := x) (c := c) 0
  have hq0Impl : q ≠ 0 := by rintro rfl; simp at hq
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨m, q₁, hq₁, hqe⟩ := valuationEqAlgebraMap x c hq0Impl
  obtain ⟨m', p₁, hp₁, hpe⟩ := valuationEqAlgebraMap x c hp0
  obtain ⟨hCastPosIdentity_4, hUpdateOfNeIdentity⟩ := aevalNeValuationIdentity hL Q hx ht hq₁
  obtain ⟨hValueNonneg_113, hp₁o⟩ := aevalNeValuationIdentity hL Q hx ht hp₁
  by_cases hmm : m ≤ m'
  · refine ⟨(X - C c) ^ (m' - m) * p₁, q₁, hq₁, ?_⟩
    rw [hqe, hpe, map_mul, map_pow, map_sub, aeval_X, aeval_C]
    have hpowImpl : (x - algebraMap k K c) ^ m' =
        (x - algebraMap k K c) ^ m * (x - algebraMap k K c) ^ (m' - m) := by
      rw [← pow_add]; congr 1; omega
    rw [hpowImpl]
    field_simp
  · exfalso
    have hNeInProof : aeval x p / aeval x q ≠ 0 := div_ne_zero hp hq
    have h1 := (Q.valuationIdentityIff hNeInProof).mp hr0
    rw [Q.valuationIdentityIdentity_2 hL.unfoldVAdd hp hq, hpe, hqe, hL.unfoldVAdd k K Q _ _ (pow_ne_zero _ ht0Impl) hValueNonneg_113,
      hL.unfoldVAdd k K Q _ _ (pow_ne_zero _ ht0Impl) hCastPosIdentity_4, Q.orderIdentity_3 hL.unfoldVAdd ht0Impl,
      Q.orderIdentity_3 hL.unfoldVAdd ht0Impl, hp₁o, hUpdateOfNeIdentity] at h1
    have h2 : (m' : ℤ) + 1 ≤ m := by omega
    nlinarith

end ordInProof_12

theorem valuationIdentityDistinct_4 [IrreducibleSubmoduleCondition k K] (hL : CardInjectiveSupportMonomialPrimes) (X : Frame k K) (Q : PlaceImpl k K) {h : K}
    (hh : h ≠ 0) {m : ℕ} (hm : Q.valuationIdentity h = m + 1) : X.D h ≠ 0 ∧ Q.valuationIdentity (X.D h) = m - X.K Q := by
  have : CharZero k := IrreducibleSubmoduleCondition.charZeroInProof (F := K)
  set z := Q.aevalIff_4 with ratFunc_83
  have hz : Q.valuationIdentity z = 1 := Q.evalIdentity_6 hL.ratFunc_3
  have hz0Impl : z ≠ 0 := Q.aevalIffNeZero hL.ratFunc_3
  have hnc : ∀ c : k, z ≠ algebraMap k K c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, Q.valuationEqWithZero] at hz; exact absurd hz (by norm_num)
    · rw [hc, hL.ratFunc k K Q c h0] at hz; exact absurd hz (by norm_num)
  obtain ⟨SizedSubringUnivDescPochhammerClass, hDz⟩ := hL.frameCondition k K z hnc
  have hMem_2 := hL.derivationCondition k K SizedSubringUnivDescPochhammerClass X.D z hDz
  obtain ⟨hRatFuncFrameCondition_4, hValuationIdentity_8⟩ := X.valuationIdentityDistinct hL.ratFunc hL.frameCondition hL.derivationCondition hL.ratFunc_9 Q hz
  have edgeInProof_6 : ∀ f ∈ Q.R, SizedSubringUnivDescPochhammerClass f ∈ Q.R := by
    have hE := hL.ratFunc_11 k K Q z (SizedSubringUnivDescPochhammerClass.restrictScalars ℤ) 0 hz (by intro c; simp)
    have h1 : (SizedSubringUnivDescPochhammerClass.restrictScalars ℤ) z ∈ Q.R := by
      rw [Derivation.restrictScalars_apply, hDz]; exact Q.R.one_mem
    intro f hf
    exact hE.1.mpr h1 f hf
  set w := h / z ^ (m + 1) with starInProof_8
  have hPowEqPolynomial_2 : z ^ (m + 1) ≠ 0 := pow_ne_zero _ hz0Impl
  have hw0 : w ≠ 0 := div_ne_zero hh hPowEqPolynomial_2
  have hwo : Q.valuationIdentity w = 0 := by
    rw [starInProof_8, Q.valuationIdentityIdentity_2 hL.unfoldVAdd hh hPowEqPolynomial_2, Q.orderIdentity_3 hL.unfoldVAdd hz0Impl, hm, hz]; push_cast; ring
  have hLogLeR : w ∈ Q.R := (hL.placeCondition_2 k K Q w).mpr (Or.inr hwo.ge)
  have hDw : Q.oneLeFinrank 0 (SizedSubringUnivDescPochhammerClass w) := (hL.placeCondition_2 k K Q _).mp (edgeInProof_6 w hLogLeR)
  have hHEqEval : h = z ^ (m + 1) * w := by rw [starInProof_8]; field_simp
  set v := Q.val w with hvdef
  have hv1 : Q.oneLeFinrank 1 (w - algebraMap k K v) := Q.algebraMapInProof_8 hL.ratFunc_2 (Or.inr hwo.ge)
  have hv0Impl : v ≠ 0 := by
    intro hvImpl
    rw [hvImpl, map_zero, sub_zero] at hv1
    have h2 := (Q.valuationIdentityIff hw0).mp hv1
    omega
  set u := ((m + 1 : ℕ) : K) * w + z * SizedSubringUnivDescPochhammerClass w with hudef
  have hPowIdentity_817 : SizedSubringUnivDescPochhammerClass h = z ^ m * u := by
    rw [hHEqEval, Derivation.leibniz, Derivation.leibniz_pow, hDz, hudef]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_one]
    push_cast
    ring
  have hu : Q.oneLeFinrank 1 (u - algebraMap k K (((m + 1 : ℕ) : k) * v)) := by
    have h2 : u - algebraMap k K (((m + 1 : ℕ) : k) * v) =
        algebraMap k K ((m + 1 : ℕ) : k) * (w - algebraMap k K v) + z * SizedSubringUnivDescPochhammerClass w := by
      rw [hudef, map_mul, map_natCast]; ring
    rw [h2]
    refine hL.addValuationWithTop k K Q 1 _ _ ?_ ?_
    · simpa using Q.algebraMapInProof_3 hL.unfoldVAdd (Q.algebraMapInProof_4 hL.ratFunc ((m + 1 : ℕ) : k)) hv1
    · simpa using Q.algebraMapInProof_3 hL.unfoldVAdd (Or.inr hz.ge : Q.oneLeFinrank 1 z) hDw
  obtain ⟨hu0, huo⟩ := fNeValuationIdentity_3 hL Q
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hv0Impl) hu
  have hMvPolynomialIdentity_7 : X.D h = X.D z * (z ^ m * u) := by
    have h3 := congrArg (fun D' : Derivation k K K => D' h) hMem_2
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    rw [h3, hPowIdentity_817]
  have hzmImpl : z ^ m ≠ 0 := pow_ne_zero _ hz0Impl
  refine ⟨?_, ?_⟩
  · rw [hMvPolynomialIdentity_7]; exact mul_ne_zero hRatFuncFrameCondition_4 (mul_ne_zero hzmImpl hu0)
  · rw [hMvPolynomialIdentity_7, hL.unfoldVAdd k K Q _ _ hRatFuncFrameCondition_4 (mul_ne_zero hzmImpl hu0), hL.unfoldVAdd k K Q _ _ hzmImpl hu0,
      Q.orderIdentity_3 hL.unfoldVAdd hz0Impl, hz, huo, hValuationIdentity_8]
    ring

end Arithmetic.Parshin.UnivFilterCondition.OrdXSubCDvdSubCEvalTheory

namespace Arithmetic.Parshin.UnivFilterCondition

open FunctionFieldCurves Polynomial IntermediateField OrdXSubCDvdSubCEvalTheory

theorem hspanAlgebraMap : MatrixConditionIndepCondition_3 := by
  intro hL hDx k K _ _ _ _ X Q n e a hx hspanImpl hreg
  obtain ⟨hnc, -, hK⟩ := hDx k K X Q
  set c := Q.val X.x with hc
  set t := X.x - algebraMap k K c with htdef
  have ht1Impl : Q.oneLeFinrank 1 t := Q.algebraMapInProof_8 hL.ratFunc_2 hx
  have ht0Impl : t ≠ 0 := sub_ne_zero.mpr (hnc c)
  have he1 : 1 ≤ Q.valuationIdentity t := (Q.valuationIdentityIff ht0Impl).mp ht1Impl
  have hKQ : X.K Q = Q.valuationIdentity t - 1 := by
    have h1 : (1 : k) • X.x + algebraMap k K (-c) = t := by
      rw [one_smul, map_neg, ← sub_eq_add_neg]
    have h2 := hK 1 (-c) one_ne_zero (by rw [h1]; omega)
    rwa [h1] at h2
  obtain ⟨E, hE⟩ : ∃ E : ℕ, Q.valuationIdentity t = E := ⟨(Q.valuationIdentity t).toNat, by omega⟩
  suffices hE1 : E = 1 by rw [hKQ, hE, hE1]; norm_num
  by_contra hE1
  have hU : ∀ q : k[X], q.eval c ≠ 0 → aeval X.x q ≠ 0 := fun q hq =>
    (aevalNeValuationIdentity hL Q hx ht1Impl hq).1
  let M : K → Prop := fun h => ∃ r : Fin n → K, (∀ j, IsDivisorialValuationCondition X.x c (r j)) ∧ h = ∑ j, r j * e j
  have naturalInProof_41 : ∀ h, M h → Q.oneLeFinrank 0 h := by
    rintro h ⟨r, hr, rfl⟩
    refine Q.sumMembership hL.addValuationWithTop _ 0 _ fun j _ => ?_
    simpa using Q.algebraMapInProof_3 hL.unfoldVAdd (divEqMulInvAeval hL Q hx ht1Impl (hr j)) (hreg j).1
  have ha : ∀ j l, IsDivisorialValuationCondition X.x c (a j l : K) := fun j l =>
    valuationIdentityAlgebraMap_2 hL Q hx ht1Impl ht0Impl (a j l).2 ((hreg j).2.2 l)
  have algebraMapInProof_159 : ∀ h, M h → M (X.D h) := by
    rintro h ⟨r, hr, rfl⟩
    refine ⟨fun l => X.D (r l) + ∑ j, r j * (a j l : K), fun l => hqEvalMul hU
      (derivativeEvalPow hU X.D X.hD (hr l)) (sumMembership_68 hU _ _ fun j _ => hqEvalMul_2 (hr j) (ha j l)), ?_⟩
    rw [map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, (hreg _).2.1, IntermediateField.smul_def,
      Finset.mul_sum, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm, Finset.sum_comm (f := fun x i => r i * (a i x : K) * e x)]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hz := Q.evalIdentity_6 hL.ratFunc_3
  have hz0Impl := Q.aevalIffNeZero hL.ratFunc_3
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (hspanImpl ▸ Submodule.mem_top (x := Q.aevalIff_4))
  choose m hm using fun j => ratioEqZero hU ht0Impl (b j).2
  let N := ∑ j, m j
  have hmN : ∀ j, m j ≤ N := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hM0Impl : M (t ^ N * Q.aevalIff_4) := by
    refine ⟨fun j => t ^ N * (b j : K), fun j => ?_, ?_⟩
    · have h1 : t ^ N * (b j : K) = t ^ (N - m j) * (t ^ m j * b j) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hmN j)]
      show IsDivisorialValuationCondition X.x c (t ^ N * (b j : K))
      rw [h1]
      refine hqEvalMul_2 ?_ (hm j)
      have h2 := aevalInProof_75 (x := X.x) (c := c) ((Polynomial.X - C c) ^ (N - m j))
      rwa [map_pow, map_sub, aeval_X, aeval_C] at h2
    · rw [← hb, Finset.mul_sum]
      simp only [IntermediateField.smul_def, smul_eq_mul, mul_assoc]
  have hdesc : ∀ j : ℕ, ∀ h, M h → h ≠ 0 → Q.valuationIdentity h = 1 + j * E → False := by
    intro j
    induction j with
    | zero =>
      intro h hM hh ho
      obtain ⟨hD0, hIsOpenEqIsOpenBall⟩ := valuationIdentityDistinct_4 hL X Q hh (m := 0) (by rw [ho]; simp)
      have h1 := (Q.valuationIdentityIff hD0).mp (naturalInProof_41 _ (algebraMapInProof_159 h hM))
      rw [hIsOpenEqIsOpenBall, hKQ, hE] at h1
      push_cast at h1
      omega
    | succ j ih =>
      intro h hM hh ho
      obtain ⟨hD0, hIsOpenEqIsOpenBall⟩ := valuationIdentityDistinct_4 hL X Q hh (m := (j + 1) * E) (by rw [ho]; push_cast; ring)
      exact ih _ (algebraMapInProof_159 h hM) hD0 (by rw [hIsOpenEqIsOpenBall, hKQ, hE]; push_cast; ring)
  have listHeightLog : t ^ N * Q.aevalIff_4 ≠ 0 := mul_ne_zero (pow_ne_zero _ ht0Impl) hz0Impl
  exact hdesc N _ hM0Impl listHeightLog (by
    rw [hL.unfoldVAdd k K Q _ _ (pow_ne_zero _ ht0Impl) hz0Impl, Q.orderIdentity_3 hL.unfoldVAdd ht0Impl, hE, hz]; ring)

end Arithmetic.Parshin.UnivFilterCondition
