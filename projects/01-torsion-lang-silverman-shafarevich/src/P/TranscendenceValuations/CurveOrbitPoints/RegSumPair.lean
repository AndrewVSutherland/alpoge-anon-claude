import P.TranscendenceValuations.CurveOrbitPoints.Clear
import P.TranscendenceValuations.CurveOrbitPoints.FractionRingTranscendentalAlgebraMapIff
set_option autoImplicit false

namespace ProjectiveDynamics.C
open FunctionFieldHeights MvPolynomial
noncomputable section
variable {k Φ E L : Type} [Field k] [Field Φ] [Algebra k Φ] {v O : PlaceImpl k Φ} {a b x y : Φ} {c d : k}

def subringInProof_10 (v : PlaceImpl k Φ) (a : Φ) (c : k) : Prop := v.WithTopCondition (a - algebraMap k Φ c) 1
theorem subringInProof_10.oneLeFinrank (h : subringInProof_10 v a c) : v.WithTopCondition a 0 := by simpa using (h.mono zero_le_one).add (v.algebraMapInProof_4 c)
theorem algebraMapMemSubring (v : PlaceImpl k Φ) (c : k) : subringInProof_10 v (algebraMap k Φ c) c := by simp [subringInProof_10]
theorem depEqConstantCoeff : subringInProof_10 v a 0 ↔ v.WithTopCondition a 1 := by simp [subringInProof_10]
theorem subringInProof_10.add (h : subringInProof_10 v a c) (h' : subringInProof_10 v b d) : subringInProof_10 v (a + b) (c + d) := by
  simpa only [subringInProof_10, map_add, add_sub_add_comm] using PlaceImpl.WithTopCondition.add h h'
theorem subringInProof_10.intermediateFieldGt (h : subringInProof_10 v a c) (h' : subringInProof_10 v b d) : subringInProof_10 v (a - b) (c - d) := by
  simpa only [subringInProof_10, map_sub, sub_sub_sub_comm a b] using PlaceImpl.WithTopCondition.intermediateFieldGt h h'
theorem subringInProof_10.mul (h : subringInProof_10 v a c) (h' : subringInProof_10 v b d) : subringInProof_10 v (a * b) (c * d) := by
  have h1 := PlaceImpl.WithTopCondition.add (PlaceImpl.WithTopCondition.mul h h'.oneLeFinrank) ((v.algebraMapInProof_4 c).mul h')
  rwa [sub_mul, mul_sub, sub_add_sub_cancel, ← map_mul] at h1
theorem subringInProof_10.pow (h : subringInProof_10 v a c) (n : ℕ) : subringInProof_10 v (a ^ n) (c ^ n) := by
  induction n with
  | zero => simp [subringInProof_10]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem subringInProof_10.eq (h : subringInProof_10 v a c) (h' : subringInProof_10 v a d) : c = d := by
  have h1 := PlaceImpl.WithTopCondition.intermediateFieldGt h' h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.algebraMapIff_6, sub_eq_zero] at h1
theorem subringInProof_10.mvPolynomialIdentity (h : subringInProof_10 v a c) (c0 : c ≠ 0) : a ≠ 0 ∧ v.valuationIdentity a = 0 := by
  have h1 : ¬ v.WithTopCondition a 1 := fun e => c0 (h.eq (depEqConstantCoeff.2 e))
  have h2 := (valuationIdentityIff_5 v le_rfl).1 h.oneLeFinrank
  rw [v.valuationIdentityIff_4, not_or] at h1
  exact ⟨h1.1, by omega⟩
theorem addNeValuationIdentity_2 (a0 : a ≠ 0) (h : v.WithTopCondition b (v.valuationIdentity a + 1)) : a + b ≠ 0 ∧ v.valuationIdentity (a + b) = v.valuationIdentity a := by
  have h1 : ¬ v.WithTopCondition (a + b) (v.valuationIdentity a + 1) := fun e => by simpa [v.valuationIff_3 a0] using e.intermediateFieldGt h
  have h2 := (v.valuationIdentity_16 a).add (h.mono (by omega))
  rw [v.valuationIdentityIff_4, not_or] at h1
  rw [v.valuationIff_3 h1.1] at h2
  exact ⟨h1.1, by omega⟩
theorem idealIdentity_2 {ι : Type} {y : ι → Φ} {p : ι → k} {n : ℤ} (hn : 0 ≤ n) (h : ∀ i, v.WithTopCondition (y i - algebraMap k Φ (p i)) n)
    (A : MvPolynomial ι k) : v.WithTopCondition (aeval y A - algebraMap k Φ (eval p A)) n := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add s t hs ht => simpa only [map_add, add_sub_add_comm] using hs.add ht
  | mul_X s i hs =>
    have h1 := hs.mul (((h i).mono hn).add (v.algebraMapInProof_4 (p i)))
    have h2 := (v.algebraMapInProof_4 (eval p s)).mul (h i)
    rw [add_zero, sub_add_cancel] at h1
    rw [zero_add] at h2
    simpa only [map_mul, aeval_X, eval_X, sub_mul, mul_sub, sub_add_sub_cancel] using h1.add h2
theorem aevalIdentity_94 {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation k Φ Φ) (y : ι → Φ) (A : MvPolynomial ι k) :
    D (aeval y A) = ∑ i, aeval y (pderiv i A) * D (y i) := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add s t hs ht => simp [hs, ht, add_mul, Finset.sum_add_distrib]
  | mul_X s i hs =>
    simp [hs, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply, apply_ite (aeval y), mul_assoc]

variable [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ]
theorem vNotMemS (S : Finset (PlaceImpl k Φ)) : ∃ v, v ∉ S := by
  classical
  obtain ⟨t, ht, -⟩ := IrreducibleSubmoduleCondition.out (k := k) (Φ := Φ)
  choose! r hr using fun (v : PlaceImpl k Φ) (hvImpl : v.WithTopCondition t 0) => v.bNeMvPolynomial hvImpl
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (S.image r)
  obtain ⟨T, t1, t2⟩ := xMemZ (k := k) (t - algebraMap k Φ c)
  obtain ⟨v, hvImpl, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (t2.trans_ne (by rw [KerIdealSqIsAlgebraicRingHomIffOfTheory.aevalLeTotalDegree]; exact_mod_cast (finrankBound_5 ht).ne'))
  have e : subringInProof_10 v t c := v.valuationIdentityIff_4.2 (.inr ((t1 v).1 hvImpl))
  exact ⟨v, fun n => hc (Finset.mem_image.2 ⟨v, n, subringInProof_10.eq (hr v e.oneLeFinrank) e⟩)⟩

theorem powLeAevalIdentity (P : Pt k 2) : -(2 * (P.e : ℤ) ^ 2 + 1) ≤ aevalIdentity_3 k P.Φ := by
  classical
  obtain ⟨i, hi⟩ := P.existsTranscendental
  have ib : P.b ≠ i := fun e => hi (by rw [← e, P.one]; exact isAlgebraic_one)
  obtain ⟨j, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := (by decide : ∀ b i : Fin 3, b ≠ i → ∃ j, b ∉ ({i, j} : Finset (Fin 3)) ∧ i ≠ j ∧
    Finset.univ = ({b, i, j} : Finset (Fin 3))) _ _ ib
  have al : ∀ l, l = P.b ∨ l = i ∨ l = j := fun l => by simpa using hValuationSubringGtPowerSeries.subset (Finset.mem_univ l)
  obtain ⟨D, d0, d1⟩ := KerIdealSqIsAlgebraicRingHomIffOfTheory.qMemV hi
  have H0 := (P.mvPolynomialIffPowerSeries P.idealMembershipPrime.2).2 dvd_rfl
  have hg := fun l => P.idealMembershipPrime.2.pderiv (i := l)
  have r1 := aevalIdentity_94 D P.y P.H
  have r2 := congrArg (aeval P.y) P.idealMembershipPrime.2.sum_X_mul_pderiv
  rw [H0, map_zero, hValuationSubringGtPowerSeries, Finset.sum_insert j1Impl, Finset.sum_pair j2Impl, P.one, d1, D.map_one_eq_zero, mul_zero, zero_add,
    mul_one, eq_comm, add_eq_zero_iff_neg_eq] at r1
  have g0Impl : aeval P.y (pderiv j P.H) ≠ 0 := fun e => by
    obtain ⟨l, hl⟩ := pderivDivisibility_2 P.primeInProof_5 P.primeInProof_5.squarefree dvd_rfl
    rw [e, zero_mul, neg_eq_zero] at r1
    rw [hValuationSubringGtPowerSeries, Finset.sum_insert j1Impl, Finset.sum_pair j2Impl] at r2
    refine hl ((P.mvPolynomialIffPowerSeries (hg l)).1 ?_)
    rcases al l with rfl | rfl | rfl
    exacts [by simpa [H0, e, r1, P.one] using r2, r1, e]
  obtain ⟨μ, m1, prodEqMul, maxLeMaxRightMap⟩ : ∃ μ : PlaceImpl k P.Φ → ℤ, (∀ v : PlaceImpl k P.Φ, v.AevalNormCondition P.y (pderiv j P.H) (μ v)) ∧
      (∀ v, 0 ≤ μ v) ∧ ∀ v : PlaceImpl k P.Φ, v.WithTopCondition (D (P.y j)) (-μ v) :=
    ⟨fun v => v.valuationIdentity (aeval P.y (pderiv j P.H)) - (P.H.totalDegree - 1 : ℕ) * v.logUniv_3 P.y,
      fun v => (PlaceImpl.aevalIff_9 (hg j)).2 ((v.valuationIdentity_16 _).mono (by linarith)),
      fun v => by linarith [(v.valuationIff_3 g0Impl).1 ((PlaceImpl.aevalIff_9 (hg j)).1 (v.placeAeval _ _))],
      fun v => ((PlaceImpl.mulIffValuationIdentity g0Impl).1 (r1 ▸ ((PlaceImpl.aevalIff_9 (hg i)).1 (v.placeAeval _ _)).existsCharZeroIsAlgClosed)).mono (by linarith)⟩
  have ddImpl : ∀ (v : PlaceImpl k P.Φ) l (c : k), v.WithTopCondition (D (P.y l)) (-μ v) → v.valuationIdentity (P.y l - algebraMap k _ c) ≠ 0 →
      1 - v.valuationIdentity (P.y l - algebraMap k _ c) - μ v ≤ v.valuationIdentityIdentity_17 D := fun v l c a b => by
    obtain ⟨s, t⟩ := v.valuationIdentityDistinct_4 d0 b
    rw [map_sub, D.map_algebraMap, sub_zero] at s t
    rw [v.valuationIff_3 s] at a
    omega
  have modelInProof : ∀ v : PlaceImpl k P.Φ, v.WithTopCondition (D (P.y i)) (-μ v) := fun v => d1 ▸ v.nonunitsIff.mono (neg_nonpos.2 (prodEqMul v))
  have nu : ∀ v : PlaceImpl k P.Φ, ∃ n : ℤ, 1 - n - μ v ≤ v.valuationIdentityIdentity_17 D ∧
      ∀ (A : addSubmonoidInProof k 2) r, A.IsHomogeneous r → v.AevalNormCondition P.y A 1 → v.AevalNormCondition P.y A n := fun v => by
    by_cases e : ∀ l, v.WithTopCondition (P.y l) 0
    · choose p hp using fun l => v.bNeMvPolynomial (e l)
      have z : v.logUniv_3 P.y = 0 := PlaceImpl.nIdentity_10 (i := P.b) e (by simp [P.one, PlaceImpl.valuationIdentityIff_4])
      have y0Impl : (fun l => P.y l - algebraMap k _ (p l)) ≠ 0 := fun s =>
        transcendentalIffAlgebraMap.1 hi _ (sub_eq_zero.1 (congrFun s i))
      obtain ⟨l, analyticAtInProof, l1⟩ := v.valuationIdentityDistinct_3 y0Impl
      have l2Impl := (v.valuationIff_3 analyticAtInProof).1 (hp l)
      refine ⟨_, ddImpl v l (p l) ?_ (by omega), fun A r hA s => ?_⟩
      · rcases al l with rfl | rfl | rfl
        exacts [by rw [P.one, D.map_one_eq_zero]; exact v.genInProof_2 _, modelInProof v, maxLeMaxRightMap v]
      rw [PlaceImpl.aevalIff_9 hA, z, mul_zero, zero_add] at s ⊢
      have := idealIdentity_2 (by omega) (fun s => l1 ▸ v.placeNegNeg (fun l => P.y l - algebraMap k _ (p l)) s) A
      rwa [subringInProof_10.eq (idealIdentity_2 zero_le_one hp A) (depEqConstantCoeff.2 s), map_zero, sub_zero] at this
    · obtain ⟨l, hl⟩ := not_forall.1 e
      have := ddImpl v l 0 (by
        rcases al l with rfl | rfl | rfl
        exacts [by rw [P.one, D.map_one_eq_zero]; exact v.genInProof_2 _, modelInProof v, maxLeMaxRightMap v])
      rw [valuationIdentityIff_5 v le_rfl] at hl
      rw [map_zero, sub_zero] at this
      exact ⟨1, by have := this (by omega); omega, fun _ _ _ => id⟩
  choose ν n1 n2Impl using nu
  rw [aevalIdentityEqCard d0, finsum_eq_sum_of_support_subset _ (s := (placeDistinct_3 D).toFinset) fun v hvImpl => by simpa using hvImpl]
  generalize (placeDistinct_3 D).toFinset = S
  obtain ⟨O, hO⟩ := vNotMemS S
  have e0 := P.valuePos
  obtain ⟨N, hN⟩ : ∃ N, N + S.card + 1 = P.e * (S.card + 1) := ⟨P.e * (S.card + 1) - (S.card + 1), by
    have := Nat.le_mul_of_pos_left (S.card + 1) e0; omega⟩
  have ne : ∀ v ∈ S, v ≠ O := fun v hvImpl => ne_of_mem_of_not_mem hvImpl hO
  obtain ⟨A, a1, a2, a3⟩ := valuationBound_4 P (S.card + 1) (insert O S) (fun v => if v = O then N else 1) (by
    rw [Finset.sum_insert hO, if_pos rfl, Finset.sum_congr rfl fun v hvImpl => if_neg (ne v hvImpl), ← Finset.card_eq_sum_ones]
    omega)
  have h1 := sumLeMul_7 a1 a2 (insert O S) (fun v => if v = O then N else ν v) fun v hvImpl => by
    have := a3 v hvImpl
    split_ifs at this ⊢
    exacts [this, n2Impl v A _ a1 this]
  have h2 := sumLeMul_7 (hg j) g0Impl S μ fun v _ => m1 v
  have h3 := Finset.sum_le_sum (s := S) fun v _ => n1 v
  have h4 : ((P.H.totalDegree - 1 : ℕ) : ℤ) ≤ P.e := Nat.cast_le.2 (Nat.sub_le _ _)
  rw [Finset.sum_insert hO, if_pos rfl, Finset.sum_congr rfl fun v hvImpl => if_neg (ne v hvImpl), ← P.fderivEqElim] at h1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one] at h3
  rw [← P.fderivEqElim] at h2
  zify at hN
  push_cast at h1
  nlinarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg P.e)]

theorem valuationIdentityEqAlgebraMap_2 (hx : Lst O x) (h2 : O.valuationIdentity x = -2) (hy : CoeffEvalCondition O y) (h3 : O.valuationIdentity y = -3) : ∃ (y : Φ) (p q r : k), CoeffEvalCondition O y ∧
    O.valuationIdentity y = -3 ∧ y ^ 2 = x ^ 3 + algebraMap k Φ p * x ^ 2 + algebraMap k Φ q * x + algebraMap k Φ r := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h2
  have y0Impl : y ≠ 0 := fun e => by simp [e] at h3
  obtain ⟨dvdRflAlg, e6⟩ := polynomialIdentity (O := O) (a := x ^ 3) (pow_ne_zero 2 y0Impl) ((O.valuationIdentity_16 _).mono (by simp [h2, h3]))
  have c0 : dvdRflAlg ≠ 0 := fun e => by simp [e, O.valuationIff_3 (pow_ne_zero 3 x0), h2, h3] at e6
  obtain ⟨ofNatCond_2, e5⟩ := polynomialIdentity (mul_ne_zero x0 y0Impl) (e6.mono (by simp [O.orderIdentity_2 x0 y0Impl, h2, h3]))
  obtain ⟨ofNatCond, e4⟩ := polynomialIdentity (pow_ne_zero 2 x0) (e5.mono (by simp [O.orderIdentity_2 x0 y0Impl, h2, h3]))
  obtain ⟨c3Impl, e3Impl⟩ := polynomialIdentity y0Impl (e4.mono (by simp [h2, h3]))
  obtain ⟨α, β, e⟩ := hx.natDegreeNeEval (fun v hvImpl => ((((hx.reg.pow 3 v hvImpl).intermediateFieldGt ((hy.pow 2 v hvImpl).smul dvdRflAlg)).intermediateFieldGt
    ((hx.reg.mul hy v hvImpl).smul ofNatCond_2)).intermediateFieldGt ((hx.reg.pow 2 v hvImpl).smul ofNatCond)).intermediateFieldGt ((hy v hvImpl).smul c3Impl))
    ((valuationIdentityIff_5 O hx.neg.le).1 (e3Impl.mono (by omega)))
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq dvdRflAlg two_pos
  have s0 : s ≠ 0 := fun e => c0 (by simp [e])
  obtain ⟨ofNatCond_2, rfl⟩ : ∃ t, ofNatCond_2 = 2 * s * t := ⟨ofNatCond_2 / (2 * s), by field_simp⟩
  obtain ⟨c3Impl, rfl⟩ : ∃ t, c3Impl = 2 * s * t := ⟨c3Impl / (2 * s), by field_simp⟩
  have s1 : O.valuationIdentity (s • y) = -3 := by rw [Algebra.smul_def, O.orderIdentity_2 ((map_ne_zero _).2 s0) y0Impl, O.algebraMapEqZero, h3, zero_add]
  refine ⟨s • y + (ofNatCond_2 • x + algebraMap k Φ c3Impl), ofNatCond_2 ^ 2 - ofNatCond, 2 * ofNatCond_2 * c3Impl - α, c3Impl ^ 2 - β,
    fun v hvImpl => ((hy v hvImpl).smul s).add (hx.reg.existsDifferentiableOnMetric _ _ v hvImpl), (addNeValuationIdentity_2 (smul_ne_zero s0 y0Impl)
      ((((O.valuationIdentity_16 x).mono (by omega)).smul ofNatCond_2).add ((O.algebraMapInProof_4 c3Impl).mono (by omega)))).2.trans s1, ?_⟩
  simp only [Algebra.smul_def, map_sub, map_mul, map_pow, map_ofNat] at e ⊢
  linear_combination -e

variable [Field E] [Algebra k E] [IrreducibleSubmoduleCondition k E]
theorem finrankBoundIdentity_39 (φ : E →ₐ[k] Φ) {P Q : PlaceImpl k Φ} {h : Φ} {z : E} (hh : Lst P h) (hz : Lst (finrankBound φ P) z)
    (le : (finrankBound φ P).valuationIdentity z ≤ P.valuationIdentity h) (e : finrankBound φ O = finrankBound φ P) (h1 : O.WithTopCondition h 1) (h2 : Q.WithTopCondition h 1) : finrankBound φ Q = finrankBound φ P := by
  obtain ⟨m, α, β, m0, -, -, rel, -, isRelPrimeBind⟩ := (polynomialIdentity_2 φ hh hz).2 le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have ev : ∀ (v : PlaceImpl k Φ) (γ : ℕ → k), v.WithTopCondition h 1 →
      subringInProof_10 v (∑ i ∈ Finset.range (m + 1), algebraMap k Φ (γ i) * h ^ i) (γ 0) := fun v γ s => by
    rw [subringInProof_10, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
    exact PlaceImpl.WithTopCondition.mprInProof fun i _ => ((v.algebraMapInProof_4 _).mul (s.pow _)).mono (by omega)
  have r : (∑ i ∈ Finset.range (m + 1), algebraMap k Φ (α i) * h ^ i) * φ z =
      0 - (h ^ (m + 1) + ∑ i ∈ Finset.range (m + 1), algebraMap k Φ (β i) * h ^ i) := by
    rw [← rel, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring
  have evalEqZero_5 := fun (v : PlaceImpl k Φ) (s : v.WithTopCondition h 1) =>
    r ▸ (depEqConstantCoeff.2 (v.genInProof_2 1)).intermediateFieldGt (((depEqConstantCoeff.2 s).pow (m + 1)).add (ev v β s))
  have a0 : α 0 = 0 := by_contra fun n => by
    have s := PlaceImpl.WithTopCondition.aInProof (m := 0) (n := 0) (evalEqZero_5 O h1).oneLeFinrank fun t => n ((ev O α h1).eq (depEqConstantCoeff.2 t))
    rw [finrankBoundIff_4, e, valuationIdentityIff_5 _ le_rfl] at s
    exact s.not_gt hz.neg
  by_contra n
  have s := (evalEqZero_5 Q h2).eq (depEqConstantCoeff.2 ((depEqConstantCoeff.1 (a0 ▸ ev Q α h2)).mul ((finrankBoundIff_4 φ Q z).2 (hz.reg _ n))))
  exact isRelPrimeBind 0 (by simpa [Finset.sum_range_succ'] using s) (by simp [Finset.sum_range_succ', a0])

theorem adjoinIdentity_2 (finrankEqProd : ∀ (O : PlaceImpl k Φ) a, CoeffEvalCondition O a → O.valuationIdentity a ≠ -1) (hx : Lst O x) (h2 : O.valuationIdentity x = -2) (hy : CoeffEvalCondition O y)
    (h3 : O.valuationIdentity y = -3) {p q r a : k}
    (e : y ^ 2 = x ^ 3 + algebraMap k Φ p * x ^ 2 + algebraMap k Φ q * x + algebraMap k Φ r) {P : PlaceImpl k Φ}
    (ha : subringInProof_10 P x a) (c0 : a ^ 3 + p * a ^ 2 + q * a + r ≠ 0) : ∃ (h : Φ) (Q : PlaceImpl k Φ) (a' : k), Lst P h ∧
      P.valuationIdentity h = -2 ∧ O.WithTopCondition h 1 ∧ Q.WithTopCondition h 1 ∧ subringInProof_10 Q x a' ∧
        4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (a' + p + 2 * a) = (3 * a ^ 2 + 2 * p * a + q) ^ 2 := by
  classical
  have y0Impl : y ≠ 0 := fun e => by simp [e] at h3
  have isoInProof_2 : P ≠ O := fun s => ((valuationIdentityIff_5 O le_rfl).1 (s ▸ ha.oneLeFinrank)).not_gt hx.neg
  obtain ⟨b, hb : subringInProof_10 P y b⟩ := P.bNeMvPolynomial (hy P isoInProof_2)
  have b1Impl := (hb.pow 2).eq (e ▸ (((ha.pow 3).add ((algebraMapMemSubring P p).mul (ha.pow 2))).add ((algebraMapMemSubring P q).mul ha)).add (algebraMapMemSubring P r))
  have b0Impl : b ≠ 0 := fun s => c0 (by rw [← b1Impl, s, zero_pow two_ne_zero])
  obtain ⟨l, hl⟩ : ∃ l, 2 * b * l = 3 * a ^ 2 + 2 * p * a + q := ⟨_, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero b0Impl)⟩
  have B1Impl := congrArg (algebraMap k Φ) b1Impl
  have B2Impl := congrArg (algebraMap k Φ) hl
  simp only [map_add, map_mul, map_pow, map_ofNat] at B1Impl B2Impl
  obtain ⟨injectiveNeSubmatrix, logLeSubmodule, xNeZeroIsHomogeneousXNotMem⟩ := hx.intermediateFieldGt a
  obtain ⟨t, ht⟩ : ∃ t, t = algebraMap k Φ b + algebraMap k Φ l * (x - algebraMap k Φ a) := ⟨_, rfl⟩
  have t1 : CoeffEvalCondition O t := fun v hvImpl => ht ▸ (v.algebraMapInProof_4 b).add ((v.algebraMapInProof_4 l).mul (injectiveNeSubmatrix.reg v hvImpl))
  have t2 : O.WithTopCondition t (O.valuationIdentity y + 1) :=
    ht ▸ ((O.algebraMapInProof_4 b).mono (by omega)).add (((O.algebraMapInProof_4 l).mul (O.valuationIdentity_16 _)).mono (by omega))
  have t3Impl : ∀ v, subringInProof_10 v x a → subringInProof_10 v t b := fun v s => by
    simpa [ht] using (algebraMapMemSubring v b).add ((algebraMapMemSubring v l).mul (s.intermediateFieldGt (algebraMapMemSubring v a)))
  have id : (y - t) * ((y + t) / (x - algebraMap k Φ a) ^ 2) = x - algebraMap k Φ (l ^ 2 - p - 2 * a) := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 xNeZeroIsHomogeneousXNotMem), ht]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    linear_combination e - B1Impl - (x - algebraMap k Φ a) * B2Impl
  obtain ⟨u0, u1⟩ := addNeValuationIdentity_2 y0Impl t2
  obtain ⟨finsuppStrictBound, w1Impl⟩ := addNeValuationIdentity_2 y0Impl t2.existsCharZeroIsAlgClosed
  rw [← sub_eq_add_neg] at finsuppStrictBound w1Impl
  have cardFactorial_24 := fun v : PlaceImpl k Φ => v.valuationIdentityIdentity_2 u0 (pow_ne_zero 2 xNeZeroIsHomogeneousXNotMem)
  simp only [PlaceImpl.orderIdentity_3, Nat.cast_ofNat] at cardFactorial_24
  have h0 := div_ne_zero u0 (pow_ne_zero 2 xNeZeroIsHomogeneousXNotMem)
  generalize (y + t) / (x - algebraMap k Φ a) ^ 2 = h at id cardFactorial_24 h0
  have sumMemMulCommMem : ∀ v, v ≠ O → 0 ≤ v.valuationIdentity (y - t) + v.valuationIdentity h := fun v hvImpl => by
    rw [← v.orderIdentity_2 finsuppStrictBound h0, id]
    exact (valuationIdentityIff_5 v le_rfl).1 ((hx.intermediateFieldGt _).1.reg v hvImpl)
  have oneMemPow := fun v hvImpl => (valuationIdentityIff_5 v le_rfl).1 ((hy v hvImpl).intermediateFieldGt (t1 v hvImpl))
  have powBoundInProof := fun v hvImpl => (valuationIdentityIff_5 v le_rfl).1 ((hy v hvImpl).add (t1 v hvImpl))
  have hSubGt_3 := ((hb.add (t3Impl P ha)).mvPolynomialIdentity (add_self_eq_zero.not.2 b0Impl)).2
  obtain ⟨R, subringInProof_50, hR⟩ : ∃ R, R ≠ O ∧ R.valuationIdentity (y - t) < R.valuationIdentity (x - algebraMap k Φ a) := by_contra fun n =>
    finrankEqProd O ((y - t) / (x - algebraMap k Φ a)) (fun v hvImpl => (valuationIdentityIff_5 v le_rfl).2 (by
      rw [v.valuationIdentityIdentity_2 finsuppStrictBound xNeZeroIsHomogeneousXNotMem, sub_nonneg]
      exact not_lt.1 fun s => n ⟨v, hvImpl, s⟩)) (by rw [O.valuationIdentityIdentity_2 finsuppStrictBound xNeZeroIsHomogeneousXNotMem]; omega)
  have R1Impl := oneMemPow R subringInProof_50
  have colIdentityMemValuationSubring := (P.valuationIff_3 xNeZeroIsHomogeneousXNotMem).1 ha
  have LieRangeCondition : P ≠ R := fun s => by
    have := sumMemMulCommMem P isoInProof_2
    rw [cardFactorial_24, hSubGt_3, s] at this
    omega
  obtain ⟨T, s1, s2⟩ := xMemZ (k := k) (x - algebraMap k Φ a)
  rw [injectiveNeSubmatrix.reg.finsuppIdentity_4, logLeSubmodule, h2] at s2
  have s3Impl : ∀ U ⊆ T, ∑ v ∈ U, v.valuationIdentity (x - algebraMap k Φ a) ≤ 2 := fun U s =>
    (Finset.sum_le_sum_of_subset_of_nonneg s fun v hvImpl _ => ((s1 v).1 hvImpl).le).trans s2.le
  have s4Impl : ({P, R} : Finset _) ⊆ T := Finset.insert_subset ((s1 P).2 colIdentityMemValuationSubring) (Finset.singleton_subset_iff.2 ((s1 R).2 (by omega)))
  have cardGt := s3Impl _ s4Impl
  rw [Finset.sum_pair LieRangeCondition] at cardGt
  have hP : P.valuationIdentity h = -2 := by rw [cardFactorial_24]; omega
  have hO : O.valuationIdentity h = 1 := by rw [cardFactorial_24]; omega
  have coeffIffRange : CoeffEvalCondition P h := fun v hvImpl => (valuationIdentityIff_5 v le_rfl).2 (by
    by_cases elimInr_5 : v = O
    · rw [elimInr_5]; omega
    by_cases dfInProof : v = R
    · have := sumMemMulCommMem R subringInProof_50
      rw [dfInProof]; omega
    have a1 := powBoundInProof v elimInr_5
    by_cases hValuationIdentity_15 : v ∈ T
    · have a2 := s3Impl _ (Finset.insert_subset hValuationIdentity_15 s4Impl)
      rw [Finset.sum_insert (by simp [hvImpl, dfInProof]), Finset.sum_pair LieRangeCondition] at a2
      rw [s1] at hValuationIdentity_15
      omega
    · rw [s1] at hValuationIdentity_15
      rw [cardFactorial_24]; omega)
  obtain ⟨U, primrecGtUnpair, wittVector⟩ := xMemZ (k := k) h
  rw [coeffIffRange.finsuppIdentity_4, hP, ← Finset.add_sum_erase _ _ ((primrecGtUnpair O).2 (by omega)), hO] at wittVector
  obtain ⟨Q, hQ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := U.erase O) (f := fun v => v.valuationIdentity h) (by omega)
  obtain ⟨hPowBoundIdentity_3, hQ⟩ := Finset.mem_erase.1 hQ
  have q1Impl : Q.WithTopCondition h 1 := (Q.valuationIff_3 h0).2 ((primrecGtUnpair Q).1 hQ)
  exact ⟨h, Q, _, ⟨coeffIffRange, by omega, fun a s s' => by have := finrankEqProd P a s; omega⟩, hP, (O.valuationIff_3 h0).2 hO.ge, q1Impl,
    show Q.WithTopCondition _ 1 from id ▸ ((hy Q hPowBoundIdentity_3).intermediateFieldGt (t1 Q hPowBoundIdentity_3)).mul q1Impl, by rw [← b1Impl, ← hl]; ring⟩

end
end ProjectiveDynamics.C
