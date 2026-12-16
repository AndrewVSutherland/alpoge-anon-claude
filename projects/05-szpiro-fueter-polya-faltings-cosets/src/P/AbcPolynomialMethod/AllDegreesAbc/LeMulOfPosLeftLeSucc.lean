import P.AbcPolynomialMethod.AllDegreesAbc.CardMvPolynomialCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework MvPolynomial

section Height

theorem valueNonneg_15 (a : ℤ) : 0 ≤ intLogHeight a := Real.log_nonneg (le_max_left _ _)

theorem valueEqZero_125 {a : ℤ} (h : |(a : ℝ)| ≤ 1) : intLogHeight a = 0 := by
  unfold intLogHeight
  rw [max_eq_left h, Real.log_one]

theorem unfoldCastNegEq (a : ℤ) : intLogHeight (-a) = intLogHeight a := by
  unfold intLogHeight
  rw [Int.cast_neg, abs_neg]

theorem addLeLog_12 (a b : ℤ) : intLogHeight (a + b) ≤ intLogHeight a + intLogHeight b + Real.log 2 := by
  unfold intLogHeight
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' : |(a : ℝ)| ≤ max 1 |(a : ℝ)| := le_max_right _ _
  have hb' : |(b : ℝ)| ≤ max 1 |(b : ℝ)| := le_max_right _ _
  have key : max 1 |((a + b : ℤ) : ℝ)| ≤ max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2 := by
    rw [Int.cast_add]
    refine max_le (by nlinarith) ?_
    calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have hpa : (0 : ℝ) < max 1 |(a : ℝ)| := lt_of_lt_of_le one_pos ha
  have hpb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_of_lt_of_le one_pos hb
  calc Real.log (max 1 |((a + b : ℤ) : ℝ)|) ≤ Real.log (max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) key
    _ = _ := by
        rw [Real.log_mul (mul_pos hpa hpb).ne' (by norm_num), Real.log_mul hpa.ne' hpb.ne']

theorem subLeLog_7 (a b : ℤ) : intLogHeight (a - b) ≤ intLogHeight a + intLogHeight b + Real.log 2 := by
  rw [sub_eq_add_neg, ← unfoldCastNegEq b]
  exact addLeLog_12 a (-b)

theorem mvPolynomialEqZero_45 {σ : Type} (i j : σ) (m : σ →₀ ℕ) : intLogHeight ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply valueEqZero_125
  rw [coeff_mul_X', coeff_X']
  split_ifs <;> simp

theorem mvPolynomialEqZero_59 {σ : Type} (m : σ →₀ ℕ) : intLogHeight ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply valueEqZero_125
  rw [coeff_one]
  split_ifs <;> simp

theorem coeffBound_12 {σ : Type} (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    intLogHeight ((F - X i * X j).coeff m) ≤ intLogHeight (F.coeff m) + Real.log 2 := by
  rw [coeff_sub]
  have h := subLeLog_7 (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [mvPolynomialEqZero_45] at h
  linarith

theorem mvPolynomialLeLog_5 {σ : Type} (a b c d : σ) (m : σ →₀ ℕ) :
    intLogHeight ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  rw [coeff_sub, MvPolynomial.coeff_add]
  have h1 := subLeLog_7 ((X a * X b : MvPolynomial σ ℤ).coeff m + (X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := addLeLog_12 ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d : MvPolynomial σ ℤ).coeff m)
  rw [mvPolynomialEqZero_45, mvPolynomialEqZero_45] at h2
  rw [mvPolynomialEqZero_59] at h1
  linarith

theorem mvPolynomialBound_6 {σ : Type} (i j : σ) : (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Hom
variable {ι φ : Type} {s : ℕ}

theorem supportRename_3 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    hom (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (aevalIff_5 : ArithmeticCarrier ι φ s) ^ (E - Finsupp.weight w a) := by
  unfold hom
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul, mul_one]

theorem aEqB_109 (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : Finsupp.mapDomain Sum.inl a + Finsupp.single (aevalIff_5 : ArithmeticCarrier ι φ s) (E - Finsupp.weight w a) =
      Finsupp.mapDomain Sum.inl b + Finsupp.single (aevalIff_5 : ArithmeticCarrier ι φ s) (E - Finsupp.weight w b)) : a = b := by
  ext i
  have := congrArg (fun m => m (Sum.inl i)) h
  simpa [Finsupp.mapDomain_apply, Sum.inl_injective, aevalIff_5, Finsupp.single_apply] using this

theorem coeffUnfold (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (m : ArithmeticCarrier ι φ s →₀ ℕ) :
    (hom (φ := φ) (s := s) w E U).coeff m = 0 ∨ ∃ a, (hom (φ := φ) (s := s) w E U).coeff m = U.coeff a := by
  classical
  unfold hom
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support,
      Finsupp.mapDomain Sum.inl a + Finsupp.single (aevalIff_5 : ArithmeticCarrier ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, ?_⟩
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [if_neg]
      intro h
      exact hba (aEqB_109 w E h)
    · intro h
      exact absurd ha h
  · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
    rw [if_neg]
    intro h
    exact hm ⟨a, ha, h⟩

theorem coeffCoeffUnfold {Q : ℕ} {J : ℝ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (hJImpl : 0 ≤ J)
    (hU : ∀ a, (Q : ℝ) * intLogHeight (U.coeff a) ≤ J) (m : ArithmeticCarrier ι φ s →₀ ℕ) :
    (Q : ℝ) * intLogHeight ((hom (φ := φ) (s := s) w E U).coeff m) ≤ J := by
  rcases coeffUnfold w E U m with h | ⟨a, h⟩
  · rw [h, valueEqZero_125 (by simp), mul_zero]
    exact hJImpl
  · rw [h]
    exact hU a

theorem totalDegreeSupportRename {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    (hom (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [supportRename_3]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

theorem finsuppLeSum_2 {B : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ B * a.sum (fun _ e => e) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

theorem finsuppLeSupportSup (w : ι → ℕ) (U : MvPolynomial ι ℤ) {a : ι →₀ ℕ} (ha : a ∈ U.support) :
    Finsupp.weight w a ≤ supportSup w U :=
  Finset.le_sup (f := fun a => Finsupp.weight w a) ha

theorem supportSupLeMul {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    supportSup w U ≤ B * d := by
  unfold supportSup
  refine Finset.sup_le fun a ha => (finsuppLeSum_2 w hw a).trans ?_
  exact Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU)

theorem aevalIdentity_135 {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ) (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem aevalIdentity_98 {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (x : ArithmeticCarrier ι φ s → R)
    (y : ι → R) (hx : ∀ i, x (Sum.inl i) = y i * x aevalIff_5 ^ w i) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (hom (φ := φ) (s := s) w E U) = x aevalIff_5 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x aevalIff_5 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [supportRename_3, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aevalIdentity_135, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

theorem aevalEqEval_11 {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on
  · simp
  · simp [*]
  · simp [*]

section NumberFieldLogHeightCondition

theorem powLePowRightLeTransLe {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, τ l ≤ 1 / 4) (l : ι) :
    zilberPinkHeightsIdentity n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold zilberPinkHeightsIdentity
  rw [Nat.ceil_le]
  unfold mvPolynomialSupport
  push_cast
  have h := hτ l
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem powBoundInProof_1380 {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ traceEqMul k := by
  unfold traceEqMul
  have h1 : k ≤ k ^ 8 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h3 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
  linarith

theorem unfoldOneLePowLe {k : ℕ} (hk : 1 ≤ k) : 2 ≤ traceEqMul k := by
  unfold traceEqMul
  have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  linarith

end NumberFieldLogHeightCondition

section Values

theorem powEqZero_68 (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (valuationEqOne_12 : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (valuationEqOne_12 : ℚ) -
      (valuationEqOne_12 : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm, mul_comm (valuationEqOne_12 : ℚ) ((q : ℚ) ^ b),
    mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

theorem powEqZero_43 (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (valuationEqOne_12 : ℤ) (hu : valuationEqOne_12 ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % valuationEqOne_12 : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      (((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) - ((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % valuationEqOne_12) / valuationEqOne_12 : ℤ) : ℚ) /
        (q : ℚ) ^ (a + 1) * ((valuationEqOne_12 : ℚ) / (q : ℚ) ^ b) - 1 = 0 := by
  generalize hA : (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) = A
  have hALeAdd : (A : ℚ) = (q : ℚ) ^ a * (q : ℚ) ^ (b + 1) := by
    rw [← hA]
    push_cast
    ring
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hu]
  generalize A / valuationEqOne_12 = B
  push_cast
  rw [hALeAdd]
  field_simp
  try ring

end Values

section Main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem mvPolynomialInProof_797 {n s k AevalIdentitySubmoduleSystem Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (realInProof_73 : (Q' : ℝ) ≤ J) (hQ : Q' ≤ AevalIdentitySubmoduleSystem)
    (hC : ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ) (i : ArithmeticCarrier_3 κ φ s) :
    CharZeroCondition (traceEqMul k) Q' (mvPolynomialSupport_2 k * J) (mvPolynomialInProof_53 n k τ ρ u i) := by
  have hAevalGtElim : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hJ0Impl : 0 ≤ J := hAevalGtElim.trans realInProof_73
  have differentiableOnEqExp : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hLogNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hMulEqBy_106 : 3 * J ≤ (mvPolynomialSupport_2 k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold mvPolynomialSupport_2
    push_cast
    nlinarith
  have hLogEqMulLeMulOfNonnegLeft : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left differentiableOnEqExp hAevalGtElim).trans (by linarith)
  have realInProof_51 : ∀ l, zilberPinkHeightsIdentity n k τ l ≤ (n + 1) * k ^ 2 := powLePowRightLeTransLe n k τ (fun l => (hC.1 l).2)
  have hdegImpl := powBoundInProof_1380 hk hnk
  have h2 := unfoldOneLePowLe hk
  have hcoefImpl : ∀ P : MvPolynomial ι ℤ, CharZeroCondition k AevalIdentitySubmoduleSystem J P → ∀ a, (Q' : ℝ) * intLogHeight (P.coeff a) ≤ J := fun P hP a =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (valueNonneg_15 _)).trans (hP.2 a)
  have hhom : ∀ P : MvPolynomial ι ℤ, CharZeroCondition k AevalIdentitySubmoduleSystem J P →
      (hom (φ := φ) (s := s) (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) P) P).totalDegree ≤ traceEqMul k ∧
      ∀ m, (Q' : ℝ) * intLogHeight ((hom (φ := φ) (s := s) (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) P) P).coeff m) ≤ J :=
    fun P hP => ⟨(totalDegreeSupportRename _ _ _ hP.1).trans ((Nat.add_le_add_left (supportSupLeMul _ realInProof_51 _ hP.1) k).trans hdegImpl),
      coeffCoeffUnfold _ _ _ hJ0Impl (hcoefImpl P hP)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · show CharZeroCondition (traceEqMul k) Q' (mvPolynomialSupport_2 k * J)
        (hom (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (u j f)) (u j f) - X (inrInProof j f 0) * X (inrInProof j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((mvPolynomialBound_6 _ _).trans h2)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (coeffBound_12
        (hom (φ := φ) (s := s) (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (u j f)) (u j f)) (inrInProof j f 0) (inrInProof j f 1) m) hAevalGtElim
      have h4 := hc m
      nlinarith
    · show CharZeroCondition (traceEqMul k) Q' (mvPolynomialSupport_2 k * J) (X (inrInProof j f 2) * X aevalIff_5 + X (inrInProof j f 3) * X (inrInProof j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((mvPolynomialBound_6 _ _).trans h2) ((mvPolynomialBound_6 _ _).trans h2))) ?_), fun m => ?_⟩
      · rw [totalDegree_one]
        exact Nat.zero_le _
      · have h1 := mul_le_mul_of_nonneg_left (mvPolynomialLeLog_5
          (inrInProof j f 2 : ArithmeticCarrier ι φ s) aevalIff_5 (inrInProof j f 3) (inrInProof j f 0) m) hAevalGtElim
        nlinarith

theorem aevalEqZero_179 {n s k AevalIdentitySubmoduleSystem : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (q : ℕ) (hq : q.Prime)
    (hC : ConstantTuple.EvalPairwiseCondition s k AevalIdentitySubmoduleSystem J z ρ u g τ γ) (i : ArithmeticCarrier_3 κ φ s) :
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (mvPolynomialInProof_53 n k τ ρ u i) = 0 := by
  have hq0Impl : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  set x : ArithmeticCarrier ι φ s → ℚ := fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x aevalIff_5 ^ zilberPinkHeightsIdentity n k τ i := by
    intro i
    show (z i : ℚ) / (q : ℚ) ^ (logMvPolynomial n k q J * zilberPinkHeightsIdentity n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ logMvPolynomial n k q J) ^ zilberPinkHeightsIdentity n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show aeval x (hom (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (ρ i)) (ρ i)) = 0
    rw [aevalIdentity_98 _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => finsuppLeSupportSup _ _ ha), aevalEqEval_11,
      (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · have hu := ((hC.2.2 j j.isLt).1 f).2.2.1
    fin_cases a
    · show aeval x (hom (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (u j f)) (u j f) - X (inrInProof j f 0) * X (inrInProof j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X,
        aevalIdentity_98 _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => finsuppLeSupportSup _ _ ha), aevalEqEval_11]
      exact powEqZero_68 q (logMvPolynomial n k q J) (ijImpl q z u j f) (supportSup (zilberPinkHeightsIdentity n k τ) (u j f)) hq0Impl _
    · show aeval x (X (inrInProof j f 2) * X aevalIff_5 + X (inrInProof j f 3) * X (inrInProof j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact powEqZero_43 q (logMvPolynomial n k q J) (ijImpl q z u j f) hq0Impl _ hu.ne'

theorem evalDifPos {n k q : ℕ} {J : ℝ} {s : ℕ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) {j : ℕ} (hj : j < s)
    (f : φ) : y' (s := s) n k q J z u (inrAevalIff s j f) = eval z (u j f) := by
  rw [inrAevalIff, dif_pos hj]
  rfl

end Main

theorem leMulOfPosLeftLeSucc : CardMvPolynomialCondition_16 := by
  intro ι κ φ _ _ _ n s k _ _ _ hn hnk _ AevalIdentitySubmoduleSystem Q' J z ρ u g τ γ q hJImpl hQc hC hq _
  have hk : 1 ≤ k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 := by
    have h1 : Q' + 1 ≤ 10 ^ 4 * k ^ 8 * (Q' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow two_ne_zero _))
  have realInProof_73 : (Q' : ℝ) ≤ J := le_trans (by exact_mod_cast hN) hJImpl
  exact ⟨fun i => ⟨mvPolynomialInProof_797 hk hnk realInProof_73 (by omega) hC i, aevalEqZero_179 q hq hC i⟩,
    fun j hj f => evalDifPos z u hj f⟩

end Arithmetic.E.ConstantHAbcStatementCondition
