module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition2
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry NumberField Polynomial Finset Variety Arithmetic.V.SchemeSetting

namespace ArithmeticConditionCondition_92

section Norms
variable (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F)
include hL

private theorem boundBound {N M : ℕ+} (h : N ∣ M) : w.bound N ≤ w.bound M := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := (hL F).2.1 w N c
  obtain ⟨h3, -⟩ := (hL F).2.1 w c c
  rw [h2]
  exact le_mul_of_one_le_right (zero_le_one.trans h1) h3

private theorem boundIdentity_3 (N : ℕ+) (n : ℕ) : w.bound 2 ^ n * w.bound N = w.bound (2 ^ n *
    N) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← ((hL F).2.1 w 2 _).2.1, pow_succ', mul_assoc]

private theorem normEqOne : w.norm 1 = 1 := by
  obtain ⟨hm, -, -, hz, -⟩ := (hL F).1 w 1 1
  have hNeInProof : w.norm 1 ≠ 0 := fun h => one_ne_zero (hz.1 h)
  rw [mul_one] at hm
  exact (mul_eq_left₀ hNeInProof).1 hm.symm

private theorem normEqOfFn (y : F) (n : ℕ) : w.norm (y ^ n) = w.norm y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, normEqOne hL]
  | succ n ih => rw [pow_succ, ((hL F).1 w _ _).1, ih, pow_succ]

private theorem finsuppLeM (x : ℕ → F) (M : ℝ) (hM : 0 ≤ M) (n : ℕ) (hx : ∀ m < n, w.norm (x m)
    ≤ M) :
    w.norm (∑ m ∈ range n, x m) ≤ w.bound 2 ^ n * M := by
  induction n with
  | zero => simpa using ((hL F).1 w 0 0).2.2.2.1.2 rfl ▸ hM
  | succ n ih =>
    have hb := ((hL F).2.1 w 2 2).1
    rw [sum_range_succ]
    calc w.norm (∑ m ∈ range n, x m + x n)
        ≤ w.bound 2 * max (w.norm (∑ m ∈ range n, x m)) (w.norm (x n)) := ((hL F).1 w _ _).2.2.2.2
      _ ≤ w.bound 2 * (w.bound 2 ^ n * M) :=
          mul_le_mul_of_nonneg_left (max_le (ih fun m hm => hx m (hm.trans n.lt_succ_self))
            ((hx n n.lt_succ_self).trans (le_mul_of_one_le_left hM (one_le_pow₀ hb))))
            (zero_le_one.trans hb)
      _ = w.bound 2 ^ (n + 1) * M := by ring

private theorem normLeBound_4 (n : ℕ) (hn : 0 < n) (y : F) (d : ℕ → F) (A : ℝ) (hA : 1 ≤ A)
    (hd : ∀ m < n, w.norm (d m) ≤ A) (h : y ^ n = ∑ m ∈ range n, d m * y ^ m) :
    w.norm y ≤ w.bound 2 ^ n * A := by
  have hb := ((hL F).2.1 w 2 2).1
  have h1 : 1 ≤ w.bound 2 ^ n * A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb) hA
  by_cases hr : w.norm y ≤ 1
  · exact hr.trans h1
  rw [not_le] at hr
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hsum := finsuppLeM hL w (fun m => d m * y ^ m) (A * w.norm y ^ n)
    (mul_nonneg (zero_le_one.trans hA) (pow_nonneg (zero_le_one.trans hr.le) _)) (n + 1) fun m hm
        => by
      rw [((hL F).1 w _ _).1, normEqOfFn hL]
      exact mul_le_mul (hd m hm) (pow_le_pow_right₀ hr.le (Nat.lt_succ_iff.1 hm))
        (pow_nonneg (zero_le_one.trans hr.le) _) (zero_le_one.trans hA)
  rw [← h, normEqOfFn hL] at hsum
  have key : w.norm y * w.norm y ^ n ≤ (w.bound 2 ^ (n + 1) * A) * w.norm y ^ n := by
    calc w.norm y * w.norm y ^ n = w.norm y ^ (n + 1) := by ring
      _ ≤ w.bound 2 ^ (n + 1) * (A * w.norm y ^ n) := hsum
      _ = (w.bound 2 ^ (n + 1) * A) * w.norm y ^ n := by ring
  exact le_of_mul_le_mul_right key (pow_pos (one_pos.trans hr) _)

end Norms

section Integral
variable {k : Type} [Field k] {K : Type} [Field K] [Algebra k K]

private theorem adjoinEqRange {ι : Type} (T : ι → K) (g : K)
    (hg : ∀ O : ValuationSubring K, (∀ j, T j ∈ O) → (∀ c, algebraMap k K c ∈ O) → g ∈ O) :
    ∃ (n : ℕ) (d : ℕ → K), 0 < n ∧ (∀ m, d m ∈ Algebra.adjoin k (Set.range T)) ∧
      g ^ n = ∑ m ∈ range n, d m * g ^ m := by
  set S := Set.range T ∪ Set.range (algebraMap k K)
  have hint : IsIntegral (Subring.closure S) g := by
    have h : g ∈ (integralClosure (Subring.closure S) K).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      rintro ⟨O, hO⟩
      exact hg O (fun j => hO (Or.inl ⟨j, rfl⟩)) fun c => hO (Or.inr ⟨c, rfl⟩)
    exact h
  obtain ⟨p, hp, logHeightLeFinrank⟩ := hint
  have hle : Subring.closure S ≤ (Algebra.adjoin k (Set.range T)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨j, rfl⟩ | ⟨c, rfl⟩)
    · exact Algebra.subset_adjoin ⟨j, rfl⟩
    · exact Subalgebra.algebraMap_mem _ c
  have hn : 0 < p.natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [Polynomial.Monic.natDegree_eq_zero hp] at h0
    rw [h0, eval₂_one] at logHeightLeFinrank
    exact one_ne_zero logHeightLeFinrank
  refine ⟨p.natDegree, fun m => -((p.coeff m : Subring.closure S) : K), hn,
    fun m => neg_mem (hle (p.coeff m).2), ?_⟩
  rw [eval₂_eq_sum_range, sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at logHeightLeFinrank
  simp only [neg_mul, sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right logHeightLeFinrank

end Integral

section MatrixLinearIndependentCondition
variable {k : Type} [Field k] {V : Variety k}

private theorem regAt_4 {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht :
    IdealMvPolynomialAevalEqZeroLinear U t)
    (j : Fin s) {x : V.X} (hx : x ∈ U.1) : RegAt x (t j) :=
  (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

private theorem gMemO_3 (hC : AffineOpensValuationSubringCondition) (hU : ValuationSubringDominatesCondition) {U U' :
    V.X.affineOpens} {s s' : ℕ}
    {t : Fin s → V.K} {t' : Fin s' → V.K} (ht : IdealMvPolynomialAevalEqZeroLinear U t) (ht' : IdealMvPolynomialAevalEqZeroLinear U' t')
    (hNeInProof : ∃ x, x ∈ U.1) (hne' : ∃ x, x ∈ U'.1) (O : ValuationSubring V.K)
    (hO : ∀ j, Sum.elim t t' j ∈ O) (hk : ∀ c, algebraMap k V.K c ∈ O) :
    ∃ x ∈ U.1, x ∈ U'.1 ∧ ∀ g, RegAt x g → g ∈ O := by
  have hadj : ∀ {r : ℕ} (u : Fin r → V.K), (∀ j, u j ∈ O) → ∀ f ∈ Algebra.adjoin k (Set.range u),
      f ∈ O := by
    intro r u hu f hf
    induction hf using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hu j
    | algebraMap c => exact hk c
    | add _ _ _ _ ha hb => exact O.add_mem _ _ ha hb
    | mul _ _ _ _ ha hb => exact O.mul_mem _ _ ha hb
  obtain ⟨x, hx, hdx⟩ := hC k V U O hNeInProof fun f hf =>
    hadj t (fun j => hO (Sum.inl j)) f ((ht f).1 hf)
  obtain ⟨y, hy, hdy⟩ := hC k V U' O hne' fun f hf =>
    hadj t' (fun j => hO (Sum.inr j)) f ((ht' f).1 hf)
  obtain rfl := hU k V O x y hdx hdy
  exact ⟨x, hx, hy, fun g ⟨a, ha⟩ => ha ▸ hdx.1 a⟩

private theorem algebraMapPresheaf_2 {D : V.Divisor} {U U' : V.X.affineOpens} {f f' : V.K} (hf :
    D.EqnCondition_3 U f)
    (hf' : D.EqnCondition_3 U' f') {x : V.X} (hx : x ∈ U.1) (hx' : x ∈ U'.1) : IsUnitAt x (f' / f)
        := by
  have h := (hf' x hx').mul (hf x hx).fderivIdentity
  have he := D.eqnNeZero x
  convert h using 1
  rw [inv_div, div_mul_div_cancel₀ he]

end MatrixLinearIndependentCondition

section Values
variable {k : Type} [Field k] {V : Variety k} {F : Type} [Field F] [Algebra k F]

private theorem valueIdentity_5 (P : V.Point F) {g : V.K} (hg : RegAt P.pt g) (n : ℕ) :
    P.value (g ^ n) = P.value g ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), Point.schemeIdentity, map_one]
  | succ n ih =>
    rw [pow_succ, P.mulDistinct ((localRingImpl P.pt).pow_mem hg n) hg, ih, pow_succ]

private theorem valueIdentity_4 (P : V.Point F) {ι : Type} (S : Finset ι) {u : ι → V.K}
    (hu : ∀ i, RegAt P.pt (u i)) : P.value (∑ i ∈ S, u i) = ∑ i ∈ S, P.value (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, ← map_zero (algebraMap k V.K), Point.schemeIdentity, map_zero]
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha, P.valueIdentity_2 (hu a) ((localRingImpl P.pt).sum_mem fun i _ => hu
        i), ih]

private theorem valueEqRange_2 (P : V.Point F) {g : V.K} {d : ℕ → V.K} {n : ℕ} (hg : RegAt P.pt g)
    (hd : ∀ m, RegAt P.pt (d m)) (h : g ^ n = ∑ m ∈ range n, d m * g ^ m) :
    P.value g ^ n = ∑ m ∈ range n, P.value (d m) * P.value g ^ m := by
  have hm : ∀ m, RegAt P.pt (d m * g ^ m) := fun m =>
    (localRingImpl P.pt).mul_mem (hd m) ((localRingImpl P.pt).pow_mem hg m)
  have := congrArg P.value h
  rw [valueIdentity_5 P hg, valueIdentity_4 P _ hm] at this
  rw [this]
  exact sum_congr rfl fun m _ => by rw [P.mulDistinct (hd m) ((localRingImpl P.pt).pow_mem hg m),
      valueIdentity_5 P hg]

end Values

private theorem normLeBound_5 (hL : NumberFieldPlaceCondition) (logHeightInProof_8 : NumberFieldAdjoinCondition) (hC : AffineOpensValuationSubringCondition) (hU
    : ValuationSubringDominatesCondition)
    {k : Type} [Field k] [NumberField k] {V : Variety k} {U U' : V.X.affineOpens} {s s' : ℕ} {t :
        Fin s → V.K}
    {t' : Fin s' → V.K} (ht : IdealMvPolynomialAevalEqZeroLinear U t) (ht' : IdealMvPolynomialAevalEqZeroLinear U' t') (hne' : ∃ x, x ∈ U'.1)
    {D : V.Divisor} {f f' : V.K} (hf : D.EqnCondition_3 U f) (hf' : D.EqnCondition_3 U' f') (N : ℕ+) :
    ∃ M : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F),
      P.pt ∈ U.1 → P.pt ∈ U'.1 → (∀ j, w.norm (P.value (t j)) ≤ w.bound N) →
        (∀ j, w.norm (P.value (t' j)) ≤ w.bound N) →
          w.norm (P.value (f' / f)) ≤ w.bound M ∧ w.norm (P.value (f / f')) ≤ w.bound M := by
  by_cases hNeInProof : ∃ x, x ∈ U.1
  swap
  · exact ⟨1, fun F _ _ _ P w hP => absurd ⟨P.pt, hP⟩ hNeInProof⟩
  set T : Fin s ⊕ Fin s' → V.K := Sum.elim t t'
  have hmem : ∀ g, (∀ x ∈ U.1, x ∈ U'.1 → RegAt x g) →
      ∀ O : ValuationSubring V.K, (∀ j, T j ∈ O) → (∀ c, algebraMap k V.K c ∈ O) → g ∈ O := by
    intro g hg O hO hk
    obtain ⟨x, hx, hx', hxO⟩ := gMemO_3 hC hU ht ht' hNeInProof hne' O hO hk
    exact hxO g (hg x hx hx')
  have honeImpl : ∀ g, (∀ x ∈ U.1, x ∈ U'.1 → RegAt x g) → ∃ M : ℕ+,
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F),
        (∀ j, RegAt P.pt (T j)) → (∀ j, w.norm (P.value (T j)) ≤ w.bound N) → RegAt
            P.pt g →
          w.norm (P.value g) ≤ w.bound M := by
    intro g hg
    obtain ⟨n, d, hn, hd, heq⟩ := adjoinEqRange (k := k) T g (hmem g hg)
    choose argInProof_2 hNdImpl using fun m => logHeightInProof_8 k V _ T (d m) (hd m) N
    refine ⟨2 ^ n * ∏ m ∈ range n, argInProof_2 m, fun F _ _ _ P w hreg hbdImpl hgPImpl => ?_⟩
    have hvalImpl := valueEqRange_2 P hgPImpl (fun m => (hNdImpl m F P w hreg hbdImpl).1) heq
    rw [← boundIdentity_3 hL]
    refine normLeBound_4 hL w n hn _ _ _ ((hL F).2.1 w _ 1).1 (fun m hm => ?_) hvalImpl
    exact (hNdImpl m F P w hreg hbdImpl).2.trans (boundBound hL w (dvd_prod_of_mem _ (mem_range.2 hm)))
  obtain ⟨M₁, hM₁⟩ := honeImpl (f' / f) fun x hx hx' => (algebraMapPresheaf_2 hf hf' hx hx').2.1
  obtain ⟨M₂, hM₂⟩ := honeImpl (f / f') fun x hx hx' => (algebraMapPresheaf_2 hf' hf hx' hx).2.1
  refine ⟨M₁ * M₂, fun F _ _ _ P w hP hP' hb hb' => ?_⟩
  have hreg : ∀ j, RegAt P.pt (T j) := by
    rintro (j | j)
    · exact regAt_4 ht j hP
    · exact regAt_4 ht' j hP'
  have hbdImpl : ∀ j, w.norm (P.value (T j)) ≤ w.bound N := by
    rintro (j | j)
    · exact hb j
    · exact hb' j
  exact ⟨(hM₁ F P w hreg hbdImpl (algebraMapPresheaf_2 hf hf' hP hP').2.1).trans
      (boundBound hL w (dvd_mul_right _ _)),
    (hM₂ F P w hreg hbdImpl (algebraMapPresheaf_2 hf' hf hP' hP).2.1).trans (boundBound hL w
        (dvd_mul_left _ _))⟩

end ArithmeticConditionCondition_92

open ArithmeticConditionCondition_92 in
theorem hbestCovers : ArithmeticConditionCondition_92 := by
  intro hL logHeightInProof_8 hC hU k _ _ V q s 𝒜 D f l hf hbest x
  obtain ⟨i₀, hx⟩ := 𝒜.covers x
  refine ⟨𝒜.U i₀, f i₀, s, 𝒜.t i₀, hx, hf i₀, 𝒜.coordinates i₀, fun N => ?_⟩
  choose M hM using fun i => normLeBound_5 hL logHeightInProof_8 hC hU (𝒜.coordinates i) (𝒜.coordinates i₀)
      ⟨x, hx⟩
    (hf i) (hf i₀) N
  refine ⟨∏ i, M i, fun F _ _ _ P w hP hsupp hbdImpl => ?_⟩
  obtain ⟨i, hi, hl⟩ := hbest F P w
  have hti : ∀ j, w.norm (P.value (𝒜.t i j)) ≤ w.bound N :=
    hi.2 i₀ hP _ ((hL F).2.1 w N 1).1 hbdImpl
  obtain ⟨h₁, h₂⟩ := hM i F P w hi.1 hP hti hbdImpl
  have hdvd := boundBound hL w (dvd_prod_of_mem M (mem_univ i))
  have hEqnEqBy : IsUnitAt P.pt (D.eqn P.pt) := by
    by_contra h
    exact hsupp h
  have hui : IsUnitAt P.pt (f i) := by
    have := (hf i P.pt hi.1).mul hEqnEqBy
    rwa [div_mul_cancel₀ _ (D.eqnNeZero _)] at this
  have hg := algebraMapPresheaf_2 (hf i) (hf i₀) hi.1 hP
  have hvalImpl : P.value (f i₀) = P.value (f i₀ / f i) * P.value (f i) := by
    rw [← P.mulDistinct hg.2.1 hui.2.1, div_mul_cancel₀ _ hui.1]
  have hinv : P.value (f i / f i₀) = (P.value (f i₀ / f i))⁻¹ := by
    rw [← P.valueIdentity_6 hg, inv_div]
  have hPowEqMatrix := (hL F).1 w
  have hpos : 0 < w.norm (P.value (f i₀ / f i)) :=
    lt_of_le_of_ne (hPowEqMatrix _ 0).2.2.1 fun h => (P.valueIff.2 hg) ((hPowEqMatrix _ 0).2.2.2.1.1
        h.symm)
  have hPosIffDistinct : 0 < w.norm (P.value (f i)) :=
    lt_of_le_of_ne (hPowEqMatrix _ 0).2.2.1 fun h => (P.valueIff.2 hui) ((hPowEqMatrix _ 0).2.2.2.1.1
        h.symm)
  rw [hl, hvalImpl, (hPowEqMatrix _ _).1, Real.log_mul hpos.ne' hPosIffDistinct.ne',
    show ∀ a b : ℝ, -a + (b + a) = b from fun a b => by ring]
  rw [hinv, (hPowEqMatrix _ 0).2.1] at h₂
  rw [abs_le]
  constructor
  · rw [neg_le, ← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 hpos) (h₂.trans hdvd)
  · exact Real.log_le_log hpos (h₁.trans hdvd)

end Arithmetic.CompleteVarieties
