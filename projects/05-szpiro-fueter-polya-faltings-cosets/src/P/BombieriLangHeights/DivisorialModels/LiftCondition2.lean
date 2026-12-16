module
public import P.BombieriLangHeights.DivisorialModels.LiftSchemeSettingCondition
public import P.BombieriLangHeights.DivisorialModels.LogNonneg

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Arithmetic.ExplicitHeights Arithmetic.ExplicitHeights.LiftLangCondition Real

private theorem powIdentity_90 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a : K} (ha : a ∈ z.A) (e : ℕ) :
    z.val (a ^ e) = z.val a ^ e := by
  rw [pointEq z ha, pointEq z (z.A.pow_mem ha e)]
  exact map_pow z.φ ⟨a, ha⟩ e

private theorem valueEqZero_201 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]
  exact map_zero z.φ

private theorem oneIdentity_89 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem]
  exact map_one z.φ

private theorem algebraMapMulInvCancelEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a : K} (ha : a ∈ z.A)
    (hi : a⁻¹ ∈ z.A) (h0 : a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ := by
  have h := algebraMapInProof_2 z ha hi
  rw [mul_inv_cancel₀ h0, oneIdentity_89] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem normIdentity_32 (hPL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 := (hl 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h0
  | succ k ih => rw [pow_succ, (hl _ _).1, ih, pow_succ]

private theorem boundBound_5 (hPL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) {a c : ℕ}
    (h : a ≤ c) : w.bound (factorial a) ≤ w.bound (factorial c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : factorial c = factorial a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (factorial a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (factorial a) 1).1) (hl ⟨m, hm0⟩ 1).1

private theorem aevalEqAlgebraMap_3 {σ F : Type} [Field F] {p : MvPolynomial σ ℤ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : F) (x : σ → F) : aeval (fun i => c * x i) p = c ^ d * aeval x p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hp (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

private theorem boundedDegreeMvPolynomial_8 {σ : Type} (s : σ) {k g : ℕ} (h : k ≤ g) : Bounded g (X s ^ k : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X_pow]; exact h, ?_⟩
  rw [support_X_pow]
  simp [X_pow_eq_monomial, Nat.one_le_two_pow]

private theorem polynomialMemO {K ι : Type} [Field K] (O : ValuationSubring K) (w : ι → K) (hw : ∀ l, w l ∈ O)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

private theorem oneLeValuation_4 {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O)
    (h0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 := (O.valuation_le_one_iff c).2 hc
  have hm : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := hm.symm
    _ ≤ 1 * O.valuation c⁻¹ := by gcongr
    _ = O.valuation c⁻¹ := one_mul _

private theorem valuationEqOne_10 {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O) (hi : c⁻¹ ∈ O)
    (h0 : c ≠ 0) : O.valuation c = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff c).2 hc) ?_
  simpa using oneLeValuation_4 O hi (inv_ne_zero h0)

private theorem valuationIdentity_90 {P : Pair} {m k : ℕ} {f : P.K} (hf : ValuationSubringIsDivisorial P m k f) (rEqZero : f ≠ 0)
    (b : Fin (P.M + 1)) (O : ValuationSubring P.K) (hO : IsDivisorial ℚ P.n O) (ht : ∀ i, P.x i / P.x b ∈ O) :
    ∃ u : Fin P.n → P.K, P.matrixDet u ≠ 0 ∧ 1 ≤ O.valuation (P.x b ^ k / f * P.matrixDet u ^ m) ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1) := by
  obtain ⟨u, hJImpl, hc, hu⟩ := hf O b hO ht
  refine ⟨u, hJImpl, ?_, hu⟩
  have hc0 : f / (P.x b ^ k * P.matrixDet u ^ m) ≠ 0 :=
    div_ne_zero rEqZero (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hJImpl))
  have he : P.x b ^ k / f * P.matrixDet u ^ m = (f / (P.x b ^ k * P.matrixDet u ^ m))⁻¹ := by
    rw [inv_div]; ring
  rw [he]
  exact oneLeValuation_4 O hc hc0

private theorem normFinrankUnfoldLe (hPL : NumberFieldPlaceCondition) (P : Pair) {F ι : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (c : ι → F) (w : Place F) (h : ¬ ∃ v, w = .inr v ∧ ¬ PairForm.AevalDegCondition P y v) :
    normNormFinrank w c ≤ inrNormFinrank P y w := by
  have hn : 0 ≤ w.logNorm := ((hPL F).2.1 w 1 1).2.2.1
  have hc : normNormFinrank w c ≤ w.logNorm := by
    unfold normNormFinrank; split_ifs
    · exact le_rfl
    · exact hn
  rcases w with v | v
  · have h0 : inrNormFinrank P y (.inl v) ≥ 0 := by
      unfold inrNormFinrank; split_ifs
      · exact hn
      · exact le_rfl
    exact hc.trans ((show Place.logNorm (Sum.inl v : Place F) = 0 from rfl).le.trans h0)
  · have hm : PairForm.AevalDegCondition P y v := by
      by_contra hm; exact h ⟨v, rfl, hm⟩
    unfold inrNormFinrank
    rw [if_pos ⟨v, rfl, hm⟩]
    exact hc

theorem liftCondition_50 : LiftCondition_35 := by
  intro hPL G G' liftInProof_39 hS errInProof_14 sigmaInProof_5 updateInProof_19 g P T m k N f distCone hT hDiv rEqZero F _ _ z w hz
  have hG := liftInProof_39.1
  have logHeightInProof_8 := distCone.1
  have hHt's_3 := distCone.2.1
  have hfsImpl := (errInProof_14 g P T m k N f distCone hT).1
  let E : FieldCharZeroCharZeroQuotData := ⟨P.K, Fin P.n, P.x ∘ T, logHeightInProof_8.2.1⟩
  have phiInProof_4 := hS.1
  have toSInProof := hS.2.1
  have hAddEqAddBound : g + 2 ≤ G g := addBound_4 hG g
  have c0 : g ≤ G g := (Nat.le_add_right g 2).trans hAddEqAddBound
  have c1 : G g ≤ G (G g) := hG.1 c0
  have c2 : G (G g) ≤ G (G (G g)) := hG.1 c1
  have c3Impl : G (G (G g)) ≤ G (G (G (G g))) := hG.1 c2
  have hfin : G (G (G (G g))) ≤ G' g :=
    (powBoundInProof_6 hG (show 4 ≤ 99 by norm_num) g).trans (liftInProof_39.2 g)
  have hA : ∀ {s : ℕ} {x : P.K}, s ≤ G (G (G (G g))) → AlgOfSize s (P.x ∘ T) x → x ∈ z.A :=
    fun hs hx => hz _ (algOfSize (hs.trans hfin) hx)
  have hgen : AlgOfSizeCondition (G (G (G (G g)))) (P.x ∘ T) z := fun x hx => hz x (algOfSize hfin hx)
  have hM : P.M + 1 + 1 ≤ G (G (G g)) := by
    have := addBound_4 hG g
    have := logHeightInProof_8.1
    omega
  have hm1 : m ≤ G (G (G g)) := by have := hHt's_3; omega
  have hxs : ∀ b, AlgOfSize g (P.x ∘ T) (P.x b) := logHeightInProof_8.2.2.1
  have levelInProof_20 : ∀ b, AlgOfSize (G g) (P.x ∘ T) (P.x b)⁻¹ := fun b => (phiInProof_4 E g _ _ (hxs b) (hxs b)).2.2.2.1
  have htsImpl : ∀ b j, AlgOfSize (G (G g)) (P.x ∘ T) (P.x j / P.x b) := fun b j => by
    rw [div_eq_mul_inv]; exact (phiInProof_4 E (G g) _ _ (algOfSize c0 (hxs j)) (levelInProof_20 b)).2.1
  have hFinitePlace_2 : ∀ i, AlgOfSize (G (G g)) (P.x ∘ T) (f i)⁻¹ := fun i => (phiInProof_4 E (G g) _ _ (hfsImpl i) (hfsImpl i)).2.2.2.1
  have hbs : ∀ b i, f i ≠ 0 → AlgOfSize (G (G g)) (P.x ∘ T) (P.x b ^ k / f i) := by
    intro b i hi
    refine (toSInProof E (G g) (Option (Fin (P.M + 1)))).1 (fun o => o.elim (f i) P.x) _ ?_ ?_
    · intro o; cases o with
      | none => exact hfsImpl i
      | some c => exact algOfSize c0 (hxs c)
    · refine ⟨X (some b) ^ k, X none ^ 1, boundedDegreeMvPolynomial_8 _ (by omega), boundedDegreeMvPolynomial_8 _ (by omega), ?_, ?_⟩
      · simpa using hi
      · simp only [map_pow, aeval_X, Option.elim, pow_one]; field_simp
  have hxA : ∀ b, P.x b ∈ z.A := fun b => hA (by omega) (hxs b)
  have hHstop : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => hA (by omega) (levelInProof_20 b)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA (by omega) (hfsImpl i)
  have hHmono_2 : ∀ i, (f i)⁻¹ ∈ z.A := fun i => hA (by omega) (hFinitePlace_2 i)
  have hl := (hPL F).1 w
  have hbdImpl := (hPL F).2.1 w
  have hIdealIdentity_5 : ∀ x : F, 0 ≤ w.norm x := fun x => (hl x x).2.2.1
  have hNormIdentity_27 : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hIdealIdentity_5 x) (fun h => hx ((hl x x).2.2.2.1.1 h.symm))
  obtain ⟨b0Impl, hb0Impl⟩ := exists_eq_ciSup_of_finite (f := fun b => w.norm (z.val (P.x b)))
  have hle : ∀ b, w.norm (z.val (P.x b)) ≤ w.norm (z.val (P.x b0Impl)) := fun b => by
    rw [hb0Impl]; exact le_ciSup (f := fun b => w.norm (z.val (P.x b))) (Finite.bddAbove_range _) b
  have hb01 : 1 ≤ w.norm (z.val (P.x b0Impl)) := by
    have := hle 0
    rwa [P.x_zero, oneIdentity_89, ← pow_zero (1 : F), normIdentity_32 hPL, pow_zero] at this
  have hNormEqZeroLtOne : 0 < w.norm (z.val (P.x b0Impl)) := zero_lt_one.trans_le hb01
  obtain ⟨i1Impl, hi1⟩ : ∃ i, f i ≠ 0 := by
    by_contra h; push_neg at h; exact rEqZero (funext h)
  haveI : Nonempty (Fin N) := ⟨i1Impl⟩
  obtain ⟨i0, hi0Impl⟩ := exists_eq_ciSup_of_finite (f := fun i => w.norm (z.val (f i)))
  have hfleImpl : ∀ i, w.norm (z.val (f i)) ≤ w.norm (z.val (f i0)) := fun i => by
    rw [hi0Impl]; exact le_ciSup (f := fun i => w.norm (z.val (f i))) (Finite.bddAbove_range _) i
  have hHt's_2 : z.val (f i1Impl) ≠ 0 := by
    have h := algebraMapInProof_2 z (hfA i1Impl) (hHmono_2 i1Impl)
    rw [mul_inv_cancel₀ hi1, oneIdentity_89] at h
    exact left_ne_zero_of_mul_eq_one h.symm
  have hNormEqTransLe : 0 < w.norm (z.val (f i0)) := (hNormIdentity_27 _ hHt's_2).trans_le (hfleImpl i1Impl)
  have hLtIrreflDistinct : z.val (f i0) ≠ 0 := fun h => by rw [h, (hl 0 0).2.2.2.1.2 rfl] at hNormEqTransLe; exact lt_irrefl _ hNormEqTransLe
  have hHt's : f i0 ≠ 0 := fun h => hLtIrreflDistinct (by rw [h, valueEqZero_201])
  obtain ⟨bbImpl, hbbImpl⟩ : ∃ bbImpl, bbImpl = P.x b0Impl ^ k / f i0 := ⟨_, rfl⟩
  have hDivNeZeroDistinct_3 : bbImpl ≠ 0 := by rw [hbbImpl]; exact div_ne_zero (pow_ne_zero _ (P.x_ne b0Impl)) hHt's
  have hAlgOfSizeIdentity_17 : AlgOfSize (G (G g)) (P.x ∘ T) bbImpl := hbbImpl ▸ hbs b0Impl i0 hHt's
  have hPowIdentity_250 : z.val bbImpl = z.val (P.x b0Impl) ^ k * (z.val (f i0))⁻¹ := by
    rw [hbbImpl, div_eq_mul_inv, algebraMapInProof_2 z (z.A.pow_mem (hxA b0Impl) k) (hHmono_2 i0), powIdentity_90 z (hxA b0Impl),
      algebraMapMulInvCancelEq z (hfA i0) (hHmono_2 i0) hHt's]
  have detFinThree_16 : w.norm (z.val bbImpl) = w.norm (z.val (P.x b0Impl)) ^ k * (w.norm (z.val (f i0)))⁻¹ := by
    rw [hPowIdentity_250, (hl _ _).1, normIdentity_32 hPL, (hl _ 1).2.1]
  have hNormIdentity_26 : 0 < w.norm (z.val bbImpl) := by rw [detFinThree_16]; positivity
  have hkeyImpl : log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) =
      -log (w.norm (z.val bbImpl)) := by
    rw [← hb0Impl, ← hi0Impl, detFinThree_16, log_mul (pow_ne_zero _ hNormEqZeroLtOne.ne') (inv_ne_zero hNormEqTransLe.ne'), log_pow, log_inv]
    ring
  obtain ⟨t, htd⟩ : ∃ t : Fin (P.M + 1) → P.K, t = fun j => P.x j / P.x b0Impl := ⟨_, rfl⟩
  have htjImpl : ∀ j, t j = P.x j / P.x b0Impl := fun j => by rw [htd]
  have htA : ∀ j, t j ∈ z.A := fun j => htjImpl j ▸ hA (by omega) (htsImpl b0Impl j)
  have hvt : ∀ j, z.val (t j) = z.val (P.x j) * (z.val (P.x b0Impl))⁻¹ := fun j => by
    rw [htjImpl, div_eq_mul_inv, algebraMapInProof_2 z (hxA j) (hHstop b0Impl), algebraMapMulInvCancelEq z (hxA b0Impl) (hHstop b0Impl) (P.x_ne b0Impl)]
  have hnt : ∀ j, w.norm (z.val (t j)) ≤ 1 := fun j => by
    rw [hvt, (hl _ _).1, (hl _ 1).2.1, ← div_eq_mul_inv, div_le_one hNormEqZeroLtOne]
    exact hle j
  have hdivImpl := fun O hO (hO' : ∀ j, t j ∈ O) =>
    valuationIdentity_90 (hDiv i0) hHt's b0Impl O hO (fun j => htjImpl j ▸ hO' j)
  have hB : log (w.bound (factorial (G (G (G (G g)))))) ≤ log (w.bound (factorial (G' g))) :=
    log_le_log (zero_lt_one.trans_le (hbdImpl _ 1).1) (boundBound_5 hPL w hfin)
  have hOneLeLog_2 : 0 ≤ ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) :=
    add_nonneg (Finset.sum_nonneg fun i _ => posLog_nonneg)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => posLog_nonneg))
  have hL0Impl : 0 ≤ (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) /
      ((g : ℝ) + 1) := div_nonneg hOneLeLog_2 (by positivity)
  by_cases hcaseImpl : ∃ v, w = .inr v ∧ ¬ PairForm.AevalDegCondition P (z.val ∘ P.x) v
  ·
    obtain ⟨v, hwv, hnm⟩ := hcaseImpl
    have rangeInProof_117 : inrNormFinrank P (z.val ∘ P.x) w = 0 := by
      unfold inrNormFinrank
      rw [if_neg]
      rintro ⟨v', hv', hm⟩
      rw [hwv] at hv'
      obtain rfl := Sum.inr_injective hv'
      exact hnm hm
    simp only [PairForm.AevalDegCondition, not_forall, not_exists, not_lt] at hnm
    obtain ⟨j, hj⟩ := hnm
    obtain ⟨h, hNatDegreeEqPolynomial⟩ : ∃ h, h = aeval t (P.g j) := ⟨_, rfl⟩
    have submoduleSubfield_5 := mvPolynomialIdentity_16 z t htA (P.g j)
    rw [← hNatDegreeEqPolynomial] at submoduleSubfield_5
    have hDegIdentity_2 : z.val h = (z.val (P.x b0Impl))⁻¹ ^ P.deg j * aeval (fun b => z.val (P.x b)) (P.g j) := by
      rw [submoduleSubfield_5.2, ← aevalEqAlgebraMap_3 (P.homogeneous j)]
      have hfunImpl : (fun l => z.val (t l)) = fun i => (z.val (P.x b0Impl))⁻¹ * z.val (P.x i) :=
        funext fun l => by rw [hvt, mul_comm]
      rw [hfunImpl]
    have hAddBound_20 : 1 ≤ w.norm (z.val h) := by
      rw [hDegIdentity_2, (hl _ _).1, normIdentity_32 hPL, (hl _ 1).2.1, inv_pow, ← div_eq_inv_mul,
        one_le_div (pow_pos hNormEqZeroLtOne _), hwv]
      simp only [Place.norm]
      exact hj b0Impl
    have listHeightLog : h ≠ 0 := fun h0 => by
      rw [h0, valueEqZero_201, (hl 0 0).2.2.2.1.2 rfl] at hAddBound_20; exact absurd hAddBound_20 (by norm_num)
    have hAlgOfSizeEqBy_13 : AlgOfSize (G (G (G g))) (P.x ∘ T) h⁻¹ := by
      refine (toSInProof E (G (G g)) (Fin (P.M + 1))).1 t h⁻¹ (fun l => htjImpl l ▸ htsImpl b0Impl l) ⟨X 0 ^ 0, P.g j,
        boundedDegreeMvPolynomial_8 _ (Nat.zero_le _), boundedDegree (c0.trans c1) (logHeightInProof_8.2.2.2 j), hNatDegreeEqPolynomial ▸ listHeightLog, ?_⟩
      rw [← hNatDegreeEqPolynomial, mul_inv_cancel₀ listHeightLog]; simp
    have hLeRflIdentity_25 : h⁻¹ ∈ z.A := hA (by omega) hAlgOfSizeEqBy_13
    have hNormEqBy_21 : w.norm (z.val h⁻¹) ≤ 1 := by
      rw [algebraMapMulInvCancelEq z submoduleSubfield_5.1 hLeRflIdentity_25 listHeightLog, (hl _ 1).2.1]; exact inv_le_one_of_one_le₀ hAddBound_20
    obtain ⟨t', hMulNeZeroDistinct_3, ht's⟩ : ∃ t' : Fin (P.M + 1 + 1) → P.K, t' 0 = h⁻¹ ∧ ∀ j, t' j.succ = t j :=
      ⟨Fin.cons h⁻¹ t, rfl, fun j => rfl⟩
    have hAintInProof : AlgOfSizeValuationSubringCondition (G (G (G g))) P T m t' bbImpl := by
      refine ⟨boundedDegree_9 (c0.trans (c1.trans c2)) logHeightInProof_8, hT, hM, hm1, Fin.forall_fin_succ.2 ⟨?_, fun l => ?_⟩,
        algOfSize c2 hAlgOfSizeIdentity_17, hDivNeZeroDistinct_3, ?_⟩
      · rw [hMulNeZeroDistinct_3]; exact hAlgOfSizeEqBy_13
      · rw [ht's, htjImpl]; exact algOfSize c2 (htsImpl b0Impl l)
      · intro O hO hC
        have hHt'sIdentity : ∀ l, t l ∈ O := fun l => ht's l ▸ hC.2 l.succ
        obtain ⟨u, -, h1, hu⟩ := hdivImpl O hO hHt'sIdentity
        refine ⟨u, hu ⟨j, ?_⟩, hbbImpl ▸ h1⟩
        have hm : aeval (fun i => P.x i / P.x b0Impl) (P.g j) = h := by rw [hNatDegreeEqPolynomial, htd]
        rw [hm]
        exact valuationEqOne_10 O (hNatDegreeEqPolynomial ▸ polynomialMemO O t hHt'sIdentity (P.g j)) (hMulNeZeroDistinct_3 ▸ hC.2 0) listHeightLog
    obtain ⟨u, hu, hineq⟩ := updateInProof_19 (G (G (G g))) P T m (P.M + 1 + 1) t' bbImpl hAintInProof F z w hgen
      (Fin.forall_fin_succ.2 ⟨by rw [hMulNeZeroDistinct_3]; exact hNormEqBy_21, fun l => by rw [ht's]; exact hnt l⟩)
    refine ⟨u, ⟨fun l => algOfSize hfin (hu.1 l), hu.2⟩, ?_⟩
    rw [hkeyImpl, rangeInProof_117, add_zero]
    have hinv : log⁺ (w.norm (z.val bbImpl))⁻¹ ≤ ∑ i, log⁺ (w.norm (z.val (f i))) := by
      refine (posLog_le_posLog (by linarith [inv_nonneg.2 (hIdealIdentity_5 (z.val bbImpl))]) ?_).trans
        (Finset.single_le_sum (f := fun i => log⁺ (w.norm (z.val (f i)))) (fun i _ => posLog_nonneg)
          (Finset.mem_univ i0))
      rw [detFinThree_16, mul_inv, inv_inv]
      exact mul_le_of_le_one_left (hIdealIdentity_5 _) (inv_le_one_of_one_le₀ (one_le_pow₀ hb01))
    have hgg : (g : ℝ) + 1 ≤ (G (G (G g)) : ℕ) + 1 := by
      have : g ≤ G (G (G g)) := c0.trans (c1.trans c2)
      exact_mod_cast Nat.add_le_add_right this 1
    have hdl : (log⁺ (w.norm (z.val bbImpl))⁻¹ + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) /
        ((G (G (G g)) : ℕ) + 1 : ℝ) ≤
        (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / ((g : ℝ) + 1) :=
      (div_le_div_of_nonneg_right (by linarith [hinv]) (by positivity)).trans
        (div_le_div_of_nonneg_left hOneLeLog_2 (by positivity) hgg)
    linarith
  ·
    obtain ⟨u, i, hu, hJImpl, hineq⟩ := sigmaInProof_5 (G (G (G g))) P T (P.M + 1) 1 m t (fun _ => bbImpl)
      (boundedDegree_9 (c0.trans (c1.trans c2)) logHeightInProof_8) hT (by omega) (by omega) hm1
      (fun l => by rw [htjImpl]; exact algOfSize c2 (htsImpl b0Impl l)) (fun _ => algOfSize c2 hAlgOfSizeIdentity_17) ⟨0, hDivNeZeroDistinct_3⟩
      (fun O hO hC => by obtain ⟨u, -, h1, -⟩ := hdivImpl O hO hC.2; exact ⟨u, 0, hbbImpl ▸ h1⟩) F z w hgen
      (fun l => (hnt l).trans (hbdImpl _ 1).1)
    beta_reduce at hineq
    refine ⟨u, ⟨fun l => algOfSize hfin (hu l), hJImpl⟩, ?_⟩
    rw [hkeyImpl]
    have hcmImpl := normFinrankUnfoldLe hPL P (z.val ∘ P.x) (z.val ∘ u) w hcaseImpl
    have hB1 : 0 < w.bound (factorial (G (G (G (G g))))) := zero_lt_one.trans_le (hbdImpl _ 1).1
    have hJLeIsLocalRing : 0 < w.norm (z.val (P.matrixDet u)) ^ m := by
      refine lt_of_le_of_ne (pow_nonneg (hIdealIdentity_5 _) _) fun h0 => ?_
      rw [← h0, mul_zero, mul_zero] at hineq
      exact absurd hineq (by norm_num)
    have differentiableOnEqExp := log_le_log one_pos hineq
    rw [log_one, log_mul hB1.ne' (mul_pos hNormIdentity_26 hJLeIsLocalRing).ne', log_mul hNormIdentity_26.ne' hJLeIsLocalRing.ne', log_pow] at differentiableOnEqExp
    have hmcImpl : 0 ≤ (m : ℝ) * (inrNormFinrank P (z.val ∘ P.x) w - normNormFinrank w (z.val ∘ u)) :=
      mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.2 hcmImpl)
    have he : (m : ℝ) * (log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u) +
        inrNormFinrank P (z.val ∘ P.x) w) = m * log (w.norm (z.val (P.matrixDet u))) +
        m * (inrNormFinrank P (z.val ∘ P.x) w - normNormFinrank w (z.val ∘ u)) := by ring
    rw [he]
    linarith

end Arithmetic.DivisorialModels
