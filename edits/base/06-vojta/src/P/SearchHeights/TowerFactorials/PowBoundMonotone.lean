import P.SearchHeights.TowerFactorials.Count8
import P.SearchHeights.BoundedDegreeSizes.LogNonneg

noncomputable section
namespace ArithmeticImpl.QuotOneLeTwoPowTheory
open AbcStatementImpl NumberField MvPolynomial ArithmeticImpl.V ArithmeticImpl.V.EffectiveFormImpl ArithmeticImpl.V.depthInProof ArithmeticImpl.PairMvPolynomialTheory ArithmeticImpl.MvPolynomialPrimeCondition
open ArithmeticImpl.PairMvPolynomialTheory.LiftLangCondition (algOfSize)

private theorem valueNonneg_2 {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem arithmeticInProof_362 {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : CardNatAbsCondition.AlgOfSizeNatAbsCondition G) : CardNatAbsCondition.AlgOfSizeNatAbsCondition G' := by
  intro E g x y hx hy
  obtain ⟨h1, h2, h3, h4, h5, h6Impl⟩ := hG E g x y hx hy
  exact ⟨algOfSize (h g) h1, algOfSize (h g) h2, algOfSize (h g) h3, algOfSize (h g) h4,
    fun i => algOfSize (h g) (h5 i), fun m hm => algOfSize (h g) (h6Impl m hm)⟩

private theorem quotBase {a : ℕ} {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) {K : Type} [Field K] [CharZero K] {n : ℕ}
    {z : Fin n → K} (hG : MatrixUpdateCondition a G z) : MatrixUpdateCondition a G' z where
  quot := by
    intro g ι _ w x h1 h2 h3
    exact algOfSize (h g) (hG.quot g ι w x h1 h2 h3)
  base := by
    intro g ι _ y x h1 h2 h3 h4
    exact algOfSize (h g) (hG.base g ι y x h1 h2 h3 h4)
  det := by
    intro g M hM
    exact algOfSize (h g) (hG.det g M hM)
  deriv := by
    intro g D x h1 h2
    exact algOfSize (h g) (hG.deriv g D x h1 h2)

private theorem langInProof_11 {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : LangImpl.NumberFieldPolynomialCondition G) :
    LangImpl.NumberFieldPolynomialCondition G' := by
  intro g F τ _ _ _ w x R hR hk hx
  refine (hG g F τ w x R hR hk hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => valueNonneg_2 (w l))

private theorem mulLeMulOfNonnegRightAddNonneg {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : NumberFieldQuotOfSizeCondition G) : NumberFieldQuotOfSizeCondition G' := by
  intro g F ι _ _ _ w x hx
  refine (hG g F ι w x hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => valueNonneg_2 (w l))

private theorem monotoneInProof_57 (a : ℕ) : Monotone (rankLePow a) := fun b b' h => by
  unfold rankLePow
  exact Nat.pow_le_pow_left (by omega) _

private theorem powBoundInProof_1499 (a b : ℕ) {k : ℕ} (hk : k ≤ 2 ^ (10 ^ 5 * (a + 1))) : (b + 2) ^ k ≤ rankLePow a b := by
  unfold rankLePow
  exact Nat.pow_le_pow_right (by omega) hk

private theorem powLeExp (a : ℕ) {m : ℕ} (hm : m ≤ 100 * (a + 1)) : 2 ^ m ≤ 2 ^ (10 ^ 5 * (a + 1)) :=
  Nat.pow_le_pow_right (by norm_num) (hm.trans (Nat.mul_le_mul_right _ (by norm_num)))

private theorem bBound_36 (a b : ℕ) : b ≤ rankLePow a b :=
  (Nat.le_add_right b 2).trans (by simpa using powBoundInProof_1499 a b (k := 1) Nat.one_le_two_pow)

/-- `powBoundInProof_955` for an arbitrary inflationary `f`. Stated directly for `f = rankLePow a`, the proof makes nanoda overflow its
stack: comparing terms that agree only up to `id`, it unfolds `rankLePow a b = (b + 2) ^ 2 ^ (10 ^ 5 * (a + 1))` and
recurses through the exponent. -/
private theorem powBoundInProof_955_gen (f : ℕ → ℕ) (hf : ∀ x, x ≤ f x) {i : ℕ} (hi : 0 < i) (b : ℕ) : f b ≤ f^[i] b := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le hf j (f b)

private theorem powBoundInProof_955 (a : ℕ) {i : ℕ} (hi : 0 < i) (b : ℕ) : rankLePow a b ≤ (rankLePow a)^[i] b :=
  powBoundInProof_955_gen (rankLePow a) (bBound_36 a) hi b

private theorem powBoundInProof_1592 (a b : ℕ) : (a + b + 2) ^ 4 ≤ rankLePow a b := by
  have e0 : a + b + 2 ≤ (a + 1) * (b + 2) := by nlinarith
  have e1 : (a + 1) * (b + 2) ≤ 2 ^ a * (b + 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  have e2 : 2 ^ a * (b + 2) ≤ (b + 2) ^ (a + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) a)
  have e3Impl : (a + 1) * 4 ≤ 2 ^ (10 ^ 5 * (a + 1)) := by
    have f1 : (a + 1) * 4 ≤ 2 ^ (a + 1) * 4 := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have f2 : 2 ^ (a + 1) * 4 = 2 ^ (a + 3) := by ring
    exact f1.trans (f2.le.trans (powLeExp a (by omega)))
  calc (a + b + 2) ^ 4 ≤ ((b + 2) ^ (a + 1)) ^ 4 := Nat.pow_le_pow_left (e0.trans (e1.trans e2)) 4
    _ = (b + 2) ^ ((a + 1) * 4) := by rw [← pow_mul]
    _ ≤ rankLePow a b := powBoundInProof_1499 a b e3Impl

private theorem powBoundInProof_1538 (a b : ℕ) : (b + 2) ^ 200 ≤ rankLePow a b :=
  powBoundInProof_1499 a b ((by norm_num : 200 ≤ 2 ^ 8).trans (powLeExp a (by omega)))

private theorem powBoundInProof_1325 (hF : SubIffFamCondition.MonotoneConditionCondition) (a b : ℕ) : (SubIffFamCondition.arithmeticInProof 0)^[9] b ≤ rankLePow a b := by
  have h := (hF 0).2.1 9 b
  rw [Nat.zero_add, Nat.zero_add] at h
  refine h.trans (powBoundInProof_1499 a b ?_)
  calc 11 ^ (2 * 9) ≤ (2 ^ 4) ^ (2 * 9) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (4 * (2 * 9)) := by rw [← pow_mul]
    _ ≤ 2 ^ (10 ^ 5 * (a + 1)) := powLeExp a (by omega)

theorem powBoundMonotone : QuotOneLeTwoPowTheory.LangCondition_20 := by
  intro hF phiInProof_4 logMax_19 hR hQ a i hi
  have hle := powBoundInProof_955 a hi
  refine ⟨(monotoneInProof_57 a).iterate i, fun b => (powBoundInProof_1592 a b).trans (hle b),
    arithmeticInProof_362 (fun g => (powBoundInProof_1538 a g).trans (hle g)) phiInProof_4, ?_,
    langInProof_11 (fun g => (powBoundInProof_1325 hF a g).trans (hle g)) hR,
    mulLeMulOfNonnegRightAddNonneg (fun g => (powBoundInProof_1325 hF a g).trans (hle g)) hQ⟩
  intro K _ _ n z hz hn
  exact quotBase hle (logMax_19 a K n z hz hn)

end ArithmeticImpl.QuotOneLeTwoPowTheory
