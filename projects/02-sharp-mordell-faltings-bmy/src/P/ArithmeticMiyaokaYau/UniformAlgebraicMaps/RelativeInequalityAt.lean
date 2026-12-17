import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.HeightTransfer

noncomputable section

namespace Arithmetic.EffectiveFormImpl.PlainLogHeightNonnegTheory

open Module DynamicalSetting Parshin SearchHeights
open scoped Classical

def rangeEqTop {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (i j u : ℕ) : k :=
  if u % 2 = 0 then aevalEqRange r x u / x (2 * i) else logGtRec 1 (aevalEqRange r x) (u / 2) / logGtRec 1 x j

def ChartRatiosSmallRelation {k : Type} [Field k] (r : ℕ) (x : ℕ → k) (m n N : ℕ) (f : k) : Prop :=
  ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, x (2 * i) * logGtRec 1 x j = 0 ∨
    MonicCondition N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * logGtRec 1 x j ^ n)) (rangeEqTop r x i j)

theorem linearIndependentIff_3 {k : Type} [Field k] {r : ℕ} {x : ℕ → k} {m n N : ℕ} :
    ElimInrCondition_2 r x m n N ↔ ∃ f ≠ (0 : k), ChartRatiosSmallRelation r x m n N f := Iff.rfl

section
variable {k k' : Type} [Field k] [Field k'] (σ : k →+* k') {r : ℕ} {x : ℕ → k} {x' : ℕ → k'}

theorem detIdentity_32 (h : ∀ u < 2 * r, x' u = σ (x u)) (u : ℕ) : aevalEqRange r x' u = σ (aevalEqRange r x u) := by
  unfold aevalEqRange
  split_ifs with hu
  · exact h u hu
  · simp

theorem arithmeticEffectiveFormEq (h : ∀ u < 2 * r, x' u = σ (x u)) {j : ℕ} (hj : j ≤ 2 * r) : logGtRec 1 x' j = σ (logGtRec 1 x j) := by
  cases j with
  | zero => exact (map_one σ).symm
  | succ j => exact h j hj

theorem mapDivDetIdentityEq (h : ∀ u < 2 * r, x' u = σ (x u)) {i j : ℕ} (hi : i < r) (hj : j ≤ 2 * r) :
    rangeEqTop r x' i j = σ ∘ rangeEqTop r x i j := by
  funext u
  simp only [rangeEqTop, Function.comp]
  split_ifs
  · rw [map_div₀, detIdentity_32 σ h, h _ (by omega)]
  · rw [map_div₀, arithmeticEffectiveFormEq σ h hj]
    congr 1
    cases u / 2 with
    | zero => exact (map_one σ).symm
    | succ j => exact detIdentity_32 σ h j

theorem relativeInequalityAtIff_2 (hC : MonoMonicConditionCharZeroProjData) (h : ∀ u < 2 * r, x' u = σ (x u)) {m n N : ℕ} {f : k} :
    ChartRatiosSmallRelation r x' m n N (σ f) ↔ ChartRatiosSmallRelation r x m n N f := by
  refine forall₂_congr fun i hi => forall₂_congr fun j hj => forall₂_congr fun l hl => ?_
  rw [mapDivDetIdentityEq σ h hi hj, arithmeticEffectiveFormEq σ h hj, h (2 * i) (by omega), h (2 * l + 1) (by omega), ← hC.map σ, ← map_mul,
    map_eq_zero]
  simp only [map_div₀, map_mul, map_pow]

end

theorem succIteEqLeftEq {k : Type} [Field k] {r : ℕ} (x : ℕ → k) {j : ℕ} (hj : j ≤ 2 * r) :
    logGtRec 1 (aevalEqRange r x) j = logGtRec 1 x j := by
  cases j with
  | zero => rfl
  | succ j => exact ite_eq_left hj

theorem valueEqZero_382 {k : Type} [Field k] {r : ℕ} (x : ℕ → k) {j : ℕ} (hj : 2 * r < j) :
    logGtRec 1 (aevalEqRange r x) j = 0 := by
  cases j with
  | zero => omega
  | succ j => exact ite_eq_right (by omega)

theorem algebraMapEqZero_2 (hP : PluricanonicalDegree.NumberFieldPlaceCondition) (ι : Type) [Finite ι] (a : ι → AlgebraicClosureCarrier) : ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra E AlgebraicClosureCarrier) (_ : Ext E), ∀ i, subalgebraInProof E (a i) := by
  have := Fintype.ofFinite ι
  obtain ⟨E, _, _, _, -, h⟩ := (hP.plain ℚ).2.1 (Finset.univ.image a)
  obtain ⟨T, -⟩ := hP.ext E
  exact ⟨E, _, inferInstance, _, T, fun i => h _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩

theorem infinitePlaceLeLogHeight (injectiveIdentity : DataImpl.ExtIsNonarchimedeanCondition) {E : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] (T : Ext E)
    {A B C : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ} {a b c p q n e : ℝ} {g : AlgebraicClosureCarrier} (hg : subalgebraInProof E g)
    (hA : T.disjointUnionImpl A = finrank ℚ E * a ∧ DataImpl.submonoidAbsoluteValue T A) (hB : T.disjointUnionImpl B = finrank ℚ E * b ∧ DataImpl.submonoidAbsoluteValue T B)
    (hC : T.disjointUnionImpl C = finrank ℚ E * c ∧ DataImpl.submonoidAbsoluteValue T C)
    (h : ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ, Real.log (v g) + p * A v ≤ q * B v + n * C v + e ∧
      (IsNonarchimedean v → Real.log (v g) + p * A v ≤ q * B v + n * C v)) : p * a ≤ q * b + n * c + e := by
  obtain ⟨sumLeMul, s1, s2, -, s4Impl⟩ := injectiveIdentity E T
  obtain ⟨g1, g2⟩ := s4Impl g hg
  obtain ⟨a1, a2⟩ := s2 A p hA.2
  obtain ⟨b1Impl, b2Impl⟩ := s2 B q hB.2
  obtain ⟨c1, c2⟩ := s2 C n hC.2
  obtain ⟨l1, l2Impl, -⟩ := s1 _ _ g1 a1
  obtain ⟨r1, r2, -⟩ := s1 _ _ b1Impl c1
  have := (s1 _ _ l1 r1).2.2 e (fun v => (h _).1) fun v => (h _).2 (sumLeMul v)
  rw [l2Impl, r2, g2, a2, b2Impl, c2, hA.1, hB.1, hC.1] at this
  have hd : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  exact le_of_mul_le_mul_left (by linarith) hd

theorem heightNonneg {ι : Type} [Finite ι] (a : ι → AlgebraicClosureCarrier) : 0 ≤ heightImpl a :=
  div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

end Arithmetic.EffectiveFormImpl.PlainLogHeightNonnegTheory
