module
public import P.FaltingsHeightBounds.GaussValuationResidues.DifferentiableCountable
public import P.FaltingsHeightBounds.GaussValuationResidues.AsSumConvRhs

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open MvPolynomial Filter Topology

namespace FilterCondition

variable [Algebra AlgebraicClosureCarrier ℂ] {g M : ℕ} {hM : 0 < M} {τ : Matrix (Fin g) (Fin g) ℂ} {E : Type} [Field E]
  [Algebra AlgebraicClosureCarrier E] {x : CharZeroDerivationRankGermData g M → E} {J : Type} {z : J → Fin g → ℂ}

def mvPolynomialInProof_49 (hM : 0 < M) (D : ℕ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier) :
    MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier :=
  mvPolynomialInProof_438 (fun _ => ()) (fun _ : Unit => arithmeticAbelianHeights_5 hM) (fun _ => D) P

theorem aevalIdentity_756 {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (D : ℕ) (P : MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier)
    (hD : P.totalDegree ≤ D) :
    (∀ y : CharZeroDerivationRankGermData g M → K, y (arithmeticAbelianHeights_5 hM) ≠ 0 → aeval y (mvPolynomialInProof_49 hM D P) =
      y (arithmeticAbelianHeights_5 hM) ^ D * aeval (fun c => y c / y (arithmeticAbelianHeights_5 hM)) P) ∧
    (mvPolynomialInProof_49 hM D P).IsHomogeneous D := by
  obtain ⟨h1, -, h3⟩ := asSumConvRhs (CharZeroDerivationRankGermData g M) Unit AlgebraicClosureCarrier K (fun _ => ())
    (fun _ => arithmeticAbelianHeights_5 hM) (fun _ => D) P (fun _ => rfl)
    (fun m hm _ => (totalDegreeBound_20 _ _ hm).trans hD)
  refine ⟨fun y hy => ?_, ?_⟩
  · have := h1 y fun _ => hy
    simp only [Finset.univ_unique, Finset.prod_singleton] at this
    exact this
  · have := h3
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    exact this

theorem mvPolynomialIffPowerSeries (hx : IntermediateFieldAdjoinCondition_16 τ hM x) (hz : MvPolynomialAevalCondition_35 M τ z)
    (h0 : ∀ j, expInProof_2 M τ (z j) (arithmeticAbelianHeights_5 hM) ≠ 0) (j : J)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier) :
    aeval x P = 0 ↔ aeval (expInProof_10 hM τ (z j)) P = 0 := by
  obtain ⟨hE, -⟩ := aevalIdentity_756 (hM := hM) (K := E) _ P le_rfl
  obtain ⟨hC, hhom⟩ := aevalIdentity_756 (hM := hM) (K := ℂ) _ P le_rfl
  have hx1 : aeval x (mvPolynomialInProof_49 hM P.totalDegree P) = aeval x P := by
    rw [hE x (by rw [hx.2.1]; exact one_ne_zero)]
    simp [hx.2.1]
  have hrel := hx.2.2 _ _ hhom
  rw [algebraMapIffAeval, hx1] at hrel
  have hzjImpl := hC (fun c => expInProof_2 M τ (z j) c) (h0 j)
  constructor
  · intro h
    have := hrel.1 h (z j)
    rw [hzjImpl] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (h0 j))
  · intro h
    refine hrel.2 fun w => ?_
    rcases hz (rename (fun c => (j, c)) (mvPolynomialInProof_49 hM P.totalDegree P)) with h' | h'
    · simpa [aeval_rename, Function.comp_def, expInProof_61] using h' fun _ => w
    · exfalso
      apply h'
      simp only [aeval_rename, Function.comp_def, expInProof_61]
      rw [hzjImpl]
      exact mul_eq_zero_of_right _ h

theorem mvPolynomialEqAeval_7 (hx : IntermediateFieldAdjoinCondition_16 τ hM x) (hz : MvPolynomialAevalCondition_35 M τ z)
    (h0 : ∀ j, expInProof_2 M τ (z j) (arithmeticAbelianHeights_5 hM) ≠ 0) (j : J) :
    ∃ ev : E →ₐ[AlgebraicClosureCarrier] ℂ, ∀ P : MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier, ev (aeval x P) = aeval (expInProof_10 hM τ (z j)) P :=
  aevalIdentity_263 x hx.1 _ (mvPolynomialIffPowerSeries hx hz h0 j)

theorem unfoldAevalX (hx : IntermediateFieldAdjoinCondition_16 τ hM x) {w : Fin g → ℂ}
    (hw : expInProof_2 M τ w (arithmeticAbelianHeights_5 hM) ≠ 0) {ev : E →ₐ[AlgebraicClosureCarrier] ℂ}
    (logHeightLeFinrank : ∀ P : MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier, ev (aeval x P) = aeval (expInProof_10 hM τ w) P) : ExpCondition_5 τ x w ev := by
  unfold ExpCondition_5 ArithmeticAbelianHeightsCondition
  refine ⟨expInProof_2 M τ w (arithmeticAbelianHeights_5 hM), funext fun c => ?_⟩
  have := logHeightLeFinrank (X c)
  rw [aeval_X, aeval_X] at this
  show _ = expInProof_2 M τ w (arithmeticAbelianHeights_5 hM) * ev (x c)
  rw [this, expInProof_10]
  field_simp

theorem aevalEqZero_143 (hx : IntermediateFieldAdjoinCondition_16 τ hM x) (hτ : SiegelAlgebraMapCondition τ)
    (hNeInProof : ∀ w, expInProof_2 M τ w ≠ 0) (hdenseImpl : DenseRange (mapsToIdentity τ))
    (hd : ∀ c : CharZeroDerivationRankGermData g M, Differentiable ℂ fun w => expInProof_2 M τ w c)
    [Fintype J] [DecidableEq J] (hz : MvPolynomialAevalCondition_35 M τ z)
    (h0 : ∀ j, expInProof_2 M τ (z j) (arithmeticAbelianHeights_5 hM) ≠ 0) (j : J) {n : ℕ}
    (A : Fin n → MvPolynomial {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} AlgebraicClosureCarrier)
    (P : Fin n → MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier) (hP : LinearIndependent AlgebraicClosureCarrier fun i => aeval x (P i))
    (hsum : ∑ i, aeval (fun p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} => expInProof_10 hM τ (z p.1.1) p.1.2) (A i) *
      aeval (expInProof_10 hM τ (z j)) (P i) = 0) (i : Fin n) :
    aeval (fun p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} => expInProof_10 hM τ (z p.1.1) p.1.2) (A i) = 0 := by
  set c0 := arithmeticAbelianHeights_5 (g := g) hM with hc0
  set D := ∑ k, (P k).totalDegree
  set D' := ∑ k, (A k).totalDegree
  let hOrd : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} → {b : J // b ≠ j} := fun p => ⟨p.1.1, p.2⟩
  let smulVecMul : {b : J // b ≠ j} → {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} := fun b => ⟨(b.1, c0), b.2⟩
  let polynomialMvPolynomial_6 : Fin n → MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier := fun k => mvPolynomialInProof_49 hM D (P k)
  let localizationAwayInProof_14 : Fin n → MvPolynomial {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} AlgebraicClosureCarrier :=
    fun k => mvPolynomialInProof_438 hOrd smulVecMul (fun _ => D') (A k)
  have polynomialInProof_117 : ∀ k, (P k).totalDegree ≤ D := fun k =>
    Finset.single_le_sum (f := fun k => (P k).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hDA : ∀ k, ∀ m ∈ (A k).support, ∀ b, univFilter_21 hOrd b m ≤ D' := fun k m hm b =>
    (totalDegreeBound_20 hOrd b hm).trans
      (Finset.single_le_sum (f := fun k => (A k).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  have hA := fun k => asSumConvRhs _ _ AlgebraicClosureCarrier ℂ hOrd smulVecMul (fun _ => D') (A k) (fun _ => rfl) (hDA k)
  have mvPolynomialCastRingHom_6 : ∀ k, aeval (fun p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} => expInProof_2 M τ (z p.1.1) p.1.2) (localizationAwayInProof_14 k) =
      (∏ b : {b : J // b ≠ j}, expInProof_2 M τ (z b.1) c0 ^ D') *
        aeval (fun p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} => expInProof_10 hM τ (z p.1.1) p.1.2) (A k) :=
    fun k => (hA k).1 _ fun b => h0 b.1
  have hPv : ∀ k (w : Fin g → ℂ), expInProof_2 M τ w c0 ≠ 0 →
      aeval (fun c => expInProof_2 M τ w c) (polynomialMvPolynomial_6 k) = expInProof_2 M τ w c0 ^ D * aeval (expInProof_10 hM τ w) (P k) :=
    fun k w hw => (aevalIdentity_756 (K := ℂ) D (P k) (polynomialInProof_117 k)).1 _ hw
  have hPx : ∀ k, aeval x (polynomialMvPolynomial_6 k) = aeval x (P k) := fun k => by
    rw [(aevalIdentity_756 (K := E) D (P k) (polynomialInProof_117 k)).1 x (by rw [hx.2.1]; exact one_ne_zero)]
    simp [hx.2.1]
  have hIsHomogeneousEqAevalIdentity : ∀ k, (polynomialMvPolynomial_6 k).IsHomogeneous D := fun k => (aevalIdentity_756 (K := ℂ) D (P k) (polynomialInProof_117 k)).2
  let G : MvPolynomial (J × CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier :=
    ∑ k, rename Subtype.val (localizationAwayInProof_14 k) * rename (fun c => (j, c)) (polynomialMvPolynomial_6 k)
  have submoduleInProof_679 : ∀ w : J → Fin g → ℂ, aeval (expInProof_61 M τ w) G = ∑ k,
      aeval (fun p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} => expInProof_2 M τ (w p.1.1) p.1.2) (localizationAwayInProof_14 k) *
        aeval (fun c => expInProof_2 M τ (w j) c) (polynomialMvPolynomial_6 k) := fun w => by
    simp only [G, map_sum, map_mul, aeval_rename]
    rfl
  have hG : ∀ w, aeval (expInProof_61 M τ w) G = 0 := by
    refine (hz G).resolve_right (not_not.2 ?_)
    rw [submoduleInProof_679]
    have : ∀ k, aeval (fun p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} => expInProof_2 M τ (z p.1.1) p.1.2) (localizationAwayInProof_14 k) *
        aeval (fun c => expInProof_2 M τ (z j) c) (polynomialMvPolynomial_6 k) =
        ((∏ b : {b : J // b ≠ j}, expInProof_2 M τ (z b.1) c0 ^ D') * expInProof_2 M τ (z j) c0 ^ D) *
          (aeval (fun p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} => expInProof_10 hM τ (z p.1.1) p.1.2) (A k) *
            aeval (expInProof_10 hM τ (z j)) (P k)) := fun k => by
      rw [mvPolynomialCastRingHom_6 k, hPv k (z j) (h0 j)]
      ring
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, hsum, mul_zero]
  have hdescInProof : ∀ q : {b : J // b ≠ j} → (Fin g ⊕ Fin g → ℚ), ∀ k,
      aeval (fun p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} => expInProof_2 M τ (mapsToIdentity τ (q (hOrd p))) p.1.2) (localizationAwayInProof_14 k) =
        0 := by
    intro q
    have hq := fun b => hτ.2 M (q b) hM
    simp only [ArithmeticAbelianHeightsCondition] at hq
    choose y κ hMatrixIdentity_243 using hq
    have hκ : ∀ b, κ b ≠ 0 := fun b hb => hNeInProof (mapsToIdentity τ (q b)) (by rw [hMatrixIdentity_243 b, hb, zero_smul])
    let α : Fin n → AlgebraicClosureCarrier := fun k => aeval (fun p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} => y (hOrd p) p.1.2) (localizationAwayInProof_14 k)
    have evalEqNatDegree : ∀ k, aeval (fun p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} =>
        expInProof_2 M τ (mapsToIdentity τ (q (hOrd p))) p.1.2) (localizationAwayInProof_14 k) = (∏ b, κ b ^ D') * algebraMap AlgebraicClosureCarrier ℂ (α k) := fun k => by
      have e : (fun p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} => expInProof_2 M τ (mapsToIdentity τ (q (hOrd p))) p.1.2) =
          fun p => κ (hOrd p) * (algebraMap AlgebraicClosureCarrier ℂ ∘ fun p => y (hOrd p) p.1.2) p := by
        funext p
        rw [hMatrixIdentity_243]
        rfl
      rw [e, (hA k).2.1 κ (algebraMap AlgebraicClosureCarrier ℂ ∘ fun p => y (hOrd p) p.1.2), aeval_algebraMap_apply]
    have hRangeEqSumNonneg : ∀ finsuppStrictBound : Fin g → ℂ,
        ∑ k, algebraMap AlgebraicClosureCarrier ℂ (α k) * aeval (fun c => expInProof_2 M τ finsuppStrictBound c) (polynomialMvPolynomial_6 k) = 0 := by
      intro finsuppStrictBound
      let w : J → Fin g → ℂ := fun b' => if h : b' = j then finsuppStrictBound else mapsToIdentity τ (q ⟨b', h⟩)
      have := hG w
      rw [submoduleInProof_679] at this
      have vAddRingChar : (fun p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} => expInProof_2 M τ (w p.1.1) p.1.2) =
          fun p => expInProof_2 M τ (mapsToIdentity τ (q (hOrd p))) p.1.2 := funext fun p => by
        show expInProof_2 M τ (w p.1.1) p.1.2 = expInProof_2 M τ (mapsToIdentity τ (q ⟨p.1.1, p.2⟩)) p.1.2
        rw [show w p.1.1 = mapsToIdentity τ (q ⟨p.1.1, p.2⟩) from dif_neg p.2]
      have e2 : w j = finsuppStrictBound := by simp [w]
      simp only [vAddRingChar, evalEqNatDegree, e2, mul_assoc] at this
      rw [← Finset.mul_sum] at this
      exact (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hκ b))
    let Q : MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier := ∑ k, α k • polynomialMvPolynomial_6 k
    have hQrel : Q ∈ idealMvPolynomial_3 AlgebraicClosureCarrier (algebraMap AlgebraicClosureCarrier ℂ) τ M := (algebraMapIffAeval Q).2 fun finsuppStrictBound => by
      simp only [Q, map_sum, map_smul]
      simp only [Algebra.smul_def]
      exact hRangeEqSumNonneg finsuppStrictBound
    have hHomogeneousComponentIsHomogeneous : Q.IsHomogeneous D :=
      IsHomogeneous.sum _ _ _ fun k _ => by rw [smul_eq_C_mul]; exact (hIsHomogeneousEqAevalIdentity k).C_mul _
    have hQx : aeval x Q = 0 := (hx.2.2 Q D hHomogeneousComponentIsHomogeneous).2 hQrel
    have hα : ∀ k, α k = 0 := by
      refine Fintype.linearIndependent_iff.1 hP α ?_
      simpa [Q, map_sum, map_smul, hPx] using hQx
    intro k
    rw [evalEqNatDegree k, hα k, map_zero, mul_zero]
  have hallImpl : ∀ k (v : {b : J // b ≠ j} → Fin g → ℂ),
      aeval (fun p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} => expInProof_2 M τ (v (hOrd p)) p.1.2) (localizationAwayInProof_14 k) = 0 := by
    intro k
    have hp : ∀ p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j},
        Differentiable ℂ fun v : {b : J // b ≠ j} → Fin g → ℂ => expInProof_2 M τ (v (hOrd p)) p.1.2 := fun p => by
      have h1 : Differentiable ℂ fun v : {b : J // b ≠ j} → Fin g → ℂ => v (hOrd p) := differentiable_apply _
      exact (hd p.1.2).comp h1
    have hcont : Continuous fun v : {b : J // b ≠ j} → Fin g → ℂ =>
        aeval (fun p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} => expInProof_2 M τ (v (hOrd p)) p.1.2) (localizationAwayInProof_14 k) :=
      (differentiableGtAeval (X := {b : J // b ≠ j} → Fin g → ℂ)
        (fun p v => expInProof_2 M τ (v (hOrd p)) p.1.2) hp (localizationAwayInProof_14 k)).continuous
    have hD : DenseRange fun q : {b : J // b ≠ j} → (Fin g ⊕ Fin g → ℚ) => fun b => mapsToIdentity τ (q b) :=
      DenseRange.piMap fun _ => hdenseImpl
    intro v
    exact congrFun (hD.equalizer hcont continuous_const (funext fun q => hdescInProof q k)) v
  have := (hallImpl i fun b => z b.1 :
    aeval (fun p : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} => expInProof_2 M τ (z p.1.1) p.1.2) (localizationAwayInProof_14 i) = 0)
  rw [mvPolynomialCastRingHom_6 i] at this
  exact (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (h0 b.1))

theorem algebraicIndependentGtAlgebraMap (hx : IntermediateFieldAdjoinCondition_16 τ hM x) (hτ : SiegelAlgebraMapCondition τ)
    (hNeInProof : ∀ w, expInProof_2 M τ w ≠ 0) (hdenseImpl : DenseRange (mapsToIdentity τ))
    (hd : ∀ c : CharZeroDerivationRankGermData g M, Differentiable ℂ fun w => expInProof_2 M τ w c)
    [Fintype J] [DecidableEq J] (hz : MvPolynomialAevalCondition_35 M τ z)
    (h0 : ∀ j, expInProof_2 M τ (z j) (arithmeticAbelianHeights_5 hM) ≠ 0) (ev : J → E →ₐ[AlgebraicClosureCarrier] ℂ)
    (logHeightLeFinrank : ∀ j (P : MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier), ev j (aeval x P) = aeval (expInProof_10 hM τ (z j)) P) :
    LinearIndependentAdjoinCondition (E := fun _ : J => E) ev := by
  intro j n a ha
  set Φ : MvPolynomial {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] ℂ :=
    aeval fun p => expInProof_10 hM τ (z p.1.1) p.1.2 with hΦ
  have hK : IntermediateField.adjoin AlgebraicClosureCarrier (⋃ (j' : J) (_ : j' ≠ j), Set.range (ev j')) ≤
      IntermediateField.adjoin AlgebraicClosureCarrier (Set.range Φ) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ hu
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨j', hj', y, rfl⟩ := hu
    obtain ⟨P, Q, rfl⟩ := yEqFinsupp x hx.1 y
    rw [map_div₀, logHeightLeFinrank, logHeightLeFinrank]
    refine div_mem (IntermediateField.subset_adjoin _ _
      ⟨rename (fun c => (⟨(j', c), hj'⟩ : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j})) P, ?_⟩)
      (IntermediateField.subset_adjoin _ _
        ⟨rename (fun c => (⟨(j', c), hj'⟩ : {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j})) Q, ?_⟩) <;>
      rw [hΦ, aeval_rename] <;> rfl
  rw [Fintype.linearIndependent_iff]
  intro cf hcf
  have hrep : ∀ k, ∃ A B, (cf k : ℂ) = Φ A / Φ B ∧ Φ B ≠ 0 := fun k => by
    obtain ⟨A, B, h⟩ := bIdentity_22 Φ (hK (cf k).2)
    by_cases hB : Φ B = 0
    · exact ⟨0, 1, by rw [h, hB, div_zero, map_zero, zero_div], by rw [map_one]; exact one_ne_zero⟩
    · exact ⟨A, B, h, hB⟩
  choose A B hAB hB0 using hrep
  have hMvPolynomial_17 : ∀ k, ∃ P Q : MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier,
      a k = aeval x P / aeval x Q ∧ aeval x Q ≠ 0 := fun k => by
    obtain ⟨P, Q, h⟩ := yEqFinsupp x hx.1 (a k)
    refine ⟨P, Q, h, fun hQ => ha.ne_zero k ?_⟩
    rw [h, hQ, div_zero]
  choose P Q hPQ hAevalGtElim using hMvPolynomial_17
  set d : E := ∏ l, aeval x (Q l) with hSubEqD
  set dBImpl : ℂ := ∏ l, Φ (B l) with denseRangeInProof_8
  have hd0Impl : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hAevalGtElim l
  have hProdNeZeroIffDistinct_5 : dBImpl ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hB0 l
  let P' : Fin n → MvPolynomial (CharZeroDerivationRankGermData g M) AlgebraicClosureCarrier := fun k => P k * ∏ l ∈ Finset.univ.erase k, Q l
  let A' : Fin n → MvPolynomial {p : J × CharZeroDerivationRankGermData g M // p.1 ≠ j} AlgebraicClosureCarrier :=
    fun k => A k * ∏ l ∈ Finset.univ.erase k, B l
  have hP' : ∀ k, aeval x (P' k) = a k * d := fun k => by
    simp only [P', map_mul, map_prod, hPQ k, hSubEqD]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => aeval x (Q l)) (Finset.mem_univ k)]
    field_simp [hAevalGtElim k]
  have hA' : ∀ k, Φ (A' k) = cf k * dBImpl := fun k => by
    simp only [A', map_mul, map_prod, hAB k, denseRangeInProof_8]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => Φ (B l)) (Finset.mem_univ k)]
    field_simp [hB0 k]
  have hlinImpl : LinearIndependent AlgebraicClosureCarrier fun k => aeval x (P' k) := by
    rw [Fintype.linearIndependent_iff] at ha ⊢
    intro c hc
    apply ha c
    simp only [hP', ← smul_mul_assoc, ← Finset.sum_mul] at hc
    exact (mul_eq_zero.1 hc).resolve_right hd0Impl
  have h2 : ∑ k, (cf k : ℂ) * ev j (a k) = 0 := by
    simpa only [Function.comp_apply, IntermediateField.smul_def, smul_eq_mul] using hcf
  have hsum : ∑ k, Φ (A' k) * aeval (expInProof_10 hM τ (z j)) (P' k) = 0 := by
    have h1 : ∀ k, aeval (expInProof_10 hM τ (z j)) (P' k) = ev j (a k) * ev j d := fun k => by
      rw [← logHeightLeFinrank, hP', map_mul]
    simp only [hA', h1]
    calc ∑ k, (cf k : ℂ) * dBImpl * (ev j (a k) * ev j d)
        = (dBImpl * ev j d) * ∑ k, (cf k : ℂ) * ev j (a k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [h2, mul_zero]
  intro k
  have := aevalEqZero_143 hx hτ hNeInProof hdenseImpl hd hz h0 j A' P' hlinImpl hsum k
  rw [← hΦ, hA' k] at this
  exact Subtype.ext ((mul_eq_zero.1 this).resolve_right hProdNeZeroIffDistinct_5)

end FilterCondition

open FilterCondition in
public theorem hEvenHdense : FilterConditionCondition_3 := by
  intro hEqInProof_38 _ g M hM τ hEven hτ E _ _ x hx
  obtain ⟨hNeInProof, -, -, hdenseImpl, -, hdc⟩ := hEqInProof_38 g M hM τ hEven hτ
  refine ⟨countableInProof_5 x hx.1, fun J _ => ?_⟩
  classical
  filter_upwards [residualInProof (J := J) τ fun c => (hdc c).1] with z hz
  have h0 : ∀ j, expInProof_2 M τ (z j) (arithmeticAbelianHeights_5 hM) ≠ 0 := fun j => hz.valueNeZero_186 (hdc _).2 j
  choose ev logHeightLeFinrank using fun j => mvPolynomialEqAeval_7 hx hz h0 j
  exact ⟨ev, fun j => unfoldAevalX hx (h0 j) (logHeightLeFinrank j),
    algebraicIndependentGtAlgebraMap hx hτ hNeInProof hdenseImpl (fun c => (hdc c).1) hz h0 ev logHeightLeFinrank⟩

end Arithmetic.AbelianHeights.Dual
