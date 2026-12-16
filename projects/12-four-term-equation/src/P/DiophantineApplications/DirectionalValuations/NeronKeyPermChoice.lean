import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace neronKeyPerm

theorem valueNonpos_15 {γ : Γ} (h0 : γ ≠ 0) (h1 : γ ≤ 1) : logLeNatAbs γ ≤ 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : x ≤ 1 := WithZero.coe_le_one.mp h1
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have : Multiplicative.toAdd x ≤ 0 := hx
  rcases (Prod.Lex.le_iff).mp this with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem aLeOne {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ ≤ 0) (ho : primrecSucc γ = 0) : γ ≤ 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.coe_le_one.mpr ?_
  show Multiplicative.toAdd x ≤ 0
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho⟩)

theorem primrecSuccPos_5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof p K F D) {g : F} (hg : S.finsuppStrictBound g ≤ 1)
    (hc : ∀ c : K, ¬ S.finsuppStrictBound (g - algebraMap K F c) < 1) : ∃ d, 0 < primrecSucc (S.w d g) := by
  by_contra hNeInProof
  simp only [not_exists, not_lt] at hNeInProof
  have g0Impl : g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have hfin : (Function.support fun d => primrecSucc (S.w d g)).Finite := S.fin g
  have hallImpl : ∀ d, primrecSucc (S.w d g) = 0 := by
    have hs := S.sum g
    rw [finsum_eq_sum _ hfin] at hs
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun d _ => hNeInProof d)).mp hs
    intro d
    by_contra h
    exact h (hz d (by simpa using h))
  have hle : ∀ d, S.w d g ≤ 1 := fun d =>
    aLeOne ((S.w d).ne_zero_iff.mpr g0Impl)
      (by rw [S.size]; exact valueNonpos_15 ((S.finsuppStrictBound).ne_zero_iff.mpr g0Impl) hg) (hallImpl d)
  obtain ⟨c, hc'⟩ := S.regular g hle
  exact hc c hc'

theorem primrecSuccIdentity_167 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (u : Fin 4 → F) (hm : MatrixAlgCondition u S) :
    ∃ i j d, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u ∧ 0 < primrecSucc (S.w d (u j / u i)) := by
  obtain ⟨i, j, hi, hc⟩ := hm
  have lamGt : u i ≠ 0 := by
    intro h
    apply hc 0
    simp [h]
  have hle : S.finsuppStrictBound (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.finsuppStrictBound).ne_zero_iff.mpr lamGt)), hi]
    exact Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ j)
  obtain ⟨d, hd⟩ := primrecSuccPos_5 S hle hc
  exact ⟨i, j, d, hi, hd⟩

def permInProof_7 : Perm (Fin 4) := swap 0 2 * swap 1 3

theorem leAntisymmUnfoldEq_2 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) :
    maxCoordinateValuation w (v ∘ ρ) = maxCoordinateValuation w v := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun k _ => Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ (ρ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun k => w ((v ∘ ρ) k)) (Finset.mem_univ (ρ.symm k))
    simpa using this

theorem nonnegativeIdentity_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) : pairedWronskianRatio D w (v ∘ permInProof_7) = pairedWronskianRatio D w v := by
  unfold pairedWronskianRatio pp
  rw [leAntisymmUnfoldEq_2]
  simp [permInProof_7, swap_apply_of_ne_of_ne, max_comm]

theorem normLePadicAlgCl_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (I : Set (Fin 4)) (hI : I.Nonempty) (i : Fin 3)
    (hz : pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u)
    (h01Impl : swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I)
    (h23 : swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I) :
    ∃ σ : Perm (Fin 4), pairedWronskianRatio D w (u ∘ σ) < maxWronskianRatio D w u ∧
      (I = Set.univ ∨ I = {σ 0, σ 1}) := by
  set τ : Perm (Fin 4) := swap 1 i.succ with hτ
  have valuationInProof_97 : pairedWronskianRatio D w (u ∘ τ) < maxWronskianRatio D w u := hz
  have hallImpl : ∀ k, ∃ m, k = τ m := fun k => ⟨τ.symm k, by simp⟩
  obtain ⟨mvPolynomialInProof, hk0Impl⟩ := hI
  by_cases a : τ 0 ∈ I
  · refine ⟨τ, valuationInProof_97, ?_⟩
    by_cases b : τ 2 ∈ I
    · left
      ext k
      obtain ⟨m, rfl⟩ := hallImpl k
      fin_cases m <;> simp [a, b, h01Impl.mp a, h23.mp b]
    · right
      ext k
      obtain ⟨m, rfl⟩ := hallImpl k
      have b3Impl : τ 3 ∉ I := fun h => b (h23.mpr h)
      fin_cases m <;> simp [a, b, b3Impl, h01Impl.mp a, τ.injective.eq_iff]
  · have a1 : τ 1 ∉ I := fun h => a (h01Impl.mpr h)
    have b : τ 2 ∈ I := by
      obtain ⟨m, rfl⟩ := hallImpl mvPolynomialInProof
      fin_cases m
      · exact absurd hk0Impl a
      · exact absurd hk0Impl a1
      · exact hk0Impl
      · exact h23.mpr hk0Impl
    refine ⟨τ * permInProof_7, ?_, Or.inr ?_⟩
    · have : u ∘ ⇑(τ * permInProof_7) = (u ∘ τ) ∘ permInProof_7 := rfl
      rw [this, nonnegativeIdentity_8]
      exact valuationInProof_97
    · ext k
      obtain ⟨m, rfl⟩ := hallImpl k
      have e0 : (τ * permInProof_7) 0 = τ 2 := by
        show τ (permInProof_7 0) = τ 2
        rw [show permInProof_7 0 = 2 by decide]
      have e1 : (τ * permInProof_7) 1 = τ 3 := by
        show τ (permInProof_7 1) = τ 3
        rw [show permInProof_7 1 = 3 by decide]
      rw [e0, e1]
      fin_cases m <;> simp [a, a1, b, h23.mp b, τ.injective.eq_iff]

def ForAllDataCondition_9 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S _ q => ∀ I, I.Nonempty → IrreducibleAlgebraicNumbersCondition u S q I →
  MatrixAlgCondition u S → (∀ d, maxWronskianRatio D (S.w d) u ≤ maxWronskianRatio D S.finsuppStrictBound u) → NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u

def ForAllDataNonnegativeCondition_2 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S _ q => ∀ I, IrreducibleAlgebraicNumbersCondition u S q I → MatrixAlgCondition u S →
  (∀ d, maxWronskianRatio D (S.w d) u ≤ maxWronskianRatio D S.finsuppStrictBound u) → ∀ i : Fin 3, pairedWronskianRatio D S.finsuppStrictBound (toFunInvFun i u) < maxWronskianRatio D S.finsuppStrictBound u →
  (swap 1 i.succ 0 ∈ I ↔ swap 1 i.succ 1 ∈ I) ∧
    (swap 1 i.succ 2 ∈ I ↔ swap 1 i.succ 3 ∈ I)

theorem neron (h1 : ForAllDataCondition_9) (h2 : ForAllDataNonnegativeCondition_2) : ForAllDataPermCondition := by
  intro K F _ _ _ _ _ D u hs S q0 q hb rEqZero hf I hI hT hM hE
  obtain ⟨i, hi⟩ := h1 K F D u hs S q0 q hb rEqZero hf I hI hT hM hE
  obtain ⟨a, b⟩ := h2 K F D u hs S q0 q hb rEqZero hf I hT hM hE i hi
  exact normLePadicAlgCl_2 D S.finsuppStrictBound u I hI i hi a b

def UltrafilterTendstoTendstoCharZero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : DualNumberInProof 2 K F D) (q0 : F → F) (q : S.Dir → F → F) (I : Set (Fin 4)) :
    Prop :=
  Loc ∧ SubMatrixRelEqCases D u ∧ (∃ t, FieldCharZeroCharZeroQuotData S t) ∧ BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0 ∧ (∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) ∧
    IrreducibleAlgebraicNumbersCondition u S q I ∧ MatrixAlgCondition u S ∧ ∀ d, maxWronskianRatio D (S.w d) u ≤ maxWronskianRatio D S.finsuppStrictBound u

theorem unfoldArithmeticEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ ρ) i j = pp D w v (ρ i) (ρ j) := by
  unfold pp
  rw [leAntisymmUnfoldEq_2]
  rfl

theorem leAntisymmUnfoldEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (ρ : Perm (Fin 4)) : maxWronskianRatio D w (v ∘ ρ) = maxWronskianRatio D w v := by
  unfold maxWronskianRatio
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [unfoldArithmeticEq]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (v ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [unfoldArithmeticEq] using this

theorem subringIdentityIdentity_32 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) {g : F}
    (hg : g ≠ 0) : subringIdentity D g⁻¹ = -subringIdentity D g := by
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem unfoldSubringIdentityEq_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) : pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  by_cases hi : v i = 0
  · simp [hi]
  by_cases hj : v j = 0
  · simp [hj]
  have h : subringIdentity D (v j / v i) = -subringIdentity D (v i / v j) := by
    rw [show v j / v i = (v i / v j)⁻¹ by rw [inv_div]]
    exact subringIdentityIdentity_32 D (div_ne_zero hi hj)
  rw [h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (v j)]

theorem nonnegativeIdentity_27 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) : pairedWronskianRatio D w (v ∘ swap 0 1) = pairedWronskianRatio D w v := by
  unfold pairedWronskianRatio
  rw [unfoldArithmeticEq, unfoldArithmeticEq, show (swap 0 1 : Perm (Fin 4)) 0 = 1 by decide,
    show (swap 0 1 : Perm (Fin 4)) 1 = 0 by decide, show (swap 0 1 : Perm (Fin 4)) 2 = 2 by decide,
    show (swap 0 1 : Perm (Fin 4)) 3 = 3 by decide, unfoldSubringIdentityEq_4 D w v 1 0]

theorem mulEqPrimrecSucc_7 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b ∧ primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add, neg_add]
  exact ⟨trivial, trivial⟩

theorem primrecSuccIdentity_109 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero]
  exact ⟨rfl, rfl⟩

theorem powEqPrimrecSucc_8 {a : Γ} (ha : a ≠ 0) (n : ℕ) :
    logLeNatAbs (a ^ n) = n * logLeNatAbs a ∧ primrecSucc (a ^ n) = n * primrecSucc a := by
  induction n with
  | zero => simpa using primrecSuccIdentity_109
  | succ n ih =>
    rw [pow_succ, (mulEqPrimrecSucc_7 (pow_ne_zero n ha) ha).1,
      (mulEqPrimrecSucc_7 (pow_ne_zero n ha) ha).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem aLtB_7 {a b : Γ} (hb : b ≠ 0) (h : logLeNatAbs a < logLeNatAbs b) : a < b := by
  by_cases ha : a = 0
  · rw [ha]
    exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem valueNeg_10 {γ : Γ} (h0 : γ ≠ 0) (h : γ < 1) (ho : primrecSucc γ = 0) : logLeNatAbs γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : Multiplicative.toAdd x < 0 := WithZero.coe_lt_one.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hx with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    have : (ofLex (Multiplicative.toAdd x)).2 < 0 := h2
    omega

theorem compApplyEquiv {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hs : SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) :
    SubMatrixRelEqCases D (u ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ u]
    exact hs.eq
  ne i := hs.ne (σ i)
  off i j h := hs.off (σ i) (σ j) (σ.injective.ne h)
  atTopAlgebraMap := by
    obtain ⟨i, j, h⟩ := hs.atTopAlgebraMap
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem neZeroIffExists_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} (h : MatrixAlgCondition u S)
    (σ : Perm (Fin 4)) : MatrixAlgCondition (u ∘ σ) S := by
  obtain ⟨i, j, hi, hc⟩ := h
  refine ⟨σ.symm i, σ.symm j, ?_, ?_⟩
  · rw [leAntisymmUnfoldEq_2]
    simpa using hi
  · simpa using hc

theorem prodIdentity_152 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (X : F) :
    isUnitIffEval w v X = w ((∏ i, v i) ^ 2 / v 0) ^ 7 * w X ^ 49 := by
  unfold isUnitIffEval
  rw [mul_div_right_comm, map_mul, map_pow, mul_pow, ← pow_mul]

theorem prodIdentityGcongrLe {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    {X Y : F} (h : w X ≤ w Y) : isUnitIffEval w v X ≤ isUnitIffEval w v Y := by
  rw [prodIdentity_152, prodIdentity_152]
  gcongr

theorem unfoldCompApplyEq_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (a b : Perm (Fin 4)) (h : a 0 = b 0) (X : F) : isUnitIffEval w (u ∘ a) X = isUnitIffEval w (u ∘ b) X := by
  unfold isUnitIffEval
  simp only [Function.comp_apply, Equiv.prod_comp, h]

theorem maxBound_79 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hSubMembership : EquivPermCondition_2) (hNu : HeightOneSpectrumValuationCondition)
    (hs : SubMatrixRelEqCases D u) {w : Valuation F Γ} {δ q : F → F} (hw : w 2 < 1) (ha : IsHomogeneousSubalgebraCondition 2 w δ)
    (hf : BoundMaxOfFnData w δ q) (σ : Perm (Fin 4)) (k : Fin 4) :
    normedFieldEqNorm D w δ q (u ∘ σ) k ≤ max (normedFieldEqNorm D w δ q u (σ k)) (w 2 ^ 49 * dEqAdd D w δ u) ∧
      (w 2 ^ 49 * dEqAdd D w δ u < normedFieldEqNorm D w δ q u (σ k) →
        normedFieldEqNorm D w δ q (u ∘ σ) k = normedFieldEqNorm D w δ q u (σ k)) := by
  obtain ⟨h1a, -⟩ := hNu K F D (u ∘ σ) (compApplyEquiv hs σ) w δ q hw ha hf
  obtain ⟨h2aImpl, -⟩ := hNu K F D u hs w δ q hw ha hf
  have h1 : ∃ c : Perm (Fin 4) × F, c.1 0 = k ∧ GamEquivCondition D w δ q ((u ∘ σ) ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := h1a k
    exact ⟨(τ, E), h0, hE⟩
  have h2 : ∃ c : Perm (Fin 4) × F, c.1 0 = σ k ∧ GamEquivCondition D w δ q (u ∘ c.1) c.2 := by
    obtain ⟨τ, E, h0, hE⟩ := h2aImpl (σ k)
    exact ⟨(τ, E), h0, hE⟩
  unfold normedFieldEqNorm
  rw [dif_pos h1, dif_pos h2]
  obtain ⟨e1, n1⟩ := h1.choose_spec
  obtain ⟨e2, n2Impl⟩ := h2.choose_spec
  generalize h1.choose = a at e1 n1 ⊢
  generalize h2.choose = b at e2 n2Impl ⊢
  obtain ⟨-, hN2⟩ := hNu K F D (u ∘ b.1) (compApplyEquiv hs b.1) w δ q hw ha hf
  have hρ : (b.1⁻¹ * (σ * a.1) : Perm (Fin 4)) 0 = 0 := by
    rw [Perm.mul_apply, Perm.mul_apply, e1, ← e2]
    simp
  have hcomp : (u ∘ b.1) ∘ ⇑(b.1⁻¹ * (σ * a.1)) = (u ∘ σ) ∘ a.1 := by
    funext x
    simp
  have hd := (hN2 b.2 n2Impl).2 _ a.2 hρ (by rw [hcomp]; exact n1)
  rw [(hSubMembership K F D u hs w δ q hw ha hf).2.1 b.1] at hd
  have hp : isUnitIffEval w ((u ∘ σ) ∘ a.1) a.2 = isUnitIffEval w (u ∘ b.1) a.2 :=
    unfoldCompApplyEq_2 w u (σ * a.1) b.1 (by rw [Perm.mul_apply, e1, e2]) a.2
  rw [hp]
  have key : w a.2 = w (b.2 - (b.2 - a.2)) := by rw [sub_sub_cancel]
  constructor
  · rcases le_total (w b.2) (w (b.2 - a.2)) with h | h
    · have : w a.2 ≤ w (b.2 - a.2) := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le h le_rfl)
      exact le_max_of_le_right ((prodIdentityGcongrLe w _ this).trans hd)
    · have : w a.2 ≤ w b.2 := by
        rw [key]
        exact (w.map_sub _ _).trans (max_le le_rfl h)
      exact le_max_of_le_left (prodIdentityGcongrLe w _ this)
  · intro hlt
    have hlt' : w (b.2 - a.2) < w b.2 := by
      by_contra hc
      push_neg at hc
      exact absurd (hd.trans_lt hlt) (not_lt.mpr (prodIdentityGcongrLe w _ hc))
    have hab : w a.2 = w b.2 := by
      rw [key]
      exact w.map_sub_eq_of_lt_left hlt'
    rw [prodIdentity_152, prodIdentity_152, hab]

theorem mapOfNatAlgebraMap_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I) (σ : Perm (Fin 4)) :
    UltrafilterTendstoTendstoCharZero (u ∘ σ) S q0 q (σ ⁻¹' I) := by
  obtain ⟨hL, hs, hb, rEqZero, hf, ⟨depInProof_134, hT⟩, hM, hE⟩ := hS
  have hSubMembership : EquivPermCondition_2 := hL.2.1
  have hAnalyticAtLeMax : ForAllDataValCondition := hL.2.2.1
  have hNu : HeightOneSpectrumValuationCondition := hL.2.2.2.1
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).mpr two_ne_zero
  have hw0 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hValueNonneg_53 : logLeNatAbs (S.finsuppStrictBound 2) < 0 :=
    valueNeg_10 ((S.finsuppStrictBound).ne_zero_iff.mpr h2) hw0 (S.hPrimrecSuccEqZero 2)
  have hSizeIdentity_5 : ∀ d, logLeNatAbs (S.w d 2) < 0 := fun d => by rw [S.size]; exact hValueNonneg_53
  have hWLeD : ∀ d, S.w d 2 < 1 := fun d =>
    aLtB_7 one_ne_zero (by rw [primrecSuccIdentity_109.1]; exact hSizeIdentity_5 d)
  have subgroupZMod_3 : ∀ d, primrecSucc (S.w d 2) = 0 := fun d => by
    have := S.const d 2
    rwa [map_ofNat] at this
  have subInProof_120 := hSubMembership K F D u hs S.finsuppStrictBound S.δ0 q0 hw0 S.subgroupEquivIdentity rEqZero
  have spanBoundPiNormLeIffOfNonneg : ∀ d, _ := fun d => hSubMembership K F D u hs (S.w d) (S.δ d) (q d) (hWLeD d) (S.ap d) (hf d)
  refine ⟨hL, compApplyEquiv hs σ, hb, rEqZero, hf, ⟨?_, ?_⟩, neZeroIffExists_3 hM σ, ?_⟩
  · intro d
    show primrecSucc (dEqAdd D (S.w d) (S.δ d) (u ∘ σ)) = 0
    rw [(spanBoundPiNormLeIffOfNonneg d).2.1 σ]
    exact depInProof_134 d
  · intro k d
    rw [subInProof_120.2.1 σ]
    have hR : dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := subInProof_120.1
    have hInsertNotMem : dEqAdd D (S.w d) (S.δ d) u ≠ 0 := (spanBoundPiNormLeIffOfNonneg d).1
    have h2InProof_3 : S.w d 2 ≠ 0 := (S.w d).ne_zero_iff.mpr h2
    have hm := mulEqPrimrecSucc_7 (pow_ne_zero 49 h2InProof_3) hInsertNotMem
    have hp := powEqPrimrecSucc_8 h2InProof_3 49
    have hla : logLeNatAbs (S.w d 2 ^ 49 * dEqAdd D (S.w d) (S.δ d) u) < logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) := by
      rw [hm.1, hp.1, hAnalyticAtLeMax K F D u hs S q0 q hb rEqZero hf d]
      have := hSizeIdentity_5 d
      push_cast
      linarith
    have haR := aLtB_7 hR hla
    have hPrimrecSuccEqZero_4 : primrecSucc (S.w d 2 ^ 49 * dEqAdd D (S.w d) (S.δ d) u) = 0 := by
      rw [hm.2, hp.2, subgroupZMod_3 d]
      have : primrecSucc (dEqAdd D (S.w d) (S.δ d) u) = 0 := depInProof_134 d
      rw [this]
      ring
    obtain ⟨hle, heq⟩ := maxBound_79 hSubMembership hNu hs (hWLeD d) (S.ap d) (hf d) σ k
    obtain ⟨hI, hnI⟩ := hT (σ k) d
    constructor
    · intro hk
      rw [heq (by rw [hI hk]; exact haR), hI hk]
    · intro hk
      obtain ⟨Y, hY0Impl, hCardEqBy_4, hDetIdentity_4⟩ := hnI hk
      refine ⟨max Y _, ?_, hle.trans (max_le_max hCardEqBy_4 le_rfl), max_lt hDetIdentity_4 haR⟩
      rcases max_choice Y (S.w d 2 ^ 49 * dEqAdd D (S.w d) (S.δ d) u) with h | h <;> rw [h]
      · exact hY0Impl
      · exact hPrimrecSuccEqZero_4
  · intro d
    rw [leAntisymmUnfoldEq_3, leAntisymmUnfoldEq_3]
    exact hE d

theorem primrecSuccEqZero_40 : primrecSucc (0 : Γ) = 0 := by
  simp [primrecSucc]

theorem primrecSuccEqZero_70 : primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem primrecSuccEqZero_101 {a b : Γ} (ha : primrecSucc a = 0) (hb : primrecSucc b = 0) : primrecSucc (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [primrecSucc]
  rcases eq_or_ne b 0 with rfl | hb0Impl
  · simp [primrecSucc]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb0Impl
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add] at ha hb ⊢
  linarith

theorem primrecSuccEqZero_136 {a : Γ} (ha : primrecSucc a = 0) : primrecSucc a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [primrecSucc]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  rw [← WithZero.coe_inv]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg] at ha ⊢
  linarith

theorem primrecSuccEqZero_24 {a b : Γ} (ha : primrecSucc a = 0) (hb : primrecSucc b = 0) : primrecSucc (a / b) = 0 := by
  rw [div_eq_mul_inv]
  exact primrecSuccEqZero_101 ha (primrecSuccEqZero_136 hb)

theorem primrecSuccEqZero_55 {a : Γ} (ha : primrecSucc a = 0) (n : ℕ) : primrecSucc (a ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact primrecSuccEqZero_70
  | succ n ih => rw [pow_succ]; exact primrecSuccEqZero_101 ih ha

theorem primrecSuccEqZero_131 {a b : Γ} (ha : primrecSucc a = 0) (hb : primrecSucc b = 0) : primrecSucc (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem primrecSuccEqZero_161 {a b : Γ} (ha : primrecSucc a = 0) (hb : primrecSucc b = 0) : primrecSucc (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem primrecSuccEqZero_140 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, primrecSucc (f i) = 0) :
    primrecSucc (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sup_empty]; exact primrecSuccEqZero_40
  | cons a s _ ih =>
    rw [Finset.sup_cons]
    rcases le_total (f a) (s.sup f) with h | h
    · rw [sup_of_le_right h]; exact ih
    · rw [sup_of_le_left h]; exact hf a

theorem primrecSuccEqZero_110 {F : Type} [Field F] {w : Valuation F Γ} (h0 : ∀ g, primrecSucc (w g) = 0)
    (v : Fin 4 → F) : primrecSucc (maxCoordinateValuation w v) = 0 :=
  primrecSuccEqZero_140 _ _ fun i => h0 (v i)

theorem primrecSuccEqZero_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, primrecSucc (w g) = 0) (v : Fin 4 → F) (i j : Fin 4) :
    primrecSucc (pp D w v i j) = 0 := by
  unfold pp
  exact primrecSuccEqZero_24 (h0 _) (primrecSuccEqZero_55 (primrecSuccEqZero_110 h0 v) 2)

theorem primrecSuccEqZero_43 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, primrecSucc (w g) = 0) (v : Fin 4 → F) : primrecSucc (maxWronskianRatio D w v) = 0 := by
  unfold maxWronskianRatio
  exact primrecSuccEqZero_140 _ _ fun c => primrecSuccEqZero_14 D h0 v c.1 c.2

theorem primrecSuccEqZero_94 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (h0 : ∀ g, primrecSucc (w g) = 0) (v : Fin 4 → F) : primrecSucc (pairedWronskianRatio D w v) = 0 := by
  unfold pairedWronskianRatio
  exact primrecSuccEqZero_131 (primrecSuccEqZero_14 D h0 v 0 1) (primrecSuccEqZero_14 D h0 v 2 3)

theorem primrecSuccEqZero_65 {F : Type} [Field F] {w : Valuation F Γ} (h0 : ∀ g, primrecSucc (w g) = 0)
    (v : Fin 4 → F) : primrecSucc (smallerPairValuationRatio w v) = 0 := by
  unfold smallerPairValuationRatio
  exact primrecSuccEqZero_24 (primrecSuccEqZero_161 (primrecSuccEqZero_131 (h0 _) (h0 _))
    (primrecSuccEqZero_131 (h0 _) (h0 _))) (primrecSuccEqZero_110 h0 v)

theorem primrecSuccEqZero_167 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, primrecSucc (w g) = 0) (v : Fin 4 → F) :
    primrecSucc (matrixIdentityEqToP D w δ v) = 0 := by
  unfold matrixIdentityEqToP
  exact primrecSuccEqZero_24 (h0 _) (primrecSuccEqZero_55 (primrecSuccEqZero_110 h0 v) 4)

theorem primrecSuccEqZero_57 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, primrecSucc (w g) = 0) (v : Fin 4 → F) :
    primrecSucc (Arithmetic.LevelSeven.maxNonnegative D w δ v) = 0 := by
  unfold Arithmetic.LevelSeven.maxNonnegative
  split_ifs
  · exact primrecSuccEqZero_101 (h0 _) (primrecSuccEqZero_55 (primrecSuccEqZero_110 h0 v) 3)
  · exact primrecSuccEqZero_167 D δ h0 v
  · exact primrecSuccEqZero_167 D δ h0 _

theorem primrecSuccEqZero_97 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, primrecSucc (w g) = 0)
    (v : Fin 4 → F) : primrecSucc (Arithmetic.LevelSeven.maxNonnegative_2 D w δ v) = 0 := by
  have e := primrecSuccEqZero_43 D h0 v
  have n := primrecSuccEqZero_94 D h0 v
  have s := primrecSuccEqZero_65 h0 v
  have j := primrecSuccEqZero_57 D δ h0 v
  have a := primrecSuccEqZero_110 h0 v
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  refine primrecSuccEqZero_131 (primrecSuccEqZero_131 ?_ ?_) (primrecSuccEqZero_131 ?_ ?_)
  · exact primrecSuccEqZero_55 (primrecSuccEqZero_101 e n) 7
  · exact primrecSuccEqZero_55 (primrecSuccEqZero_24 (primrecSuccEqZero_101
      (primrecSuccEqZero_55 (primrecSuccEqZero_24 (h0 _) a) 7) (primrecSuccEqZero_55 e 2))
      (primrecSuccEqZero_55 s 5)) 7
  · exact primrecSuccEqZero_101 (primrecSuccEqZero_55 (primrecSuccEqZero_101 s e) 6)
      (primrecSuccEqZero_55 j 8)
  · exact primrecSuccEqZero_55 j 14

theorem primrecSuccEqZero_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} (δ : F → F) (h0 : ∀ g, primrecSucc (w g) = 0)
    (v : Fin 4 → F) : primrecSucc (Arithmetic.LevelSeven.dEqAdd D w δ v) = 0 := by
  unfold Arithmetic.LevelSeven.dEqAdd
  split_ifs
  · exact primrecSuccEqZero_97 D δ h0 _
  · exact primrecSuccEqZero_55 (primrecSuccEqZero_131 (primrecSuccEqZero_43 D h0 v)
      (primrecSuccEqZero_140 _ _ fun k => primrecSuccEqZero_167 D δ h0 _)) 14

theorem leZeroIffWithZeroLe {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  have hb : b ≠ 0 := fun e => ha (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem aLtB_17 {a b : Γ} (hb : b ≠ 0) (h : logLeNatAbs a < logLeNatAbs b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr (not_le.mp fun hyx => ?_)
  have hyx' : Multiplicative.toAdd y ≤ Multiplicative.toAdd x := hyx
  rcases (Prod.Lex.le_iff).mp hyx' with h' | ⟨h', _⟩
  · exact absurd h (not_lt.mpr h'.le)
  · exact absurd h (not_lt.mpr h'.le)

theorem aEqB_93 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : logLeNatAbs a = logLeNatAbs b)
    (ho : primrecSucc a = primrecSucc b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  have hxy : x = y :=
    Multiplicative.toAdd.injective (ofLex.injective (Prod.ext hl ho))
  rw [hxy]

theorem oneStrictBound_53 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero]
    exact zero_lt_one
  have h0 : S.finsuppStrictBound 2 ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr h2
  have hs : S.finsuppStrictBound 2 < 1 := S.small
  have normLeDeriv : (1 : Γ) ≠ 0 := one_ne_zero
  have hl : logLeNatAbs (S.finsuppStrictBound 2) < logLeNatAbs 1 := by
    rcases (leZeroIffWithZeroLe h0 hs.le).lt_or_eq with h | h
    · exact h
    · exact absurd (aEqB_93 h0 normLeDeriv h (by rw [S.hPrimrecSuccEqZero, primrecSuccEqZero_70])) hs.ne
  apply aLtB_17 normLeDeriv
  rw [S.size]
  exact hl

theorem keyMapDivLe {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) {X X' : F}
    (h : w X ≤ w X') : isUnitIffEval w v X ≤ isUnitIffEval w v X' := by
  have key : ∀ E : F, isUnitIffEval w v E = (w (∏ i, v i) ^ 2 * w E ^ 7 / w (v 0)) ^ 7 := by
    intro E
    rw [isUnitIffEval, map_div₀, map_mul, map_pow, map_pow]
  rw [key, key, div_eq_mul_inv, div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _) 7


theorem neZeroIffExistsNotMem {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I) (σ : Perm (Fin 4)) (E : F)
    (hE : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E) :
    (σ 0 ∈ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E = dEqAdd D S.finsuppStrictBound S.δ0 u) ∧
      (σ 0 ∉ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E < dEqAdd D S.finsuppStrictBound S.δ0 u) := by
  have hValueNonneg_75 := mapOfNatAlgebraMap_2 hS σ
  obtain ⟨hL, hs, hB, hF0, hF, ⟨-, hT⟩, hM, -⟩ := hS
  obtain ⟨-, liftCondition_216, -, hNeZeroIffExists_12, hNeZeroIffExists_13, -⟩ := hL
  have hSBound_9 : SubMatrixRelEqCases D (u ∘ σ) := hValueNonneg_75.2.1
  obtain ⟨-, -, d, -, -⟩ := primrecSuccIdentity_167 S u hM
  have hnl := hNeZeroIffExists_12 K F D u hs (S.w d) (S.δ d) (q d) (oneStrictBound_53 S d) (S.ap d) (hF d)
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
      GamEquivCondition D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
    obtain ⟨τ, E', h0, h1⟩ := hnl.1 (σ 0)
    exact ⟨(τ, E'), h0, h1⟩
  have hValuationLeOne : normedFieldEqNorm D (S.w d) (S.δ d) (q d) u (σ 0) =
      isUnitIffEval (S.w d) (u ∘ hex.choose.1) hex.choose.2 := by
    unfold normedFieldEqNorm
    exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨hc0, hEImpl⟩ := hex.choose_spec
  set c := hex.choose.1 with hc
  set E' := hex.choose.2 with matrixDep_18
  have kInProof : (σ⁻¹ * c) 0 = 0 := by
    simp [Perm.mul_apply, hc0]
  have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c) = u ∘ c := by
    funext x
    simp
  have hFactorialBound := hNeZeroIffExists_13 K F D (u ∘ σ) hSBound_9 S q0 q hB hF0 hF d (σ⁻¹ * c) E E' kInProof hE
    (by rw [hcomp]; exact hEImpl)
  have hsy := liftCondition_216 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hF0
  rw [hsy.2.1 σ] at hFactorialBound
  have hR0Impl : dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := hsy.1
  have hPrimrecSuccIdentity_23 : primrecSucc (dEqAdd D S.finsuppStrictBound S.δ0 u) = 0 := primrecSuccEqZero_7 D S.δ0 S.hPrimrecSuccEqZero u
  have finsuppSingle_53 : S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u < dEqAdd D S.finsuppStrictBound S.δ0 u :=
    mul_lt_of_lt_one_left (zero_lt_iff.mpr hR0Impl) (pow_lt_one₀ zero_le S.small (by norm_num))
  have hLtOfLeOfLtIdentity_6 := lt_of_le_of_lt hFactorialBound finsuppSingle_53
  set y := (∏ i, (u ∘ σ) i) ^ 2 * E' ^ 7 / (u ∘ σ) 0 with hy
  have e1 : (∏ i, (u ∘ c) i) ^ 2 * E' ^ 7 / (u ∘ c) 0 = y := by
    rw [hy, Function.comp_apply, Function.comp_apply, hc0]
    congr 3
    exact (Equiv.prod_comp c u).trans (Equiv.prod_comp σ u).symm
  have distInProof_13 : normedFieldEqNorm D (S.w d) (S.δ d) (q d) u (σ 0) = S.w d (y ^ 7) := by
    rw [hValuationLeOne, isUnitIffEval, e1, map_pow]
  have hy0 : isUnitIffEval S.finsuppStrictBound (u ∘ σ) E' = S.finsuppStrictBound (y ^ 7) := by
    rw [isUnitIffEval, map_pow]
  have heightLeFinrank : logLeNatAbs (S.finsuppStrictBound (y ^ 7)) = logLeNatAbs (S.w d (y ^ 7)) := (S.size d _).symm
  have subgroupZMod_3 : primrecSucc (S.finsuppStrictBound (y ^ 7)) = 0 := S.hPrimrecSuccEqZero _
  have hmax : isUnitIffEval S.finsuppStrictBound (u ∘ σ) E ≤ max (isUnitIffEval S.finsuppStrictBound (u ∘ σ) E') (isUnitIffEval S.finsuppStrictBound (u ∘ σ) (E - E')) := by
    have h : S.finsuppStrictBound E ≤ max (S.finsuppStrictBound E') (S.finsuppStrictBound (E - E')) := by
      calc S.finsuppStrictBound E = S.finsuppStrictBound (E' + (E - E')) := by rw [add_sub_cancel]
        _ ≤ _ := S.finsuppStrictBound.map_add _ _
    rcases le_max_iff.mp h with h | h
    · exact le_max_of_le_left (keyMapDivLe _ _ h)
    · exact le_max_of_le_right (keyMapDivLe _ _ h)
  constructor
  · intro hk
    have hvImpl : S.w d (y ^ 7) = dEqAdd D S.finsuppStrictBound S.δ0 u := by
      rw [← distInProof_13]
      exact (hT (σ 0) d).1 hk
    have hNeInProof : S.finsuppStrictBound (y ^ 7) ≠ 0 := by
      have h1 : S.w d (y ^ 7) ≠ 0 := by rw [hvImpl]; exact hR0Impl
      exact (S.finsuppStrictBound).ne_zero_iff.mpr ((S.w d).ne_zero_iff.mp h1)
    have heq : isUnitIffEval S.finsuppStrictBound (u ∘ σ) E' = dEqAdd D S.finsuppStrictBound S.δ0 u := by
      rw [hy0]
      exact aEqB_93 hNeInProof hR0Impl (by rw [heightLeFinrank, hvImpl]) (by rw [subgroupZMod_3, hPrimrecSuccIdentity_23])
    have hExpEqCeilLtAddOne : S.finsuppStrictBound (E - E') < S.finsuppStrictBound E' := by
      by_contra hgeImpl
      have h2 := keyMapDivLe S.finsuppStrictBound (u ∘ σ) (not_lt.mp hgeImpl)
      rw [heq] at h2
      exact absurd hLtOfLeOfLtIdentity_6 (not_lt.mpr h2)
    have hwE : S.finsuppStrictBound E = S.finsuppStrictBound E' := S.finsuppStrictBound.map_eq_of_sub_lt hExpEqCeilLtAddOne
    rw [← heq]
    exact le_antisymm (keyMapDivLe _ _ hwE.le) (keyMapDivLe _ _ hwE.ge)
  · intro hk
    obtain ⟨Y, hY0Impl, hSmulMemIdentity, hIndepIdentity⟩ := (hT (σ 0) d).2 hk
    rw [distInProof_13] at hSmulMemIdentity
    have h1 : isUnitIffEval S.finsuppStrictBound (u ∘ σ) E' < dEqAdd D S.finsuppStrictBound S.δ0 u := by
      rw [hy0]
      by_cases hz : S.w d (y ^ 7) = 0
      · have h7 : y ^ 7 = 0 := (S.w d).zero_iff.mp hz
        rw [h7, map_zero]
        exact zero_lt_iff.mpr hR0Impl
      · have hYne : Y ≠ 0 := fun h => hz (le_antisymm (h ▸ hSmulMemIdentity) zero_le)
        have hLLeY : logLeNatAbs Y < logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u) := by
          rcases (leZeroIffWithZeroLe hYne hIndepIdentity.le).lt_or_eq with h | h
          · exact h
          · exact absurd (aEqB_93 hYne hR0Impl h (by rw [hY0Impl, hPrimrecSuccIdentity_23])) hIndepIdentity.ne
        apply aLtB_17 hR0Impl
        rw [heightLeFinrank]
        exact lt_of_le_of_lt (leZeroIffWithZeroLe hz hSmulMemIdentity) hLLeY
    exact lt_of_le_of_lt hmax (max_lt h1 hLtOfLeOfLtIdentity_6)


theorem ltOfLeOfNeLeSupLt {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I) :
    ∀ i j, i ≠ j → S.finsuppStrictBound (u i) < maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u := by
  intro a b hab ha
  obtain ⟨-, hs, -, -, -, -, ⟨i, j, hi, hc⟩, -⟩ := hS
  by_contra hb0Impl
  have hb : S.finsuppStrictBound (u b) < maxCoordinateValuation S.finsuppStrictBound u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ b)) hb0Impl
  have lamGt : u i ≠ 0 := hs.ne i
  have hpos : 0 < S.finsuppStrictBound (u i) := zero_lt_iff.mpr ((S.finsuppStrictBound).ne_zero_iff.mpr lamGt)
  have small : ∀ x : F, S.finsuppStrictBound x < maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (x / u i) < 1 := fun x hx => by
    rw [map_div₀, div_lt_one₀ hpos, hi]
    exact hx
  have hia : i ≠ a := fun h => ha.ne (h ▸ hi)
  have hib : i ≠ b := fun h => hb.ne (h ▸ hi)
  by_cases hji : j = i
  · apply hc 1
    rw [hji, div_self lamGt, map_one, sub_self, map_zero]
    exact zero_lt_one
  by_cases hjaImpl : j = a
  · apply hc 0
    rw [map_zero, sub_zero, hjaImpl]
    exact small _ ha
  by_cases hjb : j = b
  · apply hc 0
    rw [map_zero, sub_zero, hjb]
    exact small _ hb
  have hu : ∀ a b i j : Fin 4, a ≠ b → i ≠ a → i ≠ b → j ≠ i → j ≠ a → j ≠ b →
      (Finset.univ : Finset (Fin 4)) = {j, i, a, b} := by decide
  have hsum := hs.eq
  rw [hu a b i j hab hia hib hji hjaImpl hjb, Finset.sum_insert (by simp [hji, hjaImpl, hjb]),
    Finset.sum_insert (by simp [hia, hib]), Finset.sum_pair hab] at hsum
  apply hc (-1)
  have e : u j / u i - algebraMap K F (-1) = -(u a + u b) / u i := by
    rw [map_neg, map_one, sub_neg_eq_add, eq_div_iff lamGt, add_mul, div_mul_cancel₀ _ lamGt]
    linear_combination hsum
  rw [e]
  apply small
  rw [Valuation.map_neg]
  exact (S.finsuppStrictBound).map_add_lt ha hb

theorem powBoundInProof_1373 {N a b c x y : Γ} (hN : 0 < N) (hb : b ≤ N) (hc : c ≤ N)
    (h : N * x ≤ b * y) : a * c * x ^ 7 ≤ a * b * y ^ 7 := by
  have hxy : x ≤ y := by
    have h2 : N * x ≤ N * y := h.trans (by gcongr)
    exact le_of_mul_le_mul_left h2 hN
  calc a * c * x ^ 7 = a * (c * x) * x ^ 6 := by rw [pow_succ' x 6]; ac_rfl
    _ ≤ a * (N * x) * y ^ 6 := by gcongr
    _ ≤ a * (b * y) * y ^ 6 := by gcongr
    _ = a * b * y ^ 7 := by rw [pow_succ' y 6]; ac_rfl

theorem powLeMax_62 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ}
    {a a' c c' x x' y y' : F} (hN : 0 < N) (ha : w a ≤ N) (ha' : w a' ≤ N) (hc : w c ≤ N)
    (hc' : w c' ≤ N) (h0 : a + a' + c + c' = 0) (h1 : a * x + a' * x' + c * y + c' * y' = 0)
    (hs : w (a + a') = N) :
    w (a * c * (x - y) ^ 7) ≤ max (w (a * a' * (x - x') ^ 7)) (w (c * c' * (y - y') ^ 7)) := by
  have e : (a + a') * (x - y) = a' * (x - x') + c' * (y - y') := by
    linear_combination h1 - y * h0
  have h2 : N * w (x - y) ≤ max (w a' * w (x - x')) (w c' * w (y - y')) := by
    rw [← hs, ← map_mul, e, ← map_mul, ← map_mul]
    exact w.map_add _ _
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp h2 with h | h
  · exact le_max_of_le_left (powBoundInProof_1373 hN ha' hc h)
  · rw [mul_comm (w a) (w c)]
    exact le_max_of_le_right (powBoundInProof_1373 hN hc' ha h)

theorem powIdentity_766 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : SubMatrixRelEqCases D u) (i j : Fin 4) :
    pp D w u i j = w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) / maxCoordinateValuation w u ^ 2 := by
  have hi := hs.ne i
  have hj := hs.ne j
  have e : subringIdentity D (u i / u j) = D (u i) / u i - D (u j) / u j := by
    unfold subringIdentity
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold pp
  rw [e]

theorem nonnegativeBound_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : SubMatrixRelEqCases D u) (h : w (u 0 + u 1) = maxCoordinateValuation w u) :
    maxWronskianRatio D w u ≤ pairedWronskianRatio D w u := by
  have hle : ∀ i, w (u i) ≤ maxCoordinateValuation w u := fun i =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
  have hN : 0 < maxCoordinateValuation w u :=
    (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))).trans_le (hle 0)
  have h0 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hl : ∀ i, u i * (D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hs.ne i)
  have h1 : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h0, map_zero]
  have detEqUniv : ∀ a a' c c' : Fin 4, u a + u a' + u c + u c' = 0 →
      D (u a) + D (u a') + D (u c) + D (u c') = 0 → w (u a + u a') = maxCoordinateValuation w u →
      pp D w u a c ≤ max (pp D w u a a') (pp D w u c c') := by
    intro a a' c c' e0 e1 e2
    have k := powLeMax_62 w (x := D (u a) / u a) (x' := D (u a') / u a')
      (y := D (u c) / u c) (y' := D (u c') / u c') hN (hle a) (hle a') (hle c) (hle c') e0
      (by rw [hl, hl, hl, hl]; exact e1) e2
    rw [powIdentity_766 D u w hs, powIdentity_766 D u w hs, powIdentity_766 D u w hs]
    rcases le_max_iff.mp k with k | k
    · exact le_max_of_le_left (div_le_div_of_nonneg_right k zero_le)
    · exact le_max_of_le_right (div_le_div_of_nonneg_right k zero_le)
  have h' : w (u 1 + u 0) = maxCoordinateValuation w u := by rwa [add_comm]
  have invPosCastPosLt : pp D w u 0 1 ≤ pairedWronskianRatio D w u := le_max_left _ _
  have hNonnegativeEqLeMaxRight : pp D w u 2 3 ≤ pairedWronskianRatio D w u := le_max_right _ _
  have hLowerIdentity : pp D w u 1 0 ≤ pairedWronskianRatio D w u := unfoldSubringIdentityEq_4 D w u 0 1 ▸ invPosCastPosLt
  have hPowEqPowSucc_3 : pp D w u 3 2 ≤ pairedWronskianRatio D w u := unfoldSubringIdentityEq_4 D w u 2 3 ▸ hNonnegativeEqLeMaxRight
  have hNonnegativeEqKey_2 : pp D w u 0 2 ≤ pairedWronskianRatio D w u := (detEqUniv 0 1 2 3 h0 h1 h).trans (max_le invPosCastPosLt hNonnegativeEqLeMaxRight)
  have addIdentity_62 : pp D w u 0 3 ≤ pairedWronskianRatio D w u :=
    (detEqUniv 0 1 3 2 (by linear_combination h0) (by linear_combination h1) h).trans
      (max_le invPosCastPosLt hPowEqPowSucc_3)
  have nonnegativeIdentity_3 : pp D w u 1 2 ≤ pairedWronskianRatio D w u :=
    (detEqUniv 1 0 2 3 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le hLowerIdentity hNonnegativeEqLeMaxRight)
  have hNonnegativeEqKey : pp D w u 1 3 ≤ pairedWronskianRatio D w u :=
    (detEqUniv 1 0 3 2 (by linear_combination h0) (by linear_combination h1) h').trans
      (max_le hLowerIdentity hPowEqPowSucc_3)
  have hNonnegativeIdentity_5 : pp D w u 2 0 ≤ pairedWronskianRatio D w u := unfoldSubringIdentityEq_4 D w u 0 2 ▸ hNonnegativeEqKey_2
  have hNonnegativeEqAddIdentity : pp D w u 3 0 ≤ pairedWronskianRatio D w u := unfoldSubringIdentityEq_4 D w u 0 3 ▸ addIdentity_62
  have hNonnegativeEqNonnegativeIdentity : pp D w u 2 1 ≤ pairedWronskianRatio D w u := unfoldSubringIdentityEq_4 D w u 1 2 ▸ nonnegativeIdentity_3
  have hNonnegativeIdentity : pp D w u 3 1 ≤ pairedWronskianRatio D w u := unfoldSubringIdentityEq_4 D w u 1 3 ▸ hNonnegativeEqKey
  have pd : ∀ i, pp D w u i i ≤ pairedWronskianRatio D w u := fun i => by
    rw [powIdentity_766 D u w hs]
    simp
  unfold maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  exacts [pd 0, invPosCastPosLt, hNonnegativeEqKey_2, addIdentity_62, hLowerIdentity, pd 1, nonnegativeIdentity_3, hNonnegativeEqKey, hNonnegativeIdentity_5, hNonnegativeEqNonnegativeIdentity, pd 2, hNonnegativeEqLeMaxRight, hNonnegativeEqAddIdentity, hNonnegativeIdentity, hPowEqPowSucc_3, pd 3]

theorem ltOfLeOfNeLeSupEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : SubMatrixRelEqCases D u) (hz : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (h1 : ∀ i j, i ≠ j → w (u i) < maxCoordinateValuation w u → w (u j) = maxCoordinateValuation w u) : ∀ i, w (u i) = maxCoordinateValuation w u := by
  intro i
  by_contra hi0Impl
  have hi : w (u i) < maxCoordinateValuation w u :=
    lt_of_le_of_ne (Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)) hi0Impl
  refine hz.not_ge (nonnegativeBound_15 D u w hs ?_)
  have h0 : u 0 + u 1 = -(u 2 + u 3) := by
    have := hs.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have key : ∀ a b : Fin 4, a ≠ b → w (u a) < maxCoordinateValuation w u → w (u a + u b) = maxCoordinateValuation w u := by
    intro a b hab ha
    have hb := h1 a b hab ha
    rw [← hb] at ha ⊢
    exact w.map_add_eq_of_lt_right ha
  fin_cases i
  · exact key 0 1 (by decide) hi
  · rw [add_comm]
    exact key 1 0 (by decide) hi
  · rw [h0, Valuation.map_neg]
    exact key 2 3 (by decide) hi
  · rw [h0, Valuation.map_neg, add_comm]
    exact key 3 2 (by decide) hi

theorem subringIdentityIdentity_179 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : subringIdentity D (g / h) = subringIdentity D g - subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem zeroLtIffNeZeroIff {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hs : SubMatrixRelEqCases D u) (hz : pairedWronskianRatio D w u < maxWronskianRatio D w u)
    (hu : ∀ i, w (u i) = maxCoordinateValuation w u) : CondSuccCondition D w u := by
  have hN : 0 < maxCoordinateValuation w u := by
    rw [← hu 0]
    exact zero_lt_iff.mpr (w.ne_zero_iff.mpr (hs.ne 0))
  have hpp : ∀ i j, pp D w u i j = w (subringIdentity D (u i) - subringIdentity D (u j)) ^ 7 := fun i j => by
    unfold pp
    rw [subringIdentityIdentity_179 D (hs.ne i) (hs.ne j), map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  suffices h : w (u 0 + u 1) < maxCoordinateValuation w u from ⟨hz, by rwa [hu 1], by rwa [hu 3]⟩
  by_contra hgeImpl
  rw [not_lt] at hgeImpl
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hL : ∀ i, u i * subringIdentity D (u i) = D (u i) := fun i => by
    unfold subringIdentity
    exact mul_div_cancel₀ _ (hs.ne i)
  have key : (u 0 + u 1) * (subringIdentity D (u 1) - subringIdentity D (u 3)) =
      -(u 0 * (subringIdentity D (u 0) - subringIdentity D (u 1)) + u 2 * (subringIdentity D (u 2) - subringIdentity D (u 3))) := by
    linear_combination hD - subringIdentity D (u 3) * hsum + hL 0 + hL 1 + hL 2 + hL 3
  obtain ⟨M, hM⟩ : ∃ M, M = max (w (subringIdentity D (u 0) - subringIdentity D (u 1))) (w (subringIdentity D (u 2) - subringIdentity D (u 3))) :=
    ⟨_, rfl⟩
  have h01Impl : w (subringIdentity D (u 0) - subringIdentity D (u 1)) ≤ M := hM ▸ le_max_left _ _
  have h23 : w (subringIdentity D (u 2) - subringIdentity D (u 3)) ≤ M := hM ▸ le_max_right _ _
  have h13 : w (subringIdentity D (u 1) - subringIdentity D (u 3)) ≤ M := by
    have h1 : w ((u 0 + u 1) * (subringIdentity D (u 1) - subringIdentity D (u 3))) ≤ maxCoordinateValuation w u * M := by
      rw [key, Valuation.map_neg]
      refine w.map_add_le ?_ ?_
      · rw [map_mul, hu 0]
        exact mul_le_mul_of_nonneg_left h01Impl hN.le
      · rw [map_mul, hu 2]
        exact mul_le_mul_of_nonneg_left h23 hN.le
    rw [map_mul] at h1
    exact le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right hgeImpl zero_le).trans h1) hN
  have h3 : ∀ i, w (subringIdentity D (u i) - subringIdentity D (u 3)) ≤ M := fun i => by
    fin_cases i
    · have e : subringIdentity D (u 0) - subringIdentity D (u 3) =
          (subringIdentity D (u 0) - subringIdentity D (u 1)) + (subringIdentity D (u 1) - subringIdentity D (u 3)) := by ring
      show w (subringIdentity D (u 0) - subringIdentity D (u 3)) ≤ M
      rw [e]
      exact w.map_add_le h01Impl h13
    · exact h13
    · exact h23
    · show w (subringIdentity D (u 3) - subringIdentity D (u 3)) ≤ M
      rw [sub_self, map_zero]
      exact zero_le
  have hallImpl : ∀ i j, w (subringIdentity D (u i) - subringIdentity D (u j)) ≤ M := fun i j => by
    have e : subringIdentity D (u i) - subringIdentity D (u j) =
        (subringIdentity D (u i) - subringIdentity D (u 3)) - (subringIdentity D (u j) - subringIdentity D (u 3)) := by ring
    rw [e]
    exact w.map_sub_le (h3 i) (h3 j)
  have hMaxEqMaxLe : M ^ 7 ≤ pairedWronskianRatio D w u := by
    unfold pairedWronskianRatio
    rw [hpp, hpp, hM]
    rcases le_total (w (subringIdentity D (u 0) - subringIdentity D (u 1))) (w (subringIdentity D (u 2) - subringIdentity D (u 3))) with h | h
    · rw [max_eq_right h]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  refine absurd hz (not_lt.mpr ?_)
  unfold maxWronskianRatio
  refine Finset.sup_le fun c _ => ?_
  rw [hpp]
  exact (pow_le_pow_left₀ zero_le (hallImpl _ _) 7).trans hMaxEqMaxLe

theorem primrecSuccBound_9 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : logLeNatAbs a = logLeNatAbs b) (h : a ≤ b) :
    primrecSucc b ≤ primrecSucc a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h

theorem primrecSuccIdentity_237 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a / b) = primrecSucc a - primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_div]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_div, ofLex_sub,
    Prod.snd_sub]
  ring

theorem supportNeg_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (u : Fin 4 → F) (hu : ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u) (hM : MatrixAlgCondition u S) :
    (Function.support fun d => primrecSucc (maxCoordinateValuation (S.w d) u)).Finite ∧ ∑ᶠ d, primrecSucc (maxCoordinateValuation (S.w d) u) < 0 := by
  obtain ⟨i, j, d0, hi, hd0Impl⟩ := primrecSuccIdentity_167 S u hM
  have lamGt : u i ≠ 0 := by
    intro h
    simp [h, primrecSucc] at hd0Impl
  have u0 : ∀ k, u k ≠ 0 := fun k =>
    (S.finsuppStrictBound).ne_zero_iff.mp (by rw [hu k, ← hu i]; exact (S.finsuppStrictBound).ne_zero_iff.mpr lamGt)
  have finsuppStrictBound : ∀ d k, S.w d (u k) ≠ 0 := fun d k => (S.w d).ne_zero_iff.mpr (u0 k)
  have hex : ∀ d, ∃ k, maxCoordinateValuation (S.w d) u = S.w d (u k) := fun d => by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    exact ⟨k, hk⟩
  have hle : ∀ d k, primrecSucc (maxCoordinateValuation (S.w d) u) ≤ primrecSucc (S.w d (u k)) := fun d k => by
    have h1 : S.w d (u k) ≤ maxCoordinateValuation (S.w d) u :=
      Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
    obtain ⟨l, hl⟩ := hex d
    rw [hl] at h1 ⊢
    refine primrecSuccBound_9 (finsuppStrictBound d k) (finsuppStrictBound d l) ?_ h1
    rw [S.size, S.size, hu k, hu l]
  have hU : (⋃ k, {d | primrecSucc (S.w d (u k)) ≠ 0}).Finite :=
    Set.finite_iUnion fun k => S.fin (u k)
  have hsub : (Function.support fun d => primrecSucc (maxCoordinateValuation (S.w d) u)) ⊆
      ⋃ k, {d | primrecSucc (S.w d (u k)) ≠ 0} := by
    intro d hd
    obtain ⟨l, hl⟩ := hex d
    refine Set.mem_iUnion.mpr ⟨l, ?_⟩
    rw [Function.mem_support, hl] at hd
    exact hd
  refine ⟨hU.subset hsub, ?_⟩
  have hlt : primrecSucc (maxCoordinateValuation (S.w d0) u) < primrecSucc (S.w d0 (u j)) := by
    rw [map_div₀, primrecSuccIdentity_237 (finsuppStrictBound d0 j) (finsuppStrictBound d0 i)] at hd0Impl
    have := hle d0 i
    omega
  have hT : (insert d0 (⋃ k, {d | primrecSucc (S.w d (u k)) ≠ 0})).Finite := hU.insert d0
  have h1 : (Function.support fun d => primrecSucc (maxCoordinateValuation (S.w d) u)) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    exact hsub.trans (Set.subset_insert _ _)
  have h2 : (Function.support fun d => primrecSucc (S.w d (u j))) ⊆ hT.toFinset := by
    rw [hT.coe_toFinset]
    intro d hd
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j, hd⟩)
  rw [← S.sum (u j), finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  exact Finset.sum_lt_sum (fun d _ => hle d j)
    ⟨d0, hT.mem_toFinset.mpr (Set.mem_insert _ _), hlt⟩

theorem subLeMax_10 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) :
    S.finsuppStrictBound (jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h) ≤ max (S.finsuppStrictBound (subringIdentity D g)) (S.finsuppStrictBound (subringIdentity D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have key : ∀ x : F, x ≠ 0 → S.finsuppStrictBound ((S.δ d x - S.δ0 x - φ * D x) / (2 * x)) ≤ 1 := by
    intro x hx
    have hx2 : S.finsuppStrictBound (2 * x) ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr (mul_ne_zero h2 hx)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hx2), map_mul]
    simpa using hφ x
  have e : jjImpl D (S.δ d) g h - jjImpl D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / (2 * g) * subringIdentity D h -
        (S.δ d h - S.δ0 h - φ * D h) / (2 * h) * subringIdentity D g := by
    unfold jjImpl symbol subringIdentity
    field_simp
    ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key g hg)) (le_max_right _ _)
  · rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' (key h hh)) (le_max_left _ _)

theorem mulLeSubringIdentity_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : (2 : F) ≠ 0) {g h k : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0) :
    w (jjImpl D δ (g * h) k - jjImpl D δ g k - jjImpl D δ h k) ≤ w (subringIdentity D k) := by
  have hm := hA.mul g h
  have e : jjImpl D δ (g * h) k - jjImpl D δ g k - jjImpl D δ h k =
      (δ (g * h) - g * δ h - h * δ g) * subringIdentity D k / (2 * (g * h)) := by
    unfold jjImpl symbol subringIdentity
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hp : 0 < w (2 * (g * h)) :=
    zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 (mul_ne_zero hg hh)))
  rw [e, map_div₀, div_le_iff₀ hp, map_mul, mul_comm (w (subringIdentity D k)), map_mul, map_mul]
  exact mul_le_mul_left (by simpa using hm) _

theorem primrecSuccIdentity_56 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem primrecSuccIdentity_153 {a : Γ} (ha : a ≠ 0) (n : ℕ) : primrecSucc (a ^ n) = n * primrecSucc a := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [primrecSucc]
    rfl
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_56 (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem withZeroNeZeroIffExistsLt_14 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : primrecSucc a = primrecSucc b) (h : a < b) :
    logLeNatAbs a < logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho h.ne

theorem aLtB_3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : logLeNatAbs a < logLeNatAbs b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact (Prod.Lex.lt_iff).mpr (Or.inl h)

theorem mapZeroZeroLtIffLt_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) {x y : F} (h : S.finsuppStrictBound x < S.finsuppStrictBound y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine aLtB_3 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact withZeroNeZeroIffExistsLt_14 ((S.finsuppStrictBound).ne_zero_iff.mpr hx) ((S.finsuppStrictBound).ne_zero_iff.mpr hy)
    (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h

theorem subAddCancelMapAddEqOfLtRightEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) {x y : F} (h : S.finsuppStrictBound (x - y) < S.finsuppStrictBound y)
    (d : S.Dir) : S.w d x = S.w d y := by
  have h' := mapZeroZeroLtIffLt_4 S h d
  calc S.w d x = S.w d ((x - y) + y) := by rw [sub_add_cancel]
    _ = S.w d y := (S.w d).map_add_eq_of_lt_right h'

theorem subringIdentityIdentity_65 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, w (u i) = maxCoordinateValuation w u)
    (inlInr : maxCoordinateValuation w u ≠ 0) (i j : Fin 4) : pp D w u i j = w (subringIdentity D (u i / u j)) ^ 7 := by
  unfold pp
  rw [map_mul, map_mul, map_pow]
  simp only [hu]
  rw [← pow_two, mul_div_cancel_left₀ _ (pow_ne_zero 2 inlInr)]

theorem valuationPowPos {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) {u : Fin 4 → F} (hNeInProof : ∀ i, u i ≠ 0)
    (hN : CondSuccCondition D S.finsuppStrictBound u) (d : S.Dir) : CondSuccCondition D (S.w d) u := by
  obtain ⟨hz, h1, h3⟩ := hN
  refine ⟨?_, mapZeroZeroLtIffLt_4 S h1 d, mapZeroZeroLtIffLt_4 S h3 d⟩
  have hpos : ∀ w : Valuation F Γ, 0 < maxCoordinateValuation w u ^ 2 := fun w => by
    refine pow_pos ((zero_lt_iff.mpr (w.ne_zero_iff.mpr (hNeInProof 0))).trans_le ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ 0)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.finsuppStrictBound u c.1 c.2)
  have hep : maxWronskianRatio D S.finsuppStrictBound u = pp D S.finsuppStrictBound u c.1 c.2 := hc
  have step : ∀ i j, pp D S.finsuppStrictBound u i j ≤ pairedWronskianRatio D S.finsuppStrictBound u →
      pp D (S.w d) u i j < pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    have h0 : pp D S.finsuppStrictBound u i j < pp D S.finsuppStrictBound u c.1 c.2 := by
      rw [← hep]
      exact hij.trans_lt hz
    unfold pp at h0 ⊢
    rw [div_lt_div_iff_of_pos_right (hpos _)] at h0 ⊢
    exact mapZeroZeroLtIffLt_4 S h0 d
  have hd : pp D (S.w d) u c.1 c.2 ≤ maxWronskianRatio D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ c)
  exact (max_lt (step 0 1 (le_max_left _ _)) (step 2 3 (le_max_right _ _))).trans_le hd

theorem maxNonnegativeStrictBound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (hz : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (hu : ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u)
    (hN : CondSuccCondition D S.finsuppStrictBound u) : maxNonnegative D S.finsuppStrictBound S.δ0 u ^ 14 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
  obtain ⟨L, hs, hb, rEqZero, hf, hT, hM, -⟩ := hS
  obtain ⟨-, hSubMembership, hAnalyticAtLeMax, -, -, -⟩ := L
  have hNeInProof := hs.ne
  have h01Impl : u 0 + u 1 ≠ 0 := hs.off 0 1 (by decide)
  have inlInr : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
    rw [← hu 0]
    exact (S.finsuppStrictBound).ne_zero_iff.mpr (hNeInProof 0)
  have memComplSingletonIff : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have h2InProof_3 : ∀ d, S.w d 2 < 1 := fun d => by
    have := mapZeroZeroLtIffLt_4 S (x := 2) (y := 1) (by rwa [map_one]) d
    rwa [map_one] at this
  obtain ⟨intermediateFieldFrame, -, toExtInProof_20⟩ := hSubMembership K F D u hs S.finsuppStrictBound S.δ0 q0 memComplSingletonIff S.subgroupEquivIdentity rEqZero
  have hCardLeR := toExtInProof_20 hz
  have hJz : maxNonnegative D S.finsuppStrictBound S.δ0 u ^ 14 ≤ maxNonnegative_2 D S.finsuppStrictBound S.δ0 u := by
    unfold maxNonnegative_2
    exact le_max_of_le_right (le_max_right _ _)
  by_contra hlt
  have hle : dEqAdd D S.finsuppStrictBound S.δ0 u ≤ maxNonnegative D S.finsuppStrictBound S.δ0 u ^ 14 := not_lt.mp hlt
  have hRLeJ : maxNonnegative D S.finsuppStrictBound S.δ0 u ^ 14 = dEqAdd D S.finsuppStrictBound S.δ0 u := le_antisymm (hJz.trans_eq hCardLeR.symm) hle
  have hJ0Impl : maxNonnegative D S.finsuppStrictBound S.δ0 u ≠ 0 := by
    have depCondition_6 : maxNonnegative D S.finsuppStrictBound S.δ0 u ^ 14 ≠ 0 := hRLeJ ▸ intermediateFieldFrame
    exact fun h => depCondition_6 (by rw [h]; norm_num)
  have hscImpl : smallerPairValuationRatio S.finsuppStrictBound u = 1 := by
    unfold smallerPairValuationRatio
    rw [hu 0, hu 1, hu 2, hu 3, max_self, min_self, div_self inlInr]
  have coreInProof_94 : maxWronskianRatio D S.finsuppStrictBound u * pairedWronskianRatio D S.finsuppStrictBound u ≤ maxNonnegative D S.finsuppStrictBound S.δ0 u ^ 2 := by
    have hz1Impl : (maxWronskianRatio D S.finsuppStrictBound u * pairedWronskianRatio D S.finsuppStrictBound u) ^ 7 ≤ maxNonnegative_2 D S.finsuppStrictBound S.δ0 u := by
      unfold maxNonnegative_2
      exact le_max_of_le_left (le_max_left _ _)
    have h : (maxWronskianRatio D S.finsuppStrictBound u * pairedWronskianRatio D S.finsuppStrictBound u) ^ 7 ≤ (maxNonnegative D S.finsuppStrictBound S.δ0 u ^ 2) ^ 7 := by
      rw [← pow_mul]
      exact hz1Impl.trans (hCardLeR.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have hBEImpl : (S.finsuppStrictBound (u 0 + u 1) / maxCoordinateValuation S.finsuppStrictBound u) ^ 7 * maxWronskianRatio D S.finsuppStrictBound u ^ 2 ≤ maxNonnegative D S.finsuppStrictBound S.δ0 u ^ 2 := by
    have hz2 : ((S.finsuppStrictBound (u 0 + u 1) / maxCoordinateValuation S.finsuppStrictBound u) ^ 7 * maxWronskianRatio D S.finsuppStrictBound u ^ 2 / smallerPairValuationRatio S.finsuppStrictBound u ^ 5) ^ 7 ≤
        maxNonnegative_2 D S.finsuppStrictBound S.δ0 u := by
      unfold maxNonnegative_2
      exact le_max_of_le_left (le_max_right _ _)
    rw [hscImpl, one_pow, div_one] at hz2
    have h : ((S.finsuppStrictBound (u 0 + u 1) / maxCoordinateValuation S.finsuppStrictBound u) ^ 7 * maxWronskianRatio D S.finsuppStrictBound u ^ 2) ^ 7 ≤
        (maxNonnegative D S.finsuppStrictBound S.δ0 u ^ 2) ^ 7 := by
      rw [← pow_mul]
      exact hz2.trans (hCardLeR.symm.le.trans hle)
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h
  have hE0 : maxWronskianRatio D S.finsuppStrictBound u ≠ 0 := (zero_le.trans_lt hz).ne'
  have hB1 : S.finsuppStrictBound (u 0 + u 1) / maxCoordinateValuation S.finsuppStrictBound u < 1 := by
    rw [div_lt_one₀ (zero_lt_iff.mpr inlInr), ← hu 1]
    exact hN.2.1
  have hB0 : S.finsuppStrictBound (u 0 + u 1) / maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := div_ne_zero ((S.finsuppStrictBound).ne_zero_iff.mpr h01Impl) inlInr
  have hc1 : (S.finsuppStrictBound (u 0 + u 1) / maxCoordinateValuation S.finsuppStrictBound u) ^ 7 * maxWronskianRatio D S.finsuppStrictBound u < maxNonnegative D S.finsuppStrictBound S.δ0 u := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
    have hp : 0 < (S.finsuppStrictBound (u 0 + u 1) / maxCoordinateValuation S.finsuppStrictBound u) ^ 7 * maxWronskianRatio D S.finsuppStrictBound u ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ hE0))
    calc ((S.finsuppStrictBound (u 0 + u 1) / maxCoordinateValuation S.finsuppStrictBound u) ^ 7 * maxWronskianRatio D S.finsuppStrictBound u) ^ 2
        = (S.finsuppStrictBound (u 0 + u 1) / maxCoordinateValuation S.finsuppStrictBound u) ^ 7 *
          ((S.finsuppStrictBound (u 0 + u 1) / maxCoordinateValuation S.finsuppStrictBound u) ^ 7 * maxWronskianRatio D S.finsuppStrictBound u ^ 2) := by
          rw [mul_pow, pow_two ((S.finsuppStrictBound (u 0 + u 1) / maxCoordinateValuation S.finsuppStrictBound u) ^ 7), mul_assoc]
      _ < (S.finsuppStrictBound (u 0 + u 1) / maxCoordinateValuation S.finsuppStrictBound u) ^ 7 * maxWronskianRatio D S.finsuppStrictBound u ^ 2 :=
          mul_lt_of_lt_one_left hp (pow_lt_one₀ zero_le hB1 (by norm_num))
      _ ≤ maxNonnegative D S.finsuppStrictBound S.δ0 u ^ 2 := hBEImpl
  have hc2Impl : pairedWronskianRatio D S.finsuppStrictBound u < maxNonnegative D S.finsuppStrictBound S.δ0 u := by
    rcases eq_or_ne (pairedWronskianRatio D S.finsuppStrictBound u) 0 with h | h
    · rw [h]
      exact zero_lt_iff.mpr hJ0Impl
    · refine lt_of_pow_lt_pow_left₀ 2 zero_le ?_
      calc pairedWronskianRatio D S.finsuppStrictBound u ^ 2 = pairedWronskianRatio D S.finsuppStrictBound u * pairedWronskianRatio D S.finsuppStrictBound u := pow_two _
        _ < maxWronskianRatio D S.finsuppStrictBound u * pairedWronskianRatio D S.finsuppStrictBound u := mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h)
        _ ≤ maxNonnegative D S.finsuppStrictBound S.δ0 u ^ 2 := coreInProof_94
  have hP : S.finsuppStrictBound (∏ i, u i) = maxCoordinateValuation S.finsuppStrictBound u ^ 4 := by
    rw [map_prod, Fin.prod_univ_four, hu, hu, hu, hu]
    simp only [pow_succ, pow_zero, one_mul]
  have hMulIdentity_10 : maxNonnegative D S.finsuppStrictBound S.δ0 u = S.finsuppStrictBound ((∏ i, u i) * nonnegativeMaxNonnegative D S.δ0 u ^ 7) * maxCoordinateValuation S.finsuppStrictBound u ^ 3 := by
    unfold maxNonnegative
    rw [if_pos hN]
  have hJImpl : maxNonnegative D S.finsuppStrictBound S.δ0 u = S.finsuppStrictBound (u 3 * nonnegativeMaxNonnegative D S.δ0 u) ^ 7 := by
    rw [hMulIdentity_10, map_mul, map_pow, hP, map_mul, mul_pow, hu 3, mul_right_comm, ← pow_add]
  have hUnivBound : ∀ i j, pp D S.finsuppStrictBound u i j ≤ maxWronskianRatio D S.finsuppStrictBound u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2) (Finset.mem_univ (i, j))
  have coefficientNormInProof : S.finsuppStrictBound ((u 0 + u 1) / u 1) * S.finsuppStrictBound (subringIdentity D (u 1 / u 3)) <
      S.finsuppStrictBound (u 3 * nonnegativeMaxNonnegative D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← hJImpl, mul_pow, map_div₀, hu 1, ← subringIdentityIdentity_65 D S.finsuppStrictBound u hu inlInr 1 3]
    exact (mul_le_mul_right (hUnivBound 1 3) _).trans_lt hc1
  have hidImpl : (u 0 + u 1) / u 1 * subringIdentity D ((u 0 + u 1) / u 3) = -(u 2 / u 1) * subringIdentity D (u 2 / u 3) := by
    have h1 := hNeInProof 1
    have h2 := hNeInProof 2
    have h3 := hNeInProof 3
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
      have := hs.eq
      rwa [Fin.sum_univ_four] at this
    have algebraMapInProof_157 : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
      have e : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
        field_simp
        linear_combination hsum
      rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold subringIdentity
    rw [algebraMapInProof_157]
    field_simp
  have hT2Impl : S.finsuppStrictBound ((u 0 + u 1) / u 1) * S.finsuppStrictBound (subringIdentity D ((u 0 + u 1) / u 3)) <
      S.finsuppStrictBound (u 3 * nonnegativeMaxNonnegative D S.δ0 u) := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le ?_
    rw [← hJImpl, ← map_mul, hidImpl, map_mul, Valuation.map_neg, map_div₀, hu 1, hu 2, div_self inlInr,
      one_mul, ← subringIdentityIdentity_65 D S.finsuppStrictBound u hu inlInr 2 3]
    exact (le_max_right _ _ : pp D S.finsuppStrictBound u 2 3 ≤ pairedWronskianRatio D S.finsuppStrictBound u).trans_lt hc2Impl
  have e3Impl : ∀ δ : F → F, u 3 * nonnegativeMaxNonnegative D δ u =
      (u 0 + u 1) / u 1 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
    intro δ
    have h1 := hNeInProof 1
    have h3 := hNeInProof 3
    unfold nonnegativeMaxNonnegative
    field_simp
  rw [e3Impl] at coefficientNormInProof hT2Impl
  have hkeyImpl : ∀ d, S.w d (nonnegativeMaxNonnegative D (S.δ d) u) = S.w d (nonnegativeMaxNonnegative D S.δ0 u) := by
    intro d
    have hd := subAddCancelMapAddEqOfLtRightEq S (x := u 3 * nonnegativeMaxNonnegative D (S.δ d) u) (y := u 3 * nonnegativeMaxNonnegative D S.δ0 u) ?_ d
    · rw [map_mul, map_mul] at hd
      exact mul_left_cancel₀ ((S.w d).ne_zero_iff.mpr (hNeInProof 3)) hd
    · rw [e3Impl, e3Impl, ← mul_sub, map_mul]
      rcases le_max_iff.mp (subLeMax_10 S d (div_ne_zero (hNeInProof 1) (hNeInProof 3)) (div_ne_zero h01Impl (hNeInProof 3)))
        with h | h
      · exact (mul_le_mul_right h _).trans_lt coefficientNormInProof
      · exact (mul_le_mul_right h _).trans_lt hT2Impl
  have hg : (∏ i, u i) * nonnegativeMaxNonnegative D S.δ0 u ^ 7 ≠ 0 := by
    intro h
    apply hJ0Impl
    rw [hMulIdentity_10, h, map_zero, zero_mul]
  have hallImpl : ∀ d, 0 ≤ primrecSucc (S.w d ((∏ i, u i) * nonnegativeMaxNonnegative D S.δ0 u ^ 7)) + 3 * primrecSucc (maxCoordinateValuation (S.w d) u) := by
    intro d
    have hNdImpl := valuationPowPos S hNeInProof hN d
    obtain ⟨hNeZeroIffExists_19, -, hNeZeroIffExists_14⟩ := hSubMembership K F D u hs (S.w d) (S.δ d) (q d) (h2InProof_3 d) (S.ap d) (hf d)
    have hInsertNotMem := hNeZeroIffExists_14 hNdImpl.1
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => S.w d (u k))
    have hnA : maxCoordinateValuation (S.w d) u = S.w d (u k) := hk
    have hMaxNonnegativeIdentity : maxNonnegative D (S.w d) (S.δ d) u =
        S.w d ((∏ i, u i) * nonnegativeMaxNonnegative D S.δ0 u ^ 7) * maxCoordinateValuation (S.w d) u ^ 3 := by
      unfold maxNonnegative
      rw [if_pos hNdImpl]
      simp only [map_mul, map_pow, hkeyImpl d]
    have hG : (∏ i, u i) * nonnegativeMaxNonnegative D S.δ0 u ^ 7 * u k ^ 3 ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (hNeInProof k))
    have hMaxNonnegativeEqProd : maxNonnegative D (S.w d) (S.δ d) u = S.w d ((∏ i, u i) * nonnegativeMaxNonnegative D S.δ0 u ^ 7 * u k ^ 3) := by
      rw [hMaxNonnegativeIdentity, hnA, map_mul (S.w d) _ (u k ^ 3), map_pow]
    have hJumpIdentity : maxNonnegative D S.finsuppStrictBound S.δ0 u = S.finsuppStrictBound ((∏ i, u i) * nonnegativeMaxNonnegative D S.δ0 u ^ 7 * u k ^ 3) := by
      rw [hMulIdentity_10, map_mul S.finsuppStrictBound _ (u k ^ 3), map_pow, hu k]
    have hlg : logLeNatAbs (maxNonnegative D (S.w d) (S.δ d) u ^ 14) = logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) := by
      rw [hAnalyticAtLeMax K F D u hs S q0 q hb rEqZero hf d, hMaxNonnegativeEqProd, ← map_pow, S.size, map_pow, ← hJumpIdentity, hRLeJ]
    have hMaxNonnegativeEqBy_3 : maxNonnegative D (S.w d) (S.δ d) u ^ 14 ≤ dEqAdd D (S.w d) (S.δ d) u := by
      rw [hInsertNotMem]
      unfold maxNonnegative_2
      exact le_max_of_le_right (le_max_right _ _)
    have hMaxNonnegativeNeNeZeroPow : maxNonnegative D (S.w d) (S.δ d) u ≠ 0 := by
      rw [hMaxNonnegativeEqProd]
      exact (S.w d).ne_zero_iff.mpr hG
    have subgroupZMod_3 := primrecSuccBound_9 (pow_ne_zero 14 hMaxNonnegativeNeNeZeroPow) hNeZeroIffExists_19 hlg hMaxNonnegativeEqBy_3
    have hfl : primrecSucc (dEqAdd D (S.w d) (S.δ d) u) = 0 := hT.1 d
    have hgd : S.w d ((∏ i, u i) * nonnegativeMaxNonnegative D S.δ0 u ^ 7) ≠ 0 := (S.w d).ne_zero_iff.mpr hg
    have hnd : maxCoordinateValuation (S.w d) u ≠ 0 := by
      rw [hnA]
      exact (S.w d).ne_zero_iff.mpr (hNeInProof k)
    rw [hfl, primrecSuccIdentity_153 hMaxNonnegativeNeNeZeroPow, hMaxNonnegativeIdentity, primrecSuccIdentity_56 hgd (pow_ne_zero 3 hnd),
      primrecSuccIdentity_153 hnd] at subgroupZMod_3
    push_cast at subgroupZMod_3
    omega
  obtain ⟨hSupportEqSubset, hRangeEqInfinitePlace_2⟩ := supportNeg_2 S u hu hM
  have h3 : (Function.support fun d => 3 * primrecSucc (maxCoordinateValuation (S.w d) u)).Finite := by
    refine hSupportEqSubset.subset fun d hd => ?_
    simp only [Function.mem_support] at hd ⊢
    intro h
    exact hd (by rw [h, mul_zero])
  have coeffInProof_52 : ∑ᶠ d, (primrecSucc (S.w d ((∏ i, u i) * nonnegativeMaxNonnegative D S.δ0 u ^ 7)) + 3 * primrecSucc (maxCoordinateValuation (S.w d) u)) =
      3 * ∑ᶠ d, primrecSucc (maxCoordinateValuation (S.w d) u) := by
    rw [finsum_add_distrib (S.fin _) h3, S.sum, zero_add, mul_finsum]
  have hnn := finsum_nonneg hallImpl
  rw [coeffInProof_52] at hnn
  omega

theorem subringIdentityIdentity_85 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    subringIdentity D (g * h) = subringIdentity D g + subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem subringIdentityIdentity_209 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : subringIdentity D (-g) = subringIdentity D g := by
  unfold subringIdentity
  rw [map_neg, neg_div_neg_eq]

theorem maxLtR {R x y : Γ} (hx : (x ^ 2) ^ 49 < R) (hy : (y ^ 2) ^ 49 < R) :
    (max x y ^ 2) ^ 49 < R := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact hy
  · rw [max_eq_left h]
    exact hx

theorem mulZeroZeroMulLe {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
    exact this
  have h2 := hA.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, max_self, map_one, mul_one, h0] at h2
  simp only [Nat.cast_ofNat] at h2
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h2) h1

theorem leAntisymmSupLeEq_15 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hvw : ∀ i, w (v i) = w (v 3)) : maxCoordinateValuation w v = w (v 3) :=
  le_antisymm (Finset.sup_le fun i _ => (hvw i).le)
    (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))

theorem powIdentity_892 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hvImpl : ∀ i, v i ≠ 0) (hvw : ∀ i, w (v i) = w (v 3)) (E : F) :
    isUnitIffEval w v E = w (v 3 * E) ^ 49 := by
  have hN : w (v 3) ≠ 0 := w.ne_zero_iff.mpr (hvImpl 3)
  have hC : w (v 0 / v 3 * (v 1 / v 3) ^ 2 * (v 2 / v 3) ^ 2) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self hN, one_pow, mul_one]
  have e : (∏ i, v i) ^ 2 * E ^ 7 / v 0 =
      (v 3 * E) ^ 7 * (v 0 / v 3 * (v 1 / v 3) ^ 2 * (v 2 / v 3) ^ 2) := by
    rw [Fin.prod_univ_four]
    have := hvImpl 0
    have := hvImpl 1
    have := hvImpl 2
    have := hvImpl 3
    field_simp
  unfold isUnitIffEval
  rw [e, Valuation.map_mul, Valuation.map_pow, hC, mul_one, ← pow_mul]

theorem maxNonnegativeEqPow_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (hvImpl : ∀ i, v i ≠ 0)
    (hvw : ∀ i, w (v i) = w (v 3)) (hN : CondSuccCondition D w v) :
    maxNonnegative D w δ v = w ((v 0 + v 1) / v 3 * jjImpl D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 := by
  have hPowBound_4 : w (v 3) ≠ 0 := w.ne_zero_iff.mpr (hvImpl 3)
  have hC : w (v 0 / v 1 * (v 2 / v 1) * (v 3 / v 1) ^ 4) = 1 := by
    simp only [map_mul, map_div₀, map_pow, hvw, div_self hPowBound_4, one_pow, mul_one]
  have e : (∏ i, v i) * ((v 0 + v 1) * jjImpl D δ (v 1 / v 3) ((v 0 + v 1) / v 3) / (v 1 * v 3)) ^ 7 *
      v 3 ^ 3 = ((v 0 + v 1) / v 3 * jjImpl D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 *
      (v 0 / v 1 * (v 2 / v 1) * (v 3 / v 1) ^ 4) := by
    rw [Fin.prod_univ_four]
    have := hvImpl 0
    have := hvImpl 1
    have := hvImpl 2
    have := hvImpl 3
    field_simp
  unfold maxNonnegative nonnegativeMaxNonnegative
  rw [if_pos hN, leAntisymmSupLeEq_15 w v hvw, ← Valuation.map_pow w (v 3) 3, ← Valuation.map_mul w, e,
    Valuation.map_mul, Valuation.map_pow, hC, mul_one]

theorem mulBoundInProof_509 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : (2 : F) ≠ 0) {b : F} (hb : b ≠ 0) : w (b * jjImpl D δ (-1) b) ≤ w (D b) := by
  have e : b * jjImpl D δ (-1) b = -(δ (-1) / 2) * D b := by
    unfold jjImpl symbol
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  have hOneStrictBound_8 : 0 < w 2 := zero_lt_iff.mpr (w.ne_zero_iff.mpr h2)
  rw [e, Valuation.map_mul, Valuation.map_neg]
  refine mul_le_of_le_one_left' ?_
  rw [map_div₀, div_le_one₀ hOneStrictBound_8]
  exact mulZeroZeroMulLe w δ hA

theorem subringIdentityIdentity_212 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) {U V b : F} (hU : U ≠ 0) (hV : V ≠ 0) :
    (b ^ 2 * natDegreeIdentity D δ q (U * V) b + b * subringIdentity D (U * V) * (subringIdentity D b - subringIdentity D (U * V))) -
      (b ^ 2 * natDegreeIdentity D δ q U b + b * subringIdentity D U * (subringIdentity D b - subringIdentity D U)) =
    b ^ 2 * (natDegreeIdentity D δ q (U * V) b - natDegreeIdentity D δ q U b - natDegreeIdentity D δ q V b) + b ^ 2 * natDegreeIdentity D δ q V b +
      subringIdentity D V * (b * subringIdentity D b - 2 * b * subringIdentity D U - b * subringIdentity D V) := by
  rw [subringIdentityIdentity_85 D hU hV]
  ring

theorem maxLeM_2 {a p q r M : Γ} (hp : a * p ≤ M) (hq : a * q ≤ M)
    (hr : a * r ≤ M) : a * max p (max q r) ≤ M := by
  rcases le_total p (max q r) with h | h
  · rw [max_eq_right h]
    rcases le_total q r with h' | h'
    · rw [max_eq_right h']
      exact hr
    · rw [max_eq_left h']
      exact hq
  · rw [max_eq_left h]
    exact hp

theorem gamLtR {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (R : Γ)
    (hNeInProof : ∀ i, u i ≠ 0) (hu : ∀ i, w (u i) = w (u 3)) (hoff : u 0 + u 1 ≠ 0)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (hw2Impl : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hF : BoundMaxOfFnData w δ q)
    (h2 : (2 : F) ≠ 0)
    (hPowEqMatrix : ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 → w (natDegreeIdentity D δ q (g * g') h - natDegreeIdentity D δ q g h -
      natDegreeIdentity D δ q g' h) ≤ w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2)
    (hb : w (u 0 + u 1) < w (u 3)) (hR : R ≠ 0)
    (hm : (max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3))) ^ 2) ^ 49 < R)
    (hJ1 : (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 < R)
    (hJ0Impl : (w ((u 0 + u 1) / u 3 * jjImpl D δ (u 0 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 < R)
    (hX : w (u 3 * (gam_3 D δ q (u ∘ swap 0 1) / u 1)) ^ 49 ≤ R) :
    w (u 3 * (gam_3 D δ q u / u 0 + gam_3 D δ q (u ∘ swap 0 1) / u 1)) ^ 49 < R := by
  obtain ⟨b, hBEqMatrix⟩ : ∃ b, b = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U, U = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨V, hVdef⟩ : ∃ V, V = u 0 / u 1 := ⟨_, rfl⟩
  obtain ⟨x, hxdef⟩ : ∃ x, x = u 1 / u 3 := ⟨_, rfl⟩
  have hne0 := hNeInProof 0
  have hne1 := hNeInProof 1
  have hne2 := hNeInProof 2
  have hCoeffNeOneNeZero := hNeInProof 3
  have hb0Impl : b ≠ 0 := by rw [hBEqMatrix]; exact div_ne_zero hoff hCoeffNeOneNeZero
  have hU0Impl : U ≠ 0 := by rw [hUdef]; exact div_ne_zero (neg_ne_zero.mpr hne1) hCoeffNeOneNeZero
  have hV0 : V ≠ 0 := by rw [hVdef]; exact div_ne_zero hne0 hne1
  have hx0 : x ≠ 0 := by rw [hxdef]; exact div_ne_zero hne1 hCoeffNeOneNeZero
  have hN : w (u 3) ≠ 0 := w.ne_zero_iff.mpr hCoeffNeOneNeZero
  have unit : ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, hu i, hu j, div_self hN]
  have hwb : w b < 1 := by
    rw [hBEqMatrix, map_div₀, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact hb
  have hNeZeroIffExists_5 : w b ≤ 1 := hwb.le
  have hMapDivIdentity_4 : w 2 ≤ 1 := hw2Impl.le
  have hbu : u 0 = b * u 3 - u 1 := by rw [hBEqMatrix]; field_simp; ring
  have h1b : 1 + b = -(u 2 / u 3) := by
    rw [hBEqMatrix]
    field_simp
    linear_combination hsum
  have hAddEqValuation_6 : w (1 + b) = 1 := by rw [h1b, Valuation.map_neg, unit]
  have hAddNeDivNeZero : 1 + b ≠ 0 := by
    intro h
    rw [h, map_zero] at hAddEqValuation_6
    exact zero_ne_one hAddEqValuation_6
  obtain ⟨ratFunc_23, evalInProof_31⟩ : ∃ X, X = b ^ 2 * natDegreeIdentity D δ q U b + b * subringIdentity D U * (subringIdentity D b - subringIdentity D U) :=
    ⟨_, rfl⟩
  obtain ⟨adjSylvesterNatDegree, indepInProof_41⟩ : ∃ X, X = b ^ 2 * natDegreeIdentity D δ q (U * V) b +
      b * subringIdentity D (U * V) * (subringIdentity D b - subringIdentity D (U * V)) := ⟨_, rfl⟩
  have hMulNonnegIdentity_23 : gam_3 D δ q u = ratFunc_23 / (1 + b) ^ 2 := by
    rw [evalInProof_31, hBEqMatrix, hUdef]
    rfl
  have e0 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have e3Impl : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have hGamEqPow : gam_3 D δ q (u ∘ swap 0 1) = adjSylvesterNatDegree / (1 + b) ^ 2 := by
    have hUV : U * V = -u 0 / u 3 := by rw [hUdef, hVdef]; field_simp
    rw [indepInProof_41, hUV, hBEqMatrix]
    simp only [gam_3, e0, e1, e3Impl, add_comm (u 1) (u 0)]
  have hsplit : u 3 * (gam_3 D δ q u / u 0 + gam_3 D δ q (u ∘ swap 0 1) / u 1) =
      u 3 / u 0 * (u 3 / u 1) * (u 1 / u 3 * (ratFunc_23 - adjSylvesterNatDegree) + b * adjSylvesterNatDegree) / (1 + b) ^ 2 := by
    rw [hMulNonnegIdentity_23, hGamEqPow]
    field_simp
    rw [hbu]
    ring
  have hInrMvPolynomial : w adjSylvesterNatDegree ^ 49 ≤ R := by
    have e : u 3 * (gam_3 D δ q (u ∘ swap 0 1) / u 1) = u 3 / u 1 * adjSylvesterNatDegree / (1 + b) ^ 2 := by
      rw [hGamEqPow]
      field_simp
    rw [e, map_div₀, Valuation.map_mul, unit, one_mul, Valuation.map_pow, hAddEqValuation_6, one_pow,
      div_one] at hX
    exact hX
  obtain ⟨m, hMEqAdd⟩ : ∃ m, m = max (w (subringIdentity D (u 0 / u 1))) (w (subringIdentity D (u 2 / u 3))) := ⟨_, rfl⟩
  rw [← hMEqAdd] at hm
  have hwa : w (subringIdentity D V) ≤ m := by rw [hMEqAdd, hVdef]; exact le_max_left _ _
  have hDb : D b = -(u 2 / u 3) * subringIdentity D (u 2 / u 3) := by
    have hb' : b = -1 - u 2 / u 3 := by linear_combination h1b
    have h23 : u 2 / u 3 ≠ 0 := div_ne_zero hne2 hCoeffNeOneNeZero
    rw [hb', map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold subringIdentity
    field_simp
  have hAddEqSubringIdentity : w (D b) ≤ m := by
    rw [hDb, Valuation.map_mul, Valuation.map_neg, unit, one_mul, hMEqAdd]
    exact le_max_right _ _
  have hSubringIdentityIdentity_8 : b * subringIdentity D b = D b := by
    unfold subringIdentity
    field_simp
  have hUx : U = -x := by rw [hUdef, hxdef, neg_div]
  have hkeyImpl : b * subringIdentity D x = -(u 0 / u 3 * subringIdentity D (u 0 / u 1) + u 2 / u 3 * subringIdentity D (u 2 / u 3)) := by
    have hu2 : u 2 = -(u 0 + u 1 + u 3) := by linear_combination hsum
    have hD : D (u 2) = -(D (u 0) + D (u 1) + D (u 3)) := by
      conv_lhs => rw [hu2]
      rw [map_neg, map_add, map_add]
    have h2' : u 0 + u 1 + u 3 ≠ 0 := by
      intro h
      apply hne2
      rw [hu2, h, neg_zero]
    rw [hBEqMatrix, hxdef]
    unfold subringIdentity
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [hD, hu2]
    field_simp
    ring
  have hbe : w b * w (subringIdentity D U) ≤ m := by
    rw [hUx, subringIdentityIdentity_209, ← Valuation.map_mul, hkeyImpl, Valuation.map_neg]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, hMEqAdd]
      exact le_max_left _ _
    · rw [Valuation.map_mul, unit, one_mul, hMEqAdd]
      exact le_max_right _ _
  rw [← hBEqMatrix, ← hxdef] at hJ1
  rw [← hBEqMatrix] at hJ0Impl
  obtain ⟨M, hMdefImpl⟩ : ∃ M, M = max (max (w (b * jjImpl D δ x b)) (w (b * jjImpl D δ (u 0 / u 3) b))) m :=
    ⟨_, rfl⟩
  have hM : (M ^ 2) ^ 49 < R := by
    rw [hMdefImpl]
    exact maxLtR (maxLtR hJ1 hJ0Impl) hm
  have hmM : m ≤ M := by rw [hMdefImpl]; exact le_max_right _ _
  have hMulEqLeMaxRight : w (b * jjImpl D δ x b) ≤ M := by
    rw [hMdefImpl]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hMulEqLeMaxLeft : w (b * jjImpl D δ (u 0 / u 3) b) ≤ M := by
    rw [hMdefImpl]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hLeTransIdentity_180 : w (D b) ≤ M := le_trans hAddEqSubringIdentity hmM
  have hErrBound : ∀ g, w (b * g) ≤ w b * w (subringIdentity D b) → w (b * g) ≤ M := fun g h => by
    refine le_trans h ?_
    rw [← Valuation.map_mul, hSubringIdentityIdentity_8]
    exact hLeTransIdentity_180
  have hjU : w (b * jjImpl D δ U b) ≤ M := by
    have em := mulLeSubringIdentity_2 D w δ hA h2 (neg_ne_zero.mpr one_ne_zero) hx0 hb0Impl
    have toFunFinsupp : b * jjImpl D δ U b = b * jjImpl D δ (-1) b + b * jjImpl D δ x b +
        b * (jjImpl D δ (-1 * x) b - jjImpl D δ (-1) b - jjImpl D δ x b) := by
      rw [hUx, show -x = -1 * x by ring]
      ring
    rw [toFunFinsupp]
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ hMulEqLeMaxRight) ?_
    · exact le_trans (mulBoundInProof_509 D w δ hA h2 hb0Impl) hLeTransIdentity_180
    · refine hErrBound _ ?_
      rw [Valuation.map_mul]
      exact mul_le_mul' le_rfl em
  have hjVImpl : w (b * jjImpl D δ V b) ≤ M := by
    have em := mulLeSubringIdentity_2 D w δ hA h2 hV0 hx0 hb0Impl
    have hVx : u 0 / u 3 = V * x := by rw [hVdef, hxdef]; field_simp
    have eVImpl : b * jjImpl D δ V b = b * jjImpl D δ (u 0 / u 3) b - b * jjImpl D δ x b -
        b * (jjImpl D δ (V * x) b - jjImpl D δ V b - jjImpl D δ x b) := by
      rw [hVx]
      ring
    rw [eVImpl]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w hMulEqLeMaxLeft hMulEqLeMaxRight) ?_
    refine hErrBound _ ?_
    rw [Valuation.map_mul]
    exact mul_le_mul' le_rfl em
  have hSubringIdentityEqValuation_3 : w b * w (subringIdentity D b) ≤ M := by rw [← Valuation.map_mul, hSubringIdentityIdentity_8]; exact hLeTransIdentity_180
  have coefficientNormInProof : w (b ^ 2 * (natDegreeIdentity D δ q (U * V) b - natDegreeIdentity D δ q U b - natDegreeIdentity D δ q V b)) ≤ M ^ 2 := by
    have hl := hPowEqMatrix U b V hU0Impl hb0Impl hV0
    have hsU : w b * size D w δ U b ≤ M := by
      unfold size
      refine maxLeM_2 ?_ ?_ hSubringIdentityEqValuation_3
      · rw [← Valuation.map_mul]; exact hjU
      · exact le_trans hbe hmM
    have hValuationEqOne_4 : w b * size D w δ V b ≤ M := by
      unfold size
      refine maxLeM_2 ?_ ?_ hSubringIdentityEqValuation_3
      · rw [← Valuation.map_mul]; exact hjVImpl
      · exact le_trans (mul_le_of_le_one_left' hNeZeroIffExists_5) (le_trans hwa hmM)
    have hmax : w b * max (size D w δ U b) (size D w δ V b) ≤ M := by
      rcases le_total (size D w δ U b) (size D w δ V b) with h | h
      · rw [max_eq_right h]; exact hValuationEqOne_4
      · rw [max_eq_left h]; exact hsU
    rw [Valuation.map_mul, Valuation.map_pow]
    calc w b ^ 2 * w (natDegreeIdentity D δ q (U * V) b - natDegreeIdentity D δ q U b - natDegreeIdentity D δ q V b)
        ≤ w b ^ 2 * (w 2 * max (size D w δ U b) (size D w δ V b) ^ 2) := mul_le_mul' le_rfl hl
      _ ≤ w b ^ 2 * max (size D w δ U b) (size D w δ V b) ^ 2 :=
          mul_le_mul' le_rfl (mul_le_of_le_one_left' hMapDivIdentity_4)
      _ = (w b * max (size D w δ U b) (size D w δ V b)) ^ 2 := by rw [mul_pow]
      _ ≤ M ^ 2 := pow_le_pow_left' hmax 2
  have hT2Impl : w (b ^ 2 * natDegreeIdentity D δ q V b) ≤ M ^ 2 := by
    have efImpl : b ^ 2 * natDegreeIdentity D δ q V b = (b * jjImpl D δ V b) ^ 2 + q V / V ^ 2 * (b * subringIdentity D b) ^ 2 +
        q b * subringIdentity D V ^ 2 + b * subringIdentity D V * (b * subringIdentity D b) := by
      unfold natDegreeIdentity
      field_simp
    have hqV : w (q V / V ^ 2) ≤ 1 := by
      rw [map_div₀, Valuation.map_pow,
        div_le_one₀ (pow_pos (zero_lt_iff.mpr (w.ne_zero_iff.mpr hV0)) 2)]
      exact hF.bound V
    have hqb : w (q b) ≤ 1 := le_trans (hF.bound b) (pow_le_one' hNeZeroIffExists_5 2)
    rw [efImpl, hSubringIdentityIdentity_8]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [Valuation.map_pow]; exact pow_le_pow_left' hjVImpl 2
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqV) (pow_le_pow_left' hLeTransIdentity_180 2)
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact le_trans (mul_le_of_le_one_left' hqb) (pow_le_pow_left' (le_trans hwa hmM) 2)
    · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
      exact mul_le_mul' (le_trans (mul_le_of_le_one_left' hNeZeroIffExists_5) (le_trans hwa hmM)) hLeTransIdentity_180
  have coefficientNormMvPolynomial : w (subringIdentity D V * (b * subringIdentity D b - 2 * b * subringIdentity D U - b * subringIdentity D V)) ≤ M ^ 2 := by
    rw [Valuation.map_mul, pow_two]
    refine mul_le_mul' (le_trans hwa hmM) ?_
    rw [hSubringIdentityIdentity_8]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w hLeTransIdentity_180 ?_) ?_
    · rw [mul_assoc, Valuation.map_mul, Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' hMapDivIdentity_4) (le_trans hbe hmM)
    · rw [Valuation.map_mul]
      exact le_trans (mul_le_of_le_one_left' hNeZeroIffExists_5) (le_trans hwa hmM)
  have hdiff : w (adjSylvesterNatDegree - ratFunc_23) ≤ M ^ 2 := by
    rw [indepInProof_41, evalInProof_31, subringIdentityIdentity_212 D δ q hU0Impl hV0]
    exact Valuation.map_add_le w (Valuation.map_add_le w coefficientNormInProof hT2Impl) coefficientNormMvPolynomial
  have hbound : w (u 3 * (gam_3 D δ q u / u 0 + gam_3 D δ q (u ∘ swap 0 1) / u 1)) ≤
      max (M ^ 2) (w b * w adjSylvesterNatDegree) := by
    rw [hsplit, map_div₀, Valuation.map_mul, Valuation.map_mul, unit, unit, one_mul, one_mul,
      Valuation.map_pow, hAddEqValuation_6, one_pow, div_one]
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, unit, one_mul, ← Valuation.map_neg, neg_sub]
      exact le_trans hdiff (le_max_left _ _)
    · rw [Valuation.map_mul]
      exact le_max_right _ _
  refine lt_of_le_of_lt (pow_le_pow_left' hbound 49) ?_
  rcases le_total (M ^ 2) (w b * w adjSylvesterNatDegree) with h | h
  · rw [max_eq_right h, mul_pow]
    calc w b ^ 49 * w adjSylvesterNatDegree ^ 49 ≤ w b ^ 49 * R := mul_le_mul' le_rfl hInrMvPolynomial
      _ < R := mul_lt_of_lt_one_left (zero_lt_iff.mpr hR) (pow_lt_one₀ zero_le hwb (by norm_num))
  · rw [max_eq_left h]
    exact hM


theorem gamStrictBound_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (hz : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (hu : ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u)
    (hN : CondSuccCondition D S.finsuppStrictBound u) (hJImpl : maxNonnegative D S.finsuppStrictBound S.δ0 u ^ 14 < dEqAdd D S.finsuppStrictBound S.δ0 u)
    (hJ' : maxNonnegative D S.finsuppStrictBound S.δ0 (u ∘ swap 0 1) ^ 14 < dEqAdd D S.finsuppStrictBound S.δ0 u) :
    isUnitIffEval S.finsuppStrictBound u (gam_3 D S.δ0 q0 u / u 0 + gam_3 D S.δ0 q0 (u ∘ swap 0 1) / u 1) <
      dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have hs : SubMatrixRelEqCases D u := hS.2.1
  have hS' := mapOfNatAlgebraMap_2 hS (swap 0 1)
  have hs' : SubMatrixRelEqCases D (u ∘ swap 0 1) := hS'.2.1
  have hF : BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0 := hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hF
  have hPowEqMatrix := hS.1.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hF
  have hnl := hS.1.2.2.2.1 K F D (u ∘ swap 0 1) hs' S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hF
  have hR0Impl : dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := hsy.1
  have toExtInProof_20 : dEqAdd D S.finsuppStrictBound S.δ0 u = maxNonnegative_2 D S.finsuppStrictBound S.δ0 u := hsy.2.2 hz
  have hUnivEqCardUniv : dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ swap 0 1) = dEqAdd D S.finsuppStrictBound S.δ0 u := hsy.2.1 (swap 0 1)
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3 : ∀ i, S.finsuppStrictBound (u i) = S.finsuppStrictBound (u 3) := fun i => (hu i).trans (hu 3).symm
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  have hz' : pairedWronskianRatio D S.finsuppStrictBound (u ∘ swap 0 1) < maxWronskianRatio D S.finsuppStrictBound (u ∘ swap 0 1) := by
    rw [nonnegativeIdentity_27, leAntisymmUnfoldEq_3]
    exact hz
  have hu' : ∀ i, S.finsuppStrictBound ((u ∘ swap 0 1) i) = maxCoordinateValuation S.finsuppStrictBound (u ∘ swap 0 1) := fun i => by
    rw [leAntisymmUnfoldEq_2]
    exact hu _
  have hN' : CondSuccCondition D S.finsuppStrictBound (u ∘ swap 0 1) := zeroLtIffNeZeroIff D _ S.finsuppStrictBound hs' hz' hu'
  have hOneIdentity_14 : ∀ i, S.finsuppStrictBound ((u ∘ swap 0 1) i) = S.finsuppStrictBound ((u ∘ swap 0 1) 3) := fun i =>
    (hu' i).trans (hu' 3).symm
  have e : ∀ y : Γ, (y ^ 2) ^ 49 = (y ^ 7) ^ 14 := fun y => by rw [← pow_mul, ← pow_mul]
  have hzlImpl : (maxWronskianRatio D S.finsuppStrictBound u * pairedWronskianRatio D S.finsuppStrictBound u) ^ 7 ≤ dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [toExtInProof_20]
    unfold maxNonnegative_2
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hm : (max (S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) (S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) ^ 2) ^ 49 <
      dEqAdd D S.finsuppStrictBound S.δ0 u := by
    have inlInr : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
      rw [← hu 0]
      exact S.finsuppStrictBound.ne_zero_iff.mpr (hs.ne 0)
    have hpp : ∀ i j, pp D S.finsuppStrictBound u i j = S.finsuppStrictBound (subringIdentity D (u i / u j)) ^ 7 := fun i j => by
      unfold pp
      rw [map_mul, map_mul, map_pow, hu i, hu j, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 inlInr)]
    have hle : max (S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) (S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) ^ 7 ≤ pairedWronskianRatio D S.finsuppStrictBound u := by
      unfold pairedWronskianRatio
      rw [hpp, hpp]
      rcases le_total (S.finsuppStrictBound (subringIdentity D (u 0 / u 1))) (S.finsuppStrictBound (subringIdentity D (u 2 / u 3))) with h | h
      · rw [max_eq_right h]
        exact le_max_right _ _
      · rw [max_eq_left h]
        exact le_max_left _ _
    rw [e]
    refine lt_of_le_of_lt (pow_le_pow_left' hle 14) ?_
    by_cases h0 : pairedWronskianRatio D S.finsuppStrictBound u = 0
    · rw [h0, zero_pow (by norm_num)]
      exact zero_lt_iff.mpr hR0Impl
    · have hlt : pairedWronskianRatio D S.finsuppStrictBound u * pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u * pairedWronskianRatio D S.finsuppStrictBound u :=
        mul_lt_mul_of_pos_right hz (zero_lt_iff.mpr h0)
      have e2 : pairedWronskianRatio D S.finsuppStrictBound u ^ 14 = (pairedWronskianRatio D S.finsuppStrictBound u * pairedWronskianRatio D S.finsuppStrictBound u) ^ 7 := by
        rw [← pow_two, ← pow_mul]
      rw [e2]
      exact lt_of_lt_of_le (pow_lt_pow_left₀ hlt zero_le (by norm_num)) hzlImpl
  have hJ1 : (S.finsuppStrictBound ((u 0 + u 1) / u 3 * jjImpl D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 <
      dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [maxNonnegativeEqPow_2 D S.finsuppStrictBound S.δ0 u hs.ne hu3 hN] at hJImpl
    rw [e]
    exact hJImpl
  have e0 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by simp [swap_apply_left]
  have e1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by simp [swap_apply_right]
  have e3Impl : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by
    simp [swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have hJ0Impl : (S.finsuppStrictBound ((u 0 + u 1) / u 3 * jjImpl D S.δ0 (u 0 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 49 <
      dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [maxNonnegativeEqPow_2 D S.finsuppStrictBound S.δ0 (u ∘ swap 0 1) hs'.ne hOneIdentity_14 hN', e0, e1, e3Impl,
      add_comm (u 1) (u 0)] at hJ'
    rw [e]
    exact hJ'
  have hE1 : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ swap 0 1) (gam_3 D S.δ0 q0 (u ∘ swap 0 1) / u 1) :=
    Or.inl ⟨hN', rfl⟩
  have hX := (hnl.2 _ hE1).1
  rw [powIdentity_892 S.finsuppStrictBound _ hs'.ne hOneIdentity_14, hUnivEqCardUniv, e3Impl] at hX
  rw [powIdentity_892 S.finsuppStrictBound u hs.ne hu3]
  exact gamLtR D S.finsuppStrictBound S.δ0 q0 u _ hs.ne hu3 (hs.off 0 1 (by decide)) hsum S.small
    S.subgroupEquivIdentity hF h2 (fun g h g' hg hh hg' => (hPowEqMatrix g h g' hg hh hg').1) hN.2.2 hR0Impl hm hJ1 hJ0Impl hX

theorem swapEqR {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (subalgebraInProof_4 E1Impl : F) (R : Γ)
    (h01Impl : w (u 0) = w (u 1)) (h0 : isUnitIffEval w u subalgebraInProof_4 = R) (hs : isUnitIffEval w u (subalgebraInProof_4 + E1Impl) < R) :
    isUnitIffEval w (u ∘ swap 0 1) E1Impl = R := by
  have key : ∀ (v : Fin 4 → F) (E : F),
      isUnitIffEval w v E = (w (∏ i, v i) ^ 2 * w E ^ 7 / w (v 0)) ^ 7 := by
    intro v E
    rw [isUnitIffEval, map_div₀, map_mul, map_pow, map_pow]
  have hlt : w (subalgebraInProof_4 + E1Impl) < w subalgebraInProof_4 := by
    by_contra hgeImpl
    have hle : w subalgebraInProof_4 ≤ w (subalgebraInProof_4 + E1Impl) := not_lt.mp hgeImpl
    refine absurd hs (not_lt.mpr ?_)
    rw [← h0, key, key, div_eq_mul_inv, div_eq_mul_inv]
    exact pow_le_pow_left' (mul_le_mul_left
      (mul_le_mul_right (pow_le_pow_left' hle 7) _) _) 7
  have hE : w E1Impl = w subalgebraInProof_4 := by
    have h1 : w (E1Impl - -subalgebraInProof_4) < w (-subalgebraInProof_4) := by
      rw [sub_neg_eq_add, add_comm, w.map_neg]
      exact hlt
    rw [w.map_eq_of_sub_lt h1, w.map_neg]
  have hp : ∏ i, (u ∘ swap 0 1) i = ∏ i, u i := Equiv.prod_comp (swap 0 1) u
  have h10Impl : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by
    rw [Function.comp_apply, swap_apply_left]
  rw [← h0, key, key, hp, h10Impl, hE, h01Impl]


theorem oneMemI {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (hz : pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u) (h0 : 0 ∈ I) : 1 ∈ I := by
  have hs : SubMatrixRelEqCases D u := hS.2.1
  have hu := ltOfLeOfNeLeSupEq D u S.finsuppStrictBound hs hz (ltOfLeOfNeLeSupLt hS)
  have hN := zeroLtIffNeZeroIff D u S.finsuppStrictBound hs hz hu
  have hS' := mapOfNatAlgebraMap_2 hS (swap 0 1)
  have hz' : pairedWronskianRatio D S.finsuppStrictBound (u ∘ swap 0 1) < maxWronskianRatio D S.finsuppStrictBound (u ∘ swap 0 1) := by
    rw [nonnegativeIdentity_27, leAntisymmUnfoldEq_3]
    exact hz
  have hs' : SubMatrixRelEqCases D (u ∘ swap 0 1) := hS'.2.1
  have hu' := ltOfLeOfNeLeSupEq D _ S.finsuppStrictBound hs' hz' (ltOfLeOfNeLeSupLt hS')
  have hN' := zeroLtIffNeZeroIff D _ S.finsuppStrictBound hs' hz' hu'
  have hJImpl := maxNonnegativeStrictBound hS hz hu hN
  have hsy := hS.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  have hCardLeR : dEqAdd D S.finsuppStrictBound S.δ0 (u ∘ swap 0 1) = dEqAdd D S.finsuppStrictBound S.δ0 u := hsy.2.1 (swap 0 1)
  have hJ' : maxNonnegative D S.finsuppStrictBound S.δ0 (u ∘ swap 0 1) ^ 14 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [← hCardLeR]
    exact maxNonnegativeStrictBound hS' hz' hu' hN'
  have hP := gamStrictBound_4 hS hz hu hN hJImpl hJ'
  have hE0 : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ ⇑(1 : Perm (Fin 4))) (gam_3 D S.δ0 q0 u / u 0) :=
    Or.inl ⟨hN, rfl⟩
  have n0 : isUnitIffEval S.finsuppStrictBound u (gam_3 D S.δ0 q0 u / u 0) = dEqAdd D S.finsuppStrictBound S.δ0 u :=
    (neZeroIffExistsNotMem hS 1 _ hE0).1 (by simpa using h0)
  have hE1 : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ ⇑(swap (0 : Fin 4) 1))
      (gam_3 D S.δ0 q0 (u ∘ swap 0 1) / u 1) := Or.inl ⟨hN', rfl⟩
  have n1 := swapEqR S.finsuppStrictBound u _ _ _ ((hu 0).trans (hu 1).symm) n0 hP
  by_contra h1
  have := (neZeroIffExistsNotMem hS (swap 0 1) _ hE1).2 (by simpa using h1)
  exact (ne_of_lt this) n1


def univSup_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  Finset.univ.sup fun k : Fin 4 => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)

theorem withZeroNeZeroIffExistsEq_4 {γ γ' : Γ} (h0 : γ ≠ 0) (h0Impl : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ')
    (ho : primrecSucc γ = primrecSucc γ') : γ = γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0Impl
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem zeroLtIffH0Lt {γ γ' : Γ} (h0Impl : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') : γ < γ' := by
  by_cases h0 : γ = 0
  · rw [h0]
    exact zero_lt_iff.mpr h0Impl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0Impl
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl hl)

theorem h0LtOfLeOfLtLt {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ < γ') (ho : primrecSucc γ = primrecSucc γ') :
    logLeNatAbs γ < logLeNatAbs γ' := by
  have h0Impl : γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0Impl
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases Prod.Lex.lt_iff.mp hxy with h1 | ⟨_, h1⟩
  · exact h1
  · exact absurd ho (ne_of_lt h1)

theorem aEqB_142 {a b : Γ} (h : a ^ 7 = b ^ 7) : a = b := by
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h

theorem aLtB_15 {A N a b t : Γ} (hA : A ≠ 0) (hN : N ≠ 0) (hb : b ≠ 0)
    (ht : t < 1) (h : (A * a ^ 7 / N) ^ 7 ≤ t ^ 49 * (A * b ^ 7 / N) ^ 7) : a < b := by
  by_contra hab
  rw [not_lt] at hab
  have hX : (A * b ^ 7 / N) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero hA (pow_ne_zero _ hb)) hN)
  have h1 : (A * b ^ 7 / N) ^ 7 ≤ (A * a ^ 7 / N) ^ 7 := by
    gcongr
    exact zero_le
  have h2 : t ^ 49 * (A * b ^ 7 / N) ^ 7 < (A * b ^ 7 / N) ^ 7 := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hX) (pow_lt_one₀ zero_le ht (by norm_num))
  exact lt_irrefl _ (lt_of_le_of_lt h1 (lt_of_le_of_lt h h2))

theorem primrecSuccLtProd {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (σ : Perm (Fin 4)) (E : F) (hE : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E) (hk : σ 0 ∈ I) :
    (∀ d, primrecSucc (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
      ∃ c : K, S.finsuppStrictBound ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
        S.finsuppStrictBound ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) := by
  have hA := mapOfNatAlgebraMap_2 hS σ
  have hB := (neZeroIffExistsNotMem hS σ E hE).1 hk
  obtain ⟨hL, hs, hb, rEqZero, hf, hT, -, -⟩ := hS
  have hSBound_9 : SubMatrixRelEqCases D (u ∘ σ) := hA.2.1
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have withTopInProof_4 := hL.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 h2 S.subgroupEquivIdentity rEqZero
  have hR0Impl : dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := withTopInProof_4.1
  have hprodImpl : ∀ ρ : Perm (Fin 4), ∏ i, (u ∘ ρ) i = ∏ i, u i := fun ρ => Equiv.prod_comp ρ u
  set f := (∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) with eNNReal_17
  have hBf : S.finsuppStrictBound f ^ 7 = dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [← hB]
    unfold isUnitIffEval
    rw [hprodImpl]
    rfl
  have hValueEqZero_26 : S.finsuppStrictBound f ≠ 0 := fun h => hR0Impl (by rw [← hBf, h, zero_pow (by norm_num)])
  have hu : ∀ i, u i ≠ 0 := hs.ne
  have hAevalDistinct_2 : E ≠ 0 := by
    rintro rfl
    exact hValueEqZero_26 (by simp [f])
  have key : ∀ d, S.w d f = S.finsuppStrictBound f := by
    intro d
    have hvImpl := (hT.2 (σ 0) d).1 hk
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        GamEquivCondition D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := by
      by_contra hNeInProof
      unfold normedFieldEqNorm at hvImpl
      rw [dif_neg hNeInProof] at hvImpl
      exact hR0Impl hvImpl.symm
    unfold normedFieldEqNorm at hvImpl
    rw [dif_pos hex] at hvImpl
    obtain ⟨hc0, hMulLeJ⟩ := hex.choose_spec
    set π := hex.choose.1 with hπ
    set E' := hex.choose.2 with hEImpl
    have hv' : S.w d ((∏ i, u i) ^ 2 * E' ^ 7 / u (σ 0)) ^ 7 = dEqAdd D S.finsuppStrictBound S.δ0 u := by
      rw [← hvImpl]
      unfold isUnitIffEval
      rw [hprodImpl, Function.comp_apply, hc0]
    have hρ : (σ⁻¹ * π) 0 = 0 := by
      simp [Perm.mul_apply, hc0]
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * π) = u ∘ π := by
      ext i
      simp
    have hFactorialBound := hL.2.2.2.2.1 K F D (u ∘ σ) hSBound_9 S q0 q hb rEqZero hf d (σ⁻¹ * π) E E' hρ hE
      (by rw [hcomp]; exact hMulLeJ)
    rw [withTopInProof_4.2.1 σ, ← hBf] at hFactorialBound
    unfold isUnitIffEval at hFactorialBound
    rw [hprodImpl, Function.comp_apply] at hFactorialBound
    have hEqImpl : S.w d E' = S.w d E := by
      by_cases hEE : E = E'
      · rw [hEE]
      have hlt0 : S.finsuppStrictBound (E - E') < S.finsuppStrictBound E := by
        refine aLtB_15 (A := S.finsuppStrictBound ((∏ i, u i) ^ 2)) (N := S.finsuppStrictBound (u (σ 0)))
          (t := S.finsuppStrictBound 2) ?_ ?_ ?_ h2 ?_
        · exact (S.finsuppStrictBound.ne_zero_iff).mpr (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr
            fun i _ => hu i))
        · exact (S.finsuppStrictBound.ne_zero_iff).mpr (hu _)
        · exact (S.finsuppStrictBound.ne_zero_iff).mpr hAevalDistinct_2
        · simpa only [f, map_div₀, map_mul, map_pow] using hFactorialBound
      have hl : logLeNatAbs (S.w d (E - E')) < logLeNatAbs (S.w d E) := by
        rw [S.size, S.size]
        exact h0LtOfLeOfLtLt ((S.finsuppStrictBound.ne_zero_iff).mpr (sub_ne_zero.mpr hEE)) hlt0
          (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
      have hlt := zeroLtIffH0Lt ((S.w d).ne_zero_iff.mpr hAevalDistinct_2) hl
      exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
    have h1 : S.w d f = S.w d ((∏ i, u i) ^ 2 * E' ^ 7 / u (σ 0)) := by
      simp only [f, map_div₀, map_mul, map_pow, hEqImpl]
    rw [h1]
    exact aEqB_142 (hv'.trans hBf.symm)
  have subgroupZMod_3 : ∀ d, primrecSucc (S.w d f) = 0 := fun d => by rw [key d, S.hPrimrecSuccEqZero]
  refine ⟨subgroupZMod_3, ?_⟩
  obtain ⟨ρ, hρ⟩ := S.scale f
  have kInProof : algebraMap K F ρ ≠ 0 := fun h => hValueEqZero_26 (by rw [hρ, h, map_zero])
  have hg : ∀ d, S.w d (f / algebraMap K F ρ) ≤ 1 := by
    intro d
    have hd : S.w d (algebraMap K F ρ) = S.w d f := by
      rw [key d]
      refine withZeroNeZeroIffExistsEq_4 ((S.w d).ne_zero_iff.mpr kInProof) hValueEqZero_26 ?_ ?_
      · rw [S.size, hρ]
      · rw [S.const, S.hPrimrecSuccEqZero]
    rw [map_div₀, hd, div_self (by rw [key d]; exact hValueEqZero_26)]
  obtain ⟨c, hc⟩ := S.regular _ hg
  refine ⟨ρ * c, ?_⟩
  have he : f - algebraMap K F (ρ * c) =
      algebraMap K F ρ * (f / algebraMap K F ρ - algebraMap K F c) := by
    rw [map_mul]
    field_simp
  rw [he, map_mul, ← hρ]
  have := mul_lt_mul_of_pos_left hc (zero_lt_iff.mpr hValueEqZero_26)
  simpa using this

theorem primrecSuccBound_6 {γ γ' : Γ} (h0 : γ ≠ 0) (h : γ ≤ γ') (hl : logLeNatAbs γ = logLeNatAbs γ') :
    primrecSucc γ' ≤ primrecSucc γ := by
  have h0Impl : γ' ≠ 0 := fun e => h0 (le_zero_iff.mp (e ▸ h))
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0Impl
  have hx : x ≤ y := WithZero.coe_le_coe.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := hx
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · exact neg_le_neg h

theorem existsExistsMemEqSupUniv_12 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (d : S.Dir) :
    ∃ a, maxCoordinateValuation (S.w d) u = S.w d (u a) ∧ maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u a) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  refine ⟨a, ha, le_antisymm (Finset.sup_le fun k _ => ?_)
    (Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ a))⟩
  have hk : u k / u a ≠ 0 := div_ne_zero (hu k) (hu a)
  have h1 : S.w d (u k / u a) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr (hu a))), ← ha]
    exact Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ k)
  have h2 := valueNonpos_15 ((S.w d).ne_zero_iff.mpr hk) h1
  rw [S.size] at h2
  have h3 := aLeOne (S.finsuppStrictBound.ne_zero_iff.mpr hk) h2 (S.hPrimrecSuccEqZero _)
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr (hu a)))] at h3

theorem primrecSuccNonneg_52 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (i j : Fin 4) (h : pp D S.finsuppStrictBound u i j = maxWronskianRatio D S.finsuppStrictBound u) (d : S.Dir) :
    0 ≤ primrecSucc (pp D (S.w d) u i j) := by
  have hs : SubMatrixRelEqCases D u := hS.2.1
  have hE : maxWronskianRatio D (S.w d) u ≤ maxWronskianRatio D S.finsuppStrictBound u := hS.2.2.2.2.2.2.2 d
  have hle : pp D (S.w d) u i j ≤ pp D S.finsuppStrictBound u i j := by
    rw [h]
    exact le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (i, j))) hE
  obtain ⟨a, ha, ha0⟩ := existsExistsMemEqSupUniv_12 S u hs.ne d
  have e1 : pp D (S.w d) u i j = S.w d (u i * u j * subringIdentity D (u i / u j) ^ 7 / u a ^ 2) := by
    rw [pp, ha, map_div₀, map_pow (S.w d) (u a)]
  have e0 : pp D S.finsuppStrictBound u i j = S.finsuppStrictBound (u i * u j * subringIdentity D (u i / u j) ^ 7 / u a ^ 2) := by
    rw [pp, ha0, map_div₀, map_pow S.finsuppStrictBound (u a)]
  by_cases hz : pp D (S.w d) u i j = 0
  · rw [hz]
    simp [primrecSucc]
  · have := primrecSuccBound_6 hz hle (by rw [e1, e0, S.size])
    rwa [e0, S.hPrimrecSuccEqZero] at this

theorem powBoundInProof_1774 {N a t M R x : Γ} (hN : N ≠ 0) (hx : x ≤ t * (N * M) ^ 2)
    (hM : a * M ^ 7 / N ≤ R) :
    ((N * N * a * N) ^ 2 * (x / (N * N ^ 2)) ^ 7 / N) ^ 7 ≤ t ^ 49 * R ^ 14 := by
  have e : ((N * N * a * N) ^ 2 * (t * (N * M) ^ 2 / (N * N ^ 2)) ^ 7 / N) ^ 7 =
      t ^ 49 * (a * M ^ 7 / N) ^ 14 := by
    field_simp
  refine le_trans ?_ (le_trans e.le (mul_le_mul_right (pow_le_pow_left' hM 14) _))
  simp only [div_eq_mul_inv]
  exact pow_le_pow_left' (mul_le_mul_left (mul_le_mul_right
    (pow_le_pow_left' (mul_le_mul_left hx _) 7) _) _) 7

theorem maxLeR {N a R x y : Γ} (hx : a * x ^ 7 / N ≤ R) (hy : a * y ^ 7 / N ≤ R) :
    a * max x y ^ 7 / N ≤ R := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem maxIdentity_102 (f : Fin 4 → Fin 4 → Γ) (hf : ∀ i j, f i j = f j i) (τ : Perm (Fin 4)) :
    ∃ j : Fin 3, max (f (τ 0) (τ 1)) (f (τ 2) (τ 3)) =
      max (f (swap 1 j.succ 0) (swap 1 j.succ 1)) (f (swap 1 j.succ 2) (swap 1 j.succ 3)) := by
  have key : ∀ a b c d : Fin 4, [a, b, c, d].Nodup → ∃ j : Fin 3,
      (s(a, b) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(c, d) = s(swap 1 j.succ 2, swap 1 j.succ 3)) ∨
      (s(c, d) = s(swap 1 j.succ 0, swap 1 j.succ 1) ∧
        s(a, b) = s(swap 1 j.succ 2, swap 1 j.succ 3)) := by
    decide
  have hs : ∀ a b c d : Fin 4, s(a, b) = s(c, d) → f a b = f c d := by
    intro a b c d h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hf _ _
  have hn : [τ 0, τ 1, τ 2, τ 3].Nodup :=
    List.Nodup.map τ.injective (show [(0 : Fin 4), 1, 2, 3].Nodup by decide)
  obtain ⟨j, h | h⟩ := key (τ 0) (τ 1) (τ 2) (τ 3) hn
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2]⟩
  · exact ⟨j, by rw [hs _ _ _ _ h.1, hs _ _ _ _ h.2, max_comm]⟩

theorem maxIdentitySwap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (h : NonnegativeMaxNonnegativeCondition D w (u ∘ σ)) :
    NonnegativeMaxNonnegativeCondition D w u := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := maxIdentity_102 (pp D w u) (unfoldSubringIdentityEq_4 D w u) (σ * swap 1 i.succ)
  refine ⟨j, ?_⟩
  have e1 : toFunInvFun i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) := rfl
  have e2 : toFunInvFun j u = u ∘ ⇑(swap 1 j.succ) := rfl
  rw [e1, leAntisymmUnfoldEq_3, pairedWronskianRatio, unfoldArithmeticEq, unfoldArithmeticEq, hj] at hi
  rw [e2, pairedWronskianRatio, unfoldArithmeticEq, unfoldArithmeticEq]
  exact hi

theorem swapLeMax {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hvImpl : ∀ i, v i ≠ 0)
    (h0 : w (v 0) = maxCoordinateValuation w v) (h1 : w (v 1) = maxCoordinateValuation w v) (h3 : w (v 3) = maxCoordinateValuation w v)
    (hk : w (v 1 ^ 2 * prodMemF D δ q v + v 0 ^ 2 * prodMemF D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * subringIdentity D (v 2 / v 3) * gam D v) ≤
      w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * subringIdentity D (v 2 / v 3))) ^ 2) :
    w ((∏ i, v i) ^ 2 * (prodMemF D δ q v / v 0 + v 0 * prodMemF D δ q (v ∘ swap 0 1) / v 1 ^ 2 -
      subringIdentity D (v 2 / v 3) * gam D v / v 1) ^ 7 / v 0) ^ 7 ≤
      w 2 ^ 49 * max (maxWronskianRatio D w v) (univSup_12 D w δ v) ^ 14 := by
  have hN : maxCoordinateValuation w v ≠ 0 := h0 ▸ w.ne_zero_iff.mpr (hvImpl 0)
  have ha : w (v 2) ≤ maxCoordinateValuation w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  have hP : w (∏ i, v i) = maxCoordinateValuation w v * maxCoordinateValuation w v * w (v 2) * maxCoordinateValuation w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have hpp : ∀ i j, pp D w v i j ≤ max (maxWronskianRatio D w v) (univSup_12 D w δ v) := fun i j =>
    le_max_of_le_left (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ (i, j)))
  have hjk : ∀ k, matrixIdentityEqToP D w δ (v ∘ swap 0 k) ≤ max (maxWronskianRatio D w v) (univSup_12 D w δ v) := fun k =>
    le_max_of_le_right (Finset.le_sup (f := fun k : Fin 4 => matrixIdentityEqToP D w δ (v ∘ Equiv.swap 0 k))
      (Finset.mem_univ k))
  have hom : ∀ i, w (v 2) ≤ w (v i) →
      w (v 2) * w (subringIdentity D (v i / v 3)) ^ 7 / maxCoordinateValuation w v ≤ max (maxWronskianRatio D w v) (univSup_12 D w δ v) := by
    intro i hi
    refine le_trans ?_ (hpp i 3)
    have e : pp D w v i 3 = w (v i) * w (subringIdentity D (v i / v 3)) ^ 7 / maxCoordinateValuation w v := by
      rw [pp, map_mul, map_mul, map_pow, h3]
      field_simp
    rw [e, div_eq_mul_inv _ (maxCoordinateValuation w v), div_eq_mul_inv _ (maxCoordinateValuation w v)]
    exact mul_le_mul_left (mul_le_mul_left hi _) _
  have hjj : ∀ (k : Fin 4) (g : F), (v ∘ swap 0 k) 1 = g → (v ∘ swap 0 k) 2 = v 2 →
      (v ∘ swap 0 k) 3 = v 3 → w (v 2) * w (jjImpl D δ (g / v 3) (v 2 / v 3)) ^ 7 / maxCoordinateValuation w v ≤
        max (maxWronskianRatio D w v) (univSup_12 D w δ v) := by
    intro k g e1 e2 e3Impl
    refine le_trans (le_of_eq ?_) (hjk k)
    have hp : ∏ i, (v ∘ swap 0 k) i = ∏ i, v i := Equiv.prod_comp (swap 0 k) v
    rw [matrixIdentityEqToP, leAntisymmUnfoldEq_2, hp, e1, e2, e3Impl, map_mul, map_pow, hP]
    field_simp
  have starIdentitySubEqAddNeg := hom 0 (h0 ▸ ha)
  have oneMemPow := hom 1 (h1 ▸ ha)
  have powBoundInProof := hom 2 le_rfl
  have j1Impl := hjj 0 (v 1) rfl rfl rfl
  have j0Impl := hjj 1 (v 0) rfl rfl rfl
  have hM := maxLeR (maxLeR (maxLeR j1Impl (maxLeR oneMemPow powBoundInProof))
    (maxLeR j0Impl (maxLeR starIdentitySubEqAddNeg powBoundInProof))) powBoundInProof
  rw [map_mul, h0, h1, h3, ← mul_max, ← mul_max] at hk
  have e : prodMemF D δ q v / v 0 + v 0 * prodMemF D δ q (v ∘ swap 0 1) / v 1 ^ 2 -
      subringIdentity D (v 2 / v 3) * gam D v / v 1 =
      (v 1 ^ 2 * prodMemF D δ q v + v 0 ^ 2 * prodMemF D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * subringIdentity D (v 2 / v 3) * gam D v) / (v 0 * v 1 ^ 2) := by
    have := hvImpl 0
    have := hvImpl 1
    field_simp
  rw [e, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_pow, hP, h0, h1]
  exact powBoundInProof_1774 hN hk hM

theorem swapLePow {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (hz : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) (σ : Perm (Fin 4))
    (h0 : S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u) (h1 : S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u)
    (h3 : S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u) :
    S.finsuppStrictBound ((∏ i, u i) ^ 2 * (prodMemF D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0) * prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
      subringIdentity D (u (σ 2) / u (σ 3)) * gam D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
      S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have hs : SubMatrixRelEqCases D u := hS.2.1
  have hs' : SubMatrixRelEqCases D (u ∘ σ) := by
    obtain ⟨i, j, hij⟩ := hs.atTopAlgebraMap
    exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩
  have hN := (leAntisymmUnfoldEq_2 S.finsuppStrictBound u σ).symm
  have hsy := hS.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  have hkeyImpl : CenterInvariant := hS.1.1.2.2.1
  have hk := (hkeyImpl K F D (u ∘ σ) hs' S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1 (h3.trans hN)).2
  have hb := swapLeMax D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) hs'.ne (h0.trans hN) (h1.trans hN)
    (h3.trans hN) hk
  have hR : dEqAdd D S.finsuppStrictBound S.δ0 u =
      max (maxWronskianRatio D S.finsuppStrictBound (u ∘ σ)) (univSup_12 D S.finsuppStrictBound S.δ0 (u ∘ σ)) ^ 14 := by
    rw [← hsy.2.1 σ, dEqAdd, dite_eq_right fun h => hz (maxIdentitySwap D S.finsuppStrictBound u σ h)]
    rfl
  have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hR, ← hp]
  exact hb

def PermCondition_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : DualNumberInProof 2 K F D) (q0 : F → F) (I : Set (Fin 4)) : Prop :=
  ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u ∧
  (∀ (σ : Perm (Fin 4)) E, GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E →
    (σ 0 ∈ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E = dEqAdd D S.finsuppStrictBound S.δ0 u) ∧
      (σ 0 ∉ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E < dEqAdd D S.finsuppStrictBound S.δ0 u)) ∧
  (∀ (σ : Perm (Fin 4)) E, GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
    (∀ d, primrecSucc (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
      ∃ c : K, S.finsuppStrictBound ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
        S.finsuppStrictBound ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) ∧
  (∀ i j, pp D S.finsuppStrictBound u i j = maxWronskianRatio D S.finsuppStrictBound u → ∀ d, 0 ≤ primrecSucc (pp D (S.w d) u i j)) ∧
  (∀ σ : Perm (Fin 4), S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u →
    S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u →
    S.finsuppStrictBound ((∏ i, u i) ^ 2 * (prodMemF D S.δ0 q0 (u ∘ σ) / u (σ 0) +
      u (σ 0) * prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
      subringIdentity D (u (σ 2) / u (σ 3)) * gam D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
      S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u) ∧
  univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u

structure Choice {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : DualNumberInProof 2 K F D) (q0 : F → F) (I : Set (Fin 4)) where
  σ : Fin 4 → Perm (Fin 4)
  E : Fin 4 → F
  c : Fin 4 → K
  fix : ∀ k, σ k 0 = k
  neZeroIffExists_5 : ∀ k, GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ k) (E k)
  coeffEqSupport : ∀ k ∈ I, S.finsuppStrictBound ((∏ i, u i) ^ 2 * E k ^ 7 / u k - algebraMap K F (c k)) <
    S.finsuppStrictBound ((∏ i, u i) ^ 2 * E k ^ 7 / u k)

def linearIndependentGtSubmodule {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) : Γ :=
  maxWronskianRatio D w u ^ 4 * maxCoordinateValuation w u ^ 16
theorem choiceInProof {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (hM : PermCondition_3 u S q0 I) : Nonempty (Choice u S q0 I) := by
  have hN := (hS.1.2.2.2.1 K F D u hS.2.1 S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1).1
  choose σ E hfix hnuImpl using hN
  have hc : ∀ k, ∃ c : K, k ∈ I →
      S.finsuppStrictBound ((∏ i, u i) ^ 2 * E k ^ 7 / u k - algebraMap K F c) <
        S.finsuppStrictBound ((∏ i, u i) ^ 2 * E k ^ 7 / u k) := by
    intro k
    by_cases hk : k ∈ I
    · obtain ⟨c, hc⟩ := (hM.2.2.1 (σ k) (E k) (hnuImpl k) (by rw [hfix k]; exact hk)).2
      rw [hfix k] at hc
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using hc
  exact ⟨⟨σ, E, c, hfix, hnuImpl, hc⟩⟩

def NeZeroIffExistsCondition_2 {F : Type} [Field F] (W : Valuation F Γ) (c T : Γ) (x : F) : Prop :=
  W x ^ 7 * c ≤ T

theorem unfoldLeTotal {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : NeZeroIffExistsCondition_2 W c T x) (hy : NeZeroIffExistsCondition_2 W c T y) :
    NeZeroIffExistsCondition_2 W c T (x + y) := by
  unfold NeZeroIffExistsCondition_2 at *
  rcases le_total (W x) (W y) with h | h
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact le_trans (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx

theorem unfoldValuation {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x : F}
    (hx : NeZeroIffExistsCondition_2 W c T x) : NeZeroIffExistsCondition_2 W c T (-x) := by
  unfold NeZeroIffExistsCondition_2 at *
  rwa [Valuation.map_neg]

theorem subEqAddNegUnfoldValuation {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : NeZeroIffExistsCondition_2 W c T x) (hy : NeZeroIffExistsCondition_2 W c T y) :
    NeZeroIffExistsCondition_2 W c T (x - y) := by
  rw [sub_eq_add_neg]
  exact unfoldLeTotal hx (unfoldValuation hy)

theorem powLtT_2 {F : Type} [Field F] {W : Valuation F Γ} {c t T : Γ} {x : F}
    (ht : t < 1) (hT : T ≠ 0) (h : NeZeroIffExistsCondition_2 W c (t ^ 7 * T) x) : W x ^ 7 * c < T :=
  lt_of_le_of_lt h (mul_lt_of_lt_one_left (zero_lt_iff.mpr hT)
    (pow_lt_one₀ zero_le ht (by norm_num)))

theorem powLtT {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : W x ^ 7 * c < T) (hy : W y ^ 7 * c < T) : W (x + y) ^ 7 * c < T := by
  rcases le_total (W x) (W y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le h le_rfl)) 7) le_rfl) hy
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left₀ zero_le
      ((W.map_add x y).trans (max_le le_rfl h)) 7) le_rfl) hx

theorem powLtT_4 {F : Type} [Field F] {W : Valuation F Γ} {c T : Γ} {x y : F}
    (hx : W x ^ 7 * c < T) (hy : W y ^ 7 * c < T) : W (x - y) ^ 7 * c < T := by
  rw [sub_eq_add_neg]
  exact powLtT hx (by rwa [Valuation.map_neg])

theorem leOfPowLePowLeftZeroLe {F : Type} [Field F] (W : Valuation F Γ) {P Z hPowIdentity_18 ul : F} {N t e : Γ}
    (hN : N ≠ 0) (hNIdentity_2 : W hPowIdentity_18 = N) (hul : W ul ≤ N)
    (h : W (P ^ 2 * Z ^ 7 / hPowIdentity_18) ^ 7 ≤ t ^ 49 * e ^ 14) :
    NeZeroIffExistsCondition_2 W (W P ^ 2) (t ^ 7 * (e ^ 2 * N ^ 8)) (ul * Z) := by
  have h1 : W P ^ 2 * W Z ^ 7 / N ≤ t ^ 7 * e ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    have e7Impl : (t ^ 7 * e ^ 2) ^ 7 = t ^ 49 * e ^ 14 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [e7Impl]
    rwa [map_div₀, map_mul, map_pow, map_pow, hNIdentity_2] at h
  have h2 : W P ^ 2 * W Z ^ 7 ≤ t ^ 7 * e ^ 2 * N :=
    (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  unfold NeZeroIffExistsCondition_2
  calc W (ul * Z) ^ 7 * W P ^ 2 = W ul ^ 7 * (W P ^ 2 * W Z ^ 7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z ^ 7)]
    _ ≤ N ^ 7 * (t ^ 7 * e ^ 2 * N) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hul 7) h2
    _ = t ^ 7 * (e ^ 2 * N ^ 8) := by rw [pow_succ N 7]; ac_rfl

theorem powStrictBound_108 {F : Type} [Field F] (W : Valuation F Γ) {P Z hPowIdentity_18 ul : F} {N e : Γ}
    (hN : N ≠ 0) (he : e ≠ 0) (hNIdentity_2 : W hPowIdentity_18 = N) (hul : W ul < N)
    (h : W (P ^ 2 * Z ^ 7 / hPowIdentity_18) ^ 7 ≤ e ^ 14) :
    W (ul * Z) ^ 7 * W P ^ 2 < e ^ 2 * N ^ 8 := by
  have h1 : W P ^ 2 * W Z ^ 7 / N ≤ e ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) zero_le ?_
    rw [← pow_mul]
    rwa [map_div₀, map_mul, map_pow, map_pow, hNIdentity_2] at h
  have h2 : W P ^ 2 * W Z ^ 7 ≤ e ^ 2 * N := (div_le_iff₀ (zero_lt_iff.mpr hN)).mp h1
  calc W (ul * Z) ^ 7 * W P ^ 2 = W ul ^ 7 * (W P ^ 2 * W Z ^ 7) := by
        rw [map_mul, mul_pow, mul_assoc, mul_comm (W Z ^ 7)]
    _ ≤ W ul ^ 7 * (e ^ 2 * N) := mul_le_mul' le_rfl h2
    _ < N ^ 7 * (e ^ 2 * N) := mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ hul zero_le (by norm_num))
        (zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he) hN))
    _ = e ^ 2 * N ^ 8 := by rw [pow_succ N 7]; ac_rfl

theorem submoduleLePow_22 {t e N submoduleInProof_12 a b arithmeticActionDistBound ub : Γ} (ha : arithmeticActionDistBound * a ^ 7 ≤ e * N)
    (hb : ub * b ^ 7 ≤ e * N) (hPa : submoduleInProof_12 ≤ N ^ 3 * arithmeticActionDistBound) (hPb : submoduleInProof_12 ≤ N ^ 3 * ub) :
    (t * a * b) ^ 7 * submoduleInProof_12 ^ 2 ≤ t ^ 7 * (e ^ 2 * N ^ 8) := by
  calc (t * a * b) ^ 7 * submoduleInProof_12 ^ 2 = t ^ 7 * (a ^ 7 * b ^ 7 * (submoduleInProof_12 * submoduleInProof_12)) := by
        rw [mul_pow, mul_pow, pow_two]; ac_rfl
    _ ≤ t ^ 7 * (a ^ 7 * b ^ 7 * (N ^ 3 * arithmeticActionDistBound * (N ^ 3 * ub))) := by gcongr
    _ = t ^ 7 * (N ^ 3 * N ^ 3 * ((arithmeticActionDistBound * a ^ 7) * (ub * b ^ 7))) := by ac_rfl
    _ ≤ t ^ 7 * (N ^ 3 * N ^ 3 * ((e * N) * (e * N))) := by gcongr
    _ = t ^ 7 * (e ^ 2 * N ^ 8) := by
        rw [pow_two, show N ^ 8 = N ^ 3 * N ^ 3 * N * N by
          rw [← pow_add, ← pow_succ, ← pow_succ]]
        ac_rfl

theorem subringIdentityIdentity_149 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem subringIdentityLeMul_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (W : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a : Fin 4)
    (ha : W (u a) = maxCoordinateValuation W u) :
    ∃ A : Fin 4 → F, (∀ i j, subringIdentity D (u i / u j) = A i - A j) ∧
      ∀ i, W (u i) * W (A i) ^ 7 ≤ maxWronskianRatio D W u * maxCoordinateValuation W u := by
  refine ⟨fun i => subringIdentity D (u i / u a), fun i j => ?_, fun i => ?_⟩
  · simp only [subringIdentityIdentity_149 D (hu _) (hu _)]
    ring
  · have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D W u c.1 c.2)
      (Finset.mem_univ (i, a))
    change pp D W u i a ≤ maxWronskianRatio D W u at h
    have hN : maxCoordinateValuation W u ≠ 0 := ha ▸ W.ne_zero_iff.mpr (hu a)
    rw [Arithmetic.LevelSeven.pp, map_mul, map_mul, map_pow, ha,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))] at h
    have h' : (W (u i) * W (subringIdentity D (u i / u a)) ^ 7) * maxCoordinateValuation W u ≤
        (maxWronskianRatio D W u * maxCoordinateValuation W u) * maxCoordinateValuation W u := by
      calc _ = W (u i) * maxCoordinateValuation W u * W (subringIdentity D (u i / u a)) ^ 7 := by ac_rfl
        _ ≤ maxWronskianRatio D W u * maxCoordinateValuation W u ^ 2 := h
        _ = _ := by rw [pow_two]; ac_rfl
    exact le_of_mul_le_mul_right h' (zero_lt_iff.mpr hN)

theorem prodLePow_9 {F : Type} [Field F] (W : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    W (∏ k, u k) ≤ maxCoordinateValuation W u ^ 3 * W (u i) := by
  have hle : ∀ k, W (u k) ≤ maxCoordinateValuation W u := fun k =>
    Finset.le_sup (f := fun k => W (u k)) (Finset.mem_univ k)
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i), map_mul, map_prod, mul_comm]
  refine mul_le_mul' ?_ le_rfl
  calc _ ≤ maxCoordinateValuation W u ^ (Finset.univ.erase i).card :=
        Finset.prod_le_pow_card _ _ _ fun k _ => hle k
    _ = _ := by rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; simp

theorem powIdentity_860 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F} {I : Set (Fin 4)}
    (hM : PermCondition_3 u S q0 I) : dEqAdd D S.finsuppStrictBound S.δ0 u = maxWronskianRatio D S.finsuppStrictBound u ^ 14 := by
  rw [Arithmetic.LevelSeven.dEqAdd, dite_eq_right_iff.mpr fun h => absurd h hM.1]
  exact congrArg (· ^ 14) (max_eq_left hM.2.2.2.2.2)

theorem notSwapSucc_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {u : Fin 4 → F} (hz : ¬ NonnegativeMaxNonnegativeCondition D w u)
    (σ : Perm (Fin 4)) (i : Fin 3) : ¬ CondSuccCondition D w (toFunInvFun i (u ∘ σ)) := by
  intro hN
  apply hz
  apply maxIdentitySwap D w u (σ * swap 1 i.succ)
  refine ⟨0, ?_⟩
  have e : toFunInvFun 0 (u ∘ ⇑(σ * swap 1 i.succ)) = toFunInvFun i (u ∘ σ) := by
    funext j
    simp [toFunInvFun]
  rw [e, leAntisymmUnfoldEq_3]
  have h := hN.1
  rwa [show toFunInvFun i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) from rfl, leAntisymmUnfoldEq_3] at h

theorem prodLePow_10 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (hz : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) (C : Choice u S q0 I) (σ : Perm (Fin 4)) (k : Fin 4)
    (hk : σ 0 = k) (hb : S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u) :
    S.finsuppStrictBound ((∏ i, u i) ^ 2 * (C.E k - prodMemF D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k) ^ 7 ≤
      S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have hs : SubMatrixRelEqCases D u := hS.2.1
  have hsvImpl : SubMatrixRelEqCases D (u ∘ C.σ k) := by
    obtain ⟨i, j, hij⟩ := hs.atTopAlgebraMap
    exact ⟨(Equiv.sum_comp (C.σ k) u).trans hs.eq, fun i => hs.ne _,
      fun i j h => hs.off _ _ ((C.σ k).injective.ne h), (C.σ k).symm i, (C.σ k).symm j,
      by simpa using hij⟩
  have hN := (hS.1.2.2.2.1 K F D (u ∘ C.σ k) hsvImpl S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity
    hS.2.2.2.1).2 (C.E k) (C.neZeroIffExists_5 k)
  have hρ : ((C.σ k)⁻¹ * σ) 0 = 0 := by
    rw [Perm.mul_apply, hk, Perm.inv_eq_iff_eq]
    exact (C.fix k).symm
  have hvImpl : (u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹ * σ) = u ∘ σ := by
    funext i
    simp
  have hE : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 ((u ∘ C.σ k) ∘ ⇑((C.σ k)⁻¹ * σ))
      (prodMemF D S.δ0 q0 (u ∘ σ) / u k) := by
    rw [hvImpl]
    refine Or.inr ⟨notSwapSucc_2 hz σ, Or.inl ⟨?_, ?_⟩⟩
    · rw [leAntisymmUnfoldEq_2]
      simpa [hk] using hb
    · simp [hk]
  have h := hN.2 _ _ hρ hE
  have hsy := hS.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  rw [hsy.2.1 (C.σ k)] at h
  unfold Arithmetic.LevelSeven.isUnitIffEval at h
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h

theorem prodLePow_16 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {I : Set (Fin 4)} (hM : PermCondition_3 u S q0 I) (C : Choice u S q0 I) (k : Fin 4) :
    S.finsuppStrictBound ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) ^ 7 ≤ maxWronskianRatio D S.finsuppStrictBound u ^ 14 := by
  have h := hM.2.1 (C.σ k) (C.E k) (C.neZeroIffExists_5 k)
  have h' : isUnitIffEval S.finsuppStrictBound (u ∘ C.σ k) (C.E k) ≤ dEqAdd D S.finsuppStrictBound S.δ0 u := by
    by_cases hk : C.σ k 0 ∈ I
    · exact (h.1 hk).le
    · exact (h.2 hk).le
  rw [powIdentity_860 hM] at h'
  unfold Arithmetic.LevelSeven.isUnitIffEval at h'
  simpa only [Function.comp_apply, Equiv.prod_comp, C.fix k] using h'

theorem neZeroIffPowIdentity {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (hM : PermCondition_3 u S q0 I) (C : Choice u S q0 I) {A : Fin 4 → F}
    (hA : ∀ i j, subringIdentity D (u i / u j) = A i - A j) (σ : Perm (Fin 4)) (k l m j : Fin 4)
    (h0 : σ 0 = k) (h1 : σ 1 = l) (h2 : σ 2 = m) (h3 : σ 3 = j)
    (bkImpl : S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u) (fromBlocksIdentity : S.finsuppStrictBound (u l) = maxCoordinateValuation S.finsuppStrictBound u)
    (bjImpl : S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u) :
    NeZeroIffExistsCondition_2 S.finsuppStrictBound (S.finsuppStrictBound (∏ i, u i) ^ 2)
      (S.finsuppStrictBound 2 ^ 7 * (maxWronskianRatio D S.finsuppStrictBound u ^ 2 * maxCoordinateValuation S.finsuppStrictBound u ^ 8))
      (u l * C.E k + u k * C.E l - (A m - A j) * (A k - A l + A m - A j)) := by
  have hs : SubMatrixRelEqCases D u := hS.2.1
  have hN : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := bkImpl ▸ S.finsuppStrictBound.ne_zero_iff.mpr (hs.ne k)
  have hR := powIdentity_860 hM
  have hle : ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have hY := hM.2.2.2.2.1 σ (by rw [h0]; exact bkImpl) (by rw [h1]; exact fromBlocksIdentity)
    (by rw [h3]; exact bjImpl)
  have d1 := prodLePow_10 hS hM.1 C σ k h0 bkImpl
  have d2 := prodLePow_10 hS hM.1 C (σ * swap 0 1) l
    (by rw [Perm.mul_apply, swap_apply_left, h1]) fromBlocksIdentity
  have hc : prodMemF D S.δ0 q0 (u ∘ ⇑(σ * swap 0 1 : Perm (Fin 4))) =
      prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [hR] at hY d1 d2
  rw [hc] at d2
  rw [h0, h1, h2, h3] at hY
  have hg : gam D (u ∘ σ) = A k - A l + (A m - A j) := by
    simp only [gam, Function.comp_apply, h0, h1, h2, h3, hA]
  have e : u l * C.E k + u k * C.E l - (A m - A j) * (A k - A l + A m - A j) =
      u l * (prodMemF D S.δ0 q0 (u ∘ σ) / u k + u k * prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
        subringIdentity D (u m / u j) * gam D (u ∘ σ) / u l) +
      u l * (C.E k - prodMemF D S.δ0 q0 (u ∘ σ) / u k) +
      u k * (C.E l - prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) := by
    rw [hg, hA m j]
    have := hs.ne k
    have := hs.ne l
    field_simp
    ring
  rw [e]
  exact unfoldLeTotal (unfoldLeTotal
    (leOfPowLePowLeftZeroLe S.finsuppStrictBound hN bkImpl (hle l) hY) (leOfPowLePowLeftZeroLe S.finsuppStrictBound hN bkImpl (hle l) d1))
    (leOfPowLePowLeftZeroLe S.finsuppStrictBound hN fromBlocksIdentity (hle k) d2)

theorem prodStrictBound_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (W : Valuation F Γ) (u : Fin 4 → F) {x : F}
    (h : W x ^ 7 * W (∏ i, u i) ^ 2 < maxWronskianRatio D W u ^ 2 * maxCoordinateValuation W u ^ 8) :
    W x ^ 14 * W (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D W u := by
  have e1 : W x ^ 14 * W (∏ i, u i) ^ 4 = (W x ^ 7 * W (∏ i, u i) ^ 2) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have e2 : linearIndependentGtSubmodule D W u = (maxWronskianRatio D W u ^ 2 * maxCoordinateValuation W u ^ 8) ^ 2 := by
    rw [linearIndependentGtSubmodule, mul_pow, ← pow_mul, ← pow_mul]
  rw [e1, e2]
  exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem gamStrictBound_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (hM : PermCondition_3 u S q0 I) (C : Choice u S q0 I) :
    S.finsuppStrictBound (gam D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u),
      u k * C.E k) ^ 14 * S.finsuppStrictBound (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D S.finsuppStrictBound u := by
  have hs : SubMatrixRelEqCases D u := hS.2.1
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.finsuppStrictBound (u k))
  have ha' : S.finsuppStrictBound (u a) = maxCoordinateValuation S.finsuppStrictBound u := ha.symm
  obtain ⟨A, hA, hAb⟩ := subringIdentityLeMul_3 D S.finsuppStrictBound u hs.ne a ha'
  have hN : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := ha' ▸ S.finsuppStrictBound.ne_zero_iff.mpr (hs.ne a)
  have hle : ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ i)
  have he : maxWronskianRatio D S.finsuppStrictBound u ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hs.atTopAlgebraMap
    have hom : subringIdentity D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (hs.ne i) (hs.ne j))
    have hpp : pp D S.finsuppStrictBound u i j ≠ 0 := by
      rw [Arithmetic.LevelSeven.pp]
      exact div_ne_zero (S.finsuppStrictBound.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j))
        (pow_ne_zero _ hom))) (pow_ne_zero _ hN)
    intro h0
    apply hpp
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.finsuppStrictBound u i j ≤ maxWronskianRatio D S.finsuppStrictBound u at h
    rw [h0] at h
    exact le_antisymm h zero_le
  have hT : maxWronskianRatio D S.finsuppStrictBound u ^ 2 * maxCoordinateValuation S.finsuppStrictBound u ^ 8 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)
  have ht : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hQ : ∀ i j, NeZeroIffExistsCondition_2 S.finsuppStrictBound (S.finsuppStrictBound (∏ i, u i) ^ 2)
      (S.finsuppStrictBound 2 ^ 7 * (maxWronskianRatio D S.finsuppStrictBound u ^ 2 * maxCoordinateValuation S.finsuppStrictBound u ^ 8)) (2 * A i * A j) := fun i j => by
    unfold NeZeroIffExistsCondition_2
    rw [map_mul, map_mul]
    exact submoduleLePow_22 (hAb i) (hAb j) (prodLePow_9 _ _ i) (prodLePow_9 _ _ j)
  have hgam : gam D u = A 0 - A 1 + (A 2 - A 3) := by
    simp only [gam, hA]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hs.eq
    rwa [Fin.sum_univ_four] at this
  apply prodStrictBound_2
  rw [hgam]
  by_cases h4 : ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u
  · rw [Finset.filter_true_of_mem (fun i _ => h4 i), Fin.sum_univ_four]
    have p1 := neZeroIffPowIdentity hS hM C hA 1 0 1 2 3 rfl rfl rfl rfl (h4 0) (h4 1) (h4 3)
    have p2 := neZeroIffPowIdentity hS hM C hA (swap 1 2) 0 2 1 3 (by decide) (by decide)
      (by decide) (by decide) (h4 0) (h4 2) (h4 3)
    have p3Impl := neZeroIffPowIdentity hS hM C hA (swap 1 3 * swap 2 3) 0 3 1 2 (by decide)
      (by decide) (by decide) (by decide) (h4 0) (h4 3) (h4 2)
    have primrecGtPair := neZeroIffPowIdentity hS hM C hA (swap 0 1 * swap 1 2) 1 2 0 3 (by decide)
      (by decide) (by decide) (by decide) (h4 1) (h4 2) (h4 3)
    have primrecGt := neZeroIffPowIdentity hS hM C hA (swap 0 1 * swap 1 3 * swap 2 3) 1 3 0 2
      (by decide) (by decide) (by decide) (by decide) (h4 1) (h4 3) (h4 2)
    have mulVecAddMulVecSmul := neZeroIffPowIdentity hS hM C hA (swap 0 2 * swap 1 3) 2 3 0 1 (by decide)
      (by decide) (by decide) (by decide) (h4 2) (h4 3) (h4 1)
    have key : (A 0 - A 1 + (A 2 - A 3)) ^ 2 +
        (u 0 * C.E 0 + u 1 * C.E 1 + u 2 * C.E 2 + u 3 * C.E 3) =
        (-(2 * A 0 * A 0) - 2 * A 0 * A 1 - 2 * A 0 * A 1 + 2 * A 0 * A 2 + 2 * A 0 * A 2
         + 2 * A 0 * A 3 + 2 * A 0 * A 3 - 2 * A 1 * A 1 + 2 * A 1 * A 2 + 2 * A 1 * A 2
         + 2 * A 1 * A 3 + 2 * A 1 * A 3 - 2 * A 2 * A 2 - 2 * A 2 * A 3 - 2 * A 2 * A 3
         - 2 * A 3 * A 3) - (
        (u 1 * C.E 0 + u 0 * C.E 1
          - (A 2 - A 3) * (A 0 - A 1 + A 2 - A 3)) +
        (u 2 * C.E 0 + u 0 * C.E 2
          - (A 1 - A 3) * (A 0 - A 2 + A 1 - A 3)) +
        (u 3 * C.E 0 + u 0 * C.E 3
          - (A 1 - A 2) * (A 0 - A 3 + A 1 - A 2)) +
        (u 2 * C.E 1 + u 1 * C.E 2
          - (A 0 - A 3) * (A 1 - A 2 + A 0 - A 3)) +
        (u 3 * C.E 1 + u 1 * C.E 3
          - (A 0 - A 2) * (A 1 - A 3 + A 0 - A 2)) +
        (u 3 * C.E 2 + u 2 * C.E 3
          - (A 0 - A 1) * (A 2 - A 3 + A 0 - A 1))) := by
      linear_combination (C.E 0 + C.E 1 + C.E 2 + C.E 3) * hsum
    rw [key]
    refine powLtT_2 ht hT ?_
    repeat' (with_reducible (first
      | exact hQ _ _
      | assumption
      | apply unfoldLeTotal
      | apply subEqAddNegUnfoldValuation
      | apply unfoldValuation))
  · push Not at h4
    obtain ⟨m, hm⟩ := h4
    have hm' : S.finsuppStrictBound (u m) < maxCoordinateValuation S.finsuppStrictBound u := lt_of_le_of_ne (hle m) hm
    set ρ : Perm (Fin 4) := swap 3 m with hMaxSqrtEqMax
    have hLe_69 : ρ 3 = m := swap_apply_left 3 m
    have factorialBound : ∀ i, i ≠ 3 → S.finsuppStrictBound (u (ρ i)) = maxCoordinateValuation S.finsuppStrictBound u := fun i hi =>
      ltOfLeOfNeLeSupLt hS m (ρ i) (fun h => hi (ρ.injective (h ▸ hLe_69).symm)) hm'
    have b0Impl := factorialBound 0 (by decide)
    have b1Impl := factorialBound 1 (by decide)
    have b2Impl := factorialBound 2 (by decide)
    have hMBound : S.finsuppStrictBound (u (ρ 3)) < maxCoordinateValuation S.finsuppStrictBound u := hLe_69 ▸ hm'
    have hf : ∑ k ∈ Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u), u k * C.E k =
        u (ρ 0) * C.E (ρ 0) + u (ρ 1) * C.E (ρ 1) + u (ρ 2) * C.E (ρ 2) := by
      rw [Finset.sum_filter, ← Equiv.sum_comp ρ, Fin.sum_univ_four]
      simp only [b0Impl, b1Impl, b2Impl, ite_true, hMBound.ne, ite_false, add_zero]
    rw [hf]
    have hsr : u (ρ 0) + u (ρ 1) + u (ρ 2) + u (ρ 3) = 0 := by
      have := Equiv.sum_comp ρ u
      rw [hs.eq] at this
      simpa only [Fin.sum_univ_four] using this
    have hG : A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 + A 3 ^ 2 =
        A (ρ 0) ^ 2 + A (ρ 1) ^ 2 + A (ρ 2) ^ 2 + A (ρ 3) ^ 2 := by
      have := Equiv.sum_comp ρ (fun i => A i ^ 2)
      simp only [Fin.sum_univ_four] at this
      exact this.symm
    have p1 := neZeroIffPowIdentity hS hM C hA (ρ * swap 2 3) (ρ 0) (ρ 1) (ρ 3) (ρ 2)
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 1 = 1))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 2 3 : Perm (Fin 4)) 3 = 2))
      b0Impl b1Impl b2Impl
    have p2 := neZeroIffPowIdentity hS hM C hA (ρ * (swap 1 2 * swap 2 3)) (ρ 0) (ρ 2) (ρ 3)
      (ρ 1)
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 0))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 1))
      b0Impl b2Impl b1Impl
    have p3Impl := neZeroIffPowIdentity hS hM C hA (ρ * (swap 0 1 * swap 1 2 * swap 2 3)) (ρ 1)
      (ρ 2) (ρ 3) (ρ 0)
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 1))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3))
      (congrArg ρ (by decide : (swap 0 1 * swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 0))
      b1Impl b2Impl b0Impl
    have key : (A 0 - A 1 + (A 2 - A 3)) ^ 2 +
        (u (ρ 0) * C.E (ρ 0) + u (ρ 1) * C.E (ρ 1) + u (ρ 2) * C.E (ρ 2)) =
        ((-(2 * A 0 * A 1) + 2 * A 0 * A 2 - 2 * A 0 * A 3 - 2 * A 1 * A 2 + 2 * A 1 * A 3
          - 2 * A 2 * A 3) +
        (2 * A (ρ 0) * A (ρ 1) - 2 * A (ρ 1) * A (ρ 2) + 2 * A (ρ 1) * A (ρ 3)
          + 2 * A (ρ 2) * A (ρ 3)
         + 2 * A (ρ 2) * A (ρ 3) - 2 * A (ρ 3) * A (ρ 3)) - (
        (u (ρ 1) * C.E (ρ 0) + u (ρ 0) * C.E (ρ 1)
          - (A (ρ 3) - A (ρ 2)) * (A (ρ 0) - A (ρ 1) + A (ρ 3) - A (ρ 2))) +
        (u (ρ 2) * C.E (ρ 0) + u (ρ 0) * C.E (ρ 2)
          - (A (ρ 3) - A (ρ 1)) * (A (ρ 0) - A (ρ 2) + A (ρ 3) - A (ρ 1))) +
        (u (ρ 2) * C.E (ρ 1) + u (ρ 1) * C.E (ρ 2)
          - (A (ρ 3) - A (ρ 0)) * (A (ρ 1) - A (ρ 2) + A (ρ 3) - A (ρ 0))))) -
        (u (ρ 3) * C.E (ρ 0) + u (ρ 3) * C.E (ρ 1) + u (ρ 3) * C.E (ρ 2)) := by
      linear_combination hG + (C.E (ρ 0) + C.E (ρ 1) + C.E (ρ 2)) * hsr
    rw [key]
    refine powLtT_4 (powLtT_2 ht hT ?_) ?_
    · repeat' (with_reducible (first
        | exact hQ _ _
        | assumption
        | apply unfoldLeTotal
        | apply subEqAddNegUnfoldValuation
        | apply unfoldValuation))
    · exact powLtT (powLtT
        (powStrictBound_108 S.finsuppStrictBound hN he b0Impl hMBound (prodLePow_16 hM C _))
        (powStrictBound_108 S.finsuppStrictBound hN he b1Impl hMBound (prodLePow_16 hM C _)))
        (powStrictBound_108 S.finsuppStrictBound hN he b2Impl hMBound (prodLePow_16 hM C _))

theorem mulEqAdd_172 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem primrecSuccIdentity_181 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem powEqMul_99 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero =>
    simp [logLeNatAbs]
    rfl
  | succ n ih =>
    rw [pow_succ, mulEqAdd_172 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem primrecSuccIdentity_233 {a : Γ} (ha : a ≠ 0) (n : ℕ) : primrecSucc (a ^ n) = n * primrecSucc a := by
  induction n with
  | zero =>
    simp [primrecSucc]
    rfl
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_181 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem subIdentity_336 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  have h := mulEqAdd_172 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem leAntisymmZeroLeLe_2 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem withZeroNeZeroIffExistsLt_11 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : primrecSucc a = primrecSucc b) (h : a < b) :
    logLeNatAbs a < logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  rcases (Prod.Lex.lt_iff).mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)

theorem aLtB_14 {a b : Γ} (hb : b ≠ 0) (h : logLeNatAbs a < logLeNatAbs b) : a < b := by
  rcases lt_or_ge a b with h' | h'
  · exact h'
  · exact absurd (leAntisymmZeroLeLe_2 hb h') (not_le.mpr h)

theorem subEqZeroNeZeroIffEq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {x y : F} (h : S.finsuppStrictBound (x - y) < S.finsuppStrictBound x)
    (d : S.Dir) : S.w d x = S.w d y := by
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  have hl := withZeroNeZeroIffExistsLt_11 ((S.finsuppStrictBound).ne_zero_iff.mpr hxy) ((S.finsuppStrictBound).ne_zero_iff.mpr hx)
    (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h
  rw [← S.size d, ← S.size d] at hl
  have hlt : S.w d (x - y) < S.w d x := by
    rcases lt_or_ge (S.w d (x - y)) (S.w d x) with h' | h'
    · exact h'
    · exact absurd (leAntisymmZeroLeLe_2 ((S.w d).ne_zero_iff.mpr hx) h') (not_le.mpr hl)
  have e : y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]

theorem bDistinct_4 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    c ≠ d →
      ((((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
        (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0)))) ∨
      ((((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 2 ∧ d = 1) ∨ (c = 1 ∧ d = 2))) ∨
        (((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0)))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem nDistinct_6 (k l m : Fin 4) : ∃ n : Fin 4, n ≠ k ∧ n ≠ l ∧ n ≠ m := by
  have h : (({k, l, m} : Finset (Fin 4))ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    have := Finset.card_le_three (a := k) (b := l) (c := m)
    simp only [Fintype.card_fin]
    omega
  obtain ⟨n, hn⟩ := h
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  exact ⟨n, hn⟩

theorem existsPerm_4 (k l m : Fin 4) (existsDenCast : k ≠ l) (injRingHom : k ≠ m) (hlm : l ≠ m) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 3 = m := by
  obtain ⟨n, hnk, hnl, hnm⟩ := nDistinct_6 k l m
  have hf : Function.Injective (![k, l, n, m] : Fin 4 → Fin 4) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hf), rfl, rfl, rfl⟩

theorem nonnegativeIdentity_22 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    ∃ i : Fin 3, pairedWronskianRatio D w (u ∘ τ) = pairedWronskianRatio D w (toFunInvFun i u) := by
  have t0 : toFunInvFun 0 u = u := by
    funext x
    simp [toFunInvFun]
  have t1 : ∀ j, toFunInvFun 1 u j = u ((swap (1 : Fin 4) 2) j) := fun j => rfl
  have t2 : ∀ j, toFunInvFun 2 u j = u ((swap (1 : Fin 4) 3) j) := fun j => rfl
  have e : ∀ v : Fin 4 → F, pairedWronskianRatio D w v = max (pp D w v 0 1) (pp D w v 2 3) := fun v => rfl
  have hτ : ∀ i j, i ≠ j → τ i ≠ τ j := fun i j h e => h (τ.injective e)
  have h := bDistinct_4 (τ 0) (τ 1) (τ 2) (τ 3) (hτ 0 1 (by decide)) (hτ 0 2 (by decide))
    (hτ 0 3 (by decide)) (hτ 1 2 (by decide)) (hτ 1 3 (by decide)) (hτ 2 3 (by decide))
  have s1 : (swap (1 : Fin 4) 2) 0 = 0 ∧ (swap (1 : Fin 4) 2) 1 = 2 ∧ (swap (1 : Fin 4) 2) 2 = 1 ∧
      (swap (1 : Fin 4) 2) 3 = 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have s2 : (swap (1 : Fin 4) 3) 0 = 0 ∧ (swap (1 : Fin 4) 3) 1 = 3 ∧ (swap (1 : Fin 4) 3) 2 = 2 ∧
      (swap (1 : Fin 4) 3) 3 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [swap_apply_def]
  have valuationLtOne_3 : ∀ v : Fin 4 → F, ∀ a b c d : Fin 4, ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      pp D w v a b = pp D w v c d := by
    rintro v a b c d (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact unfoldSubringIdentityEq_4 D w v _ _
  have n1 : pairedWronskianRatio D w (toFunInvFun 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [e, show toFunInvFun 1 u = u ∘ swap (1 : Fin 4) 2 from rfl, unfoldArithmeticEq, unfoldArithmeticEq, s1.1, s1.2.1,
      s1.2.2.1, s1.2.2.2]
  have n2Impl : pairedWronskianRatio D w (toFunInvFun 2 u) = max (pp D w u 0 3) (pp D w u 2 1) := by
    rw [e, show toFunInvFun 2 u = u ∘ swap (1 : Fin 4) 3 from rfl, unfoldArithmeticEq, unfoldArithmeticEq, s2.1, s2.2.1,
      s2.2.2.1, s2.2.2.2]
  have n0 : pairedWronskianRatio D w (toFunInvFun 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [t0]
    rfl
  have oneLtValuation : pairedWronskianRatio D w (u ∘ τ) = max (pp D w u (τ 0) (τ 1)) (pp D w u (τ 2) (τ 3)) := by
    rw [e, unfoldArithmeticEq, unfoldArithmeticEq]
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨0, by rw [oneLtValuation, n0, valuationLtOne_3 u _ _ _ _ h1, valuationLtOne_3 u _ _ _ _ h2]⟩
  · exact ⟨0, by rw [oneLtValuation, n0, valuationLtOne_3 u _ _ _ _ h1, valuationLtOne_3 u _ _ _ _ h2, max_comm]⟩
  · exact ⟨1, by rw [oneLtValuation, n1, valuationLtOne_3 u _ _ _ _ h1, valuationLtOne_3 u _ _ _ _ h2]⟩
  · exact ⟨1, by rw [oneLtValuation, n1, valuationLtOne_3 u _ _ _ _ h1, valuationLtOne_3 u _ _ _ _ h2, max_comm]⟩
  · exact ⟨2, by rw [oneLtValuation, n2Impl, valuationLtOne_3 u _ _ _ _ h1, valuationLtOne_3 u _ _ _ _ h2]⟩
  · exact ⟨2, by rw [oneLtValuation, n2Impl, valuationLtOne_3 u _ _ _ _ h1, valuationLtOne_3 u _ _ _ _ h2, max_comm]⟩

theorem notNonnegativeIdentity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ NonnegativeMaxNonnegativeCondition D w u)
    (τ : Perm (Fin 4)) : ¬ CondSuccCondition D w (u ∘ τ) := by
  rintro ⟨h, -⟩
  obtain ⟨i, hi⟩ := nonnegativeIdentity_22 D w u τ
  rw [hi, leAntisymmUnfoldEq_3] at h
  exact hz ⟨i, h⟩

theorem notSwapSucc {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ NonnegativeMaxNonnegativeCondition D w u)
    (τ : Perm (Fin 4)) (i : Fin 3) : ¬ CondSuccCondition D w (toFunInvFun i (u ∘ τ)) :=
  notNonnegativeIdentity D w u hz (τ * swap 1 i.succ)

theorem powStrictBound_126 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {x y z t P o g e N : F}
    (hP : P = x * y * z * t) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0) (he : e ≠ 0)
    (hN : N ≠ 0) (hom : S.finsuppStrictBound (x * y * o ^ 7) ≤ S.finsuppStrictBound e * S.finsuppStrictBound N ^ 2)
    (hg : S.finsuppStrictBound g ^ 28 * S.finsuppStrictBound P ^ 4 < S.finsuppStrictBound e ^ 4 * S.finsuppStrictBound N ^ 16) (integerInProof_16 : S.finsuppStrictBound z = S.finsuppStrictBound N) :
    S.finsuppStrictBound (P ^ 2 * (o * g / z) ^ 7 / t) < S.finsuppStrictBound (e ^ 2) := by
  have hpos : 0 < S.finsuppStrictBound (e ^ 2) := zero_lt_iff.mpr ((S.finsuppStrictBound).ne_zero_iff.mpr (pow_ne_zero _ he))
  by_cases ho : o = 0
  · simpa [ho] using hpos
  by_cases hg0 : g = 0
  · simpa [hg0] using hpos
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hz) ht
  have wxImpl : S.finsuppStrictBound x ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hx
  have wyImpl : S.finsuppStrictBound y ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hy
  have wz : S.finsuppStrictBound z ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hz
  have wt : S.finsuppStrictBound t ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr ht
  have mvPolynomialAddBound : S.finsuppStrictBound e ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr he
  have hNMembership_2 : S.finsuppStrictBound N ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hN
  have wo : S.finsuppStrictBound o ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr ho
  have matrixInProof_104 : S.finsuppStrictBound g ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hg0
  have mvPolynomialInProof_57 : S.finsuppStrictBound P ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hP0
  have h1 := leAntisymmZeroLeLe_2 (by simp [wxImpl, wyImpl, wo]) hom
  have h2 := withZeroNeZeroIffExistsLt_11 (by simp [matrixInProof_104, mvPolynomialInProof_57]) (by simp [mvPolynomialAddBound, hNMembership_2])
    (by rw [← map_pow, ← map_pow, ← map_mul, ← map_pow, ← map_pow, ← map_mul, S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hg
  have h3 : logLeNatAbs (S.finsuppStrictBound P) = logLeNatAbs (S.finsuppStrictBound x) + logLeNatAbs (S.finsuppStrictBound y) + logLeNatAbs (S.finsuppStrictBound z) + logLeNatAbs (S.finsuppStrictBound t) := by
    rw [hP, map_mul, map_mul, map_mul, mulEqAdd_172 (by simp [wxImpl, wyImpl, wz]) wt,
      mulEqAdd_172 (by simp [wxImpl, wyImpl]) wz, mulEqAdd_172 wxImpl wyImpl]
  apply aLtB_14 (by simp [mvPolynomialAddBound])
  simp only [map_mul, map_div₀, map_pow] at h1 ⊢
  rw [integerInProof_16] at h3 ⊢
  simp (disch := simp [*]) only [mulEqAdd_172, powEqMul_99, subIdentity_336]
    at h1 h2 h3 ⊢
  push_cast at h1 h2 h3 ⊢
  linarith

theorem eDistinct {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {u : Fin 4 → F} (hs : SubMatrixRelEqCases D u) :
    ∃ e : F, e ≠ 0 ∧ maxWronskianRatio D S.finsuppStrictBound u = S.finsuppStrictBound e ∧ ∃ a, maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u a) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.finsuppStrictBound (u k))
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
  have hna : maxCoordinateValuation S.finsuppStrictBound u = S.finsuppStrictBound (u a) := ha
  have hep : maxWronskianRatio D S.finsuppStrictBound u = S.finsuppStrictBound (u c.1 * u c.2 * subringIdentity D (u c.1 / u c.2) ^ 7 / u a ^ 2) := by
    have e1 : maxWronskianRatio D S.finsuppStrictBound u = pp D S.finsuppStrictBound u c.1 c.2 := hc
    rw [e1, pp, hna, map_div₀, map_pow]
  refine ⟨_, ?_, hep, a, hna⟩
  intro h0
  obtain ⟨i, j, hij⟩ := hs.atTopAlgebraMap
  have hle : pp D S.finsuppStrictBound u i j ≤ maxWronskianRatio D S.finsuppStrictBound u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2) (Finset.mem_univ (i, j))
  rw [hep, h0, map_zero, le_zero_iff, pp, div_eq_zero_iff] at hle
  have hq : u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  rcases hle with h | h
  · rw [(S.finsuppStrictBound).zero_iff] at h
    simp [subringIdentity, hs.ne, hij, hq] at h
  · rw [hna, pow_eq_zero_iff (by norm_num), (S.finsuppStrictBound).zero_iff] at h
    exact hs.ne a h

theorem subringIdentityLePow_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b : Fin 4) :
    w (u a * u b * subringIdentity D (u a / u b) ^ 7) ≤ maxWronskianRatio D w u * maxCoordinateValuation w u ^ 2 := by
  have hle : pp D w u a b ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  have hN : 0 < maxCoordinateValuation w u ^ 2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.mpr (w.ne_zero_iff.mpr (hu a))) ?_) 2
    exact Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ a)
  rw [pp, div_le_iff₀ hN] at hle
  exact hle

theorem subringIdentityIdentity_176 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  unfold subringIdentity
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem gamIdentity_48 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (σ : Perm (Fin 4)) :
    gam D (u ∘ σ) = gam D u + 2 * subringIdentity D (u (σ 0) / u 0) + 2 * subringIdentity D (u (σ 2) / u 2) := by
  have hsum : ∑ i, subringIdentity D (u (σ i)) = ∑ i, subringIdentity D (u i) := Equiv.sum_comp σ (fun i => subringIdentity D (u i))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [gam, Function.comp_apply]
  rw [subringIdentityIdentity_176 D (hu _) (hu _), subringIdentityIdentity_176 D (hu _) (hu _),
    subringIdentityIdentity_176 D (hu _) (hu _), subringIdentityIdentity_176 D (hu _) (hu _),
    subringIdentityIdentity_176 D (hu _) (hu _), subringIdentityIdentity_176 D (hu _) (hu _)]
  linear_combination (-1 : F) * hsum

theorem powStrictBound_104 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {a b c d o e N P : F}
    (hP : P = a * b * c * d) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hN : N ≠ 0) (hom : S.finsuppStrictBound (a * b * o ^ 7) ≤ S.finsuppStrictBound e * S.finsuppStrictBound N ^ 2) (cardInProof_126 : S.finsuppStrictBound c ≤ S.finsuppStrictBound N)
    (hDLeN : S.finsuppStrictBound d ≤ S.finsuppStrictBound N) (h2 : S.finsuppStrictBound 2 < 1) :
    S.finsuppStrictBound (2 * o) ^ 28 * S.finsuppStrictBound P ^ 4 < S.finsuppStrictBound (e ^ 4 * N ^ 16) := by
  have hpos : 0 < S.finsuppStrictBound (e ^ 4 * N ^ 16) :=
    zero_lt_iff.mpr ((S.finsuppStrictBound).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hN)))
  by_cases ho : 2 * o = 0
  · rw [ho, map_zero, zero_pow (by norm_num), zero_mul]
    exact hpos
  have memComplSingletonIff : (2 : F) ≠ 0 := left_ne_zero_of_mul ho
  have ho' : o ≠ 0 := right_ne_zero_of_mul ho
  have hP0 : P ≠ 0 := by
    rw [hP]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  have expInProof_15 : S.finsuppStrictBound a ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr ha
  have wbImpl : S.finsuppStrictBound b ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hb
  have analyticAtEqDet : S.finsuppStrictBound c ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hc
  have wd : S.finsuppStrictBound d ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hd
  have mvPolynomialAddBound : S.finsuppStrictBound e ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr he
  have hNMembership_2 : S.finsuppStrictBound N ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hN
  have wo : S.finsuppStrictBound o ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr ho'
  have w2Impl : S.finsuppStrictBound 2 ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr memComplSingletonIff
  have mvPolynomialInProof_57 : S.finsuppStrictBound P ≠ 0 := (S.finsuppStrictBound).ne_zero_iff.mpr hP0
  have h1 := leAntisymmZeroLeLe_2 (by simp [expInProof_15, wbImpl, wo]) hom
  have hc1 := leAntisymmZeroLeLe_2 analyticAtEqDet cardInProof_126
  have hd1Impl := leAntisymmZeroLeLe_2 wd hDLeN
  have h21 : logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have := withZeroNeZeroIffExistsLt_11 w2Impl one_ne_zero (by rw [S.hPrimrecSuccEqZero, ← map_one S.finsuppStrictBound, S.hPrimrecSuccEqZero]) h2
    have l1 : logLeNatAbs (1 : Γ) = 0 := by
      simp [logLeNatAbs]
      rfl
    rwa [l1] at this
  have h3 : logLeNatAbs (S.finsuppStrictBound P) = logLeNatAbs (S.finsuppStrictBound a) + logLeNatAbs (S.finsuppStrictBound b) + logLeNatAbs (S.finsuppStrictBound c) + logLeNatAbs (S.finsuppStrictBound d) := by
    rw [hP, map_mul, map_mul, map_mul, mulEqAdd_172 (by simp [expInProof_15, wbImpl, analyticAtEqDet]) wd,
      mulEqAdd_172 (by simp [expInProof_15, wbImpl]) analyticAtEqDet, mulEqAdd_172 expInProof_15 wbImpl]
  apply aLtB_14 (by simp [mvPolynomialAddBound, hNMembership_2])
  simp only [map_mul, map_pow] at h1 ⊢
  simp (disch := simp [*]) only [mulEqAdd_172, powEqMul_99] at h1 ⊢
  push_cast at h1 ⊢
  nlinarith

theorem powLtS {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {c s : Γ}
    (hx : w x ^ 28 * c < s) (hy : w y ^ 28 * c < s) : w (x + y) ^ 28 * c < s := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hx
  · exact lt_of_le_of_lt (mul_le_mul' (pow_le_pow_left' h 28) le_rfl) hy

theorem powBoundInProof_1711 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hz : ¬ NonnegativeMaxNonnegativeCondition D w u) :
    maxWronskianRatio D w u ^ 14 ≤ dEqAdd D w δ u := by
  unfold dEqAdd
  simp only [hz, ↓reduceDIte]
  exact pow_le_pow_left' (le_max_left _ _) 14

theorem gamStrictBound_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (hg : S.finsuppStrictBound (gam D u) ^ 28 * S.finsuppStrictBound (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D S.finsuppStrictBound u ∨ gam D u = 0)
    (σ : Perm (Fin 4)) : S.finsuppStrictBound (gam D (u ∘ σ)) ^ 28 * S.finsuppStrictBound (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D S.finsuppStrictBound u := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨e, he, hep, a, hna⟩ := eDistinct S hs
  have hPowIdentity_401 : linearIndependentGtSubmodule D S.finsuppStrictBound u = S.finsuppStrictBound (e ^ 4 * u a ^ 16) := by
    rw [linearIndependentGtSubmodule, hep, hna, map_mul, map_pow, map_pow]
  have hpos : 0 < S.finsuppStrictBound (e ^ 4 * u a ^ 16) :=
    zero_lt_iff.mpr ((S.finsuppStrictBound).ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ (hu a))))
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have le : ∀ k, S.finsuppStrictBound (u k) ≤ S.finsuppStrictBound (u a) := fun k =>
    hna ▸ Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ k)
  have two : ∀ b c : Fin 4,
      S.finsuppStrictBound (2 * subringIdentity D (u b / u c)) ^ 28 * S.finsuppStrictBound (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D S.finsuppStrictBound u := by
    intro b c
    rw [hPowIdentity_401]
    by_cases hbc : b = c
    · subst hbc
      rw [div_self (hu b)]
      have : subringIdentity D (1 : F) = 0 := by simp [subringIdentity]
      rw [this, mul_zero, map_zero, zero_pow (by norm_num), zero_mul]
      exact hpos
    obtain ⟨m, hmb, hmcImpl, -⟩ := nDistinct_6 b c b
    obtain ⟨τ, h0, h1, -⟩ := existsPerm_4 b c m hbc (Ne.symm hmb) (Ne.symm hmcImpl)
    have hP : ∏ i, u i = u b * u c * u (τ 2) * u (τ 3) := by
      rw [← Equiv.prod_comp τ u, Fin.prod_univ_four, h0, h1]
    have hom := subringIdentityLePow_3 D S.finsuppStrictBound u hu b c
    rw [hep, hna] at hom
    exact powStrictBound_104 S hP (hu _) (hu _) (hu _) (hu _) he (hu a) hom (le _) (le _) h2
  rw [gamIdentity_48 D u hu σ]
  refine powLtS S.finsuppStrictBound (powLtS S.finsuppStrictBound ?_ (two _ _)) (two _ _)
  rcases hg with hg | hg
  · exact hg
  · rw [hg, map_zero, zero_pow (by norm_num), zero_mul, hPowIdentity_401]
    exact hpos

theorem primrecSuccEqZero_38 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I) (hM : PermCondition_3 u S q0 I)
    (hsmImpl : ∀ σ : Perm (Fin 4),
      S.finsuppStrictBound (gam D (u ∘ σ)) ^ 28 * S.finsuppStrictBound (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D S.finsuppStrictBound u)
    {k l : Fin 4} (hk : k ∈ I) (hkN : S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u) (hGLeLamIdentity : S.finsuppStrictBound (u l) = maxCoordinateValuation S.finsuppStrictBound u)
    (existsDenCast : k ≠ l) : l ∈ I ∧ ∀ d, primrecSucc (S.w d (u k / u l)) = 0 := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, hR, -, hK, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := eDistinct S hs
  have le : ∀ j, S.finsuppStrictBound (u j) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun j =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ j)
  obtain ⟨m, hmkImpl, hml, hmN⟩ : ∃ m, m ≠ k ∧ m ≠ l ∧ S.finsuppStrictBound (u m) = maxCoordinateValuation S.finsuppStrictBound u := by
    obtain ⟨a, hak, halImpl, -⟩ := nDistinct_6 k l k
    obtain ⟨b, hbkImpl, hbl, hba⟩ := nDistinct_6 k l a
    by_cases ha : S.finsuppStrictBound (u a) = maxCoordinateValuation S.finsuppStrictBound u
    · exact ⟨a, hak, halImpl, ha⟩
    · exact ⟨b, hbkImpl, hbl, ltOfLeOfNeLeSupLt hS a b (Ne.symm hba) (lt_of_le_of_ne (le a) ha)⟩
  obtain ⟨σ, h0, h1, h3⟩ := existsPerm_4 k l m existsDenCast (Ne.symm hmkImpl) (Ne.symm hml)
  set σ' : Perm (Fin 4) := σ * swap 0 1 with hσ'
  have etaleInProof_2 : u ∘ ⇑σ' = u ∘ σ ∘ swap 0 1 := by
    rw [hσ', Perm.coe_mul]
  have h0Impl : σ' 0 = l := by
    rw [hσ', Perm.mul_apply, swap_apply_left, h1]
  set P := ∏ i, u i with hPdef
  have subringInProof_502 : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  set AlgebraicIndependentCardCondition := prodMemF D S.δ0 q0 (u ∘ σ) / u k with iteratedDerivInProof_2
  set dualNumber := prodMemF D S.δ0 q0 (u ∘ ⇑σ') / u l with depInProof_134
  have hInrIdentity_64 : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) AlgebraicIndependentCardCondition := Or.inr ⟨notSwapSucc D S.finsuppStrictBound u hz σ,
    Or.inl ⟨by rw [Function.comp_apply, h0, leAntisymmUnfoldEq_2, hkN], by rw [iteratedDerivInProof_2, Function.comp_apply, h0]⟩⟩
  have yEqX : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ ⇑σ') dualNumber :=
    Or.inr ⟨notSwapSucc D S.finsuppStrictBound u hz _,
      Or.inl ⟨by rw [Function.comp_apply, h0Impl, leAntisymmUnfoldEq_2, hGLeLamIdentity],
        by rw [depInProof_134, Function.comp_apply, h0Impl]⟩⟩
  set c := S.finsuppStrictBound (P ^ 2 / u k) with hc
  have hΦ : ∀ x : F, S.finsuppStrictBound (P ^ 2 * x ^ 7 / u k) = S.finsuppStrictBound x ^ 7 * c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have hPowIdentity_660 : (S.finsuppStrictBound AlgebraicIndependentCardCondition ^ 7 * c) ^ 7 = dEqAdd D S.finsuppStrictBound S.δ0 u := by
    have := (hB σ AlgebraicIndependentCardCondition hInrIdentity_64).1 (by rw [h0]; exact hk)
    rw [isUnitIffEval, subringInProof_502, Function.comp_apply, h0, hΦ] at this
    exact this
  have hCardLeR := powBoundInProof_1711 D S.finsuppStrictBound S.δ0 u hz
  have dirInProof_9 : dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.finsuppStrictBound).zero_iff] at hCardLeR
    exact he (pow_eq_zero_iff (by norm_num) |>.mp hCardLeR)
  have hAddEqBy_54 := hK σ (by rw [h0, hkN]) (by rw [h1, hGLeLamIdentity]) (by rw [h3, hmN])
  rw [h0, h1, h3] at hAddEqBy_54
  set Y := subringIdentity D (u (σ 2) / u m) * gam D (u ∘ σ) / u l with hY
  set X := prodMemF D S.δ0 q0 (u ∘ σ) / u k + u k * prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 - Y
    with hX
  have eqnsInProof_3 : (S.finsuppStrictBound X ^ 7 * c) ^ 7 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [← hΦ]
    refine lt_of_le_of_lt hAddEqBy_54 ?_
    have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr dirInProof_9)
      (pow_lt_one₀ zero_le h2 (by norm_num))
  have hYbEqLam : (S.finsuppStrictBound Y ^ 7 * c) ^ 7 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [← hΦ]
    have hPx : P = u (σ 2) * u m * u l * u k := by
      rw [← subringInProof_502 σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0, h1, h3]
      ring
    have hom := subringIdentityLePow_3 D S.finsuppStrictBound u hu (σ 2) m
    rw [hep, hna] at hom
    have hg := hsmImpl σ
    rw [linearIndependentGtSubmodule, hep, hna] at hg
    have hb := powStrictBound_126 S (o := subringIdentity D (u (σ 2) / u m)) (g := gam D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [hGLeLamIdentity, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact hCardLeR
  have hZImpl : AlgebraicIndependentCardCondition + u k / u l * dualNumber = X + Y := by
    rw [hX, iteratedDerivInProof_2, depInProof_134, etaleInProof_2]
    field_simp
    ring
  have hmono : ∀ x y : F, S.finsuppStrictBound x ≤ S.finsuppStrictBound y → (S.finsuppStrictBound x ^ 7 * c) ^ 7 ≤ (S.finsuppStrictBound y ^ 7 * c) ^ 7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have insertOnePoint : (S.finsuppStrictBound (AlgebraicIndependentCardCondition + u k / u l * dualNumber) ^ 7 * c) ^ 7 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [hZImpl]
    rcases le_max_iff.mp ((S.finsuppStrictBound).map_add X Y) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) eqnsInProof_3
    · exact lt_of_le_of_lt (hmono _ _ h) hYbEqLam
  have hlt : S.finsuppStrictBound (AlgebraicIndependentCardCondition + u k / u l * dualNumber) < S.finsuppStrictBound AlgebraicIndependentCardCondition := by
    by_contra hgeImpl
    rw [not_lt] at hgeImpl
    exact absurd (lt_of_le_of_lt (hmono _ _ hgeImpl) insertOnePoint) (by rw [hPowIdentity_660]; exact lt_irrefl _)
  have hNeZeroIffExists_3 : AlgebraicIndependentCardCondition ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num), zero_mul, zero_pow (by norm_num)] at hPowIdentity_660
    exact dirInProof_9 hPowIdentity_660.symm
  have hr1 : S.finsuppStrictBound (u k / u l) = 1 := by
    rw [map_div₀, hkN, hGLeLamIdentity, div_self]
    rw [← hkN]
    exact (S.finsuppStrictBound).ne_zero_iff.mpr (hu k)
  have hValuationIff : S.finsuppStrictBound (u k / u l * dualNumber) = S.finsuppStrictBound AlgebraicIndependentCardCondition := by
    have e1 : u k / u l * dualNumber = (AlgebraicIndependentCardCondition + u k / u l * dualNumber) - AlgebraicIndependentCardCondition := by ring
    rw [e1, Valuation.map_sub_eq_of_lt_right _ hlt]
  have hDualNumberIdentity_6 : S.finsuppStrictBound dualNumber = S.finsuppStrictBound AlgebraicIndependentCardCondition := by
    rw [← hValuationIff, map_mul, hr1, one_mul]
  have hLMemI : l ∈ I := by
    by_contra hl
    have := (hB _ dualNumber yEqX).2 (by rw [h0Impl]; exact hl)
    rw [isUnitIffEval, subringInProof_502, Function.comp_apply, h0Impl] at this
    have e2 : S.finsuppStrictBound (P ^ 2 * dualNumber ^ 7 / u l) = S.finsuppStrictBound dualNumber ^ 7 * c := by
      rw [← hΦ, map_div₀, map_div₀, hGLeLamIdentity, hkN]
    rw [e2, hDualNumberIdentity_6, hPowIdentity_660] at this
    exact lt_irrefl _ this
  refine ⟨hLMemI, fun d => ?_⟩
  have hNeZeroIffExists_10 := ((hR σ AlgebraicIndependentCardCondition hInrIdentity_64 (by rw [h0]; exact hk)).1 d)
  have valuationBound_56 := ((hR _ dualNumber yEqX (by rw [h0Impl]; exact hLMemI)).1 d)
  rw [h0] at hNeZeroIffExists_10
  rw [h0Impl] at valuationBound_56
  have htrImpl : S.w d AlgebraicIndependentCardCondition = S.w d (-(u k / u l * dualNumber)) := by
    refine subEqZeroNeZeroIffEq S ?_ d
    rw [sub_neg_eq_add]
    exact hlt
  have hDualNumberDistinct : dualNumber ≠ 0 := by
    intro h
    rw [h, map_zero] at hDualNumberIdentity_6
    exact hNeZeroIffExists_3 ((S.finsuppStrictBound).zero_iff.mp hDualNumberIdentity_6.symm)
  have hr0 : u k / u l ≠ 0 := div_ne_zero (hu k) (hu l)
  have e3Impl : S.w d (P ^ 2 * AlgebraicIndependentCardCondition ^ 7 / u k) =
      S.w d (u k / u l) ^ 6 * S.w d (P ^ 2 * dualNumber ^ 7 / u l) := by
    have e4 : S.w d (P ^ 2 * AlgebraicIndependentCardCondition ^ 7 / u k) = S.w d (P ^ 2 * (-(u k / u l * dualNumber)) ^ 7 / u k) := by
      rw [map_div₀, map_mul, map_pow (S.w d) AlgebraicIndependentCardCondition, htrImpl, ← map_pow, ← map_mul, ← map_div₀]
    have e5 : P ^ 2 * (-(u k / u l * dualNumber)) ^ 7 / u k =
        -((u k / u l) ^ 6 * (P ^ 2 * dualNumber ^ 7 / u l)) := by
      field_simp
    rw [e4, e5, Valuation.map_neg, map_mul, map_pow]
  have hQ : S.w d (P ^ 2 * dualNumber ^ 7 / u l) ≠ 0 :=
    (S.w d).ne_zero_iff.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ hDualNumberDistinct))
      (hu l))
  have hrd : S.w d (u k / u l) ≠ 0 := (S.w d).ne_zero_iff.mpr hr0
  rw [e3Impl, primrecSuccIdentity_181 (pow_ne_zero _ hrd) hQ, primrecSuccIdentity_233 hrd, valuationBound_56] at hNeZeroIffExists_10
  push_cast at hNeZeroIffExists_10
  linarith

theorem eDistinctFix {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I) (hM : PermCondition_3 u S q0 I)
    (C : Choice u S q0 I)
    (hsmImpl : ∀ σ : Perm (Fin 4),
      S.finsuppStrictBound (gam D (u ∘ σ)) ^ 28 * S.finsuppStrictBound (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D S.finsuppStrictBound u)
    {m : Fin 4} (hm : m ∈ I) (hmN : S.finsuppStrictBound (u m) < maxCoordinateValuation S.finsuppStrictBound u) : False := by
  have hs := hS.2.1
  have hu := hs.ne
  obtain ⟨hz, hB, -, -, -, -⟩ := hM
  obtain ⟨e, he, hep, a, hna⟩ := eDistinct S hs
  set σ := C.σ m with hσ
  have h0 : σ 0 = m := C.fix m
  have hE : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) (C.E m) := C.neZeroIffExists_5 m
  have hnuImpl := (hB σ (C.E m) hE).1 (by rw [h0]; exact hm)
  set P := ∏ i, u i with hPdef
  have subringInProof_502 : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = P := fun τ => Equiv.prod_comp τ u
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have hCardLeR := powBoundInProof_1711 D S.finsuppStrictBound S.δ0 u hz
  have dirInProof_9 : dEqAdd D S.finsuppStrictBound S.δ0 u ≠ 0 := by
    intro h0
    rw [h0, le_zero_iff, hep, ← map_pow, (S.finsuppStrictBound).zero_iff] at hCardLeR
    exact he (pow_eq_zero_iff (by norm_num) |>.mp hCardLeR)
  rcases hE with ⟨valuationAlgebraMap_5, -⟩ | ⟨-, ⟨hbig, -⟩ | ⟨-, h2, h3, hEqImpl⟩⟩
  · exact notNonnegativeIdentity D S.finsuppStrictBound u hz σ valuationAlgebraMap_5
  · rw [Function.comp_apply, h0, leAntisymmUnfoldEq_2] at hbig
    exact absurd hbig (ne_of_lt hmN)
  simp only [Function.comp_apply, leAntisymmUnfoldEq_2, h0] at h2 h3 hEqImpl
  have hAbsurdDistinct : σ 1 ≠ m := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
  have h1 : S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u := ltOfLeOfNeLeSupLt hS m (σ 1) (Ne.symm hAbsurdDistinct) hmN
  set σ' : Perm (Fin 4) := σ * swap 0 2 with hσ'
  have etaleInProof_2 : u ∘ ⇑σ' = u ∘ σ ∘ swap 0 2 := by
    rw [hσ', Perm.coe_mul]
  have h0Impl : σ' 0 = σ 2 := by
    rw [hσ', Perm.mul_apply, swap_apply_left]
  set E' := prodMemF D S.δ0 q0 (u ∘ ⇑σ') / u (σ 2) with hEImpl
  have is' : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ ⇑σ') E' := Or.inr ⟨notSwapSucc D S.finsuppStrictBound u hz σ',
    Or.inl ⟨by rw [Function.comp_apply, h0Impl, leAntisymmUnfoldEq_2, h2], by rw [hEImpl, Function.comp_apply, h0Impl]⟩⟩
  have hIsUnitEqMapNonunit : isUnitIffEval S.finsuppStrictBound (u ∘ ⇑σ') E' ≤ dEqAdd D S.finsuppStrictBound S.δ0 u := by
    by_cases hI' : σ' 0 ∈ I
    · exact le_of_eq ((hB σ' E' is').1 hI')
    · exact le_of_lt ((hB σ' E' is').2 hI')
  rw [isUnitIffEval, subringInProof_502, Function.comp_apply, h0Impl] at hIsUnitEqMapNonunit
  rw [isUnitIffEval, subringInProof_502, Function.comp_apply, h0] at hnuImpl
  set c := S.finsuppStrictBound (P ^ 2 / u m) with hc
  have hΦ : ∀ x : F, S.finsuppStrictBound (P ^ 2 * x ^ 7 / u m) = S.finsuppStrictBound x ^ 7 * c := by
    intro x
    rw [hc, ← map_pow, ← map_mul]
    congr 1
    ring
  have hmono : ∀ x y : F, S.finsuppStrictBound x ≤ S.finsuppStrictBound y → (S.finsuppStrictBound x ^ 7 * c) ^ 7 ≤ (S.finsuppStrictBound y ^ 7 * c) ^ 7 :=
    fun x y h => pow_le_pow_left' (mul_le_mul' (pow_le_pow_left' h 7) le_rfl) 7
  have hu2 : u (σ 2) ≠ 0 := hu _
  have hum : u m ≠ 0 := hu m
  set T1 := u m / u (σ 2) * E' with coefficientNormInProof
  set T2Impl := subringIdentity D (u (σ 1) / u (σ 3)) * gam D (u ∘ σ) / u (σ 2) with hT2Impl
  have hIndepGt_2 : C.E m = T1 + T2Impl := by
    have hSwapIdentity_2 : (u ∘ ⇑σ) ∘ ⇑(swap (0 : Fin 4) 2) = u ∘ ⇑σ' := by
      rw [hσ', Perm.coe_mul]
      rfl
    rw [hEqImpl, coefficientNormInProof, hT2Impl, hEImpl, hSwapIdentity_2]
    field_simp
  have hr : S.finsuppStrictBound (u m / u (σ 2)) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.finsuppStrictBound).ne_zero_iff.mpr (hu _))), h2]
    exact hmN
  have hConjIdentity : (S.finsuppStrictBound T1 ^ 7 * c) ^ 7 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [← hΦ]
    have e1 : P ^ 2 * T1 ^ 7 / u m = (u m / u (σ 2)) ^ 6 * (P ^ 2 * E' ^ 7 / u (σ 2)) := by
      rw [coefficientNormInProof]
      field_simp
    rw [e1, map_mul, mul_pow, map_pow, ← pow_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hIsUnitEqMapNonunit) ?_
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr dirInProof_9) (pow_lt_one₀ zero_le hr (by norm_num))
  have hPowEqBy_277 : (S.finsuppStrictBound T2Impl ^ 7 * c) ^ 7 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [← hΦ]
    have hPx : P = u (σ 1) * u (σ 3) * u (σ 2) * u m := by
      rw [← subringInProof_502 σ, Fin.prod_univ_four]
      simp only [Function.comp_apply, h0]
      ring
    have hom := subringIdentityLePow_3 D S.finsuppStrictBound u hu (σ 1) (σ 3)
    rw [hep, hna] at hom
    have hg := hsmImpl σ
    rw [linearIndependentGtSubmodule, hep, hna] at hg
    have hb := powStrictBound_126 S (o := subringIdentity D (u (σ 1) / u (σ 3))) (g := gam D (u ∘ σ)) hPx
      (hu _) (hu _) (hu _) (hu _) he (hu a) hom hg (by rw [h2, hna])
    refine lt_of_lt_of_le (pow_lt_pow_left₀ hb zero_le (by norm_num)) ?_
    rw [map_pow, ← pow_mul, ← hep]
    exact hCardLeR
  have hEb : (S.finsuppStrictBound (C.E m) ^ 7 * c) ^ 7 < dEqAdd D S.finsuppStrictBound S.δ0 u := by
    rw [hIndepGt_2]
    rcases le_max_iff.mp ((S.finsuppStrictBound).map_add T1 T2Impl) with h | h
    · exact lt_of_le_of_lt (hmono _ _ h) hConjIdentity
    · exact lt_of_le_of_lt (hmono _ _ h) hPowEqBy_277
  rw [hΦ] at hnuImpl
  rw [hnuImpl] at hEb
  exact lt_irrefl _ hEb

theorem leSupMemUniv {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (hI : I.Nonempty) (hM : PermCondition_3 u S q0 I) (C : Choice u S q0 I)
    (hg : S.finsuppStrictBound (gam D u) ^ 28 * S.finsuppStrictBound (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D S.finsuppStrictBound u ∨ gam D u = 0) :
    False := by
  have hu := hS.2.1.ne
  have hsmImpl := gamStrictBound_3 hS hg
  have le : ∀ j, S.finsuppStrictBound (u j) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun j =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ j)
  by_cases hA : ∃ k ∈ I, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u
  · obtain ⟨mvPolynomialInProof, hk0Impl, hMvPolynomial_65⟩ := hA
    have allI : ∀ l, S.finsuppStrictBound (u l) = maxCoordinateValuation S.finsuppStrictBound u → l ∈ I := fun l hl => by
      by_cases h : mvPolynomialInProof = l
      · exact h ▸ hk0Impl
      · exact (primrecSuccEqZero_38 hS hM hsmImpl hk0Impl hMvPolynomial_65 hl h).1
    obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
    have hpos : 0 < S.finsuppStrictBound (u i) := zero_lt_iff.mpr ((S.finsuppStrictBound).ne_zero_iff.mpr (hu i))
    by_cases hji : j = i
    · apply hc 1
      rw [hji, div_self (hu i), map_one, sub_self, map_zero]
      exact zero_lt_one
    by_cases hj : S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u
    · have hr := (primrecSuccEqZero_38 hS hM hsmImpl (allI j hj) hj hi hji).2
      have h1 : S.finsuppStrictBound (u j / u i) = 1 := by
        rw [map_div₀, hj, ← hi, div_self hpos.ne']
      have hNeInProof : u j / u i ≠ 0 := div_ne_zero (hu j) (hu i)
      have hl : ∀ d, logLeNatAbs (S.w d (u j / u i)) ≤ 0 := fun d => by
        rw [S.size, h1]
        simp [logLeNatAbs]
        rfl
      obtain ⟨c, hc'⟩ := S.regular (u j / u i) fun d =>
        aLeOne ((S.w d).ne_zero_iff.mpr hNeInProof) (hl d) (hr d)
      exact hc c hc'
    · apply hc 0
      rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, hi]
      exact lt_of_le_of_ne (le j) hj
  · push Not at hA
    obtain ⟨m, hm⟩ := hI
    exact eDistinctFix hS hM C hsmImpl hm (lt_of_le_of_ne (le m) (hA m hm))

theorem leAntisymmZeroLeLe {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem primrecSuccBound_15 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) (hl : logLeNatAbs b ≤ logLeNatAbs a) : primrecSucc b ≤ primrecSucc a := by
  have hb : b ≠ 0 := fun e => ha (le_antisymm (e ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  have hxy : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := WithZero.coe_le_coe.mp h
  rcases (Prod.Lex.le_iff).mp hxy with h | ⟨_, h⟩
  · exact absurd h (not_lt.mpr hl)
  · exact neg_le_neg h

theorem primrecSuccIdentity_184 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

theorem mulIdentity_1297 {ι : Type} (f g : ι → ℤ) (m : ℤ) (hf : {d | f d ≠ 0}.Finite)
    (hg : {d | g d ≠ 0}.Finite) (sf : ∑ᶠ d, f d = 0) (sg : ∑ᶠ d, g d = 0)
    (h : ∀ d, f d ≤ m * g d) (d : ι) : f d = m * g d := by
  set s : Finset ι := insert d (hf.toFinset ∪ hg.toFinset) with hs
  rw [finsum_eq_sum_of_support_subset f (s := s) (fun e he => by
    have : f e ≠ 0 := he
    simp [hs, this])] at sf
  rw [finsum_eq_sum_of_support_subset g (s := s) (fun e he => by
    have : g e ≠ 0 := he
    simp [hs, this])] at sg
  have hz : ∑ e ∈ s, (f e - m * g e) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sf, sg]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun e _ => sub_nonpos.mpr (h e))).mp hz d
    (Finset.mem_insert_self _ _)
  exact sub_eq_zero.mp this

theorem primrecSuccBound_13 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (u : Fin 4 → F) (hu : ∀ k, u k ≠ 0) {i : Fin 4}
    (hi : S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u) (d : S.Dir) : primrecSucc (maxCoordinateValuation (S.w d) u) ≤ primrecSucc (S.w d (u i)) := by
  refine primrecSuccBound_15 ((S.w d).ne_zero_iff.mpr (hu i))
    (Finset.le_sup (f := fun k => S.w d (u k)) (Finset.mem_univ i)) ?_
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w d (u k))
  have hk' : maxCoordinateValuation (S.w d) u = S.w d (u k) := hk
  rw [hk', S.size, S.size, hi]
  exact leAntisymmZeroLeLe (S.finsuppStrictBound.ne_zero_iff.mpr (hu k))
    (Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ k))

theorem primrecSuccStrictBound_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    {x : F} (_hx : x ≠ 0) (m : ℕ) (hm : 0 < m) :
    ∃ d, (m : ℤ) * primrecSucc (maxCoordinateValuation (S.w d) u) < primrecSucc (S.w d x) := by
  have hu : ∀ k, u k ≠ 0 := hS.2.1.ne
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  have hpos : 0 < S.finsuppStrictBound (u i) := zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr (hu i))
  have hji : S.finsuppStrictBound (u j) ≤ maxCoordinateValuation S.finsuppStrictBound u :=
    Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ j)
  have hle : S.finsuppStrictBound (u j / u i) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hpos, hi]
    exact hji
  have hj : S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u := by
    refine le_antisymm hji ?_
    have h0 := hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ hpos, not_lt, hi] at h0
    exact h0
  obtain ⟨d, hd⟩ := primrecSuccPos_5 S hle hc
  by_contra hNeInProof
  simp only [not_exists, not_lt] at hNeInProof
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have key : ∀ k, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u → primrecSucc (S.w d x) = m * primrecSucc (S.w d (u k)) := fun k hk =>
    mulIdentity_1297 (fun e => primrecSucc (S.w e x)) (fun e => primrecSucc (S.w e (u k))) m (S.fin x)
      (S.fin (u k)) (S.sum x) (S.sum (u k))
      (fun e => (hNeInProof e).trans (mul_le_mul_of_nonneg_left (primrecSuccBound_13 S u hu hk e) hm'.le)) d
  have hij : primrecSucc (S.w d (u i)) = primrecSucc (S.w d (u j)) :=
    mul_left_cancel₀ hm'.ne' ((key i hi).symm.trans (key j hj))
  have hmul := primrecSuccIdentity_184 ((S.w d).ne_zero_iff.mpr (div_ne_zero (hu j) (hu i)))
    ((S.w d).ne_zero_iff.mpr (hu i))
  rw [← map_mul, div_mul_cancel₀ _ (hu i)] at hmul
  omega

theorem aLtB_16 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : logLeNatAbs a < logLeNatAbs b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  refine WithZero.coe_lt_coe.mpr ?_
  show Multiplicative.toAdd x < Multiplicative.toAdd y
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem aLtB_21 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : logLeNatAbs a = logLeNatAbs b)
    (h : primrecSucc b < primrecSucc a) : a < b :=
  lt_of_not_ge fun hba => (primrecSuccBound_9 hb ha hl.symm hba).not_gt h

theorem withZeroNeZeroIffExistsLt_10 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : primrecSucc a = primrecSucc b)
    (h : a < b) : logLeNatAbs a < logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.mp h
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at ho ⊢
  rcases Prod.Lex.lt_iff.mp hxy with h | ⟨_, h⟩
  · exact h
  · exact absurd ho (ne_of_lt h)

theorem mapZeroAbsurdLt_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {x y : F} (h : S.finsuppStrictBound x < S.finsuppStrictBound y) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact absurd h (not_lt.mpr zero_le)
  by_cases hx : x = 0
  · rw [hx, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hy)
  refine aLtB_16 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) ?_
  rw [S.size, S.size]
  exact withZeroNeZeroIffExistsLt_10 (S.finsuppStrictBound.ne_zero_iff.mpr hx) (S.finsuppStrictBound.ne_zero_iff.mpr hy)
    (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h

theorem primrecSuccIdentity_45 {a : Γ} (ha : a ≠ 0) (n : ℕ) : primrecSucc (a ^ n) = n * primrecSucc a := by
  induction n with
  | zero =>
    have h := primrecSuccIdentity_184 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, CharP.cast_eq_zero, zero_mul]
    omega
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_184 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem aEqB_104 {a b : Γ} (h : a ^ 7 = b ^ 7) : a = b :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h.ge)

theorem xEqE_2 {x y e : Γ} (hx : x ≤ e) (hy : y ≤ e) (h : x * y = e ^ 2) :
    x = e := by
  by_contra hNeInProof
  have hlt : x < e := lt_of_le_of_ne hx hNeInProof
  rcases eq_or_ne y 0 with h0 | h0
  · rw [h0, mul_zero] at h
    have he : e = 0 := (pow_eq_zero_iff (by norm_num)).mp h.symm
    rw [he] at hx hNeInProof
    exact hNeInProof (le_antisymm hx zero_le)
  · have h1 := (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr h0)).trans_le (mul_le_mul_right hy e)
    rw [h, sq] at h1
    exact lt_irrefl _ h1

theorem prodLePow_12 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {i j : Fin 4} (hij : i ≠ j) : w (∏ k, u k) ≤ w (u i) * w (u j) * maxCoordinateValuation w u ^ 2 := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) u hj, map_mul, map_mul, map_prod,
    ← mul_assoc]
  refine mul_le_mul_right ?_ _
  have hc : ((Finset.univ.erase i).erase j).card = 2 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  rw [← hc]
  exact Finset.prod_le_pow_card _ _ _ fun k _ =>
    Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ k)

theorem kDistinct_3 : ∀ k l : Fin 4, k ≠ l →
    ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧ a ≠ b := by
  decide

theorem existsPerm {k l a b : Fin 4} (h1 : k ≠ l) (h2 : k ≠ a) (h3 : k ≠ b)
    (h4 : l ≠ a) (h5 : l ≠ b) (h6Impl : a ≠ b) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ σ 2 = a ∧ σ 3 = b := by
  have hinj : Function.Injective ![k, l, a, b] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), rfl, rfl, rfl, rfl⟩

theorem notNeZeroIffExists_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {u : Fin 4 → F} (hz : ¬ NonnegativeMaxNonnegativeCondition D w u)
    (ρ : Perm (Fin 4)) : ¬ CondSuccCondition D w (u ∘ ρ) := by
  intro h
  refine hz (maxIdentitySwap D w u ρ ⟨0, ?_⟩)
  have e : toFunInvFun 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [toFunInvFun]
  rw [e]
  exact h.1

theorem valueNeZero_480 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) {u : Fin 4 → F} (hs : SubMatrixRelEqCases D u) :
    maxWronskianRatio D w u ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hs.atTopAlgebraMap
  have hN : maxCoordinateValuation w u ≠ 0 := by
    intro h
    have hle : w (u i) ≤ maxCoordinateValuation w u := Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
    rw [h] at hle
    exact (w.ne_zero_iff.mpr (hs.ne i)) (le_antisymm hle zero_le)
  have hq : u i / u j ≠ 0 := div_ne_zero (hs.ne i) (hs.ne j)
  have ho : subringIdentity D (u i / u j) ≠ 0 := div_ne_zero hij hq
  have hp : pp D w u i j ≠ 0 := by
    rw [pp]
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    exact w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (hs.ne i) (hs.ne j)) (pow_ne_zero _ ho))
  have hle : pp D w u i j ≤ maxWronskianRatio D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h
  rw [h] at hle
  exact hp (le_antisymm hle zero_le)

theorem primrecSuccIdentity_185 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (hM : PermCondition_3 u S q0 I) (C : Choice u S q0 I)
    (hg : ¬ S.finsuppStrictBound (gam D u) ^ 28 * S.finsuppStrictBound (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D S.finsuppStrictBound u)
    (hsq : S.finsuppStrictBound (gam D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u),
      u k * C.E k) ^ 14 * S.finsuppStrictBound (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D S.finsuppStrictBound u)
    (d : S.Dir) (hd : 4 * primrecSucc (maxCoordinateValuation (S.w d) u) < primrecSucc (S.w d ((∏ i, u i) * gam D u ^ 7))) :
    ∀ k ∈ I, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u → primrecSucc (S.w d (u k)) = primrecSucc (maxCoordinateValuation (S.w d) u) := by
  intro k hk hkN
  by_contra hNeInProof
  have hs : SubMatrixRelEqCases D u := hS.2.1
  have hu : ∀ i, u i ≠ 0 := hs.ne
  obtain ⟨hz, hB, hR, hP, hK, hJImpl⟩ := hM
  have inlInr : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by rw [← hkN]; exact S.finsuppStrictBound.ne_zero_iff.mpr (hu k)
  have hNLeP : 0 < maxCoordinateValuation S.finsuppStrictBound u := zero_lt_iff.mpr inlInr
  have he0 : maxWronskianRatio D S.finsuppStrictBound u ≠ 0 := valueNeZero_480 S.finsuppStrictBound hs
  have hP0 : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have hSmallIdentity_2 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    simpa using this
  have hCardLeR : dEqAdd D S.finsuppStrictBound S.δ0 u = maxWronskianRatio D S.finsuppStrictBound u ^ 14 := by
    rw [dEqAdd, dite_eq_right hz]
    exact congrArg (· ^ 14) (max_eq_left hJImpl)
  have hValueNonneg_24 : gam D u ≠ 0 := by
    intro h0
    apply hg
    rw [h0, map_zero, zero_pow (by norm_num), zero_mul, linearIndependentGtSubmodule]
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ inlInr))
  have hPowBound_78 : maxWronskianRatio D S.finsuppStrictBound u * maxCoordinateValuation S.finsuppStrictBound u ^ 4 ≤ S.finsuppStrictBound ((∏ i, u i) * gam D u ^ 7) := by
    have h := not_lt.mp hg
    rw [linearIndependentGtSubmodule] at h
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp ?_
    rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm (S.finsuppStrictBound (∏ i, u i) ^ 4)]
    exact h
  have hPolynomialEqZero_2 : S.finsuppStrictBound ((∏ i, u i) * gam D u ^ 7) ≤ maxWronskianRatio D S.finsuppStrictBound u * maxCoordinateValuation S.finsuppStrictBound u ^ 4 := by
    by_contra hgt
    rw [not_le] at hgt
    have htermImpl : ∀ k' ∈ Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u),
        S.finsuppStrictBound (u k' * C.E k') < S.finsuppStrictBound (gam D u ^ 2) := by
      intro k' hk'
      rw [Finset.mem_filter] at hk'
      have hnuImpl : isUnitIffEval S.finsuppStrictBound (u ∘ C.σ k') (C.E k') ≤ dEqAdd D S.finsuppStrictBound S.δ0 u := by
        by_cases h : C.σ k' 0 ∈ I
        · exact ((hB _ _ (C.neZeroIffExists_5 k')).1 h).le
        · exact ((hB _ _ (C.neZeroIffExists_5 k')).2 h).le
      simp only [isUnitIffEval, Function.comp_apply, C.fix, Equiv.prod_comp] at hnuImpl
      rw [hCardLeR] at hnuImpl
      have hZImpl : S.finsuppStrictBound ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k') ≤ maxWronskianRatio D S.finsuppStrictBound u ^ 2 := by
        refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
        rw [← pow_mul]
        exact hnuImpl
      have e1 : (u k' * C.E k') ^ 7 * (∏ i, u i) ^ 2 =
          u k' ^ 8 * ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k') := by
        field_simp [hu k']
      have e2 : ((∏ i, u i) * gam D u ^ 7) ^ 2 = (gam D u ^ 2) ^ 7 * (∏ i, u i) ^ 2 := by ring
      have h1 : S.finsuppStrictBound ((u k' * C.E k') ^ 7 * (∏ i, u i) ^ 2) <
          S.finsuppStrictBound ((gam D u ^ 2) ^ 7 * (∏ i, u i) ^ 2) := by
        rw [e1, ← e2, map_mul, map_pow S.finsuppStrictBound (u k') 8, map_pow S.finsuppStrictBound _ 2, hk'.2]
        calc maxCoordinateValuation S.finsuppStrictBound u ^ 8 * S.finsuppStrictBound ((∏ i, u i) ^ 2 * C.E k' ^ 7 / u k')
            ≤ maxCoordinateValuation S.finsuppStrictBound u ^ 8 * maxWronskianRatio D S.finsuppStrictBound u ^ 2 := mul_le_mul_right hZImpl _
          _ = (maxWronskianRatio D S.finsuppStrictBound u * maxCoordinateValuation S.finsuppStrictBound u ^ 4) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            exact mul_comm _ _
          _ < _ := pow_lt_pow_left₀ hgt zero_le (by norm_num)
      rw [map_mul, map_mul] at h1
      have h2 := lt_of_mul_lt_mul_right' h1
      rw [map_pow S.finsuppStrictBound (u k' * C.E k') 7, map_pow S.finsuppStrictBound (gam D u ^ 2) 7] at h2
      exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
    have hsum := S.finsuppStrictBound.map_sum_lt (S.finsuppStrictBound.ne_zero_iff.mpr (pow_ne_zero 2 hValueNonneg_24)) htermImpl
    have haddImpl := S.finsuppStrictBound.map_add_eq_of_lt_left hsum
    rw [haddImpl, map_pow S.finsuppStrictBound (gam D u) 2, ← pow_mul] at hsq
    exact hg hsq
  have hom : ∀ i j, S.finsuppStrictBound (subringIdentity D (u i / u j)) ≤ S.finsuppStrictBound (gam D u) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [div_self (hu i)]
      simp [subringIdentity]
    by_contra hlt
    rw [not_le] at hlt
    have hpp : pp D S.finsuppStrictBound u i j ≤ maxWronskianRatio D S.finsuppStrictBound u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2) (Finset.mem_univ (i, j))
    rw [pp, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 inlInr))] at hpp
    have hPle := prodLePow_12 S.finsuppStrictBound u hij
    have hc : S.finsuppStrictBound (u i) * S.finsuppStrictBound (u j) * maxCoordinateValuation S.finsuppStrictBound u ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (S.finsuppStrictBound.ne_zero_iff.mpr (hu i)) (S.finsuppStrictBound.ne_zero_iff.mpr (hu j)))
        (pow_ne_zero 2 inlInr)
    have key : S.finsuppStrictBound (u i) * S.finsuppStrictBound (u j) * maxCoordinateValuation S.finsuppStrictBound u ^ 2 * S.finsuppStrictBound (subringIdentity D (u i / u j)) ^ 7 <
        S.finsuppStrictBound (u i) * S.finsuppStrictBound (u j) * maxCoordinateValuation S.finsuppStrictBound u ^ 2 * S.finsuppStrictBound (subringIdentity D (u i / u j)) ^ 7 := by
      calc _ = S.finsuppStrictBound (u i * u j * subringIdentity D (u i / u j) ^ 7) * maxCoordinateValuation S.finsuppStrictBound u ^ 2 := by
              rw [map_mul, map_mul, map_pow]
              ac_rfl
        _ ≤ maxWronskianRatio D S.finsuppStrictBound u * maxCoordinateValuation S.finsuppStrictBound u ^ 2 * maxCoordinateValuation S.finsuppStrictBound u ^ 2 := mul_le_mul_left hpp _
        _ = maxWronskianRatio D S.finsuppStrictBound u * maxCoordinateValuation S.finsuppStrictBound u ^ 4 := by
              rw [mul_assoc, ← pow_add]
        _ ≤ S.finsuppStrictBound ((∏ i, u i) * gam D u ^ 7) := hPowBound_78
        _ = S.finsuppStrictBound (∏ i, u i) * S.finsuppStrictBound (gam D u) ^ 7 := by rw [map_mul, map_pow]
        _ ≤ S.finsuppStrictBound (u i) * S.finsuppStrictBound (u j) * maxCoordinateValuation S.finsuppStrictBound u ^ 2 * S.finsuppStrictBound (gam D u) ^ 7 :=
              mul_le_mul_left hPle _
        _ < _ := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt zero_le (by norm_num))
              (zero_lt_iff.mpr hc)
    exact lt_irrefl _ key
  obtain ⟨l, hLdNonneg, hAlgebraMapNeZero⟩ := existsExistsMemEqSupUniv_12 S u hu d
  have hlt : primrecSucc (S.w d (u l)) < primrecSucc (S.w d (u k)) := by
    rw [← hLdNonneg]
    exact lt_of_le_of_ne (primrecSuccBound_13 S u hu hkN d) (Ne.symm hNeInProof)
  have existsDenCast : k ≠ l := by
    rintro rfl
    exact lt_irrefl _ hlt
  obtain ⟨a, b, hka, hkbImpl, hla, hlb, hab, isIntegralAdjoin_72⟩ : ∃ a b, k ≠ a ∧ k ≠ b ∧ l ≠ a ∧ l ≠ b ∧
      a ≠ b ∧ S.finsuppStrictBound (u b) = maxCoordinateValuation S.finsuppStrictBound u := by
    obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := kDistinct_3 k l existsDenCast
    by_cases h : S.finsuppStrictBound (u a') = maxCoordinateValuation S.finsuppStrictBound u
    · exact ⟨b', a', h2, h1, h4, h3, Ne.symm h5, h⟩
    · exact ⟨a', b', h1, h2, h3, h4, h5, ltOfLeOfNeLeSupLt hS a' b' h5
        (lt_of_le_of_ne (Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ a')) h)⟩
  obtain ⟨σ, h0, h1, h2, h3⟩ := existsPerm existsDenCast hka hkbImpl hla hlb hab
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), τ = σ * swap (0 : Fin 4) 1 := ⟨_, rfl⟩
  have hPermIdentity : τ 0 = l := by rw [hτ, Perm.mul_apply, swap_apply_left, h1]
  have hA : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) (prodMemF D S.δ0 q0 (u ∘ σ) / u k) := by
    refine Or.inr ⟨fun i => notNeZeroIffExists_2 hz (σ * swap 1 i.succ), Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, h0, leAntisymmUnfoldEq_2]
      exact hkN
    · rw [Function.comp_apply, h0]
  have hB' : GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ ⇑τ)
      (prodMemF D S.δ0 q0 (u ∘ ⇑τ) / u l) := by
    refine Or.inr ⟨fun i => notNeZeroIffExists_2 hz (τ * swap 1 i.succ),
      Or.inl ⟨?_, ?_⟩⟩
    · rw [Function.comp_apply, hPermIdentity, leAntisymmUnfoldEq_2]
      exact hAlgebraMapNeZero.symm
    · rw [Function.comp_apply, hPermIdentity]
  have hEquivPermIdentity := (hB σ _ hA).1 (by rw [h0]; exact hk)
  simp only [isUnitIffEval, Function.comp_apply, h0, Equiv.prod_comp] at hEquivPermIdentity
  rw [hCardLeR] at hEquivPermIdentity
  have hZ1 : S.finsuppStrictBound ((∏ i, u i) ^ 2 * (prodMemF D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k) =
      maxWronskianRatio D S.finsuppStrictBound u ^ 2 := by
    refine aEqB_104 ?_
    rw [hEquivPermIdentity, ← pow_mul]
  have hPrimrecSuccIdentity_57 : primrecSucc (S.w d ((∏ i, u i) ^ 2 * (prodMemF D S.δ0 q0 (u ∘ σ) / u k) ^ 7 / u k)) = 0 := by
    have := (hR σ _ hA (by rw [h0]; exact hk)).1 d
    simpa only [h0] using this
  have hEquivPermEqPow : isUnitIffEval S.finsuppStrictBound (u ∘ ⇑τ) (prodMemF D S.δ0 q0 (u ∘ ⇑τ) / u l) ≤
      dEqAdd D S.finsuppStrictBound S.δ0 u := by
    by_cases h : τ 0 ∈ I
    · exact ((hB _ _ hB').1 h).le
    · exact ((hB _ _ hB').2 h).le
  simp only [isUnitIffEval, Function.comp_apply, hPermIdentity, Equiv.prod_comp] at hEquivPermEqPow
  rw [hCardLeR] at hEquivPermEqPow
  have hZ2 : S.finsuppStrictBound ((∏ i, u i) ^ 2 * (prodMemF D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l) ≤
      maxWronskianRatio D S.finsuppStrictBound u ^ 2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
    rw [← pow_mul]
    exact hEquivPermEqPow
  have hProdIdentity_15 : S.finsuppStrictBound ((∏ i, u i) ^ 2 * (prodMemF D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l) =
      maxWronskianRatio D S.finsuppStrictBound u ^ 2 → l ∈ I := by
    intro heq
    by_contra hLMemI
    have := (hB _ _ hB').2 (by rw [hPermIdentity]; exact hLMemI)
    simp only [isUnitIffEval, Function.comp_apply, hPermIdentity, Equiv.prod_comp] at this
    rw [heq, hCardLeR, ← pow_mul] at this
    exact lt_irrefl _ this
  have hLMembership : l ∈ I →
      primrecSucc (S.w d ((∏ i, u i) ^ 2 * (prodMemF D S.δ0 q0 (u ∘ ⇑τ) / u l) ^ 7 / u l)) = 0 := by
    intro hLMemI
    have := (hR _ _ hB' (by rw [hPermIdentity]; exact hLMemI)).1 d
    simpa only [hPermIdentity] using this
  have hAddEqBy_54 := hK σ (by rw [h0]; exact hkN) (by rw [h1]; exact hAlgebraMapNeZero.symm) (by rw [h3]; exact isIntegralAdjoin_72)
  have eB : prodMemF D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap (0 : Fin 4) 1)) =
      prodMemF D S.δ0 q0 (u ∘ ⇑τ) := by rw [hτ]; rfl
  rw [h0, h1, h2, h3, hCardLeR, eB] at hAddEqBy_54
  have hNIdentity_2 := hu k
  have hul := hu l
  have hua := hu a
  have hubImpl := hu b
  set P := ∏ i, u i with hPdef
  set f1 := prodMemF D S.δ0 q0 (u ∘ σ) with hf1
  set f2 := prodMemF D S.δ0 q0 (u ∘ ⇑τ) with hf2
  set γ := gam D u with gcdInProof_6
  set hZeroGe_2 := gam D (u ∘ σ) with relsInProof_3
  set O := subringIdentity D (u a / u b) with latticeInProof_22
  have hXLeMax : S.finsuppStrictBound (P ^ 2 * (f1 / u k + u k * f2 / u l ^ 2 - O * hZeroGe_2 / u l) ^ 7 / u k) ≤
      S.finsuppStrictBound 2 ^ 7 * maxWronskianRatio D S.finsuppStrictBound u ^ 2 := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp ?_
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact hAddEqBy_54
  have hAddEqLtDivMulAdd : S.finsuppStrictBound (P ^ 2 * (f1 / u k + u k * f2 / u l ^ 2 - O * hZeroGe_2 / u l) ^ 7 / u k) <
      S.finsuppStrictBound (P ^ 2 * (f1 / u k) ^ 7 / u k) := by
    rw [hZ1]
    exact hXLeMax.trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 he0))
      (pow_lt_one₀ zero_le hSmallIdentity_2 (by norm_num)))
  simp only [mul_div_right_comm _ _ (u k)] at hAddEqLtDivMulAdd
  rw [map_mul, map_mul] at hAddEqLtDivMulAdd
  have hX := lt_of_mul_lt_mul_left' hAddEqLtDivMulAdd
  rw [map_pow S.finsuppStrictBound _ 7, map_pow S.finsuppStrictBound _ 7] at hX
  replace hX := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hX
  have hY0Impl : S.finsuppStrictBound (u l * (f1 / u k + u k * f2 / u l ^ 2 - O * hZeroGe_2 / u l)) <
      S.finsuppStrictBound (u l * (f1 / u k)) := by
    rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hX (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr hul))
  have differentiableOnBall_3 := mapZeroAbsurdLt_2 S d hY0Impl
  have eT : u l * (f1 / u k) = u l * (f1 / u k + u k * f2 / u l ^ 2 - O * hZeroGe_2 / u l) +
      -(u k * (f2 / u l)) + O * hZeroGe_2 := by
    field_simp
    ring
  have hUnivEqLog : subringIdentity D (u k) + subringIdentity D (u l) + subringIdentity D (u a) + subringIdentity D (u b) =
      subringIdentity D (u 0) + subringIdentity D (u 1) + subringIdentity D (u 2) + subringIdentity D (u 3) := by
    have := Equiv.sum_comp σ (fun i => subringIdentity D (u i))
    rw [Fin.sum_univ_four, Fin.sum_univ_four, h0, h1, h2, h3] at this
    exact this
  have hγs : hZeroGe_2 - γ = 2 * (subringIdentity D (u k / u 0) + subringIdentity D (u a / u 2)) := by
    rw [relsInProof_3, gcdInProof_6]
    simp only [gam, Function.comp_apply, h0, h1, h2, h3]
    rw [subringIdentityIdentity_179 D hNIdentity_2 hul, subringIdentityIdentity_179 D hua hubImpl,
      subringIdentityIdentity_179 D (hu 0) (hu 1), subringIdentityIdentity_179 D (hu 2) (hu 3),
      subringIdentityIdentity_179 D hNIdentity_2 (hu 0), subringIdentityIdentity_179 D hua (hu 2)]
    linear_combination (-1 : F) * hUnivEqLog
  have hPowIdentity_38 : S.w d hZeroGe_2 = S.w d γ := by
    have h0Impl : S.finsuppStrictBound (hZeroGe_2 - γ) < S.finsuppStrictBound γ := by
      rw [hγs, map_mul]
      calc S.finsuppStrictBound 2 * S.finsuppStrictBound (subringIdentity D (u k / u 0) + subringIdentity D (u a / u 2)) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound γ :=
            mul_le_mul_right (S.finsuppStrictBound.map_add_le (hom k 0) (hom a 2)) _
        _ < S.finsuppStrictBound γ := mul_lt_of_lt_one_left (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr hValueNonneg_24)) hSmallIdentity_2
    exact (S.w d).map_eq_of_sub_lt (mapZeroAbsurdLt_2 S d h0Impl)
  have hPEqMul : P = u k * u l * u a * u b := by
    rw [hPdef, ← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1, h2, h3]
  have hEquivPermIdentity_3 : (u l * (f1 / u k)) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      P ^ 2 * (f1 / u k) ^ 7 / u k := by
    field_simp
  have hEquivPermIdentity_5 : (u k * (f2 / u l)) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      (u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l) := by
    field_simp
  have hPowEqMulLeMulOfNonnegLeft_7 : (O * γ) ^ 7 * (P ^ 2 / (u k * u l ^ 7)) =
      u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4) := by
    rw [hPEqMul]
    field_simp
  have hZne : P ^ 2 * (f1 / u k) ^ 7 / u k ≠ 0 := by
    intro h0Impl
    rw [h0Impl, map_zero] at hZ1
    exact pow_ne_zero 2 he0 hZ1.symm
  have hMap_2 : S.finsuppStrictBound (P * γ ^ 7 / u l ^ 4) ≤ maxWronskianRatio D S.finsuppStrictBound u := by
    rw [map_div₀, map_pow, ← hAlgebraMapNeZero, div_le_iff₀ (pow_pos hNLeP 4)]
    exact hPolynomialEqZero_2
  have hDir : S.finsuppStrictBound (u a * u b * O ^ 7 / u l ^ 2) = pp D S.finsuppStrictBound u a b := by
    rw [pp, hAlgebraMapNeZero, map_div₀, map_pow S.finsuppStrictBound (u l) 2]
  have hDir_5 : S.w d (u a * u b * O ^ 7 / u l ^ 2) = pp D (S.w d) u a b := by
    rw [pp, hLdNonneg, map_div₀, map_pow (S.w d) (u l) 2]
  have hByIdentity_228 : pp D S.finsuppStrictBound u a b ≤ maxWronskianRatio D S.finsuppStrictBound u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2) (Finset.mem_univ (a, b))
  have hAevalGtElim : S.finsuppStrictBound (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4)) ≤ maxWronskianRatio D S.finsuppStrictBound u ^ 2 := by
    rw [map_mul, hDir, sq]
    exact mul_le_mul' hByIdentity_228 hMap_2
  have hQ : S.w d (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4)) <
      S.w d (P ^ 2 * (f1 / u k) ^ 7 / u k) := by
    rcases lt_or_eq_of_le hAevalGtElim with hlt' | heq
    · rw [← hZ1] at hlt'
      exact mapZeroAbsurdLt_2 S d hlt'
    · have hQne : u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4) ≠ 0 := by
        intro h0Impl
        rw [h0Impl, map_zero] at heq
        exact pow_ne_zero 2 he0 heq.symm
      obtain ⟨hMulNeZeroIff_2, hMulNeZeroIff⟩ := mul_ne_zero_iff.mp hQne
      have hNeZeroIffExists_8 : pp D S.finsuppStrictBound u a b = maxWronskianRatio D S.finsuppStrictBound u := by
        rw [map_mul, hDir] at heq
        exact xEqE_2 hByIdentity_228 hMap_2 heq
      have hpd := hP a b hNeZeroIffExists_8 d
      have boundedDegree_141 : P * γ ^ 7 ≠ 0 := mul_ne_zero hP0 (pow_ne_zero 7 hValueNonneg_24)
      have hPrimrecSuccIdentity_10 : primrecSucc (S.w d (P * γ ^ 7 / u l ^ 4)) =
          primrecSucc (S.w d (P * γ ^ 7)) - 4 * primrecSucc (S.w d (u l)) := by
        rw [map_div₀, primrecSuccIdentity_237 ((S.w d).ne_zero_iff.mpr boundedDegree_141)
          ((S.w d).ne_zero_iff.mpr (pow_ne_zero 4 hul)), map_pow,
          primrecSuccIdentity_45 ((S.w d).ne_zero_iff.mpr hul)]
        omega
      have hPrimrecSuccEqBy_2 : 0 < primrecSucc (S.w d (u a * u b * O ^ 7 / u l ^ 2 * (P * γ ^ 7 / u l ^ 4))) := by
        rw [map_mul, primrecSuccIdentity_184 ((S.w d).ne_zero_iff.mpr hMulNeZeroIff_2)
          ((S.w d).ne_zero_iff.mpr hMulNeZeroIff), hDir_5, hPrimrecSuccIdentity_10]
        rw [hLdNonneg] at hd
        omega
      refine aLtB_21 ((S.w d).ne_zero_iff.mpr hQne)
        ((S.w d).ne_zero_iff.mpr hZne) ?_ (by rw [hPrimrecSuccIdentity_57]; exact hPrimrecSuccEqBy_2)
      rw [S.size, S.size, heq, hZ1]
  have coefficientNormMvPolynomial : S.w d (O * hZeroGe_2) < S.w d (u l * (f1 / u k)) := by
    have h7 : S.w d (O * hZeroGe_2) ^ 7 * S.w d (P ^ 2 / (u k * u l ^ 7)) <
        S.w d (u l * (f1 / u k)) ^ 7 * S.w d (P ^ 2 / (u k * u l ^ 7)) := by
      have e3Impl : S.w d (O * hZeroGe_2) = S.w d (O * γ) := by rw [map_mul, map_mul, hPowIdentity_38]
      rw [e3Impl, ← map_pow, ← map_pow, ← map_mul, ← map_mul, hPowEqMulLeMulOfNonnegLeft_7, hEquivPermIdentity_3]
      exact hQ
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp (lt_of_mul_lt_mul_right' h7)
  have hT2Impl : S.w d (u l * (f1 / u k)) ≤ S.w d (u k * (f2 / u l)) := by
    by_contra hc
    rw [not_le] at hc
    have h3 := (S.w d).map_add_lt ((S.w d).map_add_lt differentiableOnBall_3
      (by rw [Valuation.map_neg]; exact hc)) coefficientNormMvPolynomial
    rw [← eT] at h3
    exact lt_irrefl _ h3
  have hWEqPolynomial : S.w d (P ^ 2 * (f1 / u k) ^ 7 / u k) ≤
      S.w d ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) := by
    rw [← hEquivPermIdentity_3, ← hEquivPermIdentity_5, map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul_left (pow_le_pow_left₀ zero_le hT2Impl 7) _
  have hPolynomialGtAlgebraMap : S.finsuppStrictBound ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) =
      S.finsuppStrictBound (P ^ 2 * (f2 / u l) ^ 7 / u l) := by
    rw [map_mul, map_pow S.finsuppStrictBound (u k / u l) 6, map_div₀ S.finsuppStrictBound (u k) (u l), hkN, ← hAlgebraMapNeZero,
      div_self inlInr, one_pow, one_mul]
  have hPowEqBy_555 : S.finsuppStrictBound ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l)) ≤ maxWronskianRatio D S.finsuppStrictBound u ^ 2 := by
    rw [hPolynomialGtAlgebraMap]
    exact hZ2
  rcases lt_or_eq_of_le hPowEqBy_555 with hlt' | heq
  · rw [← hZ1] at hlt'
    exact absurd hWEqPolynomial (not_le.mpr (mapZeroAbsurdLt_2 S d hlt'))
  · have hIcoIdentityIdentity : S.finsuppStrictBound (P ^ 2 * (f2 / u l) ^ 7 / u l) = maxWronskianRatio D S.finsuppStrictBound u ^ 2 := by
      rw [← hPolynomialGtAlgebraMap]
      exact heq
    have hLMemI := hProdIdentity_15 hIcoIdentityIdentity
    have hPowDistinct_7 : P ^ 2 * (f2 / u l) ^ 7 / u l ≠ 0 := by
      intro h0Impl
      rw [h0Impl, map_zero] at hIcoIdentityIdentity
      exact pow_ne_zero 2 he0 hIcoIdentityIdentity.symm
    have hLogEqMulNonneg_11 : u k / u l ≠ 0 := div_ne_zero hNIdentity_2 hul
    have hWne : (u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 6 hLogEqMulNonneg_11) hPowDistinct_7
    have hPrimrecSuccEqBy_7 : 0 < primrecSucc (S.w d ((u k / u l) ^ 6 * (P ^ 2 * (f2 / u l) ^ 7 / u l))) := by
      rw [map_mul, primrecSuccIdentity_184 ((S.w d).ne_zero_iff.mpr (pow_ne_zero 6 hLogEqMulNonneg_11))
        ((S.w d).ne_zero_iff.mpr hPowDistinct_7), hLMembership hLMemI, map_pow,
        primrecSuccIdentity_45 ((S.w d).ne_zero_iff.mpr hLogEqMulNonneg_11), map_div₀,
        primrecSuccIdentity_237 ((S.w d).ne_zero_iff.mpr hNIdentity_2) ((S.w d).ne_zero_iff.mpr hul)]
      omega
    exact absurd hWEqPolynomial (not_le.mpr (aLtB_21 ((S.w d).ne_zero_iff.mpr hWne)
      ((S.w d).ne_zero_iff.mpr hZne) (by rw [S.size, S.size, heq, hZ1])
      (by rw [hPrimrecSuccIdentity_57]; exact hPrimrecSuccEqBy_7)))

theorem primrecSuccIff_46 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a < b ↔ logLeNatAbs a < logLeNatAbs b ∨ (logLeNatAbs a = logLeNatAbs b ∧ primrecSucc b < primrecSucc a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  exact Prod.Lex.lt_iff

theorem aEqB_111 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : logLeNatAbs a = logLeNatAbs b)
    (ho : primrecSucc a = primrecSucc b) : a = b := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · rcases (primrecSuccIff_46 ha hb).mp h with h | h
    · exact absurd hl (ne_of_lt h)
    · omega
  · rcases (primrecSuccIff_46 hb ha).mp h with h | h
    · exact absurd hl.symm (ne_of_lt h)
    · omega

theorem mulEqAdd_150 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a * b) = logLeNatAbs a + logLeNatAbs b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem primrecSuccIdentity_178 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_one]
  exact ⟨rfl, by simp [ofLex_zero]⟩

theorem subIdentity_295 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs (a / b) = logLeNatAbs a - logLeNatAbs b := by
  have h := mulEqAdd_150 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem powEqMul_47 {a : Γ} (ha : a ≠ 0) (n : ℕ) : logLeNatAbs (a ^ n) = n * logLeNatAbs a := by
  induction n with
  | zero => simp [primrecSuccIdentity_178.1]
  | succ n ih =>
    rw [pow_succ, mulEqAdd_150 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem primrecSuccIdentity_232 {a : Γ} (ha : a ≠ 0) (n : ℕ) : primrecSucc (a ^ n) = n * primrecSucc a := by
  induction n with
  | zero => simp [primrecSuccIdentity_178.2]
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_184 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

def multiplicativeOfAdd_12 (m : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), -m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem primrecSuccDistinct_5 (m : ℤ) :
    multiplicativeOfAdd_12 m ≠ 0 ∧ logLeNatAbs (multiplicativeOfAdd_12 m) = 0 ∧ primrecSucc (multiplicativeOfAdd_12 m) = m := by
  refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩ <;>
    simp [multiplicativeOfAdd_12, logLeNatAbs, primrecSucc]

theorem inrLt {m m' : ℤ} (h : m < m') : multiplicativeOfAdd_12 m' < multiplicativeOfAdd_12 m := by
  obtain ⟨a0, a1, a2⟩ := primrecSuccDistinct_5 m
  obtain ⟨b0Impl, b1Impl, b2Impl⟩ := primrecSuccDistinct_5 m'
  exact (primrecSuccIff_46 b0Impl a0).mpr (Or.inr ⟨by rw [a1, b1Impl], by rw [a2, b2Impl]; exact h⟩)

theorem oneIdentity_444 : multiplicativeOfAdd_12 0 = 1 := by
  obtain ⟨a0, a1, a2⟩ := primrecSuccDistinct_5 0
  exact aEqB_111 a0 one_ne_zero (by rw [a1, primrecSuccIdentity_178.1])
    (by rw [a2, primrecSuccIdentity_178.2])

theorem powEqMul_41 (m : ℤ) (n : ℕ) :
    multiplicativeOfAdd_12 m ^ n = multiplicativeOfAdd_12 (n * m) := by
  obtain ⟨a0, a1, a2⟩ := primrecSuccDistinct_5 m
  obtain ⟨b0Impl, b1Impl, b2Impl⟩ := primrecSuccDistinct_5 (n * m)
  exact aEqB_111 (pow_ne_zero _ a0) b0Impl
    (by rw [powEqMul_47 a0, a1, b1Impl, mul_zero])
    (by rw [primrecSuccIdentity_232 a0, a2, b2Impl])

theorem aBound_20 {a : Γ} (ha : a ≠ 0) (hl : logLeNatAbs a = 0) {m : ℤ} (ho : m ≤ primrecSucc a) :
    a ≤ multiplicativeOfAdd_12 m := by
  obtain ⟨b0Impl, b1Impl, b2Impl⟩ := primrecSuccDistinct_5 m
  rcases ho.lt_or_eq with h | h
  · exact le_of_lt ((primrecSuccIff_46 ha b0Impl).mpr (Or.inr ⟨by rw [hl, b1Impl], by rw [b2Impl]; exact h⟩))
  · exact le_of_eq (aEqB_111 ha b0Impl (by rw [hl, b1Impl]) (by rw [b2Impl, h]))

def NeZeroIffExistsCondition (a : Γ) : Prop := a = 0 ∨ logLeNatAbs a < 0

theorem NeZeroIffExistsCondition.aStrictBound_6 {a : Γ} (h : NeZeroIffExistsCondition a) (m : ℤ) :
    a < multiplicativeOfAdd_12 m := by
  obtain ⟨b0Impl, b1Impl, -⟩ := primrecSuccDistinct_5 m
  rcases h with h | h
  · rw [h]
    exact zero_lt_iff.mpr b0Impl
  · by_cases ha : a = 0
    · rw [ha]
      exact zero_lt_iff.mpr b0Impl
    · exact (primrecSuccIff_46 ha b0Impl).mpr (Or.inl (by rw [b1Impl]; exact h))

theorem NeZeroIffExistsCondition.inlAbsurd_2 {a b : Γ} (h : NeZeroIffExistsCondition b) (hab : a ≤ b) :
    NeZeroIffExistsCondition a := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  rcases h with h | h
  · exact absurd (le_antisymm (h ▸ hab) zero_le) ha
  · exact lt_of_le_of_lt (leAntisymmZeroLeLe ha hab) h

theorem NeZeroIffExistsCondition.maxInProof_90 {a b : Γ} (ha : NeZeroIffExistsCondition a)
    (hb : NeZeroIffExistsCondition b) :
    NeZeroIffExistsCondition (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem NeZeroIffExistsCondition.aLtOne_2 {a : Γ} (h : NeZeroIffExistsCondition a) : a < 1 := by
  have := h.aStrictBound_6 0
  rwa [oneIdentity_444] at this

theorem NeZeroIffExistsCondition.inlAbsurdMulLeOfLeOneRight {a b : Γ} (ha : NeZeroIffExistsCondition a) (hb : b ≤ 1) :
    NeZeroIffExistsCondition (a * b) :=
  ha.inlAbsurd_2 (mul_le_of_le_one_right' hb)

theorem NeZeroIffExistsCondition.existsEqSuccOfNeZeroPowSucc {a : Γ} (ha : NeZeroIffExistsCondition a) {n : ℕ}
    (hn : n ≠ 0) :
    NeZeroIffExistsCondition (a ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ]
  exact (ha.inlAbsurdMulLeOfLeOneRight (pow_le_one' ha.aLtOne_2.le k)).inlAbsurd_2
    (le_of_eq (mul_comm _ _))

theorem divNeZeroSize {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) {x y : F} (hy : y ≠ 0)
    (h : S.finsuppStrictBound x < S.finsuppStrictBound y) : NeZeroIffExistsCondition (S.w d (x / y)) := by
  by_cases hx : x = 0
  · left
    simp [hx]
  right
  have hxy : x / y ≠ 0 := div_ne_zero hx hy
  rw [S.size]
  have h1 : S.finsuppStrictBound (x / y) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr hy))]
    exact h
  rcases (primrecSuccIff_46 (S.finsuppStrictBound.ne_zero_iff.mpr hxy) one_ne_zero).mp h1 with h | h
  · rwa [primrecSuccIdentity_178.1] at h
  · rw [S.hPrimrecSuccEqZero, primrecSuccIdentity_178.2] at h
    exact absurd h.2 (lt_irrefl 0)

theorem algebraMapInProof_86 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) (c : K)
    (h : S.w d (algebraMap K F c) < 1) : NeZeroIffExistsCondition (S.w d (algebraMap K F c)) := by
  by_cases hc : S.w d (algebraMap K F c) = 0
  · exact Or.inl hc
  right
  rcases (primrecSuccIff_46 hc one_ne_zero).mp h with h | h
  · rwa [primrecSuccIdentity_178.1] at h
  · rw [S.const, primrecSuccIdentity_178.2] at h
    exact absurd h.2 (lt_irrefl 0)

theorem aLtB_5 {a b c : Γ} (_hc : c ≠ 0) (h : a ^ 7 * c < b ^ 7 * c) : a < b := by
  have h1 : a ^ 7 < b ^ 7 := by
    by_contra h2
    exact absurd h (not_lt.mpr (mul_le_mul_of_nonneg_right (not_lt.mp h2) zero_le))
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h1

theorem aLeB_35 {a b c : Γ} (hc : c ≠ 0) (h : a ^ 7 * c ≤ b ^ 7 * c) : a ≤ b := by
  by_contra h1
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (not_le.mp h1) zero_le
    (by norm_num)) (zero_lt_iff.mpr hc)))

theorem powIdentity_963 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I) (hM : PermCondition_3 u S q0 I) :
    dEqAdd D S.finsuppStrictBound S.δ0 u = maxWronskianRatio D S.finsuppStrictBound u ^ 14 ∧ maxWronskianRatio D S.finsuppStrictBound u ≠ 0 := by
  have hs : SubMatrixRelEqCases D u := hS.2.1
  have hsy := hS.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  have e : dEqAdd D S.finsuppStrictBound S.δ0 u = maxWronskianRatio D S.finsuppStrictBound u ^ 14 := by
    rw [dEqAdd, dif_neg hM.1]
    show max (maxWronskianRatio D S.finsuppStrictBound u) (univSup_12 D S.finsuppStrictBound S.δ0 u) ^ 14 = _
    rw [max_eq_left hM.2.2.2.2.2]
  refine ⟨e, fun h0 => hsy.1 ?_⟩
  rw [e, h0, zero_pow (by norm_num)]

theorem prodLtPow_3 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I) (hM : PermCondition_3 u S q0 I)
    (C : Choice u S q0 I) (k : Fin 4) :
    (k ∈ I → S.finsuppStrictBound ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) = maxWronskianRatio D S.finsuppStrictBound u ^ 2) ∧
      (k ∉ I → S.finsuppStrictBound ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) < maxWronskianRatio D S.finsuppStrictBound u ^ 2) := by
  have hB := hM.2.1 (C.σ k) (C.E k) (C.neZeroIffExists_5 k)
  have hp : ∏ i, (u ∘ C.σ k) i = ∏ i, u i := Equiv.prod_comp (C.σ k) u
  have e : isUnitIffEval S.finsuppStrictBound (u ∘ C.σ k) (C.E k) = S.finsuppStrictBound ((∏ i, u i) ^ 2 * C.E k ^ 7 / u k) ^ 7 := by
    rw [isUnitIffEval, hp]
    simp [C.fix k]
  have e2 : maxWronskianRatio D S.finsuppStrictBound u ^ 14 = (maxWronskianRatio D S.finsuppStrictBound u ^ 2) ^ 7 := by rw [← pow_mul]
  rw [e, (powIdentity_963 hS hM).1, e2] at hB
  rw [C.fix k] at hB
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (hB.1 hk)
  · exact lt_of_pow_lt_pow_left₀ 7 zero_le (hB.2 hk)

theorem mulEqMvPolynomial_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I) (hM : PermCondition_3 u S q0 I)
    (C : Choice u S q0 I)
    (hg : ¬ S.finsuppStrictBound (gam D u) ^ 28 * S.finsuppStrictBound (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D S.finsuppStrictBound u)
    (hsq : S.finsuppStrictBound (gam D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u),
      u k * C.E k) ^ 14 * S.finsuppStrictBound (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D S.finsuppStrictBound u) :
    ∃ mvPolynomialInProof ∈ I, S.finsuppStrictBound (u mvPolynomialInProof) = maxCoordinateValuation S.finsuppStrictBound u ∧
      S.finsuppStrictBound (gam D u ^ 2) = S.finsuppStrictBound (u mvPolynomialInProof * C.E mvPolynomialInProof) ∧
      S.finsuppStrictBound (gam D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u),
        u k * C.E k) < S.finsuppStrictBound (u mvPolynomialInProof * C.E mvPolynomialInProof) ∧
      (∀ k, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u → k ∉ I → S.finsuppStrictBound (u k * C.E k) < S.finsuppStrictBound (u mvPolynomialInProof * C.E mvPolynomialInProof)) ∧
      (∀ k ∈ I, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u k * C.E k) = S.finsuppStrictBound (u mvPolynomialInProof * C.E mvPolynomialInProof)) ∧
      S.finsuppStrictBound (u mvPolynomialInProof * C.E mvPolynomialInProof) ^ 7 * S.finsuppStrictBound (∏ i, u i) ^ 2 = maxCoordinateValuation S.finsuppStrictBound u ^ 8 * maxWronskianRatio D S.finsuppStrictBound u ^ 2 := by
  have hs : SubMatrixRelEqCases D u := hS.2.1
  set P := ∏ i, u i with hP
  set N := maxCoordinateValuation S.finsuppStrictBound u with hN
  set e := maxWronskianRatio D S.finsuppStrictBound u with he
  set L := Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = N) with hL
  set err := gam D u ^ 2 + ∑ k ∈ L, u k * C.E k with hErrBound
  have hP0 : S.finsuppStrictBound P ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hs.ne i)
  have hP2 : S.finsuppStrictBound P ^ 2 ≠ 0 := pow_ne_zero _ hP0
  have inlInr : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr (hs.ne 0)))
    (Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ 0)))
  have hlev : ∀ k, S.finsuppStrictBound (u k) = N → S.finsuppStrictBound (u k * C.E k) ^ 7 * S.finsuppStrictBound P ^ 2 =
      N ^ 8 * S.finsuppStrictBound (P ^ 2 * C.E k ^ 7 / u k) := by
    intro k hk
    have e1 : (u k * C.E k) ^ 7 * P ^ 2 = u k ^ 8 * (P ^ 2 * C.E k ^ 7 / u k) := by
      have := hs.ne k
      field_simp
    rw [← map_pow, ← map_pow, ← map_mul, e1, map_mul, map_pow, hk]
  have hX := prodLtPow_3 hS hM C
  have hscImpl : linearIndependentGtSubmodule D S.finsuppStrictBound u = (N ^ 8 * e ^ 2) ^ 2 := by
    show e ^ 4 * N ^ 16 = (N ^ 8 * e ^ 2) ^ 2
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm]
  have hErrLePow : S.finsuppStrictBound err ^ 7 * S.finsuppStrictBound P ^ 2 < N ^ 8 * e ^ 2 := by
    have h := hsq
    rw [hscImpl] at h
    have e3Impl : S.finsuppStrictBound err ^ 14 * S.finsuppStrictBound P ^ 4 = (S.finsuppStrictBound err ^ 7 * S.finsuppStrictBound P ^ 2) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [e3Impl] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le h
  have hgam : N ^ 8 * e ^ 2 ≤ S.finsuppStrictBound (gam D u ^ 2) ^ 7 * S.finsuppStrictBound P ^ 2 := by
    by_contra h
    apply hg
    rw [hscImpl]
    have e3Impl : S.finsuppStrictBound (gam D u) ^ 28 * S.finsuppStrictBound P ^ 4 = (S.finsuppStrictBound (gam D u ^ 2) ^ 7 * S.finsuppStrictBound P ^ 2) ^ 2 := by
      rw [map_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    rw [e3Impl]
    exact pow_lt_pow_left₀ (not_le.mp h) zero_le (by norm_num)
  have hLeadEqInl : ∀ k ∈ I, S.finsuppStrictBound (u k) = N → S.finsuppStrictBound (u k * C.E k) ^ 7 * S.finsuppStrictBound P ^ 2 = N ^ 8 * e ^ 2 :=
    fun k hk hk' => by rw [hlev k hk', (hX k).1 hk]
  have hKNotMem : ∀ k, S.finsuppStrictBound (u k) = N → k ∉ I →
      S.finsuppStrictBound (u k * C.E k) ^ 7 * S.finsuppStrictBound P ^ 2 < N ^ 8 * e ^ 2 := fun k hk' hk => by
    rw [hlev k hk']
    exact mul_lt_mul_of_pos_left ((hX k).2 hk) (zero_lt_iff.mpr (pow_ne_zero _ inlInr))
  have e4 : gam D u ^ 2 = err - ∑ k ∈ L, u k * C.E k := by rw [hErrBound]; ring
  have hex : ∃ mvPolynomialInProof ∈ I, S.finsuppStrictBound (u mvPolynomialInProof) = N := by
    by_contra hno
    push Not at hno
    have hlt : ∀ k ∈ L, S.finsuppStrictBound (u k * C.E k) < S.finsuppStrictBound (gam D u ^ 2) := by
      intro k hk
      have hk' : S.finsuppStrictBound (u k) = N := (Finset.mem_filter.mp hk).2
      exact aLtB_5 hP2 (lt_of_lt_of_le (hKNotMem k hk' fun h => hno k h hk') hgam)
    have hLogEqBy_17 : S.finsuppStrictBound err < S.finsuppStrictBound (gam D u ^ 2) :=
      aLtB_5 hP2 (lt_of_lt_of_le hErrLePow hgam)
    have hsum : S.finsuppStrictBound (∑ k ∈ L, u k * C.E k) < S.finsuppStrictBound (gam D u ^ 2) :=
      Valuation.map_sum_lt _ (ne_of_gt (lt_of_le_of_lt zero_le hLogEqBy_17)) hlt
    have h5 := S.finsuppStrictBound.map_sub err (∑ k ∈ L, u k * C.E k)
    rw [← e4] at h5
    exact absurd (lt_of_le_of_lt h5 (max_lt hLogEqBy_17 hsum)) (lt_irrefl _)
  obtain ⟨mvPolynomialInProof, hMvPolynomialMemI, hk0Impl⟩ := hex
  have hA := hLeadEqInl mvPolynomialInProof hMvPolynomialMemI hk0Impl
  have hAI : ∀ k ∈ I, S.finsuppStrictBound (u k) = N → S.finsuppStrictBound (u k * C.E k) = S.finsuppStrictBound (u mvPolynomialInProof * C.E mvPolynomialInProof) :=
    fun k hk hk' => le_antisymm (aLeB_35 hP2 (by rw [hLeadEqInl k hk hk', hA]))
      (aLeB_35 hP2 (by rw [hLeadEqInl k hk hk', hA]))
  have hAn : ∀ k, S.finsuppStrictBound (u k) = N → k ∉ I → S.finsuppStrictBound (u k * C.E k) < S.finsuppStrictBound (u mvPolynomialInProof * C.E mvPolynomialInProof) :=
    fun k hk' hk => aLtB_5 hP2 (by rw [hA]; exact hKNotMem k hk' hk)
  have hErrIdentity_2 : S.finsuppStrictBound err < S.finsuppStrictBound (u mvPolynomialInProof * C.E mvPolynomialInProof) :=
    aLtB_5 hP2 (by rw [hA]; exact hErrLePow)
  refine ⟨mvPolynomialInProof, hMvPolynomialMemI, hk0Impl, le_antisymm ?_ (aLeB_35 hP2 (by rw [hA]; exact hgam)),
    hErrIdentity_2, hAn, hAI, hA⟩
  rw [e4]
  refine S.finsuppStrictBound.map_sub_le hErrIdentity_2.le (Valuation.map_sum_le _ fun k hk => ?_)
  have hk' : S.finsuppStrictBound (u k) = N := (Finset.mem_filter.mp hk).2
  by_cases hIccEqMemIcc : k ∈ I
  · exact (hAI k hIccEqMemIcc hk').le
  · exact (hAn k hk' hIccEqMemIcc).le

theorem notNeZeroIffExists {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ NonnegativeMaxNonnegativeCondition D w u) (ρ : Perm (Fin 4)) :
    ¬ CondSuccCondition D w (u ∘ ρ) := by
  intro h
  apply hz
  apply maxIdentitySwap D w u ρ
  refine ⟨0, ?_⟩
  have e : toFunInvFun 0 (u ∘ ρ) = u ∘ ρ := by
    funext x
    simp [toFunInvFun]
  rw [e]
  exact h.1

theorem iffSwapSucc {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hz : ¬ NonnegativeMaxNonnegativeCondition D w u) (ρ : Perm (Fin 4))
    (h0 : w (u (ρ 0)) = maxCoordinateValuation w u) (E : F) :
    GamEquivCondition D w δ q (u ∘ ρ) E ↔ E = prodMemF D δ q (u ∘ ρ) / u (ρ 0) := by
  have hN : ∀ i : Fin 3, ¬ CondSuccCondition D w (toFunInvFun i (u ∘ ρ)) := fun i =>
    notNeZeroIffExists D w u hz (ρ * swap 1 i.succ)
  have h0Impl : w ((u ∘ ρ) 0) = maxCoordinateValuation w (u ∘ ρ) := by rw [leAntisymmUnfoldEq_2]; exact h0
  constructor
  · rintro (⟨hn, -⟩ | ⟨-, ⟨-, hE⟩ | ⟨hlt, -⟩⟩)
    · exact absurd hn (notNeZeroIffExists D w u hz ρ)
    · exact hE
    · exact absurd h0Impl (ne_of_lt hlt)
  · intro hE
    exact Or.inr ⟨hN, Or.inl ⟨h0Impl, hE⟩⟩

theorem equivSumComp_8 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hs : SubMatrixRelEqCases D u) (σ : Perm (Fin 4)) : SubMatrixRelEqCases D (u ∘ σ) := by
  obtain ⟨i, j, hij⟩ := hs.atTopAlgebraMap
  exact ⟨(Equiv.sum_comp σ u).trans hs.eq, fun i => hs.ne _,
    fun i j h => hs.off _ _ (σ.injective.ne h), σ.symm i, σ.symm j, by simpa using hij⟩

theorem prodLePow_8 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I) (hM : PermCondition_3 u S q0 I)
    (ρ ρ' : Perm (Fin 4)) (hρ : ρ' 0 = ρ 0) (h0 : S.finsuppStrictBound (u (ρ 0)) = maxCoordinateValuation S.finsuppStrictBound u) :
    S.finsuppStrictBound ((∏ i, u i) ^ 2 * (prodMemF D S.δ0 q0 (u ∘ ρ) / u (ρ 0) -
      prodMemF D S.δ0 q0 (u ∘ ρ') / u (ρ 0)) ^ 7 / u (ρ 0)) ^ 7 ≤
      S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u := by
  have hs : SubMatrixRelEqCases D u := hS.2.1
  have hsvImpl := equivSumComp_8 hs ρ
  have hNlt := hS.1.2.2.2.1 K F D (u ∘ ρ) hsvImpl S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  have hsy := hS.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  have hE := (iffSwapSucc D S.finsuppStrictBound S.δ0 q0 u hM.1 ρ h0 _).mpr rfl
  have h0Impl : S.finsuppStrictBound (u (ρ' 0)) = maxCoordinateValuation S.finsuppStrictBound u := by rw [hρ]; exact h0
  have hEImpl := (iffSwapSucc D S.finsuppStrictBound S.δ0 q0 u hM.1 ρ' h0Impl _).mpr rfl
  have e : (u ∘ ρ) ∘ ⇑(ρ⁻¹ * ρ') = u ∘ ρ' := by
    funext x
    simp
  have hτ : (ρ⁻¹ * ρ') 0 = 0 := by
    simp [Perm.mul_apply, hρ]
  have h2 := (hNlt.2 _ hE).2 (ρ⁻¹ * ρ') _ hτ (by rw [e]; exact hEImpl)
  rw [hsy.2.1 ρ, hρ] at h2
  have hp : ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
  rw [isUnitIffEval, hp] at h2
  exact h2

theorem existsPerm_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I) {k l : Fin 4} (existsDenCast : k ≠ l) :
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = l ∧ S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u := by
  have key : ∀ k l : Fin 4, k ≠ l →
      (swap 0 k * swap 1 (swap 0 k l)) 0 = k ∧ (swap 0 k * swap 1 (swap 0 k l)) 1 = l := by
    decide
  obtain ⟨a0, a1⟩ := key k l existsDenCast
  set σ := swap 0 k * swap 1 (swap 0 k l)
  by_cases h3 : S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u
  · exact ⟨σ, a0, a1, h3⟩
  · have s0 : (swap (2 : Fin 4) 3) 0 = 0 := by decide
    have s1 : (swap (2 : Fin 4) 3) 1 = 1 := by decide
    have b0Impl : (σ * swap (2 : Fin 4) 3) 0 = k := by rw [Perm.mul_apply, s0]; exact a0
    have b1Impl : (σ * swap (2 : Fin 4) 3) 1 = l := by rw [Perm.mul_apply, s1]; exact a1
    refine ⟨σ * swap 2 3, b0Impl, b1Impl, ?_⟩
    have hlt : S.finsuppStrictBound (u (σ 3)) < maxCoordinateValuation S.finsuppStrictBound u :=
      lt_of_le_of_ne (Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ _)) h3
    have := ltOfLeOfNeLeSupLt hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hlt
    simpa using this

theorem gamIdentity_41 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (σ : Perm (Fin 4)) :
    gam D (u ∘ σ) = gam D u + 2 * (subringIdentity D (u (σ 0) / u 0) + subringIdentity D (u (σ 2) / u 2)) := by
  have hsum : ∑ m, subringIdentity D (u (σ m)) = ∑ m, subringIdentity D (u m) := Equiv.sum_comp σ (fun m => subringIdentity D (u m))
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum
  simp only [gam, Function.comp_apply]
  rw [subringIdentityIdentity_179 D (hu (σ 0)) (hu (σ 1)), subringIdentityIdentity_179 D (hu (σ 2)) (hu (σ 3)),
    subringIdentityIdentity_179 D (hu 0) (hu 1), subringIdentityIdentity_179 D (hu 2) (hu 3),
    subringIdentityIdentity_179 D (hu (σ 0)) (hu 0), subringIdentityIdentity_179 D (hu (σ 2)) (hu 2)]
  linear_combination (-1 : F) * hsum

theorem mulBoundInProof_292 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I) (σ : Perm (Fin 4))
    (h0 : S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u) (h1 : S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u) {a b : Fin 4}
    (hab : a ≠ b) : S.finsuppStrictBound (u (σ 2)) * S.finsuppStrictBound (u (σ 3)) ≤ S.finsuppStrictBound (u a) * S.finsuppStrictBound (u b) := by
  have hle : ∀ m, S.finsuppStrictBound (u m) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun m =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ m)
  have key : ∀ a b : Fin 4, a ≠ b → S.finsuppStrictBound (u b) < maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound (u (σ 2)) * S.finsuppStrictBound (u (σ 3)) ≤ S.finsuppStrictBound (u a) * S.finsuppStrictBound (u b) := by
    intro a b hab hb
    have ha : S.finsuppStrictBound (u a) = maxCoordinateValuation S.finsuppStrictBound u := ltOfLeOfNeLeSupLt hS b a (Ne.symm hab) hb
    obtain ⟨m, rfl⟩ : ∃ m, σ m = b := ⟨σ.symm b, by simp⟩
    have hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
    rcases hm with rfl | rfl | rfl | rfl
    · exact absurd h0 (ne_of_lt hb)
    · exact absurd h1 (ne_of_lt hb)
    · have h3 : S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u :=
        ltOfLeOfNeLeSupLt hS (σ 2) (σ 3) (σ.injective.ne (by decide)) hb
      rw [h3, ha, mul_comm]
    · have h2 : S.finsuppStrictBound (u (σ 2)) = maxCoordinateValuation S.finsuppStrictBound u :=
        ltOfLeOfNeLeSupLt hS (σ 3) (σ 2) (σ.injective.ne (by decide)) hb
      rw [h2, ha]
  by_cases hb : S.finsuppStrictBound (u b) = maxCoordinateValuation S.finsuppStrictBound u
  · by_cases ha : S.finsuppStrictBound (u a) = maxCoordinateValuation S.finsuppStrictBound u
    · rw [ha, hb]
      exact mul_le_mul' (hle _) (hle _)
    · have := key b a (Ne.symm hab) (lt_of_le_of_ne (hle a) ha)
      rwa [mul_comm (S.finsuppStrictBound (u b))] at this
  · exact key a b hab (lt_of_le_of_ne (hle b) hb)

theorem powIdentity_800 {F : Type} [Field F] (w : Valuation F Γ) {P x y z : F} (hy : y ≠ 0)
    {N : Γ} (minpolyInProof_4 : w y = N) (integerInProof_16 : w z = N) :
    w (z * x) ^ 7 * w P ^ 2 = N ^ 8 * w (P ^ 2 * x ^ 7 / y) := by
  have e : (z * x) ^ 7 * P ^ 2 = z ^ 7 * y * (P ^ 2 * x ^ 7 / y) := by
    field_simp
  rw [← map_pow, ← map_pow, ← map_mul, e, map_mul, map_mul, map_pow, minpolyInProof_4, integerInProof_16, ← pow_succ]

theorem aLePow_16 {a t e : Γ} (h : a ^ 7 ≤ t ^ 49 * e ^ 14) : a ≤ t ^ 7 * e ^ 2 := by
  have h2 : t ^ 49 * e ^ 14 = (t ^ 7 * e ^ 2) ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [h2] at h
  exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h

theorem powLeB_8 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {c B : Γ}
    (hx : w x ^ 7 * c ≤ B) (hy : w y ^ 7 * c ≤ B) : w (x + y) ^ 7 * c ≤ B := by
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le (w.map_add x y) 7)
    zero_le) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem subringIdentityLePow_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I) (σ : Perm (Fin 4))
    (h0 : S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u) (h1 : S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u) (a b : Fin 4) :
    S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3)) * subringIdentity D (u a / u b)) ^ 7 * S.finsuppStrictBound (∏ m, u m) ^ 2 ≤
      maxCoordinateValuation S.finsuppStrictBound u ^ 8 * maxWronskianRatio D S.finsuppStrictBound u ^ 2 := by
  have hs : SubMatrixRelEqCases D u := hS.2.1
  have hu := hs.ne
  by_cases hab : a = b
  · subst hab
    rw [div_self (hu a)]
    simp [subringIdentity]
  set N := maxCoordinateValuation S.finsuppStrictBound u
  set e := maxWronskianRatio D S.finsuppStrictBound u
  have inlInr : N ≠ 0 := by
    rw [← h0]
    exact S.finsuppStrictBound.ne_zero_iff.mpr (hu _)
  have hpp : ∀ i j, S.finsuppStrictBound (u i) * S.finsuppStrictBound (u j) * S.finsuppStrictBound (subringIdentity D (u i / u j)) ^ 7 ≤ e * N ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
      (Finset.mem_univ (i, j))
    change pp D S.finsuppStrictBound u i j ≤ e at h
    rw [pp, map_mul, map_mul, map_pow, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ inlInr))] at h
    exact h
  have hP : S.finsuppStrictBound (∏ m, u m) = N * N * (S.finsuppStrictBound (u (σ 2)) * S.finsuppStrictBound (u (σ 3))) := by
    rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, mul_assoc]
  have hq := mulBoundInProof_292 hS σ h0 h1 hab
  set a1 := S.finsuppStrictBound (u (σ 2)) * S.finsuppStrictBound (u (σ 3))
  set a2 := S.finsuppStrictBound (u a) * S.finsuppStrictBound (u b)
  have hA1 : a1 * S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3))) ^ 7 ≤ e * N ^ 2 := hpp (σ 2) (σ 3)
  have hA2 : a2 * S.finsuppStrictBound (subringIdentity D (u a / u b)) ^ 7 ≤ e * N ^ 2 := hpp a b
  have e1 : S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3)) * subringIdentity D (u a / u b)) ^ 7 * S.finsuppStrictBound (∏ m, u m) ^ 2 =
      (a1 * S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3))) ^ 7) * (a1 * S.finsuppStrictBound (subringIdentity D (u a / u b)) ^ 7) *
        (N ^ 2 * N ^ 2) := by
    rw [map_mul, mul_pow, hP]
    simp only [pow_two]
    ac_rfl
  rw [e1]
  calc (a1 * S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3))) ^ 7) * (a1 * S.finsuppStrictBound (subringIdentity D (u a / u b)) ^ 7) *
        (N ^ 2 * N ^ 2) ≤ (a1 * S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3))) ^ 7) *
        (a2 * S.finsuppStrictBound (subringIdentity D (u a / u b)) ^ 7) * (N ^ 2 * N ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hq zero_le) zero_le) zero_le
    _ ≤ (e * N ^ 2) * (e * N ^ 2) * (N ^ 2 * N ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul' hA1 hA2) zero_le
    _ = N ^ 8 * e ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem primrecSuccNonneg_11 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I) (hM : PermCondition_3 u S q0 I)
    (C : Choice u S q0 I) {k l : Fin 4} (existsDenCast : k ≠ l) (hk : S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u)
    (hl : S.finsuppStrictBound (u l) = maxCoordinateValuation S.finsuppStrictBound u) :
    ∃ i j : Fin 4, (∏ m, u m) = u k * u l * u i * u j ∧
      (pp D S.finsuppStrictBound u i j = maxWronskianRatio D S.finsuppStrictBound u → ∀ d, 0 ≤ primrecSucc (pp D (S.w d) u i j)) ∧
      S.finsuppStrictBound (u l * C.E k + u k * C.E l - subringIdentity D (u i / u j) * gam D u) ^ 7 *
        S.finsuppStrictBound (∏ m, u m) ^ 2 ≤ S.finsuppStrictBound 2 ^ 7 * (maxCoordinateValuation S.finsuppStrictBound u ^ 8 * maxWronskianRatio D S.finsuppStrictBound u ^ 2) := by
  have hs : SubMatrixRelEqCases D u := hS.2.1
  have hu := hs.ne
  obtain ⟨σ, h0, h1, h3⟩ := existsPerm_2 hS existsDenCast
  have hR := (powIdentity_963 hS hM).1
  have h0Impl : S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u := by rw [h0]; exact hk
  have h1Impl : S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u := by rw [h1]; exact hl
  refine ⟨σ 2, σ 3, ?_, hM.2.2.2.1 _ _, ?_⟩
  · rw [← Equiv.prod_comp σ u, Fin.prod_univ_four, h0, h1]
  set N := maxCoordinateValuation S.finsuppStrictBound u
  set e := maxWronskianRatio D S.finsuppStrictBound u
  set P := ∏ m, u m
  have naturalInProof_42 : C.E k = prodMemF D S.δ0 q0 (u ∘ C.σ k) / u k := by
    have := (iffSwapSucc D S.finsuppStrictBound S.δ0 q0 u hM.1 (C.σ k) (by rw [C.fix k]; exact hk)
      _).mp (C.neZeroIffExists_5 k)
    rwa [C.fix k] at this
  have hNormLeMul : C.E l = prodMemF D S.δ0 q0 (u ∘ C.σ l) / u l := by
    have := (iffSwapSucc D S.finsuppStrictBound S.δ0 q0 u hM.1 (C.σ l) (by rw [C.fix l]; exact hl)
      _).mp (C.neZeroIffExists_5 l)
    rwa [C.fix l] at this
  have ackBound_6 := prodLePow_8 hS hM (C.σ k) σ (by rw [h0, C.fix k])
    (by rw [C.fix k]; exact hk)
  rw [C.fix k, ← naturalInProof_42, hR] at ackBound_6
  have al := prodLePow_8 hS hM (C.σ l) (σ * swap 0 1) (by simp [h1, C.fix l])
    (by rw [C.fix l]; exact hl)
  have logInProof_5 : prodMemF D S.δ0 q0 (u ∘ ⇑(σ * swap (0 : Fin 4) 1)) = prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) := rfl
  rw [C.fix l, ← hNormLeMul, hR, logInProof_5] at al
  have hK : S.finsuppStrictBound (P ^ 2 * (prodMemF D S.δ0 q0 (u ∘ σ) / u k +
          u k * prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
          subringIdentity D (u (σ 2) / u (σ 3)) * gam D (u ∘ σ) / u l) ^ 7 / u k) ^ 7 ≤
        S.finsuppStrictBound 2 ^ 49 * e ^ 14 := by
    have := hM.2.2.2.2.1 σ h0Impl h1Impl h3
    rwa [h0, h1, hR] at this
  have fin : ∀ {x y z : F}, y ≠ 0 → S.finsuppStrictBound y = N → S.finsuppStrictBound z = N →
      S.finsuppStrictBound (P ^ 2 * x ^ 7 / y) ^ 7 ≤ S.finsuppStrictBound 2 ^ 49 * e ^ 14 →
      S.finsuppStrictBound (z * x) ^ 7 * S.finsuppStrictBound P ^ 2 ≤ S.finsuppStrictBound 2 ^ 7 * (N ^ 8 * e ^ 2) := by
    intro x y z hy minpolyInProof_4 integerInProof_16 h
    rw [powIdentity_800 S.finsuppStrictBound hy minpolyInProof_4 integerInProof_16, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (aLePow_16 h) zero_le
  have b1Impl := fin (hu k) hk hl hK
  have b2Impl := fin (hu k) hk hl ackBound_6
  have b3Impl := fin (hu l) hl hk al
  have two : ∀ a b : Fin 4, S.finsuppStrictBound (2 * (subringIdentity D (u (σ 2) / u (σ 3)) * subringIdentity D (u a / u b))) ^ 7 *
      S.finsuppStrictBound P ^ 2 ≤ S.finsuppStrictBound 2 ^ 7 * (N ^ 8 * e ^ 2) := by
    intro a b
    rw [map_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (subringIdentityLePow_2 hS σ h0Impl h1Impl a b) zero_le
  have b4Impl := powLeB_8 S.finsuppStrictBound (two (σ 0) 0) (two (σ 2) 2)
  have ident : u l * C.E k + u k * C.E l - subringIdentity D (u (σ 2) / u (σ 3)) * gam D u =
      u l * (prodMemF D S.δ0 q0 (u ∘ σ) / u k +
          u k * prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l ^ 2 -
          subringIdentity D (u (σ 2) / u (σ 3)) * gam D (u ∘ σ) / u l) +
        u l * (C.E k - prodMemF D S.δ0 q0 (u ∘ σ) / u k) +
        u k * (C.E l - prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u l) +
        (2 * (subringIdentity D (u (σ 2) / u (σ 3)) * subringIdentity D (u (σ 0) / u 0)) +
          2 * (subringIdentity D (u (σ 2) / u (σ 3)) * subringIdentity D (u (σ 2) / u 2))) := by
    rw [gamIdentity_41 D u hu σ]
    have := hu k
    have := hu l
    field_simp
    ring
  rw [ident]
  exact powLeB_8 S.finsuppStrictBound
    (powLeB_8 S.finsuppStrictBound (powLeB_8 S.finsuppStrictBound b1Impl b2Impl) b3Impl) b4Impl

theorem powLeB_4 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {B : Γ}
    (hx : w x ^ 7 ≤ B) (hy : w y ^ 7 ≤ B) : w (x + y) ^ 7 ≤ B := by
  refine le_trans (pow_le_pow_left₀ zero_le (w.map_add x y) 7) ?_
  rcases le_total (w x) (w y) with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem powLeB_7 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {B : Γ}
    (hx : w x ^ 7 ≤ B) (hy : w y ^ 7 ≤ B) : w (x - y) ^ 7 ≤ B := by
  rw [sub_eq_add_neg]
  exact powLeB_4 w hx (by rwa [Valuation.map_neg])

theorem sumLeB_9 {F ι : Type} [Field F] (w : Valuation F Γ) (s : Finset ι) (f : ι → F)
    {B : Γ} (h : ∀ i ∈ s, w (f i) ^ 7 ≤ B) : w (∑ i ∈ s, f i) ^ 7 ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact powLeB_4 w (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem sumMembership_88 {F ι : Type} [Field F] (w : Valuation F Γ) (s : Finset ι)
    (f : ι → F) (h : ∀ i ∈ s, NeZeroIffExistsCondition (w (f i))) :
    NeZeroIffExistsCondition (w (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [NeZeroIffExistsCondition]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((h a (Finset.mem_insert_self a s)).maxInProof_90
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).inlAbsurd_2 (w.map_add _ _)

theorem maxInlAbsurd_2 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : NeZeroIffExistsCondition (w x)) (hy : NeZeroIffExistsCondition (w y)) :
    NeZeroIffExistsCondition (w (x + y)) := (hx.maxInProof_90 hy).inlAbsurd_2 (w.map_add _ _)

theorem maxInlAbsurd {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : NeZeroIffExistsCondition (w x)) (hy : NeZeroIffExistsCondition (w y)) :
    NeZeroIffExistsCondition (w (x - y)) := (hx.maxInProof_90 hy).inlAbsurd_2 (w.map_sub _ _)

theorem oneBound_384 {F : Type} [Field F] (w : Valuation F Γ) (m : ℕ) : w (m : F) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact w.map_add_le ih (by rw [map_one])

theorem mulEqAlgebraMap_7 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) (h2 : NeZeroIffExistsCondition (S.w d 2))
    {a y naturalInProof_38 : F} {c : K} {n : ℤ} (hn : 0 < n) (ha : S.w d a = 1)
    (hc : S.w d (algebraMap K F c) = 1) (hδ : NeZeroIffExistsCondition (S.w d naturalInProof_38))
    (hy : y ^ 7 = a * (algebraMap K F c + naturalInProof_38))
    (hay : S.w d (a + y) ^ 7 ≤ multiplicativeOfAdd_12 n) :
    ∃ (κ : K) (η g r : F), a * y = algebraMap K F κ + η ^ 8 * g + r ∧ S.w d g ≤ 1 ∧
      S.w d η ^ 14 ≤ multiplicativeOfAdd_12 n ∧ NeZeroIffExistsCondition (S.w d r) := by
  set v := S.w d
  set C := algebraMap K F c with hC
  have hC0Impl : C ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  have hByIdentity_582 : multiplicativeOfAdd_12 n < 1 := by
    rw [← oneIdentity_444]
    exact inrLt hn
  have hv1 : v (C + naturalInProof_38) = 1 := by
    rw [add_comm, v.map_add_eq_of_lt_right (by rw [hc]; exact hδ.aLtOne_2), hc]
  have hy1 : v y = 1 := by
    have h7 : v y ^ 7 = 1 ^ 7 := by rw [← map_pow, hy, map_mul, ha, hv1, one_pow, one_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h7
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hy1
    exact zero_ne_one hy1
  have e6 : y ^ 6 + C = (C * (a + y) + a * naturalInProof_38) / y := by
    field_simp
    linear_combination hy
  have h6Impl : v (y ^ 6 + C) ^ 7 ≤ multiplicativeOfAdd_12 n := by
    rw [e6, map_div₀, hy1, div_one]
    refine powLeB_4 v ?_ ?_
    · rw [map_mul, hc, one_mul]
      exact hay
    · rw [map_mul, ha, one_mul]
      exact (hδ.existsEqSuccOfNeZeroPowSucc (by norm_num)).aStrictBound_6 n |>.le
  obtain ⟨c', hc'⟩ := S.value d y (le_of_eq hy1)
  set cc := algebraMap K F c' with hcc
  set η := y - cc with hη
  have hOneBound_22 : v η < 1 := hc'
  have hcc1 : v cc = 1 := by
    have : v (cc - y) < v y := by rw [v.map_sub_swap, hy1]; exact hOneBound_22
    rw [v.map_eq_of_sub_lt this, hy1]
  have hExpEqBy_30 : v cc ≤ 1 := le_of_eq hcc1
  have hLe_71 : v η ≤ 1 := le_of_lt hOneBound_22
  have hyc : y = cc + η := by rw [hη]; ring
  have hQ : ∀ (m : ℕ) (i j : ℕ), v ((m : F) * cc ^ i * η ^ j) ≤ 1 := by
    intro m i j
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_one' (mul_le_one' (oneBound_384 v m) (pow_le_one' hExpEqBy_30 i))
      (pow_le_one' hLe_71 j)
  set T := cc ^ 4 * η ^ 2 + (cc ^ 2 * η ^ 4 + η ^ 6) with hT
  set Q := ((3 : ℕ) : F) * cc ^ 5 * η ^ 1 + ((7 : ℕ) : F) * cc ^ 4 * η ^ 2 +
    ((10 : ℕ) : F) * cc ^ 3 * η ^ 3 + ((7 : ℕ) : F) * cc ^ 2 * η ^ 4 +
    ((3 : ℕ) : F) * cc ^ 1 * η ^ 5 with hQEqAdd
  have hQ1Impl : v Q ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) ?_) ?_ <;>
      exact hQ _ _ _
  have hPowIdentity_349 : y ^ 6 + C = (cc ^ 6 + C) + T + 2 * Q := by
    rw [hyc, hT, hQEqAdd]
    push_cast
    ring
  have hT2Impl : v T = v η ^ 2 := by
    by_cases hValueNonneg_21 : η = 0
    · rw [hT, hValueNonneg_21]
      simp
    have hpos : 0 < v η := zero_lt_iff.mpr (v.ne_zero_iff.mpr hValueNonneg_21)
    have hlt : v (cc ^ 2 * η ^ 4 + η ^ 6) < v (cc ^ 4 * η ^ 2) := by
      rw [map_mul, map_pow, map_pow, hcc1, one_pow, one_mul]
      have hLogIdentity_62 : v (cc ^ 2 * η ^ 4 + η ^ 6) ≤ v η ^ 4 :=
        v.map_add_le (by rw [map_mul, map_pow, map_pow, hcc1, one_pow, one_mul])
          (by rw [map_pow]; exact pow_le_pow_right_of_le_one' hLe_71 (by norm_num))
      exact lt_of_le_of_lt hLogIdentity_62 (pow_lt_pow_right_of_lt_one₀ hpos hOneBound_22 (by norm_num))
    rw [hT, v.map_add_eq_of_lt_left hlt, map_mul, map_pow, map_pow, hcc1, one_pow, one_mul]
  have hMulLeQ_2 : NeZeroIffExistsCondition (v (2 * Q)) := by
    rw [map_mul]
    exact h2.inlAbsurdMulLeOfLeOneRight hQ1Impl
  have hk1Impl : NeZeroIffExistsCondition (v (algebraMap K F (c' ^ 6 + c))) := by
    apply algebraMapInProof_86 S d
    have e1 : algebraMap K F (c' ^ 6 + c) = (y ^ 6 + C) - T - 2 * Q := by
      rw [hPowIdentity_349, map_add, map_pow]
      ring
    rw [e1]
    refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (lt_of_le_of_lt (v.map_sub _ _)
      (max_lt ?_ ?_)) hMulLeQ_2.aLtOne_2)
    · exact lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [one_pow]; exact lt_of_le_of_lt h6Impl hByIdentity_582)
    · rw [hT2Impl]
      exact pow_lt_one₀ zero_le hOneBound_22 (by norm_num)
  have hPowEqBy_152 : v η ^ 14 ≤ multiplicativeOfAdd_12 n := by
    have e1 : T = (y ^ 6 + C) - algebraMap K F (c' ^ 6 + c) - 2 * Q := by
      rw [hPowIdentity_349, map_add, map_pow]
      ring
    have : v T ^ 7 ≤ multiplicativeOfAdd_12 n := by
      rw [e1]
      exact powLeB_7 v (powLeB_7 v h6Impl
        ((hk1Impl.existsEqSuccOfNeZeroPowSucc (by norm_num)).aStrictBound_6 n).le)
        ((hMulLeQ_2.existsEqSuccOfNeZeroPowSucc (by norm_num)).aStrictBound_6 n).le
    rw [hT2Impl, ← pow_mul] at this
    exact this
  set hMap_69 := ((4 : ℕ) : F) * cc ^ 7 * η ^ 1 + ((14 : ℕ) : F) * cc ^ 6 * η ^ 2 +
    ((28 : ℕ) : F) * cc ^ 5 * η ^ 3 + ((35 : ℕ) : F) * cc ^ 4 * η ^ 4 +
    ((28 : ℕ) : F) * cc ^ 3 * η ^ 5 + ((14 : ℕ) : F) * cc ^ 2 * η ^ 6 +
    ((4 : ℕ) : F) * cc ^ 1 * η ^ 7 with neZeroIffExists_10
  have hByIdentity_490 : v hMap_69 ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;> exact hQ _ _ _
  refine ⟨c' ^ 8 / c, η, C⁻¹, (2 * hMap_69 - a * naturalInProof_38 * y) / C, ?_, ?_, hPowEqBy_152, ?_⟩
  · have e8 : y ^ 8 = cc ^ 8 + η ^ 8 + 2 * hMap_69 := by
      rw [hyc, neZeroIffExists_10]
      push_cast
      ring
    have hMulEqPow_4 : a * y = (y ^ 8 - a * naturalInProof_38 * y) / C := by
      rw [eq_div_iff hC0Impl]
      linear_combination (-y) * hy
    rw [map_div₀, map_pow, hMulEqPow_4, e8]
    ring
  · rw [map_inv₀, hc, inv_one]
  · rw [map_div₀, hc, div_one]
    refine maxInlAbsurd v (by rw [map_mul]; exact h2.inlAbsurdMulLeOfLeOneRight hByIdentity_490) ?_
    rw [map_mul, map_mul, ha, hy1, one_mul, mul_one]
    exact hδ

theorem neZeroIffSizeEq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (d : S.Dir)
    {k : Fin 4} (hk : S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u) (ho : primrecSucc (S.w d (u k)) = primrecSucc (maxCoordinateValuation (S.w d) u)) :
    S.w d (u k) = maxCoordinateValuation (S.w d) u := by
  obtain ⟨a, ha, ha0⟩ := existsExistsMemEqSupUniv_12 S u hu d
  rw [ha] at ho ⊢
  refine aEqB_111 ((S.w d).ne_zero_iff.mpr (hu k)) ((S.w d).ne_zero_iff.mpr (hu a))
    ?_ ho
  rw [S.size, S.size, hk, ha0]

theorem algebraMapEqOne_32 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) (c : K)
    (h : S.finsuppStrictBound (algebraMap K F c) = 1) : S.w d (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := by
    intro h'
    rw [h', map_zero] at h
    exact zero_ne_one h
  refine aEqB_111 ((S.w d).ne_zero_iff.mpr h0) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const, primrecSuccIdentity_178.2]

theorem powEqMul_66 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) {G U X : F} {e N : Γ} {n : ℤ}
    (he : e ≠ 0) (hN : N ≠ 0) (hG : S.finsuppStrictBound G = e * N ^ 4) (hU : S.finsuppStrictBound U = N) (hX : S.finsuppStrictBound X = e ^ 2)
    (differentiableAtInProof_33 : primrecSucc (S.w d G) = 4 * primrecSucc (S.w d U) + n) (hDerivativeIdentity_3 : primrecSucc (S.w d X) = 0) :
    S.w d (G ^ 2 / (U ^ 8 * X)) = multiplicativeOfAdd_12 (2 * n) := by
  have hG0Impl : G ≠ 0 := fun h => by
    rw [h, map_zero] at hG
    exact mul_ne_zero he (pow_ne_zero _ hN) hG.symm
  have hU0Impl : U ≠ 0 := fun h => by rw [h, map_zero] at hU; exact hN hU.symm
  have hClosedBallMembership : X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have hZImpl : G ^ 2 / (U ^ 8 * X) ≠ 0 := div_ne_zero (pow_ne_zero _ hG0Impl)
    (mul_ne_zero (pow_ne_zero _ hU0Impl) hClosedBallMembership)
  obtain ⟨t0, t1, t2⟩ := primrecSuccDistinct_5 (2 * n)
  have hPowIdentity_769 : S.finsuppStrictBound (G ^ 2 / (U ^ 8 * X)) = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hG, hU, hX,
      div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ he)), mul_pow, ← pow_mul,
      mul_comm]
  have hvImpl : ∀ x : F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  refine aEqB_111 (hvImpl _ hZImpl) t0 ?_ ?_
  · rw [S.size, hPowIdentity_769, primrecSuccIdentity_178.1, t1]
  · rw [t2, map_div₀, primrecSuccIdentity_237 (hvImpl _ (pow_ne_zero _ hG0Impl))
      (hvImpl _ (mul_ne_zero (pow_ne_zero _ hU0Impl) hClosedBallMembership)), map_mul,
      primrecSuccIdentity_184 (hvImpl _ (pow_ne_zero _ hU0Impl)) (hvImpl _ hClosedBallMembership), map_pow, map_pow,
      primrecSuccIdentity_232 (hvImpl _ hG0Impl), primrecSuccIdentity_232 (hvImpl _ hU0Impl), differentiableAtInProof_33, hDerivativeIdentity_3]
    push_cast
    ring

theorem mulBoundInProof_462 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) {Y H B X : F} {e : Γ} {n : ℤ}
    (he : e ≠ 0) (hY : S.finsuppStrictBound Y ≤ e) (differentiableOnBall_3 : S.finsuppStrictBound Y = e → 0 ≤ primrecSucc (S.w d Y)) (hH : S.finsuppStrictBound H = e)
    (differentiableOnBall_4 : primrecSucc (S.w d H) = n) (hB : S.finsuppStrictBound B = 1) (hBd : S.w d B = 1) (hX : S.finsuppStrictBound X = e ^ 2)
    (hDerivativeIdentity_3 : primrecSucc (S.w d X) = 0) : S.w d (Y * H * B / X) ≤ multiplicativeOfAdd_12 n := by
  by_cases hY0Impl : Y = 0
  · rw [hY0Impl, zero_mul, zero_mul, zero_div, map_zero]
    exact zero_le
  have hH0 : H ≠ 0 := fun h => by rw [h, map_zero] at hH; exact he hH.symm
  have hB0 : B ≠ 0 := fun h => by rw [h, map_zero] at hB; exact zero_ne_one hB
  have hClosedBallMembership : X ≠ 0 := fun h => by rw [h, map_zero] at hX; exact pow_ne_zero _ he hX.symm
  have hvImpl : ∀ x : F, x ≠ 0 → S.w d x ≠ 0 := fun x hx => (S.w d).ne_zero_iff.mpr hx
  have hZImpl : Y * H * B / X ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero hY0Impl hH0) hB0) hClosedBallMembership
  have hPowIdentity_769 : S.finsuppStrictBound (Y * H * B / X) = S.finsuppStrictBound Y * e / e ^ 2 := by
    rw [map_div₀, map_mul, map_mul, hH, hB, hX, mul_one]
  have hle : S.finsuppStrictBound (Y * H * B / X) ≤ 1 := by
    rw [hPowIdentity_769, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ he)), pow_two]
    exact mul_le_mul_of_nonneg_right hY zero_le
  rcases hle.lt_or_eq with hlt | heq
  · have := divNeZeroSize S d one_ne_zero (x := Y * H * B / X) (by rwa [map_one])
    rw [div_one] at this
    exact (this.aStrictBound_6 n).le
  · have hDifferentiableOnIdentity : S.finsuppStrictBound Y = e := by
      rw [hPowIdentity_769, div_eq_one_iff_eq (pow_ne_zero _ he), pow_two] at heq
      exact mul_right_cancel₀ he heq
    refine aBound_20 (hvImpl _ hZImpl) (by rw [S.size, heq, primrecSuccIdentity_178.1]) ?_
    rw [map_div₀, primrecSuccIdentity_237 (hvImpl _ (mul_ne_zero (mul_ne_zero hY0Impl hH0) hB0)) (hvImpl _ hClosedBallMembership),
      map_mul, map_mul, primrecSuccIdentity_184 (mul_ne_zero (hvImpl _ hY0Impl) (hvImpl _ hH0)) (hvImpl _ hB0),
      primrecSuccIdentity_184 (hvImpl _ hY0Impl) (hvImpl _ hH0), hBd, primrecSuccIdentity_178.2, differentiableOnBall_4, hDerivativeIdentity_3]
    have := differentiableOnBall_3 hDifferentiableOnIdentity
    omega

theorem powEqMatrix_12 {F : Type} [Field F] (ul hPowIdentity_18 AnalyticOnNhdBallMapsToKroneckerData ackIterateSuccApply P cl matrixInProof_23 : F) (h1 : ul ≠ 0)
    (h2 : hPowIdentity_18 ≠ 0) (h4 : ackIterateSuccApply ≠ 0) (h5 : P ≠ 0) (h7 : matrixInProof_23 ≠ 0) :
    (AnalyticOnNhdBallMapsToKroneckerData / ackIterateSuccApply) ^ 7 = ul / hPowIdentity_18 * (cl / matrixInProof_23 + ((P ^ 2 * AnalyticOnNhdBallMapsToKroneckerData ^ 7 / ul - cl) * matrixInProof_23 -
      (P ^ 2 * ackIterateSuccApply ^ 7 / hPowIdentity_18 - matrixInProof_23) * cl) / ((P ^ 2 * ackIterateSuccApply ^ 7 / hPowIdentity_18) * matrixInProof_23)) := by
  field_simp
  ring

theorem mvPolynomialEqAlgebraMap_30 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I) (hM : PermCondition_3 u S q0 I)
    (C : Choice u S q0 I) (d : S.Dir) {mvPolynomialInProof l : Fin 4} (hMvPolynomialMemI : mvPolynomialInProof ∈ I)
    (hk0Impl : S.finsuppStrictBound (u mvPolynomialInProof) = maxCoordinateValuation S.finsuppStrictBound u) (hLMemI : l ∈ I) (hGLeLamIdentity : S.finsuppStrictBound (u l) = maxCoordinateValuation S.finsuppStrictBound u) (existsDenCast : mvPolynomialInProof ≠ l)
    (hlev : S.finsuppStrictBound (u mvPolynomialInProof * C.E mvPolynomialInProof) ^ 7 * S.finsuppStrictBound (∏ i, u i) ^ 2 = maxCoordinateValuation S.finsuppStrictBound u ^ 8 * maxWronskianRatio D S.finsuppStrictBound u ^ 2)
    (hG0Impl : S.finsuppStrictBound ((∏ i, u i) * gam D u ^ 7) = maxWronskianRatio D S.finsuppStrictBound u * maxCoordinateValuation S.finsuppStrictBound u ^ 4)
    (hUdImpl : S.w d (u mvPolynomialInProof) = maxCoordinateValuation (S.w d) u) {n : ℤ} (hn : 0 < n)
    (hnd : primrecSucc (S.w d ((∏ i, u i) * gam D u ^ 7)) = 4 * primrecSucc (maxCoordinateValuation (S.w d) u) + n)
    (neZeroIffExists_6 : S.w d (u l) = maxCoordinateValuation (S.w d) u) :
    ∃ (κ : K) (η g r : F), u l * C.E l / (u mvPolynomialInProof * C.E mvPolynomialInProof) = algebraMap K F κ + η ^ 8 * g + r ∧
      S.w d g ≤ 1 ∧ S.w d η ^ 14 ≤ multiplicativeOfAdd_12 n ∧ NeZeroIffExistsCondition (S.w d r) := by
  have hs : SubMatrixRelEqCases D u := hS.2.1
  have hu := hs.ne
  obtain ⟨hR, he0⟩ := powIdentity_963 hS hM
  have hX := prodLtPow_3 hS hM C
  set P := ∏ i, u i with hPdef
  set N := maxCoordinateValuation S.finsuppStrictBound u with hXIdentity_2
  set e := maxWronskianRatio D S.finsuppStrictBound u with hedef
  set argInProof_2 := maxCoordinateValuation (S.w d) u with argInProof_24
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have inlInr : N ≠ 0 := by rw [← hk0Impl]; exact S.finsuppStrictBound.ne_zero_iff.mpr (hu mvPolynomialInProof)
  have hProdNeZeroIffDistinct : argInProof_2 ≠ 0 := by rw [← hUdImpl]; exact (S.w d).ne_zero_iff.mpr (hu mvPolynomialInProof)
  have hE0 : ∀ k ∈ I, C.E k ≠ 0 := by
    intro k hk h
    have := (hX k).1 hk
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  have hBoundedDegreeIdentity : ∀ k ∈ I, P ^ 2 * C.E k ^ 7 / u k ≠ 0 := fun k hk =>
    div_ne_zero (mul_ne_zero (pow_ne_zero _ hP0) (pow_ne_zero _ (hE0 k hk))) (hu k)
  set A := u mvPolynomialInProof * C.E mvPolynomialInProof with hAEqAdd
  have hA0Impl : A ≠ 0 := mul_ne_zero (hu mvPolynomialInProof) (hE0 mvPolynomialInProof hMvPolynomialMemI)
  have hwA : S.finsuppStrictBound A ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mpr hA0Impl
  have hDerivativeIdentity_3 : ∀ k ∈ I, primrecSucc (S.w d (P ^ 2 * C.E k ^ 7 / u k)) = 0 := fun k hk => by
    have := (hM.2.2.1 (C.σ k) (C.E k) (C.neZeroIffExists_5 k) (by rw [C.fix k]; exact hk)).1 d
    rwa [C.fix k] at this
  have hUnfoldIdentity_8 : gam D u ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero, map_zero] at hG0Impl
    exact mul_ne_zero he0 (pow_ne_zero _ inlInr) hG0Impl.symm
  have h2s : S.finsuppStrictBound (2 : F) < 1 := by
    have := S.small
    simpa using this
  have h2 : NeZeroIffExistsCondition (S.w d 2) := by
    have := divNeZeroSize S d one_ne_zero (x := (2 : F)) (by rwa [map_one])
    rwa [div_one] at this
  obtain ⟨i, j, hprodImpl, hpp, hb⟩ := primrecSuccNonneg_11 hS hM C existsDenCast hk0Impl hGLeLamIdentity
  set B := u l * C.E mvPolynomialInProof + u mvPolynomialInProof * C.E l with hBdefImpl
  have hrem : S.finsuppStrictBound (B - subringIdentity D (u i / u j) * gam D u) < S.finsuppStrictBound A := by
    have h1 : S.finsuppStrictBound (B - subringIdentity D (u i / u j) * gam D u) ^ 7 * S.finsuppStrictBound P ^ 2 ≤
        (S.finsuppStrictBound 2 * S.finsuppStrictBound A) ^ 7 * S.finsuppStrictBound P ^ 2 := by
      rw [mul_pow, mul_assoc, hlev]
      exact hb
    exact lt_of_le_of_lt (aLeB_35 (pow_ne_zero _ (S.finsuppStrictBound.ne_zero_iff.mpr hP0)) h1)
      (mul_lt_of_lt_one_left (zero_lt_iff.mpr hwA) h2s)
  have t1 := divNeZeroSize S d hA0Impl hrem
  have hom : S.w d (subringIdentity D (u i / u j) * gam D u / A) ^ 7 ≤ multiplicativeOfAdd_12 n := by
    have iooCarrier : (subringIdentity D (u i / u j) * gam D u / A) ^ 7 =
        (u i * u j * subringIdentity D (u i / u j) ^ 7 / u mvPolynomialInProof ^ 2) * (P * gam D u ^ 7 / u mvPolynomialInProof ^ 4) *
          (u l / u mvPolynomialInProof) / (P ^ 2 * C.E mvPolynomialInProof ^ 7 / u mvPolynomialInProof) := by
      rw [hAEqAdd, hPdef, hprodImpl]
      have := hu i
      have := hu j
      have := hu l
      have := hu mvPolynomialInProof
      have := hE0 mvPolynomialInProof hMvPolynomialMemI
      field_simp
    rw [← map_pow, iooCarrier]
    refine mulBoundInProof_462 S d he0 ?_ ?_ ?_ ?_ ?_ ?_ ((hX mvPolynomialInProof).1 hMvPolynomialMemI) (hDerivativeIdentity_3 mvPolynomialInProof hMvPolynomialMemI)
    · have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.finsuppStrictBound u c.1 c.2)
        (Finset.mem_univ (i, j))
      change pp D S.finsuppStrictBound u i j ≤ e at h
      rw [pp] at h
      rw [map_div₀, map_pow, hk0Impl]
      exact h
    · intro h
      have h' : pp D S.finsuppStrictBound u i j = e := by
        rw [pp]
        rw [map_div₀, map_pow, hk0Impl] at h
        exact h
      have := hpp h' d
      rw [pp] at this
      rw [map_div₀, map_pow, hUdImpl]
      exact this
    · rw [map_div₀, map_pow, hG0Impl, hk0Impl, mul_div_cancel_right₀ _ (pow_ne_zero _ inlInr)]
    · rw [map_div₀, map_pow (S.w d) (u mvPolynomialInProof), primrecSuccIdentity_237 ((S.w d).ne_zero_iff.mpr (mul_ne_zero hP0
        (pow_ne_zero _ hUnfoldIdentity_8))) (pow_ne_zero _ ((S.w d).ne_zero_iff.mpr (hu mvPolynomialInProof))),
        primrecSuccIdentity_232 ((S.w d).ne_zero_iff.mpr (hu mvPolynomialInProof)), hnd, hUdImpl]
      push_cast
      ring
    · rw [map_div₀, hGLeLamIdentity, hk0Impl, div_self inlInr]
    · rw [map_div₀, neZeroIffExists_6, hUdImpl, div_self hProdNeZeroIffDistinct]
  have hBA : S.w d (B / A) ^ 7 ≤ multiplicativeOfAdd_12 n := by
    have e1 : B / A = (B - subringIdentity D (u i / u j) * gam D u) / A + subringIdentity D (u i / u j) * gam D u / A := by
      ring
    rw [e1]
    exact powLeB_4 _ ((t1.existsEqSuccOfNeZeroPowSucc (by norm_num)).aStrictBound_6 n).le hom
  have algebraMapInProof_149 : ∀ k ∈ I, S.finsuppStrictBound (algebraMap K F (C.c k)) = e ^ 2 := fun k hk => by
    rw [← (hX k).1 hk]
    refine S.finsuppStrictBound.map_eq_of_sub_lt ?_
    rw [S.finsuppStrictBound.map_sub_swap]
    exact C.coeffEqSupport k hk
  have hc1 : S.finsuppStrictBound (algebraMap K F (C.c l / C.c mvPolynomialInProof)) = 1 := by
    rw [map_div₀, map_div₀, algebraMapInProof_149 l hLMemI, algebraMapInProof_149 mvPolynomialInProof hMvPolynomialMemI, div_self (pow_ne_zero _ he0)]
  have hcd := algebraMapEqOne_32 S d _ hc1
  have hc0 : ∀ k ∈ I, algebraMap K F (C.c k) ≠ 0 := fun k hk h => by
    have := algebraMapInProof_149 k hk
    rw [h, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set hExpIdentityIdentity := P ^ 2 * C.E l ^ 7 / u l with neZeroIffExists_8
  set submoduleExpIdentity_31 := P ^ 2 * C.E mvPolynomialInProof ^ 7 / u mvPolynomialInProof with mvPolynomialInProof_1068
  set cl := algebraMap K F (C.c l)
  set matrixInProof_23 := algebraMap K F (C.c mvPolynomialInProof)
  have hδ : NeZeroIffExistsCondition (S.w d (((hExpIdentityIdentity - cl) * matrixInProof_23 - (submoduleExpIdentity_31 - matrixInProof_23) * cl) / (submoduleExpIdentity_31 * matrixInProof_23))) := by
    refine divNeZeroSize S d (mul_ne_zero (hBoundedDegreeIdentity mvPolynomialInProof hMvPolynomialMemI) (hc0 mvPolynomialInProof hMvPolynomialMemI)) ?_
    rw [map_mul, (hX mvPolynomialInProof).1 hMvPolynomialMemI, algebraMapInProof_149 mvPolynomialInProof hMvPolynomialMemI]
    refine lt_of_le_of_lt (S.finsuppStrictBound.map_sub _ _) (max_lt ?_ ?_)
    · rw [map_mul, algebraMapInProof_149 mvPolynomialInProof hMvPolynomialMemI]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX l).1 hLMemI]
      exact C.coeffEqSupport l hLMemI
    · rw [map_mul, algebraMapInProof_149 l hLMemI]
      refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.mpr (pow_ne_zero _ he0))
      rw [← (hX mvPolynomialInProof).1 hMvPolynomialMemI]
      exact C.coeffEqSupport mvPolynomialInProof hMvPolynomialMemI
  have hNeZeroIffExists_9 := hBoundedDegreeIdentity l hLMemI
  have hMvPolynomialIdentity_140 := hBoundedDegreeIdentity mvPolynomialInProof hMvPolynomialMemI
  have hcl0 := hc0 l hLMemI
  have hMvPolynomialIdentity_47 := hc0 mvPolynomialInProof hMvPolynomialMemI
  have hNeZeroIffExists := hE0 l hLMemI
  have hIntegralNonnegIdentity := hE0 mvPolynomialInProof hMvPolynomialMemI
  have hul := hu l
  have hNIdentity_2 := hu mvPolynomialInProof
  obtain ⟨κ, η, g, r, hr, hg1, hη, htrImpl⟩ := mulEqAlgebraMap_7 S d h2 (a := u l / u mvPolynomialInProof)
    (y := C.E l / C.E mvPolynomialInProof) (naturalInProof_38 := ((hExpIdentityIdentity - cl) * matrixInProof_23 - (submoduleExpIdentity_31 - matrixInProof_23) * cl) / (submoduleExpIdentity_31 * matrixInProof_23))
    (c := C.c l / C.c mvPolynomialInProof) hn (by rw [map_div₀, neZeroIffExists_6, hUdImpl, div_self hProdNeZeroIffDistinct]) hcd hδ
    (by
      rw [map_div₀]
      exact powEqMatrix_12 _ _ _ _ _ _ _ hul hNIdentity_2 hIntegralNonnegIdentity hP0 hMvPolynomialIdentity_47)
    (by
      have e1 : u l / u mvPolynomialInProof + C.E l / C.E mvPolynomialInProof = B / A := by
        rw [hBdefImpl, hAEqAdd]
        field_simp
      rw [e1]
      exact hBA)
  refine ⟨κ, η, g, r, ?_, hg1, hη, htrImpl⟩
  rw [← hr, hAEqAdd]
  field_simp

theorem powIdentity_632 {F : Type} [Field F] (g U E P : F) (hU : U ≠ 0) (hE : E ≠ 0)
    (hP : P ≠ 0) : (g ^ 2 / (U * E)) ^ 7 = (P * g ^ 7) ^ 2 / (U ^ 8 * (P ^ 2 * E ^ 7 / U)) := by
  field_simp

theorem mvPolynomialPowIdentity {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (hM : PermCondition_3 u S q0 I) (C : Choice u S q0 I)
    (hg : ¬ S.finsuppStrictBound (gam D u) ^ 28 * S.finsuppStrictBound (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D S.finsuppStrictBound u)
    (hsq : S.finsuppStrictBound (gam D u ^ 2 + ∑ k ∈ Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u),
      u k * C.E k) ^ 14 * S.finsuppStrictBound (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D S.finsuppStrictBound u)
    (d : S.Dir) (hd : 4 * primrecSucc (maxCoordinateValuation (S.w d) u) < primrecSucc (S.w d ((∏ i, u i) * gam D u ^ 7)))
    (hat : ∀ k ∈ I, S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u → primrecSucc (S.w d (u k)) = primrecSucc (maxCoordinateValuation (S.w d) u)) :
    False := by
  have hs : SubMatrixRelEqCases D u := hS.2.1
  have hu := hs.ne
  obtain ⟨mvPolynomialInProof, hMvPolynomialMemI, hk0Impl, hgA, hErrIdentity_2, hAn, -, hlev⟩ := mulEqMvPolynomial_2 hS hM C hg hsq
  obtain ⟨-, he0⟩ := powIdentity_963 hS hM
  have hX := prodLtPow_3 hS hM C
  set P := ∏ i, u i with hPdef
  set N := maxCoordinateValuation S.finsuppStrictBound u with hXIdentity_2
  set e := maxWronskianRatio D S.finsuppStrictBound u with hedef
  set argInProof_2 := maxCoordinateValuation (S.w d) u with argInProof_24
  set L := Finset.univ.filter (fun k => S.finsuppStrictBound (u k) = N) with hLdef
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hu i
  have inlInr : N ≠ 0 := by rw [← hk0Impl]; exact S.finsuppStrictBound.ne_zero_iff.mpr (hu mvPolynomialInProof)
  have hE0 : C.E mvPolynomialInProof ≠ 0 := by
    intro h
    have := (hX mvPolynomialInProof).1 hMvPolynomialMemI
    rw [h, zero_pow (by norm_num), mul_zero, zero_div, map_zero] at this
    exact pow_ne_zero 2 he0 this.symm
  set A := u mvPolynomialInProof * C.E mvPolynomialInProof with hAEqAdd
  have hA0Impl : A ≠ 0 := mul_ne_zero (hu mvPolynomialInProof) hE0
  have hG0Impl : S.finsuppStrictBound (P * gam D u ^ 7) = e * N ^ 4 := by
    have h1 : S.finsuppStrictBound (gam D u) ^ 14 * S.finsuppStrictBound P ^ 2 = N ^ 8 * e ^ 2 := by
      rw [← hlev, ← hgA, map_pow, ← pow_mul]
    have h2 : S.finsuppStrictBound (P * gam D u ^ 7) ^ 2 = (e * N ^ 4) ^ 2 := by
      rw [map_mul, map_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        show (7 : ℕ) * 2 = 14 from rfl, show (4 : ℕ) * 2 = 8 from rfl, mul_comm (S.finsuppStrictBound P ^ 2), h1,
        mul_comm]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h2
  have hUdImpl : S.w d (u mvPolynomialInProof) = argInProof_2 := neZeroIffSizeEq S u hu d hk0Impl (hat mvPolynomialInProof hMvPolynomialMemI hk0Impl)
  have hunit : ∀ l ∈ I, S.finsuppStrictBound (u l) = N → S.w d (u l) = argInProof_2 := fun l hl hGLeLamIdentity =>
    neZeroIffSizeEq S u hu d hGLeLamIdentity (hat l hl hGLeLamIdentity)
  set n := primrecSucc (S.w d (P * gam D u ^ 7)) - 4 * primrecSucc argInProof_2 with natDegreeInProof_33
  have hn : 0 < n := by omega
  have hnd : primrecSucc (S.w d (P * gam D u ^ 7)) = 4 * primrecSucc argInProof_2 + n := by omega
  have hDifferentiableAtIdentity_10 : primrecSucc (S.w d (P ^ 2 * C.E mvPolynomialInProof ^ 7 / u mvPolynomialInProof)) = 0 := by
    have := (hM.2.2.1 (C.σ mvPolynomialInProof) (C.E mvPolynomialInProof) (C.neZeroIffExists_5 mvPolynomialInProof) (by rw [C.fix mvPolynomialInProof]; exact hMvPolynomialMemI)).1 d
    rwa [C.fix mvPolynomialInProof] at this
  have hGamEqMul : S.w d (gam D u ^ 2 / A) ^ 7 = multiplicativeOfAdd_12 (2 * n) := by
    rw [← map_pow, hAEqAdd, powIdentity_632 _ _ _ _ (hu mvPolynomialInProof) hE0 hP0]
    exact powEqMul_66 S d he0 inlInr hG0Impl hk0Impl ((hX mvPolynomialInProof).1 hMvPolynomialMemI) (by rw [hUdImpl]; exact hnd) hDifferentiableAtIdentity_10
  have hdec : ∀ l, ∃ (κ : K) (η g r : F), l ∈ I → S.finsuppStrictBound (u l) = N →
      u l * C.E l / A = algebraMap K F κ + η ^ 8 * g + r ∧ S.w d g ≤ 1 ∧
        S.w d η ^ 14 ≤ multiplicativeOfAdd_12 n ∧ NeZeroIffExistsCondition (S.w d r) := by
    intro l
    by_cases existsDenCast : mvPolynomialInProof = l
    · refine ⟨1, 0, 0, 0, fun _ _ => ⟨?_, by simp, ?_, Or.inl (by simp)⟩⟩
      · rw [← existsDenCast, div_self hA0Impl]
        simp
      · rw [map_zero, zero_pow (by norm_num)]
        exact zero_le
    · by_cases hl : l ∈ I ∧ S.finsuppStrictBound (u l) = N
      · obtain ⟨κ, η, g, r, h⟩ := mvPolynomialEqAlgebraMap_30 hS hM C d hMvPolynomialMemI hk0Impl hl.1 hl.2 existsDenCast hlev hG0Impl
          hUdImpl hn hnd (hunit l hl.1 hl.2)
        exact ⟨κ, η, g, r, fun _ _ => h⟩
      · exact ⟨0, 0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
  choose κ η g r hdec using hdec
  set J := L.filter (fun k => k ∈ I) with hJdef
  set J' := L.filter (fun k => k ∉ I) with mulRightInProof_9
  have hsplit : ∑ k ∈ L, u k * C.E k = ∑ k ∈ J, u k * C.E k + ∑ k ∈ J', u k * C.E k :=
    (Finset.sum_filter_add_sum_filter_not L _ _).symm
  have hJImpl : ∀ k ∈ J, k ∈ I ∧ S.finsuppStrictBound (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  have hJ' : ∀ k ∈ J', k ∉ I ∧ S.finsuppStrictBound (u k) = N := fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨h2, (Finset.mem_filter.mp h1).2⟩
  set err := gam D u ^ 2 + ∑ k ∈ L, u k * C.E k with errGam
  have hErrIdentity_3 : NeZeroIffExistsCondition (S.w d (err / A)) := divNeZeroSize S d hA0Impl hErrIdentity_2
  have hSumEqBy_19 : NeZeroIffExistsCondition (S.w d ((∑ k ∈ J', u k * C.E k) / A)) := by
    rw [Finset.sum_div]
    exact sumMembership_88 _ _ _ fun k hk =>
      divNeZeroSize S d hA0Impl (hAn k (hJ' k hk).2 (hJ' k hk).1)
  have spanInsert : NeZeroIffExistsCondition (S.w d (∑ k ∈ J, r k)) :=
    sumMembership_88 _ _ _ fun k hk => (hdec k (hJImpl k hk).1 (hJImpl k hk).2).2.2.2
  set submoduleInProof_30 := err / A - (∑ k ∈ J', u k * C.E k) / A - ∑ k ∈ J, r k with subfieldInProof_133
  have hSubmoduleIdentity_141 : NeZeroIffExistsCondition (S.w d submoduleInProof_30) :=
    maxInlAbsurd _ (maxInlAbsurd _ hErrIdentity_3 hSumEqBy_19) spanInsert
  set HsImpl := ∑ k ∈ J, η k ^ 8 * g k with filterPointSubmodule
  have e3Impl : multiplicativeOfAdd_12 n ^ 4 = multiplicativeOfAdd_12 (4 * n) := by
    rw [powEqMul_41]
    norm_num
  have hHs : S.w d HsImpl ^ 7 ≤ multiplicativeOfAdd_12 (4 * n) := by
    refine sumLeB_9 _ _ _ fun k hk => ?_
    obtain ⟨-, hg1, hη, -⟩ := hdec k (hJImpl k hk).1 (hJImpl k hk).2
    have e1 : S.w d (η k ^ 8 * g k) ^ 7 = S.w d (η k) ^ 56 * S.w d (g k) ^ 7 := by
      rw [map_mul, map_pow, mul_pow, ← pow_mul]
    have e2 : S.w d (η k) ^ 56 = (S.w d (η k) ^ 14) ^ 4 := by rw [← pow_mul]
    calc S.w d (η k ^ 8 * g k) ^ 7 = S.w d (η k) ^ 56 * S.w d (g k) ^ 7 := e1
      _ ≤ S.w d (η k) ^ 56 := mul_le_of_le_one_right' (pow_le_one' hg1 7)
      _ = (S.w d (η k) ^ 14) ^ 4 := e2
      _ ≤ multiplicativeOfAdd_12 n ^ 4 := pow_le_pow_left₀ zero_le hη 4
      _ = multiplicativeOfAdd_12 (4 * n) := e3Impl
  have hsum : ∑ k ∈ J, u k * C.E k / A = algebraMap K F (∑ k ∈ J, κ k) + HsImpl + ∑ k ∈ J, r k := by
    rw [map_sum, filterPointSubmodule, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => (hdec k (hJImpl k hk).1 (hJImpl k hk).2).1
  have key : gam D u ^ 2 / A = submoduleInProof_30 - algebraMap K F (∑ k ∈ J, κ k) - HsImpl := by
    have h0 : gam D u ^ 2 = err - (∑ k ∈ J, u k * C.E k) - ∑ k ∈ J', u k * C.E k := by
      rw [errGam, hsplit]
      ring
    have h1 : gam D u ^ 2 / A = err / A - (∑ k ∈ J', u k * C.E k) / A -
        ∑ k ∈ J, u k * C.E k / A := by
      rw [← Finset.sum_div, h0]
      ring
    rw [h1, hsum, subfieldInProof_133]
    ring
  have hκ : NeZeroIffExistsCondition (S.w d (algebraMap K F (∑ k ∈ J, κ k))) := by
    apply algebraMapInProof_86 S d
    have e4 : algebraMap K F (∑ k ∈ J, κ k) = submoduleInProof_30 - HsImpl - gam D u ^ 2 / A := by
      rw [key]
      ring
    rw [e4]
    have h5 : S.w d (gam D u ^ 2 / A) < 1 := by
      have : S.w d (gam D u ^ 2 / A) ^ 7 < 1 ^ 7 := by
        rw [hGamEqMul, one_pow, ← oneIdentity_444]
        exact inrLt (by omega)
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    have h6Impl : S.w d HsImpl < 1 := by
      have : S.w d HsImpl ^ 7 < 1 ^ 7 := by
        rw [one_pow, ← oneIdentity_444]
        exact lt_of_le_of_lt hHs (inrLt (by omega))
      exact lt_of_pow_lt_pow_left₀ 7 zero_le this
    exact lt_of_le_of_lt ((S.w d).map_sub _ _)
      (max_lt (lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt hSubmoduleIdentity_141.aLtOne_2 h6Impl)) h5)
  have hfin : S.w d (gam D u ^ 2 / A) ^ 7 ≤ multiplicativeOfAdd_12 (4 * n) := by
    rw [key]
    exact powLeB_7 _ (powLeB_7 _
      ((hSubmoduleIdentity_141.existsEqSuccOfNeZeroPowSucc (by norm_num)).aStrictBound_6 _).le
      ((hκ.existsEqSuccOfNeZeroPowSucc (by norm_num)).aStrictBound_6 _).le) hHs
  rw [hGamEqMul] at hfin
  exact absurd hfin (not_le.mpr (inrLt (by omega)))

theorem oneBound_290 {γ : Γ} (h0 : γ ≠ 0) (hl : 0 ≤ logLeNatAbs γ) (ho : primrecSucc γ = 0) : 1 ≤ γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl ho
  refine WithZero.one_le_coe.mpr ?_
  show (0 : ℝ ×ₗ ℤ) ≤ Multiplicative.toAdd x
  rcases hl.lt_or_eq with h | h
  · exact (Prod.Lex.le_iff).mpr (Or.inl h)
  · exact (Prod.Lex.le_iff).mpr (Or.inr ⟨h, le_of_eq ho.symm⟩)

theorem oneStrictBound_35 {γ : Γ} (hl : logLeNatAbs γ < 0) : γ < 1 := by
  by_contra h
  have h1 := leAntisymmZeroLeLe one_ne_zero (not_lt.mp h)
  have h2 : logLeNatAbs (1 : Γ) = 0 := by simp [logLeNatAbs]; rfl
  linarith

theorem mapZeroZeroLtIffLt_6 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {x z : F} (h : S.finsuppStrictBound z < S.finsuppStrictBound x) (d : S.Dir) :
    S.w d z < S.w d x := by
  have hx : x ≠ 0 := fun e => by simp [e] at h
  by_cases hz : z = 0
  · rw [hz, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx)
  have hq : z / x ≠ 0 := div_ne_zero hz hx
  have h1 : S.finsuppStrictBound (z / x) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr hx))]
    exact h
  have hl : logLeNatAbs (S.finsuppStrictBound (z / x)) < 0 := by
    by_contra h2
    exact absurd h1
      (not_lt.mpr (oneBound_290 (S.finsuppStrictBound.ne_zero_iff.mpr hq) (not_lt.mp h2) (S.hPrimrecSuccEqZero _)))
  rw [← S.size d] at hl
  have h2 := oneStrictBound_35 hl
  rwa [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hx))] at h2

theorem primrecSuccIdentity_23 {a : Γ} (ha : a ≠ 0) (n : ℕ) : primrecSucc (a ^ n) = n * primrecSucc a := by
  induction n with
  | zero => simp [primrecSucc]; rfl
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_184 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem powBoundInProof_1083 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w y = w x) : w (x ^ 7 + y ^ 7) ≤ w (x + y) * w x ^ 6 := by
  have e : x ^ 7 + y ^ 7 = (x + y) * (x ^ 6 * y ^ 0 - x ^ 5 * y ^ 1 + x ^ 4 * y ^ 2 -
      x ^ 3 * y ^ 3 + x ^ 2 * y ^ 4 - x ^ 1 * y ^ 5 + x ^ 0 * y ^ 6) := by ring
  have hk : ∀ k m : ℕ, k + m = 6 → w (x ^ k * y ^ m) ≤ w x ^ 6 := fun k m injRingHom => by
    rw [map_mul, map_pow, map_pow, h, ← pow_add, injRingHom]
  rw [e, map_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le
    (hk 6 0 rfl) (hk 5 1 rfl)) (hk 4 2 rfl)) (hk 3 3 rfl)) (hk 2 4 rfl)) (hk 1 5 rfl))
    (hk 0 6 rfl)

theorem sizeBound_42 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ x, w (q x) ≤ w x ^ 2)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (natDegreeIdentity D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hJImpl : w (jjImpl D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hG : w (subringIdentity D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hH : w (subringIdentity D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have evalDerivative_2 : ∀ x, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ (w.ne_zero_iff.mpr hx)))]
    exact hq x
  unfold natDegreeIdentity
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' hJImpl 2
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h ^ 2)]
    exact mul_le_mul' (evalDerivative_2 g hg) (pow_le_pow_left' hH 2)
  · rw [map_mul, map_pow, ← one_mul (size D w δ g h ^ 2)]
    exact mul_le_mul' (evalDerivative_2 h hh) (pow_le_pow_left' hG 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hG hH

theorem sizeBound_44 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : size D w δ (-g) (-h) ≤ size D w δ g h := by
  have h2 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hom : ∀ x : F, subringIdentity D (-x) = subringIdentity D x := fun x => by
    unfold subringIdentity
    rw [map_neg, neg_div_neg_eq]
  have d0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have key : ∀ x : F, x ≠ 0 → w ((δ (-x) + δ x) / (2 * x)) ≤ 1 := by
    intro x hx
    have ha := hA.add x (-x)
    have e : δ (x + -x) - δ x - δ (-x) = -(δ (-x) + δ x) := by
      rw [add_neg_cancel, d0]
      ring
    rw [e, Valuation.map_neg, Valuation.map_neg, max_self] at ha
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (w.ne_zero_iff.mpr (mul_ne_zero h2 hx))),
      map_mul]
    exact ha
  have e : jjImpl D δ (-g) (-h) = jjImpl D δ g h + (δ (-h) + δ h) / (2 * h) * subringIdentity D g -
      (δ (-g) + δ g) / (2 * g) * subringIdentity D h := by
    unfold jjImpl symbol subringIdentity
    rw [map_neg, map_neg]
    field_simp
    ring
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  rw [e]
  refine w.map_sub_le (w.map_add_le (le_max_left _ _) ?_) ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key h hh)).trans
      (le_trans (le_max_left _ _) (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (key g hg)).trans
      (le_trans (le_max_right _ _) (le_max_right _ _))

theorem maxLeJ {t a b J : Γ} (ha : t * a ^ 7 ≤ J) (hb : t * b ^ 7 ≤ J) :
    t * max a b ^ 7 ≤ J := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem powStrictBound_68 {t M J : Γ} (ht0Impl : 0 < t) (ht1Impl : t < 1) (hJImpl : 0 < J)
    (hM : t * M ^ 7 ≤ J) : t * (t * M ^ 2) ^ 7 < J ^ 2 := by
  have e : t * (t * M ^ 2) ^ 7 = t ^ 6 * (t * M ^ 7) ^ 2 := by
    simp only [mul_pow, ← pow_mul]
    rw [show t * (t ^ 7 * M ^ (2 * 7)) = t ^ 8 * M ^ 14 by rw [← mul_assoc, ← pow_succ']]
    rw [show t ^ 6 * (t ^ 2 * M ^ (7 * 2)) = t ^ 8 * M ^ 14 by rw [← mul_assoc, ← pow_add]]
  rw [e]
  calc t ^ 6 * (t * M ^ 7) ^ 2 ≤ t ^ 6 * J ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left' hM 2) zero_le
    _ < J ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hJImpl.ne'))
      (pow_lt_one₀ ht0Impl.le ht1Impl (by norm_num))

theorem swapLtPow {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (hq : ∀ x, w (q x) ≤ w x ^ 2) (v : Fin 4 → F) (hvImpl : ∀ i, v i ≠ 0) (J : Γ)
    (h0 : w (v 0) < maxCoordinateValuation w v) (h1 : w (v 1) = maxCoordinateValuation w v) (h2 : w (v 2) = maxCoordinateValuation w v)
    (h3 : w (v 3) = maxCoordinateValuation w v) (hep : maxWronskianRatio D w v < J) (hjk : matrixIdentityEqToP D w δ (v ∘ swap 0 2) ≤ J) :
    isUnitIffEval w v (v 0 * prodMemF D δ q (v ∘ swap 0 2) / v 2 ^ 2 + subringIdentity D (v 1 / v 3) * gam D v / v 2) <
      J ^ 14 := by
  have hN : maxCoordinateValuation w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (hvImpl 1)
  have hs0 : w (v 0) ≠ 0 := w.ne_zero_iff.mpr (hvImpl 0)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 0) / maxCoordinateValuation w v := ⟨_, rfl⟩
  have ht0Impl : 0 < t := ht ▸ zero_lt_iff.mpr (div_ne_zero hs0 hN)
  have ht1Impl : t < 1 := by
    rw [ht, div_lt_one₀ (zero_lt_iff.mpr hN)]
    exact h0
  have hJ0Impl : 0 < J := lt_of_le_of_lt zero_le hep
  have hpe : ∀ i j, pp D w v i j ≤ maxWronskianRatio D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp : ∀ i j, pp D w v i j ≤ J := fun i j => le_trans (hpe i j) hep.le
  have hAddEqValuation : pp D w v 1 3 = w (subringIdentity D (v 1 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, h3]
    field_simp
  have epsInProof_12 : pp D w v 2 3 = w (subringIdentity D (v 2 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h2, h3]
    field_simp
  have hMulIdentity_32 : pp D w v 0 3 = t * w (subringIdentity D (v 0 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have hPermIdentity : pp D w v 0 1 = t * w (subringIdentity D (v 0 / v 1)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h1, ht]
    field_simp
  have s1 : (swap 0 2 : Perm (Fin 4)) 1 = 1 := by decide
  have s2 : (swap 0 2 : Perm (Fin 4)) 2 = 0 := by decide
  have s3Impl : (swap 0 2 : Perm (Fin 4)) 3 = 3 := by decide
  have hP : w (∏ i, v i) = w (v 0) * maxCoordinateValuation w v * maxCoordinateValuation w v * maxCoordinateValuation w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h1, h2, h3]
  have hSwapEqPow : matrixIdentityEqToP D w δ (v ∘ swap 0 2) = t * w (jjImpl D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
    have hp : ∏ i, (v ∘ swap 0 2) i = ∏ i, v i := Equiv.prod_comp (swap 0 2) v
    rw [matrixIdentityEqToP, leAntisymmUnfoldEq_2, hp]
    simp only [Function.comp_apply, s1, s2, s3Impl]
    rw [map_mul, map_pow, hP, ht]
    field_simp
  have hM : t * size D w δ (v 1 / v 3) (v 0 / v 3) ^ 7 ≤ J := by
    unfold size
    refine maxLeJ (hSwapEqPow ▸ hjk) (maxLeJ ?_ (hMulIdentity_32 ▸ hpp 0 3))
    refine le_trans (mul_le_of_le_one_left' ht1Impl.le) ?_
    exact hAddEqValuation ▸ hpp 1 3
  have hga : t * w (gam D v) ^ 7 ≤ maxWronskianRatio D w v := by
    have hle : w (gam D v) ≤ max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine maxLeJ (hPermIdentity ▸ hpe 0 1) ?_
    exact le_trans (mul_le_of_le_one_left' ht1Impl.le) (epsInProof_12 ▸ hpe 2 3)
  have subringIdentity_58 : w (subringIdentity D (v 1 / v 3)) ^ 7 ≤ maxWronskianRatio D w v := hAddEqValuation ▸ hpe 1 3
  have g0Impl : v 1 / v 3 ≠ 0 := div_ne_zero (hvImpl 1) (hvImpl 3)
  have g1 : v 0 / v 3 ≠ 0 := div_ne_zero (hvImpl 0) (hvImpl 3)
  have hH : w (prodMemF D δ q (v ∘ swap 0 2)) ≤ size D w δ (v 1 / v 3) (v 0 / v 3) ^ 2 := by
    have e : prodMemF D δ q (v ∘ swap 0 2) = natDegreeIdentity D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
      simp only [prodMemF, Function.comp_apply, s1, s2, s3Impl, neg_div]
    rw [e]
    exact le_trans (sizeBound_42 D w δ q hq (neg_ne_zero.mpr g0Impl) (neg_ne_zero.mpr g1))
      (pow_le_pow_left' (sizeBound_44 D w δ hA g0Impl g1) 2)
  have intermediateFieldInProof_132 : maxCoordinateValuation w v * w (v 0 * prodMemF D δ q (v ∘ swap 0 2) / v 2 ^ 2 +
      subringIdentity D (v 1 / v 3) * gam D v / v 2) ≤ max (t * w (prodMemF D δ q (v ∘ swap 0 2)))
      (w (subringIdentity D (v 1 / v 3)) * w (gam D v)) := by
    have hle : w (v 0 * prodMemF D δ q (v ∘ swap 0 2) / v 2 ^ 2 +
        subringIdentity D (v 1 / v 3) * gam D v / v 2) ≤ max (w (v 0 * prodMemF D δ q (v ∘ swap 0 2) / v 2 ^ 2))
        (w (subringIdentity D (v 1 / v 3) * gam D v / v 2)) := w.map_add _ _
    have singleIdentity : maxCoordinateValuation w v * w (v 0 * prodMemF D δ q (v ∘ swap 0 2) / v 2 ^ 2) =
        t * w (prodMemF D δ q (v ∘ swap 0 2)) := by
      rw [map_div₀, map_mul, map_pow, h2, ht]
      field_simp
    have evalIdentity : maxCoordinateValuation w v * w (subringIdentity D (v 1 / v 3) * gam D v / v 2) =
        w (subringIdentity D (v 1 / v 3)) * w (gam D v) := by
      rw [map_div₀, map_mul, h2]
      field_simp
    rw [← singleIdentity, ← evalIdentity, ← mul_max]
    exact mul_le_mul_of_nonneg_left hle zero_le
  have addBound_254 : ∀ E, isUnitIffEval w v E = (t * (maxCoordinateValuation w v * w E) ^ 7) ^ 7 := by
    intro E
    rw [isUnitIffEval, map_div₀, map_mul, map_pow, map_pow, hP, ht]
    field_simp
  rw [addBound_254, show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul]]
  refine pow_lt_pow_left₀ ?_ zero_le (by norm_num)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left' intermediateFieldInProof_132 7) zero_le) ?_
  rcases le_total (t * w (prodMemF D δ q (v ∘ swap 0 2))) (w (subringIdentity D (v 1 / v 3)) * w (gam D v))
    with h | h
  · rw [max_eq_right h]
    have e : t * (w (subringIdentity D (v 1 / v 3)) * w (gam D v)) ^ 7 =
        (t * w (gam D v) ^ 7) * w (subringIdentity D (v 1 / v 3)) ^ 7 := by
      rw [mul_pow, mul_comm (w (subringIdentity D (v 1 / v 3)) ^ 7), mul_assoc]
    rw [e]
    calc (t * w (gam D v) ^ 7) * w (subringIdentity D (v 1 / v 3)) ^ 7 ≤ maxWronskianRatio D w v * maxWronskianRatio D w v :=
          mul_le_mul' hga subringIdentity_58
      _ = maxWronskianRatio D w v ^ 2 := (sq _).symm
      _ < J ^ 2 := pow_lt_pow_left₀ hep zero_le (by norm_num)
  · rw [max_eq_left h]
    refine lt_of_le_of_lt ?_ (powStrictBound_68 ht0Impl ht1Impl hJ0Impl hM)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left' (mul_le_mul_of_nonneg_left hH zero_le) 7) zero_le

theorem subringIdentityLePow_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (hvImpl : ∀ i, v i ≠ 0)
    (h0 : w (v 0) = maxCoordinateValuation w v) (h1 : w (v 1) = maxCoordinateValuation w v) (h3 : w (v 3) = maxCoordinateValuation w v) :
    w (∏ i, v i) ^ 2 / maxCoordinateValuation w v * w (subringIdentity D (v 2 / v 3) * gam D v / v 1) ^ 7 ≤ maxWronskianRatio D w v ^ 2 := by
  have hN : maxCoordinateValuation w v ≠ 0 := h1 ▸ w.ne_zero_iff.mpr (hvImpl 1)
  have hle2 : w (v 2) ≤ maxCoordinateValuation w v := Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 2)
  obtain ⟨t, ht⟩ : ∃ t, t = w (v 2) / maxCoordinateValuation w v := ⟨_, rfl⟩
  have ht1Impl : t ≤ 1 := by
    rw [ht, div_le_one₀ (zero_lt_iff.mpr hN)]
    exact hle2
  have hpe : ∀ i j, pp D w v i j ≤ maxWronskianRatio D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hPermIdentity : pp D w v 0 1 = w (subringIdentity D (v 0 / v 1)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h0, h1]
    field_simp
  have epsInProof_12 : pp D w v 2 3 = t * w (subringIdentity D (v 2 / v 3)) ^ 7 := by
    rw [pp, map_mul, map_mul, map_pow, h3, ht]
    field_simp
  have hga : t * w (gam D v) ^ 7 ≤ maxWronskianRatio D w v := by
    have hle : w (gam D v) ≤ max (w (subringIdentity D (v 0 / v 1))) (w (subringIdentity D (v 2 / v 3))) :=
      w.map_add _ _
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hle 7) zero_le) ?_
    refine maxLeJ ?_ (epsInProof_12 ▸ hpe 2 3)
    exact le_trans (mul_le_of_le_one_left' ht1Impl) (hPermIdentity ▸ hpe 0 1)
  have hP : w (∏ i, v i) = maxCoordinateValuation w v * maxCoordinateValuation w v * w (v 2) * maxCoordinateValuation w v := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h0, h1, h3]
  have e : w (∏ i, v i) ^ 2 / maxCoordinateValuation w v * w (subringIdentity D (v 2 / v 3) * gam D v / v 1) ^ 7 =
      (t * w (subringIdentity D (v 2 / v 3)) ^ 7) * (t * w (gam D v) ^ 7) := by
    rw [hP, map_div₀, map_mul, h1, ht]
    field_simp
  rw [e, sq]
  exact mul_le_mul' (epsInProof_12 ▸ hpe 2 3) hga

theorem subLtOne_24 {F : Type} [Field F] (w : Valuation F Γ) {x y c c' : F}
    (hx : w x = 1) (hy : w y = 1) (hc : w (x - c) < 1) (hc' : w (y - c') < 1) :
    w (x / y - c / c') < 1 := by
  have algebraMapInProof_149 : w c = 1 := by
    have e : c = x - (x - c) := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hx]; exact hc), hx]
  have hAlgebraMapEqBy_9 : w c' = 1 := by
    have e : c' = y - (y - c') := by ring
    rw [e, w.map_sub_eq_of_lt_left (by rw [hy]; exact hc'), hy]
  have y0Impl : y ≠ 0 := fun e => by simp [e] at hy
  have c0 : c' ≠ 0 := fun e => by simp [e] at hAlgebraMapEqBy_9
  have e : x / y - c / c' = ((x - c) * c' - c * (y - c')) / (y * c') := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hy, hAlgebraMapEqBy_9, mul_one, div_one]
  refine w.map_sub_lt ?_ ?_
  · rw [map_mul, hAlgebraMapEqBy_9, mul_one]
    exact hc
  · rw [map_mul, algebraMapInProof_149, one_mul]
    exact hc'

theorem kDistinct_4 : ∀ (k a : Fin 4), k ≠ a →
    ∃ x y : Fin 4, x ≠ y ∧ x ≠ k ∧ x ≠ a ∧ y ≠ k ∧ y ≠ a := by
  decide

theorem aNePerm : ∀ (k a c : Fin 4), k ≠ a → k ≠ c → a ≠ c →
    ∃ σ : Perm (Fin 4), σ 0 = k ∧ σ 1 = a ∧ σ 3 = c := by
  decide

theorem smallBound_6 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u)
    (hB : ∀ (σ : Perm (Fin 4)) E, GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E = dEqAdd D S.finsuppStrictBound S.δ0 u) ∧
        (σ 0 ∉ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E < dEqAdd D S.finsuppStrictBound S.δ0 u))
    (hR : ∀ (σ : Perm (Fin 4)) E, GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, primrecSucc (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
        ∃ c : K, S.finsuppStrictBound ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
          S.finsuppStrictBound ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)))
    (hP : ∀ i j, pp D S.finsuppStrictBound u i j = maxWronskianRatio D S.finsuppStrictBound u → ∀ d, 0 ≤ primrecSucc (pp D (S.w d) u i j))
    (hK : ∀ σ : Perm (Fin 4), S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound ((∏ i, u i) ^ 2 * (prodMemF D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        subringIdentity D (u (σ 2) / u (σ 3)) * gam D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
        S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u) (hJImpl : maxWronskianRatio D S.finsuppStrictBound u < univSup_12 D S.finsuppStrictBound S.δ0 u) : False := by
  have hs : SubMatrixRelEqCases D u := hS.2.1
  have hvImpl : ∀ i, u i ≠ 0 := hs.ne
  have hsy := hS.1.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  have hnl := hS.1.2.2.2.1 K F D u hs S.finsuppStrictBound S.δ0 q0 S.small S.subgroupEquivIdentity hS.2.2.2.1
  have hq : ∀ x, S.finsuppStrictBound (q0 x) ≤ S.finsuppStrictBound x ^ 2 := hS.2.2.2.1.bound
  have hle : ∀ i, S.finsuppStrictBound (u i) ≤ maxCoordinateValuation S.finsuppStrictBound u := fun i =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (u k)) (Finset.mem_univ i)
  have inlInr : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := fun h =>
    (S.finsuppStrictBound.ne_zero_iff.mpr (hvImpl 0)) (le_antisymm (h ▸ hle 0) zero_le)
  have hJ0Impl : 0 < univSup_12 D S.finsuppStrictBound S.δ0 u := lt_of_le_of_lt zero_le hJImpl
  have hCardLeR : dEqAdd D S.finsuppStrictBound S.δ0 u = univSup_12 D S.finsuppStrictBound S.δ0 u ^ 14 := by
    rw [dEqAdd, dite_eq_right hz]
    show max (maxWronskianRatio D S.finsuppStrictBound u) (univSup_12 D S.finsuppStrictBound S.δ0 u) ^ 14 = _
    rw [max_eq_right hJImpl.le]
  have hjk : ∀ ρ : Perm (Fin 4), matrixIdentityEqToP D S.finsuppStrictBound S.δ0 (u ∘ ρ) ≤ univSup_12 D S.finsuppStrictBound S.δ0 u := by
    intro ρ
    have hR : univSup_12 D S.finsuppStrictBound S.δ0 u ^ 14 =
        max (maxWronskianRatio D S.finsuppStrictBound (u ∘ ρ)) (univSup_12 D S.finsuppStrictBound S.δ0 (u ∘ ρ)) ^ 14 := by
      rw [← hCardLeR, ← hsy.2.1 ρ, dEqAdd, dite_eq_right fun h => hz (maxIdentitySwap D S.finsuppStrictBound u ρ h)]
      rfl
    have hm : max (maxWronskianRatio D S.finsuppStrictBound (u ∘ ρ)) (univSup_12 D S.finsuppStrictBound S.δ0 (u ∘ ρ)) ≤ univSup_12 D S.finsuppStrictBound S.δ0 u :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (14 : ℕ) ≠ 0)).mp hR.ge
    refine le_trans ?_ (le_trans (le_max_right _ _) hm)
    have := Finset.le_sup (f := fun k : Fin 4 => matrixIdentityEqToP D S.finsuppStrictBound S.δ0 ((u ∘ ρ) ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0)
    simp only [swap_self, Equiv.coe_refl, Function.comp_id] at this
    exact this
  have valuationAlgebraMap_5 : ∀ ρ : Perm (Fin 4), ¬ CondSuccCondition D S.finsuppStrictBound (u ∘ ρ) := by
    intro ρ h
    apply hz
    apply maxIdentitySwap D S.finsuppStrictBound u ρ
    refine ⟨0, ?_⟩
    have e : toFunInvFun 0 (u ∘ ρ) = u ∘ ρ := by
      funext x
      simp [toFunInvFun]
    rw [e]
    exact h.1
  have hEquivSwap : ∀ ρ : Perm (Fin 4), S.finsuppStrictBound (u (ρ 0)) = maxCoordinateValuation S.finsuppStrictBound u →
      GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ ρ) (prodMemF D S.δ0 q0 (u ∘ ρ) / u (ρ 0)) := by
    intro ρ h
    refine Or.inr ⟨fun i => ?_, Or.inl ⟨?_, rfl⟩⟩
    · have := valuationAlgebraMap_5 (ρ * swap 1 i.succ)
      rw [Perm.coe_mul, ← Function.comp_assoc] at this
      show ¬ CondSuccCondition D S.finsuppStrictBound ((u ∘ ⇑ρ) ∘ ⇑(swap 1 i.succ))
      exact this
    · rw [leAntisymmUnfoldEq_2]
      exact h
  have hnuImpl : ∀ (ρ : Perm (Fin 4)) E, isUnitIffEval S.finsuppStrictBound (u ∘ ρ) E =
      (S.finsuppStrictBound (∏ i, u i) ^ 2 * S.finsuppStrictBound E ^ 7 / S.finsuppStrictBound (u (ρ 0))) ^ 7 := by
    intro ρ E
    have hp : ∏ i, (u ∘ ρ) i = ∏ i, u i := Equiv.prod_comp ρ u
    rw [isUnitIffEval, map_div₀, map_mul, map_pow, map_pow, hp]
    rfl
  have finsuppSingle_53 : ∀ k, S.finsuppStrictBound (u k) < maxCoordinateValuation S.finsuppStrictBound u → k ∉ I := by
    intro k hk hIccEqMemIcc
    obtain ⟨σ, E, hσ, hE⟩ := hnl.1 k
    have hk' : S.finsuppStrictBound (u (σ 0)) < maxCoordinateValuation S.finsuppStrictBound u := by rw [hσ]; exact hk
    have hEImpl := (hB σ E hE).1 (by rw [hσ]; exact hIccEqMemIcc)
    rcases hE with ⟨hn, -⟩ | ⟨-, ⟨h0, -⟩ | ⟨-, h2, h3, rfl⟩⟩
    · exact valuationAlgebraMap_5 σ hn
    · rw [leAntisymmUnfoldEq_2] at h0
      exact (ne_of_lt hk') h0
    · have h1 : S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u :=
        ltOfLeOfNeLeSupLt hS (σ 0) (σ 1) (σ.injective.ne (by decide)) hk'
      rw [leAntisymmUnfoldEq_2] at h2 h3
      have hj2 := hjk (σ * swap 0 2)
      rw [Perm.coe_mul, ← Function.comp_assoc] at hj2
      have hb := swapLtPow D S.finsuppStrictBound S.δ0 q0 S.subgroupEquivIdentity hq (u ∘ σ) (fun i => hvImpl _)
        (univSup_12 D S.finsuppStrictBound S.δ0 u) (by rw [leAntisymmUnfoldEq_2]; exact hk') (by rw [leAntisymmUnfoldEq_2]; exact h1)
        (by rw [leAntisymmUnfoldEq_2]; exact h2) (by rw [leAntisymmUnfoldEq_2]; exact h3) (by rw [leAntisymmUnfoldEq_3]; exact hJImpl) hj2
      rw [hEImpl, hCardLeR] at hb
      exact lt_irrefl _ hb
  have pairInProof_27 : ∀ σ : Perm (Fin 4), S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u → σ 0 ∈ I →
      σ 1 ∈ I ∧ ∀ d, primrecSucc (S.w d (u (σ 0) / u (σ 1))) = 0 := by
    intro σ h0 h1 h3 hI0
    have hP0 : S.finsuppStrictBound (∏ i, u i) ≠ 0 :=
      S.finsuppStrictBound.ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hvImpl i)
    have hc0 : 0 < S.finsuppStrictBound (∏ i, u i) ^ 2 / maxCoordinateValuation S.finsuppStrictBound u :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero _ hP0) inlInr)
    have subNeZero : (σ * swap 0 1 : Perm (Fin 4)) 0 = σ 1 := by simp [Perm.mul_apply]
    have hEa := hEquivSwap σ h0
    have hEb := hEquivSwap (σ * swap 0 1) (by rw [subNeZero]; exact h1)
    rw [subNeZero, Perm.coe_mul] at hEb
    obtain ⟨placeInProof_3, hPlaceEqPowerSeries⟩ : ∃ placeInProof_3, placeInProof_3 = prodMemF D S.δ0 q0 (u ∘ σ) / u (σ 0) := ⟨_, rfl⟩
    obtain ⟨MatrixMulApplyCondition, hSwap_2⟩ : ∃ MatrixMulApplyCondition, MatrixMulApplyCondition = prodMemF D S.δ0 q0 (u ∘ ⇑σ ∘ ⇑(swap 0 1)) / u (σ 1) := ⟨_, rfl⟩
    rw [← hPlaceEqPowerSeries] at hEa
    rw [← hSwap_2] at hEb
    have hQ : ∀ ρ : Perm (Fin 4), S.finsuppStrictBound (u (ρ 0)) = maxCoordinateValuation S.finsuppStrictBound u → ∀ E, isUnitIffEval S.finsuppStrictBound (u ∘ ρ) E =
        (S.finsuppStrictBound (∏ i, u i) ^ 2 / maxCoordinateValuation S.finsuppStrictBound u * S.finsuppStrictBound E ^ 7) ^ 7 := by
      intro ρ hρ E
      rw [hnuImpl, hρ, mul_div_right_comm]
    have hKs := hK σ h0 h1 h3
    have eXImpl : prodMemF D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        subringIdentity D (u (σ 2) / u (σ 3)) * gam D (u ∘ σ) / u (σ 1) =
        placeInProof_3 + u (σ 0) / u (σ 1) * MatrixMulApplyCondition - subringIdentity D (u (σ 2) / u (σ 3)) * gam D (u ∘ σ) / u (σ 1) := by
      rw [hPlaceEqPowerSeries, hSwap_2]
      ring
    rw [eXImpl, map_div₀, map_mul, map_pow, map_pow, h0, hCardLeR,
      mul_div_right_comm (S.finsuppStrictBound (∏ i, u i) ^ 2)] at hKs
    have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
    have hX : S.finsuppStrictBound (∏ i, u i) ^ 2 / maxCoordinateValuation S.finsuppStrictBound u *
        S.finsuppStrictBound (placeInProof_3 + u (σ 0) / u (σ 1) * MatrixMulApplyCondition - subringIdentity D (u (σ 2) / u (σ 3)) * gam D (u ∘ σ) /
          u (σ 1)) ^ 7 < univSup_12 D S.finsuppStrictBound S.δ0 u ^ 2 := by
      refine lt_of_pow_lt_pow_left' 7 (lt_of_le_of_lt hKs ?_)
      rw [← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hJ0Impl.ne'))
        (pow_lt_one₀ zero_le h2 (by norm_num))
    have hY : S.finsuppStrictBound (∏ i, u i) ^ 2 / maxCoordinateValuation S.finsuppStrictBound u *
        S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3)) * gam D (u ∘ σ) / u (σ 1)) ^ 7 <
        univSup_12 D S.finsuppStrictBound S.δ0 u ^ 2 := by
      have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
      have := subringIdentityLePow_7 D S.finsuppStrictBound (u ∘ σ) (fun i => hvImpl _) (by rw [leAntisymmUnfoldEq_2]; exact h0)
        (by rw [leAntisymmUnfoldEq_2]; exact h1) (by rw [leAntisymmUnfoldEq_2]; exact h3)
      rw [hp, leAntisymmUnfoldEq_2, leAntisymmUnfoldEq_3] at this
      exact lt_of_le_of_lt this (pow_lt_pow_left₀ hJImpl zero_le (by norm_num))
    have hsum : S.finsuppStrictBound (∏ i, u i) ^ 2 / maxCoordinateValuation S.finsuppStrictBound u * S.finsuppStrictBound (placeInProof_3 + u (σ 0) / u (σ 1) * MatrixMulApplyCondition) ^ 7 <
        univSup_12 D S.finsuppStrictBound S.δ0 u ^ 2 := by
      have e : placeInProof_3 + u (σ 0) / u (σ 1) * MatrixMulApplyCondition =
          (placeInProof_3 + u (σ 0) / u (σ 1) * MatrixMulApplyCondition - subringIdentity D (u (σ 2) / u (σ 3)) * gam D (u ∘ σ) / u (σ 1)) +
            subringIdentity D (u (σ 2) / u (σ 3)) * gam D (u ∘ σ) / u (σ 1) := by ring
      rw [e]
      refine lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (pow_le_pow_left' (S.finsuppStrictBound.map_add _ _) 7) zero_le) ?_
      rcases le_total (S.finsuppStrictBound (placeInProof_3 + u (σ 0) / u (σ 1) * MatrixMulApplyCondition -
        subringIdentity D (u (σ 2) / u (σ 3)) * gam D (u ∘ σ) / u (σ 1)))
        (S.finsuppStrictBound (subringIdentity D (u (σ 2) / u (σ 3)) * gam D (u ∘ σ) / u (σ 1))) with h | h
      · rw [max_eq_right h]
        exact hY
      · rw [max_eq_left h]
        exact hX
    have hnA := (hB σ placeInProof_3 hEa).1 hI0
    rw [hQ σ h0, hCardLeR, show univSup_12 D S.finsuppStrictBound S.δ0 u ^ 14 = (univSup_12 D S.finsuppStrictBound S.δ0 u ^ 2) ^ 7 by
      rw [← pow_mul]] at hnA
    have hQa : S.finsuppStrictBound (∏ i, u i) ^ 2 / maxCoordinateValuation S.finsuppStrictBound u * S.finsuppStrictBound placeInProof_3 ^ 7 = univSup_12 D S.finsuppStrictBound S.δ0 u ^ 2 :=
      le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp
        hnA.le) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (7 : ℕ) ≠ 0)).mp hnA.ge)
    have hPlaceDistinct : S.finsuppStrictBound placeInProof_3 ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num), mul_zero] at hQa
      exact (pow_ne_zero _ hJ0Impl.ne') hQa.symm
    have hlt : S.finsuppStrictBound (placeInProof_3 + u (σ 0) / u (σ 1) * MatrixMulApplyCondition) < S.finsuppStrictBound placeInProof_3 := by
      by_contra hgeImpl
      refine (lt_irrefl (univSup_12 D S.finsuppStrictBound S.δ0 u ^ 2)) (lt_of_le_of_lt ?_ hsum)
      rw [← hQa]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' (not_lt.mp hgeImpl) 7) zero_le
    have hr : S.finsuppStrictBound (u (σ 0) / u (σ 1)) = 1 := by
      rw [map_div₀, h0, h1, div_self inlInr]
    have hMulEqPlace : S.finsuppStrictBound (u (σ 0) / u (σ 1) * MatrixMulApplyCondition) = S.finsuppStrictBound placeInProof_3 := by
      have e : u (σ 0) / u (σ 1) * MatrixMulApplyCondition = (placeInProof_3 + u (σ 0) / u (σ 1) * MatrixMulApplyCondition) - placeInProof_3 := by ring
      rw [e, S.finsuppStrictBound.map_sub_eq_of_lt_right hlt]
    have hPlaceIdentity_15 : S.finsuppStrictBound MatrixMulApplyCondition = S.finsuppStrictBound placeInProof_3 := by
      rw [← hMulEqPlace, map_mul, hr, one_mul]
    have hbIImpl : σ 1 ∈ I := by
      by_contra hb
      have hlowImpl := (hB (σ * swap 0 1) MatrixMulApplyCondition (by rw [Perm.coe_mul]; exact hEb)).2
        (by rw [subNeZero]; exact hb)
      rw [hQ (σ * swap 0 1) (by rw [subNeZero]; exact h1), hPlaceIdentity_15, hQa, hCardLeR,
        show univSup_12 D S.finsuppStrictBound S.δ0 u ^ 14 = (univSup_12 D S.finsuppStrictBound S.δ0 u ^ 2) ^ 7 by rw [← pow_mul]] at hlowImpl
      exact lt_irrefl _ hlowImpl
    refine ⟨hbIImpl, fun d => ?_⟩
    have hPrimrecSuccEqZero_4 := (hR σ placeInProof_3 hEa hI0).1 d
    have hobImpl := (hR (σ * swap 0 1) MatrixMulApplyCondition (by rw [Perm.coe_mul]; exact hEb)
      (by rw [subNeZero]; exact hbIImpl)).1 d
    rw [subNeZero] at hobImpl
    have hu0 := hvImpl (σ 0)
    have hu1 := hvImpl (σ 1)
    have hSumMemRange : (∏ i, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hvImpl i
    have hPlaceNeMapZero : placeInProof_3 ≠ 0 := fun h => hPlaceDistinct (by rw [h, map_zero])
    have hMapZeroDistinct_14 : MatrixMulApplyCondition ≠ 0 := fun h => hPlaceDistinct (by rw [← hPlaceIdentity_15, h, map_zero])
    have ez : (∏ i, u i) ^ 2 * placeInProof_3 ^ 7 / u (σ 0) +
        (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * MatrixMulApplyCondition ^ 7 / u (σ 1)) =
        (∏ i, u i) ^ 2 * (placeInProof_3 ^ 7 + (u (σ 0) / u (σ 1) * MatrixMulApplyCondition) ^ 7) / u (σ 0) := by
      field_simp
    have hz0Impl : S.finsuppStrictBound ((∏ i, u i) ^ 2 * placeInProof_3 ^ 7 / u (σ 0) +
        (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * MatrixMulApplyCondition ^ 7 / u (σ 1))) <
        S.finsuppStrictBound ((∏ i, u i) ^ 2 * placeInProof_3 ^ 7 / u (σ 0)) := by
      rw [ez, map_div₀, map_mul, map_div₀, map_mul, map_pow, map_pow, h0,
        mul_div_right_comm, mul_div_right_comm (S.finsuppStrictBound (∏ i, u i) ^ 2)]
      refine mul_lt_mul_of_pos_left ?_ hc0
      refine lt_of_le_of_lt (powBoundInProof_1083 S.finsuppStrictBound _ _ hMulEqPlace) ?_
      rw [pow_succ' (S.finsuppStrictBound placeInProof_3) 6]
      exact mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ hPlaceDistinct))
    have distMvPolynomial := mapZeroZeroLtIffLt_6 S hz0Impl d
    have hmdImpl : S.w d ((u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * MatrixMulApplyCondition ^ 7 / u (σ 1))) =
        S.w d ((∏ i, u i) ^ 2 * placeInProof_3 ^ 7 / u (σ 0)) := by
      have e : (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * MatrixMulApplyCondition ^ 7 / u (σ 1)) =
          ((∏ i, u i) ^ 2 * placeInProof_3 ^ 7 / u (σ 0) +
            (u (σ 0) / u (σ 1)) ^ 6 * ((∏ i, u i) ^ 2 * MatrixMulApplyCondition ^ 7 / u (σ 1))) -
          (∏ i, u i) ^ 2 * placeInProof_3 ^ 7 / u (σ 0) := by ring
      rw [e, (S.w d).map_sub_eq_of_lt_right distMvPolynomial]
    have hr0 : S.w d (u (σ 0) / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr (div_ne_zero hu0 hu1)
    have hb0Impl : S.w d ((∏ i, u i) ^ 2 * MatrixMulApplyCondition ^ 7 / u (σ 1)) ≠ 0 := (S.w d).ne_zero_iff.mpr
      (div_ne_zero (mul_ne_zero (pow_ne_zero _ hSumMemRange) (pow_ne_zero _ hMapZeroDistinct_14)) hu1)
    have ho := congrArg primrecSucc hmdImpl
    rw [map_mul, primrecSuccIdentity_184 (by rw [map_pow]; exact pow_ne_zero _ hr0) hb0Impl, hobImpl, hPrimrecSuccEqZero_4,
      map_pow, primrecSuccIdentity_23 hr0] at ho
    omega
  obtain ⟨k, hIccEqMemIcc⟩ := hI
  have hkN : S.finsuppStrictBound (u k) = maxCoordinateValuation S.finsuppStrictBound u := by
    by_contra h
    exact finsuppSingle_53 k (lt_of_le_of_ne (hle k) h) hIccEqMemIcc
  have honeImpl : ∀ a, S.finsuppStrictBound (u a) = maxCoordinateValuation S.finsuppStrictBound u → ∃ c : K,
      S.finsuppStrictBound (u k / u a - algebraMap K F c) < 1 := by
    intro a ha
    by_cases hka : k = a
    · refine ⟨1, ?_⟩
      rw [hka, div_self (hvImpl a), map_one, sub_self, map_zero]
      exact zero_lt_one
    obtain ⟨x, y, hxy, hxk, hxa, hyk, hya⟩ := kDistinct_4 k a hka
    obtain ⟨c', hHc_6, hHc_7, hc'⟩ : ∃ c', c' ≠ k ∧ c' ≠ a ∧ S.finsuppStrictBound (u c') = maxCoordinateValuation S.finsuppStrictBound u := by
      by_cases hx : S.finsuppStrictBound (u x) = maxCoordinateValuation S.finsuppStrictBound u
      · exact ⟨x, hxk, hxa, hx⟩
      · exact ⟨y, hyk, hya, ltOfLeOfNeLeSupLt hS x y hxy (lt_of_le_of_ne (hle x) hx)⟩
    obtain ⟨σ, e0, e1, e3Impl⟩ := aNePerm k a c' hka (Ne.symm hHc_6) (Ne.symm hHc_7)
    have hp := pairInProof_27 σ (by rw [e0]; exact hkN) (by rw [e1]; exact ha) (by rw [e3Impl]; exact hc')
      (by rw [e0]; exact hIccEqMemIcc)
    rw [e0, e1] at hp
    have hle1 : ∀ d, S.w d (u k / u a) ≤ 1 := fun d =>
      aLeOne ((S.w d).ne_zero_iff.mpr (div_ne_zero (hvImpl k) (hvImpl a)))
        (by rw [S.size, map_div₀, hkN, ha, div_self inlInr]; exact valueNonpos_15 one_ne_zero le_rfl)
        (hp.2 d)
    exact S.regular _ hle1
  obtain ⟨i, j, hi, hc⟩ := hS.2.2.2.2.2.2.1
  by_cases hj : S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u
  · obtain ⟨ci, hci⟩ := honeImpl i hi
    obtain ⟨cjImpl, hcj⟩ := honeImpl j hj
    apply hc (ci / cjImpl)
    have hx : S.finsuppStrictBound (u k / u j) = 1 := by rw [map_div₀, hkN, hj, div_self inlInr]
    have hy : S.finsuppStrictBound (u k / u i) = 1 := by rw [map_div₀, hkN, hi, div_self inlInr]
    have := subLtOne_24 S.finsuppStrictBound hy hx hci hcj
    have e : u k / u i / (u k / u j) = u j / u i := by
      have := hvImpl i
      have := hvImpl j
      have := hvImpl k
      field_simp
    rw [map_div₀ (algebraMap K F), ← e]
    exact this
  · apply hc 0
    rw [map_zero, sub_zero, map_div₀, div_lt_one₀ (zero_lt_iff.mpr (S.finsuppStrictBound.ne_zero_iff.mpr (hvImpl i))),
      hi]
    exact lt_of_le_of_ne (hle j) hj

theorem permConditionGam {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u)
    (hB : ∀ (σ : Perm (Fin 4)) E, GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E →
      (σ 0 ∈ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E = dEqAdd D S.finsuppStrictBound S.δ0 u) ∧
        (σ 0 ∉ I → isUnitIffEval S.finsuppStrictBound (u ∘ σ) E < dEqAdd D S.finsuppStrictBound S.δ0 u))
    (hR : ∀ (σ : Perm (Fin 4)) E, GamEquivCondition D S.finsuppStrictBound S.δ0 q0 (u ∘ σ) E → σ 0 ∈ I →
      (∀ d, primrecSucc (S.w d ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0))) = 0) ∧
        ∃ c : K, S.finsuppStrictBound ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0) - algebraMap K F c) <
          S.finsuppStrictBound ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)))
    (hP : ∀ i j, pp D S.finsuppStrictBound u i j = maxWronskianRatio D S.finsuppStrictBound u → ∀ d, 0 ≤ primrecSucc (pp D (S.w d) u i j))
    (hK : ∀ σ : Perm (Fin 4), S.finsuppStrictBound (u (σ 0)) = maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (u (σ 1)) = maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound (u (σ 3)) = maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound ((∏ i, u i) ^ 2 * (prodMemF D S.δ0 q0 (u ∘ σ) / u (σ 0) +
        u (σ 0) * prodMemF D S.δ0 q0 (u ∘ σ ∘ swap 0 1) / u (σ 1) ^ 2 -
        subringIdentity D (u (σ 2) / u (σ 3)) * gam D (u ∘ σ) / u (σ 1)) ^ 7 / u (σ 0)) ^ 7 ≤
        S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u) (hJImpl : univSup_12 D S.finsuppStrictBound S.δ0 u ≤ maxWronskianRatio D S.finsuppStrictBound u) : False := by
  have hM : PermCondition_3 u S q0 I := ⟨hz, hB, hR, hP, hK, hJImpl⟩
  obtain ⟨C⟩ := choiceInProof hS hM
  have hsq := gamStrictBound_2 hS hM C
  by_cases hg : S.finsuppStrictBound (gam D u) ^ 28 * S.finsuppStrictBound (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D S.finsuppStrictBound u ∨ gam D u = 0
  · exact leSupMemUniv hS hI hM C hg
  rw [not_or] at hg
  have hx : (∏ i, u i) * gam D u ^ 7 ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hS.2.1.ne i) (pow_ne_zero _ hg.2)
  have hg' : ¬ S.finsuppStrictBound (gam D u) ^ 28 * S.finsuppStrictBound (∏ i, u i) ^ 4 < linearIndependentGtSubmodule D S.finsuppStrictBound u := hg.1
  obtain ⟨d, hd⟩ := primrecSuccStrictBound_2 hS hx 4 (by norm_num)
  have hd' : 4 * primrecSucc (maxCoordinateValuation (S.w d) u) < primrecSucc (S.w d ((∏ i, u i) * gam D u ^ 7)) := by
    exact_mod_cast hd
  exact mvPolynomialPowIdentity hS hM C hg' hsq d hd' (primrecSuccIdentity_185 hS hM C hg' hsq d hd')


theorem ltOrGeUnivSup {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} {S : DualNumberInProof 2 K F D} {q0 : F → F}
    {q : S.Dir → F → F} {I : Set (Fin 4)} (hS : UltrafilterTendstoTendstoCharZero u S q0 q I)
    (hI : I.Nonempty) (hz : ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u) : False := by
  have hB := fun σ E hE => neZeroIffExistsNotMem hS σ E hE
  have hR := fun σ E hE hk => primrecSuccLtProd hS σ E hE hk
  have hP := fun i j h d => primrecSuccNonneg_52 hS i j h d
  have hK := fun σ h0 h1 h3 => swapLePow hS hz σ h0 h1 h3
  rcases lt_or_ge (maxWronskianRatio D S.finsuppStrictBound u) (univSup_12 D S.finsuppStrictBound S.δ0 u) with hJImpl | hJImpl
  · exact smallBound_6 hS hI hz hB hR hP hK hJImpl
  · exact permConditionGam hS hI hz hB hR hP hK hJImpl

theorem keyPerm_2 (hL : Loc) : ForAllDataNonnegativeCondition_2 := by
  intro K F _ _ _ _ _ D u hs S q0 q hb rEqZero hf I hT hM hE i hi
  have hS : UltrafilterTendstoTendstoCharZero u S q0 q I := ⟨hL, hs, hb, rEqZero, hf, hT, hM, hE⟩
  have key : ∀ ρ : Perm (Fin 4), pairedWronskianRatio D S.finsuppStrictBound (u ∘ ρ) < maxWronskianRatio D S.finsuppStrictBound u → ρ 0 ∈ I → ρ 1 ∈ I := by
    intro ρ hρ h0
    have := oneMemI (mapOfNatAlgebraMap_2 hS ρ) (by rwa [leAntisymmUnfoldEq_3]) (by simpa using h0)
    simpa using this
  set τ : Perm (Fin 4) := swap 1 i.succ with hτ
  have valuationInProof_97 : pairedWronskianRatio D S.finsuppStrictBound (u ∘ τ) < maxWronskianRatio D S.finsuppStrictBound u := hi
  have hz1Impl : pairedWronskianRatio D S.finsuppStrictBound (u ∘ ⇑(τ * swap (0 : Fin 4) 1)) < maxWronskianRatio D S.finsuppStrictBound u := by
    have e : u ∘ ⇑(τ * swap (0 : Fin 4) 1) = (u ∘ ⇑τ) ∘ ⇑(swap (0 : Fin 4) 1) := rfl
    rw [e, nonnegativeIdentity_27]
    exact valuationInProof_97
  have hz2 : pairedWronskianRatio D S.finsuppStrictBound (u ∘ ⇑(τ * permInProof_7)) < maxWronskianRatio D S.finsuppStrictBound u := by
    have e : u ∘ ⇑(τ * permInProof_7) = (u ∘ τ) ∘ permInProof_7 := rfl
    rw [e, nonnegativeIdentity_8]
    exact valuationInProof_97
  have hz3 : pairedWronskianRatio D S.finsuppStrictBound (u ∘ ⇑(τ * permInProof_7 * swap (0 : Fin 4) 1)) < maxWronskianRatio D S.finsuppStrictBound u := by
    have e : u ∘ ⇑(τ * permInProof_7 * swap (0 : Fin 4) 1) =
        (u ∘ ⇑(τ * permInProof_7)) ∘ ⇑(swap (0 : Fin 4) 1) := rfl
    rw [e, nonnegativeIdentity_27]
    exact hz2
  have a := key τ valuationInProof_97
  have b := key _ hz1Impl
  have c := key _ hz2
  have d := key _ hz3
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right] at b c d
  have p0 : permInProof_7 0 = 2 := by decide
  have p1 : permInProof_7 1 = 3 := by decide
  rw [p0, p1] at c d
  exact ⟨⟨a, b⟩, ⟨c, d⟩⟩

theorem neZeroIffExists_4 (hL : Loc) : ForAllDataCondition_9 := by
  intro K F _ _ _ _ _ D u hs S q0 q hb rEqZero hf I hI hT hM hE
  by_contra hz
  exact ltOrGeUnivSup ⟨hL, hs, hb, rEqZero, hf, hT, hM, hE⟩ hI hz

end neronKeyPerm

theorem neronKeyPerm : LocPointCondition_5 := by
  intro hL
  exact neronKeyPerm.neron (neronKeyPerm.neZeroIffExists_4 hL) (neronKeyPerm.keyPerm_2 hL)

end Arithmetic.LevelSeven
