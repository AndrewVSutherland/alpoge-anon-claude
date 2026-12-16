module
public import P.EffectiveHeightBounds.FormHeights.ComputableCondition2
public import P.EffectiveHeightBounds.KappaConstants.NumberFieldAffineHeightCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

def NumberFieldSubmoduleCondition_2 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (U : Submodule K (Fin n → K)), ProjectiveVarietiesGeneralTypeCase L U → affineHeightDim U ≤ (4 : ℝ) ^ n * n * (listHeight L + n)

def NumberFieldFinrankCondition_261 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceInProof_42 submoduleZMod_2 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T infinitePlaceInProof_42 submoduleZMod_2 x ≤ relativeLogHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A n R d t : ℝ) * prodMemF L T < affineHeight x →
      (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ ∃ U : Submodule K (Fin n → K), ProjectiveVarietiesGeneralTypeCase L U ∧ x ∈ U

def ArithmeticRothCondition_53 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalInProof_49 : ℕ → ℕ), NumberFieldFinitePlaceCondition_7 →
    NumberFieldFinrankCondition_30 C₃ → NumberFieldFinrankCondition_34 C₇ → NumberFieldFinrankCondition_52 Cₛ → NumberFieldFinrankCondition_42 naturalInProof_49 → NumberFieldFinrankCondition_172 G →
    NumberFieldFinrankCondition_261 (kappa38 G C₃ C₇ Cₛ naturalInProof_49)

def arithmeticRoth_64 (n : ℕ) : ℕ := 4 ^ n * (n + 1) ^ 2

theorem listHeightUnfold_2 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hE : NumberFieldFinrankCondition_261 A)
    (nhdsInProof : NumberFieldSubmoduleCondition_2) (hN : NumberFieldSubmoduleCondition_3) (hunitInProof_7 : NumberFieldAffineHeightCondition_2) :
    ArithmeticRothCondition_10 A arithmeticRoth_64 := by
  intro n R d t hn K _ _ hd L T infinitePlaceInProof_42 submoduleZMod_2 hF x hx hl hA
  have h7 : 0 ≤ listHeight L := (hunitInProof_7.2.2.2.2.2.2.1 K n R L T).2.2.1
  have hB : (arithmeticRoth_64 n : ℝ) = 4 ^ n * ((n : ℝ) + 1) ^ 2 := by
    unfold arithmeticRoth_64
    push_cast
    ring
  have degreeOfInProof_2 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hE n R d t hn K hd L T infinitePlaceInProof_42 submoduleZMod_2 hF x hx hl hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := hunitInProof_7.2.2.2.2.2.1 K n R L r hr0
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  · obtain ⟨y, hy0, hyU, hyh⟩ := hN n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have h2 := nhdsInProof n R K L U hU
    rw [hB]
    have key : (n : ℝ) * (listHeight L + n) ≤ ((n : ℝ) + 1) ^ 2 * (1 + listHeight L) := by
      nlinarith [mul_nonneg (mul_nonneg hn0Impl hn0Impl) h7, mul_nonneg hn0Impl h7]
    calc affineHeight y ≤ affineHeightDim U := hyh
      _ ≤ 4 ^ n * n * (listHeight L + n) := h2
      _ = 4 ^ n * ((n : ℝ) * (listHeight L + n)) := by ring
      _ ≤ 4 ^ n * (((n : ℝ) + 1) ^ 2 * (1 + listHeight L)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 4 ^ n * ((n : ℝ) + 1) ^ 2 * (1 + listHeight L) := by ring

theorem arithmeticRoth_42 {IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {naturalInProof_49 : ℕ → ℕ} (hH : NumberFieldFinrankCondition_19 IsUnitSubmonoidCondition) (argumentInProof_4 : ArithmeticRothCondition_15) (schemeInProof_22 : ArithmeticRothCondition_53) (h₁ : NumberFieldFinitePlaceCondition_7)
    (h₃ : NumberFieldFinrankCondition_30 C₃) (h₄ : NumberFieldFinrankCondition_39 finitePlace_24) (hCB : MatrixMatrixCondition_5) (hclosedInProof_2 : AbsoluteValueMatrixCondition_3)
    (hDU : AbsoluteValueMaxCondition) (argumentInProof_12 : NumberFieldLinearIndependent_2) (h₇ : NumberFieldFinrankCondition_34 C₇) (nhdsInProof : NumberFieldSubmoduleCondition_2)
    (hN : NumberFieldSubmoduleCondition_3) (hS : NumberFieldFinrankCondition_52 Cₛ) (hP : NumberFieldFinrankCondition_42 naturalInProof_49) (hunitInProof_7 : NumberFieldAffineHeightCondition_2) :
    ArithmeticRothCondition_10 (matrixBlockSize IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49) arithmeticRoth_64 :=
  listHeightUnfold_2 (schemeInProof_22 _ C₃ C₇ Cₛ naturalInProof_49 h₁ h₃ h₇ hS hP (argumentInProof_4 IsUnitSubmonoidCondition C₃ finitePlace_24 hH h₃ h₄ hCB hclosedInProof_2 hDU argumentInProof_12))
    nhdsInProof hN hunitInProof_7

theorem computableCondition_6 {IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ finitePlace_24 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {naturalInProof_49 : ℕ → ℕ}
    (hComputableGt_5 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsUnitSubmonoidCondition p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hComputableGt_6 : Computable fun p : ℕ × ℕ × ℕ => finitePlace_24 p.1 p.2.1 p.2.2)
    (hComputableGt_3 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hComputableGt_4 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (computableInProof_143 : Computable naturalInProof_49)
    (hH : NumberFieldFinrankCondition_19 IsUnitSubmonoidCondition) (argumentInProof_4 : ArithmeticRothCondition_15) (schemeInProof_22 : ArithmeticRothCondition_53) (h₁ : NumberFieldFinitePlaceCondition_7)
    (h₃ : NumberFieldFinrankCondition_30 C₃) (h₄ : NumberFieldFinrankCondition_39 finitePlace_24) (hCB : MatrixMatrixCondition_5) (hclosedInProof_2 : AbsoluteValueMatrixCondition_3)
    (hDU : AbsoluteValueMaxCondition) (argumentInProof_12 : NumberFieldLinearIndependent_2) (h₇ : NumberFieldFinrankCondition_34 C₇) (nhdsInProof : NumberFieldSubmoduleCondition_2)
    (hN : NumberFieldSubmoduleCondition_3) (hS : NumberFieldFinrankCondition_52 Cₛ) (hP : NumberFieldFinrankCondition_42 naturalInProof_49) (hunitInProof_7 : NumberFieldAffineHeightCondition_2) :
    ComputableCondition_19 :=
  ⟨fun p => matrixBlockSize IsUnitSubmonoidCondition C₃ finitePlace_24 C₇ Cₛ naturalInProof_49 p.1 p.2.1 p.2.2.1 p.2.2.2, arithmeticRoth_64,
    computableGt_11 hComputableGt_5 c₃ hComputableGt_6 hComputableGt_3 hComputableGt_4 computableInProof_143 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    (coeffMemW (computableGtPow (computableGtC 4) Computable.id) (computableGtPow (coeffIdentity Computable.id (computableGtC 1)) (computableGtC 2))).of_eq
      fun _ => rfl,
    arithmeticRoth_42 hH argumentInProof_4 schemeInProof_22 h₁ h₃ h₄ hCB hclosedInProof_2 hDU argumentInProof_12 h₇ nhdsInProof hN hS hP hunitInProof_7⟩

end Arithmetic.Roth.Subspace
