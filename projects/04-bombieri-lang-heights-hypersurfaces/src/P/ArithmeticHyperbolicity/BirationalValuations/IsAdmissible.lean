import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import P.ArithmeticHyperbolicity.BirationalValuations.AevalIdentity
import P.ArithmeticHyperbolicity.BirationalValuations.FinitePlaceLeFinrank

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module

namespace Arithmetic.BombieriLang.IsSomeDetEqZeroOfColumnEqZeroTheory

open Arithmetic.BombieriLang.CiSupLeHasFiniteMulSupportTheory (algebraMapInProof_2 valuationEqUnder valuationEqOne eqOrNeInvZeroEq valuationNeZero idealStrictBound
  idealBound_7)

inductive MonicCondition (k K : Type) (p M c s : ℕ) where
  | unit (u : Fin p → K)
  | small (u : Fin p → K) (x : K)
  | eqn (u : Fin p → K) (j : Fin c) (b : Fin (M + 1)) (l : Fin s)
  | const (a : k)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : Model k K} (Δ : ModelCountSizeEqnData Y) {p : ℕ}
  (D : Fin p → Derivation k K K) (E : Set K) (m : ℕ) (f : Fin (p + 1) → K)

abbrev SpacePtsConditionCondition : Type := MonicCondition k K p Y.M Δ.count Δ.size

def aevalEqn (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval Y.x (Δ.eqn j l)

def aevalEqnDeg (j : Fin Δ.count) (b : Fin (Y.M + 1)) (l : Fin Δ.size) : K := aevalEqn Δ j l / Y.x b ^ Δ.deg j

def adjoinRootMaximalIdeal (u : Fin p → K) (y : K) (i : Fin (p + 1)) : K := (f i / matrixDependent D u ^ m) ^ Δ.level / y ^ m

def fieldIdentity : SpacePtsConditionCondition Δ (p := p) → Option (Fin p → K)
  | .unit u => some u
  | .small u _ => some u
  | .eqn u _ _ _ => some u
  | .const _ => none

def IsAdmissibleImpl : SpacePtsConditionCondition Δ (p := p) → Prop
  | .unit u => matrixDependent D u ≠ 0 ∧ ∀ i, u i ∈ E
  | .small u x => matrixDependent D u ≠ 0 ∧ (∀ i, u i ∈ E) ∧ x ≠ 0
  | .eqn u j _ l => matrixDependent D u ≠ 0 ∧ (∀ i, u i ∈ E) ∧ aevalEqn Δ j l ≠ 0
  | .const a => a ≠ 0

open Classical in
def unitUniv : SpacePtsConditionCondition Δ (p := p) → Finset K
  | .unit u => Finset.univ.image (adjoinRootMaximalIdeal Δ D m f u 1) ∪ Finset.univ.image u ∪ Finset.univ.image (fun i => (u i)⁻¹)
  | .small u x => Finset.univ.image (adjoinRootMaximalIdeal Δ D m f u (x ^ Δ.level))
  | .eqn u j b l => Finset.univ.image (adjoinRootMaximalIdeal Δ D m f u (aevalEqnDeg Δ j b l ^ Δ.weight j)) ∪
      Finset.univ.image (fun i => Y.x i / Y.x b) ∪ Finset.univ.image (fun l' => aevalEqn Δ j l' / aevalEqn Δ j l)
  | .const _ => ∅

open Classical in
def unitSmall : SpacePtsConditionCondition Δ (p := p) → Finset K
  | .unit _ => ∅
  | .small _ x => {x}
  | .eqn _ j b l => {aevalEqnDeg Δ j b l}
  | .const a => {algebraMap k K a}

open Classical in
def isAdmissibleUnitUniv (c : SpacePtsConditionCondition Δ (p := p)) : Finset K := if IsAdmissibleImpl Δ D E c then unitUniv Δ D m f c else ∅

open Classical in
def subringSubringExt (c : SpacePtsConditionCondition Δ (p := p)) : Finset K := if IsAdmissibleImpl Δ D E c then unitSmall Δ c else {1}

theorem isAdmissibleFieldIdentity_2 {c : SpacePtsConditionCondition Δ (p := p)} {u : Fin p → K} (hc : IsAdmissibleImpl Δ D E c) (hu : fieldIdentity Δ c = some u) :
    matrixDependent D u ≠ 0 ∧ ∀ i, u i ∈ E := by
  cases c <;> simp only [fieldIdentity, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
    simp only [IsAdmissibleImpl] at hc <;> first | exact hc | exact ⟨hc.1, hc.2.1⟩

theorem fieldIdentityConst {c : SpacePtsConditionCondition Δ (p := p)} (hc : fieldIdentity Δ c = none) : ∃ a, c = .const a := by
  cases c <;> simp only [fieldIdentity, reduceCtorEq] at hc
  exact ⟨_, rfl⟩

private theorem aMemO_3 {O : ValuationSubring K} {a : K} {e : ℕ} (he : 0 < e) (h : a ^ e ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff he.ne').mp h

private theorem aMemO_8 {O : ValuationSubring K} {a y : K} {e n : ℕ} (he : 0 < e) (hy : y ∈ O)
    (hy0 : y ≠ 0) (h : a ^ e / y ^ n ∈ O) : a ∈ O := by
  refine aMemO_3 he ?_
  rw [← div_mul_cancel₀ (a ^ e) (pow_ne_zero n hy0)]
  exact mul_mem h (pow_mem hy n)

theorem isAdmissibleFieldIdentity {O : ValuationSubring K} {c : SpacePtsConditionCondition Δ (p := p)} {u : Fin p → K} (hc : IsAdmissibleImpl Δ D E c)
    (hu : fieldIdentity Δ c = some u) (hA : ∀ a ∈ isAdmissibleUnitUniv Δ D E m f c, a ∈ O) (hB : ∀ b ∈ subringSubringExt Δ D E c, O.valuation b < 1)
    (i : Fin (p + 1)) : f i / matrixDependent D u ^ m ∈ O := by
  have hA' : ∀ a ∈ unitUniv Δ D m f c, a ∈ O := by simpa only [isAdmissibleUnitUniv, hc, ↓reduceIte] using hA
  have hB' : ∀ b ∈ unitSmall Δ c, O.valuation b < 1 := by simpa only [subringSubringExt, hc, ↓reduceIte] using hB
  cases c with
  | unit u' =>
    simp only [fieldIdentity, Option.some.injEq] at hu
    subst hu
    have hq := hA' (adjoinRootMaximalIdeal Δ D m f u' 1 i) (by simp [unitUniv])
    exact aMemO_8 Δ.valuePos_15 (one_mem O) one_ne_zero hq
  | small u' x =>
    simp only [fieldIdentity, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2.2
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [unitSmall])).le
    have hq := hA' (adjoinRootMaximalIdeal Δ D m f u' (x ^ Δ.level) i) (by simp [unitUniv])
    exact aMemO_8 Δ.valuePos_15 (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | eqn u' j b l =>
    simp only [fieldIdentity, Option.some.injEq] at hu
    subst hu
    have he0 : aevalEqnDeg Δ j b l ≠ 0 := div_ne_zero hc.2.2 (pow_ne_zero _ (Y.x_ne b))
    have he : aevalEqnDeg Δ j b l ∈ O := (O.valuation_le_one_iff _).mp (hB' _ (by simp [unitSmall])).le
    have hq := hA' (adjoinRootMaximalIdeal Δ D m f u' (aevalEqnDeg Δ j b l ^ Δ.weight j) i) (by simp [unitUniv])
    exact aMemO_8 Δ.valuePos_15 (pow_mem he _) (pow_ne_zero _ he0) hq
  | const a => simp [fieldIdentity] at hu

theorem isAdmissibleValuation {O : ValuationSubring K} (hk : ∀ a : k, algebraMap k K a ∈ O) {c : SpacePtsConditionCondition Δ (p := p)}
    (hc : IsAdmissibleImpl Δ D E c) (hB : ∀ b ∈ subringSubringExt Δ D E c, O.valuation b < 1) : (fieldIdentity Δ c).isSome := by
  cases c with
  | const a =>
    exfalso
    have ha : a ≠ 0 := hc
    have hlt : O.valuation (algebraMap k K a) < 1 := hB _ (by simp [subringSubringExt, hc, unitSmall])
    have hinv : O.valuation (algebraMap k K a)⁻¹ ≤ 1 := by
      rw [← map_inv₀]
      exact (O.valuation_le_one_iff _).mpr (hk a⁻¹)
    have h1 := (O.valuation.one_lt_val_iff (inv_ne_zero ((map_ne_zero (algebraMap k K)).mpr ha))).mpr
      (by rwa [inv_inv])
    exact (not_lt.mpr hinv) h1
  | _ => rfl

theorem hNeIsHomogeneous (hAlgebraMapMemO : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ E) ∧ matrixDependent D u ≠ 0 ∧ y ≠ 0 ∧ (∀ i, (f i / matrixDependent D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.GroundMvPolynomialMonicDownData O j x ∧ y = x ^ Δ.weight j)))
    (O : ValuationSubring K) : ∃ c : SpacePtsConditionCondition Δ (p := p), IsAdmissibleImpl Δ D E c ∧ (∀ a ∈ isAdmissibleUnitUniv Δ D E m f c, a ∈ O) ∧
      ∀ b ∈ subringSubringExt Δ D E c, O.valuation b < 1 := by
  classical
  by_cases hk : ∀ a : k, algebraMap k K a ∈ O
  swap
  · obtain ⟨a, ha⟩ := not_forall.mp hk
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact ha (by rw [map_zero]; exact zero_mem O)
    have hgt : 1 < O.valuation (algebraMap k K a) := not_le.mp fun h => ha ((O.valuation_le_one_iff _).mp h)
    have hlt : O.valuation (algebraMap k K a⁻¹) < 1 := by
      rw [map_inv₀]
      exact (O.valuation.one_lt_val_iff ((map_ne_zero (algebraMap k K)).mpr ha0)).mp hgt
    have hV : IsAdmissibleImpl Δ D E (.const a⁻¹ : SpacePtsConditionCondition Δ (p := p)) := inv_ne_zero ha0
    refine ⟨.const a⁻¹, hV, ?_, ?_⟩
    · simp [isAdmissibleUnitUniv, hV, unitUniv]
    · simpa [subringSubringExt, hV, unitSmall] using hlt
  obtain ⟨u, y, hE, hJImpl, hy0, hq, hcaseImpl⟩ := hAlgebraMapMemO O hk
  rcases hcaseImpl with ⟨hu, rfl⟩ | ⟨x, hx, rfl | ⟨j, ⟨b, l, hb, hvImpl, hmax⟩, rfl⟩⟩
  · have hV : IsAdmissibleImpl Δ D E (.unit u : SpacePtsConditionCondition Δ (p := p)) := ⟨hJImpl, hE⟩
    refine ⟨.unit u, hV, ?_, ?_⟩
    · simp only [isAdmissibleUnitUniv, hV, ↓reduceIte, unitUniv, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hq i
      · exact (O.valuation_le_one_iff _).mp (hu i).le
      · exact (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu i, inv_one])
    · simp [subringSubringExt, hV, unitSmall]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow Δ.valuePos_15.ne')
    have hV : IsAdmissibleImpl Δ D E (.small u x : SpacePtsConditionCondition Δ (p := p)) := ⟨hJImpl, hE, hx0⟩
    refine ⟨.small u x, hV, ?_, ?_⟩
    · simp only [isAdmissibleUnitUniv, hV, ↓reduceIte, unitUniv, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ⟨i, rfl⟩
      exact hq i
    · simpa [subringSubringExt, hV, unitSmall] using hx
  · have hv' : O.valuation x = O.valuation (aevalEqnDeg Δ j b l) := hvImpl
    have hE0 : aevalEqn Δ j l ≠ 0 := by
      intro hE0
      obtain ⟨l', hl'⟩ := Δ.proper j
      have h0 := hmax l'
      rw [show aeval Y.x (Δ.eqn j l) = 0 from hE0, map_zero, le_zero_iff, Valuation.zero_iff] at h0
      exact hl' h0
    have hV : IsAdmissibleImpl Δ D E (.eqn u j b l : SpacePtsConditionCondition Δ (p := p)) := ⟨hJImpl, hE, hE0⟩
    refine ⟨.eqn u j b l, hV, ?_, ?_⟩
    · simp only [isAdmissibleUnitUniv, hV, ↓reduceIte, unitUniv, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨l', rfl⟩)
      · refine (O.valuation_le_one_iff _).mp ?_
        have h := (O.valuation_le_one_iff _).mpr (hq i)
        simpa only [adjoinRootMaximalIdeal, map_div₀, map_pow, hv'] using h
      · exact hb i
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [map_div₀]
        exact div_le_one_of_le₀ (hmax l') zero_le
    · simp only [subringSubringExt, hV, ↓reduceIte, unitSmall, Finset.mem_singleton, forall_eq]
      rw [← hv']
      exact hx

private theorem logBound_116 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {q L : ℕ}
    (g : Fin (q + 1) → F) (hL : L ≠ 0) (hg : g 0 ≠ 0) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, w (g i) ^ L ≤ B ^ L) :
    Real.log (⨆ i, w (g i)) ≤ Real.log B := by
  have hle : ∀ i, w (g i) ≤ B := fun i => (pow_le_pow_iff_left₀ (apply_nonneg w _) hB hL).1 (h i)
  have hpos : 0 < ⨆ i, w (g i) :=
    (FinitePlace.pos_iff.2 hg).trans_le (le_ciSup (f := fun i => w (g i)) (Set.finite_range _).bddAbove 0)
  exact Real.log_le_log hpos (ciSup_le hle)

private theorem levelLeMatrixDependent {F : Type} [Field F] [NumberField F] (z : PointImpl K F) (w : FinitePlace F)
    (u : Fin p → K) (y : K) (i : Fin (p + 1)) (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hq : adjoinRootMaximalIdeal Δ D m f u y i ∈ z.A) (hq1Impl : w (z.val (adjoinRootMaximalIdeal Δ D m f u y i)) ≤ 1) (hfi : f i ∈ z.A)
    (hJImpl : matrixDependent D u ∈ z.A) (hJ0Impl : matrixDependent D u ≠ 0) :
    w (z.val (f i)) ^ Δ.level ≤ w (z.val (matrixDependent D u)) ^ (m * Δ.level) * w (z.val y) ^ m := by
  have key : f i ^ Δ.level = adjoinRootMaximalIdeal Δ D m f u y i * y ^ m * matrixDependent D u ^ (m * Δ.level) := by
    simp only [adjoinRootMaximalIdeal, div_pow, ← pow_mul]
    field_simp
  rw [← map_pow, ← valuationEqUnder z hfi, key, algebraMapInProof_2 z (mul_mem hq (pow_mem hy m)) (pow_mem hJImpl _),
    algebraMapInProof_2 z hq (pow_mem hy m), valuationEqUnder z hy, valuationEqUnder z hJImpl, map_mul, map_mul, map_pow, map_pow]
  have h0 : 0 ≤ w (z.val y) ^ m * w (z.val (matrixDependent D u)) ^ (m * Δ.level) :=
    mul_nonneg (pow_nonneg (apply_nonneg w _) _) (pow_nonneg (apply_nonneg w _) _)
  calc _ = w (z.val (adjoinRootMaximalIdeal Δ D m f u y i)) * (w (z.val y) ^ m * w (z.val (matrixDependent D u)) ^ (m * Δ.level)) := by
        ring
    _ ≤ 1 * (w (z.val y) ^ m * w (z.val (matrixDependent D u)) ^ (m * Δ.level)) := mul_le_mul_of_nonneg_right hq1Impl h0
    _ = _ := by ring

open Classical in
theorem finitePlaceLeLog {F : Type} [Field F] [NumberField F] (z : PointImpl K F) (w : FinitePlace F)
    (c : SpacePtsConditionCondition Δ (p := p)) (u : Fin p → K) (hc : IsAdmissibleImpl Δ D E c) (hu : fieldIdentity Δ c = some u)
    (hA : ∀ a ∈ isAdmissibleUnitUniv Δ D E m f c, a ∈ z.A ∧ w (z.val a) ≤ 1)
    (hB : ∀ b ∈ subringSubringExt Δ D E c, b ∈ z.A ∧ w (z.val b) < 1) (hf : ∀ i, f i ∈ z.A) (rEqZero : z.val (f 0) ≠ 0)
    (hJImpl : matrixDependent D u ∈ z.A) (hJ' : (matrixDependent D u)⁻¹ ∈ z.A) (hu' : ∀ i, u i ∈ z.A ∧ (u i)⁻¹ ∈ z.A)
    (hgood : Δ.IsSmoothIsSaturatedCondition z w) :
    Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (matrixDependent D u))) -
        if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := idealStrictBound w
  have hLogBound_38 : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos hN1
  have hNpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hN1)
  have hJ0Impl : matrixDependent D u ≠ 0 := (isAdmissibleFieldIdentity_2 Δ D E hc hu).1
  have hwJ : 0 < w (z.val (matrixDependent D u)) := FinitePlace.pos_iff.2 (valuationNeZero z hJImpl hJ' hJ0Impl)
  have hL : Δ.level ≠ 0 := Δ.valuePos_15.ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hFinrankEqNatDegree : (∀ i, w (z.val (f i)) ^ Δ.level ≤
      (w (z.val (matrixDependent D u)) ^ m * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level) →
      Real.log (⨆ i, w (z.val (f i))) ≤ m * (Real.log (w (z.val (matrixDependent D u))) -
        if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h
    have hS := logBound_116 w (fun i => z.val (f i)) hL rEqZero (mul_pos (pow_pos hwJ m) (pow_pos hNpos m)).le h
    rw [Real.log_mul (pow_pos hwJ m).ne' (pow_pos hNpos m).ne', Real.log_pow, Real.log_pow, Real.log_inv] at hS
    split_ifs <;> nlinarith
  have hA' : ∀ a ∈ unitUniv Δ D m f c, a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
    hA a (by simpa only [isAdmissibleUnitUniv, hc, ↓reduceIte] using ha)
  have hB' : ∀ b ∈ unitSmall Δ c, b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
    hB b (by simpa only [subringSubringExt, hc, ↓reduceIte] using hb)
  cases c with
  | const a => simp [fieldIdentity] at hu
  | unit u' =>
    simp only [fieldIdentity, Option.some.injEq] at hu
    subst hu
    have hu0 : ∀ i, u' i ≠ 0 := by
      intro i h0
      apply hJ0Impl
      unfold matrixDependent
      exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]
    have hw1 : ∀ i, w (z.val (u' i)) = 1 := by
      intro i
      obtain ⟨ha, ha1Impl⟩ := hA' (u' i) (by simp [unitUniv])
      obtain ⟨hb, hb1⟩ := hA' (u' i)⁻¹ (by simp [unitUniv])
      have hNeInProof : z.val (u' i) ≠ 0 := valuationNeZero z ha hb (hu0 i)
      rw [eqOrNeInvZeroEq z ha hb, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 hNeInProof)] at hb1
      exact le_antisymm ha1Impl hb1
    have hno : ¬ ∃ i, w (z.val (u' i)) ≠ 1 := not_exists.2 fun i h => h (hw1 i)
    have hS := logBound_116 w (fun i => z.val (f i)) hL rEqZero (pow_pos hwJ m).le fun i => by
      have hq := hA' (adjoinRootMaximalIdeal Δ D m f u' 1 i) (by simp [unitUniv])
      refine (levelLeMatrixDependent Δ D m f z w u' 1 i (one_mem _) one_ne_zero hq.1 hq.2 (hf i) hJImpl hJ0Impl).trans ?_
      rw [valuationEqOne, map_one, one_pow, mul_one, pow_mul]
    rw [Real.log_pow] at hS
    simp only [hno, ↓reduceIte, sub_zero]
    exact hS
  | small u' x =>
    simp only [fieldIdentity, Option.some.injEq] at hu
    subst hu
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [unitSmall])
    have hLamIdentity_2 := idealBound_7 w hx1
    refine hFinrankEqNatDegree fun i => ?_
    have hq := hA' (adjoinRootMaximalIdeal Δ D m f u' (x ^ Δ.level) i) (by simp [unitUniv])
    refine (levelLeMatrixDependent Δ D m f z w u' (x ^ Δ.level) i (pow_mem hxA _) (pow_ne_zero _ hc.2.2) hq.1 hq.2 (hf i)
      hJImpl hJ0Impl).trans ?_
    have hxp : (w (z.val x) ^ Δ.level) ^ m ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level := by
      rw [← pow_mul, ← pow_mul, mul_comm]
      exact pow_le_pow_left₀ (apply_nonneg w _) hLamIdentity_2 _
    rw [valuationEqUnder z hxA, map_pow, pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hxp (pow_nonneg (pow_nonneg hwJ.le _) _)
  | eqn u' j b l =>
    simp only [fieldIdentity, Option.some.injEq] at hu
    subst hu
    obtain ⟨-, -, hNeZeroIffExists⟩ := hc
    have he0 : aevalEqnDeg Δ j b l ≠ 0 := div_ne_zero hNeZeroIffExists (pow_ne_zero _ (Y.x_ne b))
    obtain ⟨germInProof_15, he1⟩ := hB' (aevalEqnDeg Δ j b l) (by simp [unitSmall])
    have hg := hgood j b l hNeZeroIffExists (fun i => hA' (Y.x i / Y.x b) (by simp [unitUniv]))
      (fun l' => hA' (aevalEqn Δ j l' / aevalEqn Δ j l) (by simp [unitUniv])) germInProof_15 he1
    have hg' : w (z.val (aevalEqnDeg Δ j b l)) ^ Δ.weight j ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level := by
      rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos (zero_lt_one.trans hN1) _)]
      exact hg
    refine hFinrankEqNatDegree fun i => ?_
    have hq := hA' (adjoinRootMaximalIdeal Δ D m f u' (aevalEqnDeg Δ j b l ^ Δ.weight j) i) (by simp [unitUniv])
    have h := levelLeMatrixDependent Δ D m f z w u' (aevalEqnDeg Δ j b l ^ Δ.weight j) i (pow_mem germInProof_15 _)
      (pow_ne_zero _ he0) hq.1 hq.2 (hf i) hJImpl hJ0Impl
    rw [valuationEqUnder z germInProof_15, map_pow] at h
    calc _ ≤ w (z.val (matrixDependent D u')) ^ (m * Δ.level) * (w (z.val (aevalEqnDeg Δ j b l)) ^ Δ.weight j) ^ m := h
      _ ≤ w (z.val (matrixDependent D u')) ^ (m * Δ.level) *
            (((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (apply_nonneg w _) _) hg' m)
            (pow_nonneg hwJ.le _)
      _ = _ := by ring

end Arithmetic.BombieriLang.IsSomeDetEqZeroOfColumnEqZeroTheory
