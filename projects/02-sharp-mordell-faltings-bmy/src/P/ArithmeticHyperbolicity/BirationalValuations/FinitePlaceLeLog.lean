import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData
import P.ArithmeticHyperbolicity.BirationalValuations.IsAdmissible2

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module

namespace Arithmetic.BombieriLang.CiSupLeHasFiniteMulSupportTheory

private theorem logBound_116 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {q L : ℕ}
    (g : Fin (q + 1) → F) (hL : L ≠ 0) (hg : g 0 ≠ 0) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, w (g i) ^ L ≤ B ^ L) :
    Real.log (⨆ i, w (g i)) ≤ Real.log B := by
  have hle : ∀ i, w (g i) ≤ B := fun i => (pow_le_pow_iff_left₀ (apply_nonneg w _) hB hL).1 (h i)
  have hpos : 0 < ⨆ i, w (g i) :=
    (FinitePlace.pos_iff.2 hg).trans_le (le_ciSup (f := fun i => w (g i)) (Set.finite_range _).bddAbove 0)
  exact Real.log_le_log hpos (ciSup_le hle)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : Model k K} (Δ : ModelCountSizeEqnData Y) (P : AbcStatement.Pair)
  (ι : P.K →+* K) (m : ℕ) {p : ℕ} (f : Fin (p + 1) → K)

private theorem levelLeMatrixDependent {F : Type} [Field F] [NumberField F] (z : PointImpl K F) (w : FinitePlace F)
    (u : Fin P.n → P.K) (y : K) (i : Fin (p + 1)) (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hq : adjoinRootMaximalIdeal Δ P ι m f u y i ∈ z.A) (hq1Impl : w (z.val (adjoinRootMaximalIdeal Δ P ι m f u y i)) ≤ 1) (hfi : f i ∈ z.A)
    (hJImpl : ι (P.matrixDet u) ∈ z.A) (hJ0Impl : ι (P.matrixDet u) ≠ 0) :
    w (z.val (f i)) ^ Δ.level ≤ w (z.val (ι (P.matrixDet u))) ^ (m * Δ.level) * w (z.val y) ^ m := by
  have key : f i ^ Δ.level = adjoinRootMaximalIdeal Δ P ι m f u y i * y ^ m * ι (P.matrixDet u) ^ (m * Δ.level) := by
    simp only [adjoinRootMaximalIdeal, div_pow, ← pow_mul]
    field_simp
  rw [← map_pow, ← valuationEqUnder z hfi, key, algebraMapInProof_2 z (mul_mem hq (pow_mem hy m)) (pow_mem hJImpl _),
    algebraMapInProof_2 z hq (pow_mem hy m), valuationEqUnder z hy, valuationEqUnder z hJImpl, map_mul, map_mul, map_pow, map_pow]
  have h0 : 0 ≤ w (z.val y) ^ m * w (z.val (ι (P.matrixDet u))) ^ (m * Δ.level) :=
    mul_nonneg (pow_nonneg (apply_nonneg w _) _) (pow_nonneg (apply_nonneg w _) _)
  calc _ = w (z.val (adjoinRootMaximalIdeal Δ P ι m f u y i)) *
        (w (z.val y) ^ m * w (z.val (ι (P.matrixDet u))) ^ (m * Δ.level)) := by ring
    _ ≤ 1 * (w (z.val y) ^ m * w (z.val (ι (P.matrixDet u))) ^ (m * Δ.level)) :=
        mul_le_mul_of_nonneg_right hq1Impl h0
    _ = _ := by ring

open Classical in
theorem finitePlaceLeLog {F : Type} [Field F] [NumberField F] [Algebra k F] (z : PointImpl K F) (w : FinitePlace F)
    (c : SpacePtsConditionCondition Δ P) (u : Fin P.n → P.K) (hc : IsAdmissibleImpl Δ P c) (hu : fieldIdentity Δ P c = some u)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a)
    (hA : ∀ a ∈ isAdmissibleUnitUniv Δ P ι m f c, a ∈ z.A ∧ w (z.val a) ≤ 1)
    (hB : ∀ b ∈ subringSubringExt Δ P c, b ∈ z.A ∧ w (z.val b) < 1) (hf : ∀ i, f i ∈ z.A) (rEqZero : z.val (f 0) ≠ 0)
    (hJImpl : ι (P.matrixDet u) ∈ z.A) (hJ' : (ι (P.matrixDet u))⁻¹ ∈ z.A)
    (hx : ∀ i, Y.x i ∈ z.A) (hx' : ∀ i, (Y.x i)⁻¹ ∈ z.A) (hE : ∀ j l, aevalEqn Δ j l ∈ z.A) :
    Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.matrixDet u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.AevalEqnCondition (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := idealStrictBound w
  have hLogBound_38 : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos hN1
  have hNpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hN1)
  have hJ0Impl : ι (P.matrixDet u) ≠ 0 := (map_ne_zero ι).2 (matrixDetNeZero Δ P hc hu)
  have hwJ : 0 < w (z.val (ι (P.matrixDet u))) := FinitePlace.pos_iff.2 (valuationNeZero z hJImpl hJ' hJ0Impl)
  have hL : Δ.level ≠ 0 := Δ.valuePos_15.ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hFinrankEqNatDegree : (∀ i, w (z.val (f i)) ^ Δ.level ≤
      (w (z.val (ι (P.matrixDet u))) ^ m * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level) →
      Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.matrixDet u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.AevalEqnCondition (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h
    have hS := logBound_116 w (fun i => z.val (f i)) hL rEqZero (mul_pos (pow_pos hwJ m) (pow_pos hNpos m)).le h
    rw [Real.log_mul (pow_pos hwJ m).ne' (pow_pos hNpos m).ne', Real.log_pow, Real.log_pow, Real.log_inv] at hS
    split_ifs <;> nlinarith
  have hLevelBound_2 : (∀ i, w (z.val (f i)) ^ Δ.level ≤ (w (z.val (ι (P.matrixDet u))) ^ m) ^ Δ.level) →
      ((if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        if Δ.AevalEqnCondition (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) →
      Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.matrixDet u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.AevalEqnCondition (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h hle
    have hS := logBound_116 w (fun i => z.val (f i)) hL rEqZero (pow_pos hwJ m).le h
    rw [Real.log_pow] at hS
    nlinarith [mul_le_mul_of_nonneg_left hle hm]
  have hA' : ∀ a ∈ unitUniv Δ P ι m f c, a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
    hA a (by simpa only [isAdmissibleUnitUniv, hc, ↓reduceIte] using ha)
  have hB' : ∀ b ∈ unitSmall Δ P c, b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
    hB b (by simpa only [subringSubringExt, hc, ↓reduceIte] using hb)
  cases c with
  | integer n => simp [fieldIdentity] at hu
  | unit u' =>
    simp only [fieldIdentity, Option.some.injEq] at hu
    subst hu
    have hu0 : ∀ i, u' i ≠ 0 := by
      intro i h0
      apply (show P.matrixDet u' ≠ 0 from hc)
      rw [AbcStatement.Pair.matrixDet]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0]
    have hw1 : ∀ i, w (z.val (ι (u' i))) = 1 := by
      intro i
      obtain ⟨ha, ha1Impl⟩ := hA' (ι (u' i)) (by simp [unitUniv])
      obtain ⟨hb, hb1⟩ := hA' (ι (u' i))⁻¹ (by simp [unitUniv])
      have hNeInProof : z.val (ι (u' i)) ≠ 0 := valuationNeZero z ha hb ((map_ne_zero ι).2 (hu0 i))
      rw [eqOrNeInvZeroEq z ha hb, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 hNeInProof)] at hb1
      exact le_antisymm ha1Impl hb1
    refine hLevelBound_2 (fun i => ?_) ?_
    · have hq := hA' (adjoinRootMaximalIdeal Δ P ι m f u' 1 i) (by simp [unitUniv])
      refine (levelLeMatrixDependent Δ P ι m f z w u' 1 i (one_mem _) one_ne_zero hq.1 hq.2 (hf i) hJImpl hJ0Impl).trans ?_
      rw [valuationEqOne, map_one, one_pow, mul_one, pow_mul]
    · have hno : ¬ ∃ i, w (z.val (ι (u' i))) ≠ 1 := not_exists.2 fun i h => h (hw1 i)
      simp only [hno, ↓reduceIte]
      split_ifs <;> linarith
  | small u' x =>
    simp only [fieldIdentity, Option.some.injEq] at hu
    subst hu
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [unitSmall])
    have hLamIdentity_2 := idealBound_7 w hx1
    refine hFinrankEqNatDegree fun i => ?_
    have hq := hA' (adjoinRootMaximalIdeal Δ P ι m f u' (x ^ Δ.level) i) (by simp [unitUniv])
    refine (levelLeMatrixDependent Δ P ι m f z w u' (x ^ Δ.level) i (pow_mem hxA _) (pow_ne_zero _ hc.2) hq.1 hq.2 (hf i)
      hJImpl hJ0Impl).trans ?_
    have hxp : (w (z.val x) ^ Δ.level) ^ m ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level := by
      rw [← pow_mul, ← pow_mul, mul_comm]
      exact pow_le_pow_left₀ (apply_nonneg w _) hLamIdentity_2 _
    rw [valuationEqUnder z hxA, map_pow, pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hxp (pow_nonneg (pow_nonneg hwJ.le _) _)
  | eqn u' x j b l =>
    simp only [fieldIdentity, Option.some.injEq] at hu
    subst hu
    obtain ⟨-, hx0, hNeZeroIffExists⟩ := hc
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [unitSmall])
    have hb0Impl : Y.x b ≠ 0 := Y.x_ne b
    have hyb : z.val (Y.x b) ≠ 0 := valuationNeZero z (hx b) (hx' b) hb0Impl
    have hFinitePlaceIdentity_16 : 0 < w (z.val (Y.x b)) := FinitePlace.pos_iff.2 hyb
    have hVolumeBound : ∀ l', z.val (aevalEqn Δ j l') = aeval (fun i => z.val (Y.x i)) (Δ.eqn j l') := fun l' =>
      (aevalIdentity_93 z hk Y.x hx (Δ.eqn j l')).2
    have hByIdentity_384 : ∀ i, w (z.val (Y.x i)) ≤ w (z.val (Y.x b)) := by
      intro i
      have h := (hA' (Y.x i / Y.x b) (by simp [unitUniv])).2
      rwa [mvPolynomialIdentity_17 z (hx i) (hx b) (hx' b), map_div₀, div_le_one hFinitePlaceIdentity_16] at h
    have hAevalBound_3 : ∀ l', w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l')) ≤
        w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l)) := by
      intro l'
      rw [← hVolumeBound, ← hVolumeBound]
      have hq := hA' (aevalEqn Δ j l' / aevalEqn Δ j l) (by simp [unitUniv])
      have e : aevalEqn Δ j l' = aevalEqn Δ j l' / aevalEqn Δ j l * aevalEqn Δ j l := (div_mul_cancel₀ _ hNeZeroIffExists).symm
      calc w (z.val (aevalEqn Δ j l')) = w (z.val (aevalEqn Δ j l' / aevalEqn Δ j l * aevalEqn Δ j l)) := by rw [← e]
        _ = w (z.val (aevalEqn Δ j l' / aevalEqn Δ j l)) * w (z.val (aevalEqn Δ j l)) := by
          rw [algebraMapInProof_2 z hq.1 (hE j l), map_mul]
        _ ≤ w (z.val (aevalEqn Δ j l)) := mul_le_of_le_one_left (apply_nonneg w _) hq.2
    have hX : w (z.val x) * w (z.val (Y.x b)) ^ Δ.deg j = w (z.val (aevalEqn Δ j l)) := by
      have ha := hA' (x * Y.x b ^ Δ.deg j / aevalEqn Δ j l) (by simp [unitUniv])
      have ha' := hA' (aevalEqn Δ j l / (x * Y.x b ^ Δ.deg j)) (by simp [unitUniv])
      have hprodImpl : x * Y.x b ^ Δ.deg j / aevalEqn Δ j l * (aevalEqn Δ j l / (x * Y.x b ^ Δ.deg j)) = 1 := by
        rw [div_mul_div_comm, mul_comm (x * Y.x b ^ Δ.deg j) (aevalEqn Δ j l)]
        exact div_self (mul_ne_zero hNeZeroIffExists (mul_ne_zero hx0 (pow_ne_zero _ hb0Impl)))
      have hw := congrArg w (congrArg z.val hprodImpl)
      rw [algebraMapInProof_2 z ha.1 ha'.1, map_mul, valuationEqOne, map_one] at hw
      have h0 := apply_nonneg w (z.val (x * Y.x b ^ Δ.deg j / aevalEqn Δ j l))
      have h1 : w (z.val (x * Y.x b ^ Δ.deg j / aevalEqn Δ j l)) = 1 := le_antisymm ha.2 (by nlinarith [ha'.2])
      have e : x * Y.x b ^ Δ.deg j = x * Y.x b ^ Δ.deg j / aevalEqn Δ j l * aevalEqn Δ j l :=
        (div_mul_cancel₀ _ hNeZeroIffExists).symm
      have he := congrArg w (congrArg z.val e)
      rw [algebraMapInProof_2 z hxA (pow_mem (hx b) _), valuationEqUnder z (hx b), algebraMapInProof_2 z ha.1 (hE j l), map_mul, map_mul,
        map_pow, h1, one_mul] at he
      exact he
    have infinitePlaceInProof_41 : (⨆ l', w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l'))) /
        (⨆ i, w (z.val (Y.x i))) ^ Δ.deg j = w (z.val x) := by
      rw [aevalIdentity_65 Δ (fun i => z.val (Y.x i)) w j b l hByIdentity_384 hAevalBound_3, ← hVolumeBound, ← hX,
        mul_div_assoc, div_self (pow_pos hFinitePlaceIdentity_16 _).ne', mul_one]
    have hbound : ∀ i, w (z.val (f i)) ^ Δ.level ≤
        (w (z.val (ι (P.matrixDet u'))) ^ m) ^ Δ.level * (w (z.val x) ^ Δ.weight j) ^ m := by
      intro i
      have hq := hA' (adjoinRootMaximalIdeal Δ P ι m f u' (x ^ Δ.weight j) i) (by simp [unitUniv])
      have h := levelLeMatrixDependent Δ P ι m f z w u' (x ^ Δ.weight j) i (pow_mem hxA _) (pow_ne_zero _ hx0) hq.1 hq.2
        (hf i) hJImpl hJ0Impl
      rwa [valuationEqUnder z hxA, map_pow, pow_mul] at h
    by_cases hUnivGtGood : Δ.AevalEqnCondition (fun i => z.val (Y.x i)) w
    · refine hLevelBound_2 (fun i => (hbound i).trans ?_) ?_
      · exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg hwJ.le _) _)
          (pow_le_one₀ (pow_nonneg (apply_nonneg w _) _) (pow_le_one₀ (apply_nonneg w _) hx1.le))
      · simp only [hUnivGtGood, ↓reduceIte]
        split_ifs <;> linarith
    · have hAevalEqPow := aevalLeIdeal Δ (fun i => z.val (Y.x i)) w j hUnivGtGood (infinitePlaceInProof_41 ▸ hx1)
      rw [infinitePlaceInProof_41] at hAevalEqPow
      refine hFinrankEqNatDegree fun i => (hbound i).trans ?_
      calc _ ≤ (w (z.val (ι (P.matrixDet u'))) ^ m) ^ Δ.level *
            ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ Δ.level) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (apply_nonneg w _) _) hAevalEqPow m)
            (pow_nonneg (pow_nonneg hwJ.le _) _)
        _ = _ := by ring

end Arithmetic.BombieriLang.CiSupLeHasFiniteMulSupportTheory
