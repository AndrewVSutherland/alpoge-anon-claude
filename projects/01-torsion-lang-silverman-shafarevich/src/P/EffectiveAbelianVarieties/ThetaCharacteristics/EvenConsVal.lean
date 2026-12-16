import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Submodule
import P.EffectiveAbelianVarieties.ThetaCharacteristics.PadicAlgClCondition2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.ExistsPrime
import P.EffectiveAbelianVarieties.ThetaCharacteristics.XMemRange
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SurjectiveIffValuation2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.RingAut
import P.EffectiveAbelianVarieties.ThetaCharacteristics.InlIdentity
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SmulSndSmulFst
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.AddSubgroupNatCastPos
import P.EffectiveAbelianVarieties.ThetaCharacteristics.CardEqSum
import P.EffectiveAbelianVarieties.ThetaCharacteristics.LstSubgroupCondition

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : ZmultiplesCarrier n → k} {a a' b b' : ZmultiplesCarrier n}

theorem expPeriod {e : AlgebraicNumbers →+* ℂ} {Ω c} {E : ℚ → AlgebraicNumbers} {θ : ZmultiplesCarrier n → AlgebraicNumbers} (h : AlgebraicNumbersMatrixIntermediate e Ω c E θ) : ratFuncSubmodule E θ :=
  ⟨EvenSubmoduleCardZmultiplesData.keyMvPolynomial e.injective (RingHom.id _) (submoduleMvPowerSeries.cNeZero_8 h) (by
    simpa only [h.ex, ← h.polynomialMvPolynomial] using intermediateFieldGt_2 h.sg (r := 2) two_ne_zero), submoduleMvPowerSeries.cardEqSum_10 h⟩

theorem ratFuncSubmodule.map {R k' : Type} [CommRing R] [Field k'] {f : R →+* k} (i : Function.Injective f)
    (φ : R →+* k') {E : ℚ → R} {θ : ZmultiplesCarrier n → R} {c : k} (c₀ : c ≠ 0)
    (h : ratFuncSubmodule (fun t => f (E t)) fun a => c * f (θ a)) : ratFuncSubmodule (fun t => φ (E t)) fun a => φ (θ a) := by
  refine ⟨EvenSubmoduleCardZmultiplesData.keyMvPolynomial i φ c₀ h.matrixInProof_21, fun a => ?_⟩
  have : (2 : R) ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : toLexInProof n 2, E (subIsSymm (natDegreeEqEval b) (∑ j, a j)) * ∏ i, θ (a i + natDegreeEqEval b) :=
    i (mul_left_cancel₀ (pow_ne_zero 4 c₀) (by
      have := h.prodLeSum a
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
      simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using this))
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using congrArg φ this

theorem mNePow_3 (h : EvenSubmoduleCardZmultiplesData 2 E θ) (t : ℚ) : ∃ m : ℕ, m ≠ 0 ∧ E t ^ m = 1 := by
  refine ⟨2 * t.den, mul_ne_zero two_ne_zero t.den_nz, ?_⟩
  rw [← zpow_natCast, ← (NatCastPosMemZmultiplesIffTheory.mulEqPow_12 h _ t).1, ← AddSubAssocZsmulOneTheory.mulEqOne_22 h t.num, ← t.mul_den_eq_num]
  congr 1
  push_cast
  ring

theorem oneIdentity_370 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {w : K} (h : ∃ m : ℕ, m ≠ 0 ∧ w ^ m = 1) :
    v w = 1 := by
  obtain ⟨m, z, e⟩ := h
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) z).1 this

theorem mulIdentity_1325 (h : EvenSubmoduleCardZmultiplesData 2 E θ) {m : ℕ} (z : m ≠ 0) (l : m • a ∈ submoduleInProof_19 n) :
    ∃ (c : toLexInProof n m) (t : ℚ), θ a = E t * θ (natDegreeEqEval c) := by
  obtain ⟨c, e⟩ := NatCastPosMemZmultiplesIffTheory.subMembership_4 z l
  exact ⟨c, _, (congrArg θ (add_sub_cancel (natDegreeEqEval c) a).symm).trans (h.mapsToIdentity _ _ e)⟩

theorem cardEqSum_16 (h : ratFuncSubmodule E θ) {m : ℕ} (z : m ≠ 0) (d : 2 ∣ m) :
    ∃ (s : toLexInProof n m → toLexInProof n 2 → toLexInProof n m) (w : toLexInProof n m → toLexInProof n 2 → ℚ), ∀ t,
      2 ^ Fintype.card n * θ (natDegreeEqEval t) ^ 4 = ∑ b, E (w t b) * (θ (natDegreeEqEval (s t b)) * θ (natDegreeEqEval b) ^ 3) := by
  choose s w e using fun (x : toLexInProof n m) (b : toLexInProof n 2) =>
    mulIdentity_1325 h.matrixInProof_21 z (a := 2 • natDegreeEqEval x + natDegreeEqEval b) (by
      rw [smul_add, smul_comm]
      exact add_mem (nsmul_mem (AddSubAssocZsmulOneTheory.castNeZeroFieldSimpMem z x) 2) (NatCastPosMemZmultiplesIffTheory.up d (AddSubAssocZsmulOneTheory.castNeZeroFieldSimpMem two_ne_zero b)))
  refine ⟨s, fun t b => subIsSymm (natDegreeEqEval b) (2 • natDegreeEqEval t) + w t b, fun t => ?_⟩
  have := h.prodLeSum ![2 • natDegreeEqEval t, 0, 0, 0]
  have s₁ : ∑ j, (![2 • natDegreeEqEval t, 0, 0, 0] : Fin 4 → ZmultiplesCarrier n) j = 2 • natDegreeEqEval t := by simp [Fin.sum_univ_four]
  have s₂ : (2 : ℚ)⁻¹ • 2 • natDegreeEqEval t = natDegreeEqEval t := by module
  simp only [s₁, s₂, Fin.prod_univ_four, Matrix.cons_val, zero_sub, zero_add, h.matrixInProof_21.even,
    show 2 • natDegreeEqEval t - natDegreeEqEval t = natDegreeEqEval t by abel, e] at this
  refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [h.matrixInProof_21.add]
  ring

theorem mulBoundInProof_442 {K T B : Type} [Field K] [Fintype T] [Fintype B] [Nonempty B] {X : T → K} {a : B → K}
    {s : T → B → T} {w : T → B → K} {q : K}
    (h : ∀ t, q * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) {c : ℝ} (h₂ : v q ≤ c)
    (h₃ : ∀ (f : B → K) (M : ℝ), 0 ≤ M → (∀ σ, v (f σ) ≤ M) → v (∑ σ, f σ) ≤ c * M) (t : T) :
    ∃ b, v (q * X t) ≤ c * v (a b) := by
  have : Nonempty T := ⟨t⟩
  have c0 : 0 ≤ c := (v.nonneg _).trans h₂
  obtain ⟨t₀, hm⟩ := Finite.exists_max fun t => v (X t)
  obtain ⟨b₀, ha⟩ := Finite.exists_max fun b => v (a b)
  refine ⟨b₀, ?_⟩
  have k := h₃ (fun b => w t₀ b * (X (s t₀ b) * a b ^ 3)) (v (X t₀) * v (a b₀) ^ 3) (by positivity)
    fun b => by
      rw [map_mul, hw, one_mul, map_mul, map_pow]
      exact mul_le_mul (hm _) (pow_le_pow_left₀ (v.nonneg _) (ha b) 3) (by positivity) (v.nonneg _)
  rw [← h, map_mul, map_pow] at k
  rw [map_mul]
  refine (mul_le_mul_of_nonneg_left (hm t) (v.nonneg _)).trans ?_
  rcases (v.nonneg (X t₀)).eq_or_lt with z | m1
  · rw [← z, mul_zero]
    positivity
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (le_of_mul_le_mul_right ?_ m1)
  calc _ = v q ^ 2 * (v q * v (X t₀) ^ 4) := by ring
    _ ≤ c ^ 2 * (c * (v (X t₀) * v (a b₀) ^ 3)) :=
      mul_le_mul (pow_le_pow_left₀ (v.nonneg _) h₂ 2) k (by positivity) (by positivity)
    _ = _ := by ring

theorem cardBound_297 {K T : Type} [Field K] [Fintype T] {X : T → K} {a : toLexInProof n 2 → K}
    {s : T → toLexInProof n 2 → T} {w : T → toLexInProof n 2 → K}
    (h : ∀ t, 2 ^ Fintype.card n * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) (t : T) :
    (∃ b, v (2 ^ Fintype.card n * X t) ≤ 8 ^ Fintype.card n * v (a b)) ∧
      (IsNonarchimedean v → ∃ b, v (2 ^ Fintype.card n * X t) ≤ v (a b)) := by
  refine ⟨mulBoundInProof_442 h v hw ?_ (fun f M M0 b => ?_) t, fun u => ?_⟩
  · rw [map_pow]
    refine pow_le_pow_left₀ (v.nonneg _) ?_ _
    have := v.add_le 1 1
    rw [one_add_one_eq_two, map_one] at this
    linarith
  · refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun t _ => b t).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ M0
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · simpa only [one_mul] using mulBoundInProof_442 (c := 1) h v hw (by
      rw [map_pow]
      refine pow_le_one₀ (v.nonneg _) ?_
      have := u 1 1
      rwa [one_add_one_eq_two, map_one, max_self] at this) (fun f M M0 b =>
        u.apply_sum_univ_le.trans (by rw [one_mul]; exact Real.iSup_le b M0)) t

theorem nNeSubmodule (a : ZmultiplesCarrier n) : ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ submoduleInProof_19 n := by
  obtain ⟨N, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim a.1 a.2)
  have inlInr_2 : (N : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero N
  choose z e using e
  have : (N : ℤ) • a ∈ submoduleInProof_19 n := AddSubAssocZsmulOneTheory.isIntegralIff_2.2 ⟨(fun i => z (.inl i), fun i => z (.inr i)),
    Prod.ext (funext fun i => (e (.inl i)).symm) (funext fun i => (e (.inr i)).symm)⟩
  refine ⟨(N : ℤ).natAbs, Int.natAbs_ne_zero.2 inlInr_2, ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq (N : ℤ) with q | q
  · rwa [← q]
  · rwa [← neg_mem_iff, ← neg_zsmul, ← q]

theorem ratFuncSubmodule.le (h : ratFuncSubmodule E θ) (v : AbsoluteValue k ℝ) (a : ZmultiplesCarrier n) :
    (∃ b : toLexInProof n 2, v (2 ^ Fintype.card n * θ a) ≤ 8 ^ Fintype.card n * v (θ (natDegreeEqEval b))) ∧
      (IsNonarchimedean v → ∃ b : toLexInProof n 2, v (2 ^ Fintype.card n * θ a) ≤ v (θ (natDegreeEqEval b))) := by
  obtain ⟨N, z, l⟩ := nNeSubmodule a
  have z' : 2 * N ≠ 0 := mul_ne_zero two_ne_zero z
  obtain ⟨s, w, e⟩ := cardEqSum_16 h z' (dvd_mul_right 2 N)
  obtain ⟨c, t, u⟩ := mulIdentity_1325 h.matrixInProof_21 z' (NatCastPosMemZmultiplesIffTheory.up (dvd_mul_left N 2) l)
  have := cardBound_297 (X := fun t => θ (natDegreeEqEval t)) (a := fun b => θ (natDegreeEqEval b)) e v
    (fun t b => oneIdentity_370 v (mNePow_3 h.matrixInProof_21 _)) c
  rwa [u, mul_left_comm, map_mul, oneIdentity_370 v (mNePow_3 h.matrixInProof_21 _), one_mul]

theorem submoduleNeZero_5 (h : ratFuncSubmodule E θ) (t : (2 : k) ≠ 0) (c : Fin 4 → ZmultiplesCarrier n) (z : ∀ i, θ (c i) ≠ 0) (i : Fin 4) :
    ∃ b, 2 • b ∈ submoduleInProof_19 n ∧ θ (c i - (2 : ℚ)⁻¹ • ∑ j, c j + b) ≠ 0 := by
  have := h.prodLeSum fun i => c i - (2 : ℚ)⁻¹ • ∑ j, c j
  have e : ∀ i, c i - (2 : ℚ)⁻¹ • ∑ j, c j - (2 : ℚ)⁻¹ • ∑ l, (c l - (2 : ℚ)⁻¹ • ∑ j, c j) = c i :=
    fun i => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      module
  simp only [e] at this
  have o := mul_ne_zero (pow_ne_zero (Fintype.card n) t) (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => z i)
  rw [this] at o
  obtain ⟨b, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero o
  exact ⟨natDegreeEqEval b, AddSubAssocZsmulOneTheory.castNeZeroFieldSimpMem two_ne_zero b,
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul o) i (Finset.mem_univ i)⟩

theorem ratFuncSubmodule.aevalIdentity_2 (h : ratFuncSubmodule E θ) (t : (2 : k) ≠ 0) (d : 8 ∣ r) (z : r ≠ 0)
    (s : polynomialInProof_3 fun b : toLexInProof n r => θ (natDegreeEqEval b) ≠ 0) : submoduleAddSubmonoid θ := by
  let P : ZmultiplesCarrier n → Prop := fun a => ∃ b, 2 • b ∈ submoduleInProof_19 n ∧ θ (a + b) ≠ 0
  have p0 : ∀ {a}, θ a ≠ 0 → P a := fun o => ⟨0, by simp, by rwa [add_zero]⟩
  have constantCoeffEqAdd : ∀ {c e}, P c → P e → P (e - c) := by
    rintro c e ⟨x, x1, x2Impl⟩ ⟨y, y1Impl, y2⟩
    obtain ⟨b, b1Impl, b2Impl⟩ := submoduleNeZero_5 h t ![c + x, c + x, e + y, -(e + y)] (fun i => by
      fin_cases i
      exacts [x2Impl, x2Impl, y2, (h.matrixInProof_21.even _).trans_ne y2]) 2
    refine ⟨y - x + b, ?_, ?_⟩
    · rw [smul_add, smul_sub]
      exact add_mem (sub_mem y1Impl x1) b1Impl
    · convert b2Impl using 2
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      module
  have s' : ∀ a, 8 • a ∈ submoduleInProof_19 n → ∃ b, 4 • b ∈ submoduleInProof_19 n ∧ θ (a + b) ≠ 0 := fun a l => by
    obtain ⟨c, e⟩ := NatCastPosMemZmultiplesIffTheory.subMembership_4 z (NatCastPosMemZmultiplesIffTheory.up d l)
    obtain ⟨c', c1, c2⟩ := s c
    refine ⟨natDegreeEqEval c' - a, ?_, by rwa [add_sub_cancel]⟩
    convert sub_mem c1 (nsmul_mem e 4) using 1
    module
  obtain ⟨f, f1, f2⟩ : P 0 := by
    obtain ⟨b, -, o⟩ := s' 0 (by simp)
    exact sub_self (0 + b) ▸ constantCoeffEqAdd (p0 o) (p0 o)
  rw [zero_add] at f2
  have p2 : ∀ {b}, 2 • b ∈ submoduleInProof_19 n → P b := fun {b} l =>
    ⟨f - b, smul_sub 2 f b ▸ sub_mem f1 l, by rwa [add_sub_cancel]⟩
  have primrecGtPair : ∀ {b}, 4 • b ∈ submoduleInProof_19 n → P b := fun {b} l => by
    obtain ⟨x, x1, x2Impl⟩ := s' ((2 : ℚ)⁻¹ • b) (by convert l using 1; module)
    convert constantCoeffEqAdd (constantCoeffEqAdd (p0 x2Impl) (p2 (b := 2 • x) (by convert x1 using 1; module))) (p0 x2Impl) using 1
    module
  have hf : ∀ {a}, P (2 • a) → P a := by
    rintro a ⟨x, x1, x2Impl⟩
    have := submoduleNeZero_5 h t ![2 • a + x, f, -f, f] (fun i => by
      fin_cases i
      exacts [x2Impl, f2, (h.matrixInProof_21.even _).trans_ne f2, f2]) 0
    convert constantCoeffEqAdd (primrecGtPair (b := (2 : ℚ)⁻¹ • (x - f)) (by convert sub_mem x1 f1 using 1; module)) this using 1
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    module
  rintro a ⟨j, l⟩
  induction j generalizing a with
  | zero => exact p2 (nsmul_mem (by simpa using l) 2)
  | succ j ih => exact hf (ih _ (by rwa [← mul_smul, ← pow_succ]))

end ThetaConstants.K

end
