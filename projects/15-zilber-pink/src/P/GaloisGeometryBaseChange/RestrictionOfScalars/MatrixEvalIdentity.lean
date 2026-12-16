module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.NumberFieldIsGaloisCondition
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.IsUnitMatrixLe
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.MulEqNorm

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace TopAddEMapTheory
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem matrixNeZero_50 (ω : Module.Basis D ℤ (𝓞 L)) (a : 𝓞 L) (ha : a ≠ 0) :
    (intMatrixCast ℚ (idealMemAdjoin ω (a • (1 : Matrix κ κ (𝓞 L))))).det ≠ 0 := by
  have hinj : Function.Injective (idealMemAdjoin ω (a • (1 : Matrix κ κ (𝓞 L)))).mulVec := by
    refine injectiveMulVec ω ?_
    intro x y h
    have e : ∀ z : κ → 𝓞 L, (a • (1 : Matrix κ κ (𝓞 L))).mulVec z = a • z := fun z => by
      rw [Matrix.smul_one_eq_diagonal]
      funext i
      simp [Matrix.mulVec_diagonal]
    have h' : a • x = a • y := by rw [← e, ← e]; exact h
    exact smul_right_injective _ ha h'
  have hdetImpl : (idealMemAdjoin ω (a • (1 : Matrix κ κ (𝓞 L)))).det ≠ 0 := by
    intro h0
    obtain ⟨v, hvImpl, hv0Impl⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hvImpl (hinj (by rw [hv0Impl, Matrix.mulVec_zero]))
  have hc : (intMatrixCast ℚ (idealMemAdjoin ω (a • (1 : Matrix κ κ (𝓞 L))))).det =
      ((idealMemAdjoin ω (a • (1 : Matrix κ κ (𝓞 L)))).det : ℚ) :=
    (RingHom.map_det (Int.castRingHom ℚ) _).symm
  rw [hc]
  exact_mod_cast hdetImpl

omit [NumberField L] [Fintype κ] in
theorem toFEqAlgebraMap (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (algebraMap (𝓞 L) L a) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [toF]
  · simp [toF, h]

end TopAddEMapTheory

namespace NumberFieldBasisFinrankActData
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : ArithmeticGaussianGeometry} (evalIdentity_4 : NumberFieldBasisFinrankActData L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]

def matrixEvalIdentity_2 (ℓ : Nat.Primes) (a : 𝓞 L) (S : evalIdentity_4.W.M.Sub κ) : ℝ≥0∞ :=
  A.localImageDefectENNReal ℓ (idealMemAdjoin ω (a • (1 : Matrix κ κ (𝓞 L)))) (evalIdentity_4.e κ S)

theorem matrixEqS_5 (c : L) (hc : c ≠ 0) (S : evalIdentity_4.W.M.Sub κ) : S.map (c • (1 : Matrix κ κ L)) = S := by
  apply SubmoduleSystem.Sub.ext
  intro x
  simp only [SubmoduleSystem.Sub.specIffTop, arithmeticActionIdentity_22, arithmeticActionEqLinearMap, LinearMap.smul_apply, LinearMap.id_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact S.1.smul_mem c hy
  · intro hx
    exact ⟨c⁻¹ • x, S.1.smul_mem _ hx, by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]⟩

theorem evalDistinctEqEvalIdentity (hb : ∀ j, b j = (ω j : L)) (a : 𝓞 L) (ha : a ≠ 0) (S : evalIdentity_4.W.M.Sub κ) :
    ArithmeticGaussianGeometry.rationalImage (idealMemAdjoin ω (a • (1 : Matrix κ κ (𝓞 L)))) (evalIdentity_4.e κ S) = evalIdentity_4.e κ S := by
  have hc : intMatrixCast ℚ (idealMemAdjoin ω (a • (1 : Matrix κ κ (𝓞 L)))) = idealMemAdjoin b (toF (a • (1 : Matrix κ κ (𝓞 L)))) :=
    (toFCast ω b hb _).symm
  have ha' : algebraMap (𝓞 L) L a ≠ 0 := by simpa using ha
  show SubmoduleSystem.Sub.map _ (evalIdentity_4.e κ S) = _
  rw [hc, ← evalIdentity_4.e_map, TopAddEMapTheory.toFEqAlgebraMap, evalIdentity_4.matrixEqS_5 _ ha']

theorem matrixEqBot_5 (a : 𝓞 L) (ha : a ≠ 0) (S : evalIdentity_4.W.M.Sub κ) :
    ArithmeticGaussianGeometry.restrictedKernel (idealMemAdjoin ω (a • (1 : Matrix κ κ (𝓞 L)))) (evalIdentity_4.e κ S) = ⊥ := by
  have hu : IsUnit (intMatrixCast ℚ (idealMemAdjoin ω (a • (1 : Matrix κ κ (𝓞 L))))).det :=
    isUnit_iff_ne_zero.mpr (TopAddEMapTheory.matrixNeZero_50 ω a ha)
  show evalIdentity_4.e κ S ⊓ SubmoduleSystem.Sub.comap _ ⊥ = ⊥
  rw [← SubmoduleSystem.Sub.comapSubmoduleIdentity (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu), SubmoduleSystem.Sub.subEqBot_2,
    inf_bot_eq]

theorem evalIdentityIdentity_22 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a a' : 𝓞 L) (ha : a ≠ 0)
    (ha' : a' ≠ 0) (S : evalIdentity_4.W.M.Sub κ) :
    evalIdentity_4.matrixEvalIdentity_2 ω ℓ (a * a') S = evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S + evalIdentity_4.matrixEvalIdentity_2 ω ℓ a' S := by
  have hm : (a * a') • (1 : Matrix κ κ (𝓞 L)) = (a • (1 : Matrix κ κ (𝓞 L))) * (a' • 1) := by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul]
  have key := ArithmeticGaussianGeometry.relEqEvalDistinct ℓ (idealMemAdjoin ω (a • (1 : Matrix κ κ (𝓞 L)))) (idealMemAdjoin ω (a' • (1 : Matrix κ κ (𝓞 L))))
    (evalIdentity_4.e κ S)
  rw [← polynomialIdentity_5, ← hm, evalIdentity_4.evalDistinctEqEvalIdentity ω hb a' ha' S, evalIdentity_4.matrixEqBot_5 ω a ha S,
    evalIdentity_4.matrixEqBot_5 ω (a * a') (mul_ne_zero ha ha') S] at key
  unfold matrixEvalIdentity_2
  simpa [ArithmeticGaussianGeometry.subEqBot, MeasuredSubmoduleSystem.relEqZero_2] using key

theorem evalIdentityEqENNReal (ℓ : Nat.Primes) (q : ℤ) (hq : q ≠ 0) (S : evalIdentity_4.W.M.Sub κ) :
    evalIdentity_4.matrixEvalIdentity_2 ω ℓ (q : 𝓞 L) S =
      ENNReal.ofReal (padicValInt ℓ q * (Fintype.card D * FiniteMassSubmoduleSystem.rank S)) := by
  have hr : idealMemAdjoin ω ((q : 𝓞 L) • (1 : Matrix κ κ (𝓞 L))) = q • (1 : Matrix (κ × D) (κ × D) ℤ) := by
    ext ⟨k, d⟩ ⟨i, c⟩
    by_cases hki : k = i
    · subst hki
      by_cases hdc : d = c
      · subst hdc
        simp [idealMemAdjoin, ← zsmul_eq_mul]
      · simp [idealMemAdjoin, ← zsmul_eq_mul, Finsupp.single_apply, Ne.symm hdc, hdc]
    · simp [idealMemAdjoin, Matrix.one_apply, hki]
  have h1 : ArithmeticGaussianGeometry.rationalImage (1 : Matrix (κ × D) (κ × D) ℤ) (evalIdentity_4.e κ S) = evalIdentity_4.e κ S := by
    show SubmoduleSystem.Sub.map (intMatrixCast ℚ 1) _ = _
    rw [intMatrixCast, Matrix.map_one _ Int.cast_zero Int.cast_one, SubmoduleSystem.Sub.matrixEqS]
  unfold matrixEvalIdentity_2
  rw [hr, ArithmeticGaussianGeometry.localImageDefectENNReal_zsmul ℓ hq, ArithmeticGaussianGeometry.localImageDefectENNReal_eq_zero_of_leftInverse ℓ (s := 1) (Matrix.one_mul 1), h1, evalIdentity_4.hCardIdentity, zero_add]

theorem mulEqNorm (a : 𝓞 L) (ha : a ≠ 0) : ∃ a' : 𝓞 L, a * a' = (Algebra.norm ℤ a : 𝓞 L) :=
  DvdAlgebraMapIntNormSelfIntNormEqTheory.mulEqNorm a

theorem valueNeZero_202 {a a' : 𝓞 L} (ha : a ≠ 0) (h : a * a' = (Algebra.norm ℤ a : 𝓞 L)) : a' ≠ 0 := by
  rintro rfl
  rw [mul_zero] at h
  exact ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) (by exact_mod_cast h.symm)

theorem evalIdentityNeTop (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S : evalIdentity_4.W.M.Sub κ) : evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S ≠ ⊤ := by
  obtain ⟨a', ha'⟩ := mulEqNorm a ha
  have e := evalIdentity_4.evalIdentityIdentity_22 ω hb ℓ a a' ha (valueNeZero_202 ha ha') S
  rw [ha', evalIdentity_4.evalIdentityEqENNReal ω ℓ _ ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha) S] at e
  intro htop
  rw [htop, top_add] at e
  exact ENNReal.ofReal_ne_top e

theorem evalIdentityBound_2 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : evalIdentity_4.W.M.Sub κ} (h : S ≤ S') : evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S ≤ evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S' :=
  InfIdemInfAssocTheory.isUnitMatrixLe ℓ (TopAddEMapTheory.matrixNeZero_50 ω a ha)
    (OrderHomClass.mono (evalIdentity_4.e κ) h) (evalIdentity_4.evalDistinctEqEvalIdentity ω hb a ha S) (evalIdentity_4.evalDistinctEqEvalIdentity ω hb a ha S')

theorem valueNonneg_274 (S : evalIdentity_4.W.M.Sub κ) : 0 ≤ FiniteMassSubmoduleSystem.rank S := by
  simpa [FiniteMassSubmoduleSystem.rank_bot] using FiniteMassSubmoduleSystem.strictMono_rank.monotone (bot_le : (⊥ : evalIdentity_4.W.M.Sub κ) ≤ S)

theorem evalIdentityBound_3 (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : evalIdentity_4.W.M.Sub κ} (h : S ≤ S') :
    evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S' ≤ evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S +
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (FiniteMassSubmoduleSystem.rank S' - FiniteMassSubmoduleSystem.rank S)) := by
  obtain ⟨a', ha'⟩ := mulEqNorm a ha
  have hSubtypeDistinct := valueNeZero_202 ha ha'
  have hN := (Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 L)).mpr ha
  have e1 := evalIdentity_4.evalIdentityIdentity_22 ω hb ℓ a a' ha hSubtypeDistinct S
  have e2 := evalIdentity_4.evalIdentityIdentity_22 ω hb ℓ a a' ha hSubtypeDistinct S'
  rw [ha', evalIdentity_4.evalIdentityEqENNReal ω ℓ _ hN] at e1 e2
  have hm := ENNReal.toReal_mono (evalIdentity_4.evalIdentityNeTop ω hb ℓ a' hSubtypeDistinct S')
    (evalIdentity_4.evalIdentityBound_2 ω hb ℓ a' hSubtypeDistinct h)
  have hl := FiniteMassSubmoduleSystem.strictMono_rank.monotone h
  have hvImpl : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have h0 := evalIdentity_4.valueNonneg_274 S
  have h0Impl := evalIdentity_4.valueNonneg_274 S'
  have r1 := congrArg ENNReal.toReal e1
  have r2 := congrArg ENNReal.toReal e2
  rw [ENNReal.toReal_ofReal (mul_nonneg hvImpl (mul_nonneg hd h0)),
    ENNReal.toReal_add (evalIdentity_4.evalIdentityNeTop ω hb ℓ a ha S) (evalIdentity_4.evalIdentityNeTop ω hb ℓ a' hSubtypeDistinct S)] at r1
  rw [ENNReal.toReal_ofReal (mul_nonneg hvImpl (mul_nonneg hd h0Impl)),
    ENNReal.toReal_add (evalIdentity_4.evalIdentityNeTop ω hb ℓ a ha S') (evalIdentity_4.evalIdentityNeTop ω hb ℓ a' hSubtypeDistinct S')] at r2
  rw [← ENNReal.ofReal_toReal (evalIdentity_4.evalIdentityNeTop ω hb ℓ a ha S'),
    ← ENNReal.ofReal_toReal (evalIdentity_4.evalIdentityNeTop ω hb ℓ a ha S),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (mul_nonneg hvImpl hd) (sub_nonneg.mpr hl))]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

theorem evalIdentityBound (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    {S S' : evalIdentity_4.W.M.Sub κ} (h : S ≤ S') :
    (evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S).toReal ≤ (evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S').toReal ∧
      (evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S').toReal ≤ (evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S).toReal +
        padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * (FiniteMassSubmoduleSystem.rank S' - FiniteMassSubmoduleSystem.rank S) := by
  have hvImpl : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have hl := FiniteMassSubmoduleSystem.strictMono_rank.monotone h
  refine ⟨ENNReal.toReal_mono (evalIdentity_4.evalIdentityNeTop ω hb ℓ a ha S') (evalIdentity_4.evalIdentityBound_2 ω hb ℓ a ha h), ?_⟩
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨evalIdentity_4.evalIdentityNeTop ω hb ℓ a ha S,
    ENNReal.ofReal_ne_top⟩) (evalIdentity_4.evalIdentityBound_3 ω hb ℓ a ha h)
  rwa [ENNReal.toReal_add (evalIdentity_4.evalIdentityNeTop ω hb ℓ a ha S) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hvImpl hd) (sub_nonneg.mpr hl))] at this

theorem evalIdentityToReal (hb : ∀ j, b j = (ω j : L)) (ℓ : Nat.Primes) (a : 𝓞 L) (ha : a ≠ 0)
    (S S' : evalIdentity_4.W.M.Sub κ) :
    |(evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S).toReal - (evalIdentity_4.matrixEvalIdentity_2 ω ℓ a S').toReal| ≤
      padicValInt ℓ (Algebra.norm ℤ a) * Fintype.card D * RealValuedLattice.rankDistance S S' := by
  obtain ⟨h1, h2⟩ := evalIdentity_4.evalIdentityBound ω hb ℓ a ha (inf_le_left : S ⊓ S' ≤ S)
  obtain ⟨h3, h4⟩ := evalIdentity_4.evalIdentityBound ω hb ℓ a ha (inf_le_right : S ⊓ S' ≤ S')
  have hmodImpl := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf S S'
  have hd1Impl : RealValuedLattice.rankDistance S S' = FiniteMassSubmoduleSystem.rank (S ⊔ S') - FiniteMassSubmoduleSystem.rank (S ⊓ S') := by
    simp [RealValuedLattice.rankDistance, FiniteMassSubmoduleSystem.subCardEq]
  have hvImpl : (0 : ℝ) ≤ padicValInt ℓ (Algebra.norm ℤ a) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
  have hl1Impl := FiniteMassSubmoduleSystem.strictMono_rank.monotone (inf_le_left : S ⊓ S' ≤ S)
  have hl2Impl := FiniteMassSubmoduleSystem.strictMono_rank.monotone (inf_le_right : S ⊓ S' ≤ S')
  have hValuationPolynomial := mul_nonneg hvImpl hd
  rw [hd1Impl, abs_sub_le_iff]
  constructor <;> nlinarith [mul_nonneg hValuationPolynomial (sub_nonneg.mpr hl1Impl), mul_nonneg hValuationPolynomial (sub_nonneg.mpr hl2Impl)]

end NumberFieldBasisFinrankActData

end ZeroFreeHalfPlane.Field
