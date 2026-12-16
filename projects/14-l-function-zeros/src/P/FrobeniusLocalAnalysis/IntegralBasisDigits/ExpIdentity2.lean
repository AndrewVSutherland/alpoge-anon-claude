module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.GaloisPrimeEstimates.ResidueVariableParts.SubmoduleZMod
public import P.GaloisPrimeEstimates.ResidueCoordinates.AlgebraMap

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.IsGaloisNonemptyOfSumNeZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory
open ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory.SubOneLtFloorTEqTheory ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zModGtSubmodule_4 {w : QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} (hAddLeFoldl : w.RpowNonnegCondition c sc g) (hc₂ : 2 ≤ c)
    {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)] {X : ∀ z, MixedSampleSpace → expIdentity w.D (q z)}
    (hX : IsUniformLocal fun o z => X z o) {x y : ι} (hxy : x ≠ y)
    (heightLeFinrank : ∀ z, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q z) :
    ∀ P ∈ sc.ω.S, ∃ E : (TopGoodCutEqnData x y ⊕ Unit) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.ScCondition P sc.n (sc.τ / 4) E (fun γ => w.submoduleInProof_5 1 (submoduleExpIdentity_18 X x y γ)) := by
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hAddLeFoldl.1.2.2.2.1
  have hY : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
    exact (Nat.cast_nonneg _).trans (sc.existsComputableEffectiveCase P hP).2
  have hAlgOfSizeIdentity_6 : ∀ i, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ rowIdealSpan q x y i := by
    rintro (γ | ⟨⟩)
    · exact heightLeFinrank γ.1
    · exact heightLeFinrank y
  have hU := submoduleIndepSubmoduleZModGt hX hxy
  intro P hP
  have hPs : P ∈ w.submoduleAddSubmonoid := hAddLeFoldl.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  set B : ℝ := g.β * sc.T with hBdefImpl
  have hB : 100 ≤ B := by nlinarith
  set M : ℕ := ⌊B ^ 2⌋₊ with hMdefImpl
  have hM1 : B ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
  have hM2 : (M : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
  have hMPos : (0 : ℝ) < M := by nlinarith
  have hHNames : 0 < M := by exact_mod_cast hMPos
  have hPY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hSumMemRange : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.2.pos) _
  obtain ⟨E, hE⟩ := w.zModGt_4 hPs sc.n (q := rowIdealSpan q x y) ((P : ℕ) ^ sc.n * M)
    (Nat.le_mul_of_pos_right _ hHNames)
    (fun i => by
      have h₁ := hAlgOfSizeIdentity_6 i
      have h₂ : ((P : ℕ) : ℝ) ^ sc.n * M ≤ sc.Y ^ sc.n * B ^ c :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hPY _)
          (hM2.trans (pow_le_pow_right₀ (by linarith) hc₂)) hMPos.le (pow_nonneg hY _)
      exact_mod_cast h₂.trans h₁)
    (submoduleExpIdentity_18 X x y) hU
  refine ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans ?_⟩
  have hτ : g.β⁻¹ ≤ sc.τ := hAddLeFoldl.1.1.2
  push_cast
  rw [mul_comm (Fintype.card w.D : ℝ), mul_div_mul_left _ _ hSumMemRange.ne',
    div_le_div_iff₀ hMPos (by norm_num)]
  have filterInProof_54 : 0 < g.β := by linarith
  have hd : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h₁ : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have hc := (ModelCondition.algebraMapInProof_12 w.algebraMapInProof_5 1).card_le
    have hclImpl : w.algebraMapInProof ≤ sc.T := by
      have h10Impl := hAddLeFoldl.2.2.2
      have hc1 := (ModelCondition.algebraMapInProof_12 w.algebraMapInProof_5 1).one_le
      nlinarith [le_self_pow₀ hc1 (show (10 : ℕ) ≠ 0 by norm_num)]
    linarith
  have hkeyImpl : (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := by
    have : g.β⁻¹ * (B ^ 2 / 2) = g.β * sc.T ^ 2 / 2 := by
      rw [hBdefImpl]; field_simp
    rw [this]
    nlinarith
  calc (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := hkeyImpl
    _ ≤ sc.τ * M := mul_le_mul hτ (by nlinarith) (by positivity) (by linarith [inv_pos.mpr filterInProof_54])

def expIdentity_140 (w : QuantitativeImpl.PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (c : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity w.D (q z)) (x y : ι) (hxy : x ≠ y) (a : ι → MeasurableBddAboveCarrier L)
    (τ : L ≃ₐ[ℚ] L) (matrixInProof_19 : ℝ) (hAddLeFoldl : w.RpowNonnegCondition c sc g) (hc₂ : 2 ≤ c)
    (hcard : (Fintype.card w.D : ℝ) * Fintype.card ι ≤ sc.T) (hdiscInProof_2 : ∀ z, MeasurableBddAboveCarrier.subringInProof_3 g sc.n (a z))
    (isCoprimeAlgebraMap_2 : g.β ≤ matrixInProof_19) (hMatrixLePow_2 : matrixInProof_19 ≤ g.β * sc.T ^ 2)
    (hint : ∀ k μ, a y τ k μ ≤ a x τ k μ ∧ a x τ (k + 1) μ ≤ a y τ k μ)
    (hMatrixBound : ∀ k μ, (a x τ k μ : ℝ) - a y τ k μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ matrixInProof_19 * ((a x τ k μ : ℝ) - a y τ k μ) ∧ matrixInProof_19 * ((a x τ k μ : ℝ) - a y τ k μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ') (hX : IsUniformLocal fun o z => X z o)
    (cardInProof_138 : (Fintype.card (ExpIdentityAlgebraicNumbersCarrier w q x y) : ℝ) ≤ Real.exp sc.T)
    (cardExpIdentity : (Fintype.card (expIdentity w.D (q y)) : ℝ) ≤ Real.exp sc.T)
    (heightLeFinrank : ∀ z, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q z ∧ (Fintype.card w.D : ℝ) * Real.log (q z) ≤ sc.T)
    (hN : (q y : ℝ) * sc.T ^ c ≤ q x) :
    NeZeroAlgebraicNumbersNoneData w sc g c (TopGoodCutEqnData x y) Unit (ExpIdentityAlgebraicNumbersCarrier w q x y) (expIdentity w.D (q y)) (q x) (rowIdealSpan q x y) where
  j := ()
  τ := τ
  card := by rw [Fintype.card_congr (matrixInProof_57 x y hxy)]; exact hcard
  a := fun i => a (matrixInProof_57 x y hxy i.1) i.2
  of_applyInProof := fun i => (hdiscInProof_2 _ i.2).1
  lamCondition := fun i => (hdiscInProof_2 _ i.2).2.1
  le_one := fun i => (hdiscInProof_2 _ i.2).2.2
  matrixInProof_19 := matrixInProof_19
  hMatrixBound_3 := isCoprimeAlgebraMap_2
  hMatrixLePow := hMatrixLePow_2
  int := hint
  completionIdentity := hMatrixBound
  eq := heq
  X := X x
  T₀ := fun o γ => X γ.1 o
  T₁ := X y
  hCardLeExp := cardInProof_138
  hCardLeExp_2 := cardExpIdentity
  valuationIdentity_2 := zModGt_3 hX hxy
  U := submoduleExpIdentity_18 X x y
  noneInProof := fun i => submoduleIndepEquiv (submoduleIndepSubmoduleZModGt hX hxy) i
  inlInProof_10 := fun γ _ _ h => congrFun h γ
  inrInProof_3 := fun _ _ _ h => h
  hPowLeAlgebraicNumbers := by
    rintro (γ | ⟨⟩)
    · exact heightLeFinrank γ.1
    · exact heightLeFinrank y
  submoduleZMod_29 := zModGtSubmodule_4 hAddLeFoldl hc₂ hX hxy fun z => (heightLeFinrank z).1
  hAlgebraicNumbersLeCard := ⟨hN, (heightLeFinrank x).2⟩

theorem powBoundInProof_809 {d algebraMapInProof T β τ Q Υ MvPolynomialCardCondition_2 : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hτ : β⁻¹ ≤ τ) (hd : d ≤ T)
    (hd0Impl : 0 ≤ d) (hAlgebraMapLeT : algebraMapInProof ≤ T) (hOneLeC_2 : 1 ≤ algebraMapInProof) (hQ : 1 ≤ Q) (hNatDegreeLeN_3 : MvPolynomialCardCondition_2 ≤ algebraMapInProof ^ 3 * T ^ 62 * Q + 1)
    (hOneBound_29 : (β * T) ^ 80 ≤ Υ ^ 2) : d * MvPolynomialCardCondition_2 / (Q * Υ ^ 2) ≤ τ / 4 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have filterInProof_54 : 0 < β := by linarith
  have hPowEqLtOfLtOfLe_7 : 0 < Υ ^ 2 := lt_of_lt_of_le (by positivity) hOneBound_29
  rw [div_le_iff₀ (by positivity)]
  have hc3 : algebraMapInProof ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) hAlgebraMapLeT 3
  have hPowEqOneLeMulOfOneLeOfOneLe : 1 ≤ T ^ 65 * Q := by nlinarith [one_le_pow₀ (n := 65) coefficientNormInProof]
  have hB1 : algebraMapInProof ^ 3 * T ^ 62 * Q + 1 ≤ 2 * T ^ 65 * Q := by
    have : algebraMapInProof ^ 3 * T ^ 62 * Q ≤ T ^ 3 * T ^ 62 * Q := by gcongr
    nlinarith
  have h1 : d * MvPolynomialCardCondition_2 ≤ 2 * T ^ 66 * Q := by
    calc d * MvPolynomialCardCondition_2 ≤ d * (2 * T ^ 65 * Q) := mul_le_mul_of_nonneg_left (hNatDegreeLeN_3.trans hB1) hd0Impl
      _ ≤ T * (2 * T ^ 65 * Q) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = 2 * T ^ 66 * Q := by ring
  have depCondition_6 : 8 ≤ T ^ 14 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ coefficientNormInProof (by norm_num)))
  have hPowEqLeSelfPow_57 : β ≤ β ^ 80 := le_self_pow₀ hβ (by norm_num)
  have h2 : 2 * T ^ 66 * Q * (4 * β) ≤ Q * (β * T) ^ 80 := by
    have e : (β * T) ^ 80 = β ^ 80 * (T ^ 14 * T ^ 66) := by ring
    rw [e]
    have hPowPosIdentity_2 : 0 ≤ T ^ 66 := by positivity
    have : 8 * β * T ^ 66 ≤ β ^ 80 * (T ^ 14 * T ^ 66) := by
      have := mul_le_mul hPowEqLeSelfPow_57 (mul_le_mul_of_nonneg_right depCondition_6 hPowPosIdentity_2) (by positivity) (by positivity)
      linarith
    nlinarith
  calc d * MvPolynomialCardCondition_2 ≤ 2 * T ^ 66 * Q := h1
    _ = β⁻¹ / 4 * (2 * T ^ 66 * Q * (4 * β)) := by field_simp
    _ ≤ β⁻¹ / 4 * (Q * (β * T) ^ 80) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ τ / 4 * (Q * Υ ^ 2) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hOneBound_29 (by linarith)) (by positivity) (by
          have := inv_pos.mpr filterInProof_54; linarith)

theorem matrixIdentity_665 {ι : Type} [Fintype ι] [DecidableEq ι] {x y : ι} (a : ι → MeasurableBddAboveCarrier L) (hxy : x ≠ y)
    (τ : L ≃ₐ[ℚ] L) (heq : ∀ τ', τ' ≠ τ → a x τ' = a y τ') (p : Option (TopGoodCutEqnData x y ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    a (matrixInProof_57 x y hxy (@Equiv.swap _ (Classical.decEq _) (none, τ) (some (.inr ()), τ) p).1)
        (@Equiv.swap _ (Classical.decEq _) (none, τ) (some (.inr ()), τ) p).2 =
      (if matrixInProof_57 x y hxy p.1 = x then a y else if matrixInProof_57 x y hxy p.1 = y then a x else a (matrixInProof_57 x y hxy p.1))
        p.2 := by
  obtain ⟨β, τ'⟩ := p
  have n0 : matrixInProof_57 x y hxy none = x := rfl
  have ny : matrixInProof_57 x y hxy (some (.inr ())) = y := rfl
  rcases β with _ | z | ⟨⟩
  · by_cases hτ : τ' = τ
    · subst hτ
      simp [Equiv.swap_apply_def, n0, ny]
    · simp [Equiv.swap_apply_def, n0, hτ, heq τ' hτ]
  · have nz : matrixInProof_57 x y hxy (some (.inl z)) = z.1 := rfl
    simp [Equiv.swap_apply_def, nz, z.2.1, z.2.2]
  · by_cases hτ : τ' = τ
    · subst hτ
      simp [Equiv.swap_apply_def, n0, ny, hxy.symm]
    · simp [Equiv.swap_apply_def, ny, hτ, hxy.symm, (heq τ' hτ).symm]

end ArtinLSeries.IsGaloisNonemptyOfSumNeZeroTheory

end
