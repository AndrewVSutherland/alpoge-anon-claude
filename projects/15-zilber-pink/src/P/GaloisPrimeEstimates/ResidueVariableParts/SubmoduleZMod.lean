module
public import P.GaloisPrimeEstimates.ResidueVariableParts.DivisorsImageMatrixCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory.SubOneLtFloorTEqTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory
open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def submoduleExpIdentity_18 {w : PairMemDomUpperData L} {AlgebraicNumbersImpl : ν → ℕ} (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (x y : ν) :
    ∀ i : TopGoodCutEqnData x y ⊕ Unit, MixedSampleSpace → expIdentity w.D (rowIdealSpan AlgebraicNumbersImpl x y i)
  | .inl γ => X γ.1
  | .inr _ => X y

def zModElim (w : PairMemDomUpperData L) (AlgebraicNumbersImpl : ν → ℕ) (x y : ν) (hxy : x ≠ y) :
    (∀ γ, expIdentity w.D (AlgebraicNumbersImpl γ)) ≃ expIdentity w.D (AlgebraicNumbersImpl x) × ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y × expIdentity w.D (AlgebraicNumbersImpl y) where
  toFun f := (f x, fun γ => f γ.1, f y)
  invFun u γ := if h : γ = x then h ▸ u.1 else if h' : γ = y then h' ▸ u.2.2 else u.2.1 ⟨γ, h, h'⟩
  left_inv f := by
    funext γ
    by_cases h : γ = x
    · subst h; simp
    · by_cases h' : γ = y
      · subst h'; simp [h]
      · simp [h, h']
  right_inv u := by
    obtain ⟨u₁, r, lamSubmodule⟩ := u
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · funext γ; simp [γ.2.1, γ.2.2]
    · simp [hxy.symm]

def submoduleZMod_83 (w : PairMemDomUpperData L) (AlgebraicNumbersImpl : ν → ℕ) (x y : ν) :
    ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y × expIdentity w.D (AlgebraicNumbersImpl y) ≃ ∀ i : TopGoodCutEqnData x y ⊕ Unit, expIdentity w.D (rowIdealSpan AlgebraicNumbersImpl x y i) where
  toFun u := fun
    | .inl γ => u.1 γ
    | .inr _ => u.2
  invFun f := (fun γ => f (.inl γ), f (.inr ()))
  left_inv _ := rfl
  right_inv f := by
    funext i
    rcases i with γ | ⟨⟩ <;> rfl

variable {w : PairMemDomUpperData L} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]

theorem zModGt_3 {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} (hX : IsUniformLocal fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) :
    IsUniformLocal fun o => (X x o, (fun γ : TopGoodCutEqnData x y => X γ.1 o), X y o) :=
  submoduleIndep hX (zModElim w AlgebraicNumbersImpl x y hxy)

theorem submoduleIndepSubmoduleZModGt {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} (hX : IsUniformLocal fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) :
    IsUniformLocal fun o i => submoduleExpIdentity_18 X x y i o := by
  have h₁ : IsUniformLocal fun o => ((fun γ : TopGoodCutEqnData x y => X γ.1 o), X y o) :=
    submoduleHASubmodule (E := X x) (E' := fun o => ((fun γ : TopGoodCutEqnData x y => X γ.1 o), X y o)) (zModGt_3 hX hxy)
  have h₂ := submoduleIndep h₁ (submoduleZMod_83 w AlgebraicNumbersImpl x y)
  have e : (fun o i => submoduleExpIdentity_18 X x y i o) = fun o => submoduleZMod_83 w AlgebraicNumbersImpl x y ((fun γ : TopGoodCutEqnData x y => X γ.1 o), X y o) := by
    funext o i
    rcases i with γ | ⟨⟩ <;> rfl
  rw [e]
  exact h₂

theorem submoduleIndepEquiv {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ι → Type} [∀ i, Fintype (Γ i)]
    {E : ∀ i, MixedSampleSpace → Γ i} (h : IsUniformLocal fun o i => E i o) (i : ι) : IsUniformLocal (E i) :=
  submoduleSubmoduleHA (E := E i) (E' := fun o (j : {j // j ≠ i}) => E j o) (submoduleIndep h (Equiv.piSplitAt i Γ))

theorem cardLeExp_3 {q : ℕ} [NeZero q] {B : ℝ} (h : (Fintype.card w.D : ℝ) * Real.log q ≤ B) :
    (Fintype.card (expIdentity w.D q) : ℝ) ≤ Real.exp B := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos hq _), Real.log_pow]
  exact Real.exp_le_exp.mpr h

theorem powBoundInProof_947 {t : ℝ} (ht : 100 ≤ t) : t * (t ^ 4 + 2) ≤ t ^ 30 := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have h5 : t ≤ t ^ 5 := le_self_pow₀ h1 (by norm_num)
  have h6Impl : t ^ 6 ≤ t ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith [show t ^ 6 = t * t ^ 5 by ring]

variable {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c₂ cF : ℕ} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem oneLeCard_4 (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) :
    1 ≤ g.β ∧ 100 ≤ realInProof ∧ realInProof ≤ sc.T ∧ (Fintype.card w.D : ℝ) ≤ realInProof ∧ 0 ≤ sc.Y := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans K.logBound.1.2.2.2.1
  have isOpenInProof_32 := K.hRealBound
  have hTT : realInProof ≤ sc.T := by
    rw [K.T_eq]; exact le_self_pow₀ (by linarith) (by norm_num)
  have h2 : (2 : ℝ) ≤ (quantitativeInProof p : ℝ) := by exact_mod_cast (p.1.P).2.two_le
  have hd : (Fintype.card w.D : ℝ) ≤ realInProof := by
    have h₁ : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have h₂ : (2 : ℝ) ^ Fintype.card w.D ≤ (quantitativeInProof p : ℝ) ^ Fintype.card w.D := pow_le_pow_left₀ (by norm_num) h2 _
    linarith [K.primrecSuccNonneg]
  have hY : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
    exact (Nat.cast_nonneg _).trans (sc.existsComputableEffectiveCase P hP).2
  exact ⟨hβ, isOpenInProof_32, hTT, hd, hY⟩

theorem powLeCard_5 (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) {c : ℕ} (hc : c ≤ cF) {N : ℕ} (hN : K.CardLogCondition N) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T := by
  obtain ⟨hβ, -, hTT, -, hY⟩ := oneLeCard_4 K
  obtain ⟨-, hn, hY', hT', -⟩ := K.hTEqIdentity
  obtain ⟨-, hs, hl⟩ := hN
  rw [hn, hY', hT', Real.rpow_natCast] at hs
  have hB : 1 ≤ g.β * sc.T := by nlinarith [sc.tEqLeSelfPowLe]
  refine ⟨le_trans ?_ hs, hl.trans hTT⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hc) (pow_nonneg hY _)

theorem existsDivisorsImageAlgebraicNumbers (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a) (hν : (Fintype.card ν : ℝ) ≤ realInProof ^ 4 + 2)
    {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} (hX : IsUniformLocal fun o γ => X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (AlgebraicNumbersImpl y : ℝ) * sc.T ^ c ≤ AlgebraicNumbersImpl x) (τ : L ≃ₐ[ℚ] L) {matrixInProof_19 : ℝ} (isCoprimeAlgebraMap_2 : g.β ≤ matrixInProof_19) (hMatrixLePow_2 : matrixInProof_19 ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (hMatrixBound : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ matrixInProof_19 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ matrixInProof_19 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c (TopGoodCutEqnData x y) Unit (ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y) (expIdentity w.D (AlgebraicNumbersImpl y)) (AlgebraicNumbersImpl x) (rowIdealSpan AlgebraicNumbersImpl x y),
      DivisorsImageMatrixCondition x y hxy X a τ matrixInProof_19 divisorsImage := by
  obtain ⟨hβ, isOpenInProof_32, hTT, hd, hY⟩ := oneLeCard_4 K
  have hT := sc.tEqLeSelfPowLe
  have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hnuImpl : (Fintype.card ν : ℝ) ≤ realInProof ^ 4 + 2 := hν
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (TopGoodCutEqnData x y ⊕ Unit)) ≤ sc.T := by
    rw [Fintype.card_congr (matrixInProof_57 x y hxy), K.T_eq]
    calc (Fintype.card w.D : ℝ) * Fintype.card ν ≤ realInProof * (realInProof ^ 4 + 2) :=
          mul_le_mul hd hnuImpl (Nat.cast_nonneg _) (by linarith)
      _ ≤ realInProof ^ 30 := powBoundInProof_947 isOpenInProof_32
  have hrestImpl : (Fintype.card (TopGoodCutEqnData x y) : ℝ) ≤ realInProof ^ 4 + 2 :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hnuImpl
  have cardInProof_138 : (Fintype.card (ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y) : ℝ) ≤ Real.exp sc.T := by
    rw [Fintype.card_pi]
    push_cast
    calc (∏ γ : TopGoodCutEqnData x y, (Fintype.card (expIdentity w.D (AlgebraicNumbersImpl γ.1)) : ℝ)) ≤ ∏ antidiagonalTupleInProof_6 : TopGoodCutEqnData x y, Real.exp realInProof :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun γ _ => cardLeExp_3 (hK.2 γ.1).2.2)
      _ = Real.exp (Fintype.card (TopGoodCutEqnData x y) * realInProof) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      _ ≤ Real.exp sc.T := by
          refine Real.exp_le_exp.mpr ?_
          rw [K.T_eq]
          calc (Fintype.card (TopGoodCutEqnData x y) : ℝ) * realInProof ≤ (realInProof ^ 4 + 2) * realInProof :=
                mul_le_mul_of_nonneg_right hrestImpl (by linarith)
            _ = realInProof * (realInProof ^ 4 + 2) := by ring
            _ ≤ realInProof ^ 30 := powBoundInProof_947 isOpenInProof_32
  have cardExpIdentity : (Fintype.card (expIdentity w.D (AlgebraicNumbersImpl y)) : ℝ) ≤ Real.exp sc.T :=
    (cardLeExp_3 (hK.2 y).2.2).trans (Real.exp_le_exp.mpr hTT)
  have hAlgOfSizeIdentity_6 : ∀ i, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ rowIdealSpan AlgebraicNumbersImpl x y i ∧
      (Fintype.card w.D : ℝ) * Real.log (rowIdealSpan AlgebraicNumbersImpl x y i) ≤ sc.T := by
    rintro (γ | ⟨⟩)
    · exact powLeCard_5 K hc (hK.2 γ.1)
    · exact powLeCard_5 K hc (hK.2 y)
  have hU := submoduleIndepSubmoduleZModGt hX hxy
  have submoduleZMod_29 : ∀ P ∈ sc.ω.S, ∃ E : (TopGoodCutEqnData x y ⊕ Unit) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.ScCondition P sc.n (sc.τ / 4) E (fun γ => w.submoduleInProof_5 1 (submoduleExpIdentity_18 X x y γ)) := by
    intro P hP
    have hPs : P ∈ w.submoduleAddSubmonoid := K.logBound.2.2.1.2.1 (Finset.mem_coe.mpr hP)
    set B : ℝ := g.β * sc.T with hBdefImpl
    have hB : 100 ≤ B := by nlinarith
    set M : ℕ := ⌊B ^ 2⌋₊ with hMdefImpl
    have hM1 : B ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM2 : (M : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
    have hMPos : (0 : ℝ) < M := by nlinarith
    have hHNames : 0 < M := by exact_mod_cast hMPos
    have hPY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have hSumMemRange : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.2.pos) _
    obtain ⟨E, hE⟩ := w.zModGt_4 hPs sc.n (q := rowIdealSpan AlgebraicNumbersImpl x y) ((P : ℕ) ^ sc.n * M)
      (Nat.le_mul_of_pos_right _ hHNames)
      (fun i => by
        have h₁ := (hAlgOfSizeIdentity_6 i).1
        have h₂ : ((P : ℕ) : ℝ) ^ sc.n * M ≤ sc.Y ^ sc.n * B ^ c :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hPY _)
            (hM2.trans (pow_le_pow_right₀ (by linarith) hc₂)) hMPos.le (pow_nonneg hY _)
        exact_mod_cast h₂.trans h₁)
      (submoduleExpIdentity_18 X x y) hU
    refine ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans ?_⟩
    have hτ : g.β⁻¹ ≤ sc.τ := K.logBound.1.1.2
    push_cast
    rw [mul_comm (Fintype.card w.D : ℝ), mul_div_mul_left _ _ hSumMemRange.ne',
      div_le_div_iff₀ hMPos (by norm_num)]
    have filterInProof_54 : 0 < g.β := by linarith
    have hkeyImpl : (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := by
      have : g.β⁻¹ * (B ^ 2 / 2) = g.β * sc.T ^ 2 / 2 := by
        rw [hBdefImpl]; field_simp
      rw [this]
      nlinarith
    calc (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := hkeyImpl
      _ ≤ sc.τ * M := mul_le_mul hτ (by nlinarith) (by positivity) (by linarith [inv_pos.mpr filterInProof_54])
  let divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c (TopGoodCutEqnData x y) Unit (ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y) (expIdentity w.D (AlgebraicNumbersImpl y)) (AlgebraicNumbersImpl x) (rowIdealSpan AlgebraicNumbersImpl x y) :=
    { j := ()
      τ := τ
      card := hcard
      a := fun i => a (matrixInProof_57 x y hxy i.1, i.2)
      of_applyInProof := fun _ => (hK.1 _).1
      lamCondition := fun _ => (hK.1 _).2.1
      le_one := fun _ => (hK.1 _).2.2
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
      noneInProof := fun i => submoduleIndepEquiv hU i
      inlInProof_10 := fun γ _ _ h => congrFun h γ
      inrInProof_3 := fun _ _ _ h => h
      hPowLeAlgebraicNumbers := hAlgOfSizeIdentity_6
      submoduleZMod_29 := submoduleZMod_29
      hAlgebraicNumbersLeCard := ⟨hQ, (powLeCard_5 K hc (hK.2 x)).2⟩ }
  refine ⟨divisorsImage, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory.SubOneLtFloorTEqTheory
