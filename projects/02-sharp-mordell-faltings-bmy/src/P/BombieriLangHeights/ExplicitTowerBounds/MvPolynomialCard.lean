module
public import P.BombieriLangHeights.ExplicitTowerBounds.ErrPair
public import P.BombieriLangHeights.DivisorialModels.GenHasTrdeg
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.V.SchemeSetting.MapAevalToRatAlgHomTheory AbcStatement
open Arithmetic.DivisorialModels Arithmetic.DivisorialModels.LiftSchemeSettingCondition

namespace ErrCondition_3

theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 2 y (1 : K) := by
  obtain ⟨-, -, hX, hC, -, haddImpl, -⟩ := boundedDegree_2 (Option τ) τ 1 1 (X none) (C (-1))
  refine ⟨X none + C (-1), fun h => ?_, haddImpl (hX none) (hC (-1) (by norm_num)), by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

open Classical in
def mvPolynomialCard_14 {ι K : Type} [Fintype ι] [Zero K] (w : ι → K) (i : ι) :
    MvPolynomial (Fin (Nat.card (ArithmeticSchemeSettingCarrier_2 w) + 1)) ℤ :=
  if h : w i = 0 then 0 else X (cardInProof_60 w i h)

theorem aevalIdentity_815 {ι K : Type} [Fintype ι] [Field K] (w : ι → K) (i : ι) :
    aeval (imLmEqReLm w w) (mvPolynomialCard_14 w i) = w i := by
  unfold mvPolynomialCard_14
  split_ifs with h
  · rw [map_zero, h]
  · rw [aeval_X, cardIdentity_49]

theorem boundedDegreeEqAeval_5 {ι K : Type} [Fintype ι] [Field K] (w : ι → K) {g : ℕ}
    {p : MvPolynomial ι ℤ} (hp : Bounded g p) :
    Bounded (2 * g) (aeval (mvPolynomialCard_14 w) p) ∧ aeval (imLmEqReLm w w) (aeval (mvPolynomialCard_14 w) p) = aeval w p := by
  obtain ⟨-, h0, hX, -, -, -, -, -, -, -, -, logHeightLeFinrank, -⟩ :=
    boundedDegree_2 ι (Fin (Nat.card (ArithmeticSchemeSettingCarrier_2 w) + 1)) g 1 p 0
  obtain ⟨-, h0Impl, hX', -⟩ := boundedDegree_2 (Fin (Nat.card (ArithmeticSchemeSettingCarrier_2 w) + 1)) ι 1 1 0 0
  refine ⟨?_, ?_⟩
  · have hb := logHeightLeFinrank hp (mvPolynomialCard_14 w) fun i => by
      unfold mvPolynomialCard_14
      split_ifs
      · exact h0Impl
      · exact hX' _
    rwa [mul_one, ← two_mul] at hb
  · rw [aeval_eq_bind₁, aeval_bind₁]
    exact congrArg (fun v => aeval v p) (funext (aevalIdentity_815 w))

theorem exceptionalLeErr {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (hVolumeBound : NumberFieldCharZeroCondition_2) (hbal : CompleteVarieties.IdealSheafHeights.NumberFieldCharZeroCondition_5) {A : ℕ → ℕ} {e : ℕ → ℕ → ℕ}
    {err : ℕ → ℕ → ℝ → ℝ} (hlowerEq : ExplicitHeights.PairAlgebraicIndependentCondition (fun _ P m f => ∀ i, ValuationSubringIsDivisorial P m 0 (f i)) A e err)
    {ι : Type} [Fintype ι] (w : ι → K) (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι)
    (ht : AlgebraicIndependent ℚ fun l => w (T l)) (hw : ∀ o, AlgOfSize g (fun l => w (T l)) (w o))
    (f : Fin (n + 1) → K) (hf : ∀ i, QuotOfSize g w (f i)) (hbig : BigDivisorial k m (fun l => w (T l)) f)
    (htbImpl : IsTranscendenceBasis ℚ fun l => w (T l)) (aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K))
    (hι : Fintype.card ι ≤ g + 2) (hmn : m + n ≤ g + 1) (F : Type) [Field F] [NumberField F] (w' : ι → F)
    (hspec : Specialises w w') :
    Exceptional (e ((g + 2) ^ 2) (finrank ℚ F)) (fun l => w' (T l)) ∨
      Height.logHeight (imLmEqReLm w w') / finrank ℚ F ≤
        err ((g + 2) ^ 2) (finrank ℚ F) (Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l)
  have hjtImpl : mvPolynomialInProof_210 aevalEqPolynomial t ≠ 0 := mvPolynomialNeZero_17 aevalEqPolynomial t htbImpl
  set P := rootSharpMordellConjecture_2 w hgen aevalEqPolynomial
  set f' : Fin (P.n + 1) → P.K := fun i => f i * mvPolynomialInProof_210 aevalEqPolynomial t ^ m
  set s := (g + 2) ^ 2 with hs
  have hg3 : g + 3 ≤ s := by rw [hs]; nlinarith
  have hPowEqRpowLeRpow : 2 * g + m * n ≤ s := by
    have h1 : m * n ≤ (g + 1) * (g + 1) := (Nat.mul_le_mul (by omega) (by omega) : m * n ≤ _)
    rw [hs]; nlinarith
  have hPowBound_76 : P.M ≤ Fintype.card ι := cardBound_81 w hgen aevalEqPolynomial
  have hPx : ∀ l, AlgOfSize s t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · rw [P.x_zero]
      exact algOfSize (algOfSize_5 t) (by omega)
    · exact algOfSize (hw _) (by omega)
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', hXRepEqAlgebraMap, hTInProof_2⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, imLmEqReLm w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), imLmEqReLm w w' (T' l) = w' (T l) :=
    ⟨fun l => cardInProof_60 w (T l) (htne l), fun l => cardIdentity_49 w w _ (htne l),
      fun _ _ w' l => cardIdentity_49 w w' _ (htne l)⟩
  have hPdimT : (P.x ∘ T' : Fin P.n → P.K) = t := funext hXRepEqAlgebraMap
  have hform : ∀ i, f' i / P.matrixDet (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [pairIdentity_4, show mvPolynomialInProof_210 P.aevalEqPolynomial (P.x ∘ T') = mvPolynomialInProof_210 aevalEqPolynomial t from
      congrArg (mvPolynomialInProof_210 aevalEqPolynomial) hPdimT]
    change f i * mvPolynomialInProof_210 aevalEqPolynomial t ^ m / (mvPolynomialInProof_210 aevalEqPolynomial t / ∏ l, imLmEqReLm w w (T' l)) ^ m = _
    simp only [hXRepEqAlgebraMap]
    exact powIdentity_113 hjtImpl
  have hQuotOfSizeEqBy : ∀ i, QuotOfSize s P.x (f' i / P.matrixDet (P.x ∘ T') ^ m) := by
    intro i
    rw [hform i]
    obtain ⟨a, b', ha, hb', hb0Impl, hab⟩ := hf i
    obtain ⟨ha2Impl, hae⟩ := boundedDegreeEqAeval_5 w ha
    obtain ⟨hb2, hbe⟩ := boundedDegreeEqAeval_5 w hb'
    let T'' : Fin n → Fin (Nat.card (ArithmeticSchemeSettingCarrier_2 w) + 1) := fun l => cardInProof_60 w (T l) (htne l)
    refine ⟨aeval (mvPolynomialCard_14 w) a * (∏ l, X (T'' l)) ^ m, aeval (mvPolynomialCard_14 w) b',
      boundedDegree (boundedDegree_45 ha2Impl T'' m) hPowEqRpowLeRpow, boundedDegree hb2 (by omega), ?_, ?_⟩
    · exact fun h => hb0Impl (hbe.symm.trans h)
    · have e1 : aeval (imLmEqReLm w w) (aeval (mvPolynomialCard_14 w) b') * (f i * (∏ l, t l) ^ m) =
          aeval (imLmEqReLm w w) (aeval (mvPolynomialCard_14 w) a * (∏ l, X (T'' l)) ^ m) := by
        rw [hbe, map_mul, map_pow, map_prod, hae]
        simp only [aeval_X, T'', cardIdentity_49]
        rw [← mul_assoc, hab]
      exact e1
  have distCone : ExplicitHeights.QuotOfSizeMatrixDetCondition s P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => boundedDegreeMvPolynomial_2 _⟩, ?_, hQuotOfSizeEqBy⟩
    · change P.M + 1 ≤ s
      omega
    · rw [hPdimT]
      exact ht
    · intro l
      rw [hPdimT]
      exact hPx l
    · change m + 0 + (n + 1) ≤ s
      omega
  have hdivImpl : ∀ i, ValuationSubringIsDivisorial P m 0 (f' i) :=
    mvPolynomialInProof_616 hVolumeBound hbal w hgen aevalEqPolynomial t htne hjtImpl f hbig
  have infinitePlaceInProof_41 : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    algebraicIndependentGtSucc hbig (pow_ne_zero m hjtImpl)
  rcases hlowerEq s P T' m f' distCone hdivImpl infinitePlaceInProof_41 F (imLmEqReLm w w') (specialisesInProof_5 hspec) with hE | hH
  · exact Or.inl (exceptionalInProof_5 (fun l => hTInProof_2 F w' l) hE)
  · right
    have h0 : P.heightOneSpectrumValuation (imLmEqReLm w w') = 0 := valueEqZero_284 w hgen aevalEqPolynomial _
    rw [h0, mul_zero, zero_add] at hH
    exact hH

end ErrCondition_3

open ErrCondition_3 in
theorem errHlowerEq : ErrCondition_3 := by
  intro hTr ofSymmApply hVolumeBound hbal A e err hlowerEq g k _ _ θ V b hb n m T f w t hθ hg ht hw hf hbig F _ _ _ x hx hxb
  have hgen : gen w = ⊤ := genEqTop V θ hb hθ
  have hasTrdeg_3 : HasTrdeg k V.functionFieldInProof n := hasTrdeg t w ht hw hgen
  have htbImpl : IsTranscendenceBasis ℚ t := isTranscendenceBasisInProof_3 t w ht hw hgen
  obtain ⟨aevalEqPolynomial⟩ := ofSymmApply _ n (hTr k _ n hasTrdeg_3)
  have hInjectiveIdentity_9 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have hNLeAdd : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T hInjectiveIdentity_9
  obtain ⟨arithmeticSearchHeights, withZeroInProof⟩ : ∃ arithmeticSearchHeights : Option (Fin (V.M + 1)) → F,
      arithmeticSearchHeights = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : Specialises w arithmeticSearchHeights := withZeroInProof ▸ specialisesGtElim_2 V θ hb x hx hxb
  rcases exceptionalLeErr hVolumeBound hbal hlowerEq w hgen (fun l => some (T l)) ht hw f hf hbig htbImpl aevalEqPolynomial
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega) F arithmeticSearchHeights hspec with hE | hH
  · left
    have hyT : (fun l => arithmeticSearchHeights (some (T l))) = fun l => x (T l) / x b := by subst withZeroInProof; rfl
    rw [hyT] at hE
    exact hE
  · right
    have hDPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hxy : Height.logHeight x ≤ Height.logHeight (imLmEqReLm w arithmeticSearchHeights) := by
      rw [← Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxb)]
      refine heightBound_9 w arithmeticSearchHeights _ fun l hl => ⟨some l, ?_, ?_⟩
      · rw [Ne, encodeBoundIffIdeal]
        intro hI
        apply hl
        have := hx.2 (X l) hI
        simp only [aeval_X] at this
        simp [this]
      · simp [withZeroInProof, div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right hxy hDPos.le).trans hH

end Arithmetic.TowerFactorials
