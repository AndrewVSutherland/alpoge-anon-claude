module
public import P.BombieriLangHeights.DivisorialModels.LiftSchemeSettingCondition
public import P.BombieriLangHeights.DivisorialModels.TprodPiTensorProduct

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.V.SchemeSetting.MapAevalToRatAlgHomTheory AbcStatement

namespace LiftSchemeSettingCondition

theorem valuationNeMvPolynomial {K : Type} [Field K] [CharZero K] {n m r : ℕ}
    (aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K)) (O : ValuationSubring K) (τ : Fin n → K)
    (hτ : ∀ l, O.valuation (τ l) = 1) (hMvPolynomialNeZero_2 : mvPolynomialInProof_210 aevalEqPolynomial τ ≠ 0) (c : Fin r → K)
    (z : Fin r → Fin m → Fin n → K) (hc : ∀ a, c a ∈ O) (hz : ∀ a e l, z a e l ∈ O) (a : K)
    (ha : a = ∑ i, c i * ∏ e, mvPolynomialInProof_210 aevalEqPolynomial (z i e)) :
    ∃ u : Fin n → K, (∀ l, O.valuation (u l) = 1) ∧ mvPolynomialInProof_210 aevalEqPolynomial u ≠ 0 ∧
      a / (mvPolynomialInProof_210 aevalEqPolynomial u / ∏ l, u l) ^ m ∈ O := by
  classical
  let cand : Option (Fin r × Fin m) → Fin n → K := fun p => p.elim τ fun q => z q.1 q.2
  have hcand : ∀ p l, cand p l ∈ O := by
    rintro (_ | ⟨i, e⟩) l
    · exact (O.valuation_le_one_iff _).1 (hτ l).le
    · exact hz i e l
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p => O.valuation (mvPolynomialInProof_210 aevalEqPolynomial (cand p))) ⟨none, Finset.mem_univ _⟩
  set y := cand p
  have hMvPolynomialEqBy : mvPolynomialInProof_210 aevalEqPolynomial y ≠ 0 := by
    intro h0
    have h1 := hp none (Finset.mem_univ _)
    rw [h0, map_zero] at h1
    exact hMvPolynomialNeZero_2 ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le'))
  have hvImpl : O.valuation (mvPolynomialInProof_210 aevalEqPolynomial y) ≠ 0 := (Valuation.ne_zero_iff _).2 hMvPolynomialEqBy
  let u : Fin n → K := fun l => if O.valuation (y l) = 1 then y l else 1 + y l
  have hu : ∀ l, O.valuation (u l) = 1 := by
    intro l
    by_cases h : O.valuation (y l) = 1
    · simp only [u, if_pos h]; exact h
    · simp only [u, if_neg h]; exact (valuationIdentity_91 O (hcand p l)).resolve_left h
  have formallyUnramifiedInProof_5 : mvPolynomialInProof_210 aevalEqPolynomial u = mvPolynomialInProof_210 aevalEqPolynomial y := by
    refine (congrArg (mvPolynomialInProof_210 aevalEqPolynomial) (funext fun l => ?_)).trans
      (mvPolynomialIdentity_250 aevalEqPolynomial y fun l => !decide (O.valuation (y l) = 1))
    by_cases h : O.valuation (y l) = 1 <;> simp [u, h]
  have hprodImpl : ∏ l, u l ∈ O := prod_mem fun l _ => (O.valuation_le_one_iff _).1 (hu l).le
  refine ⟨u, hu, formallyUnramifiedInProof_5 ▸ hMvPolynomialEqBy, ?_⟩
  rw [formallyUnramifiedInProof_5, div_pow, div_div_eq_mul_div, mul_div_right_comm]
  refine O.mul_mem _ _ ?_ (pow_mem hprodImpl _)
  rw [ha, Finset.sum_div]
  refine sum_mem fun i _ => ?_
  rw [mul_div_assoc, ← Fin.prod_const m (mvPolynomialInProof_210 aevalEqPolynomial y), ← Finset.prod_div_distrib]
  refine O.mul_mem _ _ (hc i) (prod_mem fun e _ => ?_)
  rw [← O.valuation_le_one_iff, map_div₀]
  have h1 : O.valuation (mvPolynomialInProof_210 aevalEqPolynomial (z i e)) ≤ O.valuation (mvPolynomialInProof_210 aevalEqPolynomial y) :=
    hp (some (i, e)) (Finset.mem_univ _)
  exact (div_le_one₀ (zero_lt_iff.2 hvImpl)).2 h1

theorem mvPolynomialInProof_616 {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K]
    [Algebra k K] (hVolumeBound : NumberFieldCharZeroCondition_2) (hbal : CompleteVarieties.IdealSheafHeights.NumberFieldCharZeroCondition_5) {ι : Type}
    [Fintype ι] (w : ι → K) (hw : gen w = ⊤) {n m : ℕ} (aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K))
    (t : Fin n → K) (ht : ∀ l, t l ≠ 0) (hJt : mvPolynomialInProof_210 aevalEqPolynomial t ≠ 0) (f : Fin (n + 1) → K)
    (hf : BigDivisorial k m t f) (i : Fin (n + 1)) :
    ValuationSubringIsDivisorial (rootSharpMordellConjecture_2 w hw aevalEqPolynomial) m 0 (f i * mvPolynomialInProof_210 aevalEqPolynomial t ^ m) := by
  intro O b hO _
  have epInProof_3 : IsDivisorial k n (show ValuationSubring K from O) := hbal k K n _ hO
  obtain ⟨r, c, z, hc, hz, he⟩ := hf.2 i O epInProof_3
  obtain ⟨ev, -, logHeightLeFinrank⟩ := hVolumeBound k K n m aevalEqPolynomial
  have ha : f i * mvPolynomialInProof_210 aevalEqPolynomial t ^ m = ∑ a, c a * ∏ e, mvPolynomialInProof_210 aevalEqPolynomial (z a e) := by
    have h1 := congrArg ev he
    simp only [map_sum, map_smul, smul_eq_mul] at h1
    rw [logHeightLeFinrank fun _ => t] at h1
    simp only [logHeightLeFinrank] at h1
    simpa [mvPolynomialInProof_210, Finset.prod_const] using h1
  choose d hd using fun l => valuationEqOne_106 O (t l)
  obtain ⟨u, hu, formallyUnramifiedInProof_5, hmem⟩ := valuationNeMvPolynomial aevalEqPolynomial O (fun l => arithmeticSchemeSetting_4 (t l) (d l)) hd
    (mvPolynomialNeZero_25 aevalEqPolynomial t ht d hJt) c z hc hz _ ha
  refine ⟨u, ?_, ?_, fun _ l => hu l⟩
  · rw [pairIdentity_4 (rootSharpMordellConjecture_2 w hw aevalEqPolynomial) u]
    exact div_ne_zero formallyUnramifiedInProof_5 (Finset.prod_ne_zero_iff.2 fun l _ => zNeZero_4 O (hu l))
  · rw [pairIdentity_4 (rootSharpMordellConjecture_2 w hw aevalEqPolynomial) u, pow_zero, one_mul]
    exact hmem

theorem exceptionalLeErr {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]
    (hVolumeBound : NumberFieldCharZeroCondition_2) (hbal : CompleteVarieties.IdealSheafHeights.NumberFieldCharZeroCondition_5) {G : ℕ → ℕ} (hG : ValuationCondition G)
    (hLogLeZ : SizeCalculus.ModelCondition G) (hBoundaryEqCanonicalHeights : DivisorialModels.LangVojtaWith G) {ι : Type} [Fintype ι] (w : ι → K)
    (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι) (ht : AlgebraicIndependent ℚ fun l => w (T l))
    (hw : ∀ o, AlgOfSize g (fun l => w (T l)) (w o)) (i0 : ι) (f : Fin (n + 1) → K)
    (hf : ∀ i, QuotOfSize g w (f i)) (hbig : BigDivisorial k m (fun l => w (T l)) f)
    (htbImpl : IsTranscendenceBasis ℚ fun l => w (T l)) (aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K))
    (hι : Fintype.card ι ≤ g + 2) (hmgImpl : m ≤ g) (hNLeAdd : n ≤ g + 1) (F : Type) [Field F]
    [NumberField F] (w' : ι → F) (hspec : Specialises w w') :
    Exceptional (G (G (G (G (G (G g)))))) (fun l => w' (T l)) ∨
      Height.logHeight (imLmEqReLm w w') / finrank ℚ F ≤
        G (G (G (G (G (G g)))) + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l)
  have hjtImpl : mvPolynomialInProof_210 aevalEqPolynomial t ≠ 0 := mvPolynomialNeZero_17 aevalEqPolynomial t htbImpl
  set P := rootSharpMordellConjecture_2 w hgen aevalEqPolynomial
  set f' : Fin (P.n + 1) → P.K := fun i => f i * mvPolynomialInProof_210 aevalEqPolynomial t ^ m
  have h2 : ∀ b', b' ≤ G b' := fun b' => (by omega : b' ≤ b' + 2).trans (addBound_28 hG b')
  have hFInProof : g + 2 ≤ G g := addBound_28 hG g
  have hHvalid : G g ≤ G (G g) := h2 _
  set s := G (G (G g)) with hs
  have hs2Impl : G (G g) ≤ s := h2 _
  have hgs : g ≤ s := by omega
  have hcard : 0 + n + Fintype.card ι ≤ s := by
    have := addLeMul_2 hG (a := n) (b := Fintype.card ι) (c := G g) (by omega) (by omega)
    omega
  have hmn : g + m * n ≤ s := by
    have h1 := addBound_40 hG (a := m) (b := n) (c := G g) (by omega) (by omega)
    exact addLeMul_2 hG (a := g) (b := m * n) (c := G (G g)) (by omega) h1
  obtain ⟨phiInProof_4, toSInProof, -, -, quotInProof_4, -⟩ := hLogLeZ
  let E : FieldCharZeroCharZeroQuotData := { K := K, τ := Fin n, y := t, indep := ht }
  set s1 := G s with hs1
  set s2 := G s1 with hs2'
  have hByIdentity_53 : s + 2 ≤ s1 := addBound_28 hG s
  have hUnionIdentity : s1 + 2 ≤ s2 := addBound_28 hG s1
  have hCand_2 : G g ≤ s1 := hG.1 hgs
  have hCand := phiInProof_4 E g (w i0) (w i0) (hw i0) (hw i0)
  have honeImpl : AlgOfSize s1 t (1 : K) := by
    have h := hCand.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    exact algOfSize (by simpa using h) hCand_2
  have hPowBound_76 : P.M ≤ Fintype.card ι := cardBound_81 w hgen aevalEqPolynomial
  have hPx : ∀ l, AlgOfSize s1 t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact honeImpl
    · exact algOfSize (hw _) (by omega)
  have finInfLeD : E.FamImpl s1 P.x := by
    refine ⟨?_, ?_, fun l => hPx l⟩
    · change Fintype.card (Fin n) ≤ s1
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_fin]; omega
  have hmemP : ∀ z : K, z ∈ gen (imLmEqReLm w w) := fun z => by
    rw [genIdentity_16, hgen]; trivial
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
  have hQuotOfSizeEqBy : ∀ i, QuotOfSize s2 P.x (f' i / P.matrixDet (P.x ∘ T') ^ m) := by
    intro i
    rw [hform i]
    obtain ⟨a, b', ha, hb', hb0Impl, hab⟩ := hf i
    have hq : QuotOfSize s w (f i * (∏ l, t l) ^ m) := by
      refine ⟨a * (∏ l, X (T l)) ^ m, b', boundedDegree (boundedDegree_45 ha _ m) hmn,
        boundedDegree hb' (by omega), hb0Impl, ?_⟩
      simp only [map_mul, map_pow, map_prod, aeval_X, ← hab]
      ring
    have hwt : ∀ l, AlgOfSize s t (w l) := fun l => algOfSize (hw l) hgs
    have h1 := (toSInProof E s ι).1 w _ hwt hq
    exact quotInProof_4 E s1 (Fin (P.M + 1)) P.x _ finInfLeD (algOfSize h1 (by omega)) (hmemP _)
  have distCone : ExplicitHeights.QuotOfSizeMatrixDetCondition s2 P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => boundedDegreeMvPolynomial_2 _⟩, ?_, hQuotOfSizeEqBy⟩
    · change P.M + 1 ≤ s2; omega
    · rw [hPdimT]; exact ht
    · intro l; rw [hPdimT]; exact algOfSize (hPx l) (by omega)
    · change m + 0 + (n + 1) ≤ s2
      have hDivLeOneOfLeIdentity : m + (n + 1) ≤ G (G g) := addLeMul_2 hG (by omega) (by omega)
      omega
  have hdivImpl : ∀ i, DivisorialModels.ValuationSubringIsDivisorial P m 0 (f' i) :=
    mvPolynomialInProof_616 hVolumeBound hbal w hgen aevalEqPolynomial t htne hjtImpl f hbig
  have infinitePlaceInProof_41 : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    algebraicIndependentGtSucc hbig (pow_ne_zero m hjtImpl)
  rcases hBoundaryEqCanonicalHeights s2 P T' m f' distCone hdivImpl infinitePlaceInProof_41 F (imLmEqReLm w w') (specialisesInProof_5 hspec) with hE | hH
  · left
    exact exceptionalInProof_5 (fun l => hTInProof_2 F w' l) hE
  · right
    have h0 : P.heightOneSpectrumValuation (imLmEqReLm w w') = 0 := valueEqZero_284 w hgen aevalEqPolynomial _
    have h1 : (G s2 : ℝ) * P.heightOneSpectrumValuation (imLmEqReLm w w') = 0 := by rw [h0, mul_zero]
    exact hH.trans_eq (by rw [h1, zero_add])

end LiftSchemeSettingCondition

open LiftSchemeSettingCondition in
theorem genHasTrdeg : LiftSchemeSettingCondition := by
  intro hTr ofSymmApply hVolumeBound hbal G G' hL hLogLeZ hBoundaryEqCanonicalHeights g k _ _ θ V b hb n m T f w t hθ hg ht hw hf hbig F
    _ _ _ x hx hxb
  have hG := hL.1
  have hgen : gen w = ⊤ := genEqTop V θ hb hθ
  have hasTrdeg_3 : HasTrdeg k V.functionFieldInProof n := hasTrdeg t w ht hw hgen
  have htbImpl : IsTranscendenceBasis ℚ t := isTranscendenceBasisInProof_3 t w ht hw hgen
  obtain ⟨aevalEqPolynomial⟩ := ofSymmApply _ n (hTr k _ n hasTrdeg_3)
  have hInjectiveIdentity_9 : Function.Injective T := fun l l' h => ht.injective (by simp only [t, h])
  have hNLeAdd : n ≤ V.M + 1 := by simpa using Fintype.card_le_of_injective T hInjectiveIdentity_9
  obtain ⟨arithmeticSearchHeights, withZeroInProof⟩ : ∃ arithmeticSearchHeights : Option (Fin (V.M + 1)) → F,
      arithmeticSearchHeights = fun o => o.elim (algebraMap k F θ) fun i => x i / x b := ⟨_, rfl⟩
  have hspec : Specialises w arithmeticSearchHeights := withZeroInProof ▸ specialisesGtElim_2 V θ hb x hx hxb
  rcases exceptionalLeErr hVolumeBound hbal hG hLogLeZ hBoundaryEqCanonicalHeights w hgen (fun l => some (T l)) ht hw none f hf hbig htbImpl aevalEqPolynomial
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega) (by omega) F arithmeticSearchHeights hspec
    with hE | hH
  · left
    have hyT : (fun l => arithmeticSearchHeights (some (T l))) = fun l => x (T l) / x b := by subst withZeroInProof; rfl
    rw [hyT] at hE
    refine exceptionalInProof hE ((?_ : _ ≤ G^[99] g).trans (hL.2 g))
    exact powBoundInProof_6 hG (i := 6) (j := 99) (by norm_num) le_rfl
  · right
    set d := finrank ℚ F
    have hDPos : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
    have hL0Impl : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
      linarith [Real.log_nonneg h1]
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
    have hG' : G (G^[5] g + d) ≤ G' (g + d) := by
      have ha : G^[5] g ≤ G^[5] (g + d) :=
        powBoundInProof_6 hG (i := 5) (j := 5) le_rfl (Nat.le_add_right g d)
      have hBernoulliEqBernoulli'EqZeroOfOdd : d ≤ G^[5] (g + d) :=
        powBoundInProof_6 hG (i := 0) (j := 5) (by norm_num) (Nat.le_add_left d g)
      have hsum := addLeMul_2 hG ha hBernoulliEqBernoulli'EqZeroOfOdd
      refine (hG.1 hsum).trans ?_
      refine (?_ : G (G (G^[5] (g + d))) ≤ G^[99] (g + d)).trans (hL.2 _)
      exact powBoundInProof_6 hG (i := 7) (j := 99) (by norm_num) le_rfl
    calc Height.logHeight x / d ≤ Height.logHeight (imLmEqReLm w arithmeticSearchHeights) / d :=
          div_le_div_of_nonneg_right hxy hDPos.le
      _ ≤ G (G^[5] g + d) * (1 + Real.log |(discr F : ℝ)|) := hH
      _ ≤ G' (g + d) * (1 + Real.log |(discr F : ℝ)|) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG') hL0Impl

end Arithmetic.DivisorialModels
