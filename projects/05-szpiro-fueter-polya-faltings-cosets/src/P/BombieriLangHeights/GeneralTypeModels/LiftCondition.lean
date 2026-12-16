module

public import P.BombieriLangHeights.DivisorialModels.TprodPiTensorProduct

@[expose] public section

noncomputable section

namespace Arithmetic.V.SchemeSetting

open MvPolynomial NumberField Module Arithmetic.V.EffectiveForm AbcStatement MapAevalToRatAlgHomTheory

private theorem exceptionalLeFinrank_2 {k K : Type} [Field k] [NumberField k] [Field K]
    [CharZero K] [Algebra k K] (hVolumeBound : NumberFieldCharZeroCondition_2) (hS : NumberFieldCharZeroCondition_8)
    (hR : CharZeroSubalgebraCondition) (flatAlgebraMap : SubalgebraPrimeSpectrumCondition) {G : ℕ → ℕ} (hG : ValuationCondition G)
    (hLogLeZ : SizeCalculus.ModelCondition G) (hclosedInProof_4 : CharZeroCardCondition_3 G) (hBoundaryEqCanonicalHeights : ExplicitHeights.RegularCondition G) {ι : Type}
    [Fintype ι] (w : ι → K) (hgen : gen w = ⊤) {n m g : ℕ} (T : Fin n → ι)
    (ht : AlgebraicIndependent ℚ fun l => w (T l))
    (hw : ∀ o, AlgOfSize g (fun l => w (T l)) (w o)) (i0 : ι) (f : Fin (n + 1) → K)
    (hf : ∀ i, QuotOfSize g w (f i)) (hbig : BigDivisorial k m (fun l => w (T l)) f)
    (hasTrdeg_3 : HasTrdeg k K n) (htbImpl : IsTranscendenceBasis ℚ fun l => w (T l))
    (aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K)) (hι : Fintype.card ι ≤ g + 2) (hmgImpl : m ≤ g)
    (hNLeAdd : n ≤ g + 1) (F : Type) [Field F] [NumberField F] (w' : ι → F)
    (hspec : Specialises w w') :
    Exceptional (G (G (G (G (G (G (G (G g)))))))) (fun l => w' (T l)) ∨
      Height.logHeight (imLmEqReLm w w') / finrank ℚ F ≤
        G (G (G (G (G (G (G (G g)))))) + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  set t : Fin n → K := fun l => w (T l) with adicAbvAddLeMax_2
  have hjtImpl : mvPolynomialInProof_210 aevalEqPolynomial t ≠ 0 := mvPolynomialNeZero_17 aevalEqPolynomial t htbImpl
  set P := rootSharpMordellConjecture_2 w hgen aevalEqPolynomial with hP
  set f' : Fin (P.n + 1) → P.K := fun i => f i * mvPolynomialInProof_210 aevalEqPolynomial t ^ m with hf'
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
  set e0 := Equiv.emptySum (Fin 0) (Fin n) with he0
  set Y : Fin 0 ⊕ Fin n → K := t ∘ e0 with hY
  have hTendstoIdentity_2 : Y ∘ e0.symm = t := by funext l; simp [hY]
  have hAlgebraicIndependentIdentity_6 : AlgebraicIndependent ℚ Y := ht.comp _ e0.injective
  have hMulEqAevalIdentity : ∀ o, AlgOfSize s Y (w o) := fun o =>
    algOfSize (algOfSizeIff e0 (hw o)) hgs
  have hGenEqTop_2 : gen (Sum.elim Y w) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨o, rfl⟩; exact ⟨.inr o, rfl⟩)
  obtain ⟨J, hJImpl, A, hcomp, hA⟩ := hclosedInProof_4 s K (ι) 0 n Y w hcard
    hAlgebraicIndependentIdentity_6 hMulEqAevalIdentity hGenEqTop_2
  obtain ⟨phiInProof_4, toSInProof, -, -, quotInProof_4, -⟩ := hLogLeZ
  let E : FieldCharZeroCharZeroQuotData := { K := K, τ := Fin n, y := t, indep := ht }
  set s1 := G s with hs1
  set s2 := G s1 with hs2'
  set s3Impl := G s2 with hEquivIdentity
  set s4Impl := G s3Impl with hSBound_4
  have hByIdentity_53 : s ≤ s1 := h2 s
  have hAddEqAddBound_7 : s + 2 ≤ s1 := addBound_28 hG s
  have hAddEqAddBound_10 : s1 + 2 ≤ s2 := addBound_28 hG s1
  have hAddEqAddBound_8 : s2 + 2 ≤ s3Impl := addBound_28 hG s2
  have hAddEqAddBound_9 : s3Impl + 2 ≤ s4Impl := addBound_28 hG s3Impl
  have hUnionIdentity : s1 ≤ s2 := h2 s1
  have hAddEqValuation_3 : s2 ≤ s3Impl := h2 s2
  have hHspec : s3Impl ≤ s4Impl := h2 s3Impl
  have hCand_2 : G g ≤ s1 := hG.1 hgs
  have hCand := phiInProof_4 E g (w i0) (w i0) (hw i0) (hw i0)
  have honeImpl : AlgOfSize s1 t (1 : K) := by
    have h := hCand.2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    exact algOfSize (by simpa using h) hCand_2
  have htlImpl : ∀ l, AlgOfSize s1 t (t l) := fun l => algOfSize (hCand.2.2.2.2.1 l) hCand_2
  have hchart : ∀ j i, AlgOfSize s1 t ((A j).x (.inl i)) := by
    intro j i
    have h := algOfSizeIff e0.symm ((hA j).2.1 (.inl i))
    rwa [hTendstoIdentity_2] at h
  have hfr : ∀ p, AlgOfSize s3Impl t (fieldIdentity A t p) := by
    rintro (⟨j, i, c⟩ | ⟨l, c⟩)
    · cases c
      · exact algOfSize (hchart j i) (by omega)
      · exact algOfSize (phiInProof_4 E s1 1 _ honeImpl (hchart j i)).1 hAddEqValuation_3
    · fin_cases c
      · exact algOfSize (htlImpl l) (by omega)
      · exact algOfSize (phiInProof_4 E s1 1 _ honeImpl (htlImpl l)).1 hAddEqValuation_3
      · have hinv := (phiInProof_4 E s1 (t l) (t l) (htlImpl l) (htlImpl l)).2.2.2.1
        exact (phiInProof_4 E s2 1 _ (algOfSize honeImpl hUnionIdentity) hinv).1
  have hPowBound_76 : P.M ≤ Fintype.card ι := by
    exact cardBound_81 w hgen aevalEqPolynomial
  have hPx : ∀ l, AlgOfSize s1 t (P.x l) := by
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · exact honeImpl
    · exact algOfSize (hw _) (by omega)
  have finInfLeD : E.FamImpl s3Impl P.x := by
    refine ⟨?_, ?_, fun l => algOfSize (hPx l) (by omega)⟩
    · change Fintype.card (Fin n) ≤ s3Impl
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_fin]; omega
  have hmemP : ∀ z : K, z ∈ gen (imLmEqReLm w w) := fun z => by
    rw [genIdentity_16, hgen]; trivial
  have hQuotOfSizeIdentity_3 : ∀ p, QuotOfSize s4Impl (imLmEqReLm w w) (fieldIdentity A t p) := fun p =>
    quotInProof_4 E s3Impl (Fin (P.M + 1)) P.x _ finInfLeD (hfr p) (hmemP _)
  have htne : ∀ l, w (T l) ≠ 0 := fun l => ht.ne_zero l
  obtain ⟨T', hXRepEqAlgebraMap, hTInProof_2⟩ : ∃ T' : Fin n → Fin (P.M + 1), (∀ l, imLmEqReLm w w (T' l) = t l) ∧
      ∀ (F : Type) [One F] (w' : ι → F) (l : Fin n), imLmEqReLm w w' (T' l) = w' (T l) :=
    ⟨fun l => cardInProof_60 w (T l) (htne l), fun l => cardIdentity_49 w w _ (htne l),
      fun _ _ w' l => cardIdentity_49 w w' _ (htne l)⟩
  have hPdimT : (P.x ∘ T' : Fin P.n → P.K) = t := funext hXRepEqAlgebraMap
  have hProdNeProdNeZeroIff : ∏ l, t l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => htne l
  have hform : ∀ i, f' i / P.matrixDet (P.x ∘ T') ^ m = f i * (∏ l, t l) ^ m := by
    intro i
    rw [pairIdentity_4, show mvPolynomialInProof_210 P.aevalEqPolynomial (P.x ∘ T') = mvPolynomialInProof_210 aevalEqPolynomial t from congrArg (mvPolynomialInProof_210 aevalEqPolynomial) hPdimT]
    change f i * mvPolynomialInProof_210 aevalEqPolynomial t ^ m / (mvPolynomialInProof_210 aevalEqPolynomial t / ∏ l, imLmEqReLm w w (T' l)) ^ m = _
    simp only [hXRepEqAlgebraMap]
    exact powIdentity_113 hjtImpl
  have hQuotOfSizeEqBy : ∀ i, QuotOfSize s4Impl P.x (f' i / P.matrixDet (P.x ∘ T') ^ m) := by
    intro i
    rw [hform i]
    obtain ⟨a, b', ha, hb', hb0Impl, hab⟩ := hf i
    have hq : QuotOfSize s w (f i * (∏ l, t l) ^ m) := by
      refine ⟨a * (∏ l, X (T l)) ^ m, b', boundedDegree (boundedDegree_45 ha _ m) hmn,
        boundedDegree hb' (by omega), hb0Impl, ?_⟩
      simp only [map_mul, map_pow, map_prod, aeval_X, ← hab]
      ring
    have hwt : ∀ l, AlgOfSize s t (w l) := fun l => algOfSize (hw l) hgs
    have h1 := (toSInProof E s (ι)).1 w _ hwt hq
    exact quotInProof_4 E s3Impl (Fin (P.M + 1)) P.x _ finInfLeD (algOfSize h1 (by omega)) (hmemP _)
  have distCone : ExplicitHeights.QuotOfSizeMatrixDetCondition s4Impl P T' m 0 f' := by
    refine ⟨⟨?_, ?_, ?_, fun _ => boundedDegreeMvPolynomial_2 _⟩, ?_, hQuotOfSizeEqBy⟩
    · change P.M + 1 ≤ s4Impl; omega
    · rw [hPdimT]; exact ht
    · intro l; rw [hPdimT]; exact algOfSize (hPx l) (by omega)
    · change m + 0 + (n + 1) ≤ s4Impl
      have hDivLeOneOfLeIdentity : m + (n + 1) ≤ G (G g) := addLeMul_2 hG (by omega) (by omega)
      omega
  have hCardIdentity_186 : Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)) ≤ s4Impl :=
    (cardBound_136 hG hJImpl (by
      have hAddEqAddBound_5 : G g + 2 ≤ G (G g) := addBound_28 hG _
      have := addLeMul_2 hG (a := n + 1) (b := n + 2) (c := G (G g)) (by omega) (by omega)
      omega)).trans hHspec
  have hfb := mvPolynomialGt_18 hVolumeBound hS hR flatAlgebraMap w hgen hasTrdeg_3 aevalEqPolynomial t htbImpl f hbig (Y ∘ Sum.inl) A hcomp
  have hHspec_2 : ExplicitHeights.TagMatrixIccData s4Impl P m 0 f' :=
    ⟨Fintype.card ((Fin J × Fin n × Bool) ⊕ (Fin n × Fin 3)), hCardIdentity_186,
      (cardInProof_78 A t : _ → K), fun l => hQuotOfSizeIdentity_3 _,
      hfb⟩
  have infinitePlaceInProof_41 : AlgebraicIndependent ℚ fun i : Fin P.n => f' i.succ / f' 0 :=
    algebraicIndependentGtSucc hbig (pow_ne_zero m hjtImpl)
  rcases hBoundaryEqCanonicalHeights s4Impl P T' m f' distCone hHspec_2 infinitePlaceInProof_41 F (imLmEqReLm w w') (specialisesInProof_5 hspec) with
    hE | hH
  · left
    exact exceptionalInProof_5 (fun l => hTInProof_2 F w' l) hE
  · right
    have h0 : P.heightOneSpectrumValuation (imLmEqReLm w w') = 0 := valueEqZero_284 w hgen aevalEqPolynomial _
    have h1 : (G s4Impl : ℝ) * P.heightOneSpectrumValuation (imLmEqReLm w w') = 0 := by rw [h0, mul_zero]
    exact hH.trans_eq (by rw [h1, zero_add])

theorem liftCondition_161 : LiftCondition_141 := by
  intro hTr ofSymmApply hVolumeBound hS hR flatAlgebraMap G G' hL hLogLeZ hclosedInProof_4 hBoundaryEqCanonicalHeights g k _ _ θ V b hb n m T f w t hθ hg ht hw hf hbig F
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
  rcases exceptionalLeFinrank_2 hVolumeBound hS hR flatAlgebraMap hG hLogLeZ hclosedInProof_4 hBoundaryEqCanonicalHeights w hgen (fun l => some (T l)) ht hw none f
    hf hbig hasTrdeg_3 htbImpl aevalEqPolynomial (by simp only [Fintype.card_option, Fintype.card_fin]; omega) (by omega)
    (by omega) F arithmeticSearchHeights hspec with hE | hH
  · left
    have hyT : (fun l => arithmeticSearchHeights (some (T l))) = fun l => x (T l) / x b := by subst withZeroInProof; rfl
    rw [hyT] at hE
    refine exceptionalInProof hE ((?_ : _ ≤ G^[99] g).trans (hL.2 g))
    exact powBoundInProof_6 hG (i := 8) (j := 99) (by norm_num) le_rfl
  · right
    set d := finrank ℚ F with hd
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
    have hG' : G (G^[7] g + d) ≤ G' (g + d) := by
      have ha : G^[7] g ≤ G^[7] (g + d) := powBoundInProof_6 hG (i := 7) (j := 7) le_rfl (Nat.le_add_right g d)
      have hPowEqPowLeOfLeOne_2 : d ≤ G^[7] (g + d) :=
        powBoundInProof_6 hG (i := 0) (j := 7) (by norm_num) (Nat.le_add_left d g)
      have hsum := addLeMul_2 hG ha hPowEqPowLeOfLeOne_2
      refine (hG.1 hsum).trans ?_
      refine (?_ : G (G (G^[7] (g + d))) ≤ G^[99] (g + d)).trans (hL.2 _)
      exact powBoundInProof_6 hG (i := 9) (j := 99) (by norm_num) le_rfl
    calc Height.logHeight x / d ≤ Height.logHeight (imLmEqReLm w arithmeticSearchHeights) / d :=
          div_le_div_of_nonneg_right hxy hDPos.le
      _ ≤ G (G^[7] g + d) * (1 + Real.log |(discr F : ℝ)|) := hH
      _ ≤ G' (g + d) * (1 + Real.log |(discr F : ℝ)|) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hG') hL0Impl

end Arithmetic.V.SchemeSetting
