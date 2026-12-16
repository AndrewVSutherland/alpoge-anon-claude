import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace ArithmeticCondition_114

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem atomBound {W : Type} [AddCommGroup W] [Module F W] {V : ValuationSubring F} (φ : W →ₗ[F] F)
    (c : V.ValueGroup) {T : Set W} (hT : ∀ g ∈ T, V.valuation (φ g) ≤ c) {g : W}
    (hg : g ∈ Submodule.span V T) : V.valuation (φ g) ≤ c := by
  induction hg using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (V.valuation.map_add _ _).trans (max_le hx hy)
  | smul a x _ hx =>
    have : a • x = (a : F) • x := rfl
    rw [this, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one a)).trans hx

omit [Algebra L Ω] in
theorem topIdentity_4 {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (β : S.endInProof) : M.idealMvPowerSeries (S.topInProof β) = M.idealMvPowerSeries β := by
  ext a
  simp only [EtaleCoordinates.idealMvPowerSeries, EtaleCoordinates.Over, S.hTopIdentity]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨fun x hx => h1 x hx.symm, h3, h2⟩

theorem rangeBoundIffOnePoint {S : FintFieldAlgRedData L} {β : S.endInProof} : β ∈ S.rangeBound ↔ S.topInProof β ≠ β := by
  simp [FintFieldAlgRedData.rangeBound]

theorem topMemRangeBound {S : FintFieldAlgRedData L} {β : S.endInProof} : S.topInProof β ∈ S.rangeBound ↔ β ∈ S.rangeBound := by
  rw [rangeBoundIffOnePoint, rangeBoundIffOnePoint, S.hTopIdentity, ne_comm]

theorem algebraMapEqC {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {c : Ω} (hc : c ≠ 0) :
    V.valuation (algebraMap Ω F c) = 1 := by
  have h0 : algebraMap Ω F c ≠ 0 := by simpa using hc
  refine le_antisymm ((V.valuation_le_one_iff _).2 (hV c)) ?_
  rw [← map_one V.valuation, comapIffValuation_5 V h0, one_div, ← map_inv₀]
  exact hV _

theorem mvPowerSeriesEqZero [IrreducibleSubmoduleCondition Ω F] (k : SchemeBranchSmoothCurveIntegralData) (prodEqZero : UnderRingsCentreRedData) {t : Ω} (hB : ElimInrCondition L t) {X : Frame Ω F} {b : FieldPointAbsoluteValueStrictData L t}
    {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (pre : ValuationEtaleCoordinatesSlopePar b.1 M) (V : ValuationSubring F) (hV : ∀ a, algebraMap Ω F a ∈ V) :
    ∃ β, (∀ a ∈ M.idealMvPowerSeries β, a ∈ V) ∧ (V = ⊤ ∨ ∃ y : PlaceImpl Ω F, y.R = V ∧ M.sp y = β) := by
  rcases vEqPlace_2 (Ω := Ω) hV with rfl | ⟨y, rfl⟩
  · obtain ⟨y⟩ := @Infinite.nonempty _ (k.aevalEqAlgebraMap.ratFunc_8 Ω F)
    exact ⟨M.sp y, fun a _ => ValuationSubring.mem_top a, .inl rfl⟩
  · exact ⟨M.sp y, fun a ha => (((prodEqZero.rings L Ω F t hB X b S M pre).1 y).2.2.2 _ (.inl rfl) a ha).2,
      .inr ⟨y, rfl, rfl⟩⟩

theorem valuationIdentity_72 [IrreducibleSubmoduleCondition Ω F] (k : SchemeBranchSmoothCurveIntegralData) (prodEqZero : UnderRingsCentreRedData) {t : Ω} (hB : ElimInrCondition L t) {X : Frame Ω F} {b : FieldPointAbsoluteValueStrictData L t}
    {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (pre : ValuationEtaleCoordinatesSlopePar b.1 M) {n : ℕ} {G : S.endInProof → F} (hG : TopSizeFinModelData M G)
    (aMemB : hdivImpl M G = n • X.K) {V : ValuationSubring F} {β : S.endInProof}
    (hc : V = ⊤ ∨ ∃ y : PlaceImpl Ω F, y.R = V ∧ M.sp y = β) :
    V.valuation (G β) = V.valuation ((M.gen X β)⁻¹ ^ n) := by
  obtain ⟨hK, hIntermediateFieldNonneg, -⟩ := (prodEqZero.integerInProof_3 L Ω F t hB X b S M pre).1
  have hg0 : M.gen X β ≠ 0 := by simpa using hK.ne β
  have hNeInProof : (M.gen X β)⁻¹ ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero hg0)
  rcases hc with rfl | ⟨y, rfl, rfl⟩
  · exact le_antisymm ((comapIffValuation_5 _ hNeInProof).2 (ValuationSubring.mem_top _)) ((comapIffValuation_5 _ (hG.ne _)).2 (ValuationSubring.mem_top _))
  · have hpowImpl := ((prodEqZero.mul L Ω F t hB X b S M pre).2 _ hK).1 (n : ℤ)
    have h1 := (prodEqZero.one L Ω F t hB X b S M pre G hG).1 y (M.sp y) (.inl rfl)
    have h2 := (prodEqZero.one L Ω F t hB X b S M pre _ hpowImpl.1).1 y (M.sp y) (.inl rfl)
    rw [aMemB] at h1
    rw [hpowImpl.2.1, hIntermediateFieldNonneg] at h2
    have e : y.valuationIdentity (G (M.sp y)) = y.valuationIdentity ((M.gen X (M.sp y))⁻¹ ^ n) := by
      simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul] at h1 h2
      linarith
    exact le_antisymm ((valuationIffValuationIdentity k.aevalEqAlgebraMap y hNeInProof).2 (.inr e.ge)) ((valuationIffValuationIdentity k.aevalEqAlgebraMap y (hG.ne _)).2 (.inr e.le))

theorem matrixLogMemV_3 {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} {P : Finset S.endInProof}
    (hP : ModelRangeBoundGenParData X b M P) {V : ValuationSubring F} {β : S.endInProof} (hO : ∀ a ∈ M.idealMvPowerSeries β, a ∈ V) (β' : S.endInProof)
    (hβ' : β' = β ∨ β' = S.topInProof β) : matrixLog M P β' ∈ V := by
  unfold matrixLog
  split_ifs
  · apply hO
    rcases hβ' with rfl | rfl
    · exact (hP.model.par _).1
    · rw [← topIdentity_4]; exact (hP.model.par _).1
  · exact V.one_mem

theorem valuationEqOne_110 {X : Frame Ω F} {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} {P : Finset S.endInProof}
    (hP : ModelRangeBoundGenParData X b M P) {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {β : S.endInProof}
    (hO : ∀ a ∈ M.idealMvPowerSeries β, a ∈ V) : V.valuation (matrixLog M P β) = 1 := by
  unfold matrixLog
  split_ifs with h
  · have hn : β ∈ S.rangeBound := by
      rcases h with h | h
      · exact hP.sub h
      · exact topMemRangeBound.1 (hP.sub h)
    obtain ⟨c, hc, -, e⟩ := (hP.model.par β).2.2 hn
    have h1 : V.valuation (M.par β) ≤ 1 := (V.valuation_le_one_iff _).2 (hO _ (hP.model.par β).1)
    have h2 : V.valuation (M.par (S.topInProof β)) ≤ 1 :=
      (V.valuation_le_one_iff _).2 (hO _ (by rw [← topIdentity_4]; exact (hP.model.par _).1))
    refine le_antisymm h1 ?_
    calc (1 : V.ValueGroup) = V.valuation (M.par β * M.par (S.topInProof β)) := by rw [e, algebraMapEqC hV hc]
      _ ≤ V.valuation (M.par β) := by rw [map_mul]; exact mul_le_of_le_one_right' h2
  · exact map_one _

theorem valuationIdentity_128 [IrreducibleSubmoduleCondition Ω F] (k : SchemeBranchSmoothCurveIntegralData) {t : Ω} (hB : ElimInrCondition L t) {X : Frame Ω F} {b : FieldPointAbsoluteValueStrictData L t} {S : FintFieldAlgRedData L}
    {M : EtaleCoordinates Ω F S} (pre : ValuationEtaleCoordinatesSlopePar b.1 M) (V : ValuationSubring F) (β : S.endInProof) :
    V.valuation (M.gen X (S.topInProof β)) = V.valuation (M.gen X β) := by
  by_cases hn : β ∈ S.rangeBound
  · rw [(k.model.parInProof L Ω F t hB X b S M pre β hn).1, Valuation.map_neg]
  · rw [rangeBoundIffOnePoint, not_not] at hn
    rw [hn]

theorem matrixLogMemV_2 [IrreducibleSubmoduleCondition Ω F] (k : SchemeBranchSmoothCurveIntegralData) (prodEqZero : UnderRingsCentreRedData) {t : Ω} (hB : ElimInrCondition L t) {E : Ext Ω F ρ r} {b : FieldPointAbsoluteValueStrictData L t}
    {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} {P : Finset S.endInProof} (hP : ModelRangeBoundGenParData E.X b.1 M P) {io : S.endInProof → Fin ρ}
    {f : Fin ρ → F} {lam : S.endInProof → Fin ρ → F} (hF : FramesImpl E M P io f lam) {V : ValuationSubring F} {β : S.endInProof}
    (hc : V = ⊤ ∨ ∃ y : PlaceImpl Ω F, y.R = V ∧ M.sp y = β) (β' : S.endInProof) (hβ' : β' = β ∨ β' = S.topInProof β)
    (j : Fin ρ) : matrixLog M P β' / M.gen E.X β' * (lam β' j - E.prodMemF V j) ∈ V := by
  rcases hc with rfl | ⟨y, rfl, rfl⟩
  · exact ValuationSubring.mem_top _
  · have hO : M.Over y β' := by
      rcases hβ' with rfl | rfl
      · exact .inl rfl
      · exact .inr (S.hTopIdentity _).symm
    have h1 : (E.prodMemF y.R j - lam β' j) / M.gen E.X β' ∈ y.R := (k.aevalEqAlgebraMap.placeCondition_2 Ω F y _).2 (hF.reg β' y hO j)
    have h2 : matrixLog M P β' ∈ y.R := by
      unfold matrixLog
      split_ifs
      · exact (((prodEqZero.rings L Ω F t hB E.X b S M hP.model.pre).1 y).2.2.2 β' hO _ (hP.model.par β').1).2
      · exact y.R.one_mem
    have e : matrixLog M P β' / M.gen E.X β' * (lam β' j - E.prodMemF y.R j) =
        matrixLog M P β' * -((E.prodMemF y.R j - lam β' j) / M.gen E.X β') := by ring
    rw [e]
    exact mul_mem h2 (neg_mem h1)

theorem subIff_2 [IrreducibleSubmoduleCondition Ω F] (k : SchemeBranchSmoothCurveIntegralData) (prodEqZero : UnderRingsCentreRedData) (trivSqZeroExt_11 : GenusFrameCondition_2) {t : Ω} (hB : ElimInrCondition L t) (hg : 2 ≤ genusImpl Ω F)
    {E : Ext Ω F ρ r} (hcan : ValuationSubringValuationIdentity L t E.X E.l E.k) {b : FieldPointAbsoluteValueStrictData L t} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S}
    {P : Finset S.endInProof} (hP : ModelRangeBoundGenParData E.X b.1 M P) {io : S.endInProof → Fin ρ} {f : Fin ρ → F} {lam : S.endInProof → Fin ρ → F}
    {n : ℕ} {G : S.endInProof → F} {τ : Ω} {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} (hF : FramesImpl E M P io f lam)
    (hG : ContainsSpecialLinearImpl E.X M n G) (hBuImpl : LamInsertRangeParData E.X M P τ lam G d) : IntegralIdentityLogCondition E n d := by
  have pre := hP.model.pre
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, -⟩ : ∃ i ∈ d, i.e = 0 := by
      have : (0 : Fin ρ → Ω) ∈ (mvPolynomialSubring d : Set (Fin ρ → Ω)) := by rw [hBuImpl.hasFDerivAtIdentity.2]; exact Set.mem_insert _ _
      simpa [mvPolynomialSubring] using this
    exact ⟨i, hi, by rw [hBuImpl.hasFDerivAtIdentity.1 i hi]; exact one_ne_zero⟩
  · rw [eq_top_iff, hBuImpl.hasFDerivAtIdentity.2, ← (Pi.basisFun Ω (Fin ρ)).span_eq]
    refine Submodule.span_mono (Set.range_subset_iff.2 fun j => Set.mem_insert_of_mem _ ⟨j, ?_⟩)
    simp
  obtain ⟨β, hO, hc⟩ := mvPowerSeriesEqZero (X := E.X) k prodEqZero hB pre V hV
  have hsuImpl : injectiveIdentity d V = V.valuation (G β) := hBuImpl.size β V hO
  have hcvImpl := trivSqZeroExt_11 L Ω F t hB hg E.X E.l E.k hcan b S M P hP β V hO
  rw [max_eq_left ((V.valuation_le_one_iff _).2 (hV t)), one_pow] at hcvImpl
  have hl : E.l.sup V.valuation = V.valuation (M.gen E.X β)⁻¹ ^ 3 := by
    rw [map_inv₀, inv_pow]
    exact eq_inv_of_mul_eq_one_left hcvImpl
  have hEqInProof_36 : V.valuation (G β) = V.valuation (M.gen E.X β)⁻¹ ^ n := by
    rw [← map_pow]; exact valuationIdentity_72 k prodEqZero hB pre hG.rangeEqTop hG.aMemB hc
  have hspanImpl := hBuImpl.span β V hO
  have submoduleSpanInProof_52 : ∀ i ∈ d, i.g ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
      {inrLeValuation E.X M P lam β, inrLeValuation E.X M P lam (S.topInProof β)})) := fun i hi => by
    rw [← hspanImpl]
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have hx1 := valuationEqOne_110 hP hV hO
  have hxo : V.valuation (matrixLog M P (S.topInProof β)) ≤ 1 := (V.valuation_le_one_iff _).2 (matrixLogMemV_3 hP hO _ (.inr rfl))
  have evalEvalInProof_15 := valuationIdentity_128 (X := E.X) k hB pre V β
  have hsg : mvPolynomialPolynomial_3 d V = V.valuation (G β) * V.valuation (M.gen E.X β)⁻¹ := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      refine atomBound (LinearMap.snd F _ F) _ ?_ (submoduleSpanInProof_52 i hi)
      rintro _ ⟨g, hg', rfl⟩
      rcases hg' with ⟨j, rfl⟩ | hg'
      · simp
      · rcases hg' with rfl | rfl
        · simp [inrLeValuation, hx1]
        · simp only [inrLeValuation, LinearMap.snd_apply, Prod.smul_snd, smul_eq_mul, mul_one, map_mul, map_div₀, map_inv₀]
          rw [evalEvalInProof_15, div_eq_mul_inv]
          exact mul_le_mul' le_rfl (mul_le_of_le_one_left' hxo)
    · have hu : G β • inrLeValuation E.X M P lam β ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V := by
        rw [hspanImpl]; exact Submodule.subset_span ⟨_, Or.inr (Set.mem_insert _ _), rfl⟩
      have := atomBound (LinearMap.snd F _ F) (mvPolynomialPolynomial_3 d V) ?_ hu
      · simpa [inrLeValuation, hx1] using this
      · intro g hg
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
        exact Finset.le_sup (f := fun i => V.valuation i.g.2) hi
  refine ⟨?_, ?_, ?_⟩
  · rw [hsuImpl, hEqInProof_36, hl, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · rw [hsg, hEqInProof_36, hl, ← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · intro i hi j
    rw [hsuImpl]
    let φ : submoduleAddSubmonoid F ρ →ₗ[F] F := (LinearMap.proj (R := F) (φ := fun _ : Fin ρ => F) j).comp (LinearMap.fst F _ F) - E.prodMemF V j • LinearMap.snd F _ F
    have hφ : ∀ g : submoduleAddSubmonoid F ρ, φ g = g.1 j - g.2 * E.prodMemF V j := fun g => by simp [φ, mul_comm]
    rw [← hφ]
    refine atomBound φ _ ?_ (submoduleSpanInProof_52 i hi)
    rintro _ ⟨g, hg', rfl⟩
    rw [hφ]
    rcases hg' with ⟨j', rfl⟩ | hg'
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero, zero_mul, sub_zero, map_mul]
      refine mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 ?_)
      rw [Pi.single_apply]
      split_ifs
      · exact V.one_mem
      · exact V.zero_mem
    · have key : ∀ β', (β' = β ∨ β' = S.topInProof β) → V.valuation ((G β • inrLeValuation E.X M P lam β').1 j -
          (G β • inrLeValuation E.X M P lam β').2 * E.prodMemF V j) ≤ V.valuation (G β) := fun β' hβ' => by
        have e : (G β • inrLeValuation E.X M P lam β').1 j - (G β • inrLeValuation E.X M P lam β').2 * E.prodMemF V j =
            G β * (matrixLog M P β' / M.gen E.X β' * (lam β' j - E.prodMemF V j)) := by
          simp only [inrLeValuation, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
          ring
        rw [e, map_mul]
        exact mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (matrixLogMemV_2 k prodEqZero hB hP hF hc β' hβ' j))
      rcases hg' with rfl | rfl
      · exact key _ (.inl rfl)
      · exact key _ (.inr rfl)

end ArithmeticCondition_114

theorem lamSubIff : CountConditionCondition_4 := by
  intro k prodEqZero trivSqZeroExt_11 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G c d hF hG hL hBuImpl
  exact ArithmeticCondition_114.subIff_2 k prodEqZero trivSqZeroExt_11 hB hg hE.can hP hF hG hBuImpl

end Arithmetic.Parshin.CanonicalClassInequality
