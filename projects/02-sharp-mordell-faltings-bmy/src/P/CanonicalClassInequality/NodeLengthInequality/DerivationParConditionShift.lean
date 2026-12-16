import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace DerivationParCondition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def shift (a : Derivation ℤ F F) (X : Frame Ω F) (θ : F) : Derivation ℤ F F :=
  a - θ • X.D.restrictScalars ℤ

theorem shiftEqMonomial (a : Derivation ℤ F F) (X : Frame Ω F) (θ f : F) :
    shift a X θ f = a f - θ * X.D f := by
  simp [shift]

def filterInProof_3 (X : Frame Ω F) (e : F) : Derivation ℤ F F := e • X.D.restrictScalars ℤ

theorem filterEqValue (X : Frame Ω F) (e f : F) : filterInProof_3 X e f = e * X.D f := by
  simp [filterInProof_3]

theorem filterIdentity_17 (X : Frame Ω F) (e : F) (c : Ω) : filterInProof_3 X e (algebraMap Ω F c) = 0 := by
  simp [filterEqValue]

theorem shiftEqAlgebraMap_4 (a : Derivation ℤ F F) (X : Frame Ω F) (θ : F) (c : Ω) :
    shift a X θ (algebraMap Ω F c) = a (algebraMap Ω F c) := by
  simp [shiftEqMonomial]

theorem shiftEqZero_3 (a : Derivation ℤ F F) (X : Frame Ω F) {p : F} (hp : X.D p ≠ 0) :
    shift a X (a p / X.D p) p = 0 := by
  rw [shiftEqMonomial, div_mul_cancel₀ _ hp, sub_self]

theorem shiftBound_6 {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F} (hl : RedAlgebraMapMapAlgebraMapOnFunData d a) {b : Valuation Ω ℝ≥0}
    (hd : ∀ c, b (d c) ≤ b c) {w : Valuation F ℝ≥0} (hw : ∀ c, w (algebraMap Ω F c) = b c) (X : Frame Ω F)
    (θ : F) (c : Ω) : w (shift a X θ (algebraMap Ω F c)) ≤ b c := by
  rw [shiftEqAlgebraMap_4, hl c, hw]
  exact hd c

theorem filterBound_16 {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} (X : Frame Ω F) (e : F) (c : Ω) :
    w (filterInProof_3 X e (algebraMap Ω F c)) ≤ b c := by
  rw [filterIdentity_17, map_zero]
  exact zero_le

theorem mapNeZeroAlgebraMapLe {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} (hw : ∀ c, w (algebraMap Ω F c) = b c)
    {p q : F} {c : Ω} (hc0 : c ≠ 0) (hpq : p * q = algebraMap Ω F c) (δ : Derivation ℤ F F)
    (hc : w (δ (algebraMap Ω F c)) ≤ b c) (hp : w (δ p) ≤ w p) : w (δ q) ≤ w q := by
  have h0 : p * q ≠ 0 := by rw [hpq]; exact (map_ne_zero _).2 hc0
  have e : p * δ q = δ (algebraMap Ω F c) - q * δ p := by
    rw [← hpq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have h1 : w p * w (δ q) ≤ w p * w q := by
    rw [← map_mul, e]
    refine (Valuation.map_sub _ _ _).trans (max_le (hc.trans ?_) ?_)
    · rw [← hw, ← hpq, map_mul]
    · rw [map_mul, mul_comm (w p)]
      exact mul_le_mul_right hp _
  exact le_of_mul_le_mul_left h1 (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul h0)))

theorem gNeAlgebraMap {K : Type} [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K] (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl L K) {g : K}
    (h : P.valuationIdentity g = 1) (c : L) : g ≠ algebraMap L K c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, P.valuationEqWithZero] at h
    exact absurd h (by norm_num)
  · rw [hC.ratFunc L K P c hc] at h
    exact absurd h (by norm_num)

theorem parDistinct {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} {b : Valuation Ω ℝ≥0} (hM : ValuationEtaleCoordinatesSlopePar b M) {β : S.endInProof}
    (hn : β ∈ S.rangeBound) : ∃ c : Ω, M.par β ≠ 0 ∧ (M.par β)⁻¹ = M.par (S.topInProof β) * algebraMap Ω F c := by
  obtain ⟨c, hc0, -, hpq⟩ := (hM.par β).2.2 hn
  have h0 : M.par β * M.par (S.topInProof β) ≠ 0 := by rw [hpq]; exact (map_ne_zero _).2 hc0
  refine ⟨c⁻¹, left_ne_zero_of_mul h0, ?_⟩
  rw [map_inv₀, ← hpq, mul_inv, ← mul_assoc, mul_comm (M.par (S.topInProof β)), mul_assoc,
    mul_inv_cancel₀ (right_ne_zero_of_mul h0), mul_one]

omit [Algebra L Ω] in
theorem parEqShift {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (X : Frame Ω F) (a : Derivation ℤ F F) (β : S.endInProof)
    (hD : X.D (M.par β) ≠ 0) (θ : F) :
    (a (M.par β) / X.D (M.par β) - θ) / M.gen X β =
      shift a X θ (M.par β) / (if β ∈ S.rangeBound then M.par β else 1) := by
  rw [EtaleCoordinates.gen, shiftEqMonomial, div_div_eq_mul_div, sub_mul, div_mul_cancel₀ _ hD]

variable [IrreducibleSubmoduleCondition Ω F] {t : Ω}

theorem ratFuncPlaceCondition (hC : CardInjectiveSupportMonomialPrimes) (y : PlaceImpl Ω F) {z : F} (hz : y.valuationIdentity z = 1) (δ : Derivation ℤ F F)
    (e : Derivation ℤ Ω Ω) (he : ∀ c, δ (algebraMap Ω F c) = algebraMap Ω F (e c)) (h : y.oneLeFinrank 0 (δ z))
    {o : F} (ho : y.oneLeFinrank 0 o) : y.oneLeFinrank 0 (δ o) := by
  have hk := (hC.ratFunc_11 Ω F y z δ e hz he).1.2 ((hC.placeCondition_2 Ω F y _).2 h)
  exact (hC.placeCondition_2 Ω F y _).1 (hk o ((hC.placeCondition_2 Ω F y o).2 ho))

theorem signType_2 (k : SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (X : Frame Ω F) (b : FieldPointAbsoluteValueStrictData L t) {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S}
    (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (β : S.endInProof) (δ : Derivation ℤ F F) (hc : ∀ c, M.v β.1 (δ (algebraMap Ω F c)) ≤ b.1 c)
    (hp : M.v β.1 (δ (M.par β)) ≤ 1) (g : F) : M.v β.1 (δ g) ≤ M.v β.1 g := by
  have hG := ((k.model.vertex L Ω F t hB X b S M hM β.1).1 (M.par β) (hM.par β).1.2.1
    (fun c => gNeAlgebraMap k.aevalEqAlgebraMap β.2 (hM.par β).2.1 c)).1
  exact (k.algebraicIndependentIdentity L Ω F t hB b (M.v β.1) (M.par β) hG).2.1 δ hc hp g

theorem topBound_21 (k : SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (X : Frame Ω F) (b : FieldPointAbsoluteValueStrictData L t) {S : FintFieldAlgRedData L}
    {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (β : S.endInProof) (δ : Derivation ℤ F F)
    (hc : ∀ i c, M.v i (δ (algebraMap Ω F c)) ≤ b.1 c) (h1 : M.v β.1 (δ (M.par β)) ≤ 1)
    (h2 : β ∈ S.rangeBound → M.v (S.topInProof β).1 (δ (M.par β)) ≤ M.v (S.topInProof β).1 (M.par β)) {o : F}
    (ho : o ∈ M.idealMvPowerSeries β) : M.v β.1 (δ o) ≤ 1 ∧ M.v (S.topInProof β).1 (δ o) ≤ 1 := by
  refine ⟨(signType_2 k hB X b hM β δ (hc _) h1 o).trans ho.2.1, ?_⟩
  by_cases hn : β ∈ S.rangeBound
  · obtain ⟨c, hc0, -, hpq⟩ := (hM.par β).2.2 hn
    have hq : M.v (S.topInProof β).1 (δ (M.par (S.topInProof β))) ≤ 1 :=
      (mapNeZeroAlgebraMapLe (hM.ext _) hc0 hpq δ (hc _ c) (h2 hn)).trans (hM.par (S.topInProof β)).1.2.1
    exact (signType_2 k hB X b hM (S.topInProof β) δ (hc _) hq o).trans ho.2.2
  · have e : S.topInProof β = β := S.rangeBoundIffTop.1 hn
    rw [e]
    exact (signType_2 k hB X b hM β δ (hc _) h1 o).trans ho.2.1

theorem valuationIdentityEqOne_13 (k : SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (X : Frame Ω F) (b : FieldPointAbsoluteValueStrictData L t) {S : FintFieldAlgRedData L}
    {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (β : S.endInProof) {x : PlaceImpl Ω F} (hx : M.Over x β) :
    x.valuationIdentity (M.par β - algebraMap Ω F (x.val (M.par β))) = 1 :=
  ((k.model.coord L Ω F t hB X b S M hM β).1 x hx).2

theorem parNeZero_2 (k : SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (X : Frame Ω F) (b : FieldPointAbsoluteValueStrictData L t) {S : FintFieldAlgRedData L}
    {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (β : S.endInProof) : X.D (M.par β) ≠ 0 := by
  obtain ⟨x, hx⟩ := (k.submoduleMembership_2 hB X hM).hitImpl β
  have h := X.valueNeZero_19 k.aevalEqAlgebraMap.ratFunc k.aevalEqAlgebraMap.frameCondition k.aevalEqAlgebraMap.derivationCondition x
    (valuationIdentityEqOne_13 k hB X b hM β hx)
  simpa using h

theorem shiftLeOne_4 (k : SchemeBranchSmoothCurveIntegralData) (hB : ElimInrCondition L t) (X : Frame Ω F) (b : FieldPointAbsoluteValueStrictData L t) {S : FintFieldAlgRedData L}
    {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (a : Derivation ℤ F F) :
    ∃ f, ∀ i, M.v i (shift a X f (M.z i)) ≤ 1 := by
  have hz : ∀ i, X.D (M.z i) ≠ 0 := fun i => (k.model.vertex L Ω F t hB X b S M hM i).2.2
  have hw : ∀ i, M.v i (X.D (M.z i)) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hz i)
  have := S.pos
  let s : ℝ≥0 := Finset.univ.inf' Finset.univ_nonempty fun i => (M.v i (X.D (M.z i)))⁻¹
  have hs : 0 < s := (Finset.lt_inf'_iff _).2 fun i _ => inv_pos.2 (zero_lt_iff.2 (hw i))
  have hM' := k.submoduleMembership_2 hB X hM
  obtain ⟨f, hf⟩ := k.approx L Ω F b.1 (k.scaleInProof_2 hB b) S.ι M.v hM.inj (fun i => ⟨hM.ext i, hM'.group i⟩)
    (fun i => a (M.z i) / X.D (M.z i)) s hs
  refine ⟨f, fun i => ?_⟩
  have e : shift a X f (M.z i) = X.D (M.z i) * (a (M.z i) / X.D (M.z i) - f) := by
    rw [shiftEqMonomial, mul_sub, mul_div_cancel₀ _ (hz i)]
    ring
  rw [e, map_mul, Valuation.map_sub_swap]
  calc M.v i (X.D (M.z i)) * M.v i (f - a (M.z i) / X.D (M.z i))
      ≤ M.v i (X.D (M.z i)) * s := mul_le_mul_right (hf i).le _
    _ ≤ M.v i (X.D (M.z i)) * (M.v i (X.D (M.z i)))⁻¹ :=
      mul_le_mul_right (Finset.inf'_le _ (Finset.mem_univ i)) _
    _ = 1 := mul_inv_cancel₀ (hw i)

end DerivationParCondition

open DerivationParCondition in
theorem spanCondition_4 : SpanCondition_2 := by
  intro k _ L Ω F _ _ _ _ _ _ t hB X b S M hM d a hl hd
  have hsh : ∀ θ i c, M.v i (shift a X θ (algebraMap Ω F c)) ≤ b.1 c :=
    fun θ i c => shiftBound_6 hl hd (hM.ext i) X θ c
  have halImpl : ∀ e i c, M.v i (filterInProof_3 X e (algebraMap Ω F c)) ≤ b.1 c := fun e i c => filterBound_16 X e c
  have hD : ∀ β, X.D (M.par β) ≠ 0 := parNeZero_2 k hB X b hM
  refine ⟨?_, fun β => ⟨?_, ?_⟩⟩
  · obtain ⟨f, hf⟩ := shiftLeOne_4 k hB X b hM a
    have key : ∀ i g, M.v i (shift a X f g) ≤ M.v i g := fun i g =>
      (k.algebraicIndependentIdentity L Ω F t hB b (M.v i) (M.z i) (k.model.vertex L Ω F t hB X b S M hM i).2.1).2.1 _
        (hsh f i) (hf i) g
    refine ⟨f, fun β => ?_⟩
    rw [parEqShift M X a β (hD β)]
    have fin : ∀ i, M.v i (M.par β) ≤ 1 →
        M.v i (shift a X f (M.par β) / (if β ∈ S.rangeBound then M.par β else 1)) ≤ 1 := by
      intro i hi
      split_ifs with hn
      · obtain ⟨c, hp0, -⟩ := parDistinct hM hn
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hp0))).2 (key i _)
      · rw [div_one]
        exact (key i _).trans hi
    exact ⟨fin _ (hM.par β).1.2.1, fin _ (hM.par β).1.2.2⟩
  · intro y hy
    have hz : y.valuationIdentity y.aevalIff_4 = 1 := y.evalIdentity_6 k.aevalEqAlgebraMap.ratFunc_3
    have hDz : X.D y.aevalIff_4 ≠ 0 :=
      X.valueNeZero_19 k.aevalEqAlgebraMap.ratFunc k.aevalEqAlgebraMap.frameCondition k.aevalEqAlgebraMap.derivationCondition y hz
    have hk : y.oneLeFinrank 0 (shift a X (a y.aevalIff_4 / X.D y.aevalIff_4) (M.par β)) :=
      ratFuncPlaceCondition k.aevalEqAlgebraMap y hz _ d (fun c => by rw [shiftEqAlgebraMap_4, hl])
        (by rw [shiftEqZero_3 a X hDz]; exact y.inlInProof_5 0) ((hM.par β).1.1 y hy)
    rw [← neg_sub, neg_div, parEqShift M X a β (hD β)]
    apply y.unfoldMapNeg k.aevalEqAlgebraMap.unfoldVAdd
    split_ifs with hn
    · obtain ⟨c, -, hinv⟩ := parDistinct hM hn
      have hq : y.oneLeFinrank 0 (M.par (S.topInProof β)) := (hM.par (S.topInProof β)).1.1 y (M.overIff.2 hy)
      rw [div_eq_mul_inv, hinv]
      simpa only [add_zero] using
        y.algebraMapInProof_3 k.aevalEqAlgebraMap.unfoldVAdd hk (y.algebraMapInProof_3 k.aevalEqAlgebraMap.unfoldVAdd hq (y.algebraMapInProof_4 k.aevalEqAlgebraMap.ratFunc c))
    · rwa [div_one]
  · intro o ho
    have hAdjoinMembership := hD β
    have hplImpl : ∀ (δ : Derivation ℤ F F) (e : Derivation ℤ Ω Ω),
        (∀ c, δ (algebraMap Ω F c) = algebraMap Ω F (e c)) →
        (∀ x, M.Over x β → x.oneLeFinrank 0 (δ (M.par β))) → ∀ x, M.Over x β → x.oneLeFinrank 0 (δ o) := by
      intro δ e he h x hx
      refine ratFuncPlaceCondition k.aevalEqAlgebraMap x (valuationIdentityEqOne_13 k hB X b hM β hx) δ e he ?_ (ho.1 x hx)
      rw [map_sub, he]
      exact x.subEqAddNeg k.aevalEqAlgebraMap.unfoldVAdd k.aevalEqAlgebraMap.addValuationWithTop (h x hx) (x.algebraMapInProof_4 k.aevalEqAlgebraMap.ratFunc _)
    have hg : filterInProof_3 X (M.gen X β) (M.par β) = if β ∈ S.rangeBound then M.par β else 1 := by
      rw [filterEqValue, EtaleCoordinates.gen, div_mul_cancel₀ _ hAdjoinMembership]
    rw [← shiftEqMonomial, ← filterEqValue]
    refine ⟨⟨hplImpl _ d (fun c => by rw [shiftEqAlgebraMap_4, hl])
        (fun x _ => by rw [shiftEqZero_3 a X hAdjoinMembership]; exact x.inlInProof_5 0),
      topBound_21 k hB X b hM β _ (hsh _) (by rw [shiftEqZero_3 a X hAdjoinMembership, map_zero]; exact zero_le_one)
        (fun _ => by rw [shiftEqZero_3 a X hAdjoinMembership, map_zero]; exact zero_le) ho⟩,
      ⟨hplImpl _ 0 (fun c => by rw [filterIdentity_17]; simp) (fun x hx => ?_),
      topBound_21 k hB X b hM β _ (halImpl _) ?_ (fun hn => by rw [hg]; simp [hn]) ho⟩⟩
    · rw [hg]
      split_ifs
      · exact (hM.par β).1.1 x hx
      · simpa using x.algebraMapInProof_4 k.aevalEqAlgebraMap.ratFunc (1 : Ω)
    · rw [hg]
      split_ifs
      · exact (hM.par β).1.2.1
      · simp

end Arithmetic.Parshin.CanonicalClassInequality
