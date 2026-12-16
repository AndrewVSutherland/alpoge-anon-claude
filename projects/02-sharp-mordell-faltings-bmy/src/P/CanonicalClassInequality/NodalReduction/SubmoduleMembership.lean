import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace submoduleMembership_67

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
  {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S}

theorem overIff_2 (x : PlaceImpl Ω F) (β : S.endInProof) : M.Over x (S.topInProof β) ↔ M.Over x β := by
  unfold EtaleCoordinates.Over
  rw [S.hTopIdentity]
  exact or_comm

theorem topIdentity_4 (β : S.endInProof) : M.idealMvPowerSeries (S.topInProof β) = M.idealMvPowerSeries β := by
  ext a
  simp only [EtaleCoordinates.idealMvPowerSeries, Set.mem_ofPred_eq, overIff_2, S.hTopIdentity]
  tauto

theorem maximalIdealEqLog (k : SchemeBranchSmoothCurveIntegralData) (i : S.ι) : Nonempty (PlaceImpl L (S.K i)) := by
  have := k.aevalEqAlgebraMap.ratFunc_8 L (S.K i)
  infer_instance

theorem valuationEqOne_27 {w : Valuation F ℝ≥0} {a : F} (ha : a ≠ 0) (h1 : w a ≤ 1) (h2 : w a⁻¹ ≤ 1) :
    w a = 1 := by
  rw [map_inv₀] at h2
  have hNeInProof : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w a * (w a)⁻¹ := (mul_inv_cancel₀ hNeInProof).symm
    _ ≤ w a * 1 := by gcongr
    _ = w a := mul_one _

theorem valuationIdentityEqZero_8 (k : SchemeBranchSmoothCurveIntegralData) {β : S.endInProof} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.idealMvPowerSeries β) (h2 : a⁻¹ ∈ M.idealMvPowerSeries β)
    (x : PlaceImpl Ω F) (hx : M.Over x β) : x.valuationIdentity a = 0 := by
  have e1 := h1.1 x hx
  have e2 := h2.1 x hx
  rw [x.valuationIdentityIff ha] at e1
  rw [x.valuationIdentityIff (inv_ne_zero ha), x.orderIdentity k.aevalEqAlgebraMap.unfoldVAdd ha] at e2
  omega

theorem topDistinct_7 {G : S.endInProof → F} (hG : TopSizeFinModelData M G) (β : S.endInProof) :
    G (S.topInProof β) / G β ≠ 0 ∧ G (S.topInProof β) / G β ∈ M.idealMvPowerSeries β ∧ (G (S.topInProof β) / G β)⁻¹ ∈ M.idealMvPowerSeries β ∧
      G (S.topInProof β) = G β * (G (S.topInProof β) / G β) := by
  refine ⟨div_ne_zero (hG.ne _) (hG.ne _), hG.topInProof β, ?_, (mul_div_cancel₀ _ (hG.ne β)).symm⟩
  have h := hG.topInProof (S.topInProof β)
  rw [S.hTopIdentity, topIdentity_4] at h
  rwa [inv_div]

theorem valuationIdentityIdentity_72 (k : SchemeBranchSmoothCurveIntegralData) {G : S.endInProof → F} (hG : TopSizeFinModelData M G) {x : PlaceImpl Ω F} {β : S.endInProof}
    (hx : M.Over x β) : x.valuationIdentity (G (M.sp x)) = x.valuationIdentity (G β) := by
  rcases hx with h | h
  · rw [h]
  · obtain ⟨hu0, hu1, hu2, hu⟩ := topDistinct_7 hG β
    rw [h, hu, k.aevalEqAlgebraMap.unfoldVAdd Ω F x _ _ (hG.ne β) hu0,
      valuationIdentityEqZero_8 k hu0 hu1 hu2 x (Or.inr h), add_zero]

theorem valuationIdentityIdentity_120 {G : S.endInProof → F} (hG : TopSizeFinModelData M G) (x : PlaceImpl Ω F) :
    hdivImpl M G x = -x.valuationIdentity (G (M.sp x)) := by
  unfold hdivImpl
  rw [EqnLocallyOpensToBaseData.wittVectorIdentity_3]
  exact hG.fin.subset fun y hy => by simpa using hy

theorem sizePlaceEq {G : S.endInProof → F} (hG : TopSizeFinModelData M G) (i : S.ι) (P : PlaceImpl L (S.K i)) :
    arithmeticInProof_21 M G i = M.v i (G ⟨i, P⟩) := by
  have h : (fun P' => M.v i (G ⟨i, P'⟩)) = fun _ => M.v i (G ⟨i, P⟩) :=
    funext fun P' => hG.size i P' P
  have : Nonempty (PlaceImpl L (S.K i)) := ⟨P⟩
  show iSup _ = _
  rw [h, ciSup_const]

theorem arithmeticIdentity_30 {G : S.endInProof → F} (hG : TopSizeFinModelData M G) (β : S.endInProof) : arithmeticInProof_21 M G β.1 = M.v β.1 (G β) :=
  sizePlaceEq hG β.1 β.2

theorem topIdentity_73 {G : S.endInProof → F} (hG : TopSizeFinModelData M G) (β : S.endInProof) :
    arithmeticInProof_21 M G (S.topInProof β).1 = M.v (S.topInProof β).1 (G β) := by
  obtain ⟨hu0, hu1, hu2, hu⟩ := topDistinct_7 hG β
  rw [arithmeticIdentity_30 hG (S.topInProof β), hu, map_mul, valuationEqOne_27 hu0 hu1.2.2 hu2.2.2, mul_one]

theorem valueNeZero_649 (k : SchemeBranchSmoothCurveIntegralData) {G : S.endInProof → F} (hG : TopSizeFinModelData M G) (i : S.ι) : arithmeticInProof_21 M G i ≠ 0 := by
  obtain ⟨P⟩ := maximalIdealEqLog k (S := S) i
  rw [sizePlaceEq hG i P]
  exact (Valuation.ne_zero_iff _).mpr (hG.ne _)

theorem idealEqZero_2 (k : SchemeBranchSmoothCurveIntegralData) {t : Ω} (ht : ElimInrCondition L t) {b : FieldPointAbsoluteValueStrictData L t} (hM : ValuationEtaleCoordinatesSlopePar b.1 M)
    {G : S.endInProof → F} (hG : TopSizeFinModelData M G) {β : S.endInProof} (hβ : β ∉ S.rangeBound)
    (hs : ∀ x : PlaceImpl Ω F, x.valuationIdentity (G (M.sp x)) ≠ 0 → M.sp x ≠ β) : M.idealInProof Ω β (G β) = 0 := by
  have h := k.valuationIdentity_5 ht hM β (hG.ne β)
  rw [if_neg hβ, add_zero] at h
  rw [← h]
  have ihInProof_2 : S.topInProof β = β := by
    by_contra hNeInProof
    exact hβ (by simp [FintFieldAlgRedData.rangeBound, hNeInProof])
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  rw [finsum_eq_if]
  split_ifs with hx
  swap
  · rfl
  have hx' : M.sp x = β := by
    rcases hx with h' | h'
    · exact h'
    · rwa [ihInProof_2] at h'
  by_contra hNeInProof
  exact hs x (by rwa [hx']) hx'

theorem placeMembership {T : Set S.endInProof} (hT : T.Finite) (i : S.ι) :
    {P : PlaceImpl L (S.K i) | (⟨i, P⟩ : S.endInProof) ∈ T}.Finite :=
  Set.Finite.of_finite_image (f := fun P => (⟨i, P⟩ : S.endInProof))
    (hT.subset (by rintro _ ⟨P, hP, rfl⟩; exact hP)) (fun P _ Q _ h => by simpa using h)

theorem idealIdentity_72 (k : SchemeBranchSmoothCurveIntegralData) {t : Ω} (ht : ElimInrCondition L t) {b : FieldPointAbsoluteValueStrictData L t} (hM : ValuationEtaleCoordinatesSlopePar b.1 M)
    {G : S.endInProof → F} (hG : TopSizeFinModelData M G) (i : S.ι) (P : PlaceImpl L (S.K i)) :
    wittVectorIdeal M G i P = -M.idealInProof Ω ⟨i, P⟩ (G ⟨i, P⟩) := by
  unfold wittVectorIdeal
  rw [EqnLocallyOpensToBaseData.wittVectorIdentity_3]
  refine ((placeMembership S.rangeBound.finite_toSet i).union (placeMembership (hG.fin.image M.sp) i)).subset
    fun Q hQ => ?_
  simp only [Function.mem_support, ne_eq, neg_eq_zero] at hQ
  by_contra hno
  simp only [Set.mem_union, Finset.mem_coe, Set.mem_image, Set.mem_ofPred_eq,
    not_or, not_exists, not_and] at hno
  exact hQ (idealEqZero_2 k ht hM hG hno.1 fun x hx hspImpl => hno.2 x hx hspImpl)

theorem idealIdentity_91 (k : SchemeBranchSmoothCurveIntegralData) {t : Ω} (ht : ElimInrCondition L t) {b : FieldPointAbsoluteValueStrictData L t} (hM : ValuationEtaleCoordinatesSlopePar b.1 M)
    {G : S.endInProof → F} (hG : TopSizeFinModelData M G) (β : S.endInProof) : wittVectorIdeal M G β.1 β.2 = -M.idealInProof Ω β (G β) :=
  idealIdentity_72 k ht hM hG β.1 β.2

theorem idealEqZero_4 (k : SchemeBranchSmoothCurveIntegralData) {t : Ω} (ht : ElimInrCondition L t) {b : FieldPointAbsoluteValueStrictData L t} (X : Frame Ω F)
    (hM : ValuationEtaleCoordinatesSlopePar b.1 M) (hR : CharZeroDerivationCondition) {γ : S.endInProof} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.idealMvPowerSeries γ)
    (h2 : a⁻¹ ∈ M.idealMvPowerSeries γ) : M.idealInProof Ω γ a = 0 := by
  have hV := k.scaleInProof ht hM
  have hvImpl : M.v γ.1 a = 1 := valuationEqOne_27 ha h1.2.1 h2.2.1
  have hr := (hR L Ω F t ht X b S M hM).2 γ
  have g1 := ((hr.1 a).mp (hr.2.2.2 a h1).1).2
  have g2 := ((hr.1 a⁻¹).mp (hr.2.2.2 a⁻¹ h2).1).2
  have hred : M.red γ.1 a ≠ 0 := fun h0 => by
    have h3 := (hM.polynomialIdentityEqZero γ.1 a h1.2.1).mp h0
    rw [hvImpl] at h3
    exact lt_irrefl _ h3
  rw [hV.inv γ.1 a hvImpl] at g2
  rw [hV.qEqIdeal γ a 1 (by rw [one_smul]; exact hvImpl), one_smul]
  rw [γ.2.valuationIdentityIff hred] at g1
  rw [γ.2.valuationIdentityIff (inv_ne_zero hred), γ.2.orderIdentity k.aevalEqAlgebraMap.unfoldVAdd hred] at g2
  omega

theorem univSupIff_2 (k : SchemeBranchSmoothCurveIntegralData) {G : S.endInProof → F} (hG : TopSizeFinModelData M G) (φ : F) :
    φ ∈ arithmeticInProof_51 M G ↔ φ ∈ pImpl Ω (hdivImpl M G) ∧ univSup_3 M G φ ≤ 1 := by
  have hn : univSup_3 M G φ ≤ 1 ↔ ∀ i, M.v i φ ≤ arithmeticInProof_21 M G i := by
    unfold univSup_3
    rw [Finset.sup_le_iff]
    simp only [Finset.mem_univ, true_imp_iff]
    exact forall_congr' fun i => div_le_one₀ (pos_iff_ne_zero.mpr (valueNeZero_649 k hG i))
  have hq : ∀ (i : S.ι) (g : F), g ≠ 0 → (M.v i (φ / g) ≤ 1 ↔ M.v i φ ≤ M.v i g) :=
    fun i g hg => by
      rw [map_div₀]
      exact div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hg))
  have ho : ∀ (x : PlaceImpl Ω F) (g : F), g ≠ 0 → (x.oneLeFinrank 0 (φ / g) ↔ x.oneLeFinrank (x.valuationIdentity g) φ) :=
    fun x g hg => by
      by_cases h0 : φ = 0
      · subst h0
        simp [PlaceImpl.oneLeFinrank]
      · rw [x.valuationIdentityIff (div_ne_zero h0 hg), x.valuationIdentityIff h0, x.valuationIdentityIdentity_2 k.aevalEqAlgebraMap.unfoldVAdd h0 hg]
        omega
  rw [k.aevalEqAlgebraMap.placeCondition Ω F, hn]
  constructor
  · intro h
    refine ⟨fun x => ?_, fun i => ?_⟩
    · rw [valuationIdentityIdentity_120 hG, neg_neg]
      exact (ho x _ (hG.ne _)).mp ((h (M.sp x)).1 x (Or.inl rfl))
    · obtain ⟨P⟩ := maximalIdealEqLog k (S := S) i
      rw [sizePlaceEq hG i P]
      exact (hq i _ (hG.ne _)).mp (h ⟨i, P⟩).2.1
  · rintro ⟨h1, h2⟩ β
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · have h3 := h1 x
      rw [valuationIdentityIdentity_120 hG, neg_neg, valuationIdentityIdentity_72 k hG hx] at h3
      exact (ho x _ (hG.ne _)).mpr h3
    · exact (hq _ _ (hG.ne _)).mpr (arithmeticIdentity_30 hG β ▸ h2 β.1)
    · exact (hq _ _ (hG.ne _)).mpr (topIdentity_73 hG β ▸ h2 (S.topInProof β).1)

theorem weierstrassPIdentity {X : Frame Ω F} {b : Valuation Ω ℝ≥0} (k : SchemeBranchSmoothCurveIntegralData) (hMod : IdealMvPolynomialCutMoveData X b M)
    {G : S.endInProof → F} (hG : TopSizeFinModelData M G) (W : Submodule Ω F) (hW : Module.Finite Ω W) :
    PeriodPairMatrixPrimData b (univSup_3 M G) W := by
  have hc : ∀ i, ∃ c : Ω, arithmeticInProof_21 M G i = b c := fun i => by
    obtain ⟨P⟩ := maximalIdealEqLog k (S := S) i
    rw [sizePlaceEq hG i P]
    exact hMod.group i _
  choose c hc using hc
  have hc0 : ∀ i, c i ≠ 0 := fun i h => valueNeZero_649 k hG i (by rw [hc i, h, map_zero])
  let s : S.ι → F := fun i => algebraMap Ω F (c i)⁻¹
  have hs : s ≠ 0 := fun h => by
    have h3 := congrFun h S.pos.some
    simp [s, hc0] at h3
  convert hMod.dim s W hs hW using 1
  funext q
  unfold univSup_3
  congr 1
  funext i
  simp only [s, map_mul, hMod.ext, map_inv₀, hc i, div_eq_mul_inv]

end submoduleMembership_67

theorem submoduleMembership_67 : IdealConditionEndConditionCondition_2 := by
  intro k hR L Ω F _ _ _ _ _ _ t ht X b S M hM G hG
  have hV := k.scaleInProof ht hM
  refine ⟨fun x β hx => ?_, fun β => ?_, fun i => submoduleMembership_67.valueNeZero_649 k hG i,
    fun φ => submoduleMembership_67.univSupIff_2 k hG φ, fun c φ => ?_,
    fun W hW => submoduleMembership_67.weierstrassPIdentity k (k.submoduleMembership_2 ht X hM) hG W hW⟩
  · rw [submoduleMembership_67.valuationIdentityIdentity_120 hG, submoduleMembership_67.valuationIdentityIdentity_72 k hG hx]
  · obtain ⟨hu0, hu1, hu2, hu⟩ := submoduleMembership_67.topDistinct_7 hG β
    refine ⟨submoduleMembership_67.idealIdentity_91 k ht hM hG β, ?_, submoduleMembership_67.arithmeticIdentity_30 hG β, submoduleMembership_67.topIdentity_73 hG β⟩
    have hPlaceIdentity_3 : G (S.topInProof β) / G β ∈ M.idealMvPowerSeries (S.topInProof β) := by rw [submoduleMembership_67.topIdentity_4]; exact hu1
    have hMulInvIdentity : (G (S.topInProof β) / G β)⁻¹ ∈ M.idealMvPowerSeries (S.topInProof β) := by rw [submoduleMembership_67.topIdentity_4]; exact hu2
    rw [submoduleMembership_67.idealIdentity_91 k ht hM hG (S.topInProof β), hu, hV.mulEqAdd_3 _ _ _ (hG.ne β) hu0,
      submoduleMembership_67.idealEqZero_4 k ht X hM hR hu0 hPlaceIdentity_3 hMulInvIdentity, add_zero]
  · unfold univSup_3
    rw [NNReal.mul_finset_sup]
    congr 1
    funext i
    rw [hV.smul, mul_div_assoc]

end Arithmetic.Parshin.NodalReduction
