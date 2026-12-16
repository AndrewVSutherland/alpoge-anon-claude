import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace algebraMapInl

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def intermediateFieldGt (S : FintFieldAlgRedData L) (I : Set S.ι) (hI : I.Nonempty) : FintFieldAlgRedData L where
  ι := I
  fint := Fintype.ofFinite _
  K i := S.K i.1
  field i := S.field i.1
  alg i := S.alg i.1
  aevalEqAlgebraMap i := S.aevalEqAlgebraMap i.1
  X i := S.X i.1
  topInProof := id
  pos := hI.to_subtype
  hTopIdentity _ := rfl
  fin := by simp
  other _ h := absurd rfl h

def matrixGt_13 {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (I : Set S.ι) (hI : I.Nonempty) : ValuationRedRedData F (intermediateFieldGt S I hI) :=
  ⟨fun i => M.v i.1, fun i => M.red i.1, fun i => M.z i.1⟩

theorem matrixGt_71 {b : Valuation Ω ℝ≥0} {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S}
    (h : ValuationAlgebraMapInjRedData b M.toValuationRedRedData) (I : Set S.ι) (hI : I.Nonempty) : ValuationAlgebraMapInjRedData b (matrixGt_13 M I hI) where
  ext i c := h.ext i.1 c
  inj _ _ e := Subtype.ext (h.inj e)
  polynomialIdentityIdentity_2 i := h.polynomialIdentityIdentity_2 i.1
  polynomialIdentityIdentity i := h.polynomialIdentityIdentity i.1
  polynomialIdentityEqAlgebraMap i := h.polynomialIdentityEqAlgebraMap i.1
  polynomialIdentityEqZero i := h.polynomialIdentityEqZero i.1
  hRedEqY i := h.hRedEqY i.1
  frame i := h.frame i.1

def supIdentity {S : FintFieldAlgRedData L} (I : Set S.ι) (hI : I.Nonempty) (σ : (intermediateFieldGt S I hI).endInProof) : S.endInProof := ⟨σ.1.1, σ.2⟩

theorem injectiveSupIdentity {S : FintFieldAlgRedData L} (I : Set S.ι) (hI : I.Nonempty) :
    Function.Injective (supIdentity I hI) := by
  rintro ⟨⟨i, hi⟩, P⟩ ⟨⟨i', hi'⟩, P'⟩ h
  simp only [supIdentity] at h
  obtain ⟨rfl, h⟩ := h
  try cases h
  rfl

theorem toFinsetIdentity_7 {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (hC : CardInjectiveSupportMonomialPrimes)
    {g : K} (hg : g ≠ 0) :
    (evalLePow k g).sumMax = ∑ x ∈ (hC.ratFunc_4 k K g hg).toFinset, max 0 (-x.valuationIdentity g) := by
  unfold EqnLocallyOpensToBaseData.sumMax Finsupp.sum
  have hs : (evalLePow k g).support = (hC.ratFunc_4 k K g hg).toFinset := by
    ext x
    simp [Finsupp.mem_support_iff, valuationIdentityIdentity_4 hC.ratFunc_4 hg]
  rw [hs]
  exact Finset.sum_congr rfl fun x _ => by rw [valuationIdentityIdentity_4 hC.ratFunc_4 hg]

theorem sumLeL {α γ : Type} [DecidableEq γ] (T : Finset α) (e : α → γ)
    (he : Function.Injective e) (y : γ)
    (p : Prop) [Decidable p] (v : ℤ) (hvImpl : 0 ≤ v) :
    ∑ σ ∈ T, (if y = e σ ∧ p then v else 0) ≤ if p then v else 0 := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  by_cases hp : p
  · rw [if_pos hp]
    have h1 : (T.filter fun σ => y = e σ ∧ p).card ≤ 1 := Finset.card_le_one.2 fun a ha a' ha' =>
      he ((Finset.mem_filter.1 ha).2.1.symm.trans (Finset.mem_filter.1 ha').2.1)
    have h2 : ((T.filter fun σ => y = e σ ∧ p).card : ℤ) ≤ 1 := by exact_mod_cast h1
    calc ((T.filter fun σ => y = e σ ∧ p).card : ℤ) * v ≤ 1 * v :=
          mul_le_mul_of_nonneg_right h2 hvImpl
      _ = v := one_mul v
  · simp [hp]

theorem subIff_67 {b : Valuation Ω ℝ≥0} (hb : ValuationCharCharZeroOffDiagData L b) (hG : NodalReduction.ValuationConditionValuationCondition_2)
    (w : Valuation F ℝ≥0) (u : F) (l : L) : ContinuousOnPtsCondition b w ((u - coeffEqSupport Ω l)⁻¹) ↔ ContinuousOnPtsCondition b w u := by
  have hl : b (-(algebraMap L Ω l)) ≤ 1 := by rw [Valuation.map_neg]; exact hb.logBound_5 l
  have hl' : b (algebraMap L Ω l) ≤ 1 := hb.logBound_5 l
  constructor
  · intro h
    have h1 := ((hG L Ω F b hb w _).2 h).2.1
    rw [inv_inv] at h1
    have h2 := ((hG L Ω F b hb w _).2 h1).2.2.2 1 (algebraMap L Ω l) (by simp) hl'
    simpa [coeffEqSupport] using h2
  · intro h
    have h2 := ((hG L Ω F b hb w _).2 h).2.2.2 1 (-(algebraMap L Ω l)) (by simp) hl
    have h3 := ((hG L Ω F b hb w _).2 h2).2.1
    convert h3 using 2
    simp [coeffEqSupport, sub_eq_add_neg]

end algebraMapInl

namespace algebraMapInl

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem tNeAlgebraMap (k : SchemeBranchSmoothCurveIntegralData) (hR : CharZeroDerivationCondition) [IrreducibleSubmoduleCondition Ω F] {t : Ω} (ht : ElimInrCondition L t) (X : Frame Ω F)
    (b : FieldPointAbsoluteValueStrictData L t) {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b.1 M) {u : F}
    (hu : ∀ w, ContinuousOnPtsCondition b.1 w u → ∃ i, M.v i = w) (hc : ∀ c : Ω, u ≠ algebraMap Ω F c)
    (β : S.endInProof) : u ∈ M.idealMvPowerSeries β ∨ u⁻¹ ∈ M.idealMvPowerSeries β := by
  have hC : CardInjectiveSupportMonomialPrimes := k.aevalEqAlgebraMap
  have hb : ValuationCharCharZeroOffDiagData L b.1 := k.scaleInProof_2 ht b
  have hV : ValuationAlgebraMapInjRedData b.1 M.toValuationRedRedData := hM.toValuationAlgebraMapInjRedData
  have hMod : IdealMvPolynomialCutMoveData X b.1 M := k.submoduleMembership_2 ht X hM
  have hK := k.scaleInProof ht hM
  let I : Set S.ι := {i | ContinuousOnPtsCondition b.1 (M.v i) u}
  have hI : I.Nonempty := by
    obtain ⟨n, v, -, hvImpl⟩ := k.heightInProof_6 L Ω F b.1 hb u (NodalReduction.transcendentalInProof_4 hc)
      (hC.sumMax Ω F u hc).1
    have h0 := (hvImpl (v 0)).2 ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := hu (v 0) h0
    exact ⟨i, show ContinuousOnPtsCondition b.1 (M.v i) u by rw [hi]; exact h0⟩
  let normLeN : S.ι → L := fun i => if h : ∃ l' : L, M.v i (u - coeffEqSupport Ω l') < 1 then h.choose else 0
  let supportLeLog : Finset L := (insert β (insert (S.topInProof β) S.rangeBound)).image (fun γ => M.ev γ u) ∪
    Finset.univ.image normLeN
  have := hb.infiniteInProof
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset supportLeLog
  have hul : u - coeffEqSupport Ω l ≠ 0 := fun h => hc (algebraMap L Ω l) (sub_eq_zero.1 h)
  have hl1Impl : ∀ i, M.v i (coeffEqSupport Ω l) ≤ 1 := fun i => by rw [hV.ext]; exact hb.logBound_5 l
  have hFInProof_4 : ∀ i ∈ I, M.v i (u - coeffEqSupport Ω l) = 1 := by
    intro i hi
    rw [(hi (algebraMap L Ω l)).2]
    exact max_eq_left (hb.logBound_5 l)
  have hvf : ∀ i, M.v i (u - coeffEqSupport Ω l)⁻¹ ≤ 1 := by
    intro i
    rw [map_inv₀]
    apply inv_le_one_of_one_le₀
    by_cases hi : i ∈ I
    · rw [hFInProof_4 i hi]
    · have hn := (k.heightInProof_12 L Ω F b.1 hb (M.v i) u).1 (hV.ext i)
      have hi' : ¬(M.v i u ≤ 1 ∧ ∀ l' : L, ¬M.v i (u - coeffEqSupport Ω l') < 1) := by
        rw [← hn]; exact hi
      by_cases h1 : M.v i u ≤ 1
      · have h2 : ∃ l' : L, M.v i (u - coeffEqSupport Ω l') < 1 := by
          by_contra h3
          push Not at h3
          exact hi' ⟨h1, fun l' => not_lt.2 (h3 l')⟩
        have hli : l ≠ normLeN i := fun e =>
          hl (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, e.symm⟩))
        have hell : M.v i (u - coeffEqSupport Ω (normLeN i)) < 1 := by
          simp only [normLeN, dif_pos h2]
          exact h2.choose_spec
        have e1 : u - coeffEqSupport Ω l = (u - coeffEqSupport Ω (normLeN i)) + coeffEqSupport Ω (normLeN i - l) := by
          simp only [coeffEqSupport, map_sub]
          ring
        have e2 : M.v i (coeffEqSupport Ω (normLeN i - l)) = 1 := by
          rw [hV.ext]
          exact hb.const _ (sub_ne_zero.2 hli.symm)
        rw [e1, Valuation.map_add_eq_of_lt_right _ (by rw [e2]; exact hell), e2]
      · push Not at h1
        have e2 : M.v i (coeffEqSupport Ω l) < M.v i u := lt_of_le_of_lt (hl1Impl i) h1
        rw [Valuation.map_sub_eq_of_lt_left _ e2]
        exact h1.le
  set f : F := (u - coeffEqSupport Ω l)⁻¹ with hfdefImpl
  have rEqZero : f ≠ 0 := inv_ne_zero hul
  have hHfdefIdentity : ∀ i ∈ I, M.v i f = 1 := fun i hi => by rw [hfdefImpl, map_inv₀, hFInProof_4 i hi, inv_one]
  have valuationWithZero_4 : ∀ i ∈ I, ∀ P : PlaceImpl L (S.K i), P.valuationIdentity (M.red i f) < 0 → M.ev ⟨i, P⟩ u = l := by
    intro i hi P hP
    have hu1 : M.v i u ≤ 1 := le_of_eq (ContinuousOnPtsCondition.oneIdentity_21 (show ContinuousOnPtsCondition b.1 (M.v i) u from hi))
    have hrs : M.red i (u - coeffEqSupport Ω l) = M.red i u - algebraMap L (S.K i) l := by
      rw [hV.redIdentity hu1 (hl1Impl i), hV.polynomialIdentityEqAlgebraMap]
    have hNeInProof : M.red i (u - coeffEqSupport Ω l) ≠ 0 := (hV.redIff (le_of_eq (hFInProof_4 i hi))).1 (hFInProof_4 i hi)
    rw [hfdefImpl, hV.redIdentity_2 (hFInProof_4 i hi), P.orderIdentity hC.unfoldVAdd hNeInProof, hrs] at hP
    rw [hrs] at hNeInProof
    have hgeImpl : P.oneLeFinrank 1 (M.red i u - algebraMap L (S.K i) l) := Or.inr (by omega)
    exact P.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hgeImpl
  have hgood : ∀ i ∈ I, ∀ P : PlaceImpl L (S.K i), P.valuationIdentity (M.red i f) < 0 →
      (⟨i, P⟩ : S.endInProof) ∉ S.rangeBound ∧ (⟨i, P⟩ : S.endInProof) ≠ β ∧ (⟨i, P⟩ : S.endInProof) ≠ S.topInProof β := by
    intro i hi P hP
    have e := valuationWithZero_4 i hi P hP
    have hinImpl : ∀ γ ∈ insert β (insert (S.topInProof β) S.rangeBound), M.ev γ u ≠ l := fun γ hγ e' =>
      hl (Finset.mem_union_left _ (Finset.mem_image.2 ⟨γ, hγ, e'⟩))
    refine ⟨fun h => hinImpl _ (by simp [h]) e, fun h => hinImpl _ (by simp [h]) e,
      fun h => hinImpl _ (by simp [h]) e⟩
  let Z := (hC.ratFunc_4 Ω F f rEqZero).toFinset
  have hcnt : ∀ i ∈ I, ∀ P : PlaceImpl L (S.K i), P.valuationIdentity (M.red i f) < 0 →
      P.valuationIdentity (M.red i f) = ∑ x ∈ Z, if M.sp x = ⟨i, P⟩ then x.valuationIdentity f else 0 := by
    intro i hi P hP
    obtain ⟨hn, -, -⟩ := hgood i hi P hP
    have h1 := k.valuationIdentity_5 ht hM ⟨i, P⟩ rEqZero
    rw [if_neg hn, add_zero] at h1
    have h2 := hK.qEqIdeal ⟨i, P⟩ f 1 (by rw [one_smul]; exact hHfdefIdentity i hi)
    rw [one_smul] at h2
    have ihInProof_2 : S.topInProof ⟨i, P⟩ = ⟨i, P⟩ := S.rangeBoundIffTop.1 hn
    have h3 : M.logLeFinrank ⟨i, P⟩ f = ∑ x ∈ Z, if M.Over x ⟨i, P⟩ then x.valuationIdentity f else 0 :=
      M.toFinsetIdentity hC _ rEqZero
    have h4 : P.valuationIdentity (M.red i f) = M.logLeFinrank ⟨i, P⟩ f := by
      unfold EtaleCoordinates.logLeFinrank
      rw [h1, h2]
    rw [h4, h3]
    exact Finset.sum_congr rfl fun x _ => by simp only [EtaleCoordinates.Over, ihInProof_2, or_self]
  have hbound : ∀ i ∈ I, ∀ P : PlaceImpl L (S.K i), max 0 (-P.valuationIdentity (M.red i f)) ≤
      ∑ x ∈ Z, if M.sp x = ⟨i, P⟩ ∧ ¬M.Over x β then max 0 (-x.valuationIdentity f) else 0 := by
    intro i hi P
    by_cases hP : P.valuationIdentity (M.red i f) < 0
    · rw [max_eq_right (by omega), hcnt i hi P hP, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨-, h1, h2⟩ := hgood i hi P hP
      by_cases hx : M.sp x = ⟨i, P⟩
      · have hnb : ¬M.Over x β := by
          rintro (e | e)
          · exact h1 (hx.symm.trans e)
          · exact h2 (hx.symm.trans e)
        rw [if_pos hx, if_pos ⟨hx, hnb⟩]
        exact le_max_right _ _
      · rw [if_neg hx, if_neg (fun h => hx h.1), neg_zero]
    · rw [max_eq_left (by omega)]
      exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp
  have hReplicateEqBy : GroundBasisCondition b.1 (matrixGt_13 M I hI).v f := by
    intro w
    rw [subIff_67 hb k.heightInProof_12 w u l]
    constructor
    · intro hw
      obtain ⟨i, hi⟩ := hu w hw
      exact ⟨⟨i, show ContinuousOnPtsCondition b.1 (M.v i) u by rw [hi]; exact hw⟩, hi⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  have hdegImpl := k.heightInProof_15 L Ω F b.1 (intermediateFieldGt S I hI) (matrixGt_13 M I hI) hb (matrixGt_71 hV I hI) f hReplicateEqBy
  have hMatrixGtDistinct : ∀ i : (intermediateFieldGt S I hI).ι, (matrixGt_13 M I hI).red i f ≠ 0 := fun i =>
    (hV.redIff (le_of_eq (hHfdefIdentity i.1 i.2))).1 (hHfdefIdentity i.1 i.2)
  let T := (Finset.univ : Finset (intermediateFieldGt S I hI).ι).sigma fun i =>
    (hC.ratFunc_4 L ((intermediateFieldGt S I hI).K i) ((matrixGt_13 M I hI).red i f) (hMatrixGtDistinct i)).toFinset
  have hsum : ∑ x ∈ Z, max 0 (-x.valuationIdentity f) ≤
      ∑ x ∈ Z, if ¬M.Over x β then max 0 (-x.valuationIdentity f) else 0 := by
    rw [← toFinsetIdentity_7 hC rEqZero, hdegImpl]
    calc ∑ i : (intermediateFieldGt S I hI).ι, (evalLePow L ((matrixGt_13 M I hI).red i f)).sumMax
        ≤ ∑ σ ∈ T, ∑ x ∈ Z,
            if M.sp x = supIdentity I hI σ ∧ ¬M.Over x β then max 0 (-x.valuationIdentity f) else 0 := by
          rw [Finset.sum_sigma]
          apply Finset.sum_le_sum
          intro i _
          rw [toFinsetIdentity_7 hC (hMatrixGtDistinct i)]
          exact Finset.sum_le_sum fun P _ => hbound i.1 i.2 P
      _ = ∑ x ∈ Z, ∑ σ ∈ T,
            if M.sp x = supIdentity I hI σ ∧ ¬M.Over x β then max 0 (-x.valuationIdentity f) else 0 := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun x _ =>
          sumLeL T (supIdentity I hI) (injectiveSupIdentity I hI) (M.sp x) (¬M.Over x β)
            (max 0 (-x.valuationIdentity f)) (le_max_left _ _)
  have hnp : ∀ x, M.Over x β → x.oneLeFinrank 0 f := by
    intro x hx
    have hsplit : ∑ y ∈ Z, max 0 (-y.valuationIdentity f) = ∑ y ∈ Z, ((if M.Over y β then max 0 (-y.valuationIdentity f) else 0)
        + if ¬M.Over y β then max 0 (-y.valuationIdentity f) else 0) :=
      Finset.sum_congr rfl fun y _ => by by_cases h : M.Over y β <;> simp [h]
    rw [hsplit, Finset.sum_add_distrib] at hsum
    have hnn : ∀ y ∈ Z, 0 ≤ if M.Over y β then max 0 (-y.valuationIdentity f) else 0 := fun y _ => by
      split_ifs <;> simp
    have key := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm (by linarith) (Finset.sum_nonneg hnn))
    by_cases hxZImpl : x ∈ Z
    · have hz := key x hxZImpl
      rw [if_pos hx] at hz
      exact Or.inr (by omega)
    · have : x.valuationIdentity f = 0 := by simpa [Z] using hxZImpl
      exact Or.inr (by omega)
  have hFMemO : f ∈ M.idealMvPowerSeries β := ⟨hnp, hvf _, hvf _⟩
  obtain ⟨-, -, -, hunit⟩ := (hR L Ω F t ht X b S M hM).2 β
  obtain ⟨-, -, -, logHeightLeFinrank⟩ := hunit f hFMemO
  have hclImpl : coeffEqSupport Ω l ∈ M.idealMvPowerSeries β := M.algebraMapMembership_3 hC hV β (hb.logBound_5 l)
  by_cases h0 : M.ev β f = 0
  · right
    have hAddIdentity_191 : 1 + coeffEqSupport Ω l * f ∈ M.idealMvPowerSeries β :=
      (M.ring hC β).add_mem (M.ring hC β).one_mem ((M.ring hC β).mul_mem hclImpl hFMemO)
    obtain ⟨-, -, -, hMvPolynomialIdentity_3⟩ := hunit _ hAddIdentity_191
    have hMvPolynomialIdentity_12 : M.ev β (1 + coeffEqSupport Ω l * f) = 1 := by
      have hr : M.red β.1 (1 + coeffEqSupport Ω l * f) =
          1 + algebraMap L (S.K β.1) l * M.red β.1 f := by
        rw [hV.polynomialIdentityIdentity_2 _ _ _ (by simp)
          (by rw [Valuation.map_mul]; exact mul_le_one' (hl1Impl _) (hvf _)),
          hV.polynomialIdentityIdentity _ _ _ (hl1Impl _) (hvf _), hV.polynomialIdentityEqAlgebraMap, hV.redEqOne]
      have hgeImpl := (hMod.value β f hFMemO).1
      have h1r : β.2.oneLeFinrank 1 (M.red β.1 f) := (β.2.iffAlgebraMap hC hgeImpl).1 h0
      have h2 : β.2.oneLeFinrank 1 (M.red β.1 (1 + coeffEqSupport Ω l * f) - algebraMap L (S.K β.1) 1) := by
        rw [hr, map_one, add_sub_cancel_left]
        simpa using β.2.algebraMapInProof_3 hC.unfoldVAdd (β.2.algebraMapInProof_4 hC.ratFunc l) h1r
      exact β.2.aevalEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 h2
    have hinv := (hMvPolynomialIdentity_3.1 (by rw [hMvPolynomialIdentity_12]; exact one_ne_zero)).2
    have hu0 : u ≠ 0 := fun h => hc 0 (by rw [h, map_zero])
    have e : u⁻¹ = f * (1 + coeffEqSupport Ω l * f)⁻¹ := by
      have h1 : (u - coeffEqSupport Ω l) * f = 1 := mul_inv_cancel₀ hul
      have e1 : 1 + coeffEqSupport Ω l * f = u * f := by linear_combination -h1
      rw [e1, mul_inv, mul_left_comm, mul_inv_cancel₀ rEqZero, mul_one]
    rw [e]
    exact (M.ring hC β).mul_mem hFMemO hinv
  · left
    have hinv := (logHeightLeFinrank.1 h0).2
    rw [hfdefImpl, inv_inv] at hinv
    have e : u = (u - coeffEqSupport Ω l) + coeffEqSupport Ω l := by ring
    rw [e]
    exact (M.ring hC β).add_mem hinv hclImpl

end algebraMapInl

theorem algebraMapInl : ReadConditionCondition_5 := by
  intro k hR L Ω F _ _ _ _ _ _ t ht X b S M hM u hu β
  have hC : CardInjectiveSupportMonomialPrimes := k.aevalEqAlgebraMap
  have hV : ValuationAlgebraMapInjRedData b.1 M.toValuationRedRedData := hM.toValuationAlgebraMapInjRedData
  by_cases hc : ∃ c : Ω, u = algebraMap Ω F c
  · obtain ⟨c, rfl⟩ := hc
    by_cases h1 : b.1 c ≤ 1
    · exact Or.inl (M.algebraMapMembership_3 hC hV β h1)
    · right
      rw [← map_inv₀]
      apply M.algebraMapMembership_3 hC hV β
      rw [map_inv₀]
      push Not at h1
      exact inv_le_one_of_one_le₀ h1.le
  push Not at hc
  exact algebraMapInl.tNeAlgebraMap k hR ht X b hM hu hc β

end Arithmetic.Parshin.NodalReduction
