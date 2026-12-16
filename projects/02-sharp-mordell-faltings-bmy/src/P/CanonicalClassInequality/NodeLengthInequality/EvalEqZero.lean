import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.IndepCondition

open Module Arithmetic.FunctionFieldCurves
open scoped Classical Matrix


variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

theorem heightOneSpectrumStrictBound_2 (hC : CardInjectiveSupportMonomialPrimes) (f : F) : {P : PlaceImpl Ω F | ¬P.oneLeFinrank 0 f}.Finite := by
  by_cases hf : f = 0
  · simp [hf, PlaceImpl.oneLeFinrank]
  · exact (hC.ratFunc_4 Ω F f hf).subset fun P hP h0 => hP (Or.inr h0.ge)

omit [IrreducibleSubmoduleCondition Ω F] in
theorem algebraMapDistinct_12 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro h
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem valueEqZero_625 (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl Ω F) {z : F} (hz : P.valuationIdentity z = 1) {i : ℤ} (hi : 1 ≤ i) :
    P.aevalEqZero_4 z i 1 = 0 := by
  have h := (hC.ratFunc_21 Ω F P z 1 0 0 (i + 1) (fun j => if j = 0 then 1 else 0) hz
    (P.inlInProof_5 0) (by omega) ?_).2 i (by simp; omega)
  · simpa [show i ≠ 0 by omega] using h
  · simp [apply_ite, ite_mul]
    omega

theorem valuationIdentityEqOne_9 (hC : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (P : PlaceImpl Ω F) (hx : P.oneLeFinrank 0 X.x) (hK : X.K P = 0) :
    P.valuationIdentity (X.x - algebraMap Ω F (P.val X.x)) = 1 := by
  set z' := X.x - algebraMap Ω F (P.val X.x) with hz'
  have hz0Impl : z' ≠ 0 := sub_ne_zero.2 (algebraMapDistinct_12 X _)
  have h1 : 1 ≤ P.valuationIdentity z' := (P.algebraMapInProof_11 hC hx).resolve_left hz0Impl
  by_contra hNeInProof
  have hz : P.valuationIdentity P.aevalIff_4 = 1 := P.evalIdentity_6 hC.ratFunc_3
  obtain ⟨hByIdentity_321, hValuationIdentity_8⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hz
  have hDz : P.valuationIdentity (X.D P.aevalIff_4) = 0 := by omega
  obtain ⟨-, hexpImpl⟩ := hC.ratFunc_11 Ω F P P.aevalIff_4 (X.D.restrictScalars ℤ) 0 hz (fun c => by simp)
  have e := hexpImpl z' (P.valuationIdentity z' - 1)
  have hD1 : (X.D.restrictScalars ℤ) z' = 1 := by simp [z', X.hD]
  rw [hD1, valueEqZero_625 hC P hz (by omega)] at e
  simp only [Derivation.coe_restrictScalars, hDz, Derivation.zero_apply, zero_add] at e
  have hI : Finset.Icc (0 : ℤ) (P.valuationIdentity z' - 1 + 1 - P.valuationIdentity z') = {0} := by
    rw [show P.valuationIdentity z' - 1 + 1 - P.valuationIdentity z' = 0 by ring]
    rfl
  rw [hI, Finset.sum_singleton] at e
  have c1 := (hC.ratFunc_17 Ω F P P.aevalIff_4 (X.D P.aevalIff_4) hz hByIdentity_321).2
  have c2 := (hC.ratFunc_17 Ω F P P.aevalIff_4 z' hz hz0Impl).2
  rw [hDz] at c1
  have c3Impl : ((P.valuationIdentity z' - 1 - 0 + 1 : ℤ) : Ω) ≠ 0 := by
    have := IrreducibleSubmoduleCondition.charZeroInProof (k := Ω) (F := F)
    rw [show P.valuationIdentity z' - 1 - 0 + 1 = P.valuationIdentity z' by ring]
    exact_mod_cast (show P.valuationIdentity z' ≠ 0 by omega)
  rw [show P.valuationIdentity z' - 1 - 0 + 1 = P.valuationIdentity z' by ring] at e c3Impl
  exact mul_ne_zero (mul_ne_zero c1 c3Impl) c2 e.symm

theorem injectiveLeMul (hC : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : RedAlgebraMapMapAlgebraMapOnFunData d a) : ∃ B : Finset (PlaceImpl Ω F), ∀ P, P ∉ B → P.oneLeFinrank 0 (a P.aevalIff_4) := by
  refine ⟨(heightOneSpectrumStrictBound_2 hC X.x).toFinset ∪ (heightOneSpectrumStrictBound_2 hC (a X.x)).toFinset ∪ X.K.support, fun P hP => ?_⟩
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.mem_support_iff, not_or,
    not_not] at hP
  obtain ⟨⟨hx, hax⟩, hK⟩ := hP
  have hz := valuationIdentityEqOne_9 hC X P hx hK
  obtain ⟨edgeInProof_6, -⟩ := hC.ratFunc_11 Ω F P _ a d hz ha
  have hmem : a (X.x - algebraMap Ω F (P.val X.x)) ∈ P.R := by
    rw [map_sub, ha, hC.placeCondition_2]
    exact P.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop hax (P.algebraMapInProof_4 hC.ratFunc _)
  have hparImpl : P.aevalIff_4 ∈ P.R :=
    (hC.placeCondition_2 Ω F P _).2 (Or.inr (by rw [P.evalIdentity_6 hC.ratFunc_3]; omega))
  exact (hC.placeCondition_2 Ω F P _).1 (edgeInProof_6.2 hmem _ hparImpl)


def toFunFinrankBound_2 (hC : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (P : PlaceImpl Ω F) : F →ₗ[Ω] Ω where
  toFun := X.finrankBound P
  map_add' f g := (hC.ratFunc_13 Ω F X P f g 0).1
  map_smul' c f := by
    rw [Algebra.smul_def, (hC.ratFunc_13 Ω F X P f 0 c).2, smul_eq_mul, RingHom.id_apply]

theorem finrankBoundIdentity_60 (hC : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (P : PlaceImpl Ω F) (f : F) : toFunFinrankBound_2 hC X P f = X.finrankBound P f :=
  rfl

def evalEqZero (hC : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (S : Finset (PlaceImpl Ω F)) : F →ₗ[Ω] Dual Ω (X.R 2 0) :=
  LinearMap.mk₂ Ω (fun h (q : X.R 2 0) => ∑ P ∈ S, toFunFinrankBound_2 hC X P (h * q))
    (fun h h' q => by simp [add_mul, Finset.sum_add_distrib])
    (fun c h q => by simp [Finset.mul_sum])
    (fun h q q' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c h q => by simp [Finset.mul_sum])

theorem depIdentity_33 (hC : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (S : Finset (PlaceImpl Ω F)) (h : F) (q : X.R 2 0) :
    evalEqZero hC X S h q = ∑ P ∈ S, X.finrankBound P (h * q) :=
  rfl

theorem aevalIff_51 (hC : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (P : PlaceImpl Ω F) {u : F} (hu : P.oneLeFinrank 0 u) :
    P.oneLeFinrank (X.K P) (u / X.D P.aevalIff_4) := by
  obtain ⟨hD0, hK⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P (P.evalIdentity_6 hC.ratFunc_3)
  have hi : P.oneLeFinrank (X.K P) (X.D P.aevalIff_4)⁻¹ := Or.inr (by rw [P.orderIdentity hC.unfoldVAdd hD0]; omega)
  simpa [div_eq_mul_inv] using P.algebraMapInProof_3 hC.unfoldVAdd hu hi

theorem finrankBoundNeZero_2 (hC : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) (S : Finset (PlaceImpl Ω F)) {P : PlaceImpl Ω F} (hP : P ∈ S)
    {q : F} (hq : q ≠ 0) : ∃ h, ∑ Q ∈ S, X.finrankBound Q (h * q) ≠ 0 := by
  have hM := hC.unfoldVAdd
  set z := P.aevalIff_4
  have hz : P.valuationIdentity z = 1 := P.evalIdentity_6 hC.ratFunc_3
  have hz0Impl : z ≠ 0 := P.aevalIffNeZero hC.ratFunc_3
  obtain ⟨hD0, hK⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hz
  set m : ℤ := -X.K P - 1 - P.valuationIdentity q
  obtain ⟨h, hh⟩ := hC.placeCondition_5 Ω F S (fun Q => if Q = P then z ^ m else 0)
    (fun Q => if Q = P then m + 1 else -X.K Q - Q.valuationIdentity q)
  refine ⟨h, ?_⟩
  have hPowNeZpowNeZero : z ^ m ≠ 0 := zpow_ne_zero _ hz0Impl
  have hzmImpl : P.valuationIdentity (z ^ m) = m := by rw [P.valuationIdentityIdentity hM hz0Impl, hz, mul_one]
  have hRenameIdentity_2 : P.valuationIdentity h = m := by
    have e := hh P hP
    simp only [ite_true] at e
    have hsum : z ^ m + (h - z ^ m) = h := by ring
    rcases e with e | e
    · rw [sub_eq_zero] at e
      rw [e, hzmImpl]
    · rw [← hsum, P.valuationIdentityIdentity_9 hC hPowNeZpowNeZero (by omega), hzmImpl]
  have listHeightLog : h ≠ 0 := by
    intro e
    rw [e, PlaceImpl.valuationEqWithZero] at hRenameIdentity_2
    rcases hh P hP with e' | e'
    · simp only [ite_true, e, zero_sub, neg_eq_zero] at e'
      exact hPowNeZpowNeZero e'
    · simp only [ite_true, e, zero_sub, P.valuationIdentityIdentity_6 hM, hzmImpl] at e'
      omega
  rw [Finset.sum_eq_single P]
  · have hg : P.oneLeFinrank (-X.K P - 1) (h * q) := Or.inr (by rw [hM Ω F P h q listHeightLog hq, hRenameIdentity_2]; omega)
    rw [hC.ratFunc_18 Ω F X P z (h * q) hz hg]
    have hNeInProof : h * q * z / X.D z ≠ 0 := by
      simp [listHeightLog, hq, hz0Impl, hD0]
    have hordImpl : P.valuationIdentity (h * q * z / X.D z) = 0 := by
      rw [P.valuationIdentityIdentity_2 hM (by simp [listHeightLog, hq, hz0Impl]) hD0, hM Ω F P _ _ (mul_ne_zero listHeightLog hq) hz0Impl,
        hM Ω F P h q listHeightLog hq, hRenameIdentity_2, hz]
      omega
    exact (P.valuationIdentityIff_2 hC hNeInProof (Or.inr hordImpl.ge)).2 hordImpl
  · intro Q hQ hQP
    apply hC.ratFunc_16 Ω F X Q
    have e := hh Q hQ
    simp only [hQP, ite_false, sub_zero] at e
    have := Q.algebraMapInProof_3 hM e (Or.inr le_rfl : Q.oneLeFinrank (Q.valuationIdentity q) q)
    exact Q.leTransInProof (le_of_eq (by ring)) this
  · intro h'
    exact absurd hP h'

theorem elimEqQ (hC : CardInjectiveSupportMonomialPrimes) (X : Frame Ω F) [FiniteDimensional Ω (X.R 2 0)] (S : Finset (PlaceImpl Ω F))
    {P : PlaceImpl Ω F} (hP : P ∈ S) : LinearMap.range (evalEqZero hC X S) = ⊤ := by
  have hW : (LinearMap.range (evalEqZero hC X S)).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Submodule.mem_dualCoannihilator] at hq
    rw [Submodule.mem_bot]
    by_contra h0
    obtain ⟨h, hh⟩ := finrankBoundNeZero_2 hC X S hP (q := (q : F)) (by simpa using h0)
    exact hh (hq _ ⟨h, rfl⟩)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range (evalEqZero hC X S)), hW,
    Submodule.dualAnnihilator_bot]

end Arithmetic.Parshin.CanonicalClassInequality.IndepCondition

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module Arithmetic.FunctionFieldCurves IndepCondition
open scoped Classical Matrix

theorem hliftMulIdentity : IndepConditionBoundedDegreeCondition := by
  intro k prodEqZero L Ω F _ _ _ _ _ _ t hB hg C r ξ d a hd1Impl algebraMapInProof_150 hlift mulIdentity_8
  have hC : CardInjectiveSupportMonomialPrimes := k.aevalEqAlgebraMap
  have hM := hC.unfoldVAdd
  set X := C.X with hX
  have : FiniteDimensional Ω (X.R 2 0) := hC.ratFunc_5 Ω F _
  set bas := Module.finBasis Ω (X.R 2 0)
  set η : Fin (finrank Ω (X.R 2 0)) → F := fun j => (bas j : F) with hη
  obtain ⟨-, θ, hθ, -⟩ := k.pairing Ω F X
  set κ : Fin (finrank Ω (X.R 2 0)) → Ω := fun j => flipCondition X a (η j) with hκ
  have sinInProof_6 : ∀ j, κ j = θ d (bas j) := fun j => hθ d a hlift (bas j)
  set S := (heightOneSpectrumStrictBound_2 (Ω := Ω) hC X.x).toFinset with hSdef
  have hS : ∀ P : PlaceImpl Ω F, P ∈ S ↔ X.x ∉ P.R := fun P => by
    rw [hSdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hC.placeCondition_2]
  obtain ⟨P₀, hP₀⟩ : ∃ P, P ∈ S := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := hC.ratFunc_15 Ω F X.x fun P => by
      have := h P
      rwa [hS, not_not, hC.placeCondition_2] at this
    exact algebraMapDistinct_12 X c hc
  have hcoord : ∀ i, ∃ h, evalEqZero hC X S h = bas.coord i := fun i => by
    have : bas.coord i ∈ LinearMap.range (evalEqZero hC X S) := by
      rw [elimEqQ hC X S hP₀]
      exact Submodule.mem_top
    exact this
  choose h hh using hcoord
  obtain ⟨B, topInProof_63⟩ := injectiveLeMul hC X hlift
  set T := S ∪ B with hT
  set hFInProof_5 : ValuationSubring F → Fin (finrank Ω (X.R 2 0)) → F := fun V j => if X.x ∈ V then 0 else h j
    with basInProof_3
  set g : PlaceImpl Ω F → F := fun P => a P.aevalIff_4 / X.D P.aevalIff_4 - ∑ j, κ j • hFInProof_5 P.R j with hg'
  have hzeroImpl : ∀ P j, P ∉ S → hFInProof_5 P.R j = 0 := fun P j hP => by
    rw [hS, not_not] at hP
    simp [hFInProof_5, hP]
  have hon : ∀ P j, P ∈ S → hFInProof_5 P.R j = h j := fun P j hP => by
    rw [hS] at hP
    simp [hFInProof_5, hP]
  have hSpanGtWithLp : ∀ q ∈ X.R 1 (-(-X.K)), ∑ P ∈ T, X.finrankBound P (g P * q) = 0 := by
    intro q hq
    have hR : X.R 1 (-(-X.K)) = X.R 2 0 := by
      simp only [Frame.R]
      congr 1
      abel
    rw [hR] at hq
    set q' : X.R 2 0 := ⟨q, hq⟩
    have hPowEqLeTrans_60 : ∀ P : PlaceImpl Ω F, P.oneLeFinrank (-(2 * X.K P)) q := fun P => by
      have := (hC.placeCondition Ω F _ q).1 hq P
      simpa using this
    have hsplit : ∀ P, X.finrankBound P (g P * q) = X.finrankBound P (q * a P.aevalIff_4 / X.D P.aevalIff_4) -
        ∑ j, κ j * X.finrankBound P (hFInProof_5 P.R j * q) := fun P => by
      rw [← finrankBoundIdentity_60 hC, ← finrankBoundIdentity_60 hC]
      have : g P * q = q * a P.aevalIff_4 / X.D P.aevalIff_4 - ∑ j, κ j • (hFInProof_5 P.R j * q) := by
        simp only [g, sub_mul, Finset.sum_mul, smul_mul_assoc]
        ring
      rw [this, map_sub, map_sum]
      simp [finrankBoundIdentity_60]
    simp only [hsplit, Finset.sum_sub_distrib]
    have hA : ∑ P ∈ T, X.finrankBound P (q * a P.aevalIff_4 / X.D P.aevalIff_4) = flipCondition X a q := by
      rw [flipCondition, finsum_eq_sum_of_support_subset _ (s := T)]
      intro P hP
      by_contra hPdimT
      apply hP
      apply hC.ratFunc_16 Ω F X P
      have h1 := P.algebraMapInProof_3 hM (hPowEqLeTrans_60 P) (aevalIff_51 hC X P (topInProof_63 P fun hb => hPdimT (Finset.mem_union_right _ hb)))
      rw [mul_div_assoc]
      exact P.leTransInProof (le_of_eq (by ring)) h1
    have hB' : ∑ P ∈ T, ∑ j, κ j * X.finrankBound P (hFInProof_5 P.R j * q) = ∑ j, κ j * bas.repr q' j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := B)) fun P _ hP => by
        rw [hzeroImpl P j hP, zero_mul, ← finrankBoundIdentity_60 hC, map_zero]]
      rw [Finset.sum_congr rfl fun P hP => by rw [hon P j hP]]
      rw [← Module.Basis.coord_apply, ← hh j, depIdentity_33]
    rw [hA, hB', show (q : F) = (q' : F) from rfl, hθ d a hlift q']
    have e1 : θ d q' = ∑ j, bas.repr q' j * κ j := by
      conv_lhs => rw [← bas.sum_repr q']
      simp only [map_sum, map_smul, smul_eq_mul, ← sinInProof_6]
    rw [e1, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨f, hAlgebraMapEqAeval_2, hMemValuationSubringIff⟩ := (hC.dualInProof_7 Ω F X (-X.K) T g).2 hSpanGtWithLp
  set a' : Derivation ℤ F F := a - f • X.D.restrictScalars ℤ with ha'
  have hlift' : RedAlgebraMapMapAlgebraMapOnFunData d a' := fun c => by simp [a', hlift c]
  have hκ' : ∀ q : X.R 2 0, flipCondition X a' q = flipCondition X a q := fun q => by rw [hθ d a' hlift', hθ d a hlift]
  obtain ⟨k₀, hk₀⟩ := prodEqZero.redInProof_6 L Ω t hB F (C.ν 3) (C.X.R 3 0) (k.toLexInProof_2 L Ω F t hB hg C 3 (by norm_num)).1
  obtain ⟨A, hA⟩ := hk₀ k₀ le_rfl
  refine ⟨finrank Ω (X.R 2 0), ⟨X, a', h, κ, fun i j => ξ i (η j), A, k₀⟩, η, rfl,
    ⟨?_, ?_, ?_, ⟨d, hd1Impl, algebraMapInProof_150, hlift'⟩, fun j => (hκ' (bas j)).symm, ?_, fun _ _ => rfl, hA⟩, ?_⟩
  ·
    have : Set.range η = (X.R 2 0).subtype '' Set.range bas := Set.range_comp _ _
    rw [this, Submodule.span_image, bas.span_eq, Submodule.map_top, Submodule.range_subtype]
  · exact bas.linearIndependent.map' (X.R 2 0).subtype (Submodule.ker_subtype _)
  ·
    intro i j
    show ∑ᶠ y : PlaceImpl Ω F, X.finrankBound y (hFInProof_5 y.R i * η j) = _
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · rw [Finset.sum_congr rfl fun P hP => by rw [hon P i hP], ← depIdentity_33 hC X S (h i) (bas j), hh i,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp [eq_comm]
    · intro P hP
      by_contra errInProof_14
      apply hP
      simp [hzeroImpl P i errInProof_14, ← finrankBoundIdentity_60 hC]
  ·
    intro y
    obtain ⟨hD0, -⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 y (y.evalIdentity_6 hC.ratFunc_3)
    have he : a' y.aevalIff_4 / X.D y.aevalIff_4 - ∑ j, κ j • (if X.x ∈ y.R then 0 else h j) = g y - f := by
      simp only [a', g, hFInProof_5, Derivation.coe_sub, Pi.sub_apply, Derivation.coe_smul, Pi.smul_apply,
        Derivation.coe_restrictScalars, smul_eq_mul]
      field_simp
      ring
    show y.oneLeFinrank (X.K y) (a' y.aevalIff_4 / X.D y.aevalIff_4 - ∑ j, κ j • (if X.x ∈ y.R then 0 else h j))
    rw [he]
    by_cases hy : y ∈ T
    · have := y.unfoldMapNeg hM (hAlgebraMapEqAeval_2 y hy)
      simpa using this
    · have hyS : y ∉ S := fun h' => hy (Finset.mem_union_left _ h')
      have hyBImpl : y ∉ B := fun h' => hy (Finset.mem_union_right _ h')
      have hgy : g y = a y.aevalIff_4 / X.D y.aevalIff_4 := by simp [g, hzeroImpl y _ hyS]
      have hf := hMemValuationSubringIff y hy
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at hf
      rw [hgy]
      exact y.subEqAddNeg hM hC.addValuationWithTop (aevalIff_51 hC X y (topInProof_63 y hyBImpl)) hf
  ·
    intro v hvImpl
    set q' : X.R 2 0 := ∑ j, v j • bas j
    have hξ : ∀ i, ξ i (q' : F) = 0 := fun i => by
      have e := congrFun hvImpl i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at e
      rw [← e]
      simp only [q', Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul, η]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have e := mulIdentity_8 (q' : F) q'.2 hξ
    rw [hθ d a hlift q'] at e
    simp only [q', map_sum, map_smul, smul_eq_mul, ← sinInProof_6] at e
    show ∑ j, κ j * v j = 0
    rw [← e]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Arithmetic.Parshin.CanonicalClassInequality
