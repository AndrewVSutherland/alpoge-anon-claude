import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace CastMatrixCondition

section PlaceImpl

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F)
include hC

theorem valuationIdentityEqZero_12 {a : F} (ha : P.oneLeFinrank 0 a) (hvImpl : P.val a ≠ 0) : a ≠ 0 ∧ P.valuationIdentity a = 0 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hvImpl ((P.iffAlgebraMap hC ha).mpr (Or.inl rfl))
  exact ⟨ha0, (P.valuationIdentityIff_2 hC ha0 ha).mp hvImpl⟩

theorem algebraMapHa {a a' : F} (ha : P.oneLeFinrank 0 a) (ha' : P.oneLeFinrank 0 a') : P.oneLeFinrank 0 (a * a') := by
  simpa using P.algebraMapInProof_3 hC.unfoldVAdd ha ha'

theorem algebraMapEqAdd_2 {x x' a1 a2 : F} (e : k) (hx : P.oneLeFinrank 0 x) (hx' : P.oneLeFinrank 0 x') (h1 : P.oneLeFinrank 0 a1)
    (h2 : P.oneLeFinrank 0 a2) :
    P.val (algebraMap k F e + x * a1 + x' * a2) = e + P.val x * P.val a1 + P.val x' * P.val a2 := by
  have hA := hC.addValuationWithTop k F P 0
  have g1 := algebraMapHa hC P hx h1
  have g2 := algebraMapHa hC P hx' h2
  have ge := P.algebraMapInProof_4 hC.ratFunc e
  rw [P.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (hA _ _ ge g1) g2,
    P.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 ge g1,
    P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2,
    P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hx h1,
    P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hx' h2]

theorem valuationIdentityIdentity_121 {x x' : F} {r : k} (hx : P.oneLeFinrank 0 x) (hxx : x * x' = algebraMap k F (r ^ 2))
    (hr : r ≠ 0) (hvImpl : P.val x ≠ 0) (hsub : P.valuationIdentity (x - algebraMap k F (P.val x)) = 1) :
    P.valuationIdentity (x - x') = if P.val x = r ∨ P.val x = -r then 1 else 0 := by
  have : CharZero k := IrreducibleSubmoduleCondition.charZeroInProof (F := F)
  obtain ⟨hx0, hxo⟩ := valuationIdentityEqZero_12 hC P hx hvImpl
  have hgeImpl : ∀ s : k, P.oneLeFinrank 0 (x - algebraMap k F s) := fun s =>
    P.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop hx (P.algebraMapInProof_4 hC.ratFunc s)
  have hvalImpl : ∀ s : k, P.val (x - algebraMap k F s) = P.val x - s := fun s => by
    rw [P.valuationBound_11 hC hx (P.algebraMapInProof_4 hC.ratFunc s),
      P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]
  have hordImpl : ∀ s : k, P.valuationIdentity (x - algebraMap k F s) = if P.val x = s then 1 else 0 := by
    intro s
    split_ifs with h
    · rw [← h]
      exact hsub
    · exact (valuationIdentityEqZero_12 hC P (hgeImpl s) (by rw [hvalImpl]; exact sub_ne_zero.mpr h)).2
  have hNeInProof : ∀ s : k, x - algebraMap k F s ≠ 0 := by
    intro s h
    by_cases hs : P.val x = s
    · have h1 := hordImpl s
      rw [ite_eq_left hs, h, P.valuationEqWithZero] at h1
      exact absurd h1 (by norm_num)
    · exact (valuationIdentityEqZero_12 hC P (hgeImpl s) (by rw [hvalImpl]; exact sub_ne_zero.mpr hs)).1 h
  have hprodImpl : x * (x - x') = (x - algebraMap k F r) * (x - algebraMap k F (-r)) := by
    rw [mul_sub, hxx, map_neg, map_pow]
    ring
  have hdiff : x - x' ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprodImpl
    exact mul_ne_zero (hNeInProof r) (hNeInProof (-r)) hprodImpl.symm
  have key := congrArg P.valuationIdentity hprodImpl
  rw [hC.unfoldVAdd k F P _ _ hx0 hdiff, hC.unfoldVAdd k F P _ _ (hNeInProof r) (hNeInProof (-r)), hxo, hordImpl, hordImpl,
    zero_add] at key
  rw [key]
  have hrrImpl : r ≠ -r := by
    intro h
    apply hr
    have h2 : (2 : k) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  by_cases h1 : P.val x = r <;> by_cases h2 : P.val x = -r
  · exact absurd (h1.symm.trans h2) hrrImpl
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (Or.inl h1)]
    norm_num
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2)]
    norm_num
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (not_or.mpr ⟨h1, h2⟩)]
    norm_num

theorem isLocalRingIffValuation_2 (X : Frame k F) {x x' a : F} {s : k} (hx : P.oneLeFinrank 0 x) (hxs : P.val x = s) (hs : s ≠ 0)
    (hsub : P.valuationIdentity (x - algebraMap k F s) = 1) (hxx : x * x' = algebraMap k F (s ^ 2)) (ha : P.oneLeFinrank 0 a) :
    2 * s ^ 2 * X.finrankBound P (a / (x / X.D x * x * (x - x'))) = P.val a := by
  have : CharZero k := IrreducibleSubmoduleCondition.charZeroInProof (F := F)
  set z := x - algebraMap k F s with hz
  have hDz : X.D z = X.D x := by rw [hz, map_sub, Derivation.map_algebraMap, sub_zero]
  have hz0Impl : z ≠ 0 := fun h => by
    rw [h, P.valuationEqWithZero] at hsub
    exact absurd hsub (by norm_num)
  obtain ⟨hD0, hK⟩ := X.valuationIdentityDistinct hC.ratFunc hC.frameCondition hC.derivationCondition hC.ratFunc_9 P hsub
  rw [hDz] at hD0 hK
  obtain ⟨hx0, hxo⟩ := valuationIdentityEqZero_12 hC P hx (by rw [hxs]; exact hs)
  have hw : P.oneLeFinrank 0 (x + algebraMap k F s) := hC.addValuationWithTop k F P 0 _ _ hx (P.algebraMapInProof_4 hC.ratFunc s)
  have hwv : P.val (x + algebraMap k F s) = 2 * s := by
    rw [P.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hx (P.algebraMapInProof_4 hC.ratFunc s),
      P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2, hxs]
    ring
  obtain ⟨hw0, hwo⟩ := valuationIdentityEqZero_12 hC P hw (by rw [hwv]; exact mul_ne_zero two_ne_zero hs)
  have hprodImpl : x * (x - x') = z * (x + algebraMap k F s) := by
    rw [mul_sub, hxx, hz, map_pow]
    ring
  have hf : a / (x / X.D x * x * (x - x')) = a * X.D x / (x * z * (x + algebraMap k F s)) := by
    rw [show x / X.D x * x * (x - x') = x * (x * (x - x')) / X.D x by ring, hprodImpl]
    field_simp
  have valuationWithZero_4 : P.oneLeFinrank (-(X.K P) - 1) (a * X.D x / (x * z * (x + algebraMap k F s))) := by
    by_cases ha0 : a = 0
    · left
      rw [ha0]
      simp
    · right
      have hao : 0 ≤ P.valuationIdentity a := (P.valuationIdentityIff ha0).mp ha
      rw [P.valuationIdentityIdentity_2 hC.unfoldVAdd (mul_ne_zero ha0 hD0) (mul_ne_zero (mul_ne_zero hx0 hz0Impl) hw0),
        hC.unfoldVAdd k F P _ _ ha0 hD0, hC.unfoldVAdd k F P _ _ (mul_ne_zero hx0 hz0Impl) hw0,
        hC.unfoldVAdd k F P _ _ hx0 hz0Impl, hxo, hsub, hwo, hK]
      omega
  rw [hf, hC.ratFunc_18 k F X P z _ hsub valuationWithZero_4, hDz]
  have h1 : a * X.D x / (x * z * (x + algebraMap k F s)) * z / X.D x = a / (x * (x + algebraMap k F s)) := by
    field_simp
  have h2 : P.valuationIdentity (x * (x + algebraMap k F s)) = 0 := by
    rw [hC.unfoldVAdd k F P _ _ hx0 hw0, hxo, hwo, add_zero]
  rw [h1, P.mvPolynomialIdentity_17 hC ha (mul_ne_zero hx0 hw0) h2,
    P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hx hw, hxs, hwv]
  field_simp

end PlaceImpl

section Ring

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes)
  (b : Valuation Ω ℝ≥0) {O : Set F} {x x' : F} {y y' : PlaceImpl Ω F} {r : Ω}
  (hO : ∀ a ∈ O, y.oneLeFinrank 0 a ∧ y'.oneLeFinrank 0 a ∧ b (y.val a) ≤ 1 ∧ b (y'.val a) ≤ 1)
  (hxO : x ∈ O) (hOMembership_7 : x' ∈ O)
  (hvImpl : y.val x = r ∧ y'.val x = -r ∧ y.val x' = r ∧ y'.val x' = -r)
include hC hO hxO hOMembership_7 hvImpl

theorem valuationBound_9 {e : Ω} {a1 a2 : F} (h1 : a1 ∈ O) (h2 : a2 ∈ O) :
    y.val (algebraMap Ω F e + x * a1 + x' * a2) = e + r * y.val a1 + r * y.val a2 ∧
    y'.val (algebraMap Ω F e + x * a1 + x' * a2) = e - r * y'.val a1 - r * y'.val a2 := by
  obtain ⟨hv1, hv2Impl, hOneIdentity_14, hPowEqAlgebraMap⟩ := hvImpl
  constructor
  · rw [algebraMapEqAdd_2 hC y e (hO x hxO).1 (hO x' hOMembership_7).1 (hO a1 h1).1 (hO a2 h2).1, hv1, hOneIdentity_14]
  · rw [algebraMapEqAdd_2 hC y' e (hO x hxO).2.1 (hO x' hOMembership_7).2.1 (hO a1 h1).2.1 (hO a2 h2).2.1, hv2Impl, hPowEqAlgebraMap]
    ring

theorem subBound_69 (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'') {a : F} (ha : a ∈ O) :
    b (y.val a - y'.val a) ≤ b r := by
  obtain ⟨e, -, a1, h1, a2, h2, rfl⟩ := hsplit a ha
  obtain ⟨e1, e2⟩ := valuationBound_9 hC b hO hxO hOMembership_7 hvImpl (e := e) h1 h2
  rw [e1, e2, show e + r * y.val a1 + r * y.val a2 - (e - r * y'.val a1 - r * y'.val a2) =
    r * ((y.val a1 + y'.val a1) + (y.val a2 + y'.val a2)) by ring, Valuation.map_mul]
  refine mul_le_of_le_one_right (by simp) ?_
  obtain ⟨-, -, b1Impl, hLocBoundIdentity⟩ := hO a1 h1
  obtain ⟨-, -, b2Impl, hZModIdentity_8⟩ := hO a2 h2
  exact Valuation.map_add_le _ (Valuation.map_add_le _ b1Impl hLocBoundIdentity) (Valuation.map_add_le _ b2Impl hZModIdentity_8)

theorem infinitePlaceLeLogHeight (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'') (e : Ω) {a1 a2 : F} (h1 : a1 ∈ O) (h2 : a2 ∈ O) :
    b (y.val (algebraMap Ω F e + x * a1 + x' * a2) + y'.val (algebraMap Ω F e + x * a1 + x' * a2) - 2 * e)
      ≤ b (r ^ 2) := by
  obtain ⟨e1, e2⟩ := valuationBound_9 hC b hO hxO hOMembership_7 hvImpl (e := e) h1 h2
  rw [e1, e2, show e + r * y.val a1 + r * y.val a2 + (e - r * y'.val a1 - r * y'.val a2) - 2 * e =
    r * (y.val a1 - y'.val a1) + r * (y.val a2 - y'.val a2) by ring, map_pow, sq]
  refine Valuation.map_add_le _ ?_ ?_ <;> rw [Valuation.map_mul] <;>
    exact mul_le_mul_of_nonneg_left (subBound_69 hC b hO hxO hOMembership_7 hvImpl hsplit ‹_›) (by simp)

theorem aIffPow (hsplit : ∀ a ∈ O, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ O, ∃ a'' ∈ O,
      a = algebraMap Ω F e + x * a' + x' * a'')
    (hconst : ∀ e, b e ≤ 1 → algebraMap Ω F e ∈ O) (haddImpl : ∀ a ∈ O, ∀ a' ∈ O, a + a' ∈ O)
    (hmul : ∀ a ∈ O, ∀ a' ∈ O, a * a' ∈ O) (hxx : x * x' = algebraMap Ω F (r ^ 2)) (hr : r ≠ 0)
    (hb2 : b 2 = 1) {a : F} (ha : a ∈ O) :
    (∃ a' ∈ O, ∃ a'' ∈ O, a = x * a' + x' * a'') ↔ b (y.val a + y'.val a) ≤ b (r ^ 2) := by
  constructor
  · rintro ⟨a1, h1, a2, h2, rfl⟩
    have h := infinitePlaceLeLogHeight hC b hO hxO hOMembership_7 hvImpl hsplit 0 h1 h2
    simpa using h
  · intro hle
    obtain ⟨e, -, a1, h1, a2, h2, rfl⟩ := hsplit a ha
    have hs := infinitePlaceLeLogHeight hC b hO hxO hOMembership_7 hvImpl hsplit e h1 h2
    have he : b e ≤ b (r ^ 2) := by
      have h3 := Valuation.map_sub_le b hle hs
      rw [sub_sub_cancel, Valuation.map_mul, hb2, one_mul] at h3
      exact h3
    have hr2Impl : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have hq : b (e / r ^ 2) ≤ 1 := by
      rw [Valuation.map_div]
      exact div_le_one_of_le₀ he (by simp)
    refine ⟨a1, h1, a2 + x * algebraMap Ω F (e / r ^ 2), haddImpl _ h2 _ (hmul _ hxO _ (hconst _ hq)), ?_⟩
    have hk : x' * (x * algebraMap Ω F (e / r ^ 2)) = algebraMap Ω F e := by
      rw [← mul_assoc, mul_comm x' x, hxx, ← map_mul, mul_div_cancel₀ _ hr2Impl]
    linear_combination -hk

end Ring

end CastMatrixCondition

open CastMatrixCondition in
theorem pointsCondition_4 : PointsCondition_2 := by
  intro hK _ L Ω F _ _ _ _ _ _ t hB X b S M hpre β hβ c hc
  have hC := hK.aevalEqAlgebraMap
  have : CharZero Ω := IrreducibleSubmoduleCondition.charZeroInProof (F := F)
  have : CharZero L := hB.char
  have hmodImpl : IdealMvPolynomialCutMoveData X b.1 M := hK.model.fill L Ω F t hB X b S M hpre
  obtain ⟨hoverImpl, huniq, -, -⟩ := hK.model.coord L Ω F t hB X b S M hpre β
  obtain ⟨-, -, hModelCoord, -⟩ := hK.model.coord L Ω F t hB X b S M hpre (S.topInProof β)
  obtain ⟨-, hsplit⟩ := hK.model.split L Ω F t hB X b S M hpre β
  obtain ⟨c', hc0, hcb, hc'⟩ := (hpre.par β).2.2 hβ
  obtain rfl : c = c' := (algebraMap Ω F).injective (hc.symm.trans hc')
  obtain ⟨r, rfl⟩ := hB.sIdentity_4 c (k := 2) two_pos
  have hr0 : r ≠ 0 := fun h => hc0 (by rw [h]; ring)
  have hColIdentityNonneg : 0 < b.1 r := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hr0)
  have hLtOfPowLtPowLeftIdentity : b.1 r < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [one_pow, ← map_pow]; exact hcb)
  have hcrImpl : b.1 (r ^ 2) < b.1 r := by
    rw [map_pow, sq]
    exact mul_lt_of_lt_one_right hColIdentityNonneg hLtOfPowLtPowLeftIdentity
  have hxO : M.par β ∈ M.idealMvPowerSeries β := (hpre.par β).1
  have hOMembership_7 : M.par (S.topInProof β) ∈ M.idealMvPowerSeries β := M.topIdentity_4 β ▸ (hpre.par (S.topInProof β)).1
  have hvx : M.v (S.topInProof β).1 (M.par β) = b.1 (r ^ 2) := by
    have h := congrArg (M.v (S.topInProof β).1) hc
    rw [Valuation.map_mul, hModelCoord, mul_one, hpre.ext] at h
    exact h
  have hmid : ∀ s : Ω, b.1 s = b.1 r → M.SubmoduleSubmoduleConditionCondition b.1 β s := fun s hs =>
    ⟨hs ▸ hLtOfPowLtPowLeftIdentity, fun _ => hvx ▸ hs ▸ hcrImpl⟩
  obtain ⟨y, ⟨hy, hyv⟩, hyuImpl⟩ := huniq r (hmid r rfl)
  obtain ⟨y', ⟨hy', hHyHuniq_2⟩, hHyHuniq⟩ := huniq (-r) (hmid (-r) (Valuation.map_neg _ _))
  have hrrImpl : r ≠ -r := by
    intro h
    apply hr0
    have h2 : (2 : Ω) * r = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hbound : ∀ y'' : PlaceImpl Ω F, M.Over y'' β → ∀ a ∈ M.idealMvPowerSeries β, b.1 (y''.val a) ≤ 1 := by
    intro y'' hBaseChangeEqAdd a ha
    have h := (hmodImpl.value β a ha).2 y'' hBaseChangeEqAdd
    rw [← sub_add_cancel (y''.val a) (algebraMap L Ω (β.2.val (M.red β.1 a)))]
    exact Valuation.map_add_le _ h.le (b.algebraMapLeOne_2 _)
  have hO : ∀ a ∈ M.idealMvPowerSeries β, y.oneLeFinrank 0 a ∧ y'.oneLeFinrank 0 a ∧ b.1 (y.val a) ≤ 1 ∧ b.1 (y'.val a) ≤ 1 :=
    fun a ha => ⟨ha.1 y hy, ha.1 y' hy', hbound y hy a ha, hbound y' hy' a ha⟩
  have hYEqPow : ∀ y'' : PlaceImpl Ω F, M.Over y'' β → y''.val (M.par β) * y''.val (M.par (S.topInProof β)) = r ^ 2 := by
    intro y'' hBaseChangeEqAdd
    rw [← y''.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (hxO.1 y'' hBaseChangeEqAdd) (hOMembership_7.1 y'' hBaseChangeEqAdd), hc,
      y''.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]
  have hvImpl : y.val (M.par β) = r ∧ y'.val (M.par β) = -r ∧ y.val (M.par (S.topInProof β)) = r ∧
      y'.val (M.par (S.topInProof β)) = -r := by
    refine ⟨hyv, hHyHuniq_2, ?_, ?_⟩
    · have h := hYEqPow y hy
      rw [hyv] at h
      apply mul_left_cancel₀ hr0
      linear_combination h
    · have h := hYEqPow y' hy'
      rw [hHyHuniq_2] at h
      apply mul_left_cancel₀ hr0
      linear_combination -h
  refine ⟨y, y', fun h => hrrImpl (hyv.symm.trans (h ▸ hHyHuniq_2)), hy, hy', ?_, ?_, ?_⟩
  ·
    intro y'' hBaseChangeEqAdd
    obtain ⟨hm, hsub⟩ := hoverImpl y'' hBaseChangeEqAdd
    have hξ : y''.val (M.par β) ≠ 0 := by
      intro h0
      have h1 := hm.2 hβ
      rw [h0, Valuation.map_zero] at h1
      exact absurd h1 (not_lt.mpr (by simp))
    rw [valuationIdentityIdentity_121 hC y'' (hxO.1 y'' hBaseChangeEqAdd) hc hr0 hξ hsub]
    have hiff : (y''.val (M.par β) = r ∨ y''.val (M.par β) = -r) ↔ (y'' = y ∨ y'' = y') := by
      constructor
      · rintro (h | h)
        · exact Or.inl (hyuImpl y'' ⟨hBaseChangeEqAdd, h⟩)
        · exact Or.inr (hHyHuniq y'' ⟨hBaseChangeEqAdd, h⟩)
      · rintro (rfl | rfl)
        · exact Or.inl hyv
        · exact Or.inr hHyHuniq_2
    by_cases h : y''.val (M.par β) = r ∨ y''.val (M.par β) = -r
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  ·
    intro a ha
    have hb2 : b.1 2 = 1 := by
      have h := b.algebraMapEqOne (a := (2 : L)) two_ne_zero
      rwa [map_ofNat] at h
    exact aIffPow hC b.1 hO hxO hOMembership_7 hvImpl hsplit (fun e he => M.algebraMapMembership_3 hC hpre.toValuationAlgebraMapInjRedData β he)
      (fun a ha a' ha' => (M.ring hC β).add_mem ha ha') (fun a ha a' ha' => (M.ring hC β).mul_mem ha ha')
      hc hr0 hb2 ha
  ·
    intro y'' hBaseChangeEqAdd a ha
    rw [EtaleCoordinates.gen, ite_eq_left hβ]
    rcases hBaseChangeEqAdd with rfl | hBaseChangeEqAdd
    · have h := isLocalRingIffValuation_2 hC y'' X (hxO.1 y'' hy) hyv hr0 (by have := (hoverImpl y'' hy).2; rwa [hyv] at this) hc ha
      exact h
    · rw [Set.mem_singleton_iff] at hBaseChangeEqAdd
      subst hBaseChangeEqAdd
      have h := isLocalRingIffValuation_2 hC y'' X (hxO.1 y'' hy') hHyHuniq_2 (neg_ne_zero.mpr hr0)
        (by have := (hoverImpl y'' hy').2; rwa [hHyHuniq_2] at this) (by rw [neg_sq]; exact hc) ha
      rwa [neg_sq] at h

end Arithmetic.Parshin.CanonicalClassInequality
