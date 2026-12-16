import P.FunctionFieldValuations.ProperModelCharts.ResidueSubtype

noncomputable section
namespace Arithmetic.FunctionFieldValuations
namespace BivariateMapAddLtTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module TensorProduct
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L] {m : ℕ}
  {Q : Fin m → valuationSubringInProof K L} {R : Subring K} {c : EtaleCoordinates K L m} {W : ValuationSubring K}

omit [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L] in
theorem valuationIff_19 {U : ValuationSubring L} (h : HermiteCondition W U) (a : K) :
    U.valuation (algebraMap K L a) < 1 ↔ W.valuation a < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_eq_zero]

theorem valuationIff_98 {F : Type} [Field F] (U : ValuationSubring F) {a b : F} (h : U.valuation (a - b) < 1) :
    U.valuation a < 1 ↔ U.valuation b < 1 :=
  ⟨fun e => by simpa using U.valuation.map_sub_lt e h, fun e => by simpa using U.valuation.map_add_lt h e⟩

theorem rangeIffComap (h : AckGtProjectiveData) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L} (tr : Transcendental K f)
    (hφ : c.φ ∈ ({f, f⁻¹} : Set L)) (g : c.ValuationCondition W.toSubring Q) (onePoint_3 : c.z ∈ subringInProof_23 W.toSubring c.φ)
    (lc : subringInProof_23 W.toSubring c.φ ≤ c.ring W.toSubring) {U : ValuationSubring L} (differentiableOnIdentity : HermiteCondition W U) (hUMembership_5 : c.φ ∈ U)
    (hh : U.valuation (c.val c.h) = 1) :
    U.valuation (c.existsMvPolynomialAeval_2 Q) < 1 ↔ ∃ j, detLog W f U = detLog W f (bijectiveKer W (Q j)) := by
  have lw := h.contractInProof K L W hW f tr
  have hs := (h.basic K L W hW).2.2.2.2
  have hUBound : subringInProof_23 W.toSubring c.φ ≤ U.toSubring := subringLeToSubring (fun a m => (differentiableOnIdentity a).2 m) hUMembership_5
  have cBImpl : ∀ a ∈ W.toSubring, algebraMap K L a ∈ subringInProof_23 W.toSubring c.φ := fun a m => genLeSubring (algebraMapMemGen m)
  have subtypeCodRestrict_2 : c.φ ∈ subringInProof_23 W.toSubring c.φ := genLeSubring (genMembership rfl)
  have hB : c.val c.h ∈ subringInProof_23 W.toSubring c.φ := aevalAevalMemGen cBImpl subtypeCodRestrict_2 onePoint_3 fun i j => (g.coeff i j).2
  have on : ∀ j, (Q j).1 c.φ ≤ 1 → (Q j).1 (c.val c.h)⁻¹ ≤ 1 → c.logLeLogHeight = some j := fun j a b => by
    by_contra n
    rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 g.ne)] at b
    exact (g.off j n).elim a.not_gt b.not_gt
  have isOpenMemTarget : ∀ j y, (Q j).1 y ≤ 1 → (bijectiveKer W (Q j)).valuation (y - algebraMap K L ((Q j).ev y)) < 1 := fun j y l => by
    have := (Q j).specMapIdentity l
    exact ((hs (Q j)).2 _).2.2.2 ⟨this.le, by simp [((Q j).valuationIff_7 this.le).2 this]⟩
  constructor
  · intro l
    obtain ⟨j, e⟩ : ∃ j, c.logLeLogHeight = some j := Option.ne_none_iff_exists'.1 fun e => by simp [EtaleCoordinates.existsMvPolynomialAeval_2, e] at l
    obtain ⟨mulEqZero_6, hs⟩ := hs (Q j)
    have pt := (g.point j e).2.1
    have cUImpl : c.ring W.toSubring ≤ U.toSubring := genLeDetLog (fun a m => (differentiableOnIdentity a).2 m) hUMembership_5 (hUBound onePoint_3) (uMembership_15 U hh)
    have hToSubringEqGenBound : c.ring W.toSubring ≤ (bijectiveKer W (Q j)).toSubring := genBound.2 ⟨fun a m => (mulEqZero_6 a).2 m,
      fun y m => (hs y).2.1.2 (pt y m)⟩
    obtain ⟨-, a, singleIdentity, -, -, ha⟩ := h.coordBlowupChartRing K L m Q _ c g
    have key : ∀ y ∈ c.ring W.toSubring, U.valuation y = 1 ↔ (bijectiveKer W (Q j)).valuation y = 1 := fun y m => by
      obtain ⟨l', w⟩ := (hs y).2.1.1 (hToSubringEqGenBound m)
      obtain ⟨b, evalIdentity⟩ := Ideal.mem_span_singleton'.1 ((ha ⟨_, sub_mem m (algebraMapMemGen w)⟩).2 fun j' r => by
        obtain rfl : j = j' := Option.some.inj (e.symm.trans (on j' (r _ genMembershipMem.1) (r _ genMembershipMem.2.2)))
        exact (Q j).specMapIdentity l')
      have evalIdentity : b.1 * a.1 = y - algebraMap K L ((Q j).ev y) := congrArg Subtype.val evalIdentity
      have : U.valuation (y - algebraMap K L ((Q j).ev y)) < 1 := by
        rw [← evalIdentity, map_mul, singleIdentity]
        exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (cUImpl b.2))).trans_lt l
      rw [valuationIff_15 U (cUImpl m), valuationIff_15 _ (hToSubringEqGenBound m), valuationIff_98 U this, valuationIff_98 _ (isOpenMemTarget j y l'), valuationIff_19 differentiableOnIdentity,
        valuationIff_19 mulEqZero_6]
    refine ⟨j, Subring.ext fun x => ?_⟩
    rw [(lw U differentiableOnIdentity).1 _ hφ hUMembership_5, (lw _ mulEqZero_6).1 _ hφ (hToSubringEqGenBound genMembershipMem.1)]
    exact exists_congr fun s => and_congr_right fun m => and_congr_left fun _ => key s (lc m)
  · rintro ⟨j, e⟩
    obtain ⟨mulEqZero_6, hs⟩ := hs (Q j)
    have lo : ∀ y ∈ subringInProof_23 W.toSubring c.φ, y ∈ detLog W f U := fun y m =>
      ((lw U differentiableOnIdentity).1 _ hφ hUMembership_5 y).2 ⟨1, one_mem _, map_one _, by rwa [one_mul]⟩
    have le : ∀ y ∈ detLog W f U, (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ W := fun y m =>
      (hs y).2.1.1 ((lw _ mulEqZero_6).2.2.1 (e ▸ m))
    have φQ := le _ (lo _ subtypeCodRestrict_2)
    have em := on j φQ.1 (le _ ((lw U differentiableOnIdentity).2.2.2.1 _ (lo _ hB) hh)).1
    rw [show c.existsMvPolynomialAeval_2 Q = c.φ - algebraMap K L ((Q j).ev c.φ) by simp [EtaleCoordinates.existsMvPolynomialAeval_2, em]]
    exact (((lw _ mulEqZero_6).2.2.2.2.2.2.2.1 U differentiableOnIdentity).1 e.symm _ (e ▸ lo _ (sub_mem subtypeCodRestrict_2 (cBImpl _ φQ.2)))).2 (isOpenMemTarget j _ φQ.1)

theorem inj (h : AckGtProjectiveData) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} {V : OrderEmbOfFinCondition L W} (hV : isReducedCompleteOrthogonal W φ = {V})
    {s : Set L} (hs : gen W.toSubring s = subringInProof_23 W.toSubring φ) [Algebra R W.toSubring] {E : Type} [Field E]
    [Algebra R E] (r : W.toSubring →ₐ[R] E) (hr : Function.Surjective r) (i : E →+* V.AlgebraicClosureMvPolynomialCarrier)
    (hi : ∀ a, i (r a) = V.polynomialIdentity (algebraMap K L a))
    (e : W.toSubring ⊗[R] gen R s ≃+* gen W.toSubring s) (he : ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y)
    (le : gen R s ≤ V.V.toSubring) (Λ : E ⊗[R] gen R s →+* V.AlgebraicClosureMvPolynomialCarrier)
    (hΛ : ∀ a y, Λ (a ⊗ₜ y) = i a * V.polynomialIdentity y) : Function.Injective Λ := by
  have rangeIff_2 : V ∈ isReducedCompleteOrthogonal W φ := hV ▸ rfl
  obtain ⟨-, val, -, tr⟩ := (h.basic K L W hW).2.2.1 V
  have cl := (h.closure K L W hW φ (tr φ rangeIff_2).1).2.2.2.2.1
  have le' : gen W.toSubring s ≤ V.V.toSubring := fun y m => ((cl y).1 (hs ▸ m)).2 V rangeIff_2
  let π := Algebra.TensorProduct.map r (AlgHom.id R (gen R s))
  have surjectiveMulVec : Function.Surjective π := Algebra.TensorProduct.map_surjective _ _ hr Function.surjective_id
  have eq : ∀ t, Λ (π t) = V.polynomialIdentity (e t) := fun t => by
    induction t with
    | tmul a y => rw [he, V.polynomialIdentityIdentity ((V.above _).2 a.2) (le y.2), ← hi]; exact hΛ _ _
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, ← V.polynomialIdentityIdentity_2 (le' (e a).2) (le' (e b).2)]; rfl
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  obtain ⟨t, rfl⟩ := surjectiveMulVec t
  rw [eq, V.aevalAevalEqZero (le' (e t).2)] at ht
  obtain ⟨a, ha⟩ := val (e t)
  rcases eq_or_ne a 0 with rfl | a0
  · have : e t = 0 := Subtype.ext (by simpa using ha)
    rw [e.map_eq_zero_iff.1 this, map_zero]
  have hRootIdentity := (map_ne_zero (algebraMap K L)).2 a0
  have lt := (valuationIff_19 V.above a).1 (ha ▸ ht)
  have artinLSeriesCutOutInWeight_3 := (W.valuation_le_one_iff a).1 lt.le
  have : algebraMap K L a⁻¹ * e t ∈ gen W.toSubring s := hs.ge <| (cl _).2
    ⟨mul_mem (genLeSubring (algebraMapMemGen trivial)) ((cl _).1 (hs.le (e t).2)).1, fun V' m => by
      rw [show V' = V by simpa [hV] using m]
      exact (V.V.valuation_le_one_iff _).1 (by rw [map_mul, ha, ← map_mul, map_inv₀, inv_mul_cancel₀ hRootIdentity, map_one])⟩
  obtain ⟨t', ht'⟩ := e.surjective ⟨_, this⟩
  have : t = (⟨a, artinLSeriesCutOutInWeight_3⟩ : W.toSubring) ⊗ₜ 1 * t' := e.injective (Subtype.ext (by
    rw [map_mul, Subring.coe_mul, he, ht']; simp [hRootIdentity]))
  have tendstoGtAtTop : r ⟨a, artinLSeriesCutOutInWeight_3⟩ = 0 := i.injective (by rw [hi, map_zero, V.aevalAevalEqZero ((V.above a).2 artinLSeriesCutOutInWeight_3), ← ha]; exact ht)
  rw [this, map_mul, Algebra.TensorProduct.map_tmul, tendstoGtAtTop, zero_tmul, zero_mul]

end BivariateMapAddLtTheory
open BivariateMapAddLtTheory AlgebraicFunctionFields.V IsLocalRing

theorem finCardBound (h : AckGtProjectiveData) : CharZeroAlgebraicClosureCondition := by
  intro K L _ _ _ _ _ _ W hW m Q d k Δ R d0 g
  obtain ⟨fin, toAffinePoint⟩ := (h.cardBound K L).2 m Q d k Δ
  obtain ⟨s, hs, up⟩ := fin R g
  have lc : ∀ {R b c}, Δ.ValuationCondition R Q d k → c ∈ Δ.valuationConditionIff b → Δ.ring R b ≤ c.ring R := fun g m =>
    genBound.2 ⟨fun _ => algebraMapMemGen, Set.range_subset_iff.2 (g.chartImpl _ _ m).2.2.2.1⟩
  refine ⟨fun b c m => ?_, fun SubmoduleCondition_16 smImpl V hV => ?_⟩
  · have g' := up ⊤ fun _ _ => trivial
    exact isSmooth h (g'.chartImpl b c m).2.1 ((g'.chartImpl b c m).1 ▸ (g'.normal b).trans (lc g' m))
  have g' := up W.toSubring fun _ m => SubmoduleCondition_16 (hs m)
  have can := (h.canonical K L W hW m Q d k Δ d0 g').1
  obtain ⟨_, _, hb, hb', -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hb V
  have hV' : ∀ b, isReducedCompleteOrthogonal W (Δ.φ b) = {V} := fun b => by
    cases b
    exacts [hV, (h.closure K L W hW _ g.tr).2.2.1.trans hV]
  have rangeIff_2 : ∀ b, V ∈ isReducedCompleteOrthogonal W (Δ.φ b) := fun b => hV' b ▸ rfl
  have linearIndependentInProof_56 : ∀ b, Δ.ring R b ≤ subringInProof_23 W.toSubring (Δ.φ b) := fun b => can b ▸ genBound_2 SubmoduleCondition_16 subset_rfl
  have le' : ∀ b, subringInProof_23 W.toSubring (Δ.φ b) ≤ V.V.toSubring := fun b => subringLeToSubring (fun a m => (V.above a).2 m) (rangeIff_2 b).1
  have le : ∀ b, Δ.ring R b ≤ V.V.toSubring := fun b => (linearIndependentInProof_56 b).trans (le' b)
  have fVImpl : Δ.f ∈ V.V := (rangeIff_2 false).1
  have tr := fun b => (mv _).1 (rangeIff_2 b)
  have ex : ∀ b, (if b = true then (V.polynomialIdentity Δ.f)⁻¹ else V.polynomialIdentity Δ.f) = V.polynomialIdentity (Δ.φ b) := fun b => by
    cases b
    exacts [rfl, (V.redIdentity_2 (V.polynomialIdentityIffValuation_2.1 (tNeZero (tr false)))).symm]
  have ch : ∀ b, ∀ c ∈ Δ.valuationConditionIff b, c.φ = Δ.φ b ∧ c.ValuationCondition W.toSubring Q ∧ c.z ∈ subringInProof_23 W.toSubring (Δ.φ b) ∧
      subringInProof_23 W.toSubring (Δ.φ b) ≤ c.ring W.toSubring ∧ c.IsSmoothInProof W.toSubring := fun b c m => by
    obtain ⟨a, ha, a', ha', e⟩ := smImpl b c m
    exact ⟨(g'.chartImpl b c m).1, (g'.chartImpl b c m).2.1, can b ▸ (g'.chartImpl b c m).2.2.1, can b ▸ lc g' m,
      a, genBound_2 SubmoduleCondition_16 subset_rfl ha, a', genBound_2 SubmoduleCondition_16 subset_rfl ha', e⟩
  have hUBound : ∀ b P, P.1 (V.polynomialIdentity (Δ.φ b)) ≤ 1 → subringInProof_23 W.toSubring (Δ.φ b) ≤ (AnalyticOnNhdSubfieldCondition.ring ⟨V, P⟩).toSubring :=
    fun b P l => subringLeToSubring (fun a m => ((hb' ⟨V, P⟩).1 a).2 m) (((hb' ⟨V, P⟩).2 _).2.1.2 ⟨(rangeIff_2 b).1, l⟩)
  refine ⟨⟨(residue W).comp (Subring.inclusion SubmoduleCondition_16), fun b => residueSubtype V (le b), V.polynomialIdentity Δ.f, tr false, fun b a => ?_,
    fun y y' n e => ?_, fun b => ?_, fun b Λ hΛ => ?_, fun b c m hh a O submoduleGt_4 singleIdentity pMemIdeal hXMemValuationSubring h1 => ?_⟩⟩
  · rw [residueSubtypeEqPolynomialIdentity]; exact V.polynomialIdentityEqAlgebraMap ⟨a, SubmoduleCondition_16 a.2⟩
  · rw [residueSubtypeEqPolynomialIdentity, residueSubtypeEqPolynomialIdentity, e, V.polynomialIdentityIdentity (le _ y'.2) (pow_mem fVImpl n), V.redIdentity_4 fVImpl]
  · rw [ex]
    refine le_antisymm (genBound.2 ⟨fun a m => genLeSubring (algebraMapMemGen m), ?_⟩) fun y₀ m₀ => ?_
    · rintro _ ⟨y, rfl⟩
      refine ((h.closure _ _ ⊤ (fun _ => trivial) _ (tr b)).2.2.2.1 _).2 fun P l => ?_
      rw [residueSubtypeEqPolynomialIdentity]
      exact (((hb' ⟨V, P⟩).2 _).2.1.1 (hUBound b P l (linearIndependentInProof_56 b y.2))).2
    · obtain ⟨β, hβ, e⟩ := g'.cover b
      obtain ⟨y, m, rfl⟩ := subEqSubmoduleSystem V h hW (rangeIff_2 b) _ (ch b) β (fun c => can b ▸ hβ c) e m₀
      have : Δ.ring W.toSubring b ≤ ((gen (⊤ : Subring (ResidueField W)) (Set.range (residueSubtype V (le b)))).comap
          (residue V.V)).map V.V.subtype := genBound.2 ⟨fun a m => ⟨V.mvPolynomialIdentity_12 ⟨a, m⟩,
            algebraMapMemGen (a := residue W ⟨a, m⟩) trivial, rfl⟩, fun y m =>
              ⟨⟨y, le b (genMembership m)⟩, genMembership ⟨⟨y, genMembership m⟩, rfl⟩, rfl⟩⟩
      obtain ⟨y', m', rfl⟩ := this (can b ▸ m)
      exact V.polynomialIdentityEqResidue_4 y' ▸ m'
  · let _ := (Subring.inclusion SubmoduleCondition_16).toAlgebra
    let _ := ((residue W).comp (Subring.inclusion SubmoduleCondition_16)).toAlgebra
    obtain ⟨e, he⟩ := toAffinePoint R W.toSubring g SubmoduleCondition_16 (fun _ => rfl) (Set.range fun i => Δ.e i / Δ.u b) (by cases b <;> simp)
    exact inj (R := R) h hW (hV' b) (can b) ⟨residue W, fun _ => rfl⟩ (residue_surjective (R := W))
      (algebraMap _ _) (fun a => (V.polynomialIdentityEqAlgebraMap ⟨a, a.2⟩).symm) e he (le b) Λ fun a y => by rw [hΛ, residueSubtypeEqPolynomialIdentity]
  · obtain ⟨piTensorProductInProof, gc, onePoint_3, l, -⟩ := ch b c m
    rw [ex] at hXMemValuationSubring
    rw [residueSubtypeEqPolynomialIdentity] at h1 ⊢
    rcases eq_or_ne O ⊤ with rfl | top
    · refine iff_of_false (fun l => ?_) ?_
      · rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, singleIdentity] at l
        have l := l.resolve_right (not_not.2 trivial)
        rw [V.aevalAevalEqZero (singleIdentity ▸ le b a.2), EtaleCoordinates.existsMvPolynomialAeval_2] at l
        cases e : c.logLeLogHeight with
        | none => simp [e] at l
        | some j => rw [e, piTensorProductInProof] at l; exact l.not_ge ((rangeIff_2 b).2 _)
      · rintro ⟨j, P, e, -⟩
        have : P.1 P.u⁻¹ ≤ 1 := show P.u⁻¹ ∈ P.1.valuationSubring from e ▸ trivial
        rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (valueNeZero_83 P))] at this
        exact this.not_gt (oneStrictBound_9 P)
    obtain ⟨P, hP⟩ := coeffIdentity_11 O top pMemIdeal
    obtain rfl : O = P.1.valuationSubring := ValuationSubring.ext _ _ hP
    have eqv := P.1.isEquiv_valuation_valuationSubring
    obtain ⟨differentiableOnIdentity, hU⟩ := hb' ⟨V, P⟩
    have := rangeIffComap h hW g.tr (by rw [piTensorProductInProof]; cases b <;> simp [BaseRedAlgebraMapOnFunData.φ]) gc (piTensorProductInProof ▸ onePoint_3) (piTensorProductInProof ▸ l) differentiableOnIdentity
      (piTensorProductInProof ▸ (hU _).2.1.2 ⟨(rangeIff_2 b).1, hXMemValuationSubring⟩) (submoduleGt_4 ▸ (valuationIff_15 _ (hUBound b P hXMemValuationSubring (linearIndependentInProof_56 b hh.2))).2 fun l =>
        (eqv.lt_one_iff_lt_one.1 ((hU _).2.2.1 l).2).ne h1)
    rw [← singleIdentity, (hU _).2.2, and_iff_right (show a.1 ∈ V.V from le b a.2)] at this
    refine (eqv.lt_one_iff_lt_one.symm.trans this).trans (exists_congr fun j => ⟨fun e => ⟨P, rfl, e⟩, ?_⟩)
    rintro ⟨P', e, e'⟩
    obtain rfl : P = P' := valuationSubringInProof.pEqQ_6 fun f l => show f ∈ P'.1.valuationSubring from e ▸ l
    exact e'

end Arithmetic.FunctionFieldValuations
