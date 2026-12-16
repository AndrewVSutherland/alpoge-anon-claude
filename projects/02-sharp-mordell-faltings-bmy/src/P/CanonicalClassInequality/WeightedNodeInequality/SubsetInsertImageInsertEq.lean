import P.CanonicalClassInequality.WeightedNodeInequality.AddMemSupHG
import P.CanonicalClassInequality.WeightedNodeInequality.ValuationEqOne
import P.CanonicalClassInequality.WeightedNodeInequality.HcAlgebraMap
import P.CanonicalClassInequality.WeightedNodeInequality.Prods

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

theorem aevalIdentityIdentity_110 {F W : Type} [Field F] [AddCommGroup W] [Module F W] {V : ValuationSubring F} {S S' : Set W} {a : F}
    (h : Submodule.span V S = aevalIdentity_2 V a S') (c : F) : aevalIdentity_2 V c S = aevalIdentity_2 V (c * a) S' :=
  le_antisymm (submoduleLeW fun _ hs => uMembership_8 c (fun _ h => aevalIdentityIffValuationBound _ h) (h ▸ Submodule.subset_span hs))
    (submoduleLeW fun s hs => mul_smul c a s ▸ uMembership_7 c (fun _ h => aevalIdentityIffValuationBound _ h) (h ▸ aevalIdentityIffValuationBound a hs))

theorem aMemV_2 {F : Type} [Field F] {V : ValuationSubring F} {a : F} {n : ℕ} (hn : 0 < n) (h : a ^ n ∈ V) :
    a ∈ V := by
  rwa [← V.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le hn.ne', V.valuation_le_one_iff] at h

section

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {ρ N : ℕ} {V : ValuationSubring K} {κ : Fin ρ → Ω}
  {E G G' : Set (submoduleAddSubmonoid K ρ)} {Λ : Set (K × K)} {p l : submoduleAddSubmonoid K ρ} {u x z m a θ : K}
  (h : Loc V N κ E G G' Λ p l u (x ^ N) z m) (hN : 0 < N) (hu : u ≠ 0) (hx : x ≠ 0) (ha : a ≠ 0)
include h hN hu hx ha

theorem Loc.low : aevalIdentity_2 V a E ⊔ aevalIdentity_2 V (a / (u * x)) G' = aevalIdentity_2 V a (insert (x⁻¹ • p) E) := by
  have e : ∀ y ∈ aevalIdentity_2 V (u * x ^ N) E, (a / (u * x)) • y ∈ aevalIdentity_2 V a E := fun y =>
    uMembership_8 _ fun s => aevalIdentityMembership_2 ha <| by
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 hN
      convert pow_mem (aMemV_2 hN h.xiImpl) N using 1
      field_simp
      ring
  have e' : a • x⁻¹ • p = (a / (u * x) * u) • p := by
    rw [smul_smul]
    congr 1
    field_simp
  refine le_antisymm (sup_le (impGcongrSubset (Set.subset_insert _ _)) (submoduleLeW fun v hvImpl => ?_)) (submoduleLeW ?_)
  · obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (h.sub v hvImpl)
    rw [smul_add]
    refine add_mem (uMembership_8 _ ?_ hy) (impGcongrSubset (Set.subset_insert _ _) (e _ hy'))
    rintro _ rfl
    exact e' ▸ aevalIdentityIffValuationBound a (Set.mem_insert _ _)
  · rintro _ (rfl | hs)
    · obtain ⟨y, hy, y', hy', e1⟩ := Submodule.mem_sup.1 h.gen
      rw [e', mul_smul, ← e1, smul_add, add_comm]
      exact Submodule.add_mem_sup (e _ hy') (uMembership_7 _ (fun _ => aevalIdentityIffValuationBound _) hy)
    · exact Submodule.mem_sup_left (aevalIdentityIffValuationBound a hs)

theorem Loc.high (hθ : θ ≠ 0) (h1 : ∀ g ∈ G, g.2 / (u * θ * x ^ N) ∈ V)
    (h2 : ∃ g ∈ G, g.2 ≠ 0 ∧ u * θ * x ^ N / g.2 ∈ V) : aevalIdentity_2 V a (insert (x⁻¹ • p) E) ⊔ aevalIdentity_2 V (a / (u * x ^ N / x)) G =
      aevalIdentity_2 V a (insert ((θ * x) • l) (insert (x⁻¹ • p) E)) := by
  have key : ∀ g ∈ G, (a / (u * x ^ N / x)) • (g - g.2 • l) ∈ aevalIdentity_2 V a (insert (x⁻¹ • p) E) := fun g hg => by
    refine uMembership_8 _ ?_ (h.sec g hg)
    rintro _ (rfl | hs)
    · have : z * x ^ 2 ∈ V := aMemV_2 hN (by convert h.zzImpl using 1; ring)
      convert submoduleMembership_6 this (aevalIdentityIffValuationBound a (Set.mem_insert (x⁻¹ • p) E)) using 1
      simp only [smul_smul]
      congr 1
      field_simp
    · exact aevalIdentityMembership_2 ha (by convert aMemV_2 hN h.xiImpl using 1; field_simp) (Or.inr hs)
  refine le_antisymm (sup_le (impGcongrSubset (Set.subset_insert _ _)) (submoduleLeW fun g hg => ?_)) (submoduleLeW ?_)
  · rw [← sub_add_cancel g (g.2 • l), smul_add]
    refine add_mem (impGcongrSubset (Set.subset_insert _ _) (key g hg)) ?_
    convert submoduleMembership_6 (h1 g hg) (aevalIdentityIffValuationBound a (Set.mem_insert ((θ * x) • l) _)) using 1
    simp only [smul_smul]
    congr 1
    field_simp
  · rintro _ (rfl | hs)
    · obtain ⟨g, hg, g0Impl, g1⟩ := h2
      convert submoduleMembership_6 g1 (Submodule.add_mem_sup (neg_mem (key g hg)) (aevalIdentityIffValuationBound (a / (u * x ^ N / x)) hg)) using 1
      rw [smul_sub, neg_sub, sub_add_cancel]
      simp only [smul_smul]
      congr 1
      field_simp
    · exact Submodule.mem_sup_left (aevalIdentityIffValuationBound a hs)

end

open CanonicalClassInequality.MeasurableSpaceMeasureCondition_4 LatticeChernInequality in
theorem finFinrankPos : FamIndepCondition_2 := by
  intro o hR hS L Ω K _ _ _ _ _ t x₀ hb hK A A' hA r κ ν P G G' Ψ N D IsOpenIsConnectedCondition MatrixPderivGtNotAndCases Q h q1Impl q2Impl
  have := hK.closed
  have ht : ∀ c : L, t - algebraMap L Ω c ≠ 0 := fun c e => by
    have := hA.filterInProof_3
    rw [sub_eq_zero.1 e, show algebraMap Ω K (algebraMap L Ω c) = coeffEqSupport Ω c from rfl, hA.const] at this
    exact zero_ne_one this
  have t0 : t ≠ 0 := by simpa using ht 0
  obtain ⟨r1, r2, addBound, zMod_4⟩ := hR K
  obtain ⟨k, hk⟩ := o.prodEqZero.redInProof_6 L Ω t hb _ ν ⊤ h.spanRange_3
  obtain ⟨Y, hY⟩ := hk k le_rfl
  obtain ⟨Z, hZImpl⟩ := h.hTailGtLeOne
  set D₁ := D - MatrixPderivGtNotAndCases + Q + (k : ℚ) • ringHomBound K t with hPowBound_73
  obtain ⟨H', hHImpl⟩ := hS K _ (Y.image (up K)) G' D₁ ((k : ℚ) • ringHomBound K t) (D + -MatrixPderivGtNotAndCases) (by simpa [hPowBound_73] using q2Impl)
    (by convert r2 _ _ q1Impl (addBound k (ringHomBound K t) (by positivity) (r1 _ _)) using 1; rw [hPowBound_73]; abel)
  obtain ⟨R, s1, s2⟩ := zMod_4 (D + (N : ℚ) • -MatrixPderivGtNotAndCases - -MatrixPderivGtNotAndCases - D₁)
  obtain ⟨H, hH⟩ := hS K _ H' G (D₁ + R) D₁ (D + (N : ℚ) • -MatrixPderivGtNotAndCases - -MatrixPderivGtNotAndCases) (by simpa using s1)
    (by convert s2 using 1; abel)
  have key : ∀ b V, Parshin.ValuationConditionConjCondition b.1 V → ∃ θ x p, ∃ l : submoduleAddSubmonoid K r, GeneralPositionImpl IsOpenIsConnectedCondition V θ ∧ GeneralPositionImpl (-MatrixPderivGtNotAndCases) V x ∧ x ∈ V ∧ ν b p ≤ 1 ∧
      (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ l.2 = 1 ∧
      (∀ a, GeneralPositionImpl D₁ V a → weierstrassPIdentity H' V = aevalIdentity_2 V a (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1}))) ∧
      ∀ a, GeneralPositionImpl (D₁ + R) V a → weierstrassPIdentity H V = aevalIdentity_2 V a (insert ((θ * x) • l) (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1}))) ∧
        ∀ g ∈ H, matrixZMod κ g ∈ aevalIdentity_2 V a (matrixIdentity_10 A A' '' ↑(Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c))) := by
    intro b V hV
    obtain ⟨u, θ, x, z, m, p, l, isUnitDet_2, toNNRealAlgebraMap, mvPolynomialInProof_10, hp, hp', top, hl⟩ := h.loc b V hV
    obtain ⟨-, g1, g2, -⟩ := o.gen K V
    obtain ⟨hDivMulCancelIdentity_3, -, -, mvPowerSeriesConstantCoeff_5⟩ := generalPositionNeZero o.gen t0 b V ((o.prodEqZero.under L Ω t hb K V).2 b hV) k
    have u0 := uNeZero isUnitDet_2
    have x0 := uNeZero mvPolynomialInProof_10
    have xV := aMemV_2 h.pos hl.xiImpl
    have low : ∀ a, GeneralPositionImpl D₁ V a → weierstrassPIdentity H' V = aevalIdentity_2 V a (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1})) := fun a ga => by
      rw [hHImpl V a _ _ ga ((g2 _ _ k).1 hDivMulCancelIdentity_3) (existsMemNeZeroOfNeBotTopUnique isUnitDet_2 mvPolynomialInProof_10), ← hl.low h.pos u0 x0 (uNeZero ga), Finset.coe_image]
      congr 1
      refine le_antisymm (submoduleLeW ?_) (submoduleLeW ?_)
      · rintro _ ⟨q, hq, rfl⟩
        rw [← algebraMapIdentity_269 t0 b k, div_mul_cancel₀ _ (pow_ne_zero _ mvPowerSeriesConstantCoeff_5)]
        exact aevalIdentityIffValuationBound a ⟨_, powLeOne_9 h.spanRange_3 b ((hY b).1 q hq).2, rfl⟩
      · rintro _ ⟨e, he, rfl⟩
        obtain ⟨c, hc, e1⟩ := (hY b).2 _ trivial (powLeMax_11 h.spanRange_3 b k he)
        rw [show a • up K e = (a / algebraMap Ω K (MeasurableSpaceMeasureCondition_4.valuationEqOne_2 b) ^ k) • up K (MeasurableSpaceMeasureCondition_4.valuationEqOne_2 b ^ k • e) by
          rw [algebraMapIdentity_30, smul_smul, map_pow, div_mul_cancel₀ _ (pow_ne_zero k mvPowerSeriesConstantCoeff_5)], e1, sumEqAlgebraMap, Finset.smul_sum]
        exact sum_mem fun q hq => by
          rw [smul_comm]
          exact submoduleMembership_6 (hV _ (hc q)) (aevalIdentityIffValuationBound _ (Set.mem_image_of_mem _ hq))
    refine ⟨θ, x, p, l, toNNRealAlgebraMap, mvPolynomialInProof_10, xV, hp, hp', hl.one, low, fun a ga => ?_⟩
    obtain ⟨a', placeMaxMembership⟩ := appIdentity_2 D₁ V
    have a0 := uNeZero ga
    have n0 : u * θ * x ^ N ≠ 0 := mul_ne_zero (mul_ne_zero u0 (uNeZero toNNRealAlgebraMap)) (pow_ne_zero _ x0)
    have e1 := hH V a a' _ ga placeMaxMembership ((g1 _ _ (existsMemNeZeroOfNeBotTopUnique isUnitDet_2 ((g2 _ _ N).1 mvPolynomialInProof_10))).2.2.2 _ _ mvPolynomialInProof_10).2
    rw [aevalIdentityIdentity_110 (low a' placeMaxMembership), div_mul_cancel₀ _ (uNeZero placeMaxMembership)] at e1
    refine ⟨e1.trans (hl.high h.pos u0 x0 a0 (uNeZero toNNRealAlgebraMap) (fun g hg => (comapIffValuation_5 V n0).1
      (top ▸ Finset.le_sup (f := fun g : submoduleAddSubmonoid K r => V.valuation g.2) hg)) ?_), fun g hg => ?_⟩
    · obtain ⟨g, hg, e⟩ := G.exists_mem_eq_sup (Finset.nonempty_iff_ne_empty.2 fun e => n0 <| by
        rw [e, Finset.sup_empty, bot_eq_zero] at top
        exact (map_eq_zero _).1 top.symm) fun g => V.valuation g.2
      have g0Impl : g.2 ≠ 0 := fun e' => n0 ((map_eq_zero V.valuation).1 (by rw [← top, e, e', map_zero]))
      exact ⟨g, hg, g0Impl, (comapIffValuation_5 V g0Impl).1 (top.symm.trans e).le⟩
    have sub : matrixIdentity_10 A A' '' Ψ ⊆ matrixIdentity_10 A A' '' ↑(Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c)) :=
      Set.image_mono (by simp)
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (e1.le (Submodule.subset_span hg))
    rw [← matrixZModIdentity_6, map_add]
    refine add_mem (uMembership_6 _ ?_ hy) (uMembership_6 _ (fun g hg => uMembership_8 _ (fun s hs => aevalIdentityMembership_2 a0 ?_ (sub hs))
      (hl.log g hg)) hy')
    · rintro _ (rfl | ⟨e, he, rfl⟩)
      · rw [map_smul, smul_smul]
        refine uMembership_8 _ (fun s hs => aevalIdentityMembership_2 a0 (aMemV_2 h.pos ?_) (sub hs)) hl.hMatrixZModMemAevalIdentity
        convert hl.mm using 1
        rw [← div_pow]
        congr 1
        field_simp
      · obtain ⟨c, hc, e2⟩ := hZImpl b
        have := matrixZModEqAlgebraMap_2 hA c (ht c) one_ne_zero 0 κ a0 a e
        rw [← map_smul, matrixZModIdentity_6, this]
        refine submoduleMembership_6 (by simpa [a0] using hV _ (e2 e he)) ?_
        rw [pow_zero, mul_one]
        exact aevalIdentityIffValuationBound a ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc), rfl⟩
    · convert xV using 1
      field_simp
  refine ⟨H, H', D₁ + R, k, ⟨h.spanRange_3, fun b V hV => ?_, h.flat,
    Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c), fun V hV a ga g hg => ?_⟩, fun V hV a a' ga placeMaxMembership w => ?_⟩
  · obtain ⟨θ, x, p, l, toNNRealAlgebraMap, mvPolynomialInProof_10, xV, hp, hp', l1, -, e⟩ := key b V hV
    obtain ⟨a, ga⟩ := appIdentity_2 (D₁ + R) V
    refine ⟨a, θ, x, ga, toNNRealAlgebraMap, mvPolynomialInProof_10, xV, p, hp, hp', (a * θ * x) • l.1, (e a ga).1.trans ?_⟩
    rw [aevalIdentity_2, Set.image_insert_eq, Set.image_insert_eq, Set.image_image, Set.union_insert, Set.union_singleton,
      Set.insert_comm, smul_smul, smul_smul, div_eq_mul_inv, ← mul_assoc]
    congr 3
    exact Prod.ext rfl (by simp [l1])
  · obtain ⟨b, hV⟩ := (o.prodEqZero.under L Ω t hb K V).1.1 hV
    obtain ⟨θ, x, p, l, -, -, -, -, -, -, -, e⟩ := key b V hV
    have := (e a ga).2 g hg
    rwa [aevalIdentity_2, Set.image_image] at this
  · obtain ⟨b, hV⟩ := (o.prodEqZero.under L Ω t hb K V).1.1 hV
    obtain ⟨θ, x, p, l, toNNRealAlgebraMap, mvPolynomialInProof_10, -, -, -, l1, e', e⟩ := key b V hV
    have z : ∀ y ∈ Submodule.span V (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1})), y.2 = 0 := fun y hy =>
      addMemLifts (LinearMap.snd K _ _) (U := ⊥) (by rintro _ (rfl | ⟨e, -, rfl⟩) <;> simp [up]) hy
    rw [e' a' placeMaxMembership, (e a ga).1, aevalIdentity_2, aevalIdentity_2, UltrafilterTendstoAtTopRepData.submoduleIff_39 (uNeZero placeMaxMembership), UltrafilterTendstoAtTopRepData.submoduleIff_39 (uNeZero ga),
      inv_smul_smul₀ (uNeZero placeMaxMembership), inv_smul_smul₀ (uNeZero ga)]
    refine ⟨fun hw => ⟨z w hw, Submodule.span_mono (Set.subset_insert _ _) hw⟩, fun ⟨h0, hw⟩ => ?_⟩
    obtain ⟨c, y, hy, rfl⟩ := Submodule.mem_span_insert.1 hw
    have : (c : K) = 0 := by simpa [mapsEq, z y hy, l1, uNeZero toNNRealAlgebraMap, uNeZero mvPolynomialInProof_10] using h0
    rwa [mapsEq, this, zero_smul, zero_add]

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData
