import P.CanonicalClassInequality.WeightedNodeInequality.AddMemSupHG
import P.CanonicalClassInequality.WeightedNodeInequality.HcAlgebraMap

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

open LatticeChernInequality in
theorem matrixConditionImage : LamConditionCondition_2 := by
  intro K _ _
  have h0 : MatrixCondition_6 (0 : IsPrimeTrdegCondition K) := ⟨{1}, fun V => by simp [oneIdentity_51]⟩
  have h1 : ∀ D D' : IsPrimeTrdegCondition K, MatrixCondition_6 D → MatrixCondition_6 D' → MatrixCondition_6 (D + D') := fun D D' ⟨S, h⟩ ⟨S', h'⟩ =>
    ⟨(S ×ˢ S').image fun p => p.1 * p.2, fun V => by
      rw [addBound_14, h, h', Finset.sup_image, Finset.sup_product_left, mul_comm, ← UltrafilterTendstoAtTopRepData.supIdentity_4]
      exact Finset.sup_congr rfl fun a _ => by simp [mul_comm (S'.sup _), ← UltrafilterTendstoAtTopRepData.supIdentity_4]⟩
  have h2 : ∀ (q : ℚ) (D : IsPrimeTrdegCondition K), 0 ≤ q → MatrixCondition_6 D → MatrixCondition_6 (q • D) := fun q D hq ⟨S, h⟩ => by
    choose f hf using fun s : K => IsAlgClosed.exists_pow_nat_eq (s ^ q.num.toNat) q.den_pos
    refine ⟨S.image f, fun V => aEqB_12 q.den_ne_zero ?_⟩
    obtain ⟨s, hs, e⟩ := S.exists_mem_eq_sup (Finset.nonempty_iff_ne_empty.2 fun e => valueNeZero_25 D V (by
      simp [h, e, bot_eq_zero])) V.valuation
    have : (S.image f).sup V.valuation = V.valuation (f s) :=
      le_antisymm (Finset.sup_le fun a ha => by
        obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
        rw [← powIff_8 q.den_ne_zero, ← map_pow, ← map_pow, hf, hf, map_pow, map_pow]
        exact pow_le_pow_left₀ zero_le (e ▸ Finset.le_sup ha') _) (Finset.le_sup (Finset.mem_image_of_mem _ hs))
    rw [this, ← map_pow, hf, map_pow, ← e, ← h, ← powIdentity_25, ← powIdentity_25, smul_smul, Rat.den_mul_eq_num,
      ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)]
  refine ⟨fun ι _ s => ?_, h1, h2, fun D => ?_⟩
  · rw [idealInclusion]
    split_ifs
    · exact ⟨_, finsuppEqSup _⟩
    · exact h0
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, h0, by simpa using h0⟩
  | add f g hf hg =>
    obtain ⟨⟨D, a, b⟩, D', a', b'⟩ := And.intro hf hg
    exact ⟨D + D', h1 _ _ a a', by convert h1 _ _ b b' using 1; abel⟩
  | single S q =>
    refine ⟨|q| • Finsupp.single S 1, h2 _ _ (abs_nonneg q) ⟨_, finsuppEqSup S⟩, ?_⟩
    convert h2 _ _ (sub_nonneg.2 (le_abs_self q)) ⟨_, finsuppEqSup S⟩ using 1
    simp [sub_smul]

theorem prodEqAevalIdentity {K W : Type} [Field K] [AddCommGroup W] [Module K W] {V : ValuationSubring K} {S : Finset K} {a : K}
    (ha : a ≠ 0) (h : S.sup V.valuation = V.valuation a) (G : Set W) :
    Submodule.span V (Set.image2 (· • ·) (S : Set K) G) = aevalIdentity_2 V a G := by
  refine le_antisymm (Submodule.span_le.2 ?_) (submoduleLeW fun g hg => ?_)
  · rintro _ ⟨s, hs, g, hg, rfl⟩
    exact aevalIdentityMembership_2 ha ((comapIffValuation_5 V ha).1 (h ▸ Finset.le_sup hs)) hg
  · exact addMemLifts (LinearMap.toSpanSingleton K W g) (fun s hs => Submodule.subset_span ⟨s, hs, g, hg, rfl⟩)
      ((valuationIff_18 V S a).2 h.ge)

open LatticeChernInequality in
theorem imageLamSubmodule : AddCommMonoidCondition := by
  intro K W _ _ _ _ G₁ G₂ D D₁ D₂ ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
  refine ⟨Finset.image₂ (· • ·) S₁ G₁ ∪ Finset.image₂ (· • ·) S₂ G₂, fun V u u₁ lamSubmodule g g₁ g₂ => ?_⟩
  rw [weierstrassPIdentity, Finset.coe_union, Submodule.span_union, Finset.coe_image₂, Finset.coe_image₂,
    prodEqAevalIdentity (div_ne_zero (uNeZero g) (uNeZero g₁)) (by rw [← h₁, subIdentity_14, map_div₀, gEqZero.1 g, gEqZero.1 g₁]),
    prodEqAevalIdentity (div_ne_zero (uNeZero g) (uNeZero g₂)) (by rw [← h₂, subIdentity_14, map_div₀, gEqZero.1 g, gEqZero.1 g₂])]

open LatticeChernInequality in
theorem closedOver : ArithmeticCondition_278 := by
  intro o L Ω K _ _ _ _ _ t x hb hK B hI
  have := hK.closed
  have existsNumberFieldFinrank : ∀ (D : IsPrimeTrdegCondition K) (S : Finset K), (∀ V, Over L Ω V → logHeightLeFinrank_2 D V = S.sup V.valuation) → EffectiveFormCondition L Ω B D := by
    intro D S h N hN
    have hS : ∃ s ∈ S, s ≠ 0 := by
      by_contra! h0
      refine valueNeZero_25 D ⊤ ?_
      rw [h ⊤ fun _ => trivial]
      exact le_zero_iff.1 (Finset.sup_le fun s hs => by simp [h0 s hs])
    rw [hI.symm, (ReadCondition.natDegreeNeEval (D' := Finsupp.single ⟨S, hS⟩ 1) fun V hV =>
      (h V hV).trans (finsuppEqSup ⟨S, hS⟩ V).symm).right hI, hI.symm]
    exact hI.finInProof_2 _ N hN
  refine ⟨fun D ⟨S, h⟩ => existsNumberFieldFinrank D S fun V _ => h V, fun r G G' D D' ε e M hS he hM =>
    existsNumberFieldFinrank _ (G'.image (e.coord (Fin.last r).castSucc)) fun V hV => ?_⟩
  have last : ∀ w, e.repr w (Fin.last _) = w.2 := fun w =>
    LinearMap.congr_fun (e.ext (f₁ := e.coord (Fin.last _)) (f₂ := LinearMap.snd K _ _) fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Basis.coord_apply, Basis.repr_self, he.2]
        simp
      · rw [Basis.coord_apply, Basis.repr_self, he.1]
        simp [up, (Fin.castSucc_lt_last i).ne]) w
  obtain ⟨y, hy⟩ := appIdentity_2 (M (Fin.last r).castSucc) V
  obtain ⟨u, hu⟩ := appIdentity_2 D V
  obtain ⟨u', hu'⟩ := appIdentity_2 D' V
  have u0 := uNeZero hu
  have hHuIdentity := uNeZero hu'
  have y0Impl := uNeZero hy
  rw [addBound_14, subIdentity_14, ← gEqZero.1 hy, ← gEqZero.1 hu, ← gEqZero.1 hu', ← map_div₀, ← map_mul]
  refine le_antisymm ((valuationIff_18 V _ _).1 ?_) (Finset.sup_le fun a ha => ?_)
  · obtain ⟨w, hw, h1, h2⟩ := hM.1 V hV _ y hy
    have := addMemLifts (e.coord (Fin.last r).castSucc) (U := weierstrassPIdentity (G'.image (e.coord (Fin.last r).castSucc)) V)
      (fun s hs => Submodule.subset_span (Finset.mem_image_of_mem _ hs)) ((hS V hV u u' hu hu' (u⁻¹ • w)).2
        ⟨by rw [Prod.smul_snd, ← last, h1 _ (Fin.castSucc_lt_last _), smul_zero], by rwa [smul_inv_smul₀ u0]⟩)
    convert this using 1
    simp only [map_smul, Basis.coord_apply, h2, smul_eq_mul]
    ring
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨h1, h2⟩ := (hS V hV u u' hu hu' (u'⁻¹ • g)).1 (by rw [smul_inv_smul₀ hHuIdentity]; exact Submodule.subset_span hg)
    have := hM.2 V hV _ y _ hy ⟨_, h2, fun j hj => by
      rw [show j = Fin.last _ from Fin.ext (by have := j.2; simp [Fin.lt_def] at hj ⊢; omega), last, Prod.smul_snd, h1,
        smul_zero], rfl⟩
    refine (comapIffValuation_5 V (mul_ne_zero (div_ne_zero y0Impl u0) hHuIdentity)).2 ?_
    convert this using 1
    simp only [map_smul, Basis.coord_apply, Finsupp.smul_apply, smul_eq_mul]
    field_simp

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData
