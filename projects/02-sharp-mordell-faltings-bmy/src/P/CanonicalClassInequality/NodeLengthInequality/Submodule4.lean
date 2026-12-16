import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

namespace LamFramesCondition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : FintFieldAlgRedData L}

def idealIdentity_3 (M : EtaleCoordinates Ω F S) (P : Finset S.endInProof) (ω : F) (β : S.endInProof) : F :=
  if β ∈ P ∨ S.topInProof β ∈ P then M.par β + ω * M.par (S.topInProof β) else 1

def submoduleInProof_110 {ρ : ℕ} (g : submoduleAddSubmonoid F ρ) (s : F) (e : Fin ρ → Ω) (φ : F) : ExplicitConstantsFormCarrier Ω F ρ := ⟨g, s, e, 1, φ⟩

omit [Algebra L Ω] in
theorem isIntegralIff_3 {b : Valuation Ω ℝ≥0} {M : EtaleCoordinates Ω F S} {β : S.endInProof}
    (hR : ∀ a, a ∈ M.idealMvPowerSeries β ↔ ∀ V : ValuationSubring F, ValuationConditionConjCondition b V → (∀ a' ∈ M.idealMvPowerSeries β, a' ∈ V) → a ∈ V) {a : F}
    (h : ∀ V : ValuationSubring F, (∀ a' ∈ M.idealMvPowerSeries β, a' ∈ V) → a ∈ V) : a ∈ M.idealMvPowerSeries β :=
  (hR a).2 fun V _ hV => h V hV

omit [Field L] in
theorem rangeBoundIffOnePoint {L : Type} [Field L] {S : FintFieldAlgRedData L} (β : S.endInProof) : β ∈ S.rangeBound ↔ S.topInProof β ≠ β := by
  simp [FintFieldAlgRedData.rangeBound]

theorem topMemRangeBound {L : Type} [Field L] {S : FintFieldAlgRedData L} (β : S.endInProof) : S.topInProof β ∈ S.rangeBound ↔ β ∈ S.rangeBound := by
  rw [rangeBoundIffOnePoint, rangeBoundIffOnePoint, S.hTopIdentity]
  exact ne_comm

theorem singleInProof_20 {ρ : ℕ} (c : F) (o : Fin ρ → F) :
    c • ((o, 0) : submoduleAddSubmonoid F ρ) = ∑ j, o j • (c • ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
  ext x
  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, mul_comm]
  · simp [Prod.snd_sum]

end LamFramesCondition

open LamFramesCondition in
theorem spanCondition_2 : SpanCondition_7 := by
  intro k prodEqZero hPointSubmoduleBound hSp hId hSLImpl L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG τ
  have logNonneg_4 : ValuationEtaleCoordinatesSlopePar b.1 M := hP.model.pre
  have hd0Impl : ∀ i, 0 ≤ S.d i := (hPointSubmoduleBound L Ω F t hB hg E.X b S M hP.model P hP).1
  have hR : ∀ β a, a ∈ M.idealMvPowerSeries β ↔ ∀ V : ValuationSubring F, ValuationConditionConjCondition b.1 V → (∀ a' ∈ M.idealMvPowerSeries β, a' ∈ V) → a ∈ V :=
    fun β => ((prodEqZero.rings L Ω F t hB E.X b S M logNonneg_4).2 β).2.2.1
  have hgen : ∀ β ∈ S.rangeBound, M.gen E.X (S.topInProof β) = -M.gen E.X β :=
    fun β hβ => (k.loc.parInProof L Ω F t hB E.X b S M logNonneg_4 β hβ).1
  have integerInProof_3 := (prodEqZero.integerInProof_3 L Ω F t hB E.X b S M logNonneg_4).1
  have hDetIdentityDistinct : ∀ β, G β ≠ 0 := hG.rangeEqTop.ne
  obtain ⟨s₀, hs₀, realInProof_68⟩ := hSp L Ω F t hB E.X b S M logNonneg_4 G hG.rangeEqTop (fun i => by
    have := hG.deg i; omega)
  have side : ∀ ω : F, ω = 1 ∨ ω = -1 → ∃ (s : Finset F) (W : F → Fin ρ → F),
      (∀ σ ∈ s, ∀ β, σ / (G β * idealIdentity_3 M P ω β * (M.gen E.X β)⁻¹) ∈ M.idealMvPowerSeries β ∧
        (if β ∈ P ∨ S.topInProof β ∈ P then -ω * (σ / (G β * idealIdentity_3 M P ω β * (M.gen E.X β)⁻¹)) else 0) ∈ M.idealMvPowerSeries β) ∧
      (∀ σ ∈ s, ∀ β, CardSubmoduleCondition_3 E.X M P lam G β (W σ, σ) (σ / (G β * idealIdentity_3 M P ω β * (M.gen E.X β)⁻¹))
        (if β ∈ P ∨ S.topInProof β ∈ P then -ω * (σ / (G β * idealIdentity_3 M P ω β * (M.gen E.X β)⁻¹)) else 0)) ∧
      ∀ β, G β * idealIdentity_3 M P ω β * (M.gen E.X β)⁻¹ ≠ 0 ∧
        ∃ σ ∈ s, σ ≠ 0 ∧ G β * idealIdentity_3 M P ω β * (M.gen E.X β)⁻¹ / σ ∈ M.idealMvPowerSeries β := by
    intro ω hω
    obtain ⟨hEvalIdeal, hqv⟩ := hId L Ω F t hB E.X b S M logNonneg_4 P hP.sub ω hω (idealIdentity_3 M P ω) (fun β => rfl)
    have mG := ((prodEqZero.mul L Ω F t hB E.X b S M logNonneg_4).2 G hG.rangeEqTop).2.1 _ hEvalIdeal
    have hLogNonnegIdentity_6 := ((prodEqZero.mul L Ω F t hB E.X b S M logNonneg_4).2 _ mG.1).2.1 _ integerInProof_3.1
    obtain ⟨s, hs, hs'⟩ := hSp L Ω F t hB E.X b S M logNonneg_4 _ hLogNonnegIdentity_6.1 (fun i => by
      have h1 := (hLogNonnegIdentity_6.2.2 i).2.1
      have h2 := (mG.2.2 i).2.1
      have h3 := (integerInProof_3.2.2 i).1
      have := hG.deg i
      have := hqv i
      have := hd0Impl i
      omega)
    have hNeInProof : ∀ β, G β * idealIdentity_3 M P ω β * (M.gen E.X β)⁻¹ ≠ 0 := fun β => hLogNonnegIdentity_6.1.ne β
    have hc : ∀ σ ∈ s, ∀ β, σ / (G β * idealIdentity_3 M P ω β * (M.gen E.X β)⁻¹) ∈ M.idealMvPowerSeries β ∧
        (if β ∈ P ∨ S.topInProof β ∈ P then -ω * (σ / (G β * idealIdentity_3 M P ω β * (M.gen E.X β)⁻¹)) else 0) ∈ M.idealMvPowerSeries β := by
      intro σ hσ β
      refine ⟨hs σ hσ β, ?_⟩
      split_ifs
      · refine isIntegralIff_3 (hR β) fun V hV => ?_
        have := hV _ (hs σ hσ β)
        rcases hω with rfl | rfl
        · simpa using V.neg_mem _ this
        · simpa using this
      · exact isIntegralIff_3 (hR β) fun V _ => V.zero_mem
    have hW : ∀ σ ∈ s, ∃ W : Fin ρ → F, ∀ β, CardSubmoduleCondition_3 E.X M P lam G β (W, σ)
        (σ / (G β * idealIdentity_3 M P ω β * (M.gen E.X β)⁻¹))
        (if β ∈ P ∨ S.topInProof β ∈ P then -ω * (σ / (G β * idealIdentity_3 M P ω β * (M.gen E.X β)⁻¹)) else 0) := by
      intro σ hσ
      refine hSLImpl L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG σ _ _ fun β => ⟨?_, ?_, ?_⟩
      · exact (hc σ hσ β).1
      · exact (hc σ hσ β).2
      · have h0 := hNeInProof β
        by_cases hβ : β ∈ P ∨ S.topInProof β ∈ P
        · have hn : β ∈ S.rangeBound := hβ.elim (fun h => hP.sub h) fun h => (topMemRangeBound β).1 (hP.sub h)
          have ho : S.topInProof β ∈ P ∨ S.topInProof (S.topInProof β) ∈ P := by rw [S.hTopIdentity]; exact hβ.symm
          simp only [idealIdentity_3, hβ, ↓reduceIte] at h0
          obtain ⟨⟨h1, h2⟩, h3⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
          simp only [matrixLog, idealIdentity_3, hβ, ho, ↓reduceIte, hgen β hn]
          have h3Impl : M.gen E.X β ≠ 0 := fun h => h3 (by simp [h])
          field_simp
        · have ho : ¬(S.topInProof β ∈ P ∨ S.topInProof (S.topInProof β) ∈ P) := by rw [S.hTopIdentity]; exact fun h => hβ h.symm
          simp only [idealIdentity_3, hβ, ↓reduceIte] at h0
          obtain ⟨⟨h1, -⟩, h3⟩ := (mul_ne_zero_iff.1 h0).imp_left           mul_ne_zero_iff.1
          have h3Impl : M.gen E.X β ≠ 0 := fun h => h3 (by simp [h])
          simp only [matrixLog, idealIdentity_3, hβ, ho, ↓reduceIte, zero_mul, add_zero]
          field_simp
    choose! W hW using hW
    exact ⟨s, W, hc, hW, fun β => ⟨hNeInProof β, hs' β |>.imp fun σ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩⟩
  obtain ⟨s₁, W₁, hc₁, hW₁, hs₁⟩ := side 1 (.inl rfl)
  obtain ⟨s₂, W₂, hc₂, hW₂, hs₂⟩ := side (-1) (.inr rfl)
  obtain ⟨d, hd, m1, prodEqMul, maxLeMaxRightMap, modelInProof, sizeInProof, modelInProof_3, lieInProof_5, modelInProof_4⟩ : ∃ d : Finset (ExplicitConstantsFormCarrier Ω F ρ),
      (∀ i ∈ d, (∃ j, i = submoduleInProof_110 0 0 (Pi.single j 1) 0) ∨ (∃ φ, i = submoduleInProof_110 0 0 0 φ) ∨ (∃ a ∈ s₀, i = submoduleInProof_110 0 a 0 0) ∨
        (∃ j, ∃ a ∈ s₀, i = submoduleInProof_110 (Pi.single j a, 0) 0 0 0) ∨ (∃ σ ∈ s₁, i = submoduleInProof_110 (W₁ σ, σ) 0 0 0) ∨
        (∃ σ ∈ s₂, i = submoduleInProof_110 (W₂ σ, σ) 0 0 0)) ∧
      (∀ j, submoduleInProof_110 0 0 (Pi.single j 1) 0 ∈ d) ∧ submoduleInProof_110 0 0 0 (algebraMap Ω F τ) ∈ d ∧
      (∀ β ∈ S.rangeBound, submoduleInProof_110 0 0 0 (M.par β) ∈ d) ∧ (∀ a ∈ s₀, ∀ a' ∈ s₀, submoduleInProof_110 0 0 0 (a' / a) ∈ d) ∧
      (∀ a ∈ s₀, submoduleInProof_110 0 a 0 0 ∈ d) ∧ (∀ j, ∀ a ∈ s₀, submoduleInProof_110 (Pi.single j a, 0) 0 0 0 ∈ d) ∧
      (∀ σ ∈ s₁, submoduleInProof_110 (W₁ σ, σ) 0 0 0 ∈ d) ∧ (∀ σ ∈ s₂, submoduleInProof_110 (W₂ σ, σ) 0 0 0 ∈ d) := by
    refine ⟨(Finset.univ.image fun j : Fin ρ => submoduleInProof_110 0 0 (Pi.single j 1) 0) ∪ {submoduleInProof_110 0 0 0 (algebraMap Ω F τ)} ∪
      S.rangeBound.image (fun β => submoduleInProof_110 0 0 0 (M.par β)) ∪ (s₀ ×ˢ s₀).image (fun p => submoduleInProof_110 0 0 0 (p.2 / p.1)) ∪
      s₀.image (fun a => submoduleInProof_110 0 a 0 0) ∪
      (Finset.univ ×ˢ s₀).image (fun p : Fin ρ × F => submoduleInProof_110 (Pi.single p.1 p.2, 0) 0 0 0) ∪
      s₁.image (fun σ => submoduleInProof_110 (W₁ σ, σ) 0 0 0) ∪ s₂.image (fun σ => submoduleInProof_110 (W₂ σ, σ) 0 0 0),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hi
      rcases hi with (((((((⟨j, -, rfl⟩ | rfl) | ⟨β, -, rfl⟩) | ⟨p, -, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨p, hp, rfl⟩) |
        ⟨σ, hσ, rfl⟩) | ⟨σ, hσ, rfl⟩)
      · exact .inl ⟨j, rfl⟩
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inr (.inl ⟨a, ha, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨p.1, p.2, (Finset.mem_product.1 hp).2, rfl⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨σ, hσ, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨σ, hσ, rfl⟩))))
    all_goals simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    · exact fun j => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨j, Finset.mem_univ _, rfl⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (trivial)))))))
    · exact fun β hβ => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨β, hβ, rfl⟩))))))
    · exact fun a ha a' ha' => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨(a, a'), Finset.mem_product.2 ⟨ha, ha'⟩, rfl⟩)))))
    · exact fun a ha => Or.inl (Or.inl (Or.inl (Or.inr (⟨a, ha, rfl⟩))))
    · exact fun j a ha => Or.inl (Or.inl (Or.inr (⟨(j, a), Finset.mem_product.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩)))
    · exact fun σ hσ => Or.inl (Or.inr (⟨σ, hσ, rfl⟩))
    · exact fun σ hσ => Or.inr (⟨σ, hσ, rfl⟩)
  have := hB.char
  have hb2 : b.1 2 = 1 := by
    have := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at this
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have hLam_15 : (2 : Ω) ≠ 0 := fun h => by simp [h] at hb2
    have := (map_ne_zero (algebraMap Ω F)).2 hLam_15
    rwa [map_ofNat] at this
  have htwo : ∀ β, (2 : F)⁻¹ ∈ M.idealMvPowerSeries β := fun β => (hR β _).2 fun V hH _ => by
    have := hH (2⁻¹) (by rw [map_inv₀, hb2, inv_one])
    rwa [map_inv₀, map_ofNat] at this
  have hValuationSubring_3 : ∀ V : ValuationSubring F, ∀ i ∈ d, i.g ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V := fun V i hi =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have hsingle : ∀ j (a c : F), c ≠ 0 →
      ((Pi.single j a : Fin ρ → F), (0 : F)) = (a / c) • (c • ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
    intro j a c hc
    rw [smul_smul, div_mul_cancel₀ _ hc]
    ext x
    · simp [Pi.single_apply]
    · simp
  refine ⟨d, ⟨fun i hi => ?_, ?_⟩, fun β V hV => ?_, fun β V hV => ?_, ⟨_, prodEqMul, rfl⟩, fun β hβ => ⟨_, maxLeMaxRightMap β hβ, rfl⟩,
    fun β hβ => ?_⟩
  · rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, -, rfl⟩ | ⟨j, a, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩ <;> rfl
  · ext x
    simp only [mvPolynomialSubring, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, -, rfl⟩ | ⟨j, a, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
      · exact .inr ⟨j, rfl⟩
      all_goals exact .inl rfl
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨_, prodEqMul, rfl⟩
      · exact ⟨_, m1 j, rfl⟩
  ·
    show d.sup (fun i => V.valuation i.s) = V.valuation (G β)
    obtain ⟨a, ha, ha0, hPolynomialEqZero_2, -⟩ := realInProof_68 β
    refine le_antisymm (Finset.sup_le fun i hi => ?_)
      (le_trans ((comapIffValuation_5 V ha0).2 (hV _ hPolynomialEqZero_2)) (Finset.le_sup (f := fun i => V.valuation i.s) (sizeInProof a ha)))
    rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a', ha', rfl⟩ | ⟨j, a', -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
    · simp [submoduleInProof_110]
    · simp [submoduleInProof_110]
    · exact (comapIffValuation_5 V (hDetIdentityDistinct β)).2 (hV _ (hs₀ a' ha' β))
    · simp [submoduleInProof_110]
    · simp [submoduleInProof_110]
    · simp [submoduleInProof_110]
  ·
    have hLam : ∀ (g : submoduleAddSubmonoid F ρ) (a a' : F), a ∈ M.idealMvPowerSeries β → a' ∈ M.idealMvPowerSeries β → CardSubmoduleCondition_3 E.X M P lam G β g a a' →
        g ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
          {inrLeValuation E.X M P lam β, inrLeValuation E.X M P lam (S.topInProof β)})) := by
      rintro g a a' ha ha' ⟨o, ho, rfl⟩
      rw [smul_add, smul_add, smul_comm (G β) a, smul_comm (G β) a', singleInProof_20]
      refine add_mem (add_mem (Submodule.sum_mem _ fun j _ => ?_) ?_) ?_
      · exact submoduleMembership_6 (hV _ (ho j)) (Submodule.subset_span ⟨_, .inl ⟨j, rfl⟩, rfl⟩)
      · exact submoduleMembership_6 (hV _ ha) (Submodule.subset_span ⟨_, .inr (.inl rfl), rfl⟩)
      · exact submoduleMembership_6 (hV _ ha') (Submodule.subset_span ⟨_, .inr (.inr rfl), rfl⟩)
    apply le_antisymm
    · refine Submodule.span_le.2 fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨j, a, ha, rfl⟩ | ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · show ((Pi.single j a : Fin ρ → F), (0 : F)) ∈ _
        rw [hsingle j a (G β) (hDetIdentityDistinct β)]
        exact submoduleMembership_6 (hV _ (hs₀ a ha β)) (Submodule.subset_span ⟨_, .inl ⟨j, rfl⟩, rfl⟩)
      · exact hLam _ _ _ (hc₁ σ hσ β).1 (hc₁ σ hσ β).2 (hW₁ σ hσ β)
      · exact hLam _ _ _ (hc₂ σ hσ β).1 (hc₂ σ hσ β).2 (hW₂ σ hσ β)
    · have he : ∀ j, G β • ((Pi.single j 1 : Fin ρ → F), (0 : F)) ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V := by
        intro j
        obtain ⟨a, ha, ha0, hPolynomialEqZero_2, -⟩ := realInProof_68 β
        have : G β • ((Pi.single j 1 : Fin ρ → F), (0 : F)) =
            (G β / a) • ((Pi.single j a : Fin ρ → F), (0 : F)) := by
          rw [hsingle j a (G β) (hDetIdentityDistinct β), smul_smul, div_mul_div_cancel₀ ha0, div_self (hDetIdentityDistinct β), one_smul]
        rw [this]
        exact submoduleMembership_6 (hV _ hPolynomialEqZero_2) (hValuationSubring_3 V _ (modelInProof_3 j a ha))
      have step : ∀ (g : submoduleAddSubmonoid F ρ) (o : Fin ρ → F) (u a' : F), g ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V → (∀ j, o j ∈ M.idealMvPowerSeries β) → u ≠ 0 →
          u⁻¹ ∈ M.idealMvPowerSeries β → g = G β • ((o, 0) + u • inrLeValuation E.X M P lam β + a' • inrLeValuation E.X M P lam (S.topInProof β)) →
          G β • inrLeValuation E.X M P lam β + (a' / u) • (G β • inrLeValuation E.X M P lam (S.topInProof β)) ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V := by
        intro g o u a' hg ho hu hu' heImpl
        have hFinrankEqBy_5 : G β • ((o, 0) : submoduleAddSubmonoid F ρ) ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V := by
          rw [singleInProof_20]
          exact Submodule.sum_mem _ fun j _ => submoduleMembership_6 (hV _ (ho j)) (he j)
        have h1 : g - G β • ((o, 0) : submoduleAddSubmonoid F ρ) =
            u • (G β • inrLeValuation E.X M P lam β + (a' / u) • (G β • inrLeValuation E.X M P lam (S.topInProof β))) := by
          rw [heImpl]
          match_scalars <;> field_simp
          ring
        have h2 : G β • inrLeValuation E.X M P lam β + (a' / u) • (G β • inrLeValuation E.X M P lam (S.topInProof β)) =
            u⁻¹ • (g - G β • ((o, 0) : submoduleAddSubmonoid F ρ)) := by
          rw [h1, inv_smul_smul₀ hu]
        rw [h2]
        exact submoduleMembership_6 (hV _ hu') (sub_mem hg hFinrankEqBy_5)
      obtain ⟨hValueNeZero_31, σ₁, hPowIdentity_12, hIsoZero_2, hu₁⟩ := hs₁ β
      obtain ⟨hCenterNeTop, σ₂, hPowIdentity_13, hIsoZero, hu₂⟩ := hs₂ β
      obtain ⟨o₁, ho₁, he₁⟩ := hW₁ σ₁ hPowIdentity_12 β
      obtain ⟨o₂, ho₂, he₂⟩ := hW₂ σ₂ hPowIdentity_13 β
      have X₁ := step _ o₁ _ _ (hValuationSubring_3 V _ (lieInProof_5 σ₁ hPowIdentity_12)) ho₁ (div_ne_zero hIsoZero_2 hValueNeZero_31) (by rwa [inv_div]) he₁
      have X₂ := step _ o₂ _ _ (hValuationSubring_3 V _ (modelInProof_4 σ₂ hPowIdentity_13)) ho₂ (div_ne_zero hIsoZero hCenterNeTop) (by rwa [inv_div]) he₂
      have hgvImpl : G β • inrLeValuation E.X M P lam β ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V ∧ G β • inrLeValuation E.X M P lam (S.topInProof β) ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V := by
        by_cases hc : β ∈ P ∨ S.topInProof β ∈ P
        · simp only [hc, ↓reduceIte] at X₁ X₂
          rw [mul_div_assoc, div_self (div_ne_zero hIsoZero_2 hValueNeZero_31), mul_one, neg_one_smul, ← sub_eq_add_neg] at X₁
          rw [mul_div_assoc, div_self (div_ne_zero hIsoZero hCenterNeTop), mul_one, neg_neg, one_smul] at X₂
          have h2 := hV _ (htwo β)
          constructor
          · have : G β • inrLeValuation E.X M P lam β = (2 : F)⁻¹ • ((G β • inrLeValuation E.X M P lam β - G β • inrLeValuation E.X M P lam (S.topInProof β)) +
                (G β • inrLeValuation E.X M P lam β + G β • inrLeValuation E.X M P lam (S.topInProof β))) := by
              rw [show ∀ x y : submoduleAddSubmonoid F ρ, (x - y) + (x + y) = (2 : F) • x from fun x y => by module, smul_smul,
                inv_mul_cancel₀ ofMulPow_2, one_smul]
            rw [this]
            exact submoduleMembership_6 h2 (add_mem X₁ X₂)
          · have : G β • inrLeValuation E.X M P lam (S.topInProof β) = (2 : F)⁻¹ • ((G β • inrLeValuation E.X M P lam β + G β • inrLeValuation E.X M P lam (S.topInProof β)) -
                (G β • inrLeValuation E.X M P lam β - G β • inrLeValuation E.X M P lam (S.topInProof β))) := by
              rw [show ∀ x y : submoduleAddSubmonoid F ρ, (x + y) - (x - y) = (2 : F) • y from fun x y => by module, smul_smul,
                inv_mul_cancel₀ ofMulPow_2, one_smul]
            rw [this]
            exact submoduleMembership_6 h2 (sub_mem X₂ X₁)
        · simp only [hc, ↓reduceIte, zero_div, zero_smul, add_zero] at X₁
          refine ⟨X₁, ?_⟩
          by_cases hn : β ∈ S.rangeBound
          · have ho : ¬(S.topInProof β ∈ P ∨ S.topInProof (S.topInProof β) ∈ P) := by rw [S.hTopIdentity]; exact fun h => hc h.symm
            have hl : lam (S.topInProof β) = lam β := funext fun j => by         simpa [hc] using hF.jumpImpl β j
            have : inrLeValuation E.X M P lam (S.topInProof β) = -inrLeValuation E.X M P lam β := by
              simp only [inrLeValuation, matrixLog, hc, ho, ↓reduceIte, hl, hgen β hn, div_neg, neg_smul]
            rw [this, smul_neg]
            exact neg_mem X₁
          · have : S.topInProof β = β := not_not.1 fun h => hn ((rangeBoundIffOnePoint β).2 h)
            rw [this]
            exact X₁
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with ⟨j, rfl⟩ | rfl | rfl
      · exact he j
      · exact hgvImpl.1
      · exact hgvImpl.2
  ·
    obtain ⟨a, ha, ha0, hPolynomialEqZero_2, hsmImpl⟩ := realInProof_68 β
    obtain ⟨a', ha', h1, h2, h3⟩ := hsmImpl hβ
    refine ⟨_, modelInProof a ha a' ha', ?_, h1, h2, h3⟩
    refine isIntegralIff_3 (hR β) fun V hV => ?_
    have := mul_mem (hV _ (hs₀ a' ha' β)) (hV _ hPolynomialEqZero_2)
    have e : a' / G β * (G β / a) = a' / a := by field_simp [hDetIdentityDistinct β]
    simpa [submoduleInProof_110, e] using this

end Arithmetic.Parshin.CanonicalClassInequality
