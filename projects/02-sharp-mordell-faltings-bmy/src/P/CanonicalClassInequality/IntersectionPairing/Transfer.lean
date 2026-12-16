import P.CanonicalClassInequality.IntersectionPairing.LeadInter

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace PermEquivPermData

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : FintFieldAlgRedData L}

theorem powerSeriesExpand {g : F → ℝ} (h : LeadCondition g) {e : Ω} {z u : F} (k : ℤ) (m : Ω →₀ ℤ) (he : e ≠ 0) (hz : z ≠ 0)
    (hm : ∀ ξ ∈ m.support, z - algebraMap Ω F ξ ≠ 0) (hu : u ≠ 0) :
    g (e • (z ^ k * m.prod (fun ξ j => (z - algebraMap Ω F ξ) ^ j) * u)) =
      g (algebraMap Ω F e) + k * g z + ∑ ξ ∈ m.support, m ξ * g (z - algebraMap Ω F ξ) + g u := by
  have h1 : ∀ ξ ∈ m.support, (z - algebraMap Ω F ξ) ^ m ξ ≠ 0 := fun ξ hξ => zpow_ne_zero _ (hm ξ hξ)
  have h2 : m.prod (fun ξ j => (z - algebraMap Ω F ξ) ^ j) ≠ 0 := Finset.prod_ne_zero_iff.2 h1
  have h3 := mul_ne_zero (zpow_ne_zero k hz) h2
  rw [Algebra.smul_def, h _ _ ((map_ne_zero _).2 he) (mul_ne_zero h3 hu), h _ _ h3 hu, h _ _ (zpow_ne_zero k hz) h2,
    h.adjoinEqPow_2 hz, Finsupp.prod, h.inlMemInr _ _ h1, Finset.sum_congr rfl fun ξ hξ => h.adjoinEqPow_2 (hm ξ hξ) (m ξ)]
  ring

theorem transfer {R : Type} [CommRing R] (M : EtaleCoordinates Ω F S) (β : S.endInProof) (m : Ω →₀ ℤ) (o : PlaceImpl Ω F → ℤ)
    (g : PlaceImpl Ω F → R) (g' : Ω → R) (hm : ∀ ξ ∈ m.support, ∃! x, M.Over x β ∧ x.val (M.par β) = ξ)
    (ho : ∀ x, M.Over x β → o x = m (x.val (M.par β)))
    (hg : ∀ x, M.Over x β → o x ≠ 0 → g x = g' (x.val (M.par β))) :
    ∑ᶠ (x) (_ : M.Over x β), (o x : R) * g x = ∑ ξ ∈ m.support, (m ξ : R) * g' ξ := by
  choose pt hptImpl huniq using hm
  rw [finsum_cond_eq_sum_of_cond_iff (fun x => (o x : R) * g x) (p := fun x => M.Over x β)
    (t := m.support.attach.image fun ξ => pt ξ.1 ξ.2), Finset.sum_image,
    ← Finset.sum_attach m.support]
  · refine Finset.sum_congr rfl fun ξ _ => ?_
    obtain ⟨h1, h2⟩ := hptImpl ξ.1 ξ.2
    have h3 := ho _ h1
    rw [h2] at h3
    rw [hg _ h1 (h3 ▸ Finsupp.mem_support_iff.1 ξ.2), h2, h3]
  · intro ξ _ finiteIndexInProof _ h
    exact Subtype.ext ((hptImpl ξ.1 ξ.2).2.symm.trans ((congrArg (fun x => PlaceImpl.val x (M.par β)) h).trans
      (hptImpl finiteIndexInProof.1 finiteIndexInProof.2).2))
  · intro x hx
    constructor
    · intro h
      have h0 : x.val (M.par β) ∈ m.support := by
        rw [Finsupp.mem_support_iff, ← ho x h]
        rintro h0
        simp [h0] at hx
      exact Finset.mem_image.2 ⟨⟨_, h0⟩, Finset.mem_attach _ _, (huniq _ h0 x ⟨h, rfl⟩).symm⟩
    · intro h
      obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 h
      exact (hptImpl ξ.1 ξ.2).1

variable [IrreducibleSubmoduleCondition Ω F] {t : Ω}

theorem valuationLePow_3 (k : SchemeBranchSmoothCurveIntegralData) (ht : ElimInrCondition L t) (X : Frame Ω F) {b : FieldPointAbsoluteValueStrictData L t} {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b.1 M)
    (β : S.endInProof) {f : F} (hf : f ≠ 0) : ∃ (ε : ℝ) (j : ℤ) (m : Ω →₀ ℤ), (β ∉ S.rangeBound → j = 0) ∧
      (∀ ξ ∈ m.support, ∃! x, M.Over x β ∧ x.val (M.par β) = ξ) ∧
      (∀ x, M.Over x β → x.valuationIdentity f = m (x.val (M.par β))) ∧ logLeNatAbs (M.v β.1 f) = ε ∧
      (M.idealInProof Ω β f : ℝ) = j + ∑ ξ ∈ m.support, (m ξ : ℝ) ∧
      (β ∈ S.rangeBound → logLeNatAbs (M.v (S.topInProof β).1 f) = ε + j * M.lengthInProof β + ∑ ξ ∈ m.support, m ξ * logLeNatAbs (b.1 ξ) ∧
        (M.idealInProof Ω (S.topInProof β) f : ℝ) = -j) ∧
      ∀ x, M.Over x β → x.valuationIdentity f = 0 → logLeNatAbs (b.1 (x.val f)) =
        ε + j * logLeNatAbs (b.1 (x.val (M.par β))) + ∑ ξ ∈ m.support, m ξ * logLeNatAbs (b.1 (x.val (M.par β) - ξ)) := by
  have hC := k.aevalEqAlgebraMap
  have hV := k.scaleInProof ht hM
  obtain ⟨e, j, m, u, he, hj, hm, hu, rfl, ho⟩ := k.loc.factor L Ω F t ht X b S M hM β f hf
  obtain ⟨-, c2, c3Impl, -⟩ := k.loc.coord L Ω F t ht X b S M hM β
  obtain ⟨d1, d2, -⟩ := k.loc.clear L Ω F t ht X b S M hM β
  have hz : M.par β ≠ 0 := fun h => by simp [h] at c3Impl
  have hξ : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by
    have := (d1 ξ (hm ξ hξ)).1
    simp [h] at this
  have hu1 := hu.2 β (by simp)
  have hslImpl : LeadCondition fun a => (M.idealInProof Ω β a : ℝ) := fun a a' ha ha' => by simp [hV.mulEqAdd_3 β a a' ha ha']
  have s1 : ∀ a, M.v β.1 a = 1 → M.idealInProof Ω β a = β.2.valuationIdentity (M.red β.1 a) := fun a ha => by
    simpa using hV.qEqIdeal β a 1 (by simpa using ha)
  have e1 := powerSeriesExpand hslImpl j m he hz hξ hu.lamNeZero
  simp only [hV.submoduleInProof_136 β e he, s1 _ c3Impl, (hM.par β).2.1, s1 _ hu1.1,
    β.2.valuationIdentityEqZero_2 hC hu1.2] at e1
  rw [Finset.sum_congr rfl (g := fun ξ => (m ξ : ℝ)) fun ξ hξ => by
    rw [s1 _ (d1 ξ (hm ξ hξ)).1, (d1 ξ (hm ξ hξ)).2.1, (hM.par β).2.1]; simp] at e1
  refine ⟨logLeNatAbs (b.1 e), j, m, hj, fun ξ hξ => c2 ξ (hm ξ hξ), ho, ?_, by simpa using e1, fun hβ => ⟨?_, ?_⟩, ?_⟩
  · have := powerSeriesExpand (haMapMulGt (M.v β.1)) j m he hz hξ hu.lamNeZero
    rw [Finset.sum_eq_zero fun ξ hξ => by rw [(d1 ξ (hm ξ hξ)).1, valueEqZero_15, mul_zero]] at this
    simpa [hM.ext, c3Impl, hu1.1, valueEqZero_15] using this
  · have := powerSeriesExpand (haMapMulGt (M.v (S.topInProof β).1)) j m he hz hξ hu.lamNeZero
    rw [Finset.sum_congr rfl (g := fun ξ => (m ξ : ℝ) * logLeNatAbs (b.1 ξ)) fun ξ hξ => by
      rw [(d1 ξ (hm ξ hξ)).2.2 hβ]] at this
    simpa [hM.ext, hu.topEqOne_3, valueEqZero_15, EtaleCoordinates.lengthInProof] using this
  · have h1 := k.valuationIdentity_5 ht hM β hf
    have h2 := transfer (R := ℤ) M β m _ (fun _ => 1) (fun _ => 1) (fun ξ hξ => c2 ξ (hm ξ hξ)) ho fun _ _ _ => rfl
    simp only [Int.cast_id, mul_one] at h2
    rw [h2, if_pos hβ] at h1
    have h3 := congrArg (Int.cast : ℤ → ℝ) h1
    push_cast at h3 e1
    linarith
  · intro x hx h0
    have hp : x.oneLeFinrank 0 (M.par β) := (hM.par β).1.1 x hx
    rw [← leadIdentity_5 b.1 h0, powerSeriesExpand (leadInProof_3 hC b.1 x) j m he hz hξ hu.lamNeZero,
      leadIdentity_5 b.1 (hC.ratFunc Ω F x e he), x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2,
      leadIdentity_5 b.1 (hu.1 x hx).1, hOneIdentity_29.oneIdentity_44 b.1 (hu.1 x hx).2, valueEqZero_15, add_zero]
    congr 1
    · congr 1
      by_cases hβ : β ∈ S.rangeBound
      · rw [leadIdentity_5 b.1 (d2 hβ x hx)]
      · simp [hj hβ]
    · refine Finset.sum_congr rfl fun ξ h => ?_
      have hvImpl : x.val (M.par β - algebraMap Ω F ξ) = x.val (M.par β) - ξ := by
        rw [x.valuationBound_11 hC hp (x.algebraMapInProof_4 hC.ratFunc ξ), x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]
      have hNeInProof : x.val (M.par β) - ξ ≠ 0 := fun h' => Finsupp.mem_support_iff.1 h (by
        rw [← sub_eq_zero.1 h', ← ho x hx, h0])
      rw [leadIdentity_5 b.1 ((x.valuationIdentityIff_2 hC (hξ ξ h)
        (x.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop hp (x.algebraMapInProof_4 hC.ratFunc ξ))).1 (hvImpl ▸ hNeInProof)), hvImpl]

end PermEquivPermData

theorem hfAckBound : FamQuantitativeCondition_8 := by
  intro k L Ω F _ _ _ _ _ _ t ht X b S M hM β f f' hf hf' hd
  obtain ⟨ε, j, m, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩ := PermEquivPermData.valuationLePow_3 k ht X hM β hf
  obtain ⟨ε', j', m', b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2⟩ := PermEquivPermData.valuationLePow_3 k ht X hM β hf'
  have hs : ∑ ξ ∈ m.support, (m ξ : ℝ) * ∑ finiteIndexInProof ∈ m'.support, m' finiteIndexInProof * logLeNatAbs (b.1 (ξ - finiteIndexInProof)) =
      ∑ finiteIndexInProof ∈ m'.support, (m' finiteIndexInProof : ℝ) * ∑ ξ ∈ m.support, m ξ * logLeNatAbs (b.1 (finiteIndexInProof - ξ)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun finiteIndexInProof _ => Finset.sum_congr rfl fun ξ _ => ?_
    rw [b.1.map_sub_swap]
    ring
  unfold symbolEqPow
  rw [PermEquivPermData.transfer M β m _ _ (fun ξ => ε' + j' * logLeNatAbs (b.1 ξ) + ∑ finiteIndexInProof ∈ m'.support, m' finiteIndexInProof * logLeNatAbs (b.1 (ξ - finiteIndexInProof))) a2 a3
      fun x hx h => phiInProof_2 x hx ((hd x hx).resolve_left h),
    PermEquivPermData.transfer M β m' _ _ (fun ξ => ε + j * logLeNatAbs (b.1 ξ) + ∑ finiteIndexInProof ∈ m.support, m finiteIndexInProof * logLeNatAbs (b.1 (ξ - finiteIndexInProof))) b2Impl b3Impl
      fun x hx h => a7 x hx ((hd x hx).resolve_right h), a4Impl, b4Impl, ackBound_2, pointSubmoduleLePow]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm _ (j : ℝ), mul_left_comm _ (j' : ℝ),
    ← Finset.mul_sum, hs]
  by_cases hβ : β ∈ S.rangeBound
  · rw [if_pos hβ, if_pos hβ, (ackBound_3 hβ).1, (ackBound_3 hβ).2, (phiInProof hβ).1, (phiInProof hβ).2]
    ring
  · rw [if_neg hβ, if_neg hβ, a1 hβ, b1Impl hβ]
    push_cast
    ring

end Arithmetic.Parshin.Inter
