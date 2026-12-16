import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace meanDegree

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem valuationIdentity_17 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (hW : PeriodPairMatrixPrimData b ν W)
    {p : V} (hp : p ∈ W) (h0 : p ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ ν p = b c := by
  obtain ⟨r, e, hs, he⟩ := hW
  obtain ⟨a, rfl⟩ := UnivSupCondition.yMemSubmodule_2 (e := e) p (hs ▸ hp)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (by simp) h0
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    fun j => b (a j)
  refine ⟨a i, fun hai => h0 ?_, by rw [he, hi]⟩
  have ha : ∀ j, a j = 0 := fun j => by
    have hj := Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j)
    rw [hi, hai, map_zero] at hj
    exact (Valuation.zero_iff b).mp (le_antisymm hj (by positivity))
  simp [ha]

theorem sumGt_51 {N : GenElimCondition L t} {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (hr : AlgOfSizeQuotOfSizeCondition N ν e) {g : Matrix (Fin r) (Fin r) Ω} (hg : ∀ i j, g i j ∈ N.1)
    {c : Fin r → Ω} {b b' : FieldPointAbsoluteValueStrictData L t} (hb' : UnivSupCondition b'.1 (ν b') fun i => c i • ∑ j, g i j • e j)
    (γ : Ω ≃ₐ[N.1] Ω) (hm : b.MatrixAlgCondition γ b') :
    UnivSupCondition b.1 (ν b) fun i => γ (c i) • ∑ j, g i j • e j := by
  have key : ∀ x y : Fin r → Ω, ∑ i, x i • (y i • ∑ j, g i j • e j) =
      ∑ j, (∑ i, x i * (y i * g i j)) • e j := by
    intro x y
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hfix : ∀ i j, γ (g i j) = g i j := fun i j => by
    simpa using γ.commutes (⟨g i j, hg i j⟩ : N.1)
  intro a
  have hγ : ∀ j, ∑ i, a i * (γ (c i) * g i j) = γ (∑ i, γ.symm (a i) * (c i * g i j)) := by
    intro j
    simp [map_sum, map_mul, hfix]
  have h2 := hr γ b b' hm fun j => ∑ i, γ.symm (a i) * (c i * g i j)
  have h3 := hb' fun i => γ.symm (a i)
  show ν b (∑ i, a i • (γ (c i) • ∑ j, g i j • e j)) = _
  rw [key a (fun i => γ (c i))]
  simp_rw [hγ]
  rw [← h2, ← key (fun i => γ.symm (a i)) c]
  refine h3.trans ?_
  congr 1
  funext i
  exact (hm _).trans (congrArg b.1 (γ.apply_symm_apply _))

theorem idealIdentity_10 {W : Submodule Ω V} [FiniteDimensional Ω W] {f : Fin (finrank Ω W) → V}
    (hf : ∀ i, f i ∈ W) (hli : LinearIndependent Ω f) : Submodule.span Ω (Set.range f) = W := by
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hf)
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

theorem valuationIdentity_6 (hM : BothOffVData L t) (hD : TopologicalSpaceLogCondition L t V V V) (b0Impl : FieldPointAbsoluteValueStrictData L t)
    {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {W : Submodule Ω V} (hW : SubmoduleSpanCondition_2 ν W) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ℕ) (H : ι → Fin r → V), (∀ m i, H m i ∈ W ∧ H m i ≠ 0) ∧
      ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ m, ∃ d : Fin r → Ω, UnivSupCondition b.1 (ν b) (fun i => d i • H m i) ∧
        Submodule.span Ω (Set.range fun i => d i • H m i) = W := by
  have := (hW.1 b0Impl).instFiniteDimensionalFractionRing
  obtain ⟨hli, hspImpl⟩ := linearIndependentEqW W
  have hA : SubmoduleSpanCondition_2 ν (Submodule.span Ω (Set.range (algebraMapIdentity W))) := by rw [hspImpl]; exact hW
  obtain ⟨-, -, ⟨N, hN⟩, hon⟩ := hD.basis ν _ (algebraMapIdentity W) hA hli
  obtain ⟨s, hs⟩ := hM.finite N _ hon
  have hdes : ∀ b' : s, ∃ (g : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω)
      (c : Fin (finrank Ω W) → Ω), (∀ i j, g i j ∈ N.1) ∧
        UnivSupCondition b'.1.1 (ν b'.1) fun i => c i • ∑ j, g i j • algebraMapIdentity W j := by
    intro b'
    refine hD.algebraicIndependentGtIdeal N ν _ (algebraMapIdentity W) b'.1 hli hN ?_
    rw [hspImpl]; exact hW.1 _
  choose g c hg hc using hdes
  let H : Option s → Fin (finrank Ω W) → V :=
    fun m => m.elim (algebraMapIdentity W) fun b' i => ∑ j, g b' i j • algebraMapIdentity W j
  have hHW : ∀ m i, H m i ∈ W := by
    rintro (_ | b') i
    · exact framePreMembership W i
    · exact W.sum_mem fun j _ => W.smul_mem _ (framePreMembership W j)
  have hH0 : ∀ m i, H m i ≠ 0 := by
    rintro (_ | b') i h
    · exact hli.ne_zero i h
    · have h1 := (hc b').apply i
      change ∑ j, g b' i j • algebraMapIdentity W j = 0 at h
      rw [h, smul_zero, (hc b').toFunEqZero] at h1
      exact zero_ne_one h1
  refine ⟨Option s, inferInstance, _, H, fun m i => ⟨hHW m i, hH0 m i⟩, fun b => ?_⟩
  have hspanImpl : ∀ m (d : Fin (finrank Ω W) → Ω), UnivSupCondition b.1 (ν b) (fun i => d i • H m i) →
      Submodule.span Ω (Set.range fun i => d i • H m i) = W := fun m d h =>
    idealIdentity_10 (fun i => W.smul_mem _ (hHW m i)) h.linearIndependentGtPow
  rcases hs b with h | ⟨b', hb', hValuationIff⟩
  · have h' : UnivSupCondition b.1 (ν b) fun i => (1 : Fin (finrank Ω W) → Ω) i • H none i := by
      simpa [H] using h
    exact ⟨none, 1, h', hspanImpl _ _ h'⟩
  · obtain ⟨γ, hm⟩ := hM.conj N b b' hValuationIff
    have h := sumGt_51 hN (hg ⟨b', hb'⟩) (hc ⟨b', hb'⟩) γ hm
    exact ⟨some ⟨b', hb'⟩, _, h, hspanImpl _ _ h⟩

theorem aevalNeIdeal (hM : BothOffVData L t) (hD : TopologicalSpaceLogCondition L t V V V)
    (hG : ∀ φ : FieldPointAbsoluteValueStrictData L t → ℝ≥0, (∀ b, ∃ c, c ≠ 0 ∧ φ b = b.1 c) → SubmoduleColIdentityCondition (fun b => logLeNatAbs (φ b)) →
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b, A.sup b.1 = φ b * max 1 (b.1 t) ^ k)
    {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {W : Submodule Ω V} (hW : SubmoduleSpanCondition_2 ν W) {p : V} (hp : p ∈ W)
    (h0 : p ≠ 0) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω,
      ∀ b : FieldPointAbsoluteValueStrictData L t, A.sup b.1 = (ν b p)⁻¹ * max 1 (b.1 t) ^ k := by
  refine hG (fun b => (ν b p)⁻¹) ?_ ?_
  · intro b
    obtain ⟨c, hc, h⟩ := valuationIdentity_17 (hW.1 b) hp h0
    exact ⟨c⁻¹, inv_ne_zero hc, by rw [h, map_inv₀]⟩
  · have h1 := (hD.line ν W p hW hp h0).1
    have h2 := hM.map₂ (fun x _ => -x) _ 0 (by simp) h1 oneNeZeroMap
    simpa [logInvEq] using h2

end meanDegree

theorem meanDegree : ArithmeticConditionCondition_64 := by
  intro k hG L Ω _ _ _ t h V _ _ ν W hW
  have hM := k.meanInProof h
  have hD := k.spanRange_3.degree L Ω t h V V V
  obtain ⟨b0Impl⟩ := k.algebraMapIff_4 h
  obtain ⟨ι, _, r, H, hH, hcov⟩ := meanDegree.valuationIdentity_6 hM hD b0Impl hW
  have hsmImpl : ∀ b : FieldPointAbsoluteValueStrictData L t, ∀ (c : Ω), ∀ p ∈ W, ν b (c • p) = b.1 c * ν b p := by
    intro b c p hp
    obtain ⟨r', e', hs', heImpl⟩ := hW.1 b
    exact heImpl.smul c (hs' ▸ hp)
  have hl : ∀ x : ι × Fin r, ∃ k₀ : ℕ, ∀ n ≥ k₀, ∃ A : Finset Ω,
      ∀ b : FieldPointAbsoluteValueStrictData L t, A.sup b.1 = (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n :=
    fun x => meanDegree.aevalNeIdeal hM hD (hG L Ω t h).2.2 hW (hH x.1 x.2).1 (hH x.1 x.2).2
  choose k₀ hk₀ using hl
  refine ⟨Finset.univ.sup k₀, fun n hn => ?_⟩
  have hA : ∀ x : ι × Fin r, ∃ A : Finset Ω,
      ∀ b : FieldPointAbsoluteValueStrictData L t, A.sup b.1 = (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n :=
    fun x => hk₀ x n ((Finset.le_sup (Finset.mem_univ x)).trans hn)
  choose A hA using hA
  refine ⟨Finset.univ.biUnion fun x => (A x).image fun a => a • H x.1 x.2, fun b => ⟨?_, ?_⟩⟩
  · intro q hq
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hq
    obtain ⟨x, a, ha, rfl⟩ := hq
    refine ⟨W.smul_mem a (hH x.1 x.2).1, ?_⟩
    have hle : b.1 a ≤ (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n := by
      rw [← hA x b]; exact Finset.le_sup ha
    obtain ⟨c, hc, hν⟩ := meanDegree.valuationIdentity_17 (hW.1 b) (hH x.1 x.2).1 (hH x.1 x.2).2
    have hNeInProof : ν b (H x.1 x.2) ≠ 0 := by rw [hν]; exact (Valuation.ne_zero_iff _).mpr hc
    rw [hsmImpl b a _ (hH x.1 x.2).1]
    calc b.1 a * ν b (H x.1 x.2)
        ≤ (ν b (H x.1 x.2))⁻¹ * max 1 (b.1 t) ^ n * ν b (H x.1 x.2) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = max 1 (b.1 t) ^ n := by rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hNeInProof, one_mul]
  · intro v hvImpl submoduleZMod_125
    obtain ⟨m, d, hon, hspanImpl⟩ := hcov b
    have hd : ∀ i, b.1 (d i) * ν b (H m i) = 1 := fun i => by
      rw [← hsmImpl b _ _ (hH m i).1]; exact hon.apply i
    obtain ⟨a, rfl⟩ := UnivSupCondition.yMemSubmodule_2 (e := fun i => d i • H m i) v (hspanImpl ▸ hvImpl)
    have hv' : ν b (∑ i, a i • (d i • H m i)) = Finset.univ.sup fun j => b.1 (a j) := hon a
    have hMPos : 0 < max 1 (b.1 t) ^ n := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
    have hai : ∀ i, b.1 (a i) ≤ max 1 (b.1 t) ^ n := fun i => by
      rw [hv'] at submoduleZMod_125
      exact (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ i)).trans submoduleZMod_125
    have hsup : ∀ i, (A (m, i)).sup b.1 = b.1 (d i) * max 1 (b.1 t) ^ n := fun i => by
      rw [hA (m, i) b, inv_eq_of_mul_eq_one_left (hd i)]
    have hFderivDistinct : ∀ i, b.1 (d i) ≠ 0 := fun i h => by simpa [h] using hd i
    have hpos : ∀ i, b.1 (d i) * max 1 (b.1 t) ^ n ≠ 0 := fun i => mul_ne_zero (hFderivDistinct i) hMPos.ne'
    have hα : ∀ i, ∃ α ∈ A (m, i), b.1 α = b.1 (d i) * max 1 (b.1 t) ^ n := fun i => by
      have hNeInProof : (A (m, i)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h
        have h' := hsup i
        rw [h, Finset.sup_empty] at h'
        exact hpos i h'.symm
      obtain ⟨α, hα, he⟩ := Finset.exists_mem_eq_sup _ hNeInProof b.1
      exact ⟨α, hα, he ▸ hsup i⟩
    choose α hMulEqSubMem_2 hLogEqBy_14 using hα
    have hα0 : ∀ i, α i ≠ 0 := fun i h => by
      have h' := hLogEqBy_14 i
      rw [h, map_zero] at h'
      exact hpos i h'.symm
    refine ⟨fun q => ∑ i, if q = α i • H m i then a i * d i / α i else 0, fun q => ?_, ?_⟩
    · apply Valuation.map_sum_le
      intro i _
      split_ifs
      · rw [map_div₀, map_mul, hLogEqBy_14 i, mul_comm (b.1 (a i)), mul_div_mul_left _ _ (hFderivDistinct i),
          div_le_iff₀ hMPos, one_mul]
        exact hai i
      · simp
    · simp only [Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem : α i • H m i ∈ Finset.univ.biUnion fun x => (A x).image fun a => a • H x.1 x.2 :=
        Finset.mem_biUnion.mpr ⟨(m, i), Finset.mem_univ _, Finset.mem_image.mpr ⟨α i, hMulEqSubMem_2 i, rfl⟩⟩
      simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
      rw [smul_smul, smul_smul, div_mul_cancel₀ _ (hα0 i)]

end Arithmetic.Parshin.NodalReduction
