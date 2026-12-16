import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

noncomputable section

namespace Arithmetic.Parshin.SpecialisationHeights

namespace MemMulProductTheory

open Filter FunctionFieldCurves IntermediateField
open scoped NNReal Pointwise Classical

variable {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem aevalEqC (i : K →+* Ω) (b : FieldPointAbsoluteValueStrictData L t) (a : K) :
    (⟨Ω, i, avImpl b.1⟩ : IsCompactContDiffCondition K).v ((⟨Ω, i, avImpl b.1⟩ : IsCompactContDiffCondition K).φ a) = (b.1 (i a) : ℝ) := rfl

theorem hwEq (i : K →+* Ω) (S : Finset K) (b b' : FieldPointAbsoluteValueStrictData L t)
    (h : ∀ a ∈ S, b.1 (i a) = b'.1 (i a)) :
    IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S = IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b'.1⟩ S := by
  show (⨆ a : S, (⟨Ω, i, avImpl b.1⟩ : IsCompactContDiffCondition K).v ((⟨Ω, i, avImpl b.1⟩ : IsCompactContDiffCondition K).φ a)) =
    ⨆ a : S, (⟨Ω, i, avImpl b'.1⟩ : IsCompactContDiffCondition K).v ((⟨Ω, i, avImpl b'.1⟩ : IsCompactContDiffCondition K).φ a)
  congr 1
  funext a
  rw [aevalEqC, aevalEqC, h a a.2]

theorem oneIdentity_199 (hM : BothOffVData L t) (i : K →+* Ω) (S : Finset K) :
    CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∀ a ∈ S, a ≠ 0 → b.1 (i a) = 1 := by
  refine Finset.induction_on S ?_ ?_
  · exact ⟨1, one_ne_zero, fun b _ a ha _ => by simp at ha⟩
  · intro c S _ ih
    by_cases hc0 : c = 0
    · obtain ⟨w, hw, hw'⟩ := ih
      refine ⟨w, hw, fun b hb a ha ha0 => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · exact absurd (h.trans hc0) ha0
      · exact hw' b hb a h ha0
    · have hc : CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => b.1 (i c) = 1 :=
        ⟨i c, (map_ne_zero i).mpr hc0, fun b hb => hb⟩
      obtain ⟨w, hw, hw'⟩ := hM.both _ _ hc ih
      refine ⟨w, hw, fun b hb a ha ha0 => ?_⟩
      rcases Finset.mem_insert.mp ha with h | h
      · rw [h]
        exact (hw' b hb).1
      · exact (hw' b hb).2 a h ha0

theorem logGt_9 (hM : BothOffVData L t) (hU : MaxGenCondition) (i : K →+* Ω) (S : Finset K)
    (hS : ∃ s ∈ S, s ≠ 0) : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S) := by
  obtain ⟨N, -, hN, -⟩ := hM.level ⟨⊥, inferInstance⟩ (S.image i)
  refine ⟨⟨N, fun b b' h => ?_⟩, ?_⟩
  · show Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S) = Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b'.1⟩ S)
    rw [hwEq i S b b' fun a ha => h _ (hN _ (Finset.mem_image_of_mem _ ha))]
  · obtain ⟨w, hw, hw'⟩ := oneIdentity_199 hM i S
    refine ⟨w, hw, fun b hb => ?_⟩
    have h1 := hw' b hb
    obtain ⟨s, hs, hs0⟩ := hS
    have extInProof := (hU K S S).1 ⟨Ω, i, avImpl b.1⟩
    obtain ⟨a, ha, he⟩ := extInProof.2.2.2.2 ⟨s, hs⟩
    have hle := extInProof.2.2.1 s hs
    rw [aevalEqC, h1 s hs hs0, he, aevalEqC] at hle
    have hsup : IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S = 1 := by
      rw [he, aevalEqC]
      by_cases ha0 : a = 0
      · rw [ha0, map_zero, map_zero] at hle
        norm_num at hle
      · rw [h1 a ha ha0]
        simp
    show Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S) = 0
    rw [hsup, Real.log_one]

theorem factorizationStrictBound (i : K →+* Ω) (b : FieldPointAbsoluteValueStrictData L t) {a : K} (ha : a ≠ 0) : 0 < (b.1 (i a) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ((map_ne_zero i).mpr ha)))

theorem logIdentity_190 (hU : MaxGenCondition) (i : K →+* Ω) (b : FieldPointAbsoluteValueStrictData L t) (S : Finset K) {s : K} (hs : s ∈ S)
    (hs0 : s ≠ 0) :
    Real.log (ModuliHeights.size (fun a => b.1 (i a)) (({s⁻¹} : Finset K) * S)) =
      Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S) - logLeNatAbs (b.1 (i s⁻¹)) := by
  have h1 : (1 : K) ∈ (({s⁻¹} : Finset K) * S) :=
    Finset.mem_mul.mpr ⟨s⁻¹, Finset.mem_singleton_self _, s, hs, inv_mul_cancel₀ hs0⟩
  have hNeInProof : (({s⁻¹} : Finset K) * S).Nonempty := ⟨1, h1⟩
  have hg1 : (1 : ℝ≥0) ≤ (({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a) := by
    have := Finset.le_sup (f := fun a => b.1 (i a)) h1
    simpa using this
  have hsize : ModuliHeights.size (fun a => b.1 (i a)) (({s⁻¹} : Finset K) * S) =
      (({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a) := by
    unfold ModuliHeights.size
    exact sup_eq_right.mpr hg1
  have hU' := (hU K (({s⁻¹} : Finset K) * S) (({s⁻¹} : Finset K) * S)).1 ⟨Ω, i, avImpl b.1⟩
  have hcoe : ((((({s⁻¹} : Finset K) * S).sup fun a => b.1 (i a)) : ℝ≥0) : ℝ) =
      IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ (({s⁻¹} : Finset K) * S) := by
    apply le_antisymm
    · obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup _ hNeInProof fun a => b.1 (i a)
      rw [he]
      exact hU'.2.2.1 a ha
    · obtain ⟨a, ha, he⟩ := hU'.2.2.2.2 hNeInProof
      rw [he, aevalEqC]
      exact_mod_cast Finset.le_sup (f := fun a => b.1 (i a)) ha
  have hmul := (appIdentity_18 i (hU K ({s⁻¹} : Finset K) S).2 (avImpl b.1)).1
  have honeImpl := ((hU K ({s⁻¹} : Finset K) S).1 ⟨Ω, i, avImpl b.1⟩).2.2.2.1 s⁻¹
  rw [aevalEqC] at honeImpl
  have hpos : 0 < IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S := by
    have := ((hU K S S).1 ⟨Ω, i, avImpl b.1⟩).2.2.1 s hs
    rw [aevalEqC] at this
    exact lt_of_lt_of_le (factorizationStrictBound i b hs0) this
  rw [hsize, hcoe, hmul, honeImpl, Real.log_mul (factorizationStrictBound i b (inv_ne_zero hs0)).ne' hpos.ne']
  unfold logLeNatAbs
  ring

theorem meanInProof (hA : NormValuationMeanVData) (hU : MaxGenCondition) : ArithmeticLocCondition := by
  intro K L Ω _ _ _ _ t ht i
  have hM := hA.mean L Ω t ht
  refine ⟨fun A f hf => ?_, fun S s hs hs0 => ⟨logGt_9 hM hU i S ⟨s, hs, hs0⟩, ?_⟩⟩
  · obtain ⟨S, T, -, -, hS, hT, logHeightLeFinrank⟩ := hf
    have he : (fun b : FieldPointAbsoluteValueStrictData L t => f ⟨Ω, i, avImpl b.1⟩) = fun b =>
        Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S) - Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ T) :=
      funext fun b => appIdentity_18 i logHeightLeFinrank (avImpl b.1)
    rw [he]
    exact hM.map₂ (fun x y => x - y) _ _ (sub_self 0) (logGt_9 hM hU i S hS)
      (logGt_9 hM hU i T hT)
  · have hs' : i s⁻¹ ≠ 0 := (map_ne_zero i).mpr (inv_ne_zero hs0)
    obtain ⟨hψ, finsuppSingle_54⟩ := hM.product _ hs'
    have hφ : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t =>
        Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S) - logLeNatAbs (b.1 (i s⁻¹)) :=
      hM.map₂ (fun x y => x - y) _ _ (sub_self 0) (logGt_9 hM hU i S ⟨s, hs, hs0⟩) hψ
    have hsum : (fun b : FieldPointAbsoluteValueStrictData L t => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S)) =
        (fun b : FieldPointAbsoluteValueStrictData L t => Real.log (IsCompactContDiffCondition.submoduleEqTop ⟨Ω, i, avImpl b.1⟩ S) - logLeNatAbs (b.1 (i s⁻¹))) +
          fun b => logLeNatAbs (b.1 (i s⁻¹)) := by
      funext b
      simp
    rw [hsum, hM.vInProof.add _ _ hφ hψ, finsuppSingle_54, add_zero]
    unfold ModuliHeights.ht
    congr 1
    funext b
    exact (logIdentity_190 hU i b S hs hs0).symm

end MemMulProductTheory

theorem meanInProof_3 : DualHeightTransferCondition := fun hA hU => MemMulProductTheory.meanInProof hA hU

end Arithmetic.Parshin.SpecialisationHeights
