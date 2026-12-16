import P.FunctionFieldValuations.LaurentExpansions.Points
import P.FunctionFieldValuations.LaurentExpansions.SmoothSmoothBijContDiffOnData

namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V IsLocalRing AevalAevalCImageSubsetNonunitsTheory
open scoped Classical

theorem injValuationSubring (h : ForAllDataValuationSubringData) : LaurentExpansions.SubmoduleUnivCondition := by
  intro K L _ _ _ _ _ _ W hW m x y d C hxy hg hd hC
  have g : GenerateGenerateContractData := h.toGenerateGenerateContractData
  obtain ⟨Q, inj, rfl, rfl⟩ : ∃ Q : Fin (m + 1) → valuationSubringInProof K L, Function.Injective Q ∧ Q 0 = x ∧ (fun j => Q j.succ) = y :=
    ⟨Fin.cons x y, Fin.cons_injective_iff.2 hxy, rfl, rfl⟩
  obtain ⟨f₀, measureInProof_22, s₀⟩ := powNonneg_2 g hW inj (by omega)
  obtain ⟨f, ν, st, ht⟩ := existsMatrixCondition g hW measureInProof_22 s₀
  obtain ⟨⟨o, -⟩, -, p, -, r⟩ := h.valuationSubringInProof_24 K L W hW f _ Q ν ht 0
  obtain ⟨e1, e2⟩ := h.valuationSubringInProof_20 K L (Q 0) (comapSubmodule_5 (Q 0) f)
  obtain ⟨J, hJImpl⟩ := e1.1 o
  choose! z z1Impl z2Impl powMemAddSubmonoid using h.valuationSubringInProof_76 K L W hW f _ Q ν ht 0 J hJImpl
  have ins := fun k hk => h.valuationSubringInProof_79 K L W hW f _ Q ν ht 0 J hJImpl k _ (z1Impl k hk) (powMemAddSubmonoid k hk)
  have e : detLog W f (bijectiveKer W (Q 0)) = subringInProof_112 ν 0 := (ν.centre 0).symm
  obtain ⟨n, w, q, w1Impl, w2Impl, q1Impl, sys⟩ := h.systemInProof_8 K L W hW f ν.tr (Q 0) (comapSubmodule_5 (Q 0) f)
    (fun c => by simp [c, valuationSubringInProof.valuationIdentity] at o) (fun a ha => by rw [e] at ha ⊢; exact (r a ha).2.1)
    ((Finset.Icc (2 * genusImpl K L) (4 * genusImpl K L + 1)).image fun k => z k * comapSubmodule_5 (Q 0) f ^ k) fun a ha => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
      rw [e]; exact (ins k (Finset.mem_Icc.1 hk).1).1
  rw [e] at w2Impl
  obtain ⟨η, hOneBound_26, hNormEqBy, hValuePos_3, hMulEqLeMulOfOneLeLeft_3, hLtInProof⟩ := h.valuationSubringInProof_65 K L W hW f _ Q ν ht 0 st (by omega) d C hd hC
  have le := (h.contractInProof K L W hW f ν.tr _ ((h.basic K L W hW).2.2.2.2 (Q 0)).1).2.2.1
  rw [e] at le
  refine ⟨⟨n, comapSubmodule_5 (Q 0) f, w, q, z⟩, ⟨o, fun i => ((p _).1 (w2Impl i)).2 _ e, sys, fun k hk => ⟨z1Impl k hk.1,
    w1Impl (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 hk)), ?_⟩⟩,
    ⟨fun i => (r _ (w2Impl i)).1, q1Impl, fun k hk j => (ins k hk.1).2 _⟩, η, ?_, ?_,
    h.forAllData_10 K L W hW f _ Q ν ht st d C hd hC η (withZeroExpLeExpLe ?_ hOneBound_26) hNormEqBy⟩
  · have := (e2 J hJImpl (z k)).2.1 k (by simpa using withZeroIff.1 (z1Impl k hk.1) (Q 0))
    rw [zpow_natCast, z2Impl k hk.1] at this
    exact this.symm
  · rwa [Fin.sum_univ_succ, add_sub_assoc, add_sub_cancel_left] at hOneBound_26
  · have : d (comapSubmodule_5 (Q 0) f) = d f := by simp
    dsimp only
    rw [this]
    exact valuationEqOne_11 hValuePos_3 (le hMulEqLeMulOfOneLeLeft_3) (le hLtInProof)
  · exact nsmul_le_nsmul_right (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) _

end Arithmetic.FunctionFieldValuations.LaurentExpansions
