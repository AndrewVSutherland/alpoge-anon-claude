import P.ArithmeticMiyaokaYau.SearchProcedure.EncodeVars
noncomputable section
namespace Arithmetic.EffectiveFormImpl
open MvPolynomial V.SchemeSetting SearchHeights Encodable EncodeNatEncodeTheory

theorem listMatrix : LamConditionTopConditionCondition := by
  intro T S C
  obtain ⟨subgroupInProof_12, hSubgroupList, subgroupInProof_125⟩ := S.list
  obtain ⟨N, cN, hN⟩ := searchProcedureIff_3 C
  obtain ⟨Z, matrixInProof_81, hZImpl⟩ := mvPolynomialIff_18 T
  obtain ⟨A, isAdicCompleteIdeal_2, hA⟩ := searchProcedureIff T
  obtain ⟨U, cUImpl, hU⟩ := searchProcedureIff_2 T
  obtain ⟨ExpLieCondition, hProg, encodeInProof_9⟩ := S.prog _ _ N cN
  obtain ⟨memPts, hMemPtsProg, encodeInProof_11⟩ := S.prog _ _ Z matrixInProof_81
  obtain ⟨subgroupZMod, hSubgroupZModProg, encodeInProof_10⟩ := S.prog _ _ A isAdicCompleteIdeal_2
  obtain ⟨subgroupInProof_50, hSubgroupProg, hGU⟩ := S.prog _ _ U cUImpl
  have memSupMapAddMem : lamInProof fun b : ℕ => memPts (subgroupInProof_12 (b + (subgroupInProof_12 (b * b + b) + 2) ^ 2)) := by fun_prop
  have nInProof_4 : lamInProof fun b : ℕ => subgroupInProof_50 ((b + subgroupInProof_12 ((b + 2) ^ 2 + 1) + 1) ^ 2) := by fun_prop
  have tA : lamInProof fun b : ℕ => subgroupZMod (subgroupInProof_12 b) := by fun_prop
  refine ⟨fun b => encode ([[(false, [])]] : List SearchProcedure) + memPts (subgroupInProof_12 (b + (subgroupInProof_12 (b * b + b) + 2) ^ 2)) + ExpLieCondition b +
    subgroupZMod (subgroupInProof_12 b) + subgroupInProof_50 ((b + subgroupInProof_12 ((b + 2) ^ 2 + 1) + 1) ^ 2),
    ((((lamInProof.const _).add memSupMapAddMem).add hProg).add tA).add nInProof_4, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun V p b => EncodeNatEncodeTheory.SearchProcedureEncodeCondition.mono (pGt_2 V p) (by omega)
  · exact fun V p b hp => EncodeNatEncodeTheory.SearchProcedureEncodeCondition.mono (memPtsEqZero T subgroupInProof_125 hZImpl encodeInProof_11 V p b hp) (by omega)
  · exact fun V R b h => EncodeNatEncodeTheory.SearchProcedureEncodeCondition.mono (notCongrGt hN encodeInProof_9 V R b h) (by omega)
  · exact fun V J _ R b hJImpl h => EncodeNatEncodeTheory.SearchProcedureEncodeCondition.mono (subgroupZModGt_2 hA encodeInProof_10 subgroupInProof_125 V J R b hJImpl h) (by omega)
  · exact fun V W R b h => EncodeNatEncodeTheory.SearchProcedureEncodeCondition.mono (powGtElim S hU hGU subgroupInProof_125 V W R b h) (by omega)
  · intro V R e b h he
    obtain ⟨E, hE, hR⟩ := existsSearchProcedureEncode S hU hGU subgroupInProof_125 V R e b h he
    exact ⟨E, hE.trans (by omega), hR⟩

end Arithmetic.EffectiveFormImpl
