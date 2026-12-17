import Statements.ShafarevichVarieties
import P.ShafarevichVarieties.EffectiveSzpiroAndCount.ShafarevichVarietiesHypersurfaces

theorem ShafarevichVarietiesProofA.definitions_agree :
    @ShafarevichVarieties.SmoothHypersurfaces.IsSmoothForm = @_root_.SmoothHypersurfaces.IsSmoothForm ∧
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @_root_.SmoothHypersurfaces.subst ∧
    @ShafarevichVarieties.SmoothHypersurfaces.Quantitative.GoodReduction = @_root_.SmoothHypersurfaces.Quantitative.GoodReduction ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @_root_.SmoothHypersurfaces.EffectiveCase.cond ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Szpiro = @_root_.SmoothHypersurfaces.EffectiveCase.Szpiro ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.Count = @_root_.SmoothHypersurfaces.EffectiveCase.Count :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ShafarevichVarietiesProofA.statement_eq_proof_type : ShafarevichVarieties.Hypersurfaces = ((type_of% @parameterInProof_3.countImpl) ∧ (type_of% @parameterInProof_3.computableHypersurfaceHeightBound)) :=
  rfl

theorem ShafarevichVarietiesProofA.theoremProved : ShafarevichVarieties.Hypersurfaces :=
  ShafarevichVarietiesProofA.statement_eq_proof_type.mpr ⟨parameterInProof_3.countImpl, parameterInProof_3.computableHypersurfaceHeightBound⟩
