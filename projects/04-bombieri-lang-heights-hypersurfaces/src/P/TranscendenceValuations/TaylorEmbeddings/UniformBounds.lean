import P.TranscendenceValuations.TranscendenceBasisExistence.GeneralPositionUniformBounds
import P.TranscendenceValuations.TaylorEmbeddings.IsTranscendenceBasisDown
set_option autoImplicit false

namespace UniformBounds.IsEquivIffValLeOneFgAdjoinOfFiniteTheory

theorem uniformBounds_98 : UniformBounds.IsAlgClosedCharZeroCondition_19 := fun uniformBounds sub down lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ _ fg prodEvalIdentity natDegreeBound sj lo c r gt =>
  prodEqZero φ sj c uniformBounds sub down lift fg prodEvalIdentity natDegreeBound lo r gt
theorem uniformBounds_89 : UniformBounds.IsAlgClosedCharZeroCondition_14 := by
  intro sub prodEqZero k Ω R _ _ _ _ _ _ _ _ fg tr O S _ _ φ sj lo c ⟨t, ht⟩ aevalLeMul gt
  obtain ⟨-, n, w, -, -, -, logMax_2, -⟩ := id gt
  obtain ⟨u, y, bu, natDegreeBound⟩ := existsIsTranscendenceBasisElim φ sj c lo tr ht aevalLeMul logMax_2
  exact prodEqZero k Ω R S Unit (Fin n) u y () O φ (fun j => (j.2 rfl).elim) fg bu natDegreeBound sj lo c (fun j => (j.2 rfl).elim) (ext sub _ gt)

end UniformBounds.IsEquivIffValLeOneFgAdjoinOfFiniteTheory
