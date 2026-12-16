import P.TranscendenceValuations.SmoothHypersurfaceCharts.Local3
import P.TranscendenceValuations.SmoothHypersurfaceCharts.LoSubmatrix

open Matrix

namespace ProjectiveVarieties.K

theorem localInProof_8 : LocalImpl := by
  intro L ι σ Λ _ _ _ _ _ v sumLeMul
  refine ⟨fun k S h => ⟨fun u => ⟨(iSup_congr fun I => congrArg v (matrixInProof_59.powerSeriesExpand k S I)).trans (matrixInProof_59.powIdentity_19 sumLeMul u.1 u.2 fun J : σ → ι => (S.submatrix J id).det), matrixInProof_59.detEqOne_2 sumLeMul u.1 u.2,
    fun m x => matrixInProof_59.powIdentity_19 sumLeMul u.1 u.2 x⟩, ?_, fun l => ?_, fun f z => ?_⟩, fun F κ n g b m => ?_⟩
  · refine Eq.trans (iSup_congr fun I => ?_) (Real.iSup_mul_of_nonneg (v.nonneg h.det) fun I : σ → ι => v (S.submatrix I id).det).symm
    rw [← map_mul, ← det_mul]
    rfl
  · obtain ⟨I, e⟩ := matrixInProof_59.adjugateEqPerm l
    exact (v.pos e).trans_le (le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Finite.bddAbove_range _) I)
  · exact (Real.iSup_le (matrixInProof_59.only z) (v.nonneg _)).antisymm (le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Finite.bddAbove_range _) f)
  · obtain ⟨c, ⟨o, k, e, k1Impl, k2Impl⟩, z⟩ := matrixInProof_59.triImpl (F := F) (κ := κ) sumLeMul n Finset.univ (fun i _ _ _ => Finset.mem_univ i) g (fun i j => ⟨m i j, b i j⟩)
      fun _ j u => (u (Finset.mem_univ j)).elim
    exact ⟨k, c, e, k2Impl, fun i j => (k1Impl i j).2, fun i j => (o i j).2, fun i j => ⟨(k1Impl i j).1, (o i j).1, z i j⟩⟩

end ProjectiveVarieties.K
