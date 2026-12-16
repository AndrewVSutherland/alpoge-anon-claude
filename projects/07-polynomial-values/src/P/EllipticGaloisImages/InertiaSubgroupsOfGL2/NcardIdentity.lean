module

public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.ZModEquiv
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.MatrixNeZero
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.AlgebraMapEqZero
public import P.EllipticGaloisImages.InertiaSubgroupsOfGL2.MatrixEqNcard

@[expose] public section

namespace Corollaries

variable {p : ℕ} [Fact p.Prime]

theorem ncardIdentity_3 {g : GL (Fin 2) (ZMod p)}
    (hg : g ∉ Subgroup.center (GL (Fin 2) (ZMod p))) (hp : ¬ p ∣ orderOf g) :
    {x | zModEquiv p g x = x}.ncard = 2 := by
  set f := algebraMap (ZMod p) (GaloisField p 2)
  set M : Matrix (Fin 2) (Fin 2) (ZMod p) := (g : Matrix (Fin 2) (Fin 2) (ZMod p))
  set G := Matrix.GeneralLinearGroup.map f g
  have hG : (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) = f.mapMatrix M := rfl
  have htrImpl : Matrix.trace (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)) = f M.trace := by
    rw [hG]; simp [Matrix.trace_fin_two]
  have hdetImpl : (G : Matrix (Fin 2) (Fin 2) (GaloisField p 2)).det = f M.det := by
    rw [hG, RingHom.map_det]
  have hDiscrDistinct : M.trace ^ 2 - 4 * M.det ≠ 0 := by
    intro h
    apply matrixNeZero_30 hg hp
    rw [Matrix.det_fin_two]
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at h
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.trace_fin_two]
    simp
    linear_combination -h
  obtain ⟨z, hz⟩ := algebraMapEqZero_12 (p := p) (-M.trace) M.det
  have key := matrixEqNcard G ⟨z, by rw [htrImpl, hdetImpl]; simpa [sub_eq_add_neg] using hz⟩
    (by
      rw [htrImpl, hdetImpl]
      intro h
      apply hDiscrDistinct
      apply f.injective
      simpa [map_sub, map_mul, map_pow, map_ofNat] using h)
  exact key

end Corollaries
