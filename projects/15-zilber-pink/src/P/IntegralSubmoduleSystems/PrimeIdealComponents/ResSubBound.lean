module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ResSub
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

variable {P : Nat.Primes} (ι : 𝓞 L →+* AlgebraicClosureZMod P)

theorem matrixIdentity_727 (t : Matrix κ' κ (𝓞 L)) :
    t.map ι * matrixInProof_108 h.ω ι κ = matrixInProof_108 h.ω ι κ' * (idealMemAdjoin h.ω t).map (Int.castRingHom (AlgebraicClosureZMod P)) := by
  ext k' ⟨i, c⟩
  have hx : ι (t k' i) * ι (h.ω c) = ∑ a, ι (h.ω a) * ((h.ω.repr (t k' i * h.ω c) a : ℤ) : AlgebraicClosureZMod P) := by
    rw [← map_mul]
    conv_lhs => rw [← h.ω.sum_repr (t k' i * h.ω c)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  simp only [Matrix.mul_apply, Matrix.map_apply, matrixInProof_108, idealMemAdjoin, Fintype.sum_prod_type, mul_ite, mul_zero,
    ite_mul, zero_mul, eq_intCast]
  simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel] using hx

theorem resSubBound_4 (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.resSub ι S).map (t.map ι) ≤ h.resSub ι (S.map (toF t)) := by
  unfold resSub
  rw [SubmoduleSystem.Sub.hIdentity, matrixIdentity_727, ← SubmoduleSystem.Sub.hIdentity]
  refine SubmoduleSystem.Sub.monoIdentity _ (le_trans (h.A.map_red_le_and_rel_le P (idealMemAdjoin h.ω t) (h.e κ S)).1 ((h.A.red P).mono ?_))
  rw [h.e_map, toFCast h.ω h.b h.b_eq]

theorem resSubBound {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.resSub ι S ≤ h.resSub ι S' :=
  SubmoduleSystem.Sub.monoIdentity _ ((h.A.red P).mono (OrderHomClass.mono (h.e κ) hS))

theorem resSubEqTop : h.resSub ι (⊤ : h.W.M.Sub Unit) = ⊤ := by
  unfold resSub
  rw [map_top (h.e Unit), ArithmeticGaussianGeometry.redEqTop]
  refine top_unique ?_
  let s : Matrix (Unit × h.D) Unit (AlgebraicClosureZMod P) := fun p _ => ((h.ω.repr (1 : 𝓞 L) p.2 : ℤ) : AlgebraicClosureZMod P)
  have hs : matrixInProof_108 h.ω ι Unit * s = 1 := by
    ext ⟨⟩ ⟨⟩
    have h1 := congrArg ι (h.ω.sum_repr (1 : 𝓞 L))
    rw [map_sum, ι.map_one] at h1
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [matrixInProof_108, s, Finset.univ_unique, Finset.sum_singleton, Matrix.one_apply_eq, if_true,
      eq_self_iff_true, ↓reduceIte]
    rw [← h1]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  calc (⊤ : (h.A.res P).M.Sub Unit) = (⊤ : (h.A.res P).M.Sub Unit).map (matrixInProof_108 h.ω ι Unit * s) := by
        rw [hs, SubmoduleSystem.Sub.matrixEqS]
    _ = ((⊤ : (h.A.res P).M.Sub Unit).map s).map (matrixInProof_108 h.ω ι Unit) := (SubmoduleSystem.Sub.hIdentity _ _ _).symm
    _ ≤ (⊤ : (h.A.res P).M.Sub (Unit × h.D)).map (matrixInProof_108 h.ω ι Unit) := SubmoduleSystem.Sub.monoIdentity _ le_top

theorem resSubBound_2 (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.resSub ι (S ⊓ S'.comap (toF t)) ≤ h.resSub ι S ⊓ (h.resSub ι S').comap (t.map ι) := by
  refine le_inf (h.resSubBound ι inf_le_left) ?_
  rw [← SubmoduleSystem.Sub.comapSubmoduleIff]
  exact le_trans (h.resSubBound_4 ι t _) (h.resSubBound ι (SubmoduleSystem.Sub.comapSubmoduleIff.2 inf_le_right))

end Ext

end ZeroFreeHalfPlane.Field
