module
public import P.GaloisPrimeEstimates.TruncatedTowers.Trunc
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

namespace PrimesSubmoduleZModTopData
variable (L : PrimesSubmoduleZModTopData)

theorem unpairPairGt_2 (j : ℕ) (hj : j < L.N) :
    IsUniformLocal fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.unpairPair j ω, fun i : Fin 0 => (L.unpairPair i ω, L.ZcImpl i ω)) := by
  have h := L.valuationIdentity_2
  let f := AddMonoidHom.mk' (fun x : ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ×
      ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
      (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀)) =>
      ((x.1, x.2.1, (x.2.2.2 ⟨j, hj⟩).1, fun i : Fin 0 => i.elim0) :
        ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ×
        ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
        (Fin 0 → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))
    (fun x y => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0))))
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(y.1, y.2.1, 0, Function.update 0 ⟨j, hj⟩ (y.2.2.1, 0)), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _)))
    simp [f]
  have h2 := h.comp (cardEqFintypeCardCardSubtype f hf)
  convert h2 using 1
  funext ω
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

def unpairPairValuationIdentity_2 (j : ℕ) (hj : j < L.N) : PrimesSubmoduleZModTopData where
  q₀ := L.q₀
  b := L.b
  b₀ := L.b₀
  b₁ := L.b₁
  n := L.n
  N := 0
  oneLeB := L.oneLeB
  hMulBound_13 := L.hMulBound_13
  hAddBound_2 := L.hAddBound_2
  hAddBound_10 := L.hAddBound_10
  X := L.X
  Z := L.Z
  R := L.unpairPair j
  unpairPair := L.unpairPair
  ZcImpl := L.ZcImpl
  valuationIdentity_2 := L.unpairPairGt_2 j hj

theorem SignIdentityWittVectorCondition.unpairPairValuationIdentity_2 {L : PrimesSubmoduleZModTopData} {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {Lp : ℕ} {t : TowerConstantsImpl g Lp} {G₀ e₀ ε₀ : ℝ}
    (h : L.SignIdentityWittVectorCondition c sc g t G₀ e₀ ε₀) (j : ℕ) (hj : j < L.N) : (L.unpairPairValuationIdentity_2 j hj).SignIdentityWittVectorCondition c sc g t G₀ e₀ ε₀ :=
  ⟨h.logBound, h.hSubalgebraBound, h.n_eq, h.addBound_6, h.card_le, h.logPos, h.hCardBound_2, h.hCardBound_4, h.expIdentityBound, h.hPowBound_12, h.size_le, h.hValuePos_8,
    h.share, h.hCardBound_6, h.hOneBound_3, h.hLogBound_6, h.hAlgebraMapBound⟩

theorem valuationIdentityEvalAddMonoidHom {k : ℕ} (hk : k < L.n) : IsUniformLocal (L.X k) := by
  have h := L.valuationIdentity_2
  let f := (Pi.evalAddMonoidHom (fun k : Fin L.n => ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))
    ⟨k, hk⟩).comp (AddMonoidHom.fst _ (ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
      (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))
  have hf : Function.Surjective f := fun y => ⟨(Pi.single ⟨k, hk⟩ y, 0), by simp [f]⟩
  exact h.comp (cardEqFintypeCardCardSubtype f hf)

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane
