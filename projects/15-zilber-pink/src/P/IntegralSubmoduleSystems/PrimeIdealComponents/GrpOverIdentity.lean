module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.LogIdealSub
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.RelIdentity
public import P.GaloisGeometryBaseChange.BaseChangeData.Ext
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

section Stable
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : ClosedSubmoduleSystem}
  {ω : Module.Basis D ℤ O} {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem leInfSubmoduleSystem {A B : T.Sub (κ × D)} (hA : SubCondition_2 T ω A) (hB : SubCondition_2 T ω B) :
    SubCondition_2 T ω (A ⊓ B) := fun a =>
  le_inf ((SubmoduleSystem.Sub.monoIdentity _ inf_le_left).trans (hA a)) ((SubmoduleSystem.Sub.monoIdentity _ inf_le_right).trans (hB a))

theorem submoduleSystemSub_20 {A B : T.Sub (κ × D)} (hA : SubCondition_2 T ω A) (hB : SubCondition_2 T ω B) :
    SubCondition_2 T ω (A ⊔ B) := fun a => by
  have e : subInProof_36 T ω a (A ⊔ B) = subInProof_36 T ω a A ⊔ subInProof_36 T ω a B := SubmoduleSystem.Sub.subDirectSumSubmodules _ _ _
  rw [e]
  exact sup_le_sup (hA a) (hB a)

theorem matrixSmulMul [DecidableEq D] (t : Matrix κ' κ O) {A : T.Sub (κ × D)} (hA : SubCondition_2 T ω A) :
    SubCondition_2 T ω (subInProof_33 T ω t A) := fun a => by
  have hc : (a • (1 : Matrix κ' κ' O)) * t = t * (a • (1 : Matrix κ κ O)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  unfold subInProof_36 subInProof_33
  rw [SubmoduleSystem.Sub.hIdentity, ← polynomialIdentity_5, hc, polynomialIdentity_5, ← SubmoduleSystem.Sub.hIdentity]
  exact SubmoduleSystem.Sub.monoIdentity _ (hA a)

end Stable

theorem submoduleSystemSubLe_3 {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :
    (T.o.pow ι).map t ≤ T.o.pow κ := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  rw [SubmoduleSystem.Sub.aevalMemSubmodule_3] at hx ⊢
  intro k
  convert Submodule.sum_mem T.o.1 (fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem T.o.1 (t k i) (hx i)) using 1
  funext
  simp [arithmeticActionEqSum, Finset.sum_apply]

namespace ClosedBasisPrimesIsoData
variable {O : Type} [CommRing O] {D : Type} [Fintype D] {T : ClosedSubmoduleSystem} {ω : Module.Basis D ℤ O}
  {κ : Type} [Fintype κ] [DecidableEq κ] {P : Nat.Primes} {𝔓 : Ideal O}
  {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (logIdeal_4 : ClosedBasisPrimesIsoData T ω P 𝔓 u f)

theorem logIdeal_12 (A : logIdeal_4.T'.Sub κ) : SubCondition_2 T ω (logIdeal_4.J κ A) := (logIdeal_4.subInProof_94 _).1 ⟨A, rfl⟩

theorem sIdentity_29 {S : T.Sub (κ × D)} (hS : SubCondition_2 T ω S) : logIdeal_4.J κ (logIdeal_4.logIdealSub_2 S) = S := by
  obtain ⟨A, hA⟩ := (logIdeal_4.subInProof_94 S).2 hS
  have h : ∃ A, logIdeal_4.J κ A = S := ⟨A, hA⟩
  unfold logIdealSub_2
  rw [dif_pos h]
  exact h.choose_spec

theorem sIdentityKeyEq_2 (A B : logIdeal_4.T'.Sub κ) : logIdeal_4.J κ (A ⊓ B) = logIdeal_4.J κ A ⊓ logIdeal_4.J κ B := by
  have hC := logIdeal_4.sIdentity_29 (leInfSubmoduleSystem (logIdeal_4.logIdeal_12 A) (logIdeal_4.logIdeal_12 B))
  have key : A ⊓ B = logIdeal_4.logIdealSub_2 (logIdeal_4.J κ A ⊓ logIdeal_4.J κ B) := by
    apply le_antisymm
    · apply (logIdeal_4.J κ).le_iff_le.1
      rw [hC]
      exact le_inf ((logIdeal_4.J κ).monotone inf_le_left) ((logIdeal_4.J κ).monotone inf_le_right)
    · apply le_inf
      · apply (logIdeal_4.J κ).le_iff_le.1
        rw [hC]
        exact inf_le_left
      · apply (logIdeal_4.J κ).le_iff_le.1
        rw [hC]
        exact inf_le_right
  rw [key, hC]

theorem sIdentityKeyEq (A B : logIdeal_4.T'.Sub κ) : logIdeal_4.J κ (A ⊔ B) = logIdeal_4.J κ A ⊔ logIdeal_4.J κ B := by
  have hC := logIdeal_4.sIdentity_29 (submoduleSystemSub_20 (logIdeal_4.logIdeal_12 A) (logIdeal_4.logIdeal_12 B))
  have key : A ⊔ B = logIdeal_4.logIdealSub_2 (logIdeal_4.J κ A ⊔ logIdeal_4.J κ B) := by
    apply le_antisymm
    · apply sup_le
      · apply (logIdeal_4.J κ).le_iff_le.1
        rw [hC]
        exact le_sup_left
      · apply (logIdeal_4.J κ).le_iff_le.1
        rw [hC]
        exact le_sup_right
    · apply (logIdeal_4.J κ).le_iff_le.1
      rw [hC]
      exact sup_le ((logIdeal_4.J κ).monotone le_sup_left) ((logIdeal_4.J κ).monotone le_sup_right)
  rw [key, hC]

end ClosedBasisPrimesIsoData

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem extInProof_29 (ℓ : Nat.Primes) : (h.A.pl ℓ).T.SubmoduleSystemSubCondition ℓ := fun S hS q hq => h.A.map_smul_eq_scale_padicValInt ℓ S hS q hq

theorem toFEqAlgebraMap {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 L) :
    (toF (a • (1 : Matrix κ κ (𝓞 L))) : Matrix κ κ L) = (a : L) • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [toF, Matrix.one_apply, hij]

theorem matrixLeS {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) (c : L) :
    S.map (c • (1 : Matrix κ κ L)) ≤ S := by
  rw [SubmoduleSystem.Sub.iffIffConst, SubmoduleSystem.Sub.arithmeticActionIdentity_14, Submodule.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.mem_comap, ArithmeticProofFramework.actIdentity, ArithmeticProofFramework.arithmeticActionEqEval]
  exact S.1.smul_mem c hx

theorem submoduleSystemIdentity_3 {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) {c : L} (hc : c ≠ 0) :
    S.map (c • (1 : Matrix κ κ L)) = S := by
  refine le_antisymm (h.matrixLeS S c) ?_
  calc S = (S.map (c⁻¹ • (1 : Matrix κ κ L))).map (c • (1 : Matrix κ κ L)) := by
        rw [SubmoduleSystem.Sub.hIdentity, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul,
          SubmoduleSystem.Sub.matrixEqS]
    _ ≤ S.map (c • (1 : Matrix κ κ L)) := SubmoduleSystem.Sub.monoIdentity _ (h.matrixLeS S _)

theorem toFEqMatrix {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    h.e κ' (S.map (toF t)) = (h.e κ S).map (intMatrixCast ℚ (idealMemAdjoin h.ω t)) := by
  rw [h.e_map, toFCast h.ω h.b h.b_eq]

theorem comapSubmoduleIdentity_30 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ') :
    h.e κ (S.comap (toF t)) = (h.e κ' S).comap (intMatrixCast ℚ (idealMemAdjoin h.ω t)) := by
  rw [h.matrixSub, toFCast h.ω h.b h.b_eq]

theorem grpOver_3 (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    SubCondition_2 (h.A.pl ℓ).T h.ω (h.A.realize ℓ (h.e κ S)) := fun a => by
  unfold subInProof_36 subInProof_33
  calc (h.A.realize ℓ (h.e κ S)).map (idealMemAdjoin h.ω (a • (1 : Matrix κ κ (𝓞 L))))
      ≤ h.A.realize ℓ ((h.e κ S).map (intMatrixCast ℚ (idealMemAdjoin h.ω (a • (1 : Matrix κ κ (𝓞 L)))))) := h.A.map_realize_le ℓ _ _
    _ = h.A.realize ℓ (h.e κ (S.map (toF (a • (1 : Matrix κ κ (𝓞 L)))))) := by rw [h.toFEqMatrix]
    _ ≤ h.A.realize ℓ (h.e κ S) := by
        apply (h.A.realize ℓ).monotone
        apply OrderHomClass.mono
        rw [toFEqAlgebraMap]
        exact h.matrixLeS S _

theorem grpOverIdentity_17 (ℓ : Nat.Primes) {U U' : h.W.M.Sub Unit} (hU : U ∈ h.W.stepSubspaces) (hU' : U' ∈ h.W.stepSubspaces) :
    h.A.realize ℓ (h.e Unit U ⊔ h.e Unit U') = h.A.realize ℓ (h.e Unit U) ⊔ h.A.realize ℓ (h.e Unit U') := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  obtain ⟨x', a', hx', rfl⟩ := hU'
  rw [h.hStepIdentity x a hx, h.hStepIdentity x' a' hx', h.zEqW, h.zEqW, h.A.grpOverEqSubmoduleSystem, h.A.grpOverEqSubmoduleSystem]
  have hs : SubmoduleSystem.Sub.pi (fun _ : h.D => (h.A.F x).step a) ⊔ SubmoduleSystem.Sub.pi (fun _ : h.D => (h.A.F x').step a') =
      SubmoduleSystem.Sub.pi (fun _ : h.D => (h.A.F x).step a ⊔ (h.A.F x').step a') :=
    (SubmoduleSystem.Sub.subIdentity_10 (fun _ : h.D => (h.A.F x).step a) (fun _ : h.D => (h.A.F x').step a')).symm
  rw [hs, h.A.grpOverEqSubmoduleSystem, h.exact ℓ _ ⟨x, a, hx, rfl⟩ _ ⟨x', a', hx', rfl⟩]
  exact SubmoduleSystem.Sub.subIdentity_10 (fun _ : h.D => h.A.realize ℓ ((h.A.F x).step a)) (fun _ : h.D => h.A.realize ℓ ((h.A.F x').step a'))

end Ext

end ZeroFreeHalfPlane.Field
