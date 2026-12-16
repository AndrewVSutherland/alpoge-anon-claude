module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.BelowFinsuppCondition

variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)

theorem succIdentity_3 {m : ℕ} (u : Fin (m + 1) → Derivation ℚ K K) :
    matrixNeNatAbs u = (u 0 : K →ₗ[ℚ] K) ∘ₗ matrixNeNatAbs fun j => u j.succ := by
  simp only [matrixNeNatAbs, List.ofFn_succ, List.prod_cons]
  rfl

theorem linearMapIdentity_7 (u : Fin 0 → Derivation ℚ K K) : matrixNeNatAbs u = LinearMap.id := by
  simp only [matrixNeNatAbs, List.ofFn_zero, List.prod_nil]
  rfl

theorem submoduleMembership_132 {m j : ℕ} (h : j < m) (a : Fin j → Fin r) : matrixNeNatAbs (v ∘ a) ∈ submoduleInProof_288 v m :=
  Submodule.subset_span ⟨j, h, a, rfl⟩

theorem submoduleBound_88 {m n : ℕ} (h : m ≤ n) : submoduleInProof_288 v m ≤ submoduleInProof_288 v n :=
  Submodule.span_mono fun _ ⟨j, hj, a, ha⟩ => ⟨j, hj.trans_le h, a, ha⟩

theorem addIdentity_458 (D : Derivation ℚ K K) (k : K) (φ : K →ₗ[ℚ] K) :
    (D : K →ₗ[ℚ] K) ∘ₗ (k • φ) = D k • φ + k • ((D : K →ₗ[ℚ] K) ∘ₗ φ) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply, Derivation.coeFn_coe,
    Derivation.leibniz, smul_eq_mul]
  ring

theorem submoduleMembership_147 (b : Fin r) {m : ℕ} {φ : K →ₗ[ℚ] K} (hφ : φ ∈ submoduleInProof_288 v m) :
    (v b : K →ₗ[ℚ] K) ∘ₗ φ ∈ submoduleInProof_288 v (m + 1) := by
  unfold submoduleInProof_288 at hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, a, rfl⟩ := hx
    have h : matrixNeNatAbs (v ∘ (Fin.cons b a : Fin (j + 1) → Fin r)) = (v b : K →ₗ[ℚ] K) ∘ₗ matrixNeNatAbs (v ∘ a) := by
      rw [succIdentity_3]
      simp [Function.comp_def]
    rw [← h]
    exact submoduleMembership_132 v (Nat.succ_lt_succ hj) _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [LinearMap.comp_add]
    exact add_mem hx hy
  | smul k x hx ihx =>
    rw [addIdentity_458]
    exact add_mem (Submodule.smul_mem _ _ (submoduleBound_88 v m.le_succ hx)) (Submodule.smul_mem _ _ ihx)

theorem sumIdentity_235 {ι : Type} (s : Finset ι) (f : ι → K →ₗ[ℚ] K) (φ : K →ₗ[ℚ] K) :
    (∑ i ∈ s, f i) ∘ₗ φ = ∑ i ∈ s, f i ∘ₗ φ := by
  ext x
  simp [LinearMap.sum_apply]

theorem computableGtRange_8 {ι : Type} (s : Finset ι) (φ : K →ₗ[ℚ] K) (f : ι → K →ₗ[ℚ] K) :
    φ ∘ₗ ∑ i ∈ s, f i = ∑ i ∈ s, φ ∘ₗ f i := by
  ext x
  simp [LinearMap.sum_apply, map_sum]

theorem derivationMemSubmodule_2 (c : Fin r → K) {m : ℕ} {φ : K →ₗ[ℚ] K} (hφ : φ ∈ submoduleInProof_288 v m) :
    ((∑ b, c b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ φ ∈ submoduleInProof_288 v (m + 1) := by
  rw [Derivation.coe_sum_linearMap, sumIdentity_235]
  refine Submodule.sum_mem _ fun b _ => ?_
  rw [Derivation.coe_smul_linearMap, LinearMap.smul_comp]
  exact Submodule.smul_mem _ _ (submoduleMembership_147 v b hφ)

def arithmeticInProof_197 {m : ℕ} (c : Fin m → Fin r → K) : K →ₗ[ℚ] K :=
  ∑ a : Fin m → Fin r, (∏ j, c j (a j)) • (matrixNeNatAbs (v ∘ a) : K →ₗ[ℚ] K)

theorem succInProof_10 {m : ℕ} (c : Fin (m + 1) → Fin r → K) :
    arithmeticInProof_197 v c = ∑ b, ∑ a : Fin m → Fin r,
      (c 0 b * ∏ j, c j.succ (a j)) • ((v b : K →ₗ[ℚ] K) ∘ₗ matrixNeNatAbs (v ∘ a)) := by
  rw [arithmeticInProof_197, ← (Fin.consEquiv fun _ => Fin r).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.prod_univ_succ, succIdentity_3]
  simp [Function.comp_def]

theorem derivationSucc {m : ℕ} (c : Fin (m + 1) → Fin r → K) (g : K) :
    ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ (g • arithmeticInProof_197 v fun j => c j.succ) =
      (∑ b, ∑ a : Fin m → Fin r, (c 0 b * v b (g * ∏ j, c j.succ (a j))) • (matrixNeNatAbs (v ∘ a) : K →ₗ[ℚ] K)) +
        g • arithmeticInProof_197 v c := by
  rw [succInProof_10, arithmeticInProof_197, Derivation.coe_sum_linearMap, sumIdentity_235]
  simp only [Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [computableGtRange_8, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Derivation.coe_smul_linearMap, LinearMap.smul_comp, smul_smul, addIdentity_458]
  module

end Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.BelowFinsuppCondition

namespace Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.BelowFinsuppCondition

variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)

theorem linearMapMemSubmodule (m : ℕ) (c : Fin m → Fin r → K) (g : K) :
    (matrixNeNatAbs fun j => ∑ a, c j a • v a) ∘ₗ LinearMap.mulLeft ℚ g - g • arithmeticInProof_197 v c ∈ submoduleInProof_288 v m := by
  induction m with
  | zero =>
    convert (submoduleInProof_288 v 0).zero_mem
    ext x
    simp [arithmeticInProof_197, linearMapIdentity_7]
  | succ m ih =>
    have h := add_mem (derivationMemSubmodule_2 v (c 0) (ih (fun j => c j.succ)))
      (Submodule.sum_mem (submoduleInProof_288 v (m + 1)) fun b (_ : b ∈ Finset.univ) =>
        Submodule.sum_mem _ fun (a : Fin m → Fin r) (_ : a ∈ Finset.univ) =>
        Submodule.smul_mem _ (c 0 b * v b (g * ∏ j, c j.succ (a j))) (submoduleMembership_132 v m.lt_succ_self a))
    beta_reduce at h
    rw [LinearMap.comp_sub, derivationSucc] at h
    have hw : (matrixNeNatAbs fun j : Fin (m + 1) => ∑ a, c j a • v a) =
        ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ matrixNeNatAbs fun j : Fin m => ∑ a, c j.succ a • v a :=
      succIdentity_3 _
    rw [hw, LinearMap.comp_assoc]
    convert h using 1
    abel

end Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.BelowFinsuppCondition

namespace Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData

theorem algebraMapHy : CharZeroDerivationCondition_5 := fun _ _ _ _ m v c g => BelowFinsuppCondition.linearMapMemSubmodule v m c g

end Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData
