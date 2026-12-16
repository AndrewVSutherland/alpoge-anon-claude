module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
import P.EffectiveVojtaInequality.IteratedDerivatives.Arithmetic
import P.EffectiveVojtaInequality.IteratedDerivatives.MvPolynomialIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData (matrixNeNatAbs)
open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.BelowFinsuppCondition (succIdentity_3 linearMapIdentity_7 addIdentity_458 arithmeticInProof_197
  derivationSucc sumIdentity_235)
open Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory (addNePadicValRat algebraMapInProof_2 algebraMapEqSum prodIdentity_4 valueEqZero_2 mapNegNegMemEq)

section Expansion
variable {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K) (F : Set K)

private def rootSharpMordellConjecture_10 (k : ℕ) : Set K :=
  {y | ∃ n ≤ k, ∃ a : Fin n → Fin r, ∃ f ∈ F, y = matrixNeNatAbs (v ∘ a) f}

private def subringInProof_490 (k : ℕ) : Subring K := Subring.closure (rootSharpMordellConjecture_10 v F k)

private def addSubgroupInProof_70 (m : ℕ) : AddSubgroup (K →ₗ[ℚ] K) :=
  AddSubgroup.closure
    {φ | ∃ n < m, ∃ a : Fin n → Fin r, ∃ κ ∈ subringInProof_490 v F (m - n), φ = κ • matrixNeNatAbs (v ∘ a)}

private theorem genIdentity_3 (b : Fin r) {n : ℕ} (a : Fin n → Fin r) :
    matrixNeNatAbs (v ∘ (Fin.cons b a : Fin (n + 1) → Fin r)) = (v b : K →ₗ[ℚ] K) ∘ₗ matrixNeNatAbs (v ∘ a) := by
  rw [succIdentity_3]
  simp [Function.comp_def]

private theorem subringBound_27 {k l : ℕ} (h : k ≤ l) : subringInProof_490 v F k ≤ subringInProof_490 v F l :=
  Subring.closure_mono fun _ ⟨n, hn, a, f, hf, hy⟩ => ⟨n, hn.trans h, a, f, hf, hy⟩

private theorem fMemSubring_3 {f : K} (hf : f ∈ F) : f ∈ subringInProof_490 v F 0 :=
  Subring.subset_closure ⟨0, le_rfl, Fin.elim0, f, hf, by rw [linearMapIdentity_7]; rfl⟩

private theorem subringMembership_75 (b : Fin r) {k : ℕ} {y : K} (hy : y ∈ subringInProof_490 v F k) :
    v b y ∈ subringInProof_490 v F (k + 1) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, a, f, hf, rfl⟩ := hx
    refine Subring.subset_closure ⟨n + 1, by omega, Fin.cons b a, f, hf, ?_⟩
    rw [genIdentity_3]
    rfl
  | zero => simp
  | one => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [map_neg]
    exact neg_mem hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (subringBound_27 v F k.le_succ hx') hy)
      (mul_mem (subringBound_27 v F k.le_succ hy') hx)

private theorem derivationMemAddSubgroup (c : Fin r → K) (hc : ∀ b, c b ∈ subringInProof_490 v F 0) {m : ℕ}
    {φ : K →ₗ[ℚ] K} (hφ : φ ∈ addSubgroupInProof_70 v F m) :
    ((∑ b, c b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ φ ∈ addSubgroupInProof_70 v F (m + 1) := by
  induction hφ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, hn, a, κ, hκ, rfl⟩ := hx
    rw [Derivation.coe_sum_linearMap, sumIdentity_235]
    refine AddSubgroup.sum_mem _ fun b _ => ?_
    rw [Derivation.coe_smul_linearMap, LinearMap.smul_comp, addIdentity_458, smul_add,
      smul_smul, smul_smul, ← genIdentity_3]
    refine add_mem (AddSubgroup.subset_closure ⟨n, by omega, a, _, ?_, rfl⟩)
      (AddSubgroup.subset_closure ⟨n + 1, by omega, Fin.cons b a, _, ?_, rfl⟩)
    · refine mul_mem (subringBound_27 v F (Nat.zero_le _) (hc b)) ?_
      rw [show m + 1 - n = m - n + 1 by omega]
      exact subringMembership_75 v F b hκ
    · refine mul_mem (subringBound_27 v F (Nat.zero_le _) (hc b)) ?_
      rwa [show m + 1 - (n + 1) = m - n by omega]
  | zero =>
    rw [LinearMap.comp_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [LinearMap.comp_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [LinearMap.comp_neg]
    exact neg_mem hx

private theorem linearMapMemAddSubgroup {h : K} (hh : h ∈ F) : ∀ (m : ℕ) (c : Fin m → Fin r → K),
    (∀ j b, c j b ∈ F) →
    (matrixNeNatAbs fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h - h • arithmeticInProof_197 v c ∈
      addSubgroupInProof_70 v F m
  | 0, c, _ => by
    convert (addSubgroupInProof_70 v F 0).zero_mem
    ext x
    simp [arithmeticInProof_197, linearMapIdentity_7]
  | m + 1, c, hc => by
    have h1 := derivationMemAddSubgroup v F (c 0) (fun b => fMemSubring_3 v F (hc 0 b))
      (linearMapMemAddSubgroup hh m (fun j => c j.succ) fun j b => hc _ _)
    rw [LinearMap.comp_sub, derivationSucc] at h1
    have h2 : (∑ b, ∑ a : Fin m → Fin r,
        (c 0 b * v b (h * ∏ j, c j.succ (a j))) • (matrixNeNatAbs (v ∘ a) : K →ₗ[ℚ] K)) ∈
          addSubgroupInProof_70 v F (m + 1) := by
      refine AddSubgroup.sum_mem _ fun b _ => AddSubgroup.sum_mem _ fun a _ =>
        AddSubgroup.subset_closure ⟨m, m.lt_succ_self, a, _, ?_, rfl⟩
      rw [show m + 1 - m = 0 + 1 by omega]
      refine mul_mem (subringBound_27 v F (Nat.zero_le _) (fMemSubring_3 v F (hc 0 b)))
        (subringMembership_75 v F b (mul_mem (fMemSubring_3 v F hh) ?_))
      exact prod_mem fun j _ => fMemSubring_3 v F (hc _ _)
    have hw : (matrixNeNatAbs fun j : Fin (m + 1) => ∑ b, c j b • v b) =
        ((∑ b, c 0 b • v b : Derivation ℚ K K) : K →ₗ[ℚ] K) ∘ₗ
          matrixNeNatAbs fun j : Fin m => ∑ b, c j.succ b • v b :=
      succIdentity_3 _
    rw [hw, LinearMap.comp_assoc]
    convert add_mem h1 h2 using 1
    abel

private theorem linearMapSumApplyEq {m : ℕ} (c : Fin m → Fin r → K) (x : K) :
    arithmeticInProof_197 v c x = ∑ a : Fin m → Fin r, (∏ j, c j (a j)) * matrixNeNatAbs (v ∘ a) x := by
  rw [arithmeticInProof_197, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]

private theorem sumEqZero_50 {τ : Type} [Fintype τ] (z : PointImpl K ℚ) {m : ℕ} (x : τ → K)
    (y : τ → ℚ)
    (hS : subringInProof_490 v F m ≤ z.A) (hx : ∀ n < m, ∀ (a : Fin n → Fin r) l, matrixNeNatAbs (v ∘ a) (x l) ∈ z.A)
    (hy : ∀ n < m, ∀ a : Fin n → Fin r, ∑ l, y l * z.val (matrixNeNatAbs (v ∘ a) (x l)) = 0)
    {φ : K →ₗ[ℚ] K} (hφ : φ ∈ addSubgroupInProof_70 v F m) :
    (∀ l, φ (x l) ∈ z.A) ∧ ∑ l, y l * z.val (φ (x l)) = 0 := by
  induction hφ using AddSubgroup.closure_induction with
  | mem φ hφ =>
    obtain ⟨n, hn, a, κ, hκ, rfl⟩ := hφ
    have hκ' : κ ∈ z.A := hS (subringBound_27 v F (Nat.sub_le m n) hκ)
    simp only [LinearMap.smul_apply, smul_eq_mul]
    refine ⟨fun l => mul_mem hκ' (hx n hn a l), ?_⟩
    simp_rw [algebraMapInProof_2 z hκ' (hx n hn a _)]
    rw [show ∑ l, y l * (z.val κ * z.val (matrixNeNatAbs (v ∘ a) (x l))) =
        z.val κ * ∑ l, y l * z.val (matrixNeNatAbs (v ∘ a) (x l)) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring, hy n hn a, mul_zero]
  | zero => simp [valueEqZero_2]
  | add φ ψ _ _ hφ hψ =>
    simp only [LinearMap.add_apply]
    refine ⟨fun l => add_mem (hφ.1 l) (hψ.1 l), ?_⟩
    simp_rw [addNePadicValRat z (hφ.1 _) (hψ.1 _), mul_add]
    rw [Finset.sum_add_distrib, hφ.2, hψ.2, add_zero]
  | neg φ _ hφ =>
    simp only [LinearMap.neg_apply]
    refine ⟨fun l => neg_mem (hφ.1 l), ?_⟩
    simp_rw [mapNegNegMemEq z (hφ.1 _), mul_neg]
    rw [Finset.sum_neg_distrib, hφ.2, neg_zero]

end Expansion

theorem insertRange_6 : CharZeroPointCondition_5 := by
  intro K τ _ _ _ z r m v c h x y hA hy
  classical
  set F : Set K := insert h (Set.range fun p : Fin m × Fin r => c p.1 p.2)
  have hF : ∀ f ∈ F, ∀ n ≤ m, ∀ a : Fin n → Fin r, matrixNeNatAbs (v ∘ a) f ∈ z.A := by
    rintro f (rfl | ⟨⟨j, b⟩, rfl⟩) n hn a
    · exact (hA n hn a).1
    · exact (hA n hn a).2.1 j b
  have hS : subringInProof_490 v F m ≤ z.A := by
    refine (Subring.closure_le).2 ?_
    rintro _ ⟨n, hn, a, f, hf, rfl⟩
    exact hF f hf n hn a
  have hExpansion_2 : ∀ f ∈ F, f ∈ z.A := fun f hf => by
    simpa [linearMapIdentity_7] using hF f hf 0 (Nat.zero_le m) Fin.elim0
  have hxA : ∀ n ≤ m, ∀ (a : Fin n → Fin r) l, matrixNeNatAbs (v ∘ a) (x l) ∈ z.A :=
    fun n hn a => (hA n hn a).2.2
  have hlowImpl := sumEqZero_50 v F z x y hS (fun n hn => hxA n hn.le) hy
    (linearMapMemAddSubgroup v F (Set.mem_insert h _) m c fun j b => Or.inr ⟨(j, b), rfl⟩)
  have submoduleSubfield_5 : h ∈ z.A := hExpansion_2 h (Set.mem_insert h _)
  have hCNotMemAdjoin : ∀ j b, c j b ∈ z.A := fun j b => hExpansion_2 _ (Or.inr ⟨(j, b), rfl⟩)
  have absoluteValueInProof_13 : ∀ a : Fin m → Fin r, ∏ j, c j (a j) ∈ z.A := fun a => prod_mem fun j _ => hCNotMemAdjoin _ _
  have locInProof_63 : ∀ l, arithmeticInProof_197 v c (x l) ∈ z.A := fun l => by
    rw [linearMapSumApplyEq]
    exact sum_mem fun a _ => mul_mem (absoluteValueInProof_13 a) (hxA m le_rfl a l)
  have hArithmeticIdentity_7 : ∀ l, z.val (arithmeticInProof_197 v c (x l)) =
      ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) * z.val (matrixNeNatAbs (v ∘ a) (x l)) := fun l => by
    rw [linearMapSumApplyEq]
    rw [algebraMapEqSum z _ _ fun a _ => mul_mem (absoluteValueInProof_13 a) (hxA m le_rfl a l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [algebraMapInProof_2 z (absoluteValueInProof_13 a) (hxA m le_rfl a l), prodIdentity_4 z _ _ fun j _ => hCNotMemAdjoin _ _]
  have hsplit : ∀ l, (matrixNeNatAbs fun j => ∑ b, c j b • v b) (h * x l) =
      ((matrixNeNatAbs fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h - h • arithmeticInProof_197 v c) (x l) +
        h * arithmeticInProof_197 v c (x l) := fun l => by
    simp
  calc ∑ l, y l * z.val ((matrixNeNatAbs fun j => ∑ b, c j b • v b) (h * x l))
      = ∑ l, y l * z.val (((matrixNeNatAbs fun j => ∑ b, c j b • v b) ∘ₗ LinearMap.mulLeft ℚ h -
          h • arithmeticInProof_197 v c) (x l)) + ∑ l, y l * (z.val h * z.val (arithmeticInProof_197 v c (x l))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hsplit l, addNePadicValRat z (hlowImpl.1 l) (mul_mem submoduleSubfield_5 (locInProof_63 l)), algebraMapInProof_2 z submoduleSubfield_5 (locInProof_63 l), mul_add]
    _ = z.val h * ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) *
          ∑ l, y l * z.val (matrixNeNatAbs (v ∘ a) (x l)) := by
        rw [hlowImpl.2, zero_add]
        simp_rw [hArithmeticIdentity_7, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
        ring

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
