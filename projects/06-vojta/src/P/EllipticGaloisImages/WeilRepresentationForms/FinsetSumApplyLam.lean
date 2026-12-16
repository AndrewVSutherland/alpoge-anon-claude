module
public import P.EllipticGaloisImages.WeilRepresentationForms.MulIteZeroStdAddChar
public import P.EllipticGaloisImages.WeilRepresentationForms.ExistsSubmoduleMemSup
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RangeArithmeticFunctionCondition

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace LargeGaloisImage.E1Impl
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def inlIdentity (S : matrixZMod_2 p → Prop) (m : ℕ) : ℕ × matrixZMod_2 p →₀ ℚ :=
  ∑ X, if S X ∧ (m : ZMod p) = X.det then Finsupp.single (m, X) 1 else 0

theorem inlIdentityEqZMod (S : matrixZMod_2 p → Prop) (k m : ℕ) (X : matrixZMod_2 p) :
    inlIdentity S k (m, X) = if k = m ∧ S X ∧ (m : ZMod p) = X.det then 1 else 0 := by
  rw [inlIdentity, Finsupp.finsetSum_apply, Finset.sum_eq_single X]
  · by_cases h : k = m
    · subst h
      split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · intro Y _ hY
    split_ifs <;> simp [hY]
  · simp

theorem lamIdentity_130 {lam : (ℕ × matrixZMod_2 p →₀ ℚ) →ₗ[ℚ] ℚ}
    (hlam : ∀ P ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p, lam P = 0) (S : matrixZMod_2 p → Prop) (m : ℕ) :
    (∑ X, if S X then matrixInlIdentity lam m X else 0) = ((lam (inlIdentity S m) : ℝ) : ℂ) := by
  rw [inlIdentity, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases h : (m : ZMod p) = X.det
  · by_cases h' : S X <;> simp [h, h', matrixInlIdentity]
  · have := hlam _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))
    simp [h, matrixInlIdentity, this]

def idealInclusion (U : Sub p) (j : ℕ) : ℕ × matrixZMod_2 p →₀ ℚ :=
  if j % 2 = 0 then inlIdentity (· ∈ U) (j / 2 + 1) else inlIdentity (NegZeroBoxCondition U) (j / 2 + 1)
def expInProof_72 (p i y j : ℕ) : ℝ := if j % 2 = 0 then expInProof_15 y (j / 2 + 1) else wbImpl p i y (j / 2 + 1)

theorem idealInclusionEqInlIdentity_2 (U : Sub p) (k : ℕ) : idealInclusion U (2 * k) = inlIdentity (· ∈ U) (k + 1) := by simp [idealInclusion]
theorem idealInclusionEqInlIdentity (U : Sub p) (k : ℕ) : idealInclusion U (2 * k + 1) = inlIdentity (NegZeroBoxCondition U) (k + 1) := by
  rw [idealInclusion, ite_eq_right (by omega)]; congr 1; omega
theorem expIdentity_156 (p i y k : ℕ) : expInProof_72 p i y (2 * k) = expInProof_15 y (k + 1) := by simp [expInProof_72]
theorem expEqAdd (p i y k : ℕ) : expInProof_72 p i y (2 * k + 1) = wbImpl p i y (k + 1) := by
  rw [expInProof_72, ite_eq_right (by omega)]; congr 1; omega

theorem hasSumGtExp_6 {lam : (ℕ × matrixZMod_2 p →₀ ℚ) →ₗ[ℚ] ℚ}
    (hlam : ∀ P ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p, lam P = 0) {G : matrixZMod_2 p → ℍ → ℂ}
    (hG : ZModDetCondition_3 G (matrixInlIdentity lam)) {i y : ℕ}
    (hi : i ≤ 4) (hy : 1 ≤ y) {U : Sub p} (hU : finrank (ZMod p) U = i) :
    HasSum (fun j => expInProof_72 p i y j * (lam (idealInclusion U j) : ℝ))
      (-(lam (inlIdentity (· ∈ U) 0 + (y / p ^ (4 - i) : ℚ) • inlIdentity (NegZeroBoxCondition U) 0) : ℝ)) := by
  obtain ⟨s, h1, h2⟩ := hNeBoundedDegree hG hi hy hU
  simp only [lamIdentity_130 hlam] at h1 h2
  rw [← hasSum_nat_add_iff' 1] at h1 h2
  rw [← Complex.hasSum_ofReal]
  have h := HasSum.even_add_odd (f := fun j => ((expInProof_72 p i y j * (lam (idealInclusion U j) : ℝ) : ℝ) : ℂ))
    (by simpa only [idealInclusionEqInlIdentity_2, expIdentity_156, Complex.ofReal_mul] using h1)
    (by simpa only [idealInclusionEqInlIdentity, expEqAdd, Complex.ofReal_mul] using h2)
  convert h using 1
  simp [expInProof_15, wbImpl]
  ring

theorem rangeIdentity_183 {A : Type*} [AddCommMonoid A] (f : ℕ → A) (M : ℕ) :
    ∑ j ∈ Finset.range (2 * M), f j = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih => rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

theorem evalEqZero_15 (hL : PrimeMatrixCondition_3) (hT : FiniteDimensionalDualCondition) [FiniteDimensional ℚ (MatrixZModCarrier p)]
    (hSpanGtWithLp : ∀ lam : (ℕ × matrixZMod_2 p →₀ ℚ) →ₗ[ℚ] ℚ, (∀ P ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p, lam P = 0) →
      ∃ G, ZModDetCondition_3 G (matrixInlIdentity lam)) {i y : ℕ} (hi : i ≤ 4) (hy : 1 ≤ y) :
    ∃ (M : ℕ) (a b : ℕ → ℚ), p ^ 2 ≤ M ∧ a 0 = 1 ∧ b 0 = y / p ^ (4 - i) ∧ (∀ m, M < m → a m = 0 ∧ b m = 0) ∧
      (∀ m, 0 < m → m ≤ M → (expInProof_15 y m / 2 ≤ a m ∧ a m ≤ 2 * expInProof_15 y m) ∧
        wbImpl p i y m / 2 ≤ b m ∧ b m ≤ 2 * wbImpl p i y m) ∧
      ∀ U : Sub p, finrank (ZMod p) U = i → ∃ F P, MatrixZModCondition_2 F ∧ CorollariesCondition_17 F P ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det →
          P (m, X) = (if X ∈ U then a m else 0) + if NegZeroBoxCondition U X then b m else 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have : Finite (Sub p) := Finite.of_injective _ SetLike.coe_injective
  let I := {U : Sub p // finrank (ZMod p) U = i}
  have : Fintype I := Fintype.ofFinite _
  let mk := (submoduleMatrix_26 p ⊔ submoduleMatrix_27 p).mkQ
  have hpos : ∀ j, 0 < expInProof_72 p i y j := fun j => by
    unfold expInProof_72 expInProof_15 wbImpl
    split_ifs <;> positivity
  obtain ⟨m₀, hm₀, ⟨M, hM⟩, w, hw, hrel⟩ := hT (I → MatrixZModCarrier p)
    (fun U => mk (inlIdentity (· ∈ U.1) 0 + (y / p ^ (4 - i) : ℚ) • inlIdentity (NegZeroBoxCondition U.1) 0)) (fun j U => mk (idealInclusion U.1 j))
    (expInProof_72 p i y) hpos (fun f => by
      have e : ∀ v : I → MatrixZModCarrier p, (f v : ℝ) = ∑ U, (f (Pi.single U (v U)) : ℝ) := fun v => by
        conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
        push_cast; rfl
      rw [e, ← Finset.sum_neg_distrib]
      conv => enter [1, j]; rw [e, Finset.mul_sum]
      refine hasSum_sum fun U _ => ?_
      have hlam : ∀ P ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p,
          (f ∘ₗ LinearMap.single ℚ (fun _ : I => MatrixZModCarrier p) U ∘ₗ mk) P = 0 := fun P hP => by
        have : mk P = 0 := (Submodule.Quotient.mk_eq_zero _).2 hP
        simp [this]
      obtain ⟨G, hG⟩ := hSpanGtWithLp _ hlam
      exact hasSumGtExp_6 hlam hG hi hy U.2) (2 * p ^ 2) 2 (by norm_num)
  refine ⟨M, fun m => if m = 0 then 1 else if m ≤ M then w (2 * (m - 1)) else 0,
    fun m => if m = 0 then y / p ^ (4 - i) else if m ≤ M then w (2 * (m - 1) + 1) else 0, ?_, by simp, by simp,
    fun m hm => ?_, fun m hm hmM => ?_, fun U hU => ?_⟩
  · generalize p ^ 2 = x at hm₀ ⊢
    omega
  · have h1 : m ≠ 0 := by omega
    have h2 : ¬ m ≤ M := by omega
    simp [h1, h2]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 := hw (2 * k) (by omega)
    have h2 := hw (2 * k + 1) (by omega)
    have h3 := hpos (2 * k)
    have h4 := hpos (2 * k + 1)
    rw [expIdentity_156] at h1 h3
    rw [expEqAdd] at h2 h4
    simp only [Nat.succ_ne_zero, hmM, ite_true, ite_false, Nat.add_sub_cancel]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · set P : ℕ × matrixZMod_2 p →₀ ℚ := inlIdentity (· ∈ U) 0 + (y / p ^ (4 - i) : ℚ) • inlIdentity (NegZeroBoxCondition U) 0 +
      ∑ k ∈ Finset.range M, (w (2 * k) • inlIdentity (· ∈ U) (k + 1) + w (2 * k + 1) • inlIdentity (NegZeroBoxCondition U) (k + 1)) with hP
    have hmem : P ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p := by
      have h := congrFun hrel ⟨U, hU⟩
      rw [hM, rangeIdentity_183] at h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, idealInclusionEqInlIdentity_2, idealInclusionEqInlIdentity, Pi.zero_apply] at h
      rw [← Submodule.Quotient.mk_eq_zero]
      change mk P = 0
      rw [← h, hP, map_add mk _ (Finset.sum _ _), map_sum]
      simp only [map_add, map_smul]
    have hdetImpl : ∀ X : matrixZMod_2 p, (-X).det = X.det := fun X => by simp [Matrix.det_neg]
    obtain ⟨F, hF, hFPImpl⟩ := existsSubmoduleMemSup hL (P := P) (fun m X => by
        simp only [hP, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, inlIdentityEqZMod, hdetImpl,
          iffZMod, neg_mem_iff])
      (fun m X hNeInProof => by
        by_contra hc
        apply hNeInProof
        simp [hP, inlIdentityEqZMod, hc]) hmem
    refine ⟨F, P, hF, hFPImpl, fun m X hX => ?_⟩
    simp only [hP, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, inlIdentityEqZMod, hX, and_true,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rcases m with _ | k
    · simp
    · by_cases h1 : X ∈ U <;> by_cases h2 : NegZeroBoxCondition U X <;> by_cases h3 : k < M <;>
        simp [h1, h2, h3, Finset.sum_add_distrib]

end
end LargeGaloisImage.E1Impl
