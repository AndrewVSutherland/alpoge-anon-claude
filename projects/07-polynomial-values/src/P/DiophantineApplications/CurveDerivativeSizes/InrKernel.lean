module
public import P.DiophantineApplications.CurveDerivativeSizes.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Corollaries.Curves Finset

namespace CharZeroCardCarrierCondition_8

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} (Y : EtaleCoordinatesCoordConstPrimesData P)

theorem inrEqZero_20 (l : ι) (j : 𝓑.CardCarrier) (f : K) :
    Y.pd (.inr l) (algebraMap P.L Y.E (P.x (.inl j) f)) = 0 := by
  rw [Y.hAlgebraMapIdentity_2, P.hEqInProof]
  simp

theorem inrEqZero_4 (l : ι) (j : 𝓑.CardCarrier) : Y.pd (.inr l) (Y.kernel (.inl j)) = 0 := by
  have hnum : Y.pd (.inr l) (∑ l', P.x (.inl j) (𝓑.dual l') • Y.y (𝓑.ω l')) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun l' _ => ?_
    rw [Algebra.smul_def, Derivation.leibniz, Y.hValueEqZero_5, inrEqZero_20, smul_zero, smul_zero, add_zero]
  have hden : Y.pd (.inr l) (Y.aevalIff_4 (.inl j)) = 0 := by
    rw [EtaleCoordinatesCoordConstPrimesData.aevalIff_4, map_sub, Y.hValueEqZero_5, inrEqZero_20, sub_zero]
  rw [EtaleCoordinatesCoordConstPrimesData.kernel, Derivation.leibniz_div, hnum, hden, smul_zero, smul_zero, sub_zero, smul_zero]

theorem univIdentity_18 (p : 𝓑.CardCarrier ⊕ ι) (c : P.L) (f : Y.E) :
    Y.pd p (c • f) = c • Y.pd p f + P.pd p c • f := by
  rw [Algebra.smul_def, Derivation.leibniz, Y.hAlgebraMapIdentity_2]
  simp only [smul_eq_mul, Algebra.smul_def]
  ring

theorem inrIdentity_48 (l : ι) (j : 𝓑.CardCarrier) (n : ℕ) (c : P.L) :
    (Y.pd (.inr l))^[n] (c • Y.kernel (.inl j)) = (P.pd (.inr l))^[n] c • Y.kernel (.inl j) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, univIdentity_18, inrEqZero_4, smul_zero, zero_add, ih]

theorem sumIdentity_530 {A F : Type} [AddCommGroup A] [FunLike F A A] [AddMonoidHomClass F A A] (g : F) (n : ℕ) {α : Type} (s : Finset α) (f : α → A) :
    (⇑g)^[n] (∑ a ∈ s, f a) = ∑ a ∈ s, (⇑g)^[n] (f a) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sum, ih]

theorem powIdentity_764 {A F : Type} [AddCommGroup A] [FunLike F A A] [AddMonoidHomClass F A A] (g : F) (n : ℕ) (a b : A) :
    (⇑g)^[n] (a - b) = (⇑g)^[n] a - (⇑g)^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, map_sub, ih]

theorem factorialIdentity (l : ι) (n : ℕ) : Y.valuationEqOne_2 l n = ((n.factorial : ℚ)⁻¹) •
    ((Y.pd (.inr l))^[n] (Y.kernel (.inr l)) -
      ∑ j, (P.pd (.inr l))^[n] (inlIdentityInr P l j) • Y.kernel (.inl j)) := by
  have h := powIdentity_764 (Y.pd (.inr l)) n (Y.kernel (.inr l))
    (∑ j, inlIdentityInr P l j • Y.kernel (.inl j))
  have hs := sumIdentity_530 (Y.pd (.inr l)) n Finset.univ
    (fun j => inlIdentityInr P l j • Y.kernel (.inl j))
  rw [EtaleCoordinatesCoordConstPrimesData.valuationEqOne_2, h, hs]
  simp only [inrIdentity_48]

variable {Y} {e : ℕ} (Φ : ModelValuationSubringFieldAdjoinData Y e)

theorem matrixEqMat {f : Y.E} (hf : f ∈ Φ.O) : Φ.matrixInProof_169 f = Φ.mat ⟨f, hf⟩ := by
  simp [ModelValuationSubringFieldAdjoinData.matrixInProof_169, hf]

theorem powMembership_15 (p : 𝓑.CardCarrier ⊕ ι) (n : ℕ) {f : Y.E} (hf : f ∈ Φ.O) : (Y.pd p)^[n] f ∈ Φ.O := by
  induction n generalizing f with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (Φ.intermediateFieldAlgebraicNumbers p f hf)

theorem matrixIdentity_1112 (p : 𝓑.CardCarrier ⊕ ι) (n : ℕ) {f : Y.E} (hf : f ∈ Φ.O) :
    Φ.matrixInProof_169 ((Y.pd p)^[n] f) = (Φ.matrixInProof_169 f).map (P.pd p)^[n] := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h : Φ.mat ⟨Y.pd p f, Φ.intermediateFieldAlgebraicNumbers p f hf⟩ = (Φ.mat ⟨f, hf⟩).map (P.pd p) := Φ.hMatIdentity p ⟨f, hf⟩
    rw [Function.iterate_succ_apply, ih (Φ.intermediateFieldAlgebraicNumbers p f hf), matrixEqMat Φ (Φ.intermediateFieldAlgebraicNumbers p f hf), matrixEqMat Φ hf, h,
      Matrix.map_map]
    rfl

theorem matrixIdentity_1146 {f g : Y.E} (hf : f ∈ Φ.O) (hg : g ∈ Φ.O) : Φ.matrixInProof_169 (f - g) = Φ.matrixInProof_169 f - Φ.matrixInProof_169 g := by
  rw [matrixEqMat Φ (sub_mem hf hg), matrixEqMat Φ hf, matrixEqMat Φ hg, ← map_sub]
  rfl

theorem matrixIdentity_1042 (c : P.L) {f : Y.E} (hf : f ∈ Φ.O) : Φ.matrixInProof_169 (c • f) = c • Φ.matrixInProof_169 f := by
  rw [matrixEqMat Φ (Subalgebra.smul_mem _ hf c), matrixEqMat Φ hf, ← map_smul]
  rfl

theorem matrixIdentity_1329 {α : Type} (s : Finset α) (f : α → Y.E) (hf : ∀ a, f a ∈ Φ.O) :
    Φ.matrixInProof_169 (∑ a ∈ s, f a) = ∑ a ∈ s, Φ.matrixInProof_169 (f a) := by
  have h : (⟨∑ a ∈ s, f a, Subalgebra.sum_mem _ fun a _ => hf a⟩ : Φ.O) = ∑ a ∈ s, ⟨f a, hf a⟩ := by
    ext
    simp
  rw [matrixEqMat Φ (Subalgebra.sum_mem _ fun a _ => hf a), h, map_sum]
  simp only [matrixEqMat Φ (hf _)]

end CharZeroCardCarrierCondition_8

open CharZeroCardCarrierCondition_8 in
theorem inrKernel : CharZeroCardCarrierCondition_8 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e Φ l n
  have hK := Φ.hKernelMembership
  have hsum : ∀ j, (P.pd (.inr l))^[n] (inlIdentityInr P l j) • Y.kernel (.inl j) ∈ Φ.O :=
    fun j => Subalgebra.smul_mem _ (hK _) _
  rw [factorialIdentity, ← Rat.cast_smul_eq_qsmul P.L, ← Rat.cast_smul_eq_qsmul P.L,
    matrixIdentity_1042 Φ _ (sub_mem (powMembership_15 Φ _ n (hK _)) (Subalgebra.sum_mem _ fun j _ => hsum j)),
    matrixIdentity_1146 Φ (powMembership_15 Φ _ n (hK _)) (Subalgebra.sum_mem _ fun j _ => hsum j),
    matrixIdentity_1112 Φ _ n (hK _), matrixIdentity_1329 Φ _ _ hsum]
  simp only [matrixIdentity_1042 Φ _ (hK _)]

end Arithmetic.CurveFunctionFields
