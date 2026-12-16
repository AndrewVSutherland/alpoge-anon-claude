import P.VojtaSharpForm.GermDepthBounds.TowerConditionTowerCondition
import P.VojtaSharpForm.GermDepthBounds.SumLeInl
import P.VojtaSharpForm.GermDepthBounds.GermCoeProp

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial NumberField Module Height Arithmetic.V.EffectiveForm Arithmetic.CompleteVarieties
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition)

namespace ErrCondition_4

private theorem algebraMapMulInvCancelEq {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) {x : K}
    (hx : x ∈ z.A) (hi : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := algebraMapInProof_2 z hx hi
  rw [mul_inv_cancel₀ h0, valuationEqOne] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem aevalIdentity_42 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (d : Derivation ℚ K K)
    (g : ι → K) (P : MvPolynomial ι ℤ) : d (aeval g P) = ∑ i, aeval g (pderiv i P) * d (g i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C n =>
    have h : aeval g (C n : MvPolynomial ι ℤ) = algebraMap ℚ K (n : ℚ) := by simp
    rw [h, d.map_algebraMap]
    simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    have h1 : ∀ j, aeval g (pderiv j (p * X i)) =
        aeval g (pderiv j p) * g i + if i = j then aeval g p else 0 := by
      intro j
      rw [pderiv_mul, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    simp only [h1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem oneLeDim_2 (a : ℕ) : 1 ≤ dimInProof a 2 ∧ dimInProof a 2 + dimInProof a 2 + 1 ≤ dimInProof a 3 := by
  unfold dimInProof
  have h : 1000 ≤ 1000 * (a + 1) := by omega
  set c := 1000 * (a + 1)
  refine ⟨Nat.one_le_pow _ _ (by omega), ?_⟩
  have h2 : 1 ≤ c ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : c ^ 3 = c * c ^ 2 := by ring
  nlinarith

private theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem sizeBoundPowLePowRight {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.IntermediateFieldValMaskMaskData a X L k) (hL : L ≤ L') (hc : L' + dimInProof a k' ≤ L + dimInProof a k) :
    𝒢.IntermediateFieldValMaskMaskData a X L' k' := by
  obtain ⟨hs, ha, hX, hH⟩ := h
  refine ⟨hs, ha.trans hL, hX, fun H hNeInProof hS => hH H hNeInProof ⟨hS.1.trans (sizeBound_2 hc), ?_⟩⟩
  exact hS.2.trans (Nat.pow_le_pow_right (by omega) (sizeBound_2 hc))

private theorem matrixIdentity_251 {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    (u : Fin s → K) : matrixDet_2 D u = (Matrix.of fun a i => D a (u i)).det * ∏ i, (u i)⁻¹ := by
  unfold matrixDet_2
  rw [← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext a i
  simp [Matrix.mul_diagonal, div_eq_mul_inv]

end ErrCondition_4

open ErrCondition_4 in
theorem hlengthErr : ErrCondition_4 := by
  intro hPL injectiveAlgebraMap_25 hlength integralNormalizationInProof e err hDF F _ _ 𝒢 n a L β Φ hsn hR hβ hΦ hreg
  classical
  obtain ⟨hc2Impl, hc3⟩ := oneLeDim_2 a
  have hsa : 𝒢.s ≤ a := hR.1
  have hR2Impl : 𝒢.IntermediateFieldValMaskMaskData a 2 L 2 :=
    sizeBoundPowLePowRight hR le_rfl (by have := dimBound_2 a (show 2 ≤ 3 by norm_num); omega)
  have hR0Impl : 𝒢.IntermediateFieldValMaskMaskData a 2 L 0 := sizeBoundPowLePowRight hR le_rfl (by simp only [dimEqOne]; omega)
  have hDepthEqBy_2 : 𝒢.IntermediateFieldValMaskMaskData a 2 (L + dimInProof a 2) 2 := sizeBoundPowLePowRight hR (by omega) (by omega)
  have hValueNonneg_79 : 𝒢.IntermediateFieldValMaskMaskData a 2 (L + dimInProof a 2 + dimInProof a 2) 0 :=
    sizeBoundPowLePowRight hR (by omega) (by simp only [dimEqOne]; omega)
  have hFinrankIdentity_32 := injectiveAlgebraMap_25 F 𝒢 a 2 L
  have hLeRflIdentity_24 : ∀ i, 𝒢.CoeffEvalCondition 2 L (𝒢.T i) := (hFinrankIdentity_32.2.1 le_rfl).2
  have hbalanced : ∀ s i, 𝒢.CoeffEvalCondition 2 L (𝒢.D s (𝒢.T i)) := (hFinrankIdentity_32.2.1 le_rfl).1.2
  have sumCondition_5 : ∀ i, 𝒢.T i ∈ 𝒢.z.A := 𝒢.mem
  have hDimIdentity_17 : ∀ s (f : 𝒢.K), 𝒢.CoeffEvalCondition 2 L f → 𝒢.CoeffEvalCondition 2 (L + dimInProof a 2) (𝒢.D s f) :=
    fun s f hf => hFinrankIdentity_32.2.2.2.2.2.1 f (𝒢.D s) hR2Impl hf (hbalanced s)
  have aevalEqEvalEval : ∀ u : Φ, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, MatrixDerivationCondition 2 (size (L + dimInProof a 2)) P ∧
      aeval (fun o : Option (Fin 𝒢.s) => o.elim (u : 𝒢.K) 𝒢.T) P = 0 ∧
      aeval (fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (u : 𝒢.K) 𝒢.T)) (pderiv none P) ≠ 0 := by
    intro u
    refine (integralNormalizationInProof F 𝒢 (Fin 𝒢.s) 𝒢.T).2 a 2 L u hR2Impl 𝒢.basis.1 hLeRflIdentity_24 (hreg u u.2) fun d hd => ?_
    rw [hFinrankIdentity_32.2.2.1 d]
    simp [hd]
  choose P hchainInProof_3 hAevalAevalIdentity_3 hchainInProof_2 using aevalEqEvalEval
  let x : Fin 𝒢.s ⊕ Φ → F := Sum.elim (fun i => 𝒢.z.val (𝒢.T i)) fun u => 𝒢.z.val (u : 𝒢.K)
  let v : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ → F := fun s =>
    Sum.elim (fun t => if s = t then 1 else 0) fun u => 𝒢.z.val (𝒢.D s (u : 𝒢.K))
  let f : Φ → Option (Fin 𝒢.s) → Fin 𝒢.s ⊕ Φ := fun l o => o.elim (.inr l) .inl
  have hf : ∀ l, Function.Injective (f l) := by
    intro l o₁ o₂ h
    rcases o₁ with _ | t₁ <;> rcases o₂ with _ | t₂
    · rfl
    · exact absurd h (by simp [f])
    · exact absurd h (by simp [f])
    · simp only [f, Option.elim_some, Sum.inl.injEq] at h
      rw [h]
  have hxf : ∀ l, x ∘ f l = fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (l : 𝒢.K) 𝒢.T) := by
    intro l
    funext o
    cases o <;> rfl
  have hgA : ∀ (l : Φ) (o : Option (Fin 𝒢.s)), o.elim (l : 𝒢.K) 𝒢.T ∈ 𝒢.z.A := by
    intro l o
    cases o with
    | none => exact (hreg l l.2).1
    | some t => exact sumCondition_5 t
  have hvalImpl : ∀ (l : Φ) (Q : MvPolynomial (Option (Fin 𝒢.s)) ℤ), aeval (x ∘ f l) Q =
      𝒢.z.val (aeval (fun o : Option (Fin 𝒢.s) => o.elim (l : 𝒢.K) 𝒢.T) Q) := by
    intro l Q
    rw [hxf, (mvPolynomialIdentity_3 𝒢.z _ (hgA l) Q).2]
    rfl
  have hdiag : ∀ l, dualNumber_3 P l = rename (f l) (P l) := fun _ => rfl
  have hpd : ∀ l o, pderiv (f l o) (dualNumber_3 P l) = rename (f l) (pderiv o (P l)) :=
    fun l o => by rw [hdiag, pderiv_rename (hf l)]
  have hpd0 : ∀ (l j : Φ), j ≠ l → pderiv (.inr j) (dualNumber_3 P l) = 0 := by
    intro l j hjl
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename (f l) (P l) hm)
    cases o with
    | none => exact hjl (Sum.inr_injective ho).symm
    | some t => cases ho
  have hzeroImpl : 𝒢.z.val 0 = 0 := valueEqZero_2 𝒢.z
  have htan : TangentImpl (dualNumber_3 P) x v := by
    refine ⟨fun l => ?_, ?_, fun _ _ => rfl, fun s l => ?_⟩
    · rw [hdiag, aeval_rename, hvalImpl, hAevalAevalIdentity_3, hzeroImpl]
    · have hM : (Matrix.of fun i j : Φ => aeval x (pderiv (.inr j) (dualNumber_3 P i))) =
          Matrix.diagonal fun i => aeval (x ∘ f i) (pderiv none (P i)) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.of_apply, Matrix.diagonal_apply_eq]
          rw [show (Sum.inr i : Fin 𝒢.s ⊕ Φ) = f i none from rfl, hpd, aeval_rename]
        · rw [Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, hpd0 i j (Ne.symm hij), map_zero]
      rw [hM, Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      rw [hxf]
      exact hchainInProof_2 i
    · rw [Fintype.sum_sum_type,
        Finset.sum_eq_single l (fun j _ hj => by rw [hpd0 l j hj, map_zero, mul_zero]) (by simp)]
      have hinl : ∀ t, pderiv (Sum.inl t) (dualNumber_3 P l) = rename (f l) (pderiv (some t) (P l)) :=
        fun t => hpd l (some t)
      have hinr : pderiv (Sum.inr l) (dualNumber_3 P l) = rename (f l) (pderiv none (P l)) := hpd l none
      simp only [hinl, hinr, aeval_rename, hvalImpl]
      simp only [v, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      set g : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim (l : 𝒢.K) 𝒢.T
      have hchain := aevalIdentity_42 (𝒢.D s) g (P l)
      rw [hAevalAevalIdentity_3 l, map_zero, Fintype.sum_option] at hchain
      have hDualIdentity_2 : ∀ t, 𝒢.D s (𝒢.T t) = if s = t then 1 else 0 := 𝒢.dual s
      have hg0 : g none = l := rfl
      have hgs : ∀ t, g (some t) = 𝒢.T t := fun _ => rfl
      simp only [hg0, hgs, hDualIdentity_2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true] at hchain
      have hA1 := (mvPolynomialIdentity_3 𝒢.z g (hgA l) (pderiv none (P l))).1
      have hA2 := (mvPolynomialIdentity_3 𝒢.z g (hgA l) (pderiv (some s) (P l))).1
      have hDA : 𝒢.D s (l : 𝒢.K) ∈ 𝒢.z.A := (hDimIdentity_17 s _ (hreg l l.2)).1
      have := congrArg 𝒢.z.val hchain
      rw [hzeroImpl, addNePadicValRat 𝒢.z (mul_mem hA1 hDA) hA2, algebraMapInProof_2 𝒢.z hA1 hDA] at this
      linear_combination -this
  rcases hDF n β (Fin 𝒢.s) Φ P (by simpa using hsn) (by simpa using hΦ)
    (fun l => ⟨(hchainInProof_3 l).1.trans (le_trans (by rfl) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this)),
      (hchainInProof_3 l).2.trans (Nat.pow_le_pow_right (by norm_num) (by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hβ
        simpa [size] using this))⟩) F x v htan with hE | hmainImpl
  · exact Or.inl hE
  refine Or.inr fun N ℓ hℓ hfr => ?_
  choose U hchainInProof_4 hLe_75 hchainInProof_7 using hfr
  have hkeyImpl : ∀ (u : Fin 𝒢.s → 𝒢.K) (hu : ∀ i, u i ∈ Φ), matrixDet_2 𝒢.D u ≠ 0 →
      matrixDet_3 x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (matrixDet_2 𝒢.D u) ∧
        matrixDet_3 x v (fun t => .inr ⟨u t, hu t⟩) ≠ 0 := by
    intro u hu hJImpl
    have hHchain_3 : ∀ i, 𝒢.CoeffEvalCondition 2 L (u i) := fun i => hreg _ (hu i)
    have hu0 : ∀ i, u i ≠ 0 := by
      intro i h0
      apply hJImpl
      unfold matrixDet_2
      exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]
    have hinv : ∀ i, 𝒢.CoeffEvalCondition 2 (L + 1) (u i)⁻¹ := fun i => (hFinrankIdentity_32.2.2.2.2.1 (u i) hR0Impl (hHchain_3 i)).2
    have hDetDistinct : ∀ i, 𝒢.z.val (u i) ≠ 0 := fun i => (hFinrankIdentity_32.2.2.2.2.1 (u i) hR0Impl (hHchain_3 i)).1 (hu0 i)
    have hValuationEqOne : ∀ b i, 𝒢.CoeffEvalCondition 2 (L + dimInProof a 2) (𝒢.D b (u i)) := fun b i => hDimIdentity_17 b _ (hHchain_3 i)
    have hCoeffEqMulPos : ∀ b i, (Matrix.of fun b i => 𝒢.D b (u i) / u i) b i ∈ 𝒢.z.A := fun b i => by
      rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (hValuationEqOne b i).1 (hinv i).1
    have heq : matrixDet_3 x v (fun t => .inr ⟨u t, hu t⟩) = 𝒢.z.val (matrixDet_2 𝒢.D u) := by
      unfold matrixDet_3 matrixDet_2
      rw [(detEqMatrix 𝒢.z _ hCoeffEqMulPos).2]
      congr 1
      ext b i
      simp only [Matrix.of_apply, Matrix.map_apply, v, x, Sum.elim_inr, div_eq_mul_inv]
      rw [algebraMapInProof_2 𝒢.z (hValuationEqOne b i).1 (hinv i).1, algebraMapMulInvCancelEq 𝒢.z (hHchain_3 i).1 (hinv i).1 (hu0 i)]
    refine ⟨heq, ?_⟩
    let M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b i => 𝒢.D b (u i)
    have hdetImpl := (hlength F 𝒢 a 2 (L + dimInProof a 2) hDepthEqBy_2).2.1 (Fin 𝒢.s) M (by simpa using hsa)
      fun b i => hValuationEqOne b i
    have hJ' := hJImpl
    rw [matrixIdentity_251] at hJ'
    have hdet0 : 𝒢.z.val M.det ≠ 0 :=
      ((injectiveAlgebraMap_25 F 𝒢 a 2 (L + dimInProof a 2 + dimInProof a 2)).2.2.2.2.1 _ hValueNonneg_79 hdetImpl.1).1 (left_ne_zero_of_mul hJ')
    have hprodImpl := prodIdentity_4 𝒢.z Finset.univ (fun i => (u i)⁻¹) fun i _ => (hinv i).1
    rw [heq, matrixIdentity_251, algebraMapInProof_2 𝒢.z hdetImpl.1.1 hprodImpl.1, hprodImpl.2]
    refine mul_ne_zero hdet0 (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    rw [algebraMapMulInvCancelEq 𝒢.z (hHchain_3 i).1 (hinv i).1 (hu0 i)]
    exact inv_ne_zero (hDetDistinct i)
  let B := {I : Fin 𝒢.s → Fin 𝒢.s ⊕ Φ // matrixDet_3 x v I ≠ 0}
  let c : Place F → B := fun w => ⟨fun t => .inr ⟨U w t, hchainInProof_4 w t⟩, (hkeyImpl (U w) (hchainInProof_4 w) (hLe_75 w)).2⟩
  have hxB : ∀ (I : B) t, x (I.1 t) ≠ 0 := by
    intro I t h0
    apply I.2
    unfold matrixDet_3
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0]
  have key := LiftLangConditionCondition.sumLeInl hPL (fun I : B => matrixDet_3 x v I.1)
    (fun (I : B) t => x (I.1 t)) (fun I => I.2) hxB c N ℓ hℓ fun w => by
      have h := hchainInProof_7 w
      rw [← (hkeyImpl (U w) (hchainInProof_4 w) (hLe_75 w)).1] at h
      exact h
  have hF := hmainImpl (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) (fun w => (c _).2)
    fun w => (c _).2
  change _ ≤ 1 / 2 ^ β * ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) + _ at hF
  have hfsImpl : infinitePlaceMult (fun I : B => matrixDet_3 x v I.1) (fun (I : B) t => x (I.1 t))
      (fun w => c (.inl w)) (fun w => c (.inr w)) = infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s))
      (fun w => (c (.inl w)).1) (fun w => (c (.inr w)).1) := rfl
  linarith

end Arithmetic.V.SharpForm
