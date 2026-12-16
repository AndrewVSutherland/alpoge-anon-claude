module
public import P.VojtaSharpForm.SizedDerivations.Derivation

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Arithmetic.V.SharpForm.SizedCommutatorApplyTheory
open Fintype (card)

namespace LiftBoundConditionCondition_2

private lemma hfinSupport (hPL : PlaceDeterminants.NumberFieldPlaceCondition) {ι A : Type} [Fintype A] (x : ι → ℚ)
    (V : Matrix A ι ℚ) (U₁ : Matrix Unit ι ℚ) (rationalInProof_7 : ℚ) (Λ : ℝ) (hValueNeZero_35 : rationalInProof_7 ≠ 0)
    (hS : PolynomialNatDegreeCondition_2 x (fromRows V U₁) (Real.exp (-Λ)) (Sum.elim 0 fun _ => rationalInProof_7)) : ComputableFactorialCondition x V U₁ Λ := by
  classical
  have habs : ∀ w t, elimPadicNorm w t = PlaceDeterminants.surjectiveIffValuation w t := fun w t => (hPL.1 w t).symm
  have hfin := (hPL.2.2 rationalInProof_7 hValueNeZero_35).1
  have hfin' : (Function.support fun w : Option Nat.Primes => w.elim Λ fun _ => (0 : ℝ)).Finite :=
    (Set.finite_singleton none).subset fun w hw => by cases w <;> simp_all
  refine ⟨fun w => Real.log (elimPadicNorm w rationalInProof_7) + w.elim Λ fun _ => 0, ?_, ?_, ?_⟩
  · refine (hfin.union hfin').subset fun w hw => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hw (show Real.log (elimPadicNorm w rationalInProof_7) + _ = 0 by rw [hc.1, hc.2, add_zero])
  · rw [finsum_add_distrib hfin hfin', (hPL.2.2 rationalInProof_7 hValueNeZero_35).2.1,
      finsum_eq_single _ none fun w hw => by cases w <;> simp_all]
    simp
  · intro w C' C hball
    have hvImpl : Sum.elim (C' ()) (fun _ => C () ()) ᵥ* fromRows V U₁ = (C' * V + C * U₁) () := by
      funext l
      simp [vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type]
    have hS' := hS w _ (by rw [hvImpl]; exact hball ())
    have hElim : Sum.elim (C' ()) (fun _ => C () ()) ⬝ᵥ Sum.elim (0 : A → ℚ) (fun _ : Unit => rationalInProof_7) =
        C () () * rationalInProof_7 := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hElim, habs, map_mul, ← habs, ← habs] at hS'
    have hpos : 0 < elimPadicNorm w rationalInProof_7 := by rw [habs]; exact (PlaceDeterminants.surjectiveIffValuation w).pos hValueNeZero_35
    have hexpImpl : Real.exp (-(Real.log (elimPadicNorm w rationalInProof_7) + w.elim Λ fun _ => 0)) =
        Real.exp (-(w.elim Λ fun _ => 0)) / elimPadicNorm w rationalInProof_7 := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, div_eq_mul_inv,
        mul_comm]
    rw [det_unique, hexpImpl, le_div_iff₀ hpos]
    refine hS'.trans (le_of_eq ?_)
    cases w <;> simp

private lemma logBound_52 (uniformPoints_4 : CharZeroDerivationCondition_3) (hPL : PlaceDeterminants.NumberFieldPlaceCondition) (hR : CharZeroGermCondition)
    (htargetInProof : PrimesCoeffConditionCondition) {𝒢 : Germ ℚ} {a X L R r c : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : ι → 𝒢.K} {f₀ g₀ : κ → 𝒢.K}
    {b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K} {ϑ : ℚ} {Λ : ℝ} {S : Finset Nat.Primes}
    (hsa : 𝒢.s ≤ a) (hALeL : a ≤ L) (hX : 2 ≤ X) (ha1Impl : 1 ≤ a) (hL0Impl : 𝒢.IntermediateFieldValMaskMaskData a X L 0)
    (hL1Impl : 𝒢.IntermediateFieldValMaskMaskData a X (L + 1 + dimInProof a 1) 2) (hU : 𝒢.FieldIdentitySubmatrixCondition a X L f) (htargetInProof_2 : 𝒢.LeadInlCarrier X L b)
    (htargetInProof_3 : CharZeroDerivationRankGermData f₀ g₀ b) (hR0Impl : 0 < R) (w : Option Nat.Primes) (I : κ → ι) (γ : κ → 𝒢.K)
    (aevalInProof_90 : ∀ x, aevalInProof_2 (f ∘ I) γ (b x) = aevalInProof_2 f₀ g₀ (b x)) (htrImpl : RangeCondition_8 R f γ)
    (hγ : ∀ i, 𝒢.CoeffEvalCondition X L (γ i) ∧ (elimPadicNorm w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R)
    (e e' : Fin r ⊕ Fin c → ℚ)
    (hu : CoeffCondition_6 w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e x • b (.inl x)) (f l)))
    (hu' : CoeffCondition_6 w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e' x • b (.inl x)) (f l))) :
    elimPadicNorm w (ϑ * 𝒢.z.val (aevalInProof_2 f₀ g₀ ⁅∑ x, e x • b (.inl x), ∑ x, e' x • b (.inl x)⁆)) ≤
      Real.exp (w.elim (-Λ + Real.log (2 * card κ))
        fun q => if q ∈ S then Real.log (q : ℕ) else 0) := by
  classical
  have hX1 : 1 ≤ X := by omega
  have habs : ∀ w t, elimPadicNorm w t = PlaceDeterminants.surjectiveIffValuation w t := fun w t => (hPL.1 w t).symm
  have hL2 : 𝒢.IntermediateFieldValMaskMaskData a X L 2 := sizeDim hL1Impl hALeL (by omega)
  have hbT : ∀ x j, 𝒢.CoeffEvalCondition X L (b x (𝒢.T j)) := htargetInProof_2.2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hU.2 l).1.1
  have rEqZero : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hU.2 l).2
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => isLocalMem (hfA l) (rEqZero l)
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (dimInProof_15 hR hL2 (hU.2 l).1 (hbT x)).1
  set D := ∑ x, e x • b (.inl x) with hD
  set D' := ∑ x, e' x • b (.inl x) with hD'
  have hDspan : ∀ e : Fin r ⊕ Fin c → ℚ,
      ∑ x, e x • b (.inl x) ∈ Submodule.span 𝒢.K (Set.range b) := fun e =>
    Submodule.sum_mem _ fun x _ => by
      rw [derivationSmulApplyEq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hDker : ∀ e : Fin r ⊕ Fin c → ℚ, aevalInProof_2 f₀ g₀ (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [aevalIdentity_352]
    exact Finset.sum_eq_zero fun x _ => by rw [aevalIdentity_355, htargetInProof_3.kernel, mul_zero]
  have hInrNeNeZero : aevalInProof_2 (f ∘ I) γ (b (.inr ())) ≠ 0 := by rw [aevalInProof_90]; exact htargetInProof_3.ne_zero
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hInrNeNeZero
  have hCardIdentity_25 : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1.1
  have hv1 : 𝒢.z.val (γ i₁) ≠ 0 := valuationNeZero hR hL0Impl (hγ i₁).1 (left_ne_zero_of_mul hi₁)
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun i => elimPadicNorm w (𝒢.z.val (γ i)))
    ⟨i₁, Finset.mem_univ _⟩
  have hHtarget_3 : 0 < elimPadicNorm w (𝒢.z.val (γ l)) :=
    (show 0 < elimPadicNorm w (𝒢.z.val (γ i₁)) by rw [habs]; exact (PlaceDeterminants.surjectiveIffValuation w).pos hv1).trans_le
      (hl i₁ (Finset.mem_univ _))
  have hvl : 𝒢.z.val (γ l) ≠ 0 := fun h => by
    rw [h, habs, map_zero] at hHtarget_3
    exact lt_irrefl _ hHtarget_3
  have realInProof_103 : γ l ≠ 0 := fun h => hvl (by rw [h, valueEqZero_2])
  have hHtarget_6 : (γ l)⁻¹ ∈ 𝒢.z.A := isLocalMem (hCardIdentity_25 l) hvl
  set g' : κ → 𝒢.K := fun i => γ i / γ l with hg'
  have hCoeToNNRealIdentity_4 : ∀ i, 𝒢.CoeffEvalCondition X (L + 1 + dimInProof a 1) (g' i) := fun i => by
    simp only [g', div_eq_mul_inv]
    exact polynomialIdentity_5 hR hsa (by omega) hX ha1Impl (sizedInProof_2 hX1 le_rfl (by omega) (hγ i).1)
      (addDistinct hR hL0Impl (hγ l).1)
  have hMulMemIdentity : ∀ i, g' i ∈ 𝒢.z.A := fun i => (hCoeToNNRealIdentity_4 i).1
  have hHtarget_2 : ∀ x i, b x (g' i) ∈ 𝒢.z.A := fun x i =>
    (dimInProof_15 hR hL1Impl (hCoeToNNRealIdentity_4 i) fun j => sizedInProof_2 hX1 le_rfl (by omega) (hbT x j)).1
  have hHtarget_5 : ∀ i, 𝒢.z.val (g' i) = 𝒢.z.val (γ i) / 𝒢.z.val (γ l) := fun i => by
    simp only [g', div_eq_mul_inv]
    rw [algebraMapInProof_2 (hCardIdentity_25 i) hHtarget_6, eqOrNeInvZeroEq (hCardIdentity_25 l) hHtarget_6]
  have hCastSuccIdentity : ∀ (e : Fin r ⊕ Fin c → ℚ) i, (∑ x, e x • b (.inl x)) (g' i) ∈ 𝒢.z.A := fun e i =>
    (aevalAevalEqAlgebraMap e (fun x => b (.inl x)) fun x => hHtarget_2 _ i).1
  have hDf : ∀ (e : Fin r ⊕ Fin c → ℚ) l, (∑ x, e x • b (.inl x)) (f l) ∈ 𝒢.z.A := fun e l =>
    (aevalAevalEqAlgebraMap e (fun x => b (.inl x)) fun x => hbf _ l).1
  have hspanImpl : ∀ d ∈ Submodule.span 𝒢.K (Set.range b), aevalInProof_2 (f ∘ I) γ d = aevalInProof_2 f₀ g₀ d :=
    fun d hd => aevalIdentity_271 _ _ _ _ b aevalInProof_90 hd
  have hkerImpl : ∀ e : Fin r ⊕ Fin c → ℚ, aevalInProof_2 (f ∘ I) g' (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [aevalIdentity_391, hspanImpl _ (hDspan e), hDker, mul_zero]
  have hkeyImpl : aevalInProof_2 f₀ g₀ ⁅D, D'⁆ = γ l * submoduleDerivation (f ∘ I) g' D D' := by
    rw [← uniformPoints_4 𝒢.K κ (f ∘ I) g' D D' (hkerImpl _) (hkerImpl _), aevalIdentity_391,
      hspanImpl _ (htargetInProof_3.submoduleSpanInProof_26 D (hDspan _) D' (hDspan _)), ← mul_assoc, mul_inv_cancel₀ realInProof_103,
      one_mul]
  obtain ⟨hHtarget_7, hHtarget_8⟩ := submoduleDerivationEqSum (f ∘ I) g' D D' (hCastSuccIdentity _) (hCastSuccIdentity _) (fun i => hDf _ _)
    (fun i => hDf _ _) (fun i => hfA _) (fun i => hfi _)
  have hgleImpl : ∀ i, elimPadicNorm w (𝒢.z.val (g' i)) ≤ 1 := fun i => by
    rw [hHtarget_5, habs, map_div₀, ← habs, ← habs]
    exact div_le_one_of_le₀ (hl i (Finset.mem_univ _)) hHtarget_3.le
  have hk : ∀ e : Fin r ⊕ Fin c → ℚ, ∑ i, 𝒢.z.val (g' i) *
      (𝒢.z.val ((∑ x, e x • b (.inl x)) (f (I i))) / 𝒢.z.val (f (I i))) = 0 := fun e => by
    have := aevalEqSum_7 (f ∘ I) g' _ hMulMemIdentity (fun i => hDf e _) (fun i => hfA _) (fun i => hfi _)
    rw [hkerImpl, valueEqZero_2] at this
    exact this.symm
  have hsvImpl : ∀ n : κ → ℤ,
      𝒢.z.val (∑ i, (n i : 𝒢.K) * g' i) = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) := fun n => by
    rw [(algebraMapEqSum Finset.univ fun i => (mulIdentity_727 (n i) (hMulMemIdentity i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (mulIdentity_727 (n i) (hMulMemIdentity i)).2
  have hHtarget : ∀ (n : κ → ℤ) (e : Fin r ⊕ Fin c → ℚ),
      𝒢.z.val ((∑ x, e x • b (.inl x)) (∑ i, (n i : 𝒢.K) * g' i)) =
      ∑ i, (n i : ℚ) * 𝒢.z.val ((∑ x, e x • b (.inl x)) (g' i)) := fun n e => by
    rw [map_sum]
    simp only [mulIdentity_773]
    rw [(algebraMapEqSum Finset.univ fun i => (mulIdentity_727 (n i) (hCastSuccIdentity e i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (mulIdentity_727 (n i) (hCastSuccIdentity e i)).2
  have subgroupEquiv_26 : ∀ n : κ → ℤ, (∀ i, |n i| ≤ R) →
      (∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) = 0 ∧ ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) = 0) ∨
        ∃ l', (𝒢.z.val ∘ f) l' = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) ∧
          𝒢.z.val (D (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) ∧
          𝒢.z.val (D' (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) := fun n hn => by
    rcases htrImpl l n hn with h0 | ⟨l', hl'⟩
    · have h0Impl : ∑ i, (n i : 𝒢.K) * g' i = 0 := h0
      left
      refine ⟨?_, ?_⟩
      · rw [← hHtarget n e, h0Impl, map_zero, valueEqZero_2]
      · rw [← hHtarget n e', h0Impl, map_zero, valueEqZero_2]
    · have hWEqBy : f l' = ∑ i, (n i : 𝒢.K) * g' i := hl'
      right
      exact ⟨l', by simp only [Function.comp_apply]; rw [hWEqBy, hsvImpl], by rw [hWEqBy, hHtarget],
        by rw [hWEqBy, hHtarget]⟩
  have hbbImpl := htargetInProof ι κ w R (𝒢.z.val ∘ f) _ _ I (fun i => 𝒢.z.val (g' i))
    (fun i => 𝒢.z.val (D (g' i))) (fun i => 𝒢.z.val (D' (g' i))) hR0Impl rEqZero hu hu' hgleImpl
    (hk e) (hk e') subgroupEquiv_26
  rw [hkeyImpl, algebraMapInProof_2 (hCardIdentity_25 l) hHtarget_7, hHtarget_8, ← mul_assoc, habs, map_mul, ← habs, ← habs]
  have h1 := (hγ l).2.1
  have hn1 : 0 ≤ elimPadicNorm w (ϑ * 𝒢.z.val (γ l)) := by rw [habs]; exact (PlaceDeterminants.surjectiveIffValuation w).nonneg _
  have hn2 : 0 ≤ elimPadicNorm w (∑ i,
      (𝒢.z.val (D' (g' i)) * (𝒢.z.val (D ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)) -
      𝒢.z.val (D (g' i)) * (𝒢.z.val (D' ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)))) := by
    rw [habs]; exact (PlaceDeterminants.surjectiveIffValuation w).nonneg _
  cases w with
  | none =>
    have hValueNonneg_22 : (0 : ℝ) < 2 * card κ := by
      have : 0 < card κ := Fintype.card_pos_iff.mpr ⟨l⟩
      positivity
    refine (mul_le_mul h1 hbbImpl hn2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    simp only [Option.elim]
    rw [Real.exp_add, Real.exp_log hValueNonneg_22]
  | some q =>
    refine (mul_le_mul h1 hbbImpl hn2 zero_le_one).trans ?_
    have hq1Impl : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
    simp only [Option.elim, one_mul]
    by_cases hqS : q ∈ S
    · simp only [hqS, ite_true, Real.exp_log (show (0 : ℝ) < ((q : ℕ) : ℝ) by positivity)]
      split_ifs
      · exact hq1Impl
      · exact le_rfl
    · simp only [hqS, ite_false, Real.exp_zero]
      split_ifs with hc
      · exact le_rfl
      · exact absurd (fun i => (hγ i).2.2 q hqS) hc

private lemma addLeFactorial (a r c k : ℕ) (Λ T : ℝ) (hk : k ≤ a) (hkInProof : 0 < k)
    (hrc : r + c + 1 ≤ a) :
    ((c : ℝ) / 2 + 1) * Λ - c / 2 * T - 9 * ((a : ℝ) + 1) ^ 2 ≤
      Λ + (-((c : ℝ) / 2 * (-Λ + Real.log (2 * (k : ℝ)) + T)) - (c : ℝ) ^ 2) -
        4 * ((r + c + 1 + 1 : ℕ) : ℝ) ^ 2 := by
  have hk' : (k : ℝ) ≤ a := by exact_mod_cast hk
  have hMonoIdentity_12 : (r : ℝ) + c + 1 ≤ a := by exact_mod_cast hrc
  have hkp : (0 : ℝ) < k := by exact_mod_cast hkInProof
  have differentiableOnEqExp : Real.log (2 * k) ≤ 2 * k :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have e1 : (c : ℝ) / 2 * Real.log (2 * k) ≤ c * a :=
    calc (c : ℝ) / 2 * Real.log (2 * k)
        ≤ c / 2 * (2 * k) := mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
      _ = c * k := by ring
      _ ≤ c * a := mul_le_mul_of_nonneg_left hk' hc0
  have e2 : (c : ℝ) * a ≤ (a + 1) ^ 2 := by nlinarith
  have e3Impl : (c : ℝ) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  have e4 : ((r : ℝ) + c + 1 + 1) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  push_cast
  nlinarith [e1, e2, e3Impl, e4]

end LiftBoundConditionCondition_2

open LiftBoundConditionCondition_2 in
theorem hbasisApplyHlength : LiftBoundConditionCondition_2 := by
  intro uniformPoints_4 hPL encodeInProof_10 hbasisApply hR hlength htargetInProof 𝒢 a X L R r c ι κ _ _ f f₀ g₀ b ϑ Λ S uniformPointsHbasisApply hU hU₀ hg₀ htargetInProof_2
    coeFinsetProd_2 htargetInProof_3 hValuePos_4 hR0Impl hCompInProof_8 hClosedBallCons
  classical
  obtain ⟨hsa, hALeL, hX, -⟩ := id uniformPointsHbasisApply
  have hTopEqPosOfNeZero : aevalInProof_2 f₀ g₀ (b (.inr ())) ≠ 0 := htargetInProof_3.ne_zero
  obtain ⟨i₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hTopEqPosOfNeZero
  have hκ : card κ ≤ a := hU₀.1
  have hLtOfLtOfLeIdentity_5 : 0 < card κ := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have ha1Impl : 1 ≤ a := by omega
  have hc1 : 1000 ≤ dimInProof a 1 := by simp only [dimInProof, pow_one]; omega
  have hc2Impl : dimInProof a 2 = dimInProof a 1 * dimInProof a 1 := by simp [dimInProof]; ring
  have hc4Impl : dimInProof a 4 = dimInProof a 1 * dimInProof a 1 * (dimInProof a 1 * dimInProof a 1) := by simp [dimInProof]; ring
  have hc0 : dimInProof a 0 = 1 := dimEqOne a
  have hInsertNotMem : ∀ M k, a ≤ M → M + dimInProof a k ≤ L + dimInProof a 4 → 𝒢.IntermediateFieldValMaskMaskData a X M k := fun M k ha hle =>
    sizeDim uniformPointsHbasisApply ha hle
  have hbig : dimInProof a 1 * dimInProof a 1 * 4 ≤ dimInProof a 1 * dimInProof a 1 * (dimInProof a 1 * dimInProof a 1) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have hDimEqLeMulOfPosLeft : dimInProof a 1 ≤ dimInProof a 1 * dimInProof a 1 := Nat.le_mul_of_pos_left _ (by omega)
  set N := L + dimInProof a 2 + 4 * dimInProof a 1 with hN
  have hN2 : 𝒢.IntermediateFieldValMaskMaskData a X N 2 := hInsertNotMem N 2 (by omega) (by rw [hN, hc2Impl, hc4Impl]; nlinarith)
  have hInlInrDistinct : 𝒢.IntermediateFieldValMaskMaskData a X (N + dimInProof a 2) 0 :=
    hInsertNotMem _ 0 (by omega) (by rw [hN, hc0, hc2Impl, hc4Impl]; nlinarith)
  have inlInr : 𝒢.IntermediateFieldValMaskMaskData a X N 0 := hInsertNotMem _ 0 (by omega) (by rw [hN, hc0, hc2Impl, hc4Impl]; nlinarith)
  have hL2 : 𝒢.IntermediateFieldValMaskMaskData a X L 2 := hInsertNotMem L 2 hALeL (by rw [hc2Impl, hc4Impl]; nlinarith)
  have hL0Impl : 𝒢.IntermediateFieldValMaskMaskData a X L 0 := hInsertNotMem L 0 hALeL (by rw [hc0, hc4Impl]; nlinarith)
  have hL1Impl : 𝒢.IntermediateFieldValMaskMaskData a X (L + 1 + dimInProof a 1) 2 := hInsertNotMem _ 2 (by omega) (by rw [hc2Impl, hc4Impl]; nlinarith)
  have hbT : ∀ x j, 𝒢.CoeffEvalCondition X L (b x (𝒢.T j)) := htargetInProof_2.2
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (dimInProof_15 hR hL2 (hU.2 l).1 (hbT x)).1
  have hHtarget_4 : ∀ i, 𝒢.CoeffEvalCondition X L (f₀ i) := fun i => (hU₀.2 i).1
  have hcard : r + c + 1 ≤ a := by
    have := coeFinsetProd_2.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit] at this
    exact this.trans hU.1
  set x : ι → ℚ := 𝒢.z.val ∘ f with hx
  set V := 𝒢.mvPolynomialIffEval (b ∘ .inl ∘ .inl) f with hV
  set W := 𝒢.mvPolynomialIffEval (b ∘ .inl ∘ .inr) f with hW
  set U₁ := 𝒢.mvPolynomialIffEval (b ∘ .inr) f with hU₁
  have hrows : 𝒢.mvPolynomialIffEval b f = fromRows (fromRows V W) U₁ := by
    ext ((j | j) | j) l <;> rfl
  have htarget : 𝒢.mvPolynomialIffEval (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f = fromRows W U₁ := by
    ext (j | j) l <;> rfl
  have hInrIdentity_30 : 𝒢.CoeffEvalCondition X N (aevalInProof_2 f₀ g₀ (b (.inr ()))) :=
    dimAeval hR hsa hALeL hX ha1Impl hκ hL2 hHtarget_4 hg₀ (hbT _)
  have hInrDistinct_6 : ϑ * 𝒢.z.val (aevalInProof_2 f₀ g₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero hValuePos_4 (valuationNeZero hR inlInr hInrIdentity_30 hTopEqPosOfNeZero)
  have hFromRowsEqBy : ComputableFactorialCondition x (fromRows V W) U₁ Λ := by
    refine hfinSupport hPL x _ U₁ _ Λ hInrDistinct_6 ?_
    have hθ : (fun x => ϑ * 𝒢.z.val (aevalInProof_2 f₀ g₀ (b x))) =
        Sum.elim (0 : Fin r ⊕ Fin c → ℚ) fun _ => ϑ * 𝒢.z.val (aevalInProof_2 f₀ g₀ (b (.inr ()))) := by
      funext y
      rcases y with y | y
      · simp [htargetInProof_3.kernel, valueEqZero_2]
      · rfl
    rw [← hrows, ← hθ]
    exact hCompInProof_8
  obtain ⟨FlipCondition, flipCondition_12⟩ : ∃ FlipCondition : Matrix (Fin c) (Fin c) 𝒢.K,
      FlipCondition = Matrix.of fun i j => aevalInProof_2 f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := ⟨_, rfl⟩
  have hFlipConditionIdentity_3 : ∀ i j, 𝒢.CoeffEvalCondition X N (FlipCondition i j) := fun i j => by
    rw [flipCondition_12, of_apply, uniformPoints_4 𝒢.K κ f₀ g₀ _ _ (htargetInProof_3.kernel _) (htargetInProof_3.kernel _)]
    exact dimSubmoduleDerivation hR hsa hALeL hX ha1Impl hκ hL2 hHtarget_4 hg₀ (hbT _) (hbT _)
  have hFlipConditionIdentity_2 : ∀ i j, FlipCondition i j ∈ 𝒢.z.A := fun i j => (hFlipConditionIdentity_3 i j).1
  have hDetIdentity_5 := ((hlength ℚ 𝒢 a X N hN2).2.1 (Fin c) FlipCondition (by simp only [Fintype.card_fin]; omega) hFlipConditionIdentity_3).1
  have hDetDistinct_3 : 𝒢.z.val FlipCondition.det ≠ 0 := valuationNeZero hR hInlInrDistinct hDetIdentity_5 (by rw [flipCondition_12]; exact htargetInProof_3.matrixNeZero_3)
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin c) (Fin c) ℚ, B = Matrix.of fun i j => ϑ * 𝒢.z.val (FlipCondition i j) :=
    ⟨_, rfl⟩
  have hMatrixIdentity_12 : B.det ≠ 0 := by
    have : B = ϑ • FlipCondition.map 𝒢.z.val := by ext i j; simp [hB]
    rw [this, det_smul, ← detEqMatrix FlipCondition hFlipConditionIdentity_2]
    exact mul_ne_zero (pow_ne_zero _ hValuePos_4) hDetDistinct_3
  have periodPair : ∀ (isUnitComap : Fin r → ℚ) (y : Fin c → ℚ),
      isUnitComap ᵥ* V + y ᵥ* W = fun l => 𝒢.z.val ((∑ x, Sum.elim isUnitComap y x • b (.inl x)) (f l)) := by
    intro isUnitComap y
    funext l
    rw [(aevalAevalEqAlgebraMap (Sum.elim isUnitComap y) (fun x => b (.inl x)) fun x => hbf _ l).2]
    simp [hV, hW, Germ.mvPolynomialIffEval, vecMul, dotProduct, Fintype.sum_sum_type]
  have hMvPolynomialEqIsomorphic : ∀ (isUnitComap toExtInProof_23 : Fin r → ℚ) (y y' : Fin c → ℚ), y ⬝ᵥ B *ᵥ y' =
      ϑ * 𝒢.z.val (aevalInProof_2 f₀ g₀
        ⁅∑ x, Sum.elim isUnitComap y x • b (.inl x), ∑ x, Sum.elim toExtInProof_23 y' x • b (.inl x)⁆) := by
    intro isUnitComap toExtInProof_23 y y'
    have h1 : ∀ i, (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * FlipCondition i j)) ∈ 𝒢.z.A ∧
        𝒢.z.val (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * FlipCondition i j)) =
          ∑ j, y i * (y' j * 𝒢.z.val (FlipCondition i j)) := fun i => by
      obtain ⟨hm, hvImpl⟩ := algebraMapEqSum Finset.univ fun j =>
        (mulIdentity_741 (y i) (mulIdentity_741 (y' j) (hFlipConditionIdentity_2 i j)).1).1
      refine ⟨hm, hvImpl.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
      rw [(mulIdentity_741 _ (mulIdentity_741 (y' j) (hFlipConditionIdentity_2 i j)).1).2,
        (mulIdentity_741 _ (hFlipConditionIdentity_2 i j)).2]
    have hM : ∀ i j, FlipCondition i j = aevalInProof_2 f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := fun i j => by
      rw [flipCondition_12, of_apply]
    rw [aevalIdentity_354 f₀ g₀ b htargetInProof_3.radical]
    simp only [← hM]
    rw [(algebraMapEqSum Finset.univ fun i => (h1 i).1).2, Finset.sum_congr rfl fun i _ => (h1 i).2, hB]
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  set coeffEqSign : Option Nat.Primes → ℝ := fun w =>
    w.elim (-Λ + Real.log (2 * card κ)) fun q => if q ∈ S then Real.log (q : ℕ) else 0 with elimLog_3
  have hSupportIdentity_24 : (Function.support (coeffEqSign ∘ some)).Finite :=
    S.finite_toSet.subset fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [elimLog_3, h'])
  have hbfin : (Function.support coeffEqSign).Finite := by
    refine ((hSupportIdentity_24.image some).union (Set.finite_singleton none)).subset fun w hw => ?_
    cases w with
    | none => right; rfl
    | some q => left; exact ⟨q, hw, rfl⟩
  have hHasSumUniv : ∑ᶠ w, coeffEqSign w = -Λ + Real.log (2 * card κ) + ∑ q ∈ S, Real.log (q : ℕ) := by
    rw [finsum_option hSupportIdentity_24, finsum_eq_sum_of_support_subset _ (s := S) fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [elimLog_3, h'])]
    simp only [elimLog_3, Option.elim]
    congr 1
    exact Finset.sum_congr rfl fun q hq => by simp [hq]
  have hbound : ∀ w (isUnitComap toExtInProof_23 : Fin r → ℚ) (y y' : Fin c → ℚ), CoeffCondition_6 w 1 x (isUnitComap ᵥ* V + y ᵥ* W) →
      CoeffCondition_6 w 1 x (toExtInProof_23 ᵥ* V + y' ᵥ* W) → elimPadicNorm w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (coeffEqSign w) := by
    intro w isUnitComap toExtInProof_23 y y' hu hu'
    obtain ⟨I, γ, aevalInProof_90, htrImpl, hγ⟩ := hClosedBallCons w
    rw [periodPair] at hu hu'
    rw [hMvPolynomialEqIsomorphic isUnitComap toExtInProof_23 y y']
    exact logBound_52 uniformPoints_4 hPL hR htargetInProof hsa hALeL hX ha1Impl hL0Impl hL1Impl hU htargetInProof_2 htargetInProof_3 hR0Impl w I γ aevalInProof_90 htrImpl hγ _ _
      hu hu'
  have hHbasisApplyIdentity_2 := hbasisApply ι (Fin r) (Fin c) x V W B coeffEqSign hMatrixIdentity_12 hbfin hbound
  have haddImpl := encodeInProof_10 ι (Fin r) (Fin c) Unit x V W U₁ Λ _ (fun l => (hU.2 l).2)
    (by rw [← hrows]; exact coeFinsetProd_2) hFromRowsEqBy hHbasisApplyIdentity_2
  rw [htarget]
  refine germInProof_3 haddImpl ?_
  rw [hHasSumUniv]
  simp only [Fintype.card_fin, Fintype.card_unit]
  exact addLeFactorial a r c (card κ) Λ _ hκ hLtOfLtOfLeIdentity_5 hcard

end Arithmetic.V.SharpForm
