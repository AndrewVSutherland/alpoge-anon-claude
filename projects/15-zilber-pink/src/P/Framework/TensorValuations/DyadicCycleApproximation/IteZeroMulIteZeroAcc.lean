module

public import P.Framework.TensorValuations.DyadicCycleApproximation.SignTypeAcc
public import P.Framework.TensorValuations.DyadicCycleApproximation.OrderDualIntegral

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.ProdUnivFourSignTypeTheory

variable {Q X A B : Type}

def mvPolynomialLeCard [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ :=
  if x a = x b ∧ x c = x d then 1 else 0

def topBound_3 [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => mvPolynomialLeCard 0 1 2 3
  | false => mvPolynomialLeCard 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem integralInProof_25 (a b c d : Fin 4) : Integral (mvPolynomialLeCard (Q := Q) a b c d) := fun x => by
  unfold mvPolynomialLeCard; split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem polynomialInProof_67 [Nonempty Q] (F : TensorValuation (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (labelledTensor (mvPolynomialLeCard (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have hE : ProtectedCondition (mvPolynomialLeCard (Q := Q) a b c d)
      (tensorKroneckerProduct (equalityTensor (A := Q) {a, b}) (equalityTensor (A := Q) {c, d})) :=
    ⟨MaxCondition.sub' (fun _ x => (x, x)) fun x => by grind [mvPolynomialLeCard, tensorKroneckerProduct, equalityTensor],
      MaxCondition.sub' (fun v z => cond (r v) z.1 z.2) fun z => by grind [mvPolynomialLeCard, tensorKroneckerProduct, equalityTensor]⟩
  rw [F.congr hE, F.mul _ _ _ (neIffArbitrary _) (neIffArbitrary _), F.logCard_4, F.logCard_4,
    add_mul]
  rfl

theorem topBoundNeIff [Nonempty Q] {O : MemConstMaxMaxData} (h : ¬ MaxCondition_2 O) :
    MemExpCondition O (mvPolynomialLeCard (Q := Q) 0 2 1 3) (sumMemSubmodule (topBound_3 (Q := Q))) := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have hs : topBound_3 (Q := Q) true ≠ 0 := fun h => by simpa [topBound_3, mvPolynomialLeCard] using congrFun h fun _ => q
  refine MemExpCondition.expBound_12 (Integral.sumMemSubmodule fun i => by cases i <;> exact integralInProof_25 (Q := Q) _ _ _ _)
    ((MaxCondition.subInProof_44 (topBound_3 (Q := Q)) true).finrankBound.lamNeZero hs) fun F hF => ?_
  have hle := not_lt.1 fun hlt => h ⟨F, hF, hlt⟩
  have differentiableOnEqExp : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [polynomialInProof_67 F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 hle with h1 | h1
  · exact (mul_le_mul_of_nonneg_right h1 differentiableOnEqExp).trans
      ((polynomialInProof_67 F ![true, true, false, false] (by decide)).symm.trans_le
        (F.isEmptyOrNonemptyFinrankBoundLe topBound_3 id true))
  · exact (mul_le_mul_of_nonneg_right h1 differentiableOnEqExp).trans
      ((polynomialInProof_67 F ![true, false, false, true] (by decide)).symm.trans_le
        (F.isEmptyOrNonemptyFinrankBoundLe topBound_3 id false))

end

theorem integralGt_2 {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {X : V → Type} [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    applyTensorMaps A (tensorPower l (sumMemSubmodule T)) =
      ∑ ω : Fin l → ι, applyTensorMaps (fun v x y => A v x fun k => ⟨ω k, y k⟩) (integralInProof fun k => T (ω k)) := by
  have hAevalEqPow : tensorPower l (sumMemSubmodule T) =
      ∑ ω : Fin l → ι, integralInProof (X := fun _ v => Σ i, W i v) fun k => sigmaInProof_3 T (ω k) := by
    funext z
    simp only [tensorPower, integralInProof, sumIdentity_60, Finset.sum_apply]
    exact Fintype.prod_sum _
  rw [hAevalEqPow, sumIdentity_29]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [sumIdentityGt A (fun v (y : ∀ k, W (ω k) v) k => (⟨ω k, y k⟩ : Σ i, W i v))
    (fun v y y' hy => funext fun k => by simpa using congrFun hy k) fun z hz v => ?_]
  · simp only [integralInProof, diteEqLeftGt]; rfl
  · rw [integralInProof, Finset.prod_ne_zero_iff] at hz
    choose y hy using fun k => rangeMembership_3 (hz k (Finset.mem_univ _)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  mvPolynomialLeCard 0 1 2 3 (fun v => (z v).1) * mvPolynomialLeCard 0 3 1 2 fun v => (z v).2

theorem sumProdTypeProdUnivFour [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : Fin 4 → X → A × B → SignType) (x : Fin 4 → X) :
    cardInProof_7 (X := fun _ => X) T ring x = signType_2 (fun v x i k => T v x (i, k)) x := by
  rw [cardInProof_7, sumIdentity_57 _ _ x
    (fun p : A × A × B × B => ![(p.1, p.2.2.1), (p.1, p.2.2.2), (p.2.1, p.2.2.2), (p.2.1, p.2.2.1)])
    (fun p p' h => ?_) fun y _ hy => ?_]
  · simp [ring, mvPolynomialLeCard, signType_2, Fintype.sum_prod_type, Fin.prod_univ_four, mul_assoc]
  · simp_all [funext_iff, Fin.forall_fin_succ, Prod.ext_iff]
  · exact ⟨((y 0).1, (y 2).1, (y 0).2, (y 1).2), by
      simp_all [ring, mvPolynomialLeCard, funext_iff, Fin.forall_fin_succ, Prod.ext_iff]⟩

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
private theorem ioiBound_2 {K : Type} [Fintype K] (a b c d : Fin 4) (z : Fin 4 → K → Q) :
    ∏ k, mvPolynomialLeCard a b c d (fun v => z v k) = mvPolynomialLeCard (Q := K → Q) a b c d z := by
  simp [mvPolynomialLeCard, Finset.prod_ite_zero, funext_iff, forall_and]

omit [Fintype Q] in
theorem integralInProof_21 (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    integralInProof (X := fun _ _ => Q) (fun k => topBound_3 (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  rw [integralInProof, ← Fintype.prod_subtype_mul_prod_subtype (fun k => ω k = true)]
  simp only [ring, Equiv.piEquivPiSubtypeProd_apply, ← ioiBound_2]
  congr 1 <;> refine Finset.prod_congr rfl fun k _ => ?_
  · simp only [k.2, topBound_3]
  · simp only [Bool.eq_false_iff.2 k.2, topBound_3]

theorem existsIntegralTopBound (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, SignTypeCondition_2 (L * l) f ∧ ∀ x,
      cardInProof_7 (X := fun _ => X) T (integralInProof (X := fun _ _ => Q) fun k => topBound_3 (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ : Fin l => Q)
  refine ⟨signType_2 fun v x i k => T v x (e.symm (i, k)),
    embeddingNonemptyOfCardLe_3 _ (p := L * Fintype.card {k // ω k = true})
      (q := L * Fintype.card {k // ¬ω k = true}) ?_ (by simp [hQ, ← pow_mul])
      (by simp [hQ, ← pow_mul]), fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Fintype.card_fin,
      Nat.add_sub_cancel' (by simpa using Fintype.card_subtype_le fun k => ω k = true)]
  · rw [← sumProdTypeProdUnivFour (fun v x w => T v x (e.symm w)) x]
    simp only [cardInProof_7, applyTensorMaps]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun y => ?_
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply, integralInProof_21] <;> rfl

theorem topBoundAcc (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : SignTypeCardCondition θ acc J (tensorPower l (mvPolynomialLeCard (Q := Q) 0 2 1 3)) (tensorPower l (sumMemSubmodule (topBound_3 (Q := Q))))) :
    CardAccCondition_2 (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨A, hh, Z, hA⟩ := h
  choose f hf hfx using fun p : Fin J × (Fin l → Bool) =>
    existsIntegralTopBound (X := Fin l → Q) hQ p.2 fun v x y => A p.1 v x fun k => ⟨p.2 k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, f, fun p => hh p.1, Z, by simp, hf, fun x => ?_⟩
  have hS : ((tensorPower l (mvPolynomialLeCard (Q := Q) 0 2 1 3) x : ℚ) : ℝ) = (mvPolynomialGtBit x : ℝ) := by
    rw [tensorPower, ioiBound_2]
    simp only [mvPolynomialLeCard, mvPolynomialGtBit]; split_ifs <;> simp_all
  have hT : ∀ j, cardInProof_7 (A j) (tensorPower l (sumMemSubmodule (topBound_3 (Q := Q)))) x = ∑ ω, (f (j, ω) x : ℚ) :=
    fun j => by
    rw [cardInProof_7, integralGt_2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ω _ => hfx (j, ω) x
  simpa [hS, hT, Fintype.sum_prod_type, Finset.sum_div] using hA x

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.ProdUnivFourSignTypeTheory
