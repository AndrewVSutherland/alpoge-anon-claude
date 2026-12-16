module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.Congr2
public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.LogBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.OrdOrientedTheory
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section posNode_2
variable {P : Type}

def posNode_2 (F : TensorValuation P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  F.val (labelledTensor T y) - isAlgClosedIsLocalRing F ℓ G T y

variable {F : TensorValuation P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (hG0Impl : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG hG0Impl

theorem posNodeIdentity (h : ProtectedCondition S T) (hT : T ≠ 0) : posNode_2 F ℓ G S y = posNode_2 F ℓ G T y := by
  have hS := sNeZero h hT
  rw [posNode_2, posNode_2, le_antisymm (F.mono _ _ y h.1.finrankBound hS) (F.mono _ _ y h.2.finrankBound hT),
    le_antisymm (impMonoSubset hℓ hG hG0Impl h.1 hS) (impMonoSubset hℓ hG hG0Impl h.2 hT)]

theorem posNodeBound_2 (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    posNode_2 F ℓ G S y ≤ posNode_2 F ℓ G (tensorKroneckerProduct S T) y := by
  rw [posNode_2, posNode_2, F.mul S T y hS hT]
  linarith [addBound_206 hℓ hG hG0Impl hS hT, mBound_2 hℓ hG hG0Impl hint hT]

theorem posNodeBound {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → SInfData V} {w : SInfData V}
    (hw : ProtectedCondition w.evalEqSum (integralInProof fun i => (z i).evalEqSum)) (hS : S ≠ 0) (i : ι) :
    posNode_2 F ℓ G (tensorKroneckerProduct S (z i).evalEqSum) y ≤ posNode_2 F ℓ G (tensorKroneckerProduct S w.evalEqSum) y := by
  have e : ProtectedCondition (integralInProof fun j => (z j).evalEqSum)
      (tensorKroneckerProduct (z i).evalEqSum (integralInProof fun j : {j // j ≠ i} => (z j).evalEqSum)) :=
    ProtectedCondition.of_isomorphic (fun _ => Equiv.piSplitAt i _) fun x =>
      Fintype.prod_eq_mul_prod_subtype_ne (fun j => (z j).evalEqSum fun v => x v j) i
  have hi := valueNeZero_9 hS (z i).valueNeZero_31
  have hR := integralNeZero fun j : {j // j ≠ i} => (z j).valueNeZero_31
  have E := protectedCondition (protectedCondition_2 ⟨MaxCondition.reflImpl S, MaxCondition.reflImpl S⟩ (protectedCondition hw e))
    (protectedCondition_3 (ofIsomorphicEquiv_4 S (z i).evalEqSum _))
  rw [posNodeIdentity hℓ hG hG0Impl E (valueNeZero_9 hi hR)]
  exact posNodeBound_2 hℓ hG hG0Impl hi hR (Integral.integralInProof fun _ => SInfData.valuationLeMul _)

end posNode_2

theorem polynomialIdentity_36 (F G : Flat) (z : SInfData V) (y : V → EuclideanPlane) :
    F.val (labelledTensor z.evalEqSum y) = G.val (labelledTensor z.evalEqSum y) := by
  rw [SInfData.evalEqSum, F.integralInProof _ (fun _ => neIffArbitrary _), G.integralInProof _ (fun _ => neIffArbitrary _)]
  refine sum_congr rfl fun i _ => ?_
  rw [F.logCard_2, G.logCard_2]
  congr 1
  rcases isEmpty_or_nonempty {v // v ∈ z.S i} with h | h
  · simp only [TensorValuation.g, F.const _ _ fun u => isEmptyElim u, G.const _ _ fun u => isEmptyElim u]
  · rw [F.vleftIdentity, G.vleftIdentity]

private theorem aLeB_24 {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) :
    a ≤ b := by
  by_contra! hab
  obtain ⟨n, hn, hn'⟩ := (h.and (eventually_gt_atTop ⌈c / (a - b)⌉₊)).exists
  have h1 := (div_lt_iff₀ (sub_pos.2 hab)).1 (Nat.lt_of_ceil_lt hn')
  nlinarith

private theorem aLeB_11 {D L c : ℝ}
    (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c :=
  le_of_tendsto
    (((by fun_prop : Continuous fun κ : ℝ => (1 - κ) * (D - κ * L)).tendsto' 0 D
      (by simp)).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsGT one_pos] with κ hκ using h κ hκ)

private theorem logPos_3 {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have hR := Nat.ceil_pos.2 (Real.exp_pos x)
  have hR' : (0 : ℝ) < _ := Nat.cast_pos.2 hR
  refine ⟨_, hR, (Real.le_log_iff_exp_le hR').2 (Nat.le_ceil _), (Real.log_le_iff_le_exp hR').2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Nat.ceil_lt_add_one (Real.exp_pos x).le, Real.one_le_exp hx]

section oriented
variable {EvalElimCondition Wo : V → Type} [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)]
  {O : (∀ v, EvalElimCondition v × Wo v) → ℚ} {y : V → EuclideanPlane} {ord : V → ℕ} {specCommRingCat_9 h j c G : ℝ}

private theorem ordInProof_8 (n : ℕ) : ProtectedCondition (ordInProof n O) (tensorPower n O) :=
  ProtectedCondition.of_isomorphic (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun _ => rfl

private theorem polynomialIdentity_58 (h0 : O ≠ 0) (F : TensorValuation EuclideanPlane) (n : ℕ) :
    F.val (labelledTensor (ordInProof n O) y) = n * F.val (labelledTensor O y) := by
  have hp := valueNeZero_8 h0 n
  rw [← F.pow]
  exact le_antisymm (F.mono _ _ y (ordInProof_8 n).1.finrankBound (sNeZero (ordInProof_8 n) hp))
    (F.mono _ _ y (ordInProof_8 n).2.finrankBound hp)

private theorem ordPolynomial {F : TensorValuation EuclideanPlane} (h0 : O ≠ 0) (hValueNonneg_4 : 0 < specCommRingCat_9)
    (intermediateFieldAdjoin_53 : SecNilIsNilpotentSecData O y (F.val (labelledTensor O y) - specCommRingCat_9) c) {n : ℕ} (hn : 1 ≤ n) :
    SecNilIsNilpotentSecData (ordInProof n O) y (F.val (labelledTensor (ordInProof n O) y) - specCommRingCat_9) (n * c) := by
  intro G' hG'
  rw [polynomialIdentity_58 h0, polynomialIdentity_58 h0] at hG'
  have h2 : F.val (labelledTensor O y) - specCommRingCat_9 ≤ G'.val (labelledTensor O y) := by
    nlinarith [(Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)]
  exact injectiveSurjective (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
    (PolynomialVleftCondition.finrankEqSubmodule h0 (intermediateFieldAdjoin_53 G' h2) n)

variable (C : LiouvilleFlatCertificate) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : OrdUpdateCondition O ord h)
  (hValueNonneg_4 : 0 < specCommRingCat_9) (hj : 0 ≤ j) (intermediateFieldAdjoin_53 : SecNilIsNilpotentSecData O y (C.F.val (labelledTensor O y) - specCommRingCat_9) (logCard_7 Wo - j))
  (hG : Flat.Vleft y ≤ G) (hG0Impl : 0 < G) {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh hValueNonneg_4 hj intermediateFieldAdjoin_53 hG hG0Impl hS

private theorem logBound_446 {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hη : Flat.Vleft y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, n * ((1 - κ) * ((∑ ℓ ∈ S, Real.log ℓ * posNode_2 C.F.toTensorValuation ℓ G O y) -
      κ * ∑ ℓ ∈ S, Real.log ℓ)) ≤
      n * (h + j) + (Real.log 2 + (1 - κ) * η * ∑ ℓ ∈ S, Real.log ℓ) := by
  filter_upwards [(eventually_all_finset S).2 fun ℓ hℓ => polynomialBound_2 (F := C.F.toTensorValuation)
    (hS ℓ hℓ) ((C.F.vleftIdentity y).le.trans hG) hG0Impl hO h0 hκ.1, eventually_ge_atTop 1]
    with n hn hn1
  choose! b U hU using fun ℓ hℓ => hn ℓ hℓ η
  have toFunFinsupp : ∀ ℓ, ProtectedCondition (fun x : ∀ v, (Fin n → EvalElimCondition v) × (Fin n → Wo v) =>
      U ℓ fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) (U ℓ) := fun ℓ =>
    ProtectedCondition.of_isomorphic (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun _ => rfl
  obtain ⟨R, hR, hR1, hR2Impl⟩ := logPos_3 (mul_nonneg n.cast_nonneg hj)
  have hc : ∑ v, Real.log (Fintype.card (Fin n → Wo v)) = n * logCard_7 Wo := by
    simp [logCard_7, Fintype.card_fun, Real.log_pow, Finset.mul_sum]
  have key := logBound_135 C (T := ordInProof n O) (fun x => hO.finrankEqSubmodule n _)
    (sNeZero (ordInProof_8 n) (valueNeZero_8 h0 n)) y (hh.ordInProof n) hValueNonneg_4 (ordPolynomial h0 hValueNonneg_4 intermediateFieldAdjoin_53 hn1) hR
    (by rw [hc]; linarith) S hS
    (fun ℓ x => U ℓ fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) b
    (fun ℓ hℓ => ⟨fun x => (hU ℓ hℓ).1 _, fun x => (hU ℓ hℓ).2.1 _, fun hNeInProof =>
      (C.F.mono _ _ y (toFunFinsupp ℓ).1.finrankBound hNeInProof).trans
        (((hU ℓ hℓ).2.2.2 ((toFunFinsupp ℓ).1.finrankBound.lamNeZero hNeInProof)).trans_eq (by rw [polynomialIdentity_58 h0]))⟩) hκ hη
  have hsum : n * (∑ ℓ ∈ S, Real.log ℓ * posNode_2 C.F.toTensorValuation ℓ G O y) -
      n * κ * (∑ ℓ ∈ S, Real.log ℓ) - η * ∑ ℓ ∈ S, Real.log ℓ ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun ℓ hℓ => by
      rw [posNode_2]
      nlinarith [mul_le_mul_of_nonneg_left (hU ℓ hℓ).2.2.1 (Real.log_natCast_nonneg ℓ)]
  nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hκ.2.le)]

private theorem logLeAdd_42 : ∑ ℓ ∈ S, Real.log ℓ * posNode_2 C.F.toTensorValuation ℓ G O y ≤ h + j :=
  aLeB_11 (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => aLeB_24 <|
    logBound_446 C hO h0 hh hValueNonneg_4 hj intermediateFieldAdjoin_53 hG hG0Impl hS hκ (η := (Flat.Vleft y * Real.log 4 + 1) / κ)
      (by rw [mul_div_cancel₀ _ hκ.1.ne']; linarith)

end oriented

theorem OrdLogCardCondition.logLeAdd_8 (C : LiouvilleFlatCertificate) [Nonempty V] {T : (∀ v, X v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) {y : V → EuclideanPlane} {ord : V → ℕ} {specCommRingCat_9 h j G : ℝ} (hValueNonneg_4 : 0 < specCommRingCat_9)
    (hj : 0 ≤ j) (hG : Flat.Vleft y ≤ G) (hG0Impl : 0 < G)
    (aMemB : OrdLogCardCondition T y ord h j {F | C.F.val (labelledTensor T y) - specCommRingCat_9 ≤ F.val (labelledTensor T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * posNode_2 C.F.toTensorValuation ℓ G T y ≤ h + j := by
  obtain ⟨EvalElimCondition, Wo, _, _, O, hOT, hh, intermediateFieldAdjoin_53⟩ := aMemB
  have hSqrtEqMulNonneg_3 := sNeZero hOT h0
  have hvalImpl : ∀ F' : Flat, F'.val (labelledTensor O y) = F'.val (labelledTensor T y) := fun F' =>
    le_antisymm (F'.mono _ _ y hOT.1.finrankBound hSqrtEqMulNonneg_3) (F'.mono _ _ y hOT.2.finrankBound h0)
  rw [← sum_congr rfl fun (ℓ : ℕ) hℓ => congrArg (Real.log ℓ * ·)
    (posNodeIdentity (hS ℓ hℓ) ((C.F.vleftIdentity y).le.trans hG) hG0Impl hOT h0)]
  exact logLeAdd_42 C (hOT.1.valuationLeMul hT) hSqrtEqMulNonneg_3 hh hValueNonneg_4 hj
    (fun G' hG' => intermediateFieldAdjoin_53 G' (by simpa only [hvalImpl, Set.mem_setOf_eq] using hG')) hG hG0Impl hS

end ArithmeticProofFramework.FlatRealization.OrdOrientedTheory
