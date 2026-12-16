module

public import P.Framework.TensorValuations.LabelledTensors.Approx

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open AccSumPowTheory

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

variable {O : MemConstMaxMaxData} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem MemExpCondition.zXCondition_2 (hT : Integral T) (h : IsRationalTensorRestriction S T) : MemExpCondition O S T := by
  obtain ⟨H, hH⟩ := h.existsCardPosCard
  have := hH.logBound_2
  refine MemExpCondition.depGtConstLe hT (H + expLeY S) fun η hη =>
    (MemConstMaxMaxData.constLe O 0).mono fun C _ n hn θ => ?_
  have := valueNonneg_35 S
  refine (((hH.finrankEqSubmodule n).mono ((powLeExp_2 (by linarith) n).trans
    (Real.exp_le_exp.2 (by nlinarith)))).accInProof_2 (fun x => ?_) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (mul_nonneg hη.le hn)) le_rfl
  exact (singleLeSumAbsNonnegLe _ x).trans ((expBound_37 n S).trans (Real.exp_le_exp.2 (by nlinarith)))

protected theorem MemExpCondition.trans (hU : Integral U) (h : MemExpCondition O S T) (h' : MemExpCondition O T U) : MemExpCondition O S U := by
  obtain ⟨r, -, h'⟩ := h'.approx
  set b := (Fintype.card (∀ v, Y v) : ℝ)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  refine MemExpCondition.depGtConstLe hU (b + r) fun η hη => ?_
  set K := 2 + η + b with hIntermediateFieldNonneg
  have hK : (1 : ℝ) ≤ K := by linarith
  refine ((MemConstMaxMaxData.ChainLiftValidData.mulGt_8 (h _ (half_pos hη)) hK).depGt
    (MemConstMaxMaxData.ChainLiftValidData.mulGt_8 (h' _ (half_pos hη)) hK)).mono fun C hC n ⟨⟨hKn, hA⟩, _, hB⟩ θ => ?_
  obtain ⟨J, hJImpl, A, e, W, hW⟩ := hA θ
  have hn : (1 : ℝ) ≤ n := by nlinarith
  have key := CardAccCondition.accCard (θ := θ) (S := tensorPower n S) (c := fun j => ((2 : ℝ) ^ e j)⁻¹)
    (S' := fun j => cardInProof_7 (A j) (tensorPower n T)) (W := W)
    (fun x => by simpa only [div_eq_inv_mul] using hW x) fun j =>
    (hB (2 ^ e j)⁻¹).cardInProof_7 (A j) (Real.one_le_exp (mul_nonneg hb n.cast_nonneg))
      (by rw [cardIdentity_26, Nat.cast_pow]; exact powLeExp_2 hb n) (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  refine key.mono ?_ ((mul_le_mul_of_nonneg_right hJImpl (Real.exp_pos _).le).trans_eq ?_)
    (by rw [← Real.exp_add, add_mul])
  · have p3Impl : (η + b) * n ≤ (η + b) * (C * n) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hC) (by linarith)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hJImpl (by positivity))).trans ?_
    simp only [← Real.exp_add, neg_mul]
    convert expBound_15 (a := K * C * n) (a' := K * C * n - η / 2 * n - b * n) (b := C * n)
      (by nlinarith) (by nlinarith) using 3
    ring
  · rw [← Real.exp_add]; congr 1; ring

theorem MemExpCondition.stepCondition (h : MemExpCondition O S T) (c : ℚ) : MemExpCondition O (c • S) T := by
  intro η hη
  obtain ⟨n₀, hn₀, h⟩ := h η hη
  refine ⟨n₀, hn₀, fun C hC n hn θ => ?_⟩
  obtain ⟨J, hJImpl, A, e, W, hW⟩ := h C hC n hn (θ * c ^ n)
  refine ⟨J, hJImpl, A, e, W, fun x => ?_⟩
  have hx : (tensorPower n (c • S) x : ℝ) = (c : ℝ) ^ n * tensorPower n S x := by
    simp [tensorPower, Finset.prod_mul_distrib]
  rw [hx, ← mul_assoc]
  exact hW x

theorem MemExpCondition.inlLeRfl_2 (hU : Integral U) (h : IsRationalTensorRestriction S T) (h' : MemExpCondition O T U) : MemExpCondition O S U := by
  obtain ⟨q, hq, hLogLePow_13⟩ := cNeNatAbs T
  have hT := IsRationalTensorRestriction.smul ((q : ℚ)⁻¹) ((q : ℚ) • T)
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.2 hq.ne')] at hT
  exact (MemExpCondition.zXCondition_2 hLogLePow_13 (h.trans hT)).trans hU (h'.stepCondition q)

theorem MemExpCondition.zXCondition_5 (hU : Integral U) (h : MemExpCondition O S T) (h' : IsRationalTensorRestriction T U) : MemExpCondition O S U := by
  exact h.trans hU (MemExpCondition.zXCondition_2 hU h')

protected theorem MemExpCondition.kroneckerMapEqTrace (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : MemExpCondition O S T) :
    MemExpCondition O (tensorKroneckerProduct S U) (tensorKroneckerProduct T U) := by
  intro η hη
  refine (MemConstMaxMaxData.ChainLiftValidData.mulGt_8 (h η hη) (le_add_of_nonneg_right (valueNonneg_35 U))).mono
    fun C hC n ⟨_, hA⟩ θ => ?_
  obtain ⟨J, hJImpl, hA⟩ := hA θ
  refine ⟨J, hJImpl, ((hA.kroneckerMapEqTrace (hU.finrankEqSubmodule n) fun z => (singleLeSumAbsNonnegLe _ z).trans (expBound_37 n U)).rename
    (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) (fun _ => Equiv.arrowProdEquivProdArrow _ _ _)
    (equivIdentity_10 n S U) (equivIdentity_10 n T U)).mono ?_⟩
  rw [← Real.exp_add]
  have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left n.cast_nonneg hC) (valueNonneg_35 U)
  exact Real.exp_le_exp.2 (by nlinarith)

protected theorem MemExpCondition.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : MemExpCondition O S T) :
    MemExpCondition O (push f S) (push f T) := by
  intro η hη
  refine MemConstMaxMaxData.ChainLiftValidData.mono (h η hη) fun C _ n hA θ => ?_
  obtain ⟨J, hJImpl, hA⟩ := hA θ
  exact ⟨J, hJImpl, (hA.push f).rename (fun _ => Equiv.piComm fun (_ : Fin n) v => X v)
    (fun _ => Equiv.piComm fun (_ : Fin n) v => Y v) (fun _ => rfl) fun _ => rfl⟩

protected theorem MemExpCondition.finrankEqSubmodule (h : MemExpCondition O S T) (k : ℕ) : MemExpCondition O (tensorPower k S) (tensorPower k T) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact MemExpCondition.zXCondition_2 (fun x => ⟨1, by simp [tensorPower]⟩) ⟨fun _ _ _ => 1, fun x => by simp [applyTensorMaps, tensorPower]⟩
  intro η hη
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine MemConstMaxMaxData.ChainLiftValidData.mono (MemConstMaxMaxData.ChainLiftValidData.evalIff (h (η / k) (div_pos hη (by linarith))) le_rfl)
    fun C hC n ⟨_, hA⟩ θ => ?_
  obtain ⟨J, hJImpl, hA⟩ := hA (n * k) (by push_cast; nlinarith) θ
  refine ⟨J, hJImpl.trans_eq (by rw [Nat.cast_mul]; congr 1; field_simp), (hA.rename
    (fun _ => detGtFromBlocks n k _) (fun _ => detGtFromBlocks n k _) (mulIdentity_342 n k S)
    (mulIdentity_342 n k T)).mono ?_⟩
  refine Real.exp_le_exp.2 ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hk1Impl (mul_nonneg (zero_le_one.trans hC) n.cast_nonneg)]

private theorem cardAcc_2 {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, CardAccCondition θ acc J H (tensorPower l (tensorPower m S)) T) (θ : ℝ) :
    CardAccCondition θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (tensorPower (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := addEqMul_11 l m r S
  refine (CardAccCondition.accCard (W := 0) (acc := 0)
    (c := fun k : ∀ v, Fin r → X v => θ * tensorPower r S k)
    (S' := fun k x => (∏ v, ((if k v = g₀ v (x v) then 1 else 0 : SignType) : ℚ)) *
      tensorPower l (tensorPower m S) fun v => g₁ v (x v))
    (fun x => by
      rw [hg x, Fintype.sum_eq_single (fun v => g₀ v (x v))]
      · simp [mul_assoc]
      · intro k hk
        have : ¬ ∀ v, k v = g₀ v (x v) := fun h => hk (funext h)
        simp [apply_ite (fun s : SignType => (s : ℚ)), Fintype.prod_boole, this])
    fun k => (h (θ * tensorPower r S k)).intermediateFieldGt (fun v y => if k v = g₀ v y then 1 else 0) g₁ fun _ => rfl).mono
    (by rw [cardIdentity_26, Nat.cast_pow, zero_add]) (by rw [cardIdentity_26, Nat.cast_pow]) le_rfl

theorem MemExpCondition.univValueNonneg (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      MemExpCondition O (tensorPower m S) (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) (tensorPower m T))) : MemExpCondition O S T := by
  have hl1Impl : 1 ≤ expLeY T := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
    obtain ⟨k, hk⟩ := hT y
    refine (singleLeSumAbsNonnegLe T y).trans' ?_
    rw [hk] at hy ⊢
    exact_mod_cast Int.one_le_abs (by rintro rfl; simp at hy)
  refine MemExpCondition.depGtConstLe hT (expLeY T) fun η hη => ?_
  have hProtected : 0 < η / 3 := by linarith
  obtain ⟨m, J₀, hm, hJ₀, hle⟩ := h _ hProtected
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set c := (Fintype.card (∀ v, X v) : ℝ)
  refine (((MemConstMaxMaxData.ChainLiftValidData.evalIff (hle _ hProtected) (by linarith : (1 : ℝ) ≤ 4 * m)).depGt
    (MemConstMaxMaxData.constLe O ((c + 1) ^ m))).depGt (MemConstMaxMaxData.constLe O ((c + 1) ^ m / (η / 3)))).mono
    fun C hC n ⟨⟨⟨hKn, hA⟩, hN1⟩, hN2⟩ θ => ?_
  obtain ⟨l, r, hn, hr⟩ : ∃ l r, l * m + r = n ∧ r < m :=
    ⟨_, _, Nat.div_add_mod' n m, Nat.mod_lt n hm⟩
  have hnn : (n : ℝ) = l * m + r := by rw [← hn]; push_cast; ring
  rw [hnn] at hKn hN1 hN2
  have hrR : (r : ℝ) + 1 ≤ m := by exact_mod_cast hr
  have hl : (1 : ℝ) ≤ l := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp at hKn; nlinarith
    · exact_mod_cast hl
  have hlm : (l : ℝ) * m + r ≤ 2 * l * m := by nlinarith
  have hLmNonneg : (0 : ℝ) ≤ l * m := by positivity
  have detEqFromCols : ∀ θ, CardAccCondition θ (Real.exp (-(4 * m * C) * l))
      (Real.exp (η / 3 * n) * Real.exp (η / 3 * n)) (Real.exp (expLeY T * n)) (tensorPower l (tensorPower m S))
      (tensorPower n T) := fun θ => by
    obtain ⟨J₁, hJ₁, hB⟩ := hA l (by rw [hnn]; nlinarith) θ
    have hB' := hB.rename (T' := tensorKroneckerProduct (tensorPower l (equalityTensor (A := Fin J₀) univ)) (tensorPower l (tensorPower m T)))
      (fun _ => id)
      (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
      fun y => by simp only [equivIdentity_10, Equiv.apply_symm_apply]
    rw [univMemUniv_2] at hB'
    have hH : 1 ≤ expLeY (tensorPower l (tensorPower m T)) := by
      rw [powIdentity_108, powIdentity_108]; exact one_le_pow₀ (one_le_pow₀ hl1Impl)
    refine ((hB'.univAcc hH le_rfl).right ((ofIsomorphicEquiv T l m).2.leMulOfOneLeRightZeroLeOne
      (MaxConditionCondition.existsEqAddOfLeNeIff hT h0 (singleLeSumAbsNonnegLe T) (Nat.le.intro hn)))).mono le_rfl ?_ ?_
    · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      refine mul_le_mul (hJ₁.trans (Real.exp_le_exp.2 (by
        rw [hnn]; exact mul_le_mul_of_nonneg_left (by nlinarith) hProtected.le)))
        ((pow_le_pow_left₀ J₀.cast_nonneg hJ₀ l).trans ?_) (by positivity) (by positivity)
      rw [← Real.exp_nat_mul, hnn]
      exact Real.exp_le_exp.2 (by nlinarith)
    · rw [powIdentity_108, powIdentity_108, ← pow_mul, ← pow_add, mul_comm m l, Nat.add_sub_of_le (Nat.le.intro hn)]
      exact powLeExp_2 (valueNonneg_35 T) n
  subst hn
  have hcrImpl : c ^ r ≤ (c + 1) ^ m :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) r).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr.le)
  have hN : (c + 1) ^ m ≤ η / 3 * ((l * m + r : ℕ) : ℝ) :=
    ((div_le_iff₀ hProtected).1 hN2).trans_eq (by rw [hnn]; ring)
  refine (cardAcc_2 detEqFromCols θ).mono ?_ ((mul_le_mul_of_nonneg_right (hcrImpl.trans
    (hN.trans (expBound_9 _))) (by positivity)).trans_eq ?_) le_rfl
  · refine (mul_le_mul_of_nonneg_right (hcrImpl.trans (hN1.trans (expBound_9 _)))
      (Real.exp_pos _).le).trans ?_
    have := mul_le_mul_of_nonneg_left hlm (by linarith : (0 : ℝ) ≤ 1 + C)
    rw [← Real.exp_add, hnn]
    exact Real.exp_le_exp.2 (by nlinarith [le_mul_of_one_le_left hLmNonneg hC])
  · rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem TensorValuation.distLeAdd.le {P : Type} {F : TensorValuation P} (hF : F.distLeAdd O) (hT : Integral T) (h0 : T ≠ 0)
    (h : MemExpCondition O S T) (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) :
    F.val (labelledTensor S y) ≤ F.val (labelledTensor T y) := by
  exact hF S T y hS hT hS0 h0 h

end ArithmeticProofFramework
