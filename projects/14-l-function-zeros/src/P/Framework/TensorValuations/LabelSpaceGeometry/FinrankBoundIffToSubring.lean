module

public import P.Framework.TensorValuations.LabelSpaceGeometry.CardBound

@[expose] public section

open Finset

namespace ArithmeticProofFramework

open AccSumPowTheory

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {O : MemConstMaxMaxData}

omit [∀ v, Fintype (X v)] in
theorem MemExpCondition.aEqZero {S : (∀ v, X v) → ℚ} (h : MemExpCondition O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hS
  obtain ⟨n₀, -, hn⟩ := h 1 one_pos
  obtain ⟨J, -, A, e, Z, hZImpl⟩ := hn 1 le_rfl (⌈n₀ 1⌉₊ + 1)
    (by push_cast; linarith [Nat.le_ceil (n₀ 1)]) (1 / (2 * (S x : ℝ) ^ (⌈n₀ 1⌉₊ + 1)))
  have key := hZImpl fun v _ => x v
  simp [cardInProof_7, applyTensorMaps, tensorPower] at key
  rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hx))] at key
  have h1 : Real.exp (-1 + -⌈n₀ 1⌉₊) < 2⁻¹ :=
    (Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) ⌈n₀ 1⌉₊])).trans_lt
      (Real.exp_neg_one_lt_d9.trans (by norm_num))
  obtain ⟨h2, h3⟩ := abs_sub_lt_iff.1 (key.trans_lt h1)
  have : (0 : ℝ) < Z (fun v _ => x v) := by linarith
  have : (Z (fun v _ => x v) : ℝ) < 1 := by linarith
  norm_cast at *
  omega

namespace OrderDual

variable [Nonempty V]

theorem expGt_20 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : MemExpCondition O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.ChainLiftValidData fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      CardAccCondition θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (tensorPower k S)
        (tensorPower k T) := by
  obtain ⟨r, hr, hA⟩ := h.approx
  refine ⟨r + expLeY T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c / η := by positivity
  have hl := valueNonneg_35 T
  refine (MemConstMaxMaxData.ChainLiftValidData.evalIff (hA η hη) (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1 + c / η)
    hL)).mono fun C hC n ⟨_, hn⟩ k hk θ => ?_
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hk0Impl := Nat.cast_nonneg (α := ℝ) k
  by_cases hknImpl : (n : ℝ) ≤ (1 + c / η) * k
  · refine (hn k (by nlinarith) θ).mono (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 (by nlinarith))
      (Real.exp_le_exp.2 (by nlinarith))
    nlinarith [mul_le_mul_of_nonneg_left hknImpl (by positivity : 0 ≤ L * C)]
  · refine (cardInProof_56 (tensorPower k S) hT h0 k θ).mono (Real.exp_pos _).le ?_
      ((powLeExp_2 hl k).trans (Real.exp_le_exp.2 (by nlinarith)))
    rw [cardIdentity_26, Nat.cast_pow]
    have e : c * k = η * (c / η * k) := by field_simp
    exact (powLeExp_2 (Nat.cast_nonneg _) k).trans (Real.exp_le_exp.2 (by nlinarith))

theorem OrderDualCondition.existsIntegralCondition {S T R : (∀ v, X v) → ℚ} (hA : OrderDualCondition T R) (hT : Integral T) (h0 : T ≠ 0)
    (hR : Integral R) (hTR : Integral (T + R)) (h : MemExpCondition O S T) : MemExpCondition O (S + R) (T + R) := by
  obtain ⟨r, hr⟩ := expGt_20 hT h0 h
  refine MemExpCondition.depGtConstLe hTR (r + expLeY R) fun η hη => ?_
  have hl := valueNonneg_35 R
  refine (((hr (η / 2) (by positivity) (2 + expLeY R) (by linarith)).depGt
    (O.constLe (2 * 2 / (η / 2) ^ 2))).depGt (O.constLe 1)).mono
    fun C hC n ⟨⟨hF, hn⟩, hn1⟩ θ => ?_
  have hb := CardAccCondition.accCard (θ := θ) (S := tensorPower n (S + R)) (κ := Fin (n + 1)) (acc := 0) (W := 0)
    (fun x => by rw [addEqCardBound, Rat.cast_sum, mul_sum]; simp)
    fun k => hA.accExp hR (Nat.lt_succ_iff.1 k.2) (hF k (Nat.lt_succ_iff.1 k.2) θ)
  have hn0Impl := Nat.cast_nonneg (α := ℝ) n
  refine hb.mono ?_ ?_ (le_of_eq (by rw [← Real.exp_add]; ring_nf))
  · rw [Fintype.card_fin, zero_add, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right (by simpa using Real.add_one_le_exp n)
      (Real.exp_pos _).le).trans ?_
    have := mul_nonneg (sub_nonneg.2 hC) hn0Impl
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hl this])
  · rw [Fintype.card_fin]
    have h2 := mulLeExp (by positivity : 0 < η / 2) hn
    calc ((n + 1 : ℕ) : ℝ) * Real.exp (η / 2 * n)
        ≤ Real.exp (η / 2 * n) * Real.exp (η / 2 * n) := by
          push_cast; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (η * n) := by rw [← Real.exp_add]; ring_nf

theorem integralMembership {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := by
  choose f hf using h
  exact fun x => ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem integralPiecewise {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι)
    (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (idealMvPowerSeries_4 : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (addMembership : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, MemExpCondition O (S i) (T i)) :
    MemExpCondition O (∑ i, S i) (∑ i, T i) := by
  have hP : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    by_cases hi : i ∈ s <;> simp [hi, hS, (hT i).1]
  suffices ∀ s : Finset ι, MemExpCondition O (∑ i, S i) (∑ i, s.piecewise T S i) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using MemExpCondition.zXCondition_2 (integralMembership _ hS) (IsRationalTensorRestriction.reflImpl _)
  | insert j s hj ih =>
    have hE := integralMembership univ (hP (insert j s))
    refine ih.trans hE ?_
    have e : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i =
        ∑ i ∈ univ.erase j, s.piecewise T S i :=
      sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), e,
      piecewise_insert_self, piecewise_eq_of_notMem _ _ _ hj]
    rw [← add_sum_erase _ _ (mem_univ j), e, piecewise_insert_self] at hE
    have hR := integralMembership (univ.erase j) (hP s)
    refine OrderDualCondition.existsIntegralCondition ⟨fun v a => μ v a = some j, addMembership j, fun x hx v => ?_⟩ (hT j).1 (hT j).2 hR hE
      (h j)
    rw [Finset.sum_apply] at hx
    obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
    by_cases his : i ∈ s
    · rw [piecewise_eq_of_mem _ _ _ his] at hx
      simpa [addMembership i x hx v] using ne_of_mem_erase hi
    · rw [piecewise_eq_of_notMem _ _ _ his] at hx
      simp [idealMvPowerSeries_4 i x hx v]

def finrankBoundIffToSubring {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ)
    (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v}
  {S : (∀ v, X v) → ℚ}

private theorem integralInProof_36 (h : Integral S) : Integral (finrankBoundIffToSubring o g S) := fun z => by
  unfold finrankBoundIffToSubring
  split_ifs
  exacts [h _, ⟨0, by simp⟩]

theorem applyIteCast_2 : MaxCondition (finrankBoundIffToSubring o g S) S :=
  MaxCondition.intermediateFieldGt (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp only [finrankBoundIffToSubring, apply_ite Int.cast, Int.cast_one, Int.cast_zero, Fintype.prod_boole]
    split_ifs <;> simp

theorem oIdentity_2 {z : ∀ v, Option ι × A v} (h : finrankBoundIffToSubring o g S z ≠ 0) (v : V) : (z v).1 = o := by
  by_contra hvImpl
  exact h (if_neg fun h' => hvImpl (h' v))

theorem iteEqLeftGt (a : ∀ v, A v) : finrankBoundIffToSubring o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  if_pos fun _ => rfl
end

theorem integralIsEmptyOrNonempty {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, MemExpCondition O (S i) (T i)) : MemExpCondition O (∑ i, S i) (sumMemSubmodule T) := by
  have hD := Integral.sumMemSubmodule fun i => (hT i).1
  by_cases hX : IsEmpty (∀ v, X v)
  · rw [show ∑ i, S i = 0 from funext fun x => isEmptyElim x]
    exact MemExpCondition.zXCondition_2 hD (longMap _).finrankBound
  obtain ⟨x₀⟩ := not_isEmpty_iff.1 hX
  choose y hy using fun i => Function.ne_iff.1 (hT i).2
  let w₀ : ∀ v i, W i v := fun v i => y i v
  have key := integralPiecewise (fun v (z : Option ι × X v × ∀ i, W i v) => z.1)
    (S := fun i => finrankBoundIffToSubring none (fun v a => a.1) (S i))
    (T := fun i => finrankBoundIffToSubring (some i) (fun v a => a.2 i) (T i))
    (fun i => integralInProof_36 (hS i))
    (fun i => ⟨integralInProof_36 (hT i).1,
      Function.ne_iff.2 ⟨fun v => (some i, x₀ v, w₀ v), by rw [iteEqLeftGt]; exact hy i⟩⟩)
    (fun i x hx v => oIdentity_2 hx v) (fun i x hx v => oIdentity_2 hx v) fun i =>
      MemExpCondition.inlLeRfl_2 (integralInProof_36 (hT i).1) applyIteCast_2.finrankBound
        ((h i).zXCondition_5 (integralInProof_36 (hT i).1)
        (IsRationalTensorRestriction.sub' (fun v b => (some i, x₀ v, Function.update (w₀ v) i b)) fun z => by
          simp [finrankBoundIffToSubring]))
  exact MemExpCondition.inlLeRfl_2 hD
    (IsRationalTensorRestriction.sub' (fun v x => (none, x, w₀ v)) fun x => by simp [Finset.sum_apply, finrankBoundIffToSubring])
    (key.zXCondition_5 hD (IsRationalTensorRestriction.orderDualInProof fun i => applyIteCast_2.finrankBound))

theorem comapIdentityHq {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, MemExpCondition O (S i) (T i)) :
    MemExpCondition O (∑ i, S i) (sumMemSubmodule T) := by
  obtain ⟨q, hq, hqS⟩ := cNeNatAbs (comapIdentity_2 (Classical.arbitrary V) S)
  have := (integralIsEmptyOrNonempty (fun i x => by
    obtain ⟨m, hm⟩ := hqS fun v => (x v, i)
    exact ⟨m, by simpa [comapIdentity_2] using hm⟩) hT fun i => (h i).stepCondition q).stepCondition (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ (by positivity)] at this

theorem existsIntegralCondition {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T)
    (h0 : T ≠ 0) (h : MemExpCondition O S (tensorKroneckerProduct (equalityTensor (A := Fin J) univ) T))
    (h' : MemExpCondition O S' (tensorKroneckerProduct (equalityTensor (A := Fin J') univ) T)) :
    MemExpCondition O (S + S') (tensorKroneckerProduct (equalityTensor (A := Fin (J + J')) univ) T) := by
  have hZImpl : ∀ {S : (∀ v, X v) → ℚ}, MemExpCondition O S (tensorKroneckerProduct (equalityTensor (A := Fin 0) univ) T) → S = 0 := fun h =>
    MemExpCondition.aEqZero (by rwa [show tensorKroneckerProduct (equalityTensor (A := Fin 0) univ) T = 0 from
      funext fun z =>    isEmptyElim (z (Classical.arbitrary V)).1] at h)
  rcases Nat.eq_zero_or_pos J with rfl | hJImpl
  · rwa [hZImpl h, zero_add S', Nat.zero_add]
  rcases Nat.eq_zero_or_pos J' with rfl | hJ'
  · rwa [hZImpl h', add_zero S, Nat.add_zero]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have hNeInProof : ∀ K, 0 < K → tensorKroneckerProduct (equalityTensor (A := Fin K) univ) T ≠ 0 := fun K hK =>
    Function.ne_iff.2 ⟨fun v => (⟨0, hK⟩, y v), by simpa [tensorKroneckerProduct, equalityTensor] using hy⟩
  have hs := comapIdentityHq (S := fun b => cond b S S')
    (T := fun b => tensorKroneckerProduct (equalityTensor (A := Fin (cond b J J')) univ) T)
    (fun b => ⟨(integralInProof_2 _).kroneckerMapEqTrace hT, hNeInProof _ (by cases b <;> assumption)⟩) fun b => by
      cases b <;> assumption
  rw [Fintype.sum_bool] at hs
  obtain ⟨R, hR, toExtInProof_20⟩ := sumIdentity_58 fun b => tensorKroneckerProduct (equalityTensor (A := Fin (cond b J J')) univ) T
  choose R' hR' hAddIdentity_176 using fun b => MaxCondition.existsSpanUniv (toExtInProof_20 b)
  haveI : Nonempty (Fin (J + J')) := ⟨⟨0, by omega⟩⟩
  have e : ∑ b, R b = ∑ p : (Σ b, Fin (cond b J J')), R' p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR' b
  refine hs.zXCondition_5 ((integralInProof_2 _).kroneckerMapEqTrace hT) ?_
  rw [hR, e]
  exact ((MaxCondition.mprInProof fun p : (Σ b, Fin (cond b J J')) => hAddIdentity_176 p.1 p.2).trans
    ((embeddingNonemptyOfCardLe univ (by simp [Fintype.card_sigma])).kroneckerMapEqTrace (MaxCondition.reflImpl T))).finrankBound

end OrderDual

end ArithmeticProofFramework
