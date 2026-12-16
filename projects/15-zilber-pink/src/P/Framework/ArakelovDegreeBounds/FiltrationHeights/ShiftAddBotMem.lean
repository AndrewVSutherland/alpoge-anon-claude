module
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.EvalIdentityCastNeZeroCondition
open SubmoduleSystem SubmoduleSystem.Sub
variable (T : ClosedSubmoduleSystem) {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev subInProof (φ : ℝ) (ι : Type) [Fintype ι] : T.toSubmoduleSystem.Sub ι := T.scale φ (T.o.pow ι)

theorem shiftEqA (A : T.L ι) : T.shift 0 ι A = A :=
  (T.shift 0 ι).injective (by rw [← T.shift_add, add_zero])
theorem hSSIdentityMem : T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)
theorem shiftIdentity_13 (φ : ℝ) : subInProof T φ ι = (T.shift (-φ) ι ⟨_, T.pow_mem ι⟩).1 := T.scale_eq_shift_neg φ ⟨_, T.pow_mem ι⟩
theorem addIdentity_516 (ϑ φ : ℝ) : T.scale ϑ (subInProof T φ ι) = subInProof T (ϑ + φ) ι := (ClosedSubmoduleSystem.singleEqMul ϑ φ (hSSIdentityMem T)).symm
theorem shiftMonotoneLe {φ φ' : ℝ} (h : φ ≤ φ') : subInProof T φ' ι ≤ subInProof T φ ι := ClosedSubmoduleSystem.subAddCancelSubNonnegLe h (hSSIdentityMem T)
theorem relEqENNReal_22 {φ : ℝ} (h : 0 ≤ φ) : T.rel (T.o.pow ι) (subInProof T φ ι) = ENNReal.ofReal (φ * Fintype.card ι) := by
  have ho := hSSIdentityMem T (ι := ι)
  rw [← ClosedSubmoduleSystem.relEqENNReal (-φ) ho (T.scale_mem_C φ _ ho), ← ClosedSubmoduleSystem.singleEqMul _ _ ho, neg_add_cancel,
    ClosedSubmoduleSystem.sIdentity ho, T.scale_eq_shift_neg (-φ) ⟨_, T.pow_mem ι⟩, neg_neg]
  exact (T.pow_le_shift_and_rel_eq φ ι h).2

variable {T}
private theorem relIdentity_113 (X Y W : T.toSubmoduleSystem.Sub ι) : T.rel (X ⊔ W) (Y ⊔ W) = T.rel X (Y ⊔ W) := by
  rw [← T.relIdentity (X ⊔ W), ← T.relIdentity X, sup_assoc, sup_eq_right.2 (le_sup_right : W ≤ Y ⊔ W)]
theorem relIdentity_25 {X Y : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel X Y = ⨆ φ : ℝ, T.rel (X ⊔ subInProof T φ ι) (Y ⊔ subInProof T φ ι) := by
  have mono : Monotone fun φ : ℝ => T.rel (X ⊔ subInProof T φ ι) (Y ⊔ subInProof T φ ι) := fun a b hab => by
    simp only [relIdentity_113]
    exact T.relBound X (sup_le_sup_left (shiftMonotoneLe T hab) Y)
  exact tendsto_nhds_unique (ClosedSubmoduleSystem.tendstoGtRel_2 hX hY) (tendsto_atTop_iSup mono)
theorem sBound {X Y : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, 0 ≤ φ → X ≤ Y ⊔ subInProof T φ ι) : X ≤ Y :=
  ClosedSubmoduleSystem.sBound hX hY fun n => h n n.cast_nonneg
theorem sIdentity_16 {X Y : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι)
    (h : ∀ φ : ℝ, X ⊔ subInProof T φ ι = Y ⊔ subInProof T φ ι) : X = Y :=
  le_antisymm (sBound hX hY fun φ _ => le_sup_left.trans (h φ).le)
    (sBound hY hX fun φ _ => le_sup_left.trans (h φ).ge)
theorem shiftIdentity_16 (ϑ φ : ℝ) {X : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) :
    T.scale ϑ X ⊔ subInProof T φ ι = (T.shift (-ϑ) ι ⟨_, T.sup_scale_mem_L (φ - ϑ) X hX⟩).1 :=
  (T.scale_sup_scale ϑ φ X hX).trans (T.scale_eq_shift_neg ϑ ⟨_, T.sup_scale_mem_L (φ - ϑ) X hX⟩)
theorem relEqENNReal (ϑ : ℝ) {X Y : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.rel (T.scale ϑ X) (T.scale ϑ Y) = T.rel X Y := ClosedSubmoduleSystem.relEqENNReal ϑ hX hY
theorem iffStrictSub (ϑ : ℝ) {X Y : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) (hY : Y ∈ T.C ι) :
    T.scale ϑ X ≤ T.scale ϑ Y ↔ X ≤ Y := ClosedSubmoduleSystem.monotoneInProof ϑ hX hY
theorem subEqBot_4 (ϑ : ℝ) : T.scale ϑ (⊥ : T.toSubmoduleSystem.Sub ι) = ⊥ := ClosedSubmoduleSystem.subEqBot_4 ϑ
theorem equivIdentity_7 (ϑ sumSubtypeAddSumSubtype : ℝ) {X : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) : T.scale ϑ (T.scale sumSubtypeAddSumSubtype X) = T.scale (ϑ + sumSubtypeAddSumSubtype) X :=
  (ClosedSubmoduleSystem.singleEqMul ϑ sumSubtypeAddSumSubtype hX).symm
theorem shiftIdentitySupEqRightLe_2 (t : Matrix κ ι ℤ) (φ : ℝ) : (subInProof T φ ι).map t ≤ subInProof T φ κ := by
  rw [← ClosedSubmoduleSystem.mapMatrixEqUnits φ t (hSSIdentityMem T)]
  exact (ClosedSubmoduleSystem.monotoneInProof φ (T.map_mem_C t _ (hSSIdentityMem T)) (hSSIdentityMem T)).2 (arithmeticActionSumMemLe t _)
theorem mapMatrixEqUnits (ϑ : ℝ) (t : Matrix κ ι ℤ) {X : T.toSubmoduleSystem.Sub ι} (hX : X ∈ T.C ι) :
    T.scale ϑ (X.map t) = (T.scale ϑ X).map t := ClosedSubmoduleSystem.mapMatrixEqUnits ϑ t hX

theorem relDistinct_4 {X : T.toSubmoduleSystem.Sub ι} (hX : T.IsPure X) {φ : ℝ} (h : 0 ≤ φ) : T.rel X (subInProof T φ ι) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.relBound_3 hX.2.1 _).trans_eq (relEqENNReal_22 T h))
theorem relIdentity_77 {X : T.toSubmoduleSystem.Sub ι} (hX : T.IsPure X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.scale φ X) = T.rel X (subInProof T φ ι) := by
  rw [← hX.2.2 φ h, T.rel_inf]
theorem xBound_10 {X : T.toSubmoduleSystem.Sub ι} (hX : T.IsPure X) {φ : ℝ} (h : 0 ≤ φ) : T.scale φ X ≤ X :=
  T.scale_le φ h X hX.1
theorem mulIdentity_637 {l : ℝ → ℝ} (haddImpl : ∀ a b, 0 ≤ a → 0 ≤ b → l (a + b) = l a + l b)
    (hpos : ∀ a, 0 ≤ a → 0 ≤ l a) {a : ℝ} (ha : 0 ≤ a) : l a = a * l 1 := by
  have h0 : l 0 = 0 := by
    have e := haddImpl 0 0 le_rfl le_rfl
    rw [add_zero] at e
    linarith
  have mono : ∀ x y, 0 ≤ x → x ≤ y → l x ≤ l y := fun x y hx hxy => by
    have e := haddImpl x (y - x) hx (sub_nonneg.2 hxy)
    rw [add_sub_cancel] at e
    linarith [hpos (y - x) (sub_nonneg.2 hxy)]
  have nsmul : ∀ (n : ℕ) x, 0 ≤ x → l (n * x) = n * l x := fun n x hx => by
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, haddImpl _ _ (by positivity) hx, ih]; ring
  have c0 := hpos 1 zero_le_one
  have err : ∀ n : ℕ, 0 < n → |l a - a * l 1| * n ≤ l 1 := fun n hn => by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h1 : ((⌊(n : ℝ) * a⌋₊ : ℕ) : ℝ) ≤ n * a := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) * a < (⌊(n : ℝ) * a⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
    have e1 := mono _ _ (Nat.cast_nonneg _) h1
    have e2 := mono _ _ (by positivity) h2.le
    have f1 := nsmul ⌊(n : ℝ) * a⌋₊ 1 zero_le_one
    have f2 := nsmul (⌊(n : ℝ) * a⌋₊ + 1) 1 zero_le_one
    push_cast at f2
    rw [mul_one] at f1 f2
    rw [nsmul n a ha, f1] at e1
    rw [nsmul n a ha, f2] at e2
    rw [← abs_of_pos hn', ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h1 c0, mul_le_mul_of_nonneg_right h2.le c0]
  by_contra hNeInProof
  have hd : 0 < |l a - a * l 1| := abs_pos.2 (sub_ne_zero.2 hNeInProof)
  obtain ⟨n, hn⟩ := exists_nat_gt (l 1 / |l a - a * l 1|)
  have hn0Impl : 0 < n := Nat.cast_pos.1 ((div_nonneg c0 hd.le).trans_lt hn)
  rw [div_lt_iff₀ hd] at hn
  nlinarith [err n hn0Impl]
theorem relEqENNReal_29 {X : T.toSubmoduleSystem.Sub ι} (hX : T.IsPure X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (subInProof T φ ι) = ENNReal.ofReal (φ * T.localRank X) :=
  (relIdentity_77 hX h).symm.trans (hX.relEqENNReal h)
theorem relEqENNReal_6 {X : T.toSubmoduleSystem.Sub ι} (hX : T.IsPure X) {φ : ℝ} (h : 0 ≤ φ) :
    T.rel X (T.scale φ X) = ENNReal.ofReal (φ * T.localRank X) := hX.relEqENNReal h
theorem xEqY_6 {X Y : T.toSubmoduleSystem.Sub ι} (hX : T.IsPure X) (hY : T.IsPure Y) (h : X ≤ Y) (hr : T.localRank X = T.localRank Y) :
    X = Y := hX.sIdentity_3 hY h hr.ge
theorem subEqZero_3 : T.IsPure (⊥ : T.toSubmoduleSystem.Sub ι) := ClosedSubmoduleSystem.subEqZero_3.1
theorem subEqZero_10 : T.localRank (⊥ : T.toSubmoduleSystem.Sub ι) = 0 := ClosedSubmoduleSystem.subEqZero_3.2
theorem cardIdentity_5 : T.IsPure (T.o.pow ι) := ClosedSubmoduleSystem.cardIdentity_5.1
theorem cardIdentity_25 : T.localRank (T.o.pow ι) = Fintype.card ι := ClosedSubmoduleSystem.cardIdentity_5.2
theorem relEqENNReal_11 (t : Matrix κ ι ℤ) {X : T.toSubmoduleSystem.Sub ι} (hX : T.IsPure X) (hK : T.IsPure (X ⊓ comap t ⊥))
    {ϑ : ℝ} (h : 0 ≤ ϑ) : T.rel (X.map t) (T.scale ϑ (X.map t)) + ENNReal.ofReal (ϑ * T.localRank (X ⊓ comap t ⊥)) =
      ENNReal.ofReal (ϑ * T.localRank X) := by
  have e := T.relIdentity_8 t (T.scale_le ϑ h X hX.1)
  have k : T.rel (X ⊓ comap t ⊥) (T.scale ϑ X) = T.rel (X ⊓ comap t ⊥) (T.scale ϑ (X ⊓ comap t ⊥)) := by
    refine T.relIdentity_3 ?_
    rw [← hX.2.2 ϑ h, ← hK.2.2 ϑ h, inf_left_idem, inf_assoc, inf_left_comm _ X, inf_left_idem, inf_assoc]
  rw [ClosedSubmoduleSystem.mapMatrixEqUnits ϑ t hX.1, ← hX.relEqENNReal h, ← hK.relEqENNReal h, ← k, e]

end ArithmeticProofFramework.EvalIdentityCastNeZeroCondition
