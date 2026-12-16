import P.ResidueGeometry.ModuleRealizations.ArithmeticAllDegreesFormCondition
import P.ResidueGeometry.ModuleRealizations.RangeEmbeddingEq
import P.ResidueGeometry.ModuleRealizations.ContMatrix

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_69

section Weights

variable {n : ℕ} {σ : Type} [DecidableEq σ]

def extIffInProof_3 (q : σ × Fin n) : σ × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

def extIffInProof_2 [Fintype σ] (κ : ℝ) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * cardEqT σ n κ x y * b y

def minInProof_9 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, (r (ρ, i) : ℝ) * (((min (i : ℕ) k : ℕ) : ℝ) + 1)

theorem addIdentity_223 [Fintype σ] (κ : ℝ) (a b b' : σ × Fin n → ℝ≥0) :
    extIffInProof_2 κ a (b + b') = extIffInProof_2 κ a b + extIffInProof_2 κ a b' := by
  simp only [extIffInProof_2, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem addIdentity_605 [Fintype σ] (κ : ℝ) (θ : ℝ≥0) (b r e : σ × Fin n → ℝ≥0) :
    extIffInProof_2 κ (θ • b + r) e = θ * extIffInProof_2 κ b e + extIffInProof_2 κ r e := by
  simp only [extIffInProof_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul,
      add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem applyIteNNRealEq [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) (q : σ × Fin n) :
    extIffInProof_2 κ r (extIffInProof_3 q) = κ * minInProof_9 r q.1 q.2 := by
  simp only [extIffInProof_2, extIffInProof_3, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single q.1]
  · simp only [minInProof_9, Ultralimits.cardEqT, ite_true, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro ρ _ hρ
    exact Finset.sum_eq_zero fun i _ => by simp [Ultralimits.cardEqT, hρ]
  · simp

omit [DecidableEq σ] in
theorem minEqSubMembership (r : σ × Fin n → ℝ≥0) (ρ : σ) :
    minInProof_9 r ρ 0 = (subMembership (fun i => r (ρ, i)) 0 : ℝ) := by
  simp [minInProof_9, subMembership]

omit [DecidableEq σ] in
theorem minIdentity_6 (r : σ × Fin n → ℝ≥0) (ρ : σ) (k : ℕ) :
    minInProof_9 r ρ (k + 1) = minInProof_9 r ρ k + (subMembership (fun i => r (ρ, i)) (k + 1) : ℝ) := by
  simp only [minInProof_9, subMembership, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_zero,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k + 1 ≤ (i : ℕ)
  · rw [ite_eq_left h, min_eq_right h, min_eq_right (by omega : k ≤ (i : ℕ))]
    push_cast
    ring
  · rw [ite_eq_right h, min_eq_left (by omega : (i : ℕ) ≤ k + 1),
        min_eq_left (by omega : (i : ℕ) ≤ k)]
    ring

theorem extIffEq_2 (α γ : σ) (h : 0 < n) :
    arithmeticAllDegreesForm_8 α γ (⟨0, h⟩ : Fin n) = extIffInProof_3 (α, ⟨0, h⟩) := by
  funext ⟨l, i⟩
  simp [arithmeticAllDegreesForm_8, extIffInProof_3, Fin.ext_iff]

theorem addIdentity_402 {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (h : k + 1 < n) :
    arithmeticAllDegreesForm_8 α γ (⟨k + 1, h⟩ : Fin n) =
        extIffInProof_3 (α, ⟨k + 1, h⟩) + extIffInProof_3 (γ, ⟨k, by omega⟩) := by
  funext ⟨l, i⟩
  by_cases hl : l = α
  · subst hl
    simp [arithmeticAllDegreesForm_8, extIffInProof_3, Fin.ext_iff, hαγ]
  · by_cases hl' : l = γ
    · subst hl'
      simp [arithmeticAllDegreesForm_8, extIffInProof_3, Fin.ext_iff, hl]
    · simp [arithmeticAllDegreesForm_8, extIffInProof_3, hl, hl']

theorem nNRealToRealEq [Fintype σ] (κ : ℝ) (r : σ × Fin n → ℝ≥0) {α γ : σ} (hαγ : α ≠ γ)
    (j : Fin n)
    (hj : subMembership (fun i => r (α, i)) j = subMembership (fun i => r (γ, i)) j) :
    extIffInProof_2 κ r (arithmeticAllDegreesForm_8 α γ j) = extIffInProof_2 κ r (arithmeticAllDegreesForm_8 γ α j) := by
  obtain ⟨k, hk⟩ := j
  cases k with
  | zero =>
    rw [extIffEq_2, extIffEq_2, applyIteNNRealEq, applyIteNNRealEq]
    simp only [minEqSubMembership]
    exact congrArg _ (congrArg NNReal.toReal hj)
  | succ k =>
    rw [addIdentity_402 hαγ, addIdentity_402 hαγ.symm, addIdentity_223, addIdentity_223,
      applyIteNNRealEq, applyIteNNRealEq, applyIteNNRealEq, applyIteNNRealEq]
    simp only [minIdentity_6]
    have h := congrArg NNReal.toReal hj
    simp only at h
    rw [h]
    ring

theorem subMembershipIdentity_34 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    subMembership (fun i => arithmeticAllDegreesForm_8 α γ j (α, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
  unfold subMembership
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [arithmeticAllDegreesForm_8, hαγ, hi]) (by simp)]
  simp [arithmeticAllDegreesForm_8]

theorem subMembershipEqAdd_4 {α γ : σ} (hαγ : α ≠ γ) (j : Fin n) (m : ℕ) :
    subMembership (fun i => arithmeticAllDegreesForm_8 α γ j (γ, i)) m = if m + 1 ≤ (j : ℕ) then 1 else 0 := by
  obtain ⟨k, hk⟩ := j
  unfold subMembership
  cases k with
  | zero => simp [arithmeticAllDegreesForm_8, hαγ.symm]
  | succ k =>
    rw [Finset.sum_eq_single ⟨k, by omega⟩ (fun i _ hi => by
      simp only [Ne, Fin.ext_iff] at hi
      simp [arithmeticAllDegreesForm_8, hαγ.symm]
      omega) (by simp)]
    simp [arithmeticAllDegreesForm_8, hαγ.symm]

theorem subMembershipIdentity_22 (θ : ℝ≥0) (f g : Fin n → ℝ≥0) (m : ℕ) :
    subMembership (fun i => θ * f i + g i) m = θ * subMembership f m + subMembership g m := by
  simp only [subMembership, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

theorem subMembershipIdentity_13 (f : Fin n → ℝ≥0) (i : Fin n) : subMembership f i = f i + subMembership f ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then f j else 0) =
      (if i = j then f j else 0) + if (i : ℕ) + 1 ≤ j then f j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hvImpl : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [subMembership, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem subMembershipIdentity_21 {n : ℕ} {σ : Type} [DecidableEq σ] {X Y : σ} (hXY : X ≠ Y) {a : σ × Fin n → ℝ≥0}
    (hI : SubMembershipCondition (fun i => a (X, i)) fun i => a (Y, i)) (j : Fin n) :
    ∃ (θ : ℝ≥0) (r : σ × Fin n → ℝ≥0), θ ≤ 1 ∧ a = θ • arithmeticAllDegreesForm_8 X Y j + r ∧
      (∀ m, subMembership (fun i => r (Y, i)) m ≤ subMembership (fun i => r (X, i)) m) ∧
      subMembership (fun i => r (X, i)) j = subMembership (fun i => r (Y, i)) j := by
  set e := arithmeticAllDegreesForm_8 X Y j with he
  set θ : ℝ≥0 := subMembership (fun i => a (X, i)) j - subMembership (fun i => a (Y, i)) j with hθ
  have hToNNRealEqNNReal : (θ : ℝ) = subMembership (fun i => a (X, i)) j - subMembership (fun i => a (Y, i)) j :=
    NNReal.coe_sub (hI j).1
  have hle : ∀ x, θ * e x ≤ a x := by
    rintro ⟨l, i⟩
    simp only [he, arithmeticAllDegreesForm_8]
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1
      have h3 := subMembershipIdentity_13 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have h6Impl := NNReal.coe_le_coe.2 h4
      push_cast at h5 h6Impl ⊢
      linarith
    · obtain ⟨rfl, hi⟩ := h2
      have h3 := subMembershipIdentity_13 (fun i => a (l, i)) i
      have h4 := (hI i).2.2
      rw [hi] at h3 h4
      rw [← NNReal.coe_le_coe]
      have h5 := congrArg NNReal.toReal h3
      have h6Impl := NNReal.coe_le_coe.2 h4
      push_cast at h5 h6Impl ⊢
      linarith
    · simp
  set r : σ × Fin n → ℝ≥0 := fun x => a x - θ * e x with hr
  have hsplit : a = θ • e + r := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr]
    exact (add_tsub_cancel_of_le (hle x)).symm
  have hlev : ∀ ρ m, (subMembership (fun i => a (ρ, i)) m : ℝ) =
      θ * subMembership (fun i => e (ρ, i)) m + subMembership (fun i => r (ρ, i)) m := by
    intro ρ m
    have h := subMembershipIdentity_22 θ (fun i => e (ρ, i)) (fun i => r (ρ, i)) m
    have h' : (fun i => a (ρ, i)) = fun i => θ * e (ρ, i) + r (ρ, i) :=
        funext fun i => congrFun hsplit (ρ, i)
    rw [h', h]
    push_cast
    ring
  refine ⟨θ, r, tsub_le_iff_left.2 (hI j).2.1, hsplit, fun m => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    have h1 := hlev X m
    have h2 := hlev Y m
    rw [he, subMembershipIdentity_34 hXY] at h1
    rw [he, subMembershipEqAdd_4 hXY] at h2
    have h3 := NNReal.coe_le_coe.2 (hI m).1
    have h4 := NNReal.coe_le_coe.2 (hI j).1
    by_cases hm : m + 1 ≤ (j : ℕ)
    · rw [ite_eq_left hm] at h2
      rw [ite_eq_left (by omega : m ≤ (j : ℕ))] at h1
      push_cast at h1 h2
      linarith
    · rw [ite_eq_right hm] at h2
      by_cases hmjImpl : m ≤ (j : ℕ)
      · have sideInProof_8 : m = j := by omega
        rw [ite_eq_left hmjImpl] at h1
        subst sideInProof_8
        push_cast at h1 h2
        linarith
      · rw [ite_eq_right hmjImpl] at h1
        push_cast at h1 h2
        linarith
  · rw [← NNReal.coe_inj]
    have h1 := hlev X j
    have h2 := hlev Y j
    rw [he, subMembershipIdentity_34 hXY, ite_eq_left le_rfl] at h1
    rw [he, subMembershipEqAdd_4 hXY, ite_eq_right (by omega)] at h2
    push_cast at h1 h2
    linarith

end Weights

section Frames

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n}
  {ξ : SubmoduleZModCarrier W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
  {Z : A → MixedSampleSpace → ZMod (p ^ n)}

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] in
theorem matrixGtMul {M : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : OrthonormalCondition M) (v : σ → WittVectorSubfieldCarrier p)
    (hvImpl : ∀ α, IsUnit (v α)) :
    OrthonormalCondition (Matrix.of fun α l => v α * M α l) := by
  have hc : ∀ α, IsUnit ((v α).coeff 0) := fun α => by
    obtain ⟨y, hy⟩ := (hvImpl α).exists_right_inv
    exact IsUnit.of_mul_eq_one (y.coeff 0)
        (by rw [← WittVector.mul_coeff_zero, hy, WittVector.one_coeff_zero])
  have h := hM.units_smul fun α => (hc α).unit
  unfold OrthonormalCondition
  convert h using 1
  funext α l
  simp [WittVector.mul_coeff_zero]

omit [NeZero p] [Fintype A] [DecidableEq A] [Fintype σ] in
theorem updateRowEqMatrix {M : Matrix σ A (WittVectorSubfieldCarrier p)} {X Y : σ} (hXY : X ≠ Y) (d : WittVectorSubfieldCarrier p) :
    M.updateRow Y (d • M Y + M X) =
      (Matrix.of fun α l => Function.update (fun _ => (1 : WittVectorSubfieldCarrier p)) Y d α * M α l).updateRow Y
        ((Matrix.of fun α l => Function.update (fun _ => (1 : WittVectorSubfieldCarrier p)) Y d α * M α l) Y +
          ((p : WittVectorSubfieldCarrier p) ^ 0 * 1) • (Matrix.of fun α l =>
              Function.update (fun _ => (1 : WittVectorSubfieldCarrier p)) Y d α * M α l) X) := by
  ext α l
  by_cases h : α = Y
  · subst h
    simp [Matrix.updateRow_apply, hXY]
  · simp [Matrix.updateRow_apply, h]

omit [NeZero p] [Fintype σ] in
theorem isUnitGt {Y : σ} {d : WittVectorSubfieldCarrier p} (hd : IsUnit d) :
    ∀ α, IsUnit (Function.update (fun _ => (1 : WittVectorSubfieldCarrier p)) Y d α) := by
  intro α
  by_cases h : α = Y
  · subst h
    simpa using hd
  · simp [h]

omit [NeZero p] [Fintype A] [DecidableEq A] in
theorem updateRowInProof {M : Matrix σ A (WittVectorSubfieldCarrier p)} (hM : OrthonormalCondition M) {X Y : σ} (hXY : X ≠ Y)
    {d : WittVectorSubfieldCarrier p}
    (hd : IsUnit d) : OrthonormalCondition (M.updateRow Y (d • M Y + M X)) := by
  rw [updateRowEqMatrix hXY d]
  exact GaussianGeometryMethod.TypCondition_2.updateRowInProof (matrixGtMul hM _ (isUnitGt hd)) (Ne.symm hXY) _

theorem updateRowIdentity (hr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω))
    {M : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hM : OrthonormalCondition M) {X Y : σ} (hXY : X ≠ Y) {d : WittVectorSubfieldCarrier p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, subMembership (fun i => b (Y, i)) m ≤ subMembership (fun i => b (X, i)) m) :
    ξ Z (M.updateRow Y (d • M Y + M X)) b = ξ Z M b := by
  rw [updateRowEqMatrix hXY d, hr.mvPolynomialDvdAeval Z _ b Y X 0 1 (Ne.symm hXY) hZImpl
      (matrixGtMul hM _ (isUnitGt hd))
    (fun m => by simpa using hb m)]
  exact hr.unit Z M b _ hZImpl hM (isUnitGt hd)

theorem updateRowIdentity_3 (hr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω))
    {M : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hM : OrthonormalCondition M) {X Y : σ} (hXY : X ≠ Y) {d : WittVectorSubfieldCarrier p} (hd : IsUnit d) {b : σ × Fin n → ℝ≥0}
    (hb : ∀ m, subMembership (fun i => b (Y, i)) m ≤ subMembership (fun i => b (X, i)) m) :
    ξ Z (matrixInProof_163 X Y d M) b = ξ Z (M.updateRow Y (d • M Y + M X)) fun q =>
        b (Equiv.swap X Y q.1, q.2) := by
  have hH : OrthonormalCondition (matrixInProof_163 X Y d M) :=
      GaussianGeometryMethod.SubmoduleTopCondition.matrixTop (PrimeNeZeroCondition_51.injectiveGt_8 hXY) d hM
  rw [← updateRowIdentity hr hZImpl hH hXY hd.neg hb,
    hr.sub Z _ (Equiv.swap X Y).toEmbedding _ hZImpl (updateRowInProof hM hXY hd) fun q hq =>
        absurd ⟨Equiv.swap X Y q.1, by simp⟩ hq]
  congr 1
  · ext α l
    by_cases h1 : α = Y
    · subst h1
      simp [Matrix.updateRow_apply, matrixInProof_163, matrixInProof_83, hXY]
    · by_cases h2 : α = X
      · subst h2
        simp [Matrix.updateRow_apply, matrixInProof_163, matrixInProof_83, hXY]
        rw [add_comm]
      · simp [Matrix.updateRow_apply, matrixInProof_163, matrixInProof_83, h1, Equiv.swap_apply_of_ne_of_ne h2 h1,
            Ne.symm h2]
  · funext q
    simp

theorem matrixIdentity_851 (hr : BaseSubmoduleZModBotData ζ ξ κ) (hZImpl : IsUniformLocal (fun ω α => Z α ω))
    {M : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hM : OrthonormalCondition M) {X Y : σ} (hXY : X ≠ Y) {d : WittVectorSubfieldCarrier p} (hd : IsUnit d) {r : σ × Fin n → ℝ≥0}
    (hr₁ : ∀ m, subMembership (fun i => r (Y, i)) m ≤ subMembership (fun i => r (X, i)) m) (j : Fin n)
    (hr₂ : subMembership (fun i => r (X, i)) j = subMembership (fun i => r (Y, i)) j) :
    conePairing (ξ Z M r) (ξ Z (matrixInProof_163 X Y d M) (arithmeticAllDegreesForm_8 X Y j)) =
             extIffInProof_2 κ r (arithmeticAllDegreesForm_8 X Y j) := by
  have he : ∀ m, subMembership (fun i => arithmeticAllDegreesForm_8 X Y j (Y, i)) m ≤
      subMembership (fun i => arithmeticAllDegreesForm_8 X Y j (X, i)) m := by
    intro m
    rw [subMembershipIdentity_34 hXY, subMembershipEqAdd_4 hXY]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  have hswap : (fun q : σ × Fin n => arithmeticAllDegreesForm_8 X Y j (Equiv.swap X Y q.1, q.2)) =
      arithmeticAllDegreesForm_8 Y X j := by
    funext ⟨l, i⟩
    by_cases h1 : l = X
    · subst h1
      simp [arithmeticAllDegreesForm_8, hXY, Ne.symm hXY]
    · by_cases h2 : l = Y
      · subst h2
        simp [arithmeticAllDegreesForm_8, hXY, Ne.symm hXY]
      · simp [arithmeticAllDegreesForm_8, Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  rw [updateRowIdentity_3 hr hZImpl hM hXY hd he, hswap, ← updateRowIdentity hr hZImpl hM hXY hd hr₁,
    hr.gram Z _ r _ hZImpl (updateRowInProof hM hXY hd)]
  exact (nNRealToRealEq κ r hXY j hr₂).symm

end Frames

end PrimeNeZeroCondition_69

open Classical in
theorem topBot_10 : PrimeNeZeroCondition_69 := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β j θ c hZImpl hw hinj hI hP
  obtain ⟨B₀, uniformPoints_4, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ :=
      fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hXY : top β ≠ bot β := hsep β β
  have hframe : ∀ t, OrthonormalCondition (matrixInProof_83 top bot t w) :=
      fun t => GaussianGeometryMethod.SubmoduleTopCondition.matrixTop hinj t hw
  have hTopIdentity_14 : ∀ (t : WittVectorSubfieldCarrier p) {M : Matrix σ A (WittVectorSubfieldCarrier p)}, OrthonormalCondition M →
      OrthonormalCondition (matrixInProof_163 (top β) (bot β) t M) :=
    fun t _ hM => GaussianGeometryMethod.SubmoduleTopCondition.matrixTop (PrimeNeZeroCondition_51.injectiveGt_8 hXY) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := arithmeticAllDegreesForm_8 (top β) (bot β) j with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => by
    simp only [he, arithmeticAllDegreesForm_8]
    rw [ite_eq_right (fun h => hx (Or.inl h.1)), ite_eq_right (fun h => hx (Or.inr h.1))]
  have onePoint_33 : ∀ t, ξ Z (matrixInProof_83 top bot t w) e = ξ Z (matrixInProof_163 (top β) (bot β) t w) e :=
      fun t =>
    PrimeNeZeroCondition_51.rangeEmbeddingEq hr hZImpl S (hframe t) (hTopIdentity_14 t hw)
        (PrimeNeZeroCondition_51.matrixEqTop_2 hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 uniformPoints_4 h (Finset.mem_insert_self _ _)
  have hsmulImpl : ∀ t, ξ Z (matrixInProof_83 top bot t w) (θ • e) = θ • ξ Z (matrixInProof_83 top bot t w) e :=
      fun t =>
    hr.smul Z _ θ e hZImpl (hframe t)
  refine ⟨hP.fin.smul θ, ?_, ?_, ?_⟩
  · rw [BinaryForms.submonoidEnd.matrixMatrixIdentityEq, hsmulImpl]
    exact congrArg (θ • ·) ((hB _ hsB s rfl).1.trans (onePoint_33 s).symm)
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra htBImpl
    apply ht
    rw [BinaryForms.submonoidEnd.matrixMatrixIdentityEq, hsmulImpl]
    exact congrArg (θ • ·) ((hB t htBImpl _ (WittVector.teichmuller_coeff_zero p t)).1.trans
        (onePoint_33 _).symm)
  have torsionPoints : (θ • c).ringHomEqSupport ≤ θ * (eNNRealLeMetric n κ (fun i => e (top β, i)) - eNNRealLeMetric n κ fun i =>
      e (bot β, i)) := by
    have h : (θ • c).ringHomEqSupport = θ * c.ringHomEqSupport := by
      simp [BinaryForms.submonoidEnd.ringHomEqSupport, BinaryForms.submonoidEnd.matrixIdentity_64, ENNReal.toReal_mul]
    rw [h]
    exact mul_le_mul_of_nonneg_left hP.dg θ.coe_nonneg
  have hpmImpl : topBot_3 κ top bot (θ • e) =
      θ * (eNNRealLeMetric n κ (fun i => e (top β, i)) - eNNRealLeMetric n κ fun i => e (bot β, i)) := by
    unfold topBot_3
    rw [Finset.sum_eq_single β]
    · simp only [Ultralimits.eNNRealLeMetric, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, Finset.mul_sum, mul_sub]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    · intro β' _ hNeInProof
      have h1 : ∀ i, e (top β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hNeInProof (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ i, e (bot β', i) = 0 := fun i => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact hNeInProof (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [Ultralimits.eNNRealLeMetric, h1, h2]
    · simp
  have hvImpl : ∀ v, conePairing (ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a)
      (ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) e) ≤
      c.isIntegralToSubring (onePointAlgebraicClosure (N v : ZMod p)) (ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) := by
    intro v
    set u : WittVectorSubfieldCarrier p := (N v : WittVectorSubfieldCarrier p) with hu
    set M := matrixInProof_83 top bot u w with hM
    obtain ⟨realInProof_3, r, hθ₁, hsplit, hr₁, hr₂⟩ := PrimeNeZeroCondition_69.subMembershipIdentity_21 hXY (hI β) j
    have hptImpl : onePointAlgebraicClosure (N v : ZMod p) = ((u.coeff 0 : ResidueGeometry.PrimeFieldClosure p) : OnePoint (ResidueGeometry.PrimeFieldClosure p)) := by
      simp only [onePointAlgebraicClosure, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 uniformPoints_4 h (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hSLeUniv := hB _ huB u rfl
    have sqrtLog_7 : radius (ξ Z M e) ^ 2 = PrimeNeZeroCondition_69.extIffInProof_2 κ e e := by
      rw [← matrixEqPow]
      exact hr.gram Z M e e hZImpl (hframe u)
    have hLamEqAbsLeOfSqLeSq : radius (ξ Z w e) ^ 2 = PrimeNeZeroCondition_69.extIffInProof_2 κ e e := by
      rw [← matrixEqPow]
      exact hr.gram Z w e e hZImpl hw
    have hHframe : radius c = radius (ξ Z M e) := by
      rw [← BinaryForms.submonoidEnd.matrixIdentityMatrixEq c ((u.coeff 0 : ResidueGeometry.PrimeFieldClosure p) : OnePoint (ResidueGeometry.PrimeFieldClosure p)), hSLeUniv.1,
          hM, onePoint_33]
    have hcon : PrimeNeZeroCondition_69.extIffInProof_2 κ e e ≤ c.isIntegralToSubring (onePointAlgebraicClosure (N v : ZMod p)) (ξ Z M e) := by
      rw [← hLamEqAbsLeOfSqLeSq, hptImpl, hM, onePoint_33]
      exact hSLeUniv.2
    have hlip := BinaryForms.submonoidEnd.subLeDist c (onePointAlgebraicClosure (N v : ZMod p)) (ξ Z M e) (realInProof_3 • ξ Z M e)
    have hdist : dist (ξ Z M e) (realInProof_3 • ξ Z M e) = (1 - realInProof_3) * radius (ξ Z M e) := by
      have h1 : (0 : ℝ) ≤ 1 - realInProof_3 := by
        have := NNReal.coe_le_coe.2 hθ₁
        push_cast at this
        linarith
      have h2 : dist (ξ Z M e) (realInProof_3 • ξ Z M e) ^ 2 = ((1 - realInProof_3) * radius (ξ Z M e)) ^ 2 := by
        rw [integrableOnEqIoi, valuationIdentity_3, matrixIdentity_2, matrixEqPow]
        ring
      exact (pow_left_inj₀ dist_nonneg (mul_nonneg h1 (valueNonneg _)) two_ne_zero).1 h2
    have hcst : conePairing (BinaryForms.submonoidEnd.coeffEqSupport (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) (ξ Z M r)) c =
        PrimeNeZeroCondition_69.extIffInProof_2 κ r e := by
      refine tendsto_nhds_unique (BinaryForms.submonoidEnd.tendstoGtMatrix _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
          ((Set.Finite.insert OnePoint.infty ((insert (u.coeff 0) B₀).finite_toSet.image
        fun t : ResidueGeometry.PrimeFieldClosure p => (t : OnePoint (ResidueGeometry.PrimeFieldClosure p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra htBImpl
        apply hx
        have hMemInsertOfMemIdentity_2 : t ∉ B₀ := fun h => htBImpl (Finset.mem_insert_of_mem h)
        have htu : t ≠ u.coeff 0 := fun h => htBImpl (h ▸ Finset.mem_insert_self _ _)
        set t' := WittVector.teichmuller p t
        have hd : IsUnit (t' - u) := by
          refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
          rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
            WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
          exact sub_ne_zero.2 htu
        have h2 := PrimeNeZeroCondition_51.rangeEmbeddingEq hr hZImpl S (hTopIdentity_14 (t' - u) (hframe u))
            (hTopIdentity_14 t' hw)
          (PrimeNeZeroCondition_51.topIdentity_22 hinj β t' u w) he0
        beta_reduce
        rw [BinaryForms.submonoidEnd.zIdentity_3, (hB t hMemInsertOfMemIdentity_2 t' (WittVector.teichmuller_coeff_zero p t)).1, ← h2]
        exact (PrimeNeZeroCondition_69.matrixIdentity_851 hr hZImpl (hframe u) hXY hd hr₁ j hr₂).symm
    have hza : ξ Z M a = realInProof_3 • ξ Z M e ⊞₂ ξ Z M r := by
      conv_lhs => rw [hsplit]
      rw [hr.add Z _ _ r hZImpl (hframe u), hr.smul Z _ realInProof_3 e hZImpl (hframe u)]
    have prodMulDistribHprod := BinaryForms.submonoidEnd.addBound_8 c (onePointAlgebraicClosure (N v : ZMod p)) (realInProof_3 • ξ Z M e) (ξ Z M r)
    rw [hcst, ← hza] at prodMulDistribHprod
    have hip : conePairing (ξ Z M a) (ξ Z M e) = realInProof_3 * PrimeNeZeroCondition_69.extIffInProof_2 κ e e + PrimeNeZeroCondition_69.extIffInProof_2 κ
        r e := by
      rw [hr.gram Z M a e hZImpl (hframe u)]
      conv_lhs => rw [hsplit]
      exact PrimeNeZeroCondition_69.addIdentity_605 κ realInProof_3 e r e
    have hsq : (1 - (realInProof_3 : ℝ)) * radius (ξ Z M e) * radius (ξ Z M e) =
        (1 - realInProof_3) * PrimeNeZeroCondition_69.extIffInProof_2 κ e e := by
      rw [mul_assoc, ← sq, sqrtLog_7]
    rw [hdist, hHframe, hsq] at hlip
    rw [hip]
    linarith
  have hv' : ∀ v, conePairing (ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a)
      (ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) (θ • e)) ≤
      (θ • c).isIntegralToSubring (onePointAlgebraicClosure (N v : ZMod p)) (ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) := by
    intro v
    rw [hsmulImpl, matrixIdentity_2, BinaryForms.submonoidEnd.mulIdentity_37]
    exact mul_le_mul_of_nonneg_left (hvImpl v) θ.coe_nonneg
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv' v
  linarith

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
