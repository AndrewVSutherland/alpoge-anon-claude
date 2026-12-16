module
public import P.Framework.DyadicCycleBound.SumProductFormulas.CutOutInWeight

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section
variable {D lo hi : ℕ}

section
variable {Y X : Type} [Fintype Y]
def submoduleInProof_270 (w : Y → submoduleInProof_3) (r : Y → X) (x : X) : submoduleInProof_3 := ∑ y, adjoinEqTop (x = r y) * w y

lemma submoduleInProof_267 {w : Y → submoduleInProof_3} (h : ∀ y, CoeffSupportCondition lo hi (w y)) (r : Y → X) (x : X) : CoeffSupportCondition lo hi (submoduleInProof_270 w r x) := by
  exact CoeffSupportCondition.mprInProof fun y _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (h y)

variable [Fintype X]
lemma submoduleEqSum (w : Y → submoduleInProof_3) (r : Y → X) (G : X → submoduleInProof_3) : ∑ x, submoduleInProof_270 w r x * G x = ∑ y, w y * G (r y) := by
  simp only [submoduleInProof_270, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [mul_assoc]
  exact sumIdentity_4 (r y) fun x => w y * G x

lemma submoduleLeSum_2 (w : Y → submoduleInProof_3) (r : Y → X) : ∑ x, idealEqLog D (submoduleInProof_270 w r x) ≤ ∑ y, idealEqLog D (w y) := by
  refine (Finset.sum_le_sum fun x _ => sumBound_2 _ _).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (r y) (fun x _ hx => by rw [valueEqZero_9 hx, zero_mul, valueEqZero_8]) (by simp),
    oneIdentity_2 rfl, one_mul]
end

lemma sumLePow_7 {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → submoduleInProof_3} {M : A → B → submoduleInProof_3}
    (hL : ∑ a, idealEqLog D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, idealEqLog D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, idealEqLog D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc ∑ a, ∑ b, idealEqLog D (L a * M a b) ≤ ∑ a, idealEqLog D (L a) * ∑ b, idealEqLog D (M a b) := by
        simp_rw [Finset.mul_sum]; gcongr; exact mulLeCard
    _ ≤ ∑ a, idealEqLog D (L a) * 2 ^ m := by gcongr with a; exacts [valueNonneg _ _, hM a]
    _ = (∑ a, idealEqLog D (L a)) * 2 ^ m := by rw [Finset.sum_mul]
    _ ≤ 2 ^ c * 2 ^ m := by gcongr
    _ = 2 ^ (c + m) := (pow_add _ _ _).symm

lemma sumLePow_2 {A : Type} [Fintype A] {g m : ℕ} {f : A → submoduleInProof_3} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, idealEqLog D (f a) ≤ 2 ^ m) : ∑ a, idealEqLog D (f a) ≤ 2 ^ (g + m) := by
  calc ∑ a, idealEqLog D (f a) ≤ ∑ _a : A, (2 : ℝ) ^ m := Finset.sum_le_sum fun a _ => hf a
    _ = card A * 2 ^ m := by simp
    _ ≤ 2 ^ g * 2 ^ m := by gcongr; exact_mod_cast hA
    _ = 2 ^ (g + m) := (pow_add _ _ _).symm

lemma mulLePow_9 {a b : submoduleInProof_3} {c m : ℕ} (ha : idealEqLog D a ≤ 2 ^ c) (hb : idealEqLog D b ≤ 2 ^ m) :
    idealEqLog D (a * b) ≤ 2 ^ (c + m) := by
  exact mulLeCard.trans (by rw [pow_add]; exact mul_le_mul ha hb (valueNonneg _ _) (by positivity))

lemma prodLePow_2 {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → submoduleInProof_3}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, idealEqLog D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, idealEqLog D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  rw [Fintype.sum_prod_type]
  have e1 (a : Q → A) : ∑ b : Q → B, ∏ q, idealEqLog D (M q (a q) (b q)) = ∏ q, ∑ b, idealEqLog D (M q (a q) b) :=
    (Fintype.prod_sum fun q b => idealEqLog D (M q (a q) b)).symm
  rw [Finset.sum_congr rfl fun a _ => e1 a, ← Fintype.prod_sum fun q a => ∑ b, idealEqLog D (M q a b)]
  calc ∏ q, ∑ a, ∑ b, idealEqLog D (M q a b) ≤ ∏ _q : Q, (2 : ℝ) ^ m :=
        Finset.prod_le_prod₀ (fun q _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => valueNonneg _ _)
          fun q _ => hM q
    _ = 2 ^ (m * card Q) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
    _ ≤ 2 ^ (n * m) := pow_le_pow_right₀ one_le_two (by rw [mul_comm]; exact Nat.mul_le_mul_right m hQ)

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma sumIdentity_163 (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma sumIdentity_112 (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    { toFun := fun x => ((x.1.2.1.2, x.1.2.2.2), ((x.1.1, x.1.2.1.1, x.1.2.2.1), x.2))
      invFun := fun y => ((y.2.1.1, (y.2.1.2.1, y.1.1), (y.2.1.2.2, y.1.2)), y.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl
end

namespace idealMvPowerSeries_6
variable {X Y Y' J : Type} {n : ℝ}
lemma valueNonneg_3 {T : X → Y → submoduleInProof_3} (h : idealMvPowerSeries_6 n T) : 0 ≤ n := by
  obtain ⟨M, _, A, B, hc, -⟩ := h
  exact (Nat.cast_nonneg _).trans hc

lemma xEqInr [Fintype Y'] {T : X → Y × Y' → submoduleInProof_3} (h : idealMvPowerSeries_6 n T) : idealMvPowerSeries_6 n fun x y => ∑ b, T x (y, b) := by
  obtain ⟨M, _, A, B, hc, hT⟩ := h
  refine ⟨M, inferInstance, A, fun m y => ∑ b, B m (y, b), hc, fun x y => ?_⟩
  simp only [hT, Finset.mul_sum]
  exact Finset.sum_comm

lemma zXCondition {T : X → Y → submoduleInProof_3} (h : idealMvPowerSeries_6 n T) (f : Y → submoduleInProof_3) : idealMvPowerSeries_6 n fun x y => T x y * f y := by
  obtain ⟨M, _, A, B, hc, hT⟩ := h
  exact ⟨M, inferInstance, A, fun m y => B m y * f y, hc, fun x y => by simp only [hT, Finset.sum_mul, mul_assoc]⟩

lemma index [Fintype J] (A : J → X → submoduleInProof_3) (B : Y → submoduleInProof_3) (j : Y → J) : idealMvPowerSeries_6 (card J) fun x y => A (j y) x * B y := by
  refine ⟨J, inferInstance, A, fun m y => adjoinEqTop (m = j y) * B y, le_rfl, fun x y => ?_⟩
  exact (sumIdentity_4 (j y) fun m => A m x * B y).symm.trans (Finset.sum_congr rfl fun m _ => by ring)
end idealMvPowerSeries_6

lemma rankBound_5 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma Frame.Flat.logPos {frameInProof : Frame} {i i' j h : ℕ} (hF : frameInProof.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ frameInProof.H (j - 1) ≤ h ∧ h ≤ frameInProof.H j := by
  obtain ⟨h1, h2, h3⟩ := hF.intermediateFieldGt e e'.le le_rfl
  exact ⟨h1, h2, (h3 j le_rfl e').ge⟩

lemma frameIdentity_2 {frameInProof : Frame} {i k h : ℕ} {w : submoduleInProof_3} (hF : frameInProof.Flat i (i + k) h) (he : CoeffSupportCondition 0 i w) :
    comapBoundZeroLeOneLe frameInProof.H (i + k) w = comapBoundZeroLeOneLe frameInProof.H i w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := hF.logPos (j := i + k) (by omega) (by omega)
    rw [← add_assoc, addIdentity_139 h1 (he.mono le_rfl (by omega)) (h2.trans h3),
      ih (hF.intermediateFieldGt le_rfl (by omega) (by omega))]

end
end ArithmeticProofFramework.DyadicCycleBound
