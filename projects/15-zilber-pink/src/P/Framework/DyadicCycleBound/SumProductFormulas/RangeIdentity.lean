module
public import P.Framework.DyadicCycleBound.SumProductFormulas.NormFlags
import P.Framework.DyadicCycleBound.SumProductFormulas.Index

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.PrimeCharPCondition_11
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section

lemma sumLePow_5 {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → submoduleInProof_3} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, idealEqLog D (f i) ≤ 2 ^ b) : idealEqLog D (∑ i, f i) ≤ 2 ^ (a + b) := by
  exact (sumBound_2 _ _).trans (sumLePow_2 ha hb)

lemma prodLeCard_3 {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → submoduleInProof_3} (hb : ∀ i, idealEqLog D (f i) ≤ 2 ^ b) :
    idealEqLog D (∏ i, f i) ≤ 2 ^ (card ι * b) := by
  calc idealEqLog D (∏ i, f i) ≤ ∏ i, idealEqLog D (f i) := prodBound _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := prod_le_prod₀ (fun i _ => valueNonneg _ _) fun i _ => hb i
    _ = 2 ^ (card ι * b) := by rw [prod_const, card_univ, ← pow_mul, mul_comm]

lemma mulLePow_9 {D a b : ℕ} {u v : submoduleInProof_3} (hu : idealEqLog D u ≤ 2 ^ a) (hvImpl : idealEqLog D v ≤ 2 ^ b) :
    idealEqLog D (u * v) ≤ 2 ^ (a + b) := by
  exact DyadicCycleBound.mulLePow_9 hu hvImpl

lemma mulLePow_22 {D a : ℕ} {u v : submoduleInProof_3} (hu : idealEqLog D u ≤ 2 ^ a) (hvImpl : SignTypeExactsCondition v) : idealEqLog D (u * v) ≤ 2 ^ a := by
  exact mulLeCard.trans (by simpa using mul_le_mul hu hvImpl.filterLeB (valueNonneg _ _) (by positivity))

lemma powBoundInProof_145 {D a b : ℕ} {u : submoduleInProof_3} (hu : idealEqLog D u ≤ 2 ^ a) (h : a ≤ b) : idealEqLog D u ≤ 2 ^ b := by
  exact hu.trans (pow_le_pow_right₀ (by norm_num) h)

lemma powBoundInProof_213 {D a : ℕ} {u : submoduleInProof_3} (hu : SignTypeExactsCondition u) : idealEqLog D u ≤ 2 ^ a := by
  exact hu.filterLeB.trans (one_le_pow₀ (by norm_num))

def rangeIdentity_5 (h : ℕ) : submoduleInProof_3 := normEqCastGt (Finsupp.single 0 (h : ℤ))

lemma rangeIdentity_29 (h : ℕ) : CoeffSupportCondition 0 1 (rangeIdentity_5 h) := by
  refine addMonoidAlgebra_3 fun j hj => ?_
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]
  simp

lemma rangeIdentityLePow {D : ℕ} (hD : 0 < D) (h : ℕ) : idealEqLog D (rangeIdentity_5 h) ≤ 2 ^ (h / D + 1) := by
  have hl : lengthInProof (Finsupp.single 0 (h : ℤ)) = h := by simp [lengthInProof, Finsupp.sum_single_index]
  rw [rangeIdentity_5, powIdentity_119, hl, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  rw [div_le_iff₀ (by exact_mod_cast hD)]
  exact_mod_cast (Nat.lt_mul_div_succ h hD).le.trans_eq (mul_comm _ _)

section line
variable {Γ subringMvPolynomial O T hExpIdentityIdentity EquivPermCondition_4 : Type} [Fintype Γ] [Fintype subringMvPolynomial] {B : ℕ} (e : Fin B → (subringMvPolynomial ≃ O × T))
  {Ll : Γ → hExpIdentityIdentity → subringMvPolynomial → submoduleInProof_3} {Lr : Γ → EquivPermCondition_4 → subringMvPolynomial → submoduleInProof_3} {subalgebraMatrix : Fin B → Γ × O × O → T → T → submoduleInProof_3}

lemma subalgebraMatrixIdentity (w : submoduleInProof_3) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermCondition_4) :
    w * aevalNeIdeal e Ll Lr subalgebraMatrix xl ofRealMulVec = aevalNeIdeal e (fun γ x s => w * Ll γ x s) Lr subalgebraMatrix xl ofRealMulVec := by
  simp only [aevalNeIdeal, mul_sum, mul_assoc]

lemma subalgebraMatrix_4 {i : ℕ} (e1 : ∀ γ x s, CoeffSupportCondition 0 i (Ll γ x s)) (e2 : ∀ γ x s, CoeffSupportCondition 0 i (Lr γ x s))
    (e3Impl : ∀ j z a b, CoeffSupportCondition 0 i (subalgebraMatrix j z a b)) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermCondition_4) : CoeffSupportCondition 0 i (aevalNeIdeal e Ll Lr subalgebraMatrix xl ofRealMulVec) := by
  exact CoeffSupportCondition.mprInProof fun γ _ => CoeffSupportCondition.mprInProof fun sg _ => (CoeffSupportCondition.mul (e1 _ _ _) (e2 _ _ _)).mul (CoeffSupportCondition.inlMemInr fun c _ => e3Impl _ _ _ _)

lemma subalgebraMatrixLePow {D m g : ℕ} (n1 : ∀ γ x s, idealEqLog D (Ll γ x s) ≤ 2 ^ m) (n2Impl : ∀ γ x s, idealEqLog D (Lr γ x s) ≤ 2 ^ m)
    (toNNRealSubmodule : ∀ j z a b, idealEqLog D (subalgebraMatrix j z a b) ≤ 2 ^ m) (hΓ : card Γ ≤ 2 ^ g) (hS : card subringMvPolynomial ≤ 2 ^ g) (xl : hExpIdentityIdentity) (ofRealMulVec : EquivPermCondition_4) :
    idealEqLog D (aevalNeIdeal e Ll Lr subalgebraMatrix xl ofRealMulVec) ≤ 2 ^ ((B + 2) * (g + m)) := by
  have ht : ∀ γ (sg : Fin (B + 1) → subringMvPolynomial), idealEqLog D (Ll γ xl (sg 0) * Lr γ ofRealMulVec (sg (.last B)) *
      ∏ c, subalgebraMatrix c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2) ≤
      2 ^ (m + m + B * m) := fun γ sg => by
    refine (mulLePow_9 (mulLePow_9 (n1 _ _ _) (n2Impl _ _ _)) (prodLeCard_3 fun c => toNNRealSubmodule c _ _ _)).trans_eq ?_
    simp
  have hsg : card (Fin (B + 1) → subringMvPolynomial) ≤ 2 ^ (g * (B + 1)) := by
    have h1 : card (Fin (B + 1) → subringMvPolynomial) = card subringMvPolynomial ^ card (Fin (B + 1)) := by
      convert Fintype.card_fun (α := Fin (B + 1)) (β := subringMvPolynomial)
    rw [h1, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left hS _
  refine (sumLePow_5 hΓ fun γ => sumLePow_5 hsg fun sg => ht γ sg).trans_eq ?_
  congr 1
  ring
end line

section rw
variable {frameInProof : Frame} {h i k c : ℕ} {Z Z' T : Type} [Fintype Z] [Fintype Z'] [Fintype T]

lemma frameGt_5 {Φ Φ' : Z → T → T → submoduleInProof_3} (H : SubmoduleSpanCondition_3 frameInProof h i k c Φ Φ') (r : Z' → Z) :
    SubmoduleSpanCondition_3 frameInProof h i k c (fun z => Φ (r z)) fun z => Φ' (r z) := by
  have H' := H.comapAlgebraMap (m := 0) (T' := Unit) (A := Unit) (fun _ _ _ _ => 1) (fun z _ _ _ => r z)
    (fun _ _ _ _ => SignTypeExactsCondition.ackMembership.epImpl) fun _ _ _ => by simp
  exact (H'.frameGt (Equiv.punitProd T).symm).congr (fun _ _ _ => by simp) fun _ _ _ => by simp

lemma frameGtMul {f f' : Z → submoduleInProof_3} (H : SubmoduleSpanCondition_3 frameInProof h i k c (fun z (_ _ : Unit) => f z) fun z _ _ => f' z) :
    SubmoduleSpanCondition_3 frameInProof h i k c (fun z (a b : T) => f z * adjoinEqTop (a = b)) fun z a b => f' z * adjoinEqTop (a = b) := by
  have H' := H.comapAlgebraMap (m := 0) (T' := T) (A := Unit) (fun _ a b _ => adjoinEqTop (a = b)) (fun z _ _ _ => z)
    (fun _ _ _ _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl) fun _ _ _ => by simpa using oneBound_3 _
  exact (H'.frameGt (Equiv.prodPUnit T).symm).congr (fun _ _ _ => by simp [mul_comm]) fun _ _ _ => by simp [mul_comm]
end rw

lemma rankBound_8 {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma matrixZModBound (frameInProof : Frame) (h : ℕ) {i j : ℕ} (hij : i ≤ j) : frameInProof.ρ h i ≤ frameInProof.ρ h j := by
  exact frameInProof.frameBound h hij

lemma rankLeCoreCondition {X : Type} [Fintype X] {s h k₀ k₁ k₂ r : ℕ} {ρ₁ ρ₂ : ℝ} {A₁ A₂ A₃ A₄ : X → X → ℚ}
    (h₀ : ∀ x y, CoreCondition (2 * k₀ / 2 ^ s) (adjoinEqTop (x = y) / 2 + A₄ x y) (A₁ x y)) (h₁ : CondSuccCondition s h k₁ ρ₁ A₁ A₂)
    (h₂ : ∀ x y, CoreCondition (1 / 2 ^ s) (A₂ x y) (A₃ x y)) (h₃ : CondSuccCondition s h k₂ ρ₂ A₃ A₄) (hr : k₀ + k₁ + 1 + k₂ ≤ r) :
    ∃ A : Matrix X X ℚ, (A.rank : ℝ) ≤ ρ₁ + ρ₂ ∧ (∀ x y, |A x y| ≤ 2 ^ (h + 1 + r)) ∧
      ∀ x y, CoreCondition (2 * r / 2 ^ s) (adjoinEqTop (x = y) / 2) (A x y) := by
  obtain ⟨D₁, hr₁, hb₁, hc₁⟩ := h₁
  obtain ⟨D₂, hr₂, hb₂, hc₂⟩ := h₃
  refine ⟨D₁ + D₂, ?_, fun x y => ?_, fun x y => ?_⟩
  · calc ((D₁ + D₂).rank : ℝ) ≤ D₁.rank + D₂.rank := by exact_mod_cast rankBound_8 D₁ D₂
      _ ≤ ρ₁ + ρ₂ := add_le_add hr₁ hr₂
  · have hk : k₁ + k₂ ≤ 2 ^ r := by have := @Nat.lt_two_pow_self r; omega
    calc |(D₁ + D₂) x y| ≤ |D₁ x y| + |D₂ x y| := abs_add_le _ _
      _ ≤ k₁ * 2 ^ (h + 1) + k₂ * 2 ^ (h + 1) := add_le_add (hb₁ x y) (hb₂ x y)
      _ = ((k₁ + k₂ : ℕ) : ℚ) * 2 ^ (h + 1) := by push_cast; ring
      _ ≤ ((2 ^ r : ℕ) : ℚ) * 2 ^ (h + 1) := by gcongr
      _ = 2 ^ (h + 1 + r) := by push_cast; rw [← pow_add, add_comm r]
  · have c := (((h₀ x y).trans (hc₁ x y)).trans ((h₂ x y).elimSumSumType (D₁ x y))).trans
      ((hc₂ x y).elimSumSumType (D₁ x y))
    have c' := c.elimSumSumType (-A₄ x y)
    rw [show adjoinEqTop (x = y) / 2 + A₄ x y + -A₄ x y = adjoinEqTop (x = y) / 2 by ring,
      show A₄ x y + D₂ x y + D₁ x y + -A₄ x y = (D₁ + D₂) x y by rw [Matrix.add_apply]; ring] at c'
    refine c'.mono ?_
    rw [← add_div, ← add_div, ← add_div]
    gcongr
    exact_mod_cast (by omega : 2 * k₀ + 2 * k₁ + 1 + 2 * k₂ ≤ 2 * r)

lemma accAcc {X : Type} [Fintype X] [Nonempty X] {s h r n R Δ : ℕ} (hX : card X = 2 ^ n) (A : Matrix X X ℚ)
    (hA : (A.rank : ℝ) ≤ R * card X / 2 ^ Δ) (ha : ∀ x y, |A x y| ≤ 2 ^ (h + 1 + r))
    (hc : ∀ x y, CoreCondition (2 * r / 2 ^ s) (adjoinEqTop (x = y) / 2) (A x y)) (acc : 64 * r * 2 ^ n ≤ 2 ^ s)
    (mvPolynomialInProof_4 : R * (h + r + n + 9) < 2 ^ Δ) : False := by
  have hc' : ∀ x y, CoreCondition (1 / (16 * card X)) (adjoinEqTop (x = y) / 2) (A x y) := by
    refine fun x y => (hc x y).mono ?_
    have hacc : (64 * r * 2 ^ n : ℚ) ≤ 2 ^ s := by exact_mod_cast acc
    rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [(by positivity : (0 : ℚ) ≤ r * 2 ^ n)]
  have key := cardLeRank_2 A ha hc'
  rw [hX, Nat.log_pow (by norm_num), show h + 1 + r + n + 8 = h + r + n + 9 by omega] at key
  have k1Impl : (2 : ℝ) ^ n ≤ A.rank * ((h + r + n + 9 : ℕ) : ℝ) := by exact_mod_cast key
  rw [hX] at hA
  push_cast at hA k1Impl
  have hg : ((R * (h + r + n + 9) : ℕ) : ℝ) < 2 ^ Δ := by exact_mod_cast mvPolynomialInProof_4
  push_cast at hg
  have k2Impl := k1Impl.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at k2Impl
  have : (2 : ℝ) ^ n * 2 ^ Δ < 2 ^ n * 2 ^ Δ := by
    calc (2 : ℝ) ^ n * 2 ^ Δ ≤ R * 2 ^ n * (h + r + n + 9) := k2Impl
      _ = 2 ^ n * (R * (h + r + n + 9)) := by ring
      _ < 2 ^ n * 2 ^ Δ := mul_lt_mul_of_pos_left hg (by positivity)
  exact lt_irrefl _ this

end
end ArithmeticProofFramework.DyadicCycleBound.PrimeCharPCondition_11
