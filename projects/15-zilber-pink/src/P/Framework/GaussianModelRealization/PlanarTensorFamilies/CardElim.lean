module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.CardLeSubmodule
public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.IocEvalIffCondition
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.SupportLeCard
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.PairMemDomUpperData

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

def cardElim_4 {C : Type} (r : CardMonoCondition C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open KroneckerMapTagTheory in
theorem cardElimBound {C C' : Type} {r : CardMonoCondition C Unit} {r' : CardMonoCondition C' Unit} {r₂ : CardMonoCondition (C × C') Unit}
    {c₀ : C} {tagInProof_10 : C'}
    (h₀ : r.ackMembership ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.ackMembership ⟨(), 0⟩ ⟨tagInProof_10, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C)
      (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2))
          (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ']
    [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    cardElim_4 r c₀ a v * cardElim_4 r' tagInProof_10 a' v' ≤
      cardElim_4 r₂ (c₀, tagInProof_10) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨Z⟩ := r₂.hcolsMatrix
  have hK : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (b : κ → Tag C) w (b' : κ' → Tag C') w',
      relToReal_2 Z.M.toMeasuredSubmoduleSystem (SubmoduleSystem.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩)) (supportLeCard Z ⟨(), 0⟩ b w b' w') =
        (r.N (fun _ => ⟨(), 0⟩) b w : ℝ) * r'.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ κ' _ _ b w b' w'
    rw [supportLeCard, eNNRealToRealGt]
    exact_mod_cast mul b w b' w'
  have hL : ∀ {κ' : Type} [Fintype κ'] (b' : κ' → Tag C') (w' : Matrix ρ' κ' ℚ),
      relToReal_2 Z.M.toMeasuredSubmoduleSystem (SubmoduleSystem.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩))
        (supportLeCard Z ⟨(), 0⟩ a v b' w' ⊓
          supportLeCard Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) b' w') =
        cardElim_4 r c₀ a v * r'.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ' _ b' w'
    have hT : Z.M.rel (supportLeCard Z ⟨(), 0⟩ a v b' w' ⊔
        supportLeCard Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) b' w')
        (SubmoduleSystem.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩)) ≠ ∞ := by
      rw [elimIdentity_22]; exact relDistinct_11 _ _ _ _
    rw [addIdentity_205 hT (leSupRightLe_3 _ _ _ _ _ _) (leSupRightLe_3 _ _ _ _ _ _) le_sup_left
      le_sup_right, elimIdentity_22, hK, hK, hK, cardIdentity_54 r, h₀, cardElim_4]
    ring
  have hd : supportLeCard Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨tagInProof_10, 0⟩)
      (1 : Matrix ρ' ρ' ℚ) =
      isUnitGtElim Z ⟨(), 0⟩ (fun _ : ρ × ρ' => ⟨(c₀, tagInProof_10), 0⟩)
        (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp [supportLeCard, Tag.mul, Matrix.one_kronecker_one]
  have h11Impl := hK (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨tagInProof_10, 0⟩)
    (1 : Matrix ρ' ρ' ℚ)
  rw [hd, eNNRealToRealGt, cardIdentity_54 r, cardIdentity_54 r', h₀, h₀'] at h11Impl
  have h4 := addBound_145 (M := Z.M.toMeasuredSubmoduleSystem) (leSupRightLe_3 Z ⟨(), 0⟩ a v a' v')
    (leSupRightLe_3 Z ⟨(), 0⟩ a v (fun _ : ρ' => ⟨tagInProof_10, 0⟩) (1 : Matrix ρ' ρ' ℚ))
    (leSupRightLe_3 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) a' v')
    (leSupRightLe_3 Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨tagInProof_10, 0⟩) 1)
    (by rw [elimIdentity_25, elimIdentity_25, elimIdentity_22]; exact relDistinct_11 _ _ _ _)
  rw [hL, hL, elimIdentity_25, elimIdentity_25, hL, hd, supportLeCard, elimIdentity_28, h11Impl, cardIdentity_54 r', h₀'] at h4
  simp only [cardElim_4, Fintype.card_prod, Nat.cast_mul] at h4 ⊢
  linarith

section powers
variable {F : Flat} (hF : F.IsPositivelyHomogeneous) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem tagLePow (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)}
    {c₀ : C} {r : CardMonoCondition C Unit}, KroneckerMapTagTheory.PairMemDomUpperData F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * cardElim_4 r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa [cardElim_4] using W.cardLeMul_4 hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, hmul⟩ := W.tagEqMul hF
    have hα := cardElimBound W.ackMembershipEqExp W.ackMembershipEqExp hmul a v a v
    have h := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    rw [pow_succ', pow_mul, pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (by rw [sq]; exact hα) _)
      h0.le).trans (h.trans_eq ?_)
    rw [sq, ← NNReal.coe_mul, ← hmul]
    congr 3
    ext i <;> simp [Tag.mul, mul_add]

private theorem cardElimLeMul {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)} {c₀ : C}
    {r : CardMonoCondition C Unit} (W : KroneckerMapTagTheory.PairMemDomUpperData F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    cardElim_4 r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  by_contra! hlt
  have hα := (NNReal.coe_nonneg _).trans_lt hlt
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (NNReal.coe_nonneg _) hα.le) ((div_lt_one hα).2 hlt)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))).eventually
    (gt_mem_nhds h0)).exists
  simp only [Function.comp_apply, div_pow] at hk
  rw [div_lt_iff₀ (pow_pos hα _)] at hk
  linarith [tagLePow hF h0 h1 k W a v]
end powers

theorem elimDistinctFilter {F : Flat} (hF : F.IsPositivelyHomogeneous) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type}
    [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, mvPolynomialMatrix (𝒜 σ)}
    (hu : IdealMembershipCondition (𝒱 : Filter S) u)
    (hb : IocEvalIffCondition F (𝒱 : Filter S) u fun (_ : Unit) σ => mvPolynomialMatrix.subInProof_9 (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).MvPolynomialLenData) {r : CardMonoCondition C Unit}
    (hr : TagMatrixCondition_3 F (A := fun z : ℕ × S => 𝒜 z.2) (isHomogeneousEqMatrix elimDistinct 𝒱 : Filter (ℕ × S)) 1 (injectiveEqAlgebraMap u)
      (fun _ z => mvPolynomialMatrix.subInProof_9 (𝒜 z.2)) r) (hc : ∀ c, r.TagMatrixCondition c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ}
    (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : KroneckerMapTagTheory.PairMemDomUpperData F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  have hle := KroneckerMapTagTheory.elimLeAdd r ⟨(), 0⟩ hc a v h0
  have key (l : ℝ) (hl : l ∈ Set.Ioo (0 : ℝ) 1) :=
    cardElimLeMul hF hl.1 hl.2 W (fun i => (⟨a i, c⟩ : Tag C)) v
  have hN := W.expIdentity_55 hF (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) a v
  generalize (r.N (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) (fun i => (⟨a i, 0⟩ : Tag C)) v : ℝ) = inlInr_2
    at hN hle ⊢
  simp only [cardElim_4, hN] at key
  rw [hN, KroneckerMapTagTheory.cardIdentity_54, W.ackMembershipEqExp, mul_one] at hle
  have hlim : Tendsto (fun l : ℝ => Real.exp (l * c) * inlInr_2) (𝓝[>] 0) (𝓝 inlInr_2) := by
    simpa using ((by fun_prop : Continuous fun l : ℝ => Real.exp (l * c) * inlInr_2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) key)
  linarith

end ArithmeticProofFramework.FlatRealization
