import P.MumfordTateHeights.ThetaFunctions.ExtendScalarsMemNonunitsIffOr
import P.MumfordTateHeights.ThetaValueBounds.AffineHeightEqLogHeight
import P.IntegralShimuraModels.HeckeFrobenius.IsAlgebraic

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.hPowIdentity_8
open Matrix SiegelModularVarieties OptimalSubvarieties.ThetaValueBounds OptimalSubvarieties.ThetaValueBounds.I
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl submoduleField)
open ThetaFunctions (finrankIdentity toSubmoduleInProof subringInProof_7)
variable {g r : ℕ}

def SubringLamCondition {κ : Type} [Fintype κ] (k : snocLast) (Z : κ → ℂ) (a b : ℕ) (x : ℂ) : Prop := x ∈ k ∧
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, MatrixSubmoduleArithmeticAction ν t → ν x ≤ t ^ a * dNotMemAdjoin ν Z ^ b
section
variable {κ : Type} [Fintype κ] {k : snocLast} {Z : κ → ℂ} {a a' b b' : ℕ} {x y : ℂ}
lemma SubringLamCondition.mul (h : SubringLamCondition k Z a b x) (h' : SubringLamCondition k Z a' b' y) : SubringLamCondition k Z (a + a') (b + b') (x * y) :=
  ⟨mul_mem h.1 h'.1, fun Γ _ ν t p => by
    rw [map_mul, pow_add, pow_add, mul_mul_mul_comm]; exact mul_le_mul' (h.2 Γ ν t p) (h'.2 Γ ν t p)⟩
lemma SubringLamCondition.pNeNatDegree {n : ℕ} (n0 : n ≠ 0) (hk : ex (1 / n) ∈ k) (e : x ^ n = 1) (h : SubringLamCondition k Z a b y) : SubringLamCondition k Z a b (x * y) := by
  have : NeZero n := ⟨n0⟩
  obtain ⟨i, -, rfl⟩ := (SiegelModularVarieties.hPowIdentity_8.isPrimitiveRoot n0).eq_pow_of_pow_eq_one e
  exact ⟨mul_mem (pow_mem hk i) h.1, fun Γ _ ν t p => by rw [map_mul, oneIdentity_103 ν n0 e, one_mul]; exact h.2 Γ ν t p⟩
lemma SubringLamCondition.up (h : SubringLamCondition k Z a b x) (le : a ≤ a') : SubringLamCondition k Z a' b x :=
  ⟨h.1, fun Γ _ ν t p => (h.2 Γ ν t p).trans (mul_le_mul' (pow_le_pow_right₀ p.1 le) le_rfl)⟩
lemma SubringLamCondition.mprInProof {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, SubringLamCondition k Z a b (f i)) :
    SubringLamCondition k Z (a + s.card) b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun Γ _ ν t p => by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine ⟨add_mem (h i).1 ih.1, fun Γ _ ν t p => (p.2 _ _).trans ?_⟩
    rw [← add_assoc, pow_succ', mul_assoc]
    exact mul_le_mul' le_rfl (max_le (((h i).up (Nat.le_add_right _ _)).2 Γ ν t p) (ih.2 Γ ν t p))
lemma SubringLamCondition.inlMemInr {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, SubringLamCondition k Z a b (f i)) :
    SubringLamCondition k Z (s.card * a) (s.card * b) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun Γ _ ν t p => by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_one_mul, add_one_mul, mul_comm (f i)]
    exact ih.mul (h i)
lemma addBound_220 (h1 : PolynomialMonicCondition) (hZImpl : AlgImpl Z) {κ' : Type} [Fintype κ'] {x : κ' → ℂ} {s : ℂ} (s0 : s ≠ 0) (x0 : x ≠ 0)
    (h : ∀ i, SubringLamCondition k Z a b (s * x i)) : SubmoduleMatrixCondition k x ∧ sInfAlg x ≤ b * sInfAlg Z + a := by
  refine ⟨fun i j => by rw [← mul_div_mul_left _ _ s0]; exact div_mem (h i).1 (h j).1, ?_⟩
  obtain ⟨i, -⟩ := Function.ne_iff.1 (xDistinct_2 hZImpl).1
  have : Nonempty κ := ⟨i⟩
  obtain ⟨z1Impl, z2Impl⟩ := (h1.2.1 κ Z hZImpl).2 b
  obtain ⟨a1, a2⟩ := (h1.1 κ' κ (s • x) (Z ^ b) a fun Γ _ ν t p => logBound_23 fun i => by
    rw [powLeTotalDegree]; exact (h i).2 Γ ν t p).2 z1Impl (smul_ne_zero s0 x0)
  have := ((h1.2.1 κ' _ a1).1 s⁻¹ (inv_ne_zero s0)).2
  rw [inv_smul_smul₀ s0] at this
  rw [this, ← z2Impl]; exact a2
lemma algInProof_2 (h0 : submoduleField) [FiniteDimensional ℚ k] {v : κ → ℂ} (v0 : v ≠ 0) (h : SubmoduleMatrixCondition k v) : AlgImpl v ∧ AlgImpl (rtImpl v) := by
  refine ⟨(h0.1 κ v).2.1.2 ⟨v0, fun i j => EffectiveLieBounds.vanishingIdealIff k (h i j)⟩, (h0.1 _ _).2.1.2 ⟨?_, fun i j =>
    EffectiveLieBounds.vanishingIdealIff k (div_mem (h i.1 i.2) (h j.1 j.2))⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
  exact Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩
lemma valueNonneg_117 (h0 : submoduleField) {v : κ → ℂ} (h : AlgImpl v) : 0 ≤ sInfAlg v := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, b⟩ := (h0.1 κ v).1 t ht
  exact a ▸ b
lemma cardBound_123 (h0 : submoduleField) (h1 : PolynomialMonicCondition) {v : κ → ℂ} (h : AlgImpl v) (h' : AlgImpl (rtImpl v)) : sInfAlg (rtImpl v) ≤ Fintype.card κ * sInfAlg v := by
  classical
  let s := Finset.univ.filter fun i => v i ≠ 0
  have := (addBound_220 (k := ⊤) (a := 0) (b := s.card) h1 h (s := ∏ i ∈ s, v i)
    (Finset.prod_ne_zero_iff.2 fun i hi => (Finset.mem_filter.1 hi).2) (xDistinct_2 h').1 fun p => ⟨trivial, fun Γ _ ν t _ => by
      by_cases c : v p.2 = 0
      · simp [rtImpl, c]
      have m : p.2 ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩
      rw [rtImpl, ← Finset.prod_erase_mul s v m, mul_assoc, mul_div_cancel₀ _ c, pow_zero, one_mul,
        ← Finset.card_erase_add_one m, pow_succ, map_mul, map_prod]
      exact mul_le_mul' (Finset.prod_le_pow_card _ _ _ fun i _ => leCiSupFiniteRangeLe ν v i) (leCiSupFiniteRangeLe ν v _)⟩).2
  rw [Nat.cast_zero, add_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) (valueNonneg_117 h0 h))
end

def coeffEqSign (x y : idealMvPowerSeries_2 g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
lemma addIdentity_515 (x y z : idealMvPowerSeries_2 g → ℝ) : coeffEqSign (x + y) z = coeffEqSign x z + coeffEqSign y z := by simp [coeffEqSign, add_dotProduct]
lemma addIdentity_431 (x y z : idealMvPowerSeries_2 g → ℝ) : coeffEqSign x (y + z) = coeffEqSign x y + coeffEqSign x z := by simp [coeffEqSign, mulVec_add, dotProduct_add]
lemma dotProductMulVecMulVecTransposeEq_3 (x y : idealMvPowerSeries_2 g → ℝ) : coeffEqSign y x = -coeffEqSign x y := by
  rw [coeffEqSign, coeffEqSign, dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
lemma castInProof_33 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
lemma subringIdentityEqInr (x y : idealMvPowerSeries_2 g → ℝ) : ThetaFunctions.subringIdentity (-J (Fin g) ℤ) x y = -coeffEqSign x y := by
  rw [ThetaFunctions.subringIdentity, coeffEqSign, Matrix.map_neg _ Int.cast_neg, castInProof_33, neg_mulVec, dotProduct_neg]
lemma iioIdentity (τ : Pt g) (x y : idealMvPowerSeries_2 g → ℝ) : valuationStrictBound_2 τ x y = ex ((-coeffEqSign x y / 2 : ℝ) : ℂ) * MumfordTateBounds.intermediateFieldInProof_9 τ (x + y) := by
  rw [valuationStrictBound_2]; push_cast; rfl
lemma rangeLeCard_2 (τ : Pt g) (x y : idealMvPowerSeries_2 g → ℝ) : subringInProof_7 (-J (Fin g) ℤ) x (MumfordTateBounds.intermediateFieldInProof_9 τ) y = valuationStrictBound_2 τ x y := by
  rw [iioIdentity, subringInProof_7, subringIdentityEqInr, add_comm]; rfl
lemma residueIdentity {x : ℂ} {N : ℕ} (a : ℤ) (e : x ^ N = 1) : (x ^ a) ^ N = 1 := by
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, e, _root_.one_zpow]
lemma finrankIdentityEqOne {N : ℕ} (inlInr_2 : N ≠ 0) (a b : idealMvPowerSeries_2 g → ℤ) : ex ((-coeffEqSign (finrankIdentity N a) (finrankIdentity N b) / 2 : ℝ) : ℂ) ^ (2 * N ^ 2) = 1 := by
  have := subringIdentityEqExp (-J (Fin g) ℤ) N a b
  rw [subringIdentityEqInr] at this
  change ThetaFunctions.eeImpl _ ^ _ = 1
  rw [this]
  exact residueIdentity _ (Complex.isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)).pow_eq_one
def castIdentity (S : Pt r) (m : Fin r → ℤ) : ℂ := (fun j => (m j : ℂ)) ⬝ᵥ S *ᵥ fun j => (m j : ℂ)
lemma castIdentityIdentity (S S' : Pt r) (m : Fin r → ℤ) : castIdentity (S + S') m = castIdentity S m + castIdentity S' m := by
  rw [castIdentity, add_mulVec, dotProduct_add]; rfl
lemma castIdentityEqToSubmodule (S : subalgebraInProof_3 r ℝ) (m : Fin r → ℤ) : castIdentity (matrixInProof_12 S) m = ((toSubmoduleInProof m ⬝ᵥ S *ᵥ toSubmoduleInProof m : ℝ) : ℂ) := by
  simp [castIdentity, matrixInProof_12, toSubmoduleInProof, dotProduct, mulVec]
lemma mulIdentity_371 (b v : OptimalSubvarieties.subringInProof_9 g r ℝ) (m : Fin r → ℝ) : m ⬝ᵥ (bᵀ * J (Fin g) ℝ * v) *ᵥ m = coeffEqSign (b *ᵥ m) (v *ᵥ m) := by
  rw [coeffEqSign, ← vecMul_transpose b m, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
lemma smulMulVecDotProductSmulEq (b v : OptimalSubvarieties.subringInProof_9 g r ℝ) (m : Fin r → ℝ) : m ⬝ᵥ ((2 : ℝ)⁻¹ • bkImpl b v) *ᵥ m = -coeffEqSign (b *ᵥ m) (v *ᵥ m) := by
  rw [smul_mulVec, dotProduct_smul, bkImpl, sub_mulVec, dotProduct_sub, mulIdentity_371, mulIdentity_371, dotProductMulVecMulVecTransposeEq_3, smul_eq_mul]; ring
lemma toSubmoduleIdentity (τ : Pt g) (x : idealMvPowerSeries_2 g → ℝ) (b v : OptimalSubvarieties.subringInProof_9 g r ℝ) (s : Pt r) (m : Fin r → ℤ) :
    valuationStrictBound_2 τ x ((v + b) *ᵥ toSubmoduleInProof m) * ex (castIdentity (s + matrixInProof_12 ((2 : ℝ)⁻¹ • bkImpl b v)) m / 2) =
      ex ((-coeffEqSign x (b *ᵥ toSubmoduleInProof m) / 2 : ℝ) : ℂ) * (valuationStrictBound_2 τ (x + b *ᵥ toSubmoduleInProof m) (v *ᵥ toSubmoduleInProof m) * ex (castIdentity s m / 2)) := by
  rw [iioIdentity, iioIdentity, add_mulVec, castIdentityIdentity, castIdentityEqToSubmodule, smulMulVecDotProductSmulEq, addIdentity_431, addIdentity_515, add_comm (v *ᵥ toSubmoduleInProof m), ← add_assoc,
    mul_right_comm, ← SiegelModularVarieties.hPowIdentity_8.addEqMul, mul_right_comm (ex _) (MumfordTateBounds.intermediateFieldInProof_9 _ _), ← mul_assoc, ← SiegelModularVarieties.hPowIdentity_8.addEqMul, ← SiegelModularVarieties.hPowIdentity_8.addEqMul]
  congr 2; push_cast; ring
lemma finrankIdentityEqMatrix {κ : Type} [Fintype κ] {D : ℕ} (A : Matrix (idealMvPowerSeries_2 g) κ ℤ) {B : Matrix (idealMvPowerSeries_2 g) κ ℝ}
    (h : ∀ i j, B i j = A i j / D) (N : ℕ) (a : κ → ℤ) : B *ᵥ finrankIdentity N a = finrankIdentity (D * N) (A *ᵥ a) := by
  ext i
  simp only [mulVec, dotProduct, finrankIdentity, h, Int.cast_sum, Int.cast_mul, Nat.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => div_mul_div_comm _ _ _ _
lemma finrankIdentityIdentity_12 {N N' : ℕ} (h : N ∣ N') (h0 : N' ≠ 0) (a : idealMvPowerSeries_2 g → ℤ) : ∃ a', finrankIdentity N a = finrankIdentity N' a' := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q • a, by rw [mul_comm, finrankIdentityIdentity (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0))]⟩

def DepSubMembershipFinDepData (g M : ℕ) : Prop := 0 < M ∧ ∀ r, (∀ T ∈ detEqUniv g r, co M T ≠ 0) ∧ ∃ c C : ℕ, ∀ (T : Pt (g + r)) k, EffectiveLieBounds.polynomialInProof_3 M T k →
  ∀ (N n : ℕ) (𝓜 : Finset (Fin r → ℤ)), 0 < N → (∀ m ∈ 𝓜, ∑ j, |m j| ≤ n) →
    ∃ (k' : snocLast) (κ : Type) (_ : Fintype κ) (Z : κ → ℂ) (ϑ : ℂ), ϑ ≠ 0 ∧ FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧ AlgImpl Z ∧
      sInfAlg Z ≤ C + sInfAlg (rtImpl (co M T)) ∧ ∀ x, ∀ m ∈ 𝓜, SubringLamCondition k' Z (c * (n ^ 2 + 1)) (c * (n ^ 2 + 1)) (polynomialMvPolynomial_3 T (finrankIdentity N x) m / ϑ)
lemma valuationBound_9 (E : Ext) (h0 : submoduleField) (h1 : PolynomialMonicCondition) (addLePow : SubmoduleSubmonoidMatrixCondition) (smImpl : EffectiveLieBounds.SubmoduleCondition_56) (dg : NumberFieldFiniteDimensional) (g : ℕ) : PrimesPminLogPminData (DepSubMembershipFinDepData g) := by
  refine EffectiveLieBounds.supportedBound (EffectiveLieBounds.dvdMulRightDvdMulLeftGt (E.b.2.2.2.1 g) (smImpl g)) fun M M0 ⟨⟨c₁, 𝒯, G⟩, smImpl⟩ => ⟨M0, fun r => ?_⟩
  have off := (E.b.2.2.2.2.1 g r M c₁ 𝒯 G).off
  have ne : ∀ T ∈ detEqUniv g r, co M T ≠ 0 := fun T hT => ((off T hT).2 none).elim fun c hc => Function.ne_iff.2 ⟨_, hc⟩
  obtain ⟨e, he⟩ := addLePow g
  obtain ⟨c, hc⟩ := dg g r M M0
  obtain ⟨C, hC⟩ := exists_nat_ge (sInfAlg ![(1 : ℂ), 1 / 2])
  refine ⟨ne, e + c, C, fun T k mulIdentity_5 N n 𝓜 inlInr_2 hm => ?_⟩
  have := mulIdentity_5.2.1
  have := EffectiveLieBounds.existsNumberFieldFinrank k
  obtain ⟨c₀, n0⟩ := (off T mulIdentity_5.1).2 none
  have one : rtImpl (co M T) ((none, c₀), (none, c₀)) = 1 := div_self n0
  rw [(((E.b.2.1 g r).1 T mulIdentity_5.1).2.2.2 M (none, c₀)).2] at n0
  obtain ⟨k', fd, le, derivationMvPolynomial, z, hvImpl⟩ := hc T k N 𝓜 inlInr_2 fun σ f => smImpl r T k σ mulIdentity_5 f
  have a2 : AlgImpl ![(1 : ℂ), 1 / 2] := (algInProof_2 (k := k) h0 (Function.ne_iff.2 ⟨0, by simp⟩) fun i j =>
    div_mem (by fin_cases i <;> simp) (by fin_cases j <;> simp)).1
  obtain ⟨z1Impl, z2Impl⟩ := h1.2.2 _ _ _ _ a2 (algInProof_2 h0 (ne T mulIdentity_5.1) mulIdentity_5.2.2.2).2
  refine ⟨k', _, inferInstance, _, _, n0, fd, le,
    derivationMvPolynomial.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))), z, z1Impl, by rw [z2Impl]; linarith,
    fun x m h => ⟨hvImpl c₀ x m h, fun Γ _ ν t p => ?_⟩⟩
  have : Nonempty (Fin 2 × elimAddCases g r M × elimAddCases g r M) := ⟨0, (none, c₀), (none, c₀)⟩
  have b := (leCiSupFiniteRangeLe ν _ 0).trans (he r M G.maxIdentity.2.1 M0 T mulIdentity_5.1 c₀ n0 N n x m inlInr_2 (hm m h) Γ ν t p)
  rw [powLeTotalDegree] at b
  have l := Nat.mul_le_mul_right (n ^ 2 + 1) (Nat.le_add_right e c)
  exact b.trans (mul_le_mul' (pow_le_pow_right₀ p.1 l) (pow_le_pow_right₀
    (le_trans (by simp [one]) (leCiSupFiniteRangeLe ν _ (0, (none, c₀), (none, c₀)))) l))

end OptimalSubvarieties.hPowIdentity_8
