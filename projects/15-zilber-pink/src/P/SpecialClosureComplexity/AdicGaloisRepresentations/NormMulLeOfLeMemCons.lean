import P.SpecialClosureComplexity.AdicGaloisRepresentations.PowIdentity
import P.SpecialClosureComplexity.AdicRootDecompositions.QuotientGroupExtOfMulVecSingle

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.GaloisRepresentations.MonoCondition
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Finset
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof)
open E (canonicalHeights_3)
open SpecialClosureComplexity (MvPolynomialCardCondition_2 adjugateMatrix submoduleMatrixProjectiveVarieties aevalIdentity_2)
open AdicIndexBounds (PrImpl subalgebraInProof_2 SubsemiringDepSubringCondition existsCastSubmatrix existsIsUnitFactorial)
open AdicIndexBounds.Ab (subgroupSubalgebra)
open A (normIff normBoundInProof_3 addLeMax_4 submatrixIdentity_3 tailGt adjugateMatrixIffNorm)
open subgroupInProof_6 (instMaxInProof_2 normBoundInProof_9 normBoundInProof_8 lamGt)
section
variable {n l : ℕ} [Fact l.Prime] {u x : SubsemiringDepSubringCondition n l} {α β : subalgebraInProof_2 n} {q M : ℕ}
variable (n l) in
def intermediateFieldInProof_13 : Subgroup (SubsemiringDepSubringCondition n l) := (tailGt n l).toSubmonoid.units
theorem kkImpl : x ∈ intermediateFieldInProof_13 n l ↔ ‖x.1‖ ≤ 1 ∧ ‖x⁻¹.1‖ ≤ 1 := Submonoid.mem_units_iff _ x
def IntermediateFieldUnfoldInlCondition (u : SubsemiringDepSubringCondition n l) : Prop := ‖u.1‖ ≤ l ^ n ∧ ‖u⁻¹.1‖ ≤ l ^ n
theorem isOpenMemTarget (h : ‖x.1 - 1‖ < 1) : x ∈ intermediateFieldInProof_13 n l := let ⟨_, a, b, c⟩ := unfoldInl h; kkImpl.2 ⟨b, Units.inv_eq_of_mul_eq_one_right a ▸ c⟩
theorem normLeR_4 (h : IntermediateFieldUnfoldInlCondition u) {X : FlipCondition n ℚ_[l]} {r : ℝ} (e : ‖X‖ ≤ ‖(l : ℚ_[l])‖ ^ (2 * n) * r) : ‖u⁻¹.1 * X * u.1‖ ≤ r := by
  refine (norm_mul_le_of_le (norm_mul_le_of_le h.2 e) h.1).trans_eq ?_
  rw [Padic.norm_p, inv_pow, mul_right_comm, ← pow_add, ← two_mul, mul_inv_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero))]
theorem mulMemIntermediateField (h : IntermediateFieldUnfoldInlCondition u) (d : l ^ (2 * n + 1) ∣ M) (e : ‖x.1 - 1‖ ≤ ‖(M : ℚ_[l])‖) : u⁻¹ * x * u ∈ intermediateFieldInProof_13 n l := isOpenMemTarget (by
  have := (normLeR_4 h ((e.trans (normBoundInProof_9 d)).trans_eq (pow_succ _ _))).trans_lt residueIffSub
  rwa [mul_sub, sub_mul, mul_one, Units.inv_mul] at this)
theorem algebraMapMemV {y : SubsemiringDepSubringCondition n l} (h : x ∈ intermediateFieldInProof_13 n l) {r : ℝ} (e : ‖(x * y).1‖ ≤ r) : ‖y.1‖ ≤ r := by simpa using (nlImpl (kkImpl.1 h).2 _).trans e
theorem normLeR {y : SubsemiringDepSubringCondition n l} (h : x ∈ intermediateFieldInProof_13 n l) {r : ℝ} (e : ‖(y * x).1‖ ≤ r) : ‖y.1‖ ≤ r := by
  have := (finrankEqProd (kkImpl.1 h).2 _).trans e
  rwa [← Units.val_mul, mul_inv_cancel_right] at this
theorem canonicalHeightsIdentity_7 (c : ℕ) (X : FlipCondition n ℚ) : ‖(canonicalHeights_3 ((c : ℚ) • X) : FlipCondition n ℚ_[l])‖ = ‖(c : ℚ_[l])‖ * ‖(canonicalHeights_3 X : FlipCondition n ℚ_[l])‖ := by
  rw [← norm_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]; exact congrArg _ (map_nsmul (idealEqFinrank ℚ_[l]) _ _)
theorem canonicalHeightsIdentity_6 (α : subalgebraInProof_2 n) (X : FlipCondition n ℚ) : canonicalHeights_3 (α⁻¹.1 * X * α.1) = (existsCastSubmatrix l α)⁻¹.1 * canonicalHeights_3 X * (existsCastSubmatrix l α).1 :=
  (map_mul (idealEqFinrank ℚ_[l]) (α⁻¹.1 * X) α.1).trans (congrArg (· * (existsCastSubmatrix l α).1) (map_mul (idealEqFinrank ℚ_[l]) α⁻¹.1 X))
theorem instValuationSubringMax {A : FlipCondition n ℤ} (e : (q : ℚ) • (α.1 - 1) = (M : ℚ) • isAlgebraicIff A) (d : ¬ l ∣ q) : ‖(existsCastSubmatrix l α).1 - 1‖ ≤ ‖(M : ℚ_[l])‖ := by
  have := canonicalHeightsIdentity_7 (l := l) q (α.1 - 1)
  rw [e, canonicalHeightsIdentity_7, subgroupInProof_6.valuationEqOne_17 d, one_mul] at this
  rw [show (existsCastSubmatrix l α).1 - 1 = canonicalHeights_3 (α.1 - 1) from ((map_sub (idealEqFinrank ℚ_[l]) _ _).trans (congrArg _ (map_one _))).symm, ← this]
  exact mul_le_of_le_one_right (norm_nonneg _) (instMaxInProof_2 A)
theorem intermediateFieldMembership_2 (h : MvPolynomialIsHomogeneousCondition_2 q α.1) (d : ¬ l ∣ q) : existsCastSubmatrix l α ∈ intermediateFieldInProof_13 n l := by
  obtain ⟨-, -, A, B, a, b⟩ := h
  have a' := instMaxInProof_2 (l := l) A
  have b' := instMaxInProof_2 (l := l) B
  rw [← coe_units_inv] at b
  simp only [a, b, canonicalHeightsIdentity_7, subgroupInProof_6.valuationEqOne_17 d, one_mul] at a' b'
  exact kkImpl.2 ⟨a', b'⟩
theorem derivationInProof_15 (h : MvPolynomialIsHomogeneousCondition_2 q α.1) (h' : MvPolynomialIsHomogeneousCondition_2 M β.1) : MvPolynomialIsHomogeneousCondition_2 (q * M) (α * β).1 := by
  obtain ⟨p, -, A, B, a, b⟩ := h
  obtain ⟨p', -, A', B', a', b'⟩ := h'
  have z : ∀ A B : FlipCondition n ℤ, isAlgebraicIff (A * B) = isAlgebraicIff A * isAlgebraicIff B := map_mul (adjoinEqA ℚ)
  exact ⟨Nat.mul_pos p p', (α * β).det_ne_zero, A * A', B' * B, by rw [z, a, a', smul_mul_smul_comm, Nat.cast_mul, Units.val_mul],
    by rw [z, b, b', smul_mul_smul_comm, Nat.cast_mul, Units.val_mul, Matrix.mul_inv_rev, mul_comm]⟩
theorem xIdentity_58 {X : FlipCondition n ℚ} (h : ∀ l : PrImpl, ‖(canonicalHeights_3 X : FlipCondition n ℚ_[l])‖ ≤ 1) : ∃ A, isAlgebraicIff A = X :=
  ⟨of fun i j => (X i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun p a =>
    haveI := Fact.mk a; a.coprime_iff_not_dvd.1 (AdicIndexBounds.NormNatCastEqOneIffPadicTheory.denCoprime ((normLeHouse zero_le_one).1 (h ⟨p, a⟩) i j)))⟩
theorem matrixEqRowCoordinates {p : ℕ} {w : ℕ → memPts n} {W W' : FlipCondition n ℚ_[l]} (h : expAevalIdentity p w W) (h' : expAevalIdentity p w W') (pp : p.Prime) (p3Impl : 3 < p) (ne : l ≠ p) : W = W' :=
  eq_of_forall_dist_le fun ε e => by
    obtain ⟨j, hj⟩ := (evalEqZero_8 (l := l) 1 e).exists
    have lv := subgroupInProof_6.subringInProof_30 pp p3Impl fun d : p ∣ l ^ j => ne ((Nat.prime_dvd_prime_iff_eq pp Fact.out).1 (pp.dvd_of_dvd_pow d)).symm
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right _ _ (canonicalHeights_3 (isAlgebraicIff (w (3 * l ^ j)).1))]
    exact ((submatrixIdentity_3 ((normIff (norm_nonneg _)).1 (h _ lv)) ((normIff (norm_nonneg _)).1 (h' _ lv))).trans (normBoundInProof_9 (dvd_mul_left _ _))).trans
      (by rw [mul_one] at hj; exact hj.le)
end
theorem isRelPrimeBind {l : PrImpl} {T : Finset PrImpl} (h : l ∉ T) (k : ℕ) : (∏ a ∈ T, a.1 ^ k).Coprime l :=
  Nat.Coprime.prod_left fun a m => ((Nat.coprime_primes a.2 l.2).2 fun e => h (Subtype.ext e ▸ m)).pow_left k
variable {n : ℕ} (𝒢 : Submonoid (subalgebraInProof_2 n)) (u : ∀ l : PrImpl, SubsemiringDepSubringCondition n l) (T : Finset PrImpl)
theorem linearIndependentIdentity (h : ∀ l ∈ T, IntermediateFieldUnfoldInlCondition (u l) ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, (u l)⁻¹ * existsCastSubmatrix l α ∈ intermediateFieldInProof_13 n l ∧
      ∀ l' : PrImpl, l' ≠ l → existsCastSubmatrix l' α ∈ intermediateFieldInProof_13 n l' ∧ ‖(existsCastSubmatrix l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) :
    ∃ g ∈ 𝒢, ∀ l, (l ∈ T → (u l)⁻¹ * existsCastSubmatrix l g ∈ intermediateFieldInProof_13 n l) ∧ (l ∉ T → existsCastSubmatrix l g ∈ intermediateFieldInProof_13 n l) := by
  induction T using Finset.cons_induction with
  | empty => exact ⟨1, one_mem _, fun l => ⟨by simp, fun _ => by rw [map_one]; exact one_mem _⟩⟩
  | cons l T m i =>
    obtain ⟨g, g1, g2⟩ := i fun a b => h a (mem_cons_of_mem b)
    obtain ⟨α, a1, a2, a3⟩ := (h l (mem_cons_self _ _)).2 _ (prod_pos fun a _ => pow_pos a.2.pos _) (isRelPrimeBind m (2 * n + 1))
    refine ⟨α * g, mul_mem a1 g1, fun a => ⟨fun b => ?_, fun b => ?_⟩⟩ <;> rw [map_mul]
    · rcases mem_cons.1 b with rfl | c
      · rw [← mul_assoc]; exact mul_mem a2 ((g2 a).2 m)
      · simpa [mul_assoc] using mul_mem (mulMemIntermediateField (h a b).1 (dvd_prod_of_mem (fun a : PrImpl => a.1 ^ (2 * n + 1)) c) (a3 a fun e => m (e ▸ c)).2) ((g2 a).1 c)
    · rw [mem_cons, not_or] at b
      exact mul_mem (a3 a b.1).1 ((g2 a).2 b.2)
theorem lNeCard (h : ∀ l ∈ T, ∃ s ∈ 𝒢, ¬ ‖((u l)⁻¹ * existsCastSubmatrix l s * u l).1‖ ≤ 1 ∧ ∀ a ∈ T, a ≠ l → (u a)⁻¹ * existsCastSubmatrix a s * u a ∈ intermediateFieldInProof_13 n a) (J : Finset PrImpl) :
    J ⊆ T → ∃ t ∈ 𝒢, ∀ l ∈ T, (l ∉ J → (u l)⁻¹ * existsCastSubmatrix l t * u l ∈ intermediateFieldInProof_13 n l) ∧ (l ∈ J → ¬ ‖((u l)⁻¹ * existsCastSubmatrix l t * u l).1‖ ≤ 1) := by
  induction J using Finset.cons_induction with
  | empty => exact fun _ => ⟨1, one_mem _, fun l _ => ⟨by simp, by simp⟩⟩
  | cons l J m i =>
    intro e
    obtain ⟨t, t1, t2⟩ := i ((subset_cons m).trans e)
    obtain ⟨s, s1, s2, s3Impl⟩ := h l (e (mem_cons_self _ _))
    refine ⟨s * t, mul_mem s1 t1, fun a b => ?_⟩
    rw [show (u a)⁻¹ * existsCastSubmatrix a (s * t) * u a = (u a)⁻¹ * existsCastSubmatrix a s * u a * ((u a)⁻¹ * existsCastSubmatrix a t * u a) by simp [mul_assoc], mem_cons, not_or]
    refine ⟨fun c => mul_mem (s3Impl a b c.1) ((t2 a b).1 c.2), ?_⟩
    rintro (rfl | c) k
    · exact s2 (normLeR ((t2 a b).1 m) k)
    · exact (t2 a b).2 c (algebraMapMemV (s3Impl a b fun e => m (e ▸ c)) k)
end PureShimura.GaloisRepresentations.MonoCondition
