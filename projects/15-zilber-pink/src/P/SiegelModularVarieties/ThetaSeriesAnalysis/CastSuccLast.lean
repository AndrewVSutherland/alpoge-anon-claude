import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymLastCases
import P.SiegelModularVarieties.ThetaSeriesAnalysis.MvPolynomialEqDet
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ElimEqMonomial
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ExpSym

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.C.SubmoduleCardCondition_2
open SiegelModularVarieties Matrix Complex SiegelModularVarieties.ThetaGaloisAction SiegelOptimalBounds.P
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym submoduleInProof_11)
open SiegelOptimalBounds.P.M (comapIffValuation mvPolynomialEqDet canonicalHeights_3 canonicalHeightsEqSym expIdentity_53 summableGtExp)
open Fin (last)
variable {g : ℕ}

def isUnitEqMul {α : Type} (n : Fin g → α) (k : α) : Fin (g + 1) → α := Fin.snoc (α := fun _ => α) n k
theorem lastEqK {α : Type} (n : Fin g → α) (k : α) : isUnitEqMul n k (last g) = k := Fin.snoc_last ..
theorem castSuccIdentity_15 {α : Type} (n : Fin g → α) (k : α) (i : Fin g) : isUnitEqMul n k i.castSucc = n i := Fin.snoc_castSucc ..

theorem symEqCastSucc (mvPolynomialEqT : CardAlgOfSizeCondition) (τ : submoduleInProof_9 g) (z : expSym g) (w : ℂ) (u : expSym (g + 1)) : u ⬝ᵥ sym (natDegreeEqQ τ z w) *ᵥ u =
    (fun i => u i.castSucc) ⬝ᵥ sym τ *ᵥ (fun i => u i.castSucc) + 2 * u (last g) * ((fun i => u i.castSucc) ⬝ᵥ z) +
      u (last g) ^ 2 * w := by
  obtain ⟨e1, e2⟩ := (mvPolynomialEqT g τ z w 0).1
  have k1Impl : ∑ i, u i.castSucc * (z i * u (last g)) = u (last g) * ∑ i, u i.castSucc * z i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have k2Impl : ∑ i, z i * u i.castSucc = ∑ i, u i.castSucc * z i := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, e1, e2, mul_add, Finset.sum_add_distrib]
  rw [k1Impl, k2Impl]; ring

theorem mulIdentity_1205 (Λ : ℕ) (a : Fin g → ℝ) {b b' : Fin g → ℝ} {w : expSym g}
    (h : ∀ j, 2 * Real.pi * I * b' j = 2 * Real.pi * I * b j + w j) (F : expSym g → ℂ) (v : submoduleInProof_9 g) :
    smImpl Λ a b' F v = smImpl Λ a b (fun u => F u * ez w u) v := by
  rw [expIdentity_53, expIdentity_53]
  refine tsum_congr fun n => ?_
  generalize comapIffValuation (mvPolynomialEqDet Λ a n) = u
  rw [mul_assoc (F u) (ez w u), ez, ex, ex, ← exp_add]
  congr 3
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by linear_combination u j * h j

def jjImpl (Λ : ℕ) (k : ℤ) (n : Fin (g + 1) → ℤ) : ℕ := ((Λ : ℤ) ^ 2 * (n (last g) ^ 2 - k ^ 2)).toNat
def matrixInProof_9 (Λ : ℕ) (A B : Fin (g + 1) → ℝ) (G : expSym (g + 1) → ℂ) (k : ℤ) (p : submoduleInProof_9 (g + 1) × ℂ) : ℂ :=
  ∑' n, G (comapIffValuation (mvPolynomialEqDet Λ A n)) * ex (comapIffValuation (mvPolynomialEqDet Λ A n) ⬝ᵥ comapIffValuation B) * exp (canonicalHeights_3 (comapIffValuation (mvPolynomialEqDet Λ A n)) p.1) * p.2 ^ jjImpl Λ k n

section
variable (mvPolynomialEqT : CardAlgOfSizeCondition) {Λ : ℕ} {A : Fin (g + 1) → ℝ} (hA : A (last g) = 0)
include hA
theorem lastIdentity_18 (n : Fin (g + 1) → ℤ) : comapIffValuation (mvPolynomialEqDet Λ A n) (last g) = Λ * n (last g) := by simp [comapIffValuation, mvPolynomialEqDet, hA]
include mvPolynomialEqT
theorem term {k : ℤ} {n : Fin (g + 1) → ℤ} (h : n (last g) = k ∨ k ^ 2 < n (last g) ^ 2) (τ : submoduleInProof_9 g) (z : expSym g) (w : ℂ) (l : ℝ) :
    exp (canonicalHeights_3 (comapIffValuation (mvPolynomialEqDet Λ A n)) (natDegreeEqQ τ z w)) * (Real.exp (-(Real.pi * l)) : ℂ) ^ jjImpl Λ k n =
      Real.exp (Real.pi * l * (Λ * k) ^ 2) * exp (canonicalHeights_3 (comapIffValuation (mvPolynomialEqDet Λ A n)) (natDegreeEqQ τ z (w + l * I))) := by
  have e : ((jjImpl Λ k n : ℕ) : ℤ) = (Λ : ℤ) ^ 2 * (n (last g) ^ 2 - k ^ 2) :=
    Int.toNat_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 (h.elim (fun e => by rw [e]) le_of_lt)))
  have e' : ((jjImpl Λ k n : ℕ) : ℂ) = (Λ : ℂ) ^ 2 * (n (last g) ^ 2 - k ^ 2) := by exact_mod_cast e
  rw [ofReal_exp, ofReal_exp, ← exp_nat_mul, ← exp_add, ← exp_add, canonicalHeightsEqSym, canonicalHeightsEqSym, symEqCastSucc mvPolynomialEqT, symEqCastSucc mvPolynomialEqT, lastIdentity_18 hA, e']
  congr 1
  generalize (fun i : Fin g => comapIffValuation (mvPolynomialEqDet Λ A n) i.castSucc) = u
  push_cast
  linear_combination (-(Real.pi * l * Λ ^ 2 * n (last g) ^ 2) : ℂ) * I_sq
variable (B : Fin (g + 1) → ℝ) {G : expSym (g + 1) → ℂ} {k : ℤ}
  (hG : ∀ n, G (comapIffValuation (mvPolynomialEqDet Λ A n)) ≠ 0 → n (last g) = k ∨ k ^ 2 < n (last g) ^ 2) (τ : submoduleInProof_9 g) (z : expSym g) (w : ℂ)
include hG
theorem matrixEqExp_3 (l : ℝ) : matrixInProof_9 Λ A B G k (natDegreeEqQ τ z w, Real.exp (-(Real.pi * l))) =
    Real.exp (Real.pi * l * (Λ * k) ^ 2) * smImpl Λ A B G (natDegreeEqQ τ z (w + l * I)) := by
  rw [matrixInProof_9, expIdentity_53, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases h : G (comapIffValuation (mvPolynomialEqDet Λ A n)) = 0
  · simp only [h, zero_mul, mul_zero]
  · rw [mul_assoc, term mvPolynomialEqT hA (hG n h), mul_left_comm]
theorem contDiffAtMatrix (qs : IntermediateFieldCondition) (hΛ : 0 < Λ) (t : ExpExpSymCondition G) {l : ℝ} (hvImpl : natDegreeEqQ τ z (w + l * I) ∈ submoduleInProof_11 (g + 1)) :
    ContDiffAt ℂ 1 (matrixInProof_9 Λ A B G k) (natDegreeEqQ τ z w, 0) := by
  obtain ⟨r, hr, s⟩ := summableGtExp A B hΛ t hvImpl
  refine qs _ _ _ _ _ _ r _ hr (Real.exp_pos (-(Real.pi * l)))
    ((s.mul_left (Real.exp (Real.pi * l * (Λ * k) ^ 2))).congr fun n => ?_)
  by_cases h : G (comapIffValuation (mvPolynomialEqDet Λ A n)) = 0
  · simp only [h, zero_mul, mul_zero, norm_zero]
  · have e := congrArg norm (term mvPolynomialEqT (Λ := Λ) hA (hG n h) τ z w l)
    rw [norm_mul, norm_mul, norm_pow, norm_exp, norm_exp, norm_real, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le] at e
    rw [Real.exp_add, Real.exp_add]
    linear_combination (-(‖G (comapIffValuation (mvPolynomialEqDet Λ A n)) * ex (comapIffValuation (mvPolynomialEqDet Λ A n) ⬝ᵥ comapIffValuation B)‖ * Real.exp (r * ‖canonicalHeights_3 (comapIffValuation (mvPolynomialEqDet Λ A n))‖))) * e
theorem matrixMvPolynomial_10 (hΛ : 0 < Λ) (hB : B (last g) = 0) {a b : Fin g → ℝ} (ha : ∀ i, A i.castSucc = a i)
    (hb : ∀ i, B i.castSucc = b i) {F : expSym g → ℂ} (hF : ∀ u : expSym (g + 1), u (last g) = Λ * k → G u = F fun i => u i.castSucc) :
    matrixInProof_9 Λ A B G k (natDegreeEqQ τ z w, 0) =
      ex ((Λ * k) ^ 2 * w / 2) * smImpl Λ a b (fun u => F u * ez ((2 * Real.pi * I * (Λ * k)) • z) u) τ := by
  have inj : Function.Injective fun n : Fin g → ℤ => isUnitEqMul n k := fun n n' h => funext fun i => by
    simpa only [castSuccIdentity_15] using congrFun h i.castSucc
  rw [matrixInProof_9, expIdentity_53, ← tsum_mul_left]
  refine (inj.tsum_eq fun n hn => ?_).symm.trans (tsum_congr fun n => ?_)
  · have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have h2 := right_ne_zero_of_mul hn
    refine (hG n h1).elim (fun e => ⟨fun i => n i.castSucc, funext fun i => ?_⟩) fun e => (h2 (zero_pow ?_)).elim
    · induction i using Fin.lastCases <;> simp only [lastEqK, castSuccIdentity_15, e]
    · exact fun e' => (mul_pos (by positivity) (sub_pos.2 e)).not_ge (Int.toNat_eq_zero.1 e')
  · have e1 : comapIffValuation (mvPolynomialEqDet Λ A (isUnitEqMul n k)) (last g) = Λ * k := by rw [lastIdentity_18 hA, lastEqK]
    have e2 : (fun i : Fin g => comapIffValuation (mvPolynomialEqDet Λ A (isUnitEqMul n k)) i.castSucc) = comapIffValuation (mvPolynomialEqDet Λ a n) := funext fun i => by
      simp only [comapIffValuation, mvPolynomialEqDet, ha, castSuccIdentity_15]
    have e3Impl : comapIffValuation (mvPolynomialEqDet Λ A (isUnitEqMul n k)) ⬝ᵥ comapIffValuation B = comapIffValuation (mvPolynomialEqDet Λ a n) ⬝ᵥ comapIffValuation b := by
      rw [← e2]
      simp only [dotProduct, Fin.sum_univ_castSucc, comapIffValuation, hB,          hb, ofReal_zero, mul_zero, add_zero]
    have e4 : jjImpl Λ k (isUnitEqMul n k) = 0 := by rw [jjImpl, lastEqK, sub_self, mul_zero, Int.toNat_zero]
    beta_reduce
    rw [e4, pow_zero, mul_one, hF _ e1, e3Impl, canonicalHeightsEqSym, symEqCastSucc    mvPolynomialEqT, e1, e2, canonicalHeightsEqSym, ez, dotProduct_smul, smul_eq_mul]
    generalize comapIffValuation (mvPolynomialEqDet Λ a n) = u
    have e5 : exp (Real.pi * I * (u ⬝ᵥ sym τ *ᵥ u + 2 * (Λ           * k) * (u ⬝ᵥ z) + (Λ * k) ^ 2 * w)) = ex ((Λ * k) ^ 2 * w / 2) *
        exp (2 * Real.pi * I * (Λ * k) * (u ⬝ᵥ z)) * exp (Real.pi         * I * (u ⬝ᵥ sym τ *ᵥ u)) := by
      rw [ex, ← exp_add, ← exp_add]; congr 1; ring
    rw [e5]; ring
end

theorem exactsSchemeSetting (schemeSetting : ExpSymExpCondition) (i : Option (Fin g)) : ExpExpSymCondition (aevalEqZero i) := by
  cases i
  exacts [expSymGtZ schemeSetting 1, expSymGt schemeSetting _]
theorem castSuccIdentity (i : Option (Fin g)) (u : expSym (g + 1)) : aevalEqZero (i.map Fin.castSucc) u = aevalEqZero i fun i => u i.castSucc := by
  cases i <;> rfl
theorem completionIdentity {M K : ℕ} (h : 2 * K < M) {m : ℤ} (d : (M : ℤ) ∣ m - K) : m = K ∨ (K : ℤ) ^ 2 < m ^ 2 := by
  refine (eq_or_ne (m - K) 0).imp sub_eq_zero.1 fun e => sq_lt_sq.2 ?_
  have := Int.le_of_dvd (abs_pos.2 e) ((dvd_abs _ _).2 d)
  have := abs_sub m K
  rw [Nat.abs_cast] at *
  omega

theorem castNeZeroNe_7 (qs : IntermediateFieldCondition) (mvPolynomialEqT : CardAlgOfSizeCondition) (schemeSetting : ExpSymExpCondition) (mvPolynomialSubring : SubmoduleNonnegativeCondition) : SubmoduleCardCondition_2 := by
  intro g M K hM hK a
  have M0 : 0 < M := by omega
  have M1Impl : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have M2 : 0 < M / 2 := by have := Nat.le_of_dvd M0 hM.2; omega
  have hg : submoduleInProof_23 g M := ⟨(SiegelOptimalBounds.succPowLePowRightLe 3 (by omega)).trans hM.1, hM.2⟩
  let D : Fin M → toLexInProof (g + 1) M := fun β => Sum.elim (isUnitEqMul (fun j => a.1 (.inl j)) β) (isUnitEqMul (fun j => a.1 (.inr j)) ⟨0, M0⟩)
  let A : Fin (g + 1) → ℝ := fun j => -(((isUnitEqMul (fun j => a.1 (.inr j)) ⟨0, M0⟩ j : Fin M) : ℕ) : ℝ) / M
  let B : Fin (g + 1) → ℝ := fun j => (((isUnitEqMul (fun j => a.1 (.inl j)) ⟨0, M0⟩ j : Fin M) : ℕ) : ℝ) / M
  let W : Fin M → expSym (g + 1) := fun β => Pi.single (last g) (2 * Real.pi * I * ((β : ℕ) / M))
  let y : Fin M → ℂ := fun β => ex (-(K * ((β : ℕ) / M))) / M
  let F : expSym (g + 1) → ℂ := fun u => aevalEqZero (a.2.1.map Fin.castSucc) u * aevalEqZero (a.2.2.map Fin.castSucc) u * ez 0 u
  let G : expSym (g + 1) → ℂ := fun u => ∑ β, y β * (F u * ez (W β) u)
  have tFImpl : ∀ β, ExpExpSymCondition fun u => F u * ez (W β) u := fun β =>
    mulEqHasAntidiagonal_2 schemeSetting (mulEqHasAntidiagonal_2 schemeSetting (mulEqHasAntidiagonal_2 schemeSetting (exactsSchemeSetting schemeSetting _) (exactsSchemeSetting schemeSetting _)) (expSymSingle schemeSetting _)) (expSymSingle schemeSetting _)
  have analyticAtId : ExpExpSymCondition G := sumGt_10 schemeSetting _ fun β => mulEqHasAntidiagonal_2 schemeSetting (expSymGtZ schemeSetting _) (tFImpl β)
  have hA : A (last g) = 0 := by simp only [A, lastEqK, Nat.cast_zero, neg_zero, zero_div]
  have hB : B (last g) = 0 := by simp only [B, lastEqK, Nat.cast_zero, zero_div]
  have hT : ∀ β, ∃ p, ∀ v, inrInl M (D β) F v = ex p * smImpl 1 A B (fun u => F u * ez (W β) u) v := fun β =>
    ⟨_, fun v => congrArg _ (mulIdentity_1205 1 A (fun j => by
      induction j using Fin.lastCases
      · simp [D, B, W, lastEqK]
      · simp [D, B, W, castSuccIdentity_15]) F v)⟩
  choose p hp using hT
  let a₀ : Fin g → ℝ := fun j => -((a.1 (.inr j) : ℕ) : ℝ) / M
  let b₀ : Fin g → ℝ := fun j => ((a.1 (.inl j) : ℕ) : ℝ) / M
  have ha : ∀ i, A i.castSucc = a₀ i := fun i => by simp only [A, a₀, castSuccIdentity_15]
  have hb : ∀ i, B i.castSucc = b₀ i := fun i => by simp only [B, b₀, castSuccIdentity_15]
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ F v, inrInl M a.1 F v = κ * smImpl 1 a₀ b₀ F v := ⟨_, fun _ _ => rfl⟩
  obtain ⟨c, -, hc⟩ := accInProof (κ := subringInProof_17 (g + 1) M) (fun β => (D β, a.2.1.map Fin.castSucc, a.2.2.map Fin.castSucc))
    fun β => κ * y β * ex (-p β)
  have ch : ∀ (u : expSym (g + 1)) (m : ℤ), u (last g) = (1 : ℕ) * m →
      G u = F u * ((∑ β : Fin M, ex ((m - K : ℤ) * ((β : ℕ) / M))) / M) := fun u m h => by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [y, W, ez, ex, dotProduct_single, h]
    rw [mul_left_comm, div_mul_eq_mul_div, ← exp_add]
    congr 3
    push_cast; ring
  have hG : ∀ n, G (comapIffValuation (mvPolynomialEqDet 1 A n)) ≠ 0 → n (last g) = K ∨ (K : ℤ) ^ 2 < n (last g) ^ 2 := fun n h =>
    completionIdentity hK (by_contra fun d => h (by rw [ch _ _ (lastIdentity_18 hA n), zModEqFinrank M0 d, zero_div, mul_zero]))
  have hF : ∀ u : expSym (g + 1), u (last g) = (1 : ℕ) * (K : ℤ) →
      G u = (fun u => aevalEqZero a.2.1 u * aevalEqZero a.2.2 u) fun i => u i.castSucc := fun u h => by
    rw [ch u K h]
    simp [F, castSuccIdentity, ez, oneIdentity, M0.ne']
  have h0 : ∀ {g} (v : submoduleInProof_9 g), powerSeries M v = smImpl (M / 2) 0 0 1 v := fun v => by
    rw [SiegelOptimalBounds.P.powerSeries, intermediateFieldInProof]; congr 1 <;> funext j <;> simp
  have hG0Impl : ∀ n, (1 : expSym (g + 1) → ℂ) (comapIffValuation (mvPolynomialEqDet (M / 2) 0 n)) ≠ 0 → n (last g) = 0 ∨ (0 : ℤ) ^ 2 < n (last g) ^ 2 :=
    fun n _ => (eq_or_ne _ 0).imp_right fun e => by rw [zero_pow two_ne_zero]; positivity
  refine ⟨fun q => κ * matrixInProof_9 1 A B G K (q.1, q.2) / matrixInProof_9 (M / 2) 0 0 1 0 (q.1, q.2), c, fun τ z w => ⟨?_, fun l hl => ?_⟩⟩
  · rintro hτ ⟨l, hl⟩
    have d0 : matrixInProof_9 (M / 2) 0 0 1 0 (natDegreeEqQ τ z w, 0) = powerSeries M τ := by
      rw [matrixMvPolynomial_10 mvPolynomialEqT rfl 0 hG0Impl τ z w M2 rfl (a := 0) (b := 0) (fun _ => rfl) (fun _ => rfl) (F := 1) fun _ _ => rfl, h0]
      simp only [Int.cast_zero, mul_zero, zero_smul, zero_pow two_ne_zero, zero_mul, zero_div, oneIdentity, one_mul, ez,
        dotProduct_zero, exp_zero, mul_one]
    have cd : ContDiffAt ℂ 1 (fun q => κ * matrixInProof_9 1 A B G K q / matrixInProof_9 (M / 2) 0 0 1 0 q) (natDegreeEqQ τ z w, 0) :=
      (contDiffAt_const.mul (contDiffAtMatrix mvPolynomialEqT hA B hG τ z w qs one_pos analyticAtId hl)).div
        (contDiffAtMatrix mvPolynomialEqT rfl 0 hG0Impl τ z w qs M2 (expSym_11 schemeSetting) hl) (d0 ▸ intermediateFieldNeZero_3 mvPolynomialSubring hg hτ 0)
    refine ⟨ContDiffAt.comp (f := fun q : submoduleInProof_9 (g + 1) × ℝ => (q.1, (q.2 : ℂ))) (natDegreeEqQ τ z w, 0) (cd.restrict_scalars ℝ)
      (contDiff_fst.prodMk (ofRealCLM.contDiff.comp contDiff_snd)).contDiffAt, ?_⟩
    simp only [ofReal_zero]
    rw [d0, matrixMvPolynomial_10 mvPolynomialEqT hA B hG τ z w one_pos hB ha hb (F := fun u => aevalEqZero a.2.1 u * aevalEqZero a.2.2 u) hF, finsuppAntidiagIffDegree, hκ]
    simp only [Nat.cast_one, one_mul, Int.cast_natCast]
    ring
  · beta_reduce
    rw [matrixEqExp_3 mvPolynomialEqT hA B hG, matrixEqExp_3 mvPolynomialEqT rfl 0 hG0Impl, ← h0, hc,
      ExpSymSmulAnalyticOnNhdSymData.mprInProof schemeSetting ((schemeSetting (g + 1)).2.2.2.2.2.2.1 1 A B one_pos) hl Finset.univ y tFImpl]
    simp only [Int.cast_zero, mul_zero, zero_pow two_ne_zero, Real.exp_zero, ofReal_one, Nat.cast_one, one_mul,
      Int.cast_natCast, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun β _ => ?_
    have e : ex (-p β) * ex (p β) = 1 := by rw [← addEqMul, neg_add_cancel, oneIdentity]
    rw [finsuppAntidiagIffDegree, show inrInl M _ _ _ = _ from hp β _]
    linear_combination (-(Real.exp (Real.pi * l * K ^ 2) * κ * y β *
      smImpl 1 A B (fun u => F u * ez (W β) u) (natDegreeEqQ τ z (w + l * I)) / powerSeries M (natDegreeEqQ τ z (w + l * I))) : ℂ) * e

end MixedSiegelBounds.C.SubmoduleCardCondition_2
