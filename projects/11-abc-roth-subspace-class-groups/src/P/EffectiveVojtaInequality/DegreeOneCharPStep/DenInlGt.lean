import P.AbcPolynomialMethod.NumberFieldAbcTriples.NumberFieldMaxCondition

section

noncomputable section
namespace Arithmetic.V.DegreeOneTransfer.IntegersIsHomogeneousMonomialTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module

section Integers

theorem valueNonneg_15 (a : ℤ) : 0 ≤ Arithmetic.intLogHeight a := Real.log_nonneg (le_max_left _ _)

theorem arithmeticBound (a b : ℤ) : Arithmetic.intLogHeight (a * b) ≤ Arithmetic.intLogHeight a + Arithmetic.intLogHeight b := by
  unfold Arithmetic.intLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

theorem logIdentity_67 {a : ℤ} (ha : a ≠ 0) : Arithmetic.intLogHeight a = Real.log |(a : ℝ)| := by
  unfold Arithmetic.intLogHeight
  rw [max_eq_right]
  have := Int.one_le_abs ha
  rw [← Int.cast_abs]
  exact_mod_cast this

theorem mulEqAdd_12 {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : Arithmetic.intLogHeight (a * b) = Arithmetic.intLogHeight a + Arithmetic.intLogHeight b := by
  rw [logIdentity_67 ha, logIdentity_67 hb, logIdentity_67 (mul_ne_zero ha hb)]
  push_cast
  rw [abs_mul, Real.log_mul (by positivity) (by positivity)]

theorem powEqMul_7 {a : ℤ} (ha : a ≠ 0) (m : ℕ) : Arithmetic.intLogHeight (a ^ m) = m * Arithmetic.intLogHeight a := by
  induction m with
  | zero => simp [Arithmetic.intLogHeight]
  | succ m ih =>
    rw [pow_succ, mulEqAdd_12 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

end Integers

section integersInProof
variable (bGt : ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.NumberFieldMaxCondition) {F : Type} [Field F] [NumberField F]
include bGt

theorem mulLeAdd_3 (x y : 𝓞 F) : modularFormCard.varLocalHeight (x * y) ≤ modularFormCard.varLocalHeight x + modularFormCard.varLocalHeight y := ((bGt F).2 x y).1

theorem addLeMax_5 (x y : 𝓞 F) : modularFormCard.varLocalHeight (x + y) ≤ max (modularFormCard.varLocalHeight x) (modularFormCard.varLocalHeight y) + 1 := ((bGt F).2 x y).2.1

theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : modularFormCard.varLocalHeight (-x) = modularFormCard.varLocalHeight x := ((bGt F).2 x x).2.2.1

theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ modularFormCard.varLocalHeight x := ((bGt F).2 x x).2.2.2.1

theorem finrankBound_18 (x y : 𝓞 F) (hy : y ≠ 0) : modularFormCard.varLocalHeight x ≤ modularFormCard.varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * modularFormCard.varLocalHeight y :=
  ((bGt F).2 x y).2.2.2.2.1 hy

theorem normLeFinrank (x : 𝓞 F) : Arithmetic.intLogHeight (Algebra.norm ℤ x) ≤ finrank ℚ F * modularFormCard.varLocalHeight x := ((bGt F).2 x x).2.2.2.2.2.2.1

theorem normEqInfinitePlace (x : 𝓞 F) (hx : x ≠ 0) :
    Arithmetic.intLogHeight (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.1 hx

theorem infinitePlaceIff (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) : modularFormCard.varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem arithmeticEqLog (m : ℤ) : modularFormCard.varLocalHeight (m : 𝓞 F) = Arithmetic.intLogHeight m := ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 m

theorem endInProof_5 : modularFormCard.varLocalHeight (1 : 𝓞 F) = 0 := by
  have := arithmeticEqLog bGt (F := F) 1
  simp only [Int.cast_one] at this
  rw [this]; simp [Arithmetic.intLogHeight]

theorem valueEqZero_33 : modularFormCard.varLocalHeight (0 : 𝓞 F) = 0 := by
  have := arithmeticEqLog bGt (F := F) 0
  simp only [Int.cast_zero] at this
  rw [this]; simp [Arithmetic.intLogHeight]

theorem powLeMul (x : 𝓞 F) (m : ℕ) : modularFormCard.varLocalHeight (x ^ m) ≤ m * modularFormCard.varLocalHeight x := by
  induction m with
  | zero => simp [endInProof_5 bGt]
  | succ m ih =>
    rw [pow_succ]
    have := mulLeAdd_3 bGt (x ^ m) x
    push_cast
    linarith

theorem prodLeCard {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : modularFormCard.varLocalHeight (∏ i ∈ s, f i) ≤ ∑ i ∈ s, modularFormCard.varLocalHeight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [endInProof_5 bGt]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := mulLeAdd_3 bGt (f a) (∏ i ∈ s, f i)
    linarith

theorem sumLeLog {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, modularFormCard.varLocalHeight (f i) ≤ B) :
    modularFormCard.varLocalHeight (∑ i ∈ s, f i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valueEqZero_33 bGt, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := addLeMax_5 bGt (f a) (∑ i ∈ s, f i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h4 : max (modularFormCard.varLocalHeight (f a)) (modularFormCard.varLocalHeight (∑ i ∈ s, f i)) ≤ B + s.card :=
      max_le (by have : (0 : ℝ) ≤ s.card := by positivity
                 linarith) h3
    push_cast
    linarith

theorem detLeCard_3 {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ b i, modularFormCard.varLocalHeight (A b i) ≤ B) : modularFormCard.varLocalHeight A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have htermImpl : ∀ π : Equiv.Perm μ, modularFormCard.varLocalHeight (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have hprodImpl : modularFormCard.varLocalHeight (∏ i, A (π i) i) ≤ Fintype.card μ * B := by
      refine (prodLeCard bGt _ _).trans ?_
      calc ∑ i, modularFormCard.varLocalHeight (A (π i) i) ≤ ∑ _i : μ, B := Finset.sum_le_sum fun i _ => h _ _
        _ = Fintype.card μ * B := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rw [hs, one_smul]; exact hprodImpl
    · rw [hs, Units.neg_smul, one_smul, houseCanonicalEmbeddingEq bGt]; exact hprodImpl
  have := sumLeLog bGt Finset.univ _ (Fintype.card μ * B) (by positivity) fun π _ => htermImpl π
  simpa [Fintype.card_perm] using this

theorem evalLeDegree {σ : Type} [Fintype σ] (b : σ →₀ ℕ) (f : σ → 𝓞 F) (Y : ℝ) (hY : ∀ s, modularFormCard.varLocalHeight (f s) ≤ Y) :
    modularFormCard.varLocalHeight (eval f (monomial b 1)) ≤ b.degree * Y := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.degree_eq_sum]
  refine (prodLeCard bGt _ _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => (powLeMul bGt _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (hY s) (by positivity)

theorem cEqZero_6 {σ : Type} [Fintype σ] (κ : ℕ) (R : ℝ) (hR : 0 ≤ R) (y : σ → 𝓞 F)
    (h : ¬ ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition.MvPolynomialIsHomogeneousCondition_24 κ R y) [Fintype {b : σ →₀ ℕ // b.degree = κ}] (c : {b : σ →₀ ℕ // b.degree = κ} → 𝓞 F)
    (hc : ∀ i, modularFormCard.varLocalHeight (c i) ≤ R) (hsum : ∑ i, c i * eval y (monomial i.1 1) = 0) : c = 0 := by
  classical
  by_contra hNeInProof
  apply h
  refine ⟨∑ b, monomial b.1 (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp hNeInProof
    intro H
    have := congrArg (fun P : MvPolynomial σ (𝓞 F) => P.coeff b₀.1) H
    rw [coeff_sum] at this
    simp only [coeff_monomial] at this
    rw [Finset.sum_eq_single b₀ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at this
    exact hb₀ (by simpa using this)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial _ b.2
  · intro a
    rw [coeff_sum]
    simp only [coeff_monomial]
    by_cases ha : a.degree = κ
    · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      exact hc _
    · rw [Finset.sum_eq_zero fun b _ => if_neg fun (h' : b.1 = a) => ha (h' ▸ b.2), valueEqZero_33 bGt]
      exact hR
  · rw [map_sum]
    convert hsum using 2 with b
    simp [eval_monomial]

end integersInProof

section inverseInProof_5
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β S : Type} [CommRing S] [Algebra K S]

theorem denInlGt (hn : 0 < n) (den : MvPolynomial α (WittVector p K)) (x : Pt p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (ExplicitBounds.SharpInequalityReduction.aevalIdentityInl_4 p K n (β := β) den) = (ExplicitBounds.SharpInequalityReduction.mvPolynomialWittVector p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [ExplicitBounds.SharpInequalityReduction.aevalIdentityInl_4, map_pow]
  congr 1
  have key : ∀ W : WittVector p (ExplicitBounds.SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β)),
      ev K (fun _ : α ⊕ β => n) x (W.coeff 0) = WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (ExplicitBounds.SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (α ⊕ β)))) (fun a => aevalIdentity p _ K (Sum.inl a)) den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp [WittVector.map_coeff, aevalIdentity, ev, hn]
    exact aeval_X _ _

end inverseInProof_5

end Arithmetic.V.DegreeOneTransfer.IntegersIsHomogeneousMonomialTheory
