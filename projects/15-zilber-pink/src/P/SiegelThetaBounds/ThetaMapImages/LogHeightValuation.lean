import P.SiegelThetaBounds.MonodromyBounds.CanonicalHeights
import P.SiegelThetaBounds.ThetaMapImages.Chart
import P.SiegelThetaBounds.ThetaMapImages.SpanBound
import P.SiegelThetaBounds.ThetaMapImages.BasNatCastMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U.addCasesSym
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (IsAlgebraicValuationCondition)
open OptimalSubvarieties.ThetaGaloisOrbits (ht submoduleInProof_3)
open MixedShimura.R (valuationSubringInProof)
open NumberField PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory Height Module

abbrev matrixInProof_40 (O : ValuationSubring ℂ) : Prop := ∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1
theorem mvPolynomialIdentity {O : ValuationSubring ℂ} {N : ℕ} (h : ¬ O.valuation (N : ℂ) < 1) : O.valuation (N : ℂ) = 1 :=
  le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O N)) (not_lt.1 h)
theorem comapIffValuation_3 {k : snocLast} {O O' : ValuationSubring ℂ} (h : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) {N : ℕ}
    (e : O.valuation (N : ℂ) = 1) : O'.valuation (N : ℂ) = 1 := by
  have := (SiegelModularVarieties.hPowIdentity_8.comapIffValuation_7 O (algebraMap k ℂ) (N : k) 1).2 (by simpa using e)
  rw [← h, SiegelModularVarieties.hPowIdentity_8.comapIffValuation_7] at this
  simpa using this
def MatrixMvPolynomialCondition_3 (k : snocLast) (x : k) (A : ℕ) : valuationSubringInProof := fun O =>
  ∃ π : k, O.valuation (π : ℂ) < 1 ∧ O.valuation (x : ℂ) ≤ O.valuation (π : ℂ) ^ A
def CoeffWeightedHomogeneousComponent (η : ℝ) (x : ℂ) : Prop := ∀ (k : snocLast) [NumberField k] (a : k), (a : ℂ) = x → logHeight₁ a ≤ finrank ℚ k * η
section
variable {k : snocLast} [NumberField k]
theorem finrankStrictBound_2 : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 finrank_pos
theorem prodLeProdPowLePowLeftLe {P Q : valuationSubringInProof} {t t' : ℝ} (h : submoduleInProof_3 k P t) (i : ∀ O, Q O → P O) (le : t ≤ t') : submoduleInProof_3 k Q t' := fun S hS =>
  (h S fun v hvImpl => (hS v hvImpl).imp fun O x => ⟨i O x.1, x.2⟩).trans (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))
theorem submoduleInProof_659 (wt : OptimalSubvarieties.ThetaGaloisOrbits.kroneckerMapTraceEnd) {Q : valuationSubringInProof} (h : ∀ O, ¬ Q O) : submoduleInProof_3 k Q 0 :=
  (wt k).1 Empty ∅ (·.elim) (·.elim) Q (·.elim) fun O _ q => (h O q).elim
theorem submoduleGtValuation (wt : OptimalSubvarieties.ThetaGaloisOrbits.kroneckerMapTraceEnd) {N : ℕ} (h : 0 < N) : submoduleInProof_3 k (fun O => O.valuation (N : ℂ) < 1) N :=
  prodLeProdPowLePowLeftLe ((wt k).2.1 N h) (fun _ => id) (Real.log_le_self N.cast_nonneg)
theorem factorialBound (wt : OptimalSubvarieties.ThetaGaloisOrbits.kroneckerMapTraceEnd) {k' : snocLast} [NumberField k'] {x : k'} {A e : ℕ} {H : ℝ} (le : k ≤ k') (r : finrank ℚ k' ≤ e * finrank ℚ k)
    (A0Impl : 0 < A) (x0 : x ≠ 0) (h : logHeight₁ x ≤ finrank ℚ k' * H) : submoduleInProof_3 k (MatrixMvPolynomialCondition_3 k' x A) (e * H / A) :=
  prodLeProdPowLePowLeftLe (((wt k).2.2.2 k' _ _ e le).2 r ((wt k').2.2.1 x A x0 A0Impl)) (fun _ => id) (by
    have := (div_le_iff₀' finrankStrictBound_2).2 h
    rw [mul_div_assoc]; gcongr)
variable (k) in
def PostCarrier (W : valuationSubringInProof → Prop) (n : ℕ) (b : ℝ) (𝒬 : valuationSubringInProof) : Prop :=
  ∃ ℱ : Finset valuationSubringInProof, ℱ.card ≤ n ∧ submoduleInProof_3 k (fun O => 𝒬 O ∧ ∀ s ∈ ℱ, ¬ s O) b ∧ ∀ s ∈ ℱ, W s
namespace PostCarrier
variable {W W' : valuationSubringInProof → Prop} {n n' : ℕ} {b b' : ℝ} {𝒬 : valuationSubringInProof}
theorem ackMembership (wt : OptimalSubvarieties.ThetaGaloisOrbits.kroneckerMapTraceEnd) (h : W 𝒬) : PostCarrier k W 1 0 𝒬 :=
  ⟨{𝒬}, by simp, submoduleInProof_659 wt fun O a => a.2 _ (Finset.mem_singleton_self _) a.1, by simpa⟩
theorem mono (h : PostCarrier k W n b 𝒬) (w : ∀ s, W s → W' s) (e : n ≤ n') (f : b ≤ b') : PostCarrier k W' n' b' 𝒬 :=
  let ⟨F, x, y, z⟩ := h; ⟨F, x.trans e, prodLeProdPowLePowLeftLe y (fun _ => id) f, fun s a => w s (z s a)⟩
theorem mvPolynomialNeAeval_2 (wt : OptimalSubvarieties.ThetaGaloisOrbits.kroneckerMapTraceEnd) {ι : Type} [Fintype ι] (R : ι → valuationSubringInProof) (b0Impl : 0 ≤ b) (h : ∀ O, matrixInProof_40 O → 𝒬 O → ∃ i, R i O)
    (o : ∀ i, (∃ O, R i O) → PostCarrier k W n b (R i)) : PostCarrier k W (Fintype.card ι * n) (Fintype.card ι * b) 𝒬 := by
  classical
  choose F x y z using fun i => show PostCarrier k W n b (R i) from (em _).elim (o i) fun e =>
    ⟨∅, Nat.zero_le _, prodLeProdPowLePowLeftLe (submoduleInProof_659 wt (not_exists.1 e)) (fun _ a => a.1) b0Impl, by simp⟩
  exact ⟨Finset.univ.biUnion F, Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => x i).trans (by simp)),
    prodLeProdPowLePowLeftLe ((wt k).1 ι Finset.univ _ (fun _ => b) _ (fun i _ => y i) fun O p a => (h O p a.1).imp fun i d => ⟨Finset.mem_univ i, d,
      fun s c => a.2 s (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, c⟩)⟩) (fun _ => id) (by simp),
    fun s a => let ⟨i, _, c⟩ := Finset.mem_biUnion.1 a; z i s c⟩
theorem instLogDetMax_2 (wt : OptimalSubvarieties.ThetaGaloisOrbits.kroneckerMapTraceEnd) {R : valuationSubringInProof} (o : submoduleInProof_3 k R b) (o' : PostCarrier k W n b' fun O => 𝒬 O ∧ ¬ R O) : PostCarrier k W n (b + b') 𝒬 :=
  let ⟨F, x, y, z⟩ := o'
  ⟨F, x, prodLeProdPowLePowLeftLe ((wt k).1 Bool Finset.univ (cond · R fun O => (𝒬 O ∧ ¬ R O) ∧ ∀ s ∈ F, ¬ s O) (cond · b b')
    (fun O => 𝒬 O ∧ ∀ s ∈ F, ¬ s O) (fun t _ => by cases t; exacts [y, o]) fun O _ a => (em (R O)).elim
      (fun r => ⟨true, Finset.mem_univ _, r⟩) fun r => ⟨false, Finset.mem_univ _, ⟨a.1, r⟩, a.2⟩) (fun _ => id) (by simp), z⟩
end PostCarrier

theorem primrecGtUnpair_2 (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) (x : k) : OptimalSubvarieties.ThetaGaloisOrbits.sInfAlg ![(x : ℂ), 1] = logHeight₁ x / finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun c => by simpa using congrFun c 1,
    fun i => by fin_cases i <;> simp, by rw [div_mul_cancel₀ _ finrankStrictBound_2.ne', logHeight₁_eq_logHeight]⟩).1
theorem factorialInProof_109 (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) {κ : Type} [Fintype κ] (ξ : κ → k) (i : κ) (σ : ℂ ≃+* ℂ) : CoeffWeightedHomogeneousComponent (ht ξ) (σ (ξ i)) := fun k' _ a e => by
  have := (h0.1 _ ![(ξ i : ℂ), 1]).2.2.1 σ
  rw [show (fun j => σ (![(ξ i : ℂ), 1] j)) = ![(a : ℂ), 1] from funext fun j => by fin_cases j <;> simp [e], primrecGtUnpair_2 h0, primrecGtUnpair_2 h0] at this
  exact (div_le_iff₀' finrankStrictBound_2).1 (this.trans_le (div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun i => logHeight₁ (ξ i))
    (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ i)) finrankStrictBound_2.le))
theorem valueNonneg_97 {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _) finrankStrictBound_2.le
theorem heightLogHeight {m : ℕ} {y : Fin m → k} {H b : ℝ} (h : ∀ i, logHeight₁ (y i) ≤ H) (e : m * H ≤ finrank ℚ k * b) : ht y ≤ b :=
  (div_le_iff₀' finrankStrictBound_2).2 ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans (by simpa using e))
theorem haddImpl {H : ℝ} (d : (finrank ℚ k : ℝ) ≤ H) (x y : k) : logHeight₁ (x + y) ≤ logHeight₁ x + logHeight₁ y + H := by
  have a := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at a
  have := mul_le_of_le_one_right (finrankStrictBound_2 (k := k)).le (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
  linarith
theorem logHeightLeFinrank_8 {H : ℝ} (d : (finrank ℚ k : ℝ) ≤ H) (b : k) (n : ℕ) : ∀ c : ℕ → k, (∀ i ≤ n, logHeight₁ (c i) ≤ H) →
    logHeight₁ (∑ i ∈ Finset.range (n + 1), c i * b ^ i) ≤ n * logHeight₁ b + (2 * n + 1) * H := by
  induction n with
  | zero => intro c h; simpa using h 0 le_rfl
  | succ n ih =>
    intro c h
    have := ih (fun i => c (i + 1)) fun i a => h _ (Nat.succ_le_succ a)
    simp only [Finset.sum_range_succ' _ (n + 1), pow_zero, mul_one, pow_succ b, ← mul_assoc, ← Finset.sum_mul]
    generalize ∑ i ∈ Finset.range (n + 1), c (i + 1) * b ^ i = S at this ⊢
    push_cast
    linarith [haddImpl d (S * b) (c 0), logHeight₁_mul_le S b, h 0 (Nat.zero_le _)]
end
def subringMvPolynomial (κ : Type) : Subring (MvPolynomial κ ℤ) where
  carrier := {f | ∃ g : ℕ, ∀ (k : snocLast) [NumberField k] (u : κ → k) (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) →
    logHeight₁ (aeval u f) ≤ g * H}
  mul_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g', fun k _ u H d h => by
    rw [map_mul, Nat.cast_add, add_mul]; exact (logHeight₁_mul_le _ _).trans (add_le_add (a k u H d h) (b k u H d h))⟩
  one_mem' := ⟨0, fun k _ u H d h => by simp⟩
  add_mem' := fun ⟨g, a⟩ ⟨g', b⟩ => ⟨g + g' + 1, fun k _ u H d h => by
    rw [map_add]; push_cast; exact (haddImpl d _ _).trans (by linarith [a k u H d h, b k u H d h])⟩
  zero_mem' := ⟨0, fun k _ u H d h => by simp⟩
  neg_mem' := fun ⟨g, a⟩ => ⟨g, fun k _ u H d h => by rw [map_neg, logHeight₁_neg]; exact a k u H d h⟩
theorem fMembership {κ : Type} (f : MvPolynomial κ ℤ) : f ∈ subringMvPolynomial κ := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [eq_intCast]; exact intCast_mem _ a
  | add p q a b => exact add_mem a b
  | mul_X p i a => exact mul_mem a ⟨1, fun k _ u H d h => by simpa using h i⟩
theorem hrtImpl {κ : Type} {q : Polynomial (MvPolynomial κ ℤ)} (hq : q.Monic) : ∃ g : ℕ, ∀ (k : snocLast) [NumberField k] (u : κ → k) (b : k)
    (H : ℝ), (finrank ℚ k : ℝ) ≤ H → (∀ c, logHeight₁ (u c) ≤ H) → q.eval₂ (mvPolynomialInProof_8 u) b = 0 → logHeight₁ b ≤ g * H := by
  choose g hg using fun i => fMembership (q.coeff i)
  obtain ⟨G, hG⟩ : ∃ G, ∀ i < q.natDegree, g i ≤ G :=
    ⟨(Finset.range q.natDegree).sup g, fun i a => Finset.le_sup (Finset.mem_range.2 a)⟩
  refine ⟨(2 * q.natDegree + 1) * (G + 1), fun k _ u b H d h e => ?_⟩
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hq.coeff_natDegree, map_one, one_mul] at e
  generalize q.natDegree = n at hG e ⊢
  rcases n with _ | n
  · simp at e
  have H0 := (finrankStrictBound_2.trans_le d).le
  have EvalEvalCondition := mul_nonneg G.cast_nonneg H0
  have := logHeightLeFinrank_8 (H := (G + 1) * H) (by linarith) b n (fun i => mvPolynomialInProof_8 u (q.coeff i)) fun i a => (hg i k u H d h).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (hG i (Nat.lt_succ_of_le a)).trans (Nat.le_succ G)) H0)
  rw [eq_neg_of_add_eq_zero_left e, logHeight₁_neg, logHeight₁_pow] at this
  push_cast at this ⊢
  linarith

variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (ζ : ℂ) (m₀ m c : ℕ)
def submoduleResidueField (B : ℕ) (η : ℝ) (k : snocLast) (y : MatrixMvPolynomialCondition D.n ℝ) (s : valuationSubringInProof) : Prop :=
  ∃ (I : CardZModCondition C m) (x : _) (k' : snocLast) (_ : NumberField k') (y' : Fin m → k'), k ≤ k' ∧ x false = y ∧ RelativeInequalityAt I ζ x (fun i => y' i) ∧
    y' I.z ≠ 0 ∧ finrank ℚ k' ≤ B * finrank ℚ k ∧ ht y' ≤ B * (η + 1) ∧ ∀ P', B ≤ P' → Is I P' y' ∧ MixedShimura.R.PrimeValuationCondition I ζ m₀ c P' x y' s
variable {C ζ m₀ m c}
theorem submoduleResidueField.mono {B B' c' : ℕ} {η : ℝ} {k y s} (h : submoduleResidueField C ζ m₀ m c B η k y s) (hValuePos_3 : 0 ≤ η) (e : B ≤ B') (f : c ≤ c') :
    submoduleResidueField C ζ m₀ m c' B' η k y s := by
  obtain ⟨I, x, k, _, y', w, a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := h
  refine ⟨I, x, k, ‹_›, y', w, a1, a2, a3, a4Impl.trans (Nat.mul_le_mul_right _ e), ackBound_2.trans (by gcongr),
    fun P p => (ackBound_3 P (e.trans p)).imp_right fun g => ⟨g.1, fun l Y Λ b1Impl b2Impl b3Impl => ?_⟩⟩
  obtain ⟨N, d1, d2, d3⟩ := g.2 l Y Λ b1Impl b2Impl b3Impl
  exact ⟨N, d1, d2.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) f)), d3⟩
theorem factorialInProof_85 (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) {y} {k : snocLast} [NumberField k] {ξ} (h : MixedShimura.SubalgebraNumberFieldCondition_2 C y k ξ) (c₀ c) (σ : ℂ ≃+* ℂ) :
    CoeffWeightedHomogeneousComponent (ht ξ) (σ (totalDegreeEqAeval (C.θ 3) c₀ y c)) := (show (ξ (c, c₀) : ℂ) = totalDegreeEqAeval (C.θ 3) c₀ y c from h.2 _) ▸ factorialInProof_109 h0 ξ _ σ

end PureShimura.H.U.addCasesSym
