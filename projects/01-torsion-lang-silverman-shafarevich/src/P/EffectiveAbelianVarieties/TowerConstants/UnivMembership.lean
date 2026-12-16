import P.EffectiveAbelianVarieties.TowerConstants.Subring
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.CardGtUniv

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights QExpansionSystems

open private finsuppEquivFunOnFinite_6 natAbsLeDegree termEqAdd from P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.CardGtUniv

variable {g M : ℕ} {O : Subring ℂ}

private theorem expMembership_9 {σ Λ : Type} [Fintype σ] {H : Set (σ → ℂ)} {c : Λ → ℂ} {n : Λ → σ →₀ ℕ}
    (hc : ∀ l, c l ∈ O) (hn : ∀ d, ∃ s : Finset Λ, ∀ l, n l = d → l ∈ s)
    (hs : ∀ ξ ∈ H, Summable fun l => c l * expInProof_13 (n l) ξ) :
    (fun ξ => ∑' l, c l * expInProof_13 (n l) ξ) ∈ subringInProof_188 O H := by
  choose s hmem using hn
  have hi : ∀ d, Function.Injective fun x : {l // n l = d} => (⟨x.1, hmem d x.1 x.2⟩ : s d) :=
    fun d x y h => Subtype.ext (congrArg (fun z : s d => z.1) h)
  have : ∀ d, Fintype {l // n l = d} := fun d => @Fintype.ofFinite _ (Finite.of_injective _ (hi d))
  refine ⟨fun d => ∑ x : {l // n l = d}, c x, fun d => sum_mem fun x _ => hc x.1, fun ξ hξ => ?_⟩
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 (hs ξ hξ).hasSum).sigma fun d => ?_
  convert hasSum_fintype _ using 1
  change (∑ x : {l // n l = d}, c x) * _ = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by simp [x.2]

private theorem powEqOne (b : toLexInProof (Fin g) M) (l : Fin g → ℤ) :
    ex ((fun i => 2 * (l i : ℂ) + (mvPolynomialEqAeval b).1 i) ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval b).2) ^ (4 * M ^ 2) = 1 := by
  rw [ex, dotProduct, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I (2 * ((2 * l i * M + (b.1 i : ℕ)) * (b.2 i : ℕ)))]
  congr 1
  simp only [mvPolynomialEqAeval, ofRealIdentity]
  push_cast
  field_simp
  ring

variable (hO : ∀ z : ℂ, z ^ (4 * M ^ 2) = 1 → z ∈ O)

include hO

private theorem expMemMatrixCarrier (e : Bool) (b : toLexInProof (Fin g) M) (t : IsRightCarrier g) {c : ℂ}
    (hw : ∀ x : Fin g → ℂ, (∀ i, M * x i ∈ O) → c * inlInr_13 e x t ∈ O) :
    (fun ξ => (if e then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) *
        (c * inlInrTerm e (matrixCarrier M ξ).1 (if e then (matrixCarrier M ξ).2 else 0) (mvPolynomialEqAeval b) t)) ∈
      subringInProof_188 O {ξ | subringMvPolynomial (matrixCarrier M ξ).1} := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have hvImpl : ∀ l i, (M : ℂ) * mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [mvPolynomialPolynomial_4, mvPolynomialEqAeval, v]
    push_cast
    field_simp
  have htermImpl : ∀ ξ l, c * inlInr_13 e (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l) t *
      ex ((fun i => 2 * (l i : ℂ) + (mvPolynomialEqAeval b).1 i) ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval b).2) *
        expInProof_13 (finsuppEquivFunOnFinite_6 (if e then M else 0) (v l)) ξ =
      (if e then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) * (c * (inlInr_13 e (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l) t *
        (ex (2 * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ if e then (matrixCarrier M ξ).2 else 0)) *
          term (matrixCarrier M ξ).1 (mvPolynomialEqAeval b) l))) := fun ξ l => by
    rw [mul_assoc, ← termEqAdd e b (hvImpl l)]
    ring
  simp only [inlInrTerm, ← tsum_mul_left, ← htermImpl]
  refine expMembership_9 (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · exact mul_mem (hw _ fun i => hvImpl l i ▸ intCast_mem O _) (hO _ (powEqOne b l))
  · obtain ⟨s, -, hl⟩ := lMemS b d.degree
    exact ⟨s, fun l e => hl l fun i => e ▸ natAbsLeDegree _ (v l) i⟩
  · simp only [htermImpl]
    exact ((summableGtTerm_2 hξ.2 e _ (mvPolynomialEqAeval b) t).of_norm.mul_left _).mul_left _

private theorem PhaseSurjectiveRelBoundPhaseData.isRightMemMatrixCarrier (s : PhaseSurjectiveRelBoundPhaseData g M) (r : IsRightCarrier_2 g M) (t : IsRightCarrier g) {c : ℂ}
    (hw : ∀ x : Fin g → ℂ, (∀ i, M * x i ∈ O) → c * inlInr_13 r.isRight x t ∈ O) :
    (fun ξ => (if r.isRight then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) * (c * s.mvPolynomialIffEval (matrixCarrier M ξ) r t)) ∈
      subringInProof_188 O {ξ | subringMvPolynomial (matrixCarrier M ξ).1} := by
  have h (b : toLexInProof (Fin g) M) : s.phase r * phaseInProof_2 b ∈ O := mul_mem (hO _ (s.powEqOne r))
    (hO _ (by rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, powEqOne_2, one_pow]))
  cases r with
  | inl b =>
    refine gMemSubring (mul_mem (subringMembership_61 (h (s.left b)))
      (expMemMatrixCarrier hO false (s.left b) t hw)) fun ξ hξ => ?_
    simp only [mvPolynomialIffEval, Sum.map_inl, inlIdentity_12 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl, Bool.false_eq_true,
      ite_false, Pi.mul_apply]
    ring
  | inr b =>
    refine gMemSubring (mul_mem (subringMembership_61 (h (s.right b)))
      (expMemMatrixCarrier hO true (s.right b) t hw)) fun ξ hξ => ?_
    simp only [mvPolynomialIffEval, Sum.map_inr, inrIdentity_4 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr, ite_true,
      Pi.mul_apply]
    ring

theorem PhaseSurjectiveRelBoundPhaseData.isRightMembership (s : PhaseSurjectiveRelBoundPhaseData g M) (r : IsRightCarrier_2 g M) (e : Bool) :
    (fun ξ => (if r.isRight then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) *
      s.mvPolynomialIffEval (matrixCarrier M ξ) r (.inl (.inl e))) ∈ subringInProof_188 O {ξ | subringMvPolynomial (matrixCarrier M ξ).1} := by
  have key := s.isRightMemMatrixCarrier hO r (.inl (.inl e)) (c := 1) fun _ _ => by
    simp only [inlInr_13, one_mul]
    split_ifs
    exacts [one_mem _, zero_mem _]
  simpa only [one_mul] using key

private theorem PhaseSurjectiveRelBoundPhaseData.evalIdentityMemFlatten (s : PhaseSurjectiveRelBoundPhaseData g M) (r : IsRightCarrier_2 g M) (t : IsRightCarrier g) :
    (fun ξ => (if r.isRight then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) *
      (M ^ 2 * s.mvPolynomialIffEval (matrixCarrier M ξ) r t)) ∈ subringInProof_188 O {ξ | subringMvPolynomial (matrixCarrier M ξ).1} := by
  refine s.isRightMemMatrixCarrier hO r t fun x h => ?_
  rcases t with (e | j) | q <;> simp only [inlInr_13]
  · refine mul_mem (pow_mem (natCast_mem O M) 2) ?_
    split_ifs
    exacts [one_mem _, zero_mem _]
  · split_ifs
    · rw [sq, mul_assoc]
      exact mul_mem (natCast_mem O M) (h j)
    · exact mul_mem (pow_mem (natCast_mem O M) 2) (zero_mem _)
  · rw [sq, mul_mul_mul_comm]
    exact mul_mem (h _) (h _)

theorem PhaseSurjectiveRelBoundPhaseData.univMembership (s : PhaseSurjectiveRelBoundPhaseData g M) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → IsRightCarrier_2 g M) (u : ι → IsRightCarrier g) :
    (fun ξ => expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) *
      ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j => s.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j)).det ^ 4)) ∈
        subringInProof_188 O {ξ | subringMvPolynomial (matrixCarrier M ξ).1} := by
  have hdetImpl : (fun ξ => (of fun i j => (if (f i).isRight then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) *
      (M ^ 2 * s.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j))).det) ∈ subringInProof_188 O {ξ | subringMvPolynomial (matrixCarrier M ξ).1} :=
    gMemSubring (sum_mem (t := Finset.univ) fun (p : Equiv.Perm ι) _ => mul_mem
      (subringMembership_61 (intCast_mem O (Equiv.Perm.sign p)))
      (prod_mem (t := Finset.univ) fun i _ => s.evalIdentityMemFlatten hO (f (p i)) (u i))) fun ξ _ => by
        simp only [det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, of_apply]
  refine gMemSubring (pow_mem hdetImpl 4) fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j => (M : ℂ) ^ 2 * s.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end ExplicitAbelianVarieties
