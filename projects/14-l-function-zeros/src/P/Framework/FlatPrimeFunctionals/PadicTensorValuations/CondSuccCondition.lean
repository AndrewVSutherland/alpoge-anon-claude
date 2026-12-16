module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ExistsFlat

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IntegralFlatTheory
variable {P ι : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι]
  [DecidableEq ι]

def flatInProof_4 (a : ι → (∀ s, X s) → ℚ) {n : ℕ} (w : Fin n → ι) (z : ∀ s, Fin n → X s) : ℚ :=
  ∏ k, a (w k) fun s => z s k

def flatInProof_7 {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) :
    ℚ :=
  sumMemSubmodule (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
theorem flatIdentity_11 (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (w : Fin n → ι)
    (x : ∀ s, Fin n → X s) : flatInProof_7 B (fun s k => ⟨w k, x s k⟩) = B w x :=
  sumIdentitySumApplyGt B w x

omit [∀ s, Fintype (X s)] [Nonempty P] in
theorem orIffNotImpLeftSigmaGt (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), z = fun s k => ⟨w k, x s k⟩) ∨
      ((∀ B, flatInProof_7 B z = 0) ∧
        ∀ a : ι → (∀ s, X s) → ℚ, tensorPower n (sumMemSubmodule (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => ?_, fun a => ?_⟩ <;> by_contra h <;> apply hz
  · obtain ⟨w, x, e⟩ := existsSumIdentitySumApply h
    simp only [funext_iff, Sigma.mk.inj_iff, heq_eq_eq] at e
    exact ⟨w, x, funext fun s => funext fun k => Sigma.ext ((e s).1 k) (heq_of_eq ((e s).2 k))⟩
  · choose w x e using fun k => existsSumIdentitySumApply (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k => x k s, funext fun s => funext fun k => congrFun (e k) s⟩

omit [∀ s, Fintype (X s)] in
theorem prodCongrInProof (a : ι → (∀ s, X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    tensorPower n (sumMemSubmodule (X := fun _ => X) a) (fun s k => ⟨w k, x s k⟩) = flatInProof_4 a w x :=
  prod_congr rfl fun k _ => sumIdentitySumApplyGt a (w k) fun s => x s k

omit [Nonempty P] in
theorem polynomialLeLog_6 {Q : Type} (F : TensorValuation Q) (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ)
    (p : P → Q) {s : ℝ} (hB : ∀ w, B w ≠ 0 → F.val (labelledTensor (B w) p) ≤ s) (h0 : flatInProof_7 B ≠ 0) :
    F.val (labelledTensor (flatInProof_7 B) p) ≤ s + F.g p * (n * Real.log (Fintype.card ι)) := by
  have hs : 0 ≤ s := not_lt.1 fun hs => h0 (funext fun z => by
    simp [flatInProof_7, sumMemSubmodule, fun w => not_ne_iff.1 fun hw => hs.not_ge ((F.valueNonneg_3 _).trans (hB w hw))])
  have hr : IsRationalTensorRestriction (flatInProof_7 B) (sumMemSubmodule B) :=
    IsRationalTensorRestriction.sub' (fun s z => ⟨fun k => (z k).1, fun k => (z k).2⟩) fun _ => rfl
  refine (F.finrankBound hr p).trans ((F.logBound_24 _ p hs fun w => ?_).trans_eq ?_)
  · exact (eq_or_ne (B w) 0).elim (fun hw => by rw [hw, F.zero]; exact hs) (hB w)
  · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

def CondSuccCondition (F : Flat) (p : P → EuclideanPlane) (A B : (∀ s, X s) → ℚ) (N : ℚ) (E s : ℝ) : Prop :=
  Integral B ∧ (∀ z, |(B z : ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k : ℤ, A z - B z = N * k) ∧
    (B ≠ 0 → F.val (labelledTensor B p) ≤ s)

theorem flatVleft_2 {F : Flat} {p : P → EuclideanPlane} {a : ι → (∀ s, X s) → ℚ}
    {B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ} {N : ℚ} {E s : ℝ}
    (h : ∀ w, CondSuccCondition F p (flatInProof_4 a w) (B w) N E s) :
    CondSuccCondition F p (tensorPower n (sumMemSubmodule (X := fun _ => X) a)) (flatInProof_7 B) N E
      (s + Flat.Vleft p * (n * Real.log (Fintype.card ι))) := by
  refine ⟨fun z => Integral.sumMemSubmodule (fun w => (h w).1) _, fun z => ?_, fun z => ?_, fun h0 => ?_⟩
  · rcases orIffNotImpLeftSigmaGt z with ⟨w, x, rfl⟩ | h0
    · rw [flatIdentity_11]; exact (h w).2.1 x
    · simp [h0.1 B, Real.exp_nonneg]
  · rcases orIffNotImpLeftSigmaGt z with ⟨w, x, rfl⟩ | h0
    · rw [prodCongrInProof, flatIdentity_11]; exact (h w).2.2.1 x
    · exact ⟨0, by simp [h0.1 B, h0.2 a]⟩
  · rw [← F.vleftIdentity p]; exact polynomialLeLog_6 F.toTensorValuation B p (fun w => (h w).2.2.2) h0

theorem polynomialInProof_28 {F : Flat} (hF : F.IsPositivelyHomogeneous) (p : P → EuclideanPlane) (a : ι → (∀ s, X s) → ℚ) {t : ℝ}
    (ht : 0 ≤ t) (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (valuationAlgebraMap_5 : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι,
      ∃ B, CondSuccCondition F p (flatInProof_4 a w) B (ℓ ^ b n ℓ) (H * n) (s * n))
    (hmodImpl : ∀ n > 0, ∀ (w : Fin n → ι) z,
      |(flatInProof_4 a w z : ℝ)| * Real.exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.HasSAdicApproximations (labelledTensor (sumMemSubmodule (X := fun _ => X) a) fun s => t • p s) S
      (t * (s + Flat.Vleft p * Real.log (Fintype.card ι))) H c := by
  choose! B hB using valuationAlgebraMap_5
  refine ((eventually_gt_atTop 0).mono fun m hm => ?_).frequently
  refine ⟨b m, fun ℓ => flatInProof_7 (B m ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · have h := flatVleft_2 (hB m hm ℓ hℓ)
    exact ⟨h.1, h.2.1, h.2.2.1, fun h0 => (hF (labelledTensor (flatInProof_7 (B m ℓ)) p) t ht).trans_le
      ((mul_le_mul_of_nonneg_left (h.2.2.2 h0) ht).trans_eq (by ring))⟩
  · rcases orIffNotImpLeftSigmaGt z with ⟨w, x, rfl⟩ | h0
    · simp only [labelledTensor, prodCongrInProof]; exact hmodImpl m hm w x
    · simp only [labelledTensor, h0.2 a, Rat.cast_zero, abs_zero, zero_mul]
      exact prod_nonneg fun _ _ => by positivity

end ArithmeticProofFramework.FlatRealization.IntegralFlatTheory
