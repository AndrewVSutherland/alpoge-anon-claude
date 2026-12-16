import P.SiegelModularVarieties.AnalyticDiscs.KroneckerMapFinSumFinEquiv
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof)
open MvPolynomial (eval)

def HFCondition {ι E : Type} [Norm E] (B : ι → ℝ) (f : ι → E) : Prop := ∃ c : ℕ, ∀ i, ‖f i‖ ≤ B i ^ c
def submonoidInProof_3 {ι m n E : Type} [Norm E] (B : ι → ℝ) (F : ι → Matrix m n E) : Prop := ∀ p q, HFCondition B fun i => F i p q
section
variable {ι E E' m n l k : Type} {B : ι → ℝ} [NormedRing E] [NormedRing E'] {f f' : ι → E}
theorem HFCondition.lamInProof_2 {f' : ι → E'} (h : HFCondition B f) (e : ∀ i, ‖f' i‖ ≤ ‖f i‖) : HFCondition B f' :=
  let ⟨c, h⟩ := h; ⟨c, fun i => (e i).trans (h i)⟩
theorem HFCondition.self (h : ∀ i, ‖f i‖ ≤ B i) : HFCondition B f := ⟨1, fun i => by simpa using h i⟩
theorem HFCondition.mul (h : HFCondition B f) (h' : HFCondition B f') : HFCondition B fun i => f i * f' i :=
  let ⟨c, h⟩ := h; let ⟨c', h'⟩ := h'
  ⟨c + c', fun i => (norm_mul_le _ _).trans (by
    rw [pow_add]; exact mul_le_mul (h i) (h' i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))⟩
theorem submonoidInProof_3.congr {F F' : ι → Matrix m n E} (h : submonoidInProof_3 B F) (e : ∀ i, F' i = F i) : submonoidInProof_3 B F' := by rwa [funext e]
theorem submonoidInProof_3.existsCharZeroIsAlgClosed {F : ι → Matrix m n E} (h : submonoidInProof_3 B F) : submonoidInProof_3 B fun i => -F i := fun p q =>
  (h p q).lamInProof_2 fun _ => (norm_neg _).le
theorem submonoidInProof_3.algebraicIndependentEqZero {F : ι → Matrix m n E} (h : submonoidInProof_3 B F) : submonoidInProof_3 B fun i => (F i)ᵀ := fun p q => h q p
theorem submonoidInProof_3.sub' {F : ι → Matrix m n E} (h : submonoidInProof_3 B F) (a : l → m) (b : k → n) : submonoidInProof_3 B fun i => (F i).submatrix a b :=
  fun _ _ => h _ _
theorem submonoidInProof_3.map {F : ι → Matrix m n E} (h : submonoidInProof_3 B F) {φ : E → E'} (e : ∀ x, ‖φ x‖ ≤ ‖x‖) : submonoidInProof_3 B fun i => (F i).map φ :=
  fun p q => (h p q).lamInProof_2 fun _ => e _
theorem submonoidInProof_3.detGtFromBlocks {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} {F₃ : ι → Matrix l n E} {F₄ : ι → Matrix l k E}
    (h₁ : submonoidInProof_3 B F₁) (h₂ : submonoidInProof_3 B F₂) (h₃ : submonoidInProof_3 B F₃) (h₄ : submonoidInProof_3 B F₄) : submonoidInProof_3 B fun i => fromBlocks (F₁ i) (F₂ i) (F₃ i) (F₄ i) := by
  rintro (p | p) (q | q)
  exacts [h₁ p q, h₂ p q, h₃ p q, h₄ p q]
theorem submonoidInProof_3.detNeZero_2 {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} (h₁ : submonoidInProof_3 B F₁) (h₂ : submonoidInProof_3 B F₂) :
    submonoidInProof_3 B fun i => fromCols (F₁ i) (F₂ i) := by
  rintro p (q | q)
  exacts [h₁ p q, h₂ p q]
variable (hB : ∀ i, 2 ≤ B i)
include hB
theorem HFCondition.const (x : E) : HFCondition B fun _ => x :=
  let ⟨c, h⟩ := pow_unbounded_of_one_lt ‖x‖ (one_lt_two (α := ℝ))
  ⟨c, fun i => h.le.trans (pow_le_pow_left₀ zero_le_two (hB i) c)⟩
theorem HFCondition.add (h : HFCondition B f) (h' : HFCondition B f') : HFCondition B fun i => f i + f' i := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨c + c' + 1, fun i => (norm_add_le _ _).trans ?_⟩
  have b1Impl : 1 ≤ B i := one_le_two.trans (hB i)
  have a1 := (h i).trans (pow_le_pow_right₀ b1Impl (Nat.le_add_right c c'))
  have a2 := (h' i).trans (pow_le_pow_right₀ b1Impl (Nat.le_add_left c' c))
  rw [pow_succ]
  nlinarith [hB i, (norm_nonneg _).trans a1]
theorem HFCondition.pow (h : HFCondition B f) (c : ℕ) : HFCondition B fun i => f i ^ c := by
  induction c with
  | zero => simpa using HFCondition.const hB (1 : E)
  | succ c ih => simpa only [pow_succ] using ih.mul h
theorem HFCondition.mprInProof (s : Finset m) {F : m → ι → E} (h : ∀ a, HFCondition B (F a)) : HFCondition B fun i => ∑ a ∈ s, F a i := by
  induction s using Finset.cons_induction with
  | empty => simpa using HFCondition.const hB (0 : E)
  | cons a s ha ih => simpa only [Finset.sum_cons] using HFCondition.add hB (h a) ih
theorem submonoidInProof_3.const (A : Matrix m n E) : submonoidInProof_3 B fun _ => A := fun _ _ => HFCondition.const hB _
theorem submonoidInProof_3.add {F F' : ι → Matrix m n E} (h : submonoidInProof_3 B F) (h' : submonoidInProof_3 B F') : submonoidInProof_3 B fun i => F i + F' i := fun p q =>
  HFCondition.add hB (h p q) (h' p q)
theorem submonoidInProof_3.intermediateFieldGt {F F' : ι → Matrix m n E} (h : submonoidInProof_3 B F) (h' : submonoidInProof_3 B F') : submonoidInProof_3 B fun i => F i - F' i :=
  (submonoidInProof_3.add hB h h'.existsCharZeroIsAlgClosed).congr fun _ => sub_eq_add_neg _ _
theorem submonoidInProof_3.smul (x : E) {F : ι → Matrix m n E} (h : submonoidInProof_3 B F) : submonoidInProof_3 B fun i => x • F i := fun p q =>
  (HFCondition.const hB x).mul (h p q)
theorem submonoidInProof_3.mul [Fintype n] {F : ι → Matrix m n E} {F' : ι → Matrix n k E} (h : submonoidInProof_3 B F) (h' : submonoidInProof_3 B F') :
    submonoidInProof_3 B fun i => F i * F' i := fun p q =>
  HFCondition.mprInProof hB Finset.univ (F := fun a i => F i p a * F' i a q) fun a => (h p a).mul (h' a q)
theorem submonoidInProof_3.valuationLePow [Fintype m] [Fintype n] {F : ι → Matrix m n E} (h : submonoidInProof_3 B F) : ∃ c : ℕ, ∀ i, Bd (B i ^ c) (F i) := by
  choose c hc using h
  exact ⟨∑ x : m × n, c x.1 x.2, fun i p q => (hc p q i).trans (pow_le_pow_right₀ (one_le_two.trans (hB i))
    (Finset.single_le_sum (f := fun x : m × n => c x.1 x.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (p, q))))⟩
end

theorem detLeCard_6 {n : Type} [Fintype n] [DecidableEq n] {Q : Matrix n n ℝ} (hQ : Q.PosDef) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x a, x a ^ 2 ≤ K * (x ⬝ᵥ Q *ᵥ x)) : Bd K Q⁻¹ := by
  intro a j
  have e : (fun a => Q⁻¹ a j) ⬝ᵥ Q *ᵥ (fun a => Q⁻¹ a j) = Q⁻¹ j j := by
    have : (Q *ᵥ fun a => Q⁻¹ a j) = Pi.single j 1 := by
      funext b
      have := congrFun (congrFun (mul_nonsing_inv Q ((isUnit_iff_isUnit_det _).1 hQ.isUnit)) b) j
      rw [Pi.single_apply, ← one_apply, ← this]; rfl
    rw [this, dotProduct_single, mul_one]
  have h1 := h (fun a => Q⁻¹ a j) a
  have h2 := h (fun a => Q⁻¹ a j) j
  rw [e] at h1 h2
  have h3 : Q⁻¹ j j ≤ K := by
    by_contra hc
    push Not at hc
    nlinarith
  exact abs_le_of_sq_le_sq (by nlinarith) hK

theorem expIff {n : Type} [Fintype n] {Q : Matrix n n ℝ} {M t : ℝ} (hQ : Bd M Q) {x : n → ℝ} (h : ∀ a, x a ^ 2 ≤ t) :
    x ⬝ᵥ Q *ᵥ x ≤ Fintype.card n * (Fintype.card n * (M * t)) := by
  rw [← nsmul_eq_mul, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_card_nsmul _ _ _ fun b _ => ?_
  have h1 : |x a * x b| ≤ t := abs_le.2 ⟨by nlinarith [h a, h b, sq_nonneg (x a + x b)],
    by nlinarith [h a, h b, sq_nonneg (x a - x b)]⟩
  calc x a * (Q a b * x b) = Q a b * (x a * x b) := by ring
    _ ≤ |Q a b| * |x a * x b| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ M * t := mul_le_mul (hQ a b) h1 (abs_nonneg _) ((norm_nonneg _).trans (hQ a b))
end OptimalSubvarieties.ThetaGaloisOrbits
