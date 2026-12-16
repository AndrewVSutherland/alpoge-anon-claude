import Mathlib
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries
import P.SpecialClosureComplexity.AdicGaloisRepresentations.SubmoduleSpan
import P.SpecialClosureComplexity.AdicGaloisRepresentations.ValuationSubring

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations
open Matrix NumberField Module
open L (MvPolynomialIsHomogeneousCondition)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 subringInProof MatrixTranslateIsSymmPhaseCases)
open E (snocLast PushLamCondition canonicalHeights_3 CoreConditionGeneralPosition EqvSymCondition)
open SpecialClosureComplexity hiding valuationSubringInProof GeneralPositionImpl InjInjectivePadicValNatData
open AdicIndexBounds (Val matrixInProof_25 valuationSubringInProof subringInProof_5 matrixInProof_9 MemLineSpanInclData)

section
variable {R : Type} [CommRing R] {κ : Type} [Fintype κ] [DecidableEq κ]

def matrixInProof_937 (y : Matrix κ κ R) : Matrix (Option κ) (Option κ) R := fun a b =>
  match a, b with
  | some a, some b => y a b
  | none, none => 1
  | _, _ => 0

lemma matrixIdentity_1242 (y z : Matrix κ κ R) : matrixInProof_937 (y * z) = matrixInProof_937 y * matrixInProof_937 z := by
  ext a b
  cases a <;> cases b <;> simp [matrixInProof_937, Matrix.mul_apply, Fintype.sum_option]

lemma matrixEqOne_122 : matrixInProof_937 (1 : Matrix κ κ R) = 1 := by
  ext a b
  cases a <;> cases b <;> simp [matrixInProof_937, Matrix.one_apply]

lemma matrixIdentity_909 {S : Type} [CommRing S] (f : R →+* S) (y : Matrix κ κ R) :
    matrixInProof_937 (y.map f) = (matrixInProof_937 y).map f := by
  ext a b
  cases a <;> cases b <;> simp [matrixInProof_937]

end

section
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixInProof_870 (k : ℕ) (Y : Matrix ι ι R) : Matrix (Fin k → ι) (Fin k → ι) R := fun a b => ∏ t, Y (a t) (b t)

lemma matrixIdentity_1270 (k : ℕ) (Y Z : Matrix ι ι R) : matrixInProof_870 k (Y * Z) = matrixInProof_870 k Y * matrixInProof_870 k Z := by
  ext a b
  simp only [matrixInProof_870, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]

lemma matrixEqOne_137 (k : ℕ) : matrixInProof_870 k (1 : Matrix ι ι R) = 1 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [matrixInProof_870, Matrix.one_apply]
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [Matrix.one_apply, ht])

lemma matrixIdentity_1338 {S : Type} [CommRing S] (f : R →+* S) (k : ℕ) (Y : Matrix ι ι R) :
    matrixInProof_870 k (Y.map f) = (matrixInProof_870 k Y).map f := by
  ext a b
  simp [matrixInProof_870, map_prod]

lemma matrixIdentity_1304 (k : ℕ) (Y : Matrix ι ι R) (x x' : ι) (p q : Fin k → ι) :
    matrixInProof_870 (k + 1) Y (Fin.cons x p) (Fin.cons x' q) = Y x x' * matrixInProof_870 k Y p q := by
  simp [matrixInProof_870, Fin.prod_univ_succ]

end

section
variable {R : Type} [CommRing R] {κ : Type} [Fintype κ] [DecidableEq κ]

def MatrixCondition_71 (k : ℕ) (f : Matrix κ κ R → R) : Prop :=
  ∃ w : (Fin k → Option κ) → (Fin k → Option κ) → R, ∀ y, f y = ∑ p, ∑ q, w p q * matrixInProof_870 k (matrixInProof_937 y) p q

lemma matrixConditionGt_6 (k : ℕ) : MatrixCondition_71 k (fun _ : Matrix κ κ R => 0) :=
  ⟨fun _ _ => 0, fun y => by simp⟩

lemma matrixConditionGtAdd {k : ℕ} {f g : Matrix κ κ R → R} (hf : MatrixCondition_71 k f) (hg : MatrixCondition_71 k g) :
    MatrixCondition_71 k (fun y => f y + g y) := by
  obtain ⟨w, hw⟩ := hf
  obtain ⟨w', hw'⟩ := hg
  refine ⟨fun p q => w p q + w' p q, fun y => ?_⟩
  dsimp only
  rw [hw y, hw' y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

lemma matrixConditionGtMul {k : ℕ} (c : R) {f : Matrix κ κ R → R} (hf : MatrixCondition_71 k f) :
    MatrixCondition_71 k (fun y => c * f y) := by
  obtain ⟨w, hw⟩ := hf
  refine ⟨fun p q => c * w p q, fun y => ?_⟩
  dsimp only
  rw [hw y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

lemma matrixConditionGt_8 (k : ℕ) : MatrixCondition_71 k (fun _ : Matrix κ κ R => 1) := by
  refine ⟨fun p q => if p = (fun _ => none) ∧ q = (fun _ => none) then 1 else 0, fun y => ?_⟩
  simp only [ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq', matrixInProof_870, matrixInProof_937]

omit [Fintype κ] in
lemma consInProof_27 {M : Type} [AddCommMonoid M] [Fintype κ] {k : ℕ} (F : (Fin (k + 1) → Option κ) → M) :
    ∑ P, F P = ∑ x, ∑ p : Fin k → Option κ, F (Fin.cons x p) := by
  rw [← (Fin.consEquiv fun _ => Option κ).sum_comp, Fintype.sum_prod_type]
  rfl

lemma matrixConditionGtMatrix_2 {k : ℕ} (u v : Option κ) {f : Matrix κ κ R → R} (hf : MatrixCondition_71 k f) :
    MatrixCondition_71 (k + 1) (fun y => matrixInProof_937 y u v * f y) := by
  obtain ⟨w, hw⟩ := hf
  refine ⟨fun P Q => if P 0 = u ∧ Q 0 = v then w (Fin.tail P) (Fin.tail Q) else 0, fun y => ?_⟩
  dsimp only
  rw [hw y, Finset.mul_sum]
  symm
  rw [consInProof_27]
  have : ∀ (x : Option κ) (p : Fin k → Option κ), (∑ Q, (if (Fin.cons x p : Fin (k + 1) → Option κ) 0 = u ∧ Q 0 = v
      then w (Fin.tail (Fin.cons x p : Fin (k + 1) → Option κ)) (Fin.tail Q) else 0) *
      matrixInProof_870 (k + 1) (matrixInProof_937 y) (Fin.cons x p) Q) =
      if x = u then ∑ q, w p q * (matrixInProof_937 y u v * matrixInProof_870 k (matrixInProof_937 y) p q) else 0 := by
    intro x p
    rw [consInProof_27]
    simp only [Fin.cons_zero, Fin.tail_cons, matrixIdentity_1304]
    by_cases hx : x = u
    · subst hx
      simp only [true_and, if_true]
      rw [Finset.sum_eq_single v]
      · simp only [if_true]
        try exact Finset.sum_congr rfl fun q _ => by ring
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ v) h
    · simp [hx]
  simp only [this]
  rw [Finset.sum_eq_single u]
  · simp only [if_true]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ u) h

lemma matrixCondition_83 {j k : ℕ} (hjk : j ≤ k) {f : Matrix κ κ R → R} (hf : MatrixCondition_71 j f) : MatrixCondition_71 k f := by
  induction k, hjk using Nat.le_induction with
  | base => exact hf
  | succ k _ ih =>
    have := matrixConditionGtMatrix_2 (none : Option κ) none ih
    simpa [matrixInProof_937] using this

lemma matrixConditionGtPow {j : ℕ} (a : κ × κ) (b : ℕ) {f : Matrix κ κ R → R} (hf : MatrixCondition_71 j f) :
    MatrixCondition_71 (j + b) (fun y => y a.1 a.2 ^ b * f y) := by
  induction b with
  | zero => simpa using hf
  | succ b ih =>
    have := matrixConditionGtMatrix_2 (some a.1) (some a.2) ih
    rw [← add_assoc]
    convert this using 2 with y
    simp [matrixInProof_937, pow_succ]
    ring

lemma matrixConditionGtMatrix (α : κ × κ →₀ ℕ) :
    MatrixCondition_71 (α.sum fun _ e => e) (fun y : Matrix κ κ R => α.prod fun x e => y x.1 x.2 ^ e) := by
  induction α using Finsupp.induction with
  | zero => simpa using matrixConditionGt_8 (R := R) (κ := κ) 0
  | single_add a b f ha hb ih =>
    have h := matrixConditionGtPow (R := R) a b ih
    have hs : ((Finsupp.single a b + f).sum fun _ e => e) = (f.sum fun _ e => e) + b := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, add_comm]
    rw [hs]
    convert h using 2 with y
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index]

lemma matrixConditionGtMvPolynomial (k : ℕ) (P : MvPolynomial (κ × κ) R) (hP : P.totalDegree ≤ k) :
    MatrixCondition_71 k (fun y : Matrix κ κ R => MvPolynomial.eval (fun x => y x.1 x.2) P) := by
  have key : ∀ s : Finset (κ × κ →₀ ℕ), s ⊆ P.support →
      MatrixCondition_71 k (fun y : Matrix κ κ R => ∑ α ∈ s, P.coeff α * α.prod fun x e => y x.1 x.2 ^ e) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using matrixConditionGt_6 (R := R) (κ := κ) k
    | insert a s ha ih =>
      intro hs
      have h1 := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
      have hdegImpl : (a.sum fun _ e => e) ≤ k :=
        (MvPolynomial.le_totalDegree (hs (Finset.mem_insert_self a s))).trans hP
      have h2 := matrixConditionGtMul (P.coeff a) (matrixCondition_83 hdegImpl (matrixConditionGtMatrix (R := R) a))
      have := matrixConditionGtAdd h2 h1
      convert this using 2 with y
      rw [Finset.sum_insert ha]
  convert key P.support subset_rfl using 2 with y
  rw [MvPolynomial.eval_eq]
  rfl

end

section
variable {l : ℕ} [Fact l.Prime]

lemma matrixLeOne_6 {ι : Type} [DecidableEq ι] (a b : ι) : ‖(1 : Matrix ι ι ℚ_[l]) a b‖ ≤ 1 := by
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

lemma normLeR_10 {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (Y : Matrix ι ι ℚ_[l]) (hY : ∀ p q, ‖Y p q - (1 : Matrix ι ι ℚ_[l]) p q‖ ≤ r) (k : ℕ) :
    ∀ a b, ‖matrixInProof_870 k Y a b - (1 : Matrix (Fin k → ι) (Fin k → ι) ℚ_[l]) a b‖ ≤ r := by
  induction k with
  | zero =>
    intro a b
    have : a = b := Subsingleton.elim a b
    subst this
    simp [matrixInProof_870, hr0]
  | succ k ih =>
    intro a b
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, matrixIdentity_1304]
    have honeImpl : (1 : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℚ_[l]) (Fin.cons (a 0) (Fin.tail a))
        (Fin.cons (b 0) (Fin.tail b)) =
        (1 : Matrix ι ι ℚ_[l]) (a 0) (b 0) * (1 : Matrix (Fin k → ι) (Fin k → ι) ℚ_[l]) (Fin.tail a) (Fin.tail b) := by
      simp only [Matrix.one_apply, Fin.cons_inj]
      by_cases h1 : a 0 = b 0 <;> by_cases h2 : Fin.tail a = Fin.tail b <;> simp [h1, h2]
    rw [honeImpl]
    have hx := hY (a 0) (b 0)
    have hT := ih (Fin.tail a) (Fin.tail b)
    set x := Y (a 0) (b 0)
    set T := matrixInProof_870 k Y (Fin.tail a) (Fin.tail b)
    set u := (1 : Matrix ι ι ℚ_[l]) (a 0) (b 0)
    set v := (1 : Matrix (Fin k → ι) (Fin k → ι) ℚ_[l]) (Fin.tail a) (Fin.tail b)
    have hu : ‖u‖ ≤ 1 := matrixLeOne_6 _ _
    have hvImpl : ‖v‖ ≤ 1 := matrixLeOne_6 _ _
    have coefficientNormInProof : ‖T‖ ≤ 1 := by
      have : T = (T - v) + v := by ring
      rw [this]
      exact (Padic.nonarchimedean _ _).trans (max_le (hT.trans hr) hvImpl)
    have : x * T - u * v = (x - u) * T + u * (T - v) := by ring
    rw [this]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; nlinarith [norm_nonneg (x - u), norm_nonneg T]
    · rw [norm_mul]; nlinarith [norm_nonneg u, norm_nonneg (T - v)]

lemma matrixLeR {κ : Type} [Fintype κ] [DecidableEq κ] (r : ℝ) (hr0 : 0 ≤ r) (y : Matrix κ κ ℚ_[l])
    (hy : ∀ a b, ‖y a b - (1 : Matrix κ κ ℚ_[l]) a b‖ ≤ r) :
    ∀ p q, ‖matrixInProof_937 y p q - (1 : Matrix (Option κ) (Option κ) ℚ_[l]) p q‖ ≤ r := by
  intro p q
  cases p <;> cases q
  · simp [matrixInProof_937, hr0]
  · simp [matrixInProof_937, hr0]
  · simp [matrixInProof_937, hr0]
  · simpa [matrixInProof_937, Matrix.one_apply] using hy _ _

end

def fullCondition_26 {n : ℕ} {R : Type} [CommRing R] (W : Fin n → Fin n → R) (Z : Matrix (Fin n) (Fin n) R) : R :=
  ∑ P, ∑ Q, W P Q * Z P Q

def matrixInProof_832 {n : ℕ} {R : Type} [CommRing R] (W : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R →ₗ[R] R where
  toFun := fullCondition_26 W
  map_add' Z Z' := by simp only [fullCondition_26, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r Z := by
    simp only [fullCondition_26, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by ring

section
variable {l : ℕ} [Fact l.Prime]

lemma padicIntNeZero {n c : ℕ}
    (hc : ∀ (G : Type) [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l])
      (ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l]) (G₂ : Subgroup G) (s : G), G₂.Normal → (∃ g ∈ G₂, ξ (ϱ (s * g)) ≠ 0) →
      ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
        (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧ ∀ g ∈ N, ξ (ϱ (s * g₁ * g)) ≠ 0)
    {G : Type} [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l]) (i : ℚ_[l] →+* ℂ) (W : Fin n → Fin n → ℂ)
    (G₂ : Subgroup G) (s : G) (hG₂ : G₂.Normal)
    (hw : ∃ g ∈ G₂, fullCondition_26 W ((ϱ (s * g)).map (i.comp PadicInt.Coe.ringHom)) ≠ 0) :
    ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
      (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧
      ∀ g ∈ N, fullCondition_26 W ((ϱ (s * g₁ * g)).map (i.comp PadicInt.Coe.ringHom)) ≠ 0 := by
  obtain ⟨g, hg, hz⟩ := hw
  letI : Module ℚ_[l] ℂ := Module.compHom ℂ i
  have hsmImpl : ∀ (a : ℚ_[l]) (z : ℂ), a • z = i a * z := fun a z => rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ_[l] ℂ,
      φ (fullCondition_26 W ((ϱ (s * g)).map (i.comp PadicInt.Coe.ringHom))) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hz ((Module.forall_dual_apply_eq_zero_iff ℚ_[l] _).1 h)
  set a : Fin n → Fin n → ℚ_[l] := fun P Q => φ (W P Q) with ha
  have hMatrix_15 : ∀ Z : Matrix (Fin n) (Fin n) ℤ_[l],
      φ (fullCondition_26 W (Z.map (i.comp PadicInt.Coe.ringHom))) = ∑ P, ∑ Q, (Z P Q : ℚ_[l]) * a P Q := by
    intro Z
    simp only [fullCondition_26, map_sum]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
    rw [Matrix.map_apply, mul_comm]
    have : (i.comp PadicInt.Coe.ringHom) (Z P Q) * W P Q = (Z P Q : ℚ_[l]) • W P Q := (hsmImpl _ _).symm
    rw [this, map_smul, smul_eq_mul]
  have onePoint_30 : ‖(l : ℚ_[l])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P Q, ‖(l : ℚ_[l]) ^ K * a P Q‖ ≤ 1 := by
    set A : ℝ := ∑ P, ∑ Q, ‖a P Q‖ + 1 with hAEqAdd
    have hA0Impl : 0 ≤ ∑ P, ∑ Q, ‖a P Q‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hA : 0 < A := by rw [hAEqAdd]; linarith
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hA) onePoint_30
    refine ⟨K, fun P Q => ?_⟩
    have haAImpl : ‖a P Q‖ ≤ A := by
      have h1 : ‖a P Q‖ ≤ ∑ Q', ‖a P Q'‖ :=
        Finset.single_le_sum (f := fun Q' => ‖a P Q'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ Q)
      have h2 : ∑ Q', ‖a P Q'‖ ≤ ∑ P', ∑ Q', ‖a P' Q'‖ :=
        Finset.single_le_sum (f := fun P' => ∑ Q', ‖a P' Q'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ P)
      rw [hAEqAdd]; linarith
    rw [norm_mul, norm_pow]
    calc ‖(l : ℚ_[l])‖ ^ K * ‖a P Q‖ ≤ (1 / A) * A := mul_le_mul hK.le haAImpl (norm_nonneg _) (by positivity)
      _ = 1 := by field_simp
  let cf : Fin n → Fin n → ℤ_[l] := fun P Q => ⟨(l : ℚ_[l]) ^ K * a P Q, hK P Q⟩
  let ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l] :=
    { toFun := fun Z => ∑ P, ∑ Q, Z P Q * cf P Q
      map_add' := fun Z Z' => by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r Z => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hξ : ∀ Z, ((ξ Z : ℤ_[l]) : ℚ_[l]) =
      (l : ℚ_[l]) ^ K * φ (fullCondition_26 W (Z.map (i.comp PadicInt.Coe.ringHom))) := by
    intro Z
    rw [hMatrix_15, Finset.mul_sum]
    show PadicInt.Coe.ringHom (∑ P, ∑ Q, Z P Q * cf P Q) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [map_mul]
    show (Z P Q : ℚ_[l]) * ((l : ℚ_[l]) ^ K * a P Q) = _
    ring
  have hValueNonneg_38 : (l : ℚ_[l]) ^ K ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have hValueNeZero_17 : ∀ Z, ξ Z ≠ 0 ↔ φ (fullCondition_26 W (Z.map (i.comp PadicInt.Coe.ringHom))) ≠ 0 := by
    intro Z
    constructor
    · intro h h'
      apply h
      have : ((ξ Z : ℤ_[l]) : ℚ_[l]) = 0 := by rw [hξ, h', mul_zero]
      exact Subtype.ext (this.trans PadicInt.coe_zero.symm)
    · intro h h'
      apply h
      have := hξ Z
      rw [h'] at this
      simp only [PadicInt.coe_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hValueNonneg_38
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, h6Impl⟩ := hc G ϱ ξ G₂ s hG₂ ⟨g, hg, (hValueNeZero_17 _).2 hφ⟩
  refine ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, fun g' hg' hΨ => ?_⟩
  exact (hValueNeZero_17 _).1 (h6Impl g' hg') (by rw [hΨ, map_zero])

end

lemma mulEqZero_33 {n : ℕ} {G : Type} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (hadj : ∀ g (m : ℕ), 0 < m → ρ g ∈ Algebra.adjoin ℂ {ρ g ^ m}) (W : Fin n → Fin n → ℂ)
    (H : Subgroup G) [H.Normal] (hH : H.index ≠ 0) (x : G)
    (h0 : ∀ h ∈ H, fullCondition_26 W (ρ (x * h)) = 0) : ∀ g, fullCondition_26 W (ρ (x * g)) = 0 := by
  intro g
  let Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ := matrixInProof_832 W ∘ₗ LinearMap.mulLeft ℂ (ρ x)
  have hΦ : ∀ Y, Φ Y = fullCondition_26 W (ρ x * Y) := fun Y => rfl
  have hm : 0 < H.index := Nat.pos_of_ne_zero hH
  have hpowImpl : ∀ t : ℕ, Φ ((ρ g ^ H.index) ^ t) = 0 := by
    intro t
    rw [hΦ, ← map_pow, ← map_pow, ← map_mul]
    exact h0 _ (H.pow_mem (H.pow_index_mem g) t)
  have hmem := hadj g H.index hm
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp0⟩ := hmem
  have hp : Polynomial.aeval (ρ g ^ H.index) p = ρ g := hp0
  have : Φ (ρ g) = 0 := by
    rw [← hp, Polynomial.aeval_eq_sum_range, map_sum]
    exact Finset.sum_eq_zero fun t _ => by rw [map_smul, hpowImpl, smul_zero]
  rwa [hΦ, ← map_mul] at this

section
variable (κ : Type) [Fintype κ] [DecidableEq κ] (D : ℕ)

def matrixCard_5 (R : Type) [CommRing R] :
    Matrix κ κ R →* Matrix (Fin (Fintype.card (Fin D → Option κ))) (Fin (Fintype.card (Fin D → Option κ))) R where
  toFun y := (matrixInProof_870 D (matrixInProof_937 y)).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm
  map_one' := by
    rw [matrixEqOne_122, matrixEqOne_137, Matrix.submatrix_one_equiv]
  map_mul' y z := by
    rw [matrixIdentity_1242, matrixIdentity_1270]
    exact (Matrix.submatrix_mul_equiv (matrixInProof_870 D (matrixInProof_937 y)) (matrixInProof_870 D (matrixInProof_937 z))
      (Fintype.equivFin _).symm (Fintype.equivFin _).symm (Fintype.equivFin _).symm).symm

variable {κ D}

lemma matrixCardIdentity_3 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : Matrix κ κ R) :
    (matrixCard_5 κ D R y).map f = matrixCard_5 κ D S (y.map f) := by
  simp only [matrixCard_5, MonoidHom.coe_mk, OneHom.coe_mk, matrixIdentity_909, matrixIdentity_1338, Matrix.submatrix_map]

lemma matrixCardLeR {l : ℕ} [Fact l.Prime] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y : Matrix κ κ ℚ_[l])
    (hy : ∀ a b, ‖(y - 1) a b‖ ≤ r) : ∀ P Q, ‖(matrixCard_5 κ D ℚ_[l] y - 1) P Q‖ ≤ r := by
  intro P Q
  have h1 : (1 : Matrix (Fin (Fintype.card (Fin D → Option κ))) (Fin (Fintype.card (Fin D → Option κ))) ℚ_[l]) P Q =
      (1 : Matrix (Fin D → Option κ) (Fin D → Option κ) ℚ_[l]) ((Fintype.equivFin _).symm P)
        ((Fintype.equivFin _).symm Q) := by
    rw [← Matrix.submatrix_one_equiv (Fintype.equivFin (Fin D → Option κ)).symm]
    rfl
  rw [Matrix.sub_apply, h1]
  exact normLeR_10 r hr0 hr1 _ (matrixLeR r hr0 y (fun a b => by rw [← Matrix.sub_apply]; exact hy a b)) D _ _

end

theorem gMemMvPolynomial_7 (hD : E.PrimeMatrixCondition_10)
    (cardInProof_125 : ∀ (n l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : Matrix (Fin n) (Fin n) ℚ_[l]),
      (∀ a b, ‖(g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → IsUnit g → ∀ m : ℕ, 0 < m →
        g.map i ∈ Algebra.adjoin ℂ {g.map i ^ m}) :
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ), ∃ c : ℕ, ∀ (G : Type) [Group G]
    (ϱ : G →* Matrix κ κ ℚ_[l]) (i : ℚ_[l] →+* ℂ) (Q : Fin s → MvPolynomial (κ × κ) ℂ) (G₂ : Subgroup G) (g₀ : G),
    (∀ g a b, ‖(ϱ g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → G₂.Normal → G₂.index ≠ 0 →
    (∀ j, (Q j).totalDegree ≤ d ∧ ∃ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0) →
    ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (ε : ℝ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧ 0 < ε ∧
      (∀ g ∈ G₂, (∀ a b, ‖(ϱ g - 1) a b‖ < ε) → g ∈ N) ∧
      ∀ g ∈ N, ∀ j, MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (Q j) ≠ 0 := by
  intro κ _ _ l _ d s
  obtain ⟨c, hc⟩ := hD (Fintype.card (Fin (s * d) → Option κ)) l
  refine ⟨c, ?_⟩
  intro G _ ϱ i Q G₂ g₀ hρ hG₂ hidx hQ
  have onePoint_30 : ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  have realInProof_32 : 0 < ‖(l : ℚ_[l])‖ := by
    rw [Padic.norm_p]
    have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    positivity
  have onePoint_34 : ‖(l : ℚ_[l])‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) onePoint_30
  have hNormLeX : ∀ g a b, ‖ϱ g a b‖ ≤ 1 := by
    intro g a b
    have : ϱ g a b = (ϱ g - 1) a b + (1 : Matrix κ κ ℚ_[l]) a b := by simp
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le ((hρ g a b).trans onePoint_34) (matrixLeOne_6 a b))
  let matrixInProof_974 : G → Matrix κ κ ℤ_[l] := fun g => Matrix.of fun a b => (⟨ϱ g a b, hNormLeX g a b⟩ : ℤ_[l])
  have hZ0 : ∀ g, (matrixInProof_974 g).map PadicInt.Coe.ringHom = ϱ g := fun g => by ext a b; rfl
  have hinj : Function.Injective (fun M : Matrix κ κ ℤ_[l] => M.map PadicInt.Coe.ringHom) :=
    Matrix.map_injective (fun x y h => Subtype.ext h)
  let matrixInProof_975 : G →* Matrix κ κ ℤ_[l] :=
    { toFun := matrixInProof_974
      map_one' := hinj (by
        show (matrixInProof_974 1).map _ = (1 : Matrix κ κ ℤ_[l]).map _
        rw [hZ0, map_one, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun g h => hinj (by
        show (matrixInProof_974 (g * h)).map _ = (matrixInProof_974 g * matrixInProof_974 h).map _
        rw [hZ0, map_mul, Matrix.map_mul, hZ0, hZ0]) }
  have hZImpl : ∀ g, (matrixInProof_975 g).map PadicInt.Coe.ringHom = ϱ g := hZ0
  let realInProof_38 : G →* _ := (matrixCard_5 κ (s * d) ℤ_[l]).comp matrixInProof_975
  let realInProof_96 : G →* Matrix _ _ ℂ := (i.comp PadicInt.Coe.ringHom).mapMatrix.toMonoidHom.comp realInProof_38
  have hPadicIntEqMul : ∀ g, (realInProof_38 g).map PadicInt.Coe.ringHom = matrixCard_5 κ (s * d) ℚ_[l] (ϱ g) := by
    intro g
    show (matrixCard_5 κ (s * d) ℤ_[l] (matrixInProof_975 g)).map _ = _
    rw [matrixCardIdentity_3, hZImpl]
  have continuousInProof_99 : ∀ g, realInProof_96 g = (matrixCard_5 κ (s * d) ℚ_[l] (ϱ g)).map i := by
    intro g
    show (realInProof_38 g).map (i.comp PadicInt.Coe.ringHom) = _
    rw [← hPadicIntEqMul, Matrix.map_map]
    rfl
  have hadj : ∀ g (m : ℕ), 0 < m → realInProof_96 g ∈ Algebra.adjoin ℂ {realInProof_96 g ^ m} := by
    intro g m hm
    rw [continuousInProof_99]
    refine cardInProof_125 _ l i _ (matrixCardLeR _ (by positivity) onePoint_34 (ϱ g) (hρ g)) ?_ m hm
    exact (Group.isUnit g).map ((matrixCard_5 κ (s * d) ℚ_[l]).comp ϱ)
  have comapAlgebraMap_11 : ∀ P : MvPolynomial (κ × κ) ℂ, P.totalDegree ≤ s * d → ∃ W : Fin _ → Fin _ → ℂ,
      ∀ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) P = fullCondition_26 W (realInProof_96 g) := by
    intro P hP
    obtain ⟨w, hw⟩ := matrixConditionGtMvPolynomial (s * d) P hP
    refine ⟨fun P' Q' => w ((Fintype.equivFin _).symm P') ((Fintype.equivFin _).symm Q'), fun g => ?_⟩
    have h1 := hw ((ϱ g).map i)
    rw [continuousInProof_99, matrixCardIdentity_3]
    refine h1.trans ?_
    simp only [fullCondition_26]
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun p => ?_))
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun q => ?_))
    simp [matrixCard_5]
  have hdegImpl : ∀ S : Finset (Fin s), (∏ j ∈ S, Q j).totalDegree ≤ s * d := by
    intro S
    refine (MvPolynomial.totalDegree_finsetProd S Q).trans ?_
    refine (Finset.sum_le_card_nsmul S _ d (fun j _ => (hQ j).1)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right d ((Finset.card_le_univ S).trans (by simp))
  have binaryPolynomialLam : ∀ S : Finset (Fin s), ∃ g : G, ∀ j ∈ S, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j S hj ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨WF, hOverEqArithmetic⟩ := comapAlgebraMap_11 _ (hdegImpl S)
      have hFg : fullCondition_26 WF (realInProof_96 g) ≠ 0 := by
        rw [← hOverEqArithmetic, map_prod]
        exact Finset.prod_ne_zero_iff.mpr hg
      obtain ⟨g₁, -, N, M, hN1, -, hPowBound_4, -, -, hPowEqLeTrans_9⟩ := padicIntNeZero hc realInProof_38 i WF ⊤ g (by infer_instance)
        ⟨1, Subgroup.mem_top _, by rw [mul_one]; exact hFg⟩
      haveI := hN1
      have hNi : N.index ≠ 0 := by rwa [Subgroup.relIndex_top_right] at hPowBound_4
      obtain ⟨g', hg'⟩ := (hQ j).2
      obtain ⟨MulLeftRightNsmulMemTheory, hWLePow⟩ := comapAlgebraMap_11 (Q j) ((hQ j).1.trans (Nat.le_mul_of_pos_left d j.pos))
      have hex : ∃ h ∈ N, fullCondition_26 MulLeftRightNsmulMemTheory (realInProof_96 (g * g₁ * h)) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have := mulEqZero_33 realInProof_96 hadj MulLeftRightNsmulMemTheory N hNi (g * g₁) hcon ((g * g₁)⁻¹ * g')
        rw [mul_inv_cancel_left, ← hWLePow] at this
        exact hg' this
      obtain ⟨h, hh, hNeInProof⟩ := hex
      refine ⟨g * g₁ * h, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with rfl | hMemFilterIdentity_6
      · rwa [hWLePow]
      · have h2 : MvPolynomial.eval (fun a => i (ϱ (g * g₁ * h) a.1 a.2)) (∏ j ∈ S, Q j) ≠ 0 := by
          rw [hOverEqArithmetic]
          exact hPowEqLeTrans_9 h hh
        rw [map_prod] at h2
        exact Finset.prod_ne_zero_iff.mp h2 j' hMemFilterIdentity_6
  obtain ⟨valuationLtIsAlgebraic, hgs⟩ := binaryPolynomialLam Finset.univ
  obtain ⟨WF, hOverEqArithmetic⟩ := comapAlgebraMap_11 _ (hdegImpl Finset.univ)
  haveI := hG₂
  have hGalEqBy : ∃ h₀ ∈ G₂, fullCondition_26 WF (realInProof_96 (g₀ * h₀)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have := mulEqZero_33 realInProof_96 hadj WF G₂ hidx g₀ hcon (g₀⁻¹ * valuationLtIsAlgebraic)
    rw [mul_inv_cancel_left, ← hOverEqArithmetic, map_prod] at this
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hgs j (Finset.mem_univ j)) this
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, h6Impl⟩ := padicIntNeZero hc realInProof_38 i WF G₂ g₀ hG₂ hGalEqBy
  refine ⟨g₁, hg₁, N, ‖(l : ℚ_[l])‖ ^ M, h1, h2, h3, h4, by positivity, ?_, ?_⟩
  · intro g hg finsuppSingle_53
    apply h5 g hg
    intro P Q'
    have valuationAlgebraMap_5 := matrixCardLeR (D := s * d) (‖(l : ℚ_[l])‖ ^ M) (by positivity) (pow_le_one₀ (norm_nonneg _) onePoint_30)
      (ϱ g) (fun a b => (finsuppSingle_53 a b).le) P Q'
    have hcoe : (((realInProof_38 g - 1) P Q' : ℤ_[l]) : ℚ_[l]) = (matrixCard_5 κ (s * d) ℚ_[l] (ϱ g) - 1) P Q' := by
      rw [← hPadicIntEqMul]
      by_cases h : P = Q' <;> simp [Matrix.one_apply, h] <;> rfl
    have key : ‖((realInProof_38 g - 1) P Q' : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(M : ℤ)) := by
      rw [PadicInt.norm_def, hcoe, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← Padic.norm_p]
      exact valuationAlgebraMap_5
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ M).mp key)
  · intro g hg j
    have h' : MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (∏ j ∈ Finset.univ, Q j) ≠ 0 := by
      rw [hOverEqArithmetic]
      exact h6Impl g hg
    rw [map_prod] at h'
    exact Finset.prod_ne_zero_iff.mp h' j (Finset.mem_univ j)

theorem ringHomMapMatrix (hN : NumberFieldMvPolynomialCondition_2) : PrimeMatrixCondition_6 :=
  gMemMvPolynomial_7 E.submoduleSpanInProof_25 (fun n l _ i g hg hu m hm =>
    (hN n).2.2 (g.map i) m (hu.map (RingHom.mapMatrix i)) ((hN n).1 l i g hg) hm)

theorem fullCondition_47 : PrimeMatrixCondition_6 := ringHomMapMatrix fullCondition_3
