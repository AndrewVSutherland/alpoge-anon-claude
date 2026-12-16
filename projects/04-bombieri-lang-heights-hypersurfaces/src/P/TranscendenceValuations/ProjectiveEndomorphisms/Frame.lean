import P.TranscendenceValuations.ProjectiveEndomorphisms.GeneralPosition
import P.TranscendenceValuations.ProjectiveEndomorphisms.DPosPull

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (MvPolynomialCarrier K N)}

theorem mvPolynomialIdentity_13 {σ : Type} {G : MvPolynomial σ K} (h : G.IsHomogeneous m) (c : K) (x : σ → K) :
    eval (c • x) G = c ^ m * eval x G := FunctionFieldHeights.mvPolynomialIdentity_14 h c x
theorem evalIdentity_8 {σ τ : Type} (F : σ → MvPolynomial τ K) (G : MvPolynomial σ K) (x : τ → K) :
    eval x (bind₁ F G) = eval (fun i => eval x (F i)) G := eval₂Hom_bind₁ _ _ _ _
theorem evalEqAeval {σ : Type} (s : K →+* L) (G : MvPolynomial σ K) (x : σ → K) : eval (s ∘ x) (map s G) = s (eval x G) := by
  rw [eval_map, eval₂_comp]

section
variable {p q : MvPolynomialCarrier K N → Prop}
theorem gEqZero : GeneralPositionImpl k X ↔ ∀ (G : ModelEmbZetaZetaData K N) m, G.IsHomogeneous m → m ≤ k → (∀ x ∈ X, eval x G = 0) → G = 0 :=
  ⟨fun h G m a b c => by_contra fun n => h ⟨G, m, n, a, b, fun x y z => z (c x y)⟩,
    fun h ⟨G, m, n, a, b, c⟩ => n (h G m a b fun x y => by_contra (c x y))⟩
theorem subalgebraMvPolynomial.mono (h : subalgebraMvPolynomial k X p) (a : k ≤ l) (b : Y ⊆ X) (c : ∀ x ∈ Y, p x → q x) : subalgebraMvPolynomial l Y q :=
  let ⟨G, m, n, u, v, w⟩ := h
  ⟨G, m, n, u, v.trans a, fun x y z => c x y (w x (b y) z)⟩
theorem oneNeZeroIsHomogeneousOne (h : ∀ x ∈ X, p x) : subalgebraMvPolynomial k X p := ⟨1, 0, one_ne_zero, isHomogeneous_one _ _, k.zero_le, fun x y _ => h x y⟩
theorem subalgebraMvPolynomial.depGt (h : subalgebraMvPolynomial k X p) (h' : subalgebraMvPolynomial l X q) : subalgebraMvPolynomial (k + l) X fun x => p x ∧ q x :=
  let ⟨G, m, n, u, v, w⟩ := h
  let ⟨G', m', n', u', v', w'⟩ := h'
  ⟨G * G', m + m', mul_ne_zero n n', u.mul u', add_le_add v v', fun x y z =>
    ⟨w x y (left_ne_zero_of_mul (map_mul (eval x) G G' ▸ z)), w' x y (right_ne_zero_of_mul (map_mul (eval x) G G' ▸ z))⟩⟩
theorem subalgebraMvPolynomial.all {ι : Type} (s : Finset ι) {p : ι → MvPolynomialCarrier K N → Prop} (h : ∀ i ∈ s, subalgebraMvPolynomial k X (p i)) :
    subalgebraMvPolynomial (s.card * k) X fun x => ∀ i ∈ s, p i x := by
  induction s using Finset.cons_induction with
  | empty => exact oneNeZeroIsHomogeneousOne (by simp)
  | cons a s n ih =>
    exact ((ih fun i b => h i (Finset.mem_cons_of_mem b)).depGt (h a (Finset.mem_cons_self _ _))).mono
      (by rw [Finset.card_cons, add_mul, one_mul]) subset_rfl fun x _ y => (Finset.forall_mem_cons _ _).2 y.symm
theorem GeneralPositionImpl.mono (h : GeneralPositionImpl k X) (a : l ≤ k) (b : X ⊆ Y) : GeneralPositionImpl l Y := fun c => h (c.mono a b fun _ _ => id)
theorem GeneralPositionImpl.aevalIdentity_24 (h : GeneralPositionImpl (k + l) X) (h' : subalgebraMvPolynomial l X p) : GeneralPositionImpl k {x ∈ X | p x} := fun ⟨G, m, n, u, v, w⟩ =>
  h ((subalgebraMvPolynomial.depGt (p := fun x => eval x G ≠ 0) ⟨G, m, n, u, v, fun _ _ => id⟩ h').mono le_rfl subset_rfl
    fun x y z => w x ⟨y, z.2⟩ z.1)
theorem GeneralPositionImpl.ex (h : GeneralPositionImpl k X) (h' : subalgebraMvPolynomial k X p) : ∃ x ∈ X, p x := by
  by_contra! n
  exact h (h'.mono le_rfl subset_rfl n)
theorem GeneralPositionImpl.smul (h : GeneralPositionImpl k X) (a : ∀ x ∈ X, ∃ c : K, c ≠ 0 ∧ c • x ∈ Y) : GeneralPositionImpl k Y :=
  gEqZero.2 fun G m u v w => gEqZero.1 h G m u v fun x y =>
    let ⟨c, c0, z⟩ := a x y
    (mul_eq_zero.1 ((mvPolynomialIdentity_13 u c x).symm.trans (w _ z))).resolve_left (pow_ne_zero _ c0)
end

theorem isHomogeneousEqEval_4 {σ : Type} (s : K →+* L) {a : L} (h : a ≠ 0) : ∃ (φ : L →+ K) (Φ : MvPolynomial σ L → MvPolynomial σ K),
    φ a ≠ 0 ∧ (∀ b t, φ (b * s t) = φ b * t) ∧ ∀ H, (∀ μ, (Φ H).coeff μ = φ (H.coeff μ)) ∧
      (∀ m, H.IsHomogeneous m → (Φ H).IsHomogeneous m) ∧ ∀ x, eval x (Φ H) = φ (eval (s ∘ x) H) := by
  classical
  let _ := s.toAlgebra
  obtain ⟨φ, hφ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff K a).1 h)
  have e : ∀ b t, φ (b * s t) = φ b * t := fun b t => by
    rw [mul_comm, mul_comm (φ b)]; exact map_smul φ t b
  have c : ∀ (H : MvPolynomial σ L) μ, (∑ ν ∈ H.support, monomial ν (φ (H.coeff ν))).coeff μ = φ (H.coeff μ) := fun H μ => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with z
    exacts [rfl, by rw [not_not.1 z, map_zero]]
  refine ⟨φ.toAddMonoidHom, _, hφ, e, fun H => ⟨c H, fun m u μ z => u fun y => z (by rw [c, y, map_zero]), fun x => ?_⟩⟩
  rw [eval_eq (s ∘ x), map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [eval_monomial, ← e, map_finsuppProd]
  simp only [map_pow]
  rfl
theorem evalEqMonomial (s : K →+* L) : GeneralPositionImpl k ((s ∘ ·) '' X) ↔ GeneralPositionImpl k X := by
  refine ⟨fun h => gEqZero.2 fun G m u v w => map_injective s s.injective ((gEqZero.1 h _ m (u.map s) v ?_).trans
    (map_zero _).symm), fun h => gEqZero.2 fun H m u v w => MvPolynomial.ext _ _ fun μ => by_contra fun n => ?_⟩
  · rintro _ ⟨x, y, rfl⟩
    rw [evalEqAeval, w x y, map_zero]
  · obtain ⟨φ, Φ, a, -, b⟩ := isHomogeneousEqEval_4 (σ := Fin (N + 1)) s n
    rw [← (b H).1, gEqZero.1 h _ m ((b H).2.1 m u) v fun x y => by rw [(b H).2.2, w _ ⟨x, y, rfl⟩, map_zero]] at a
    exact a rfl
theorem subalgebraMvPolynomial.map (s : K →+* L) {p : MvPolynomialCarrier K N → Prop} (h : subalgebraMvPolynomial k X p) : subalgebraMvPolynomial k ((s ∘ ·) '' X) fun y => ∃ x ∈ X, p x ∧ s ∘ x = y := by
  obtain ⟨G, m, n, u, v, w⟩ := h
  refine ⟨_, m, (map_ne_zero_iff _ (map_injective s s.injective)).2 n, u.map s, v, ?_⟩
  rintro _ ⟨x, y, rfl⟩ z
  exact ⟨x, y, w x y fun a => z (by rw [evalEqAeval, a, map_zero]), rfl⟩

theorem mvPolynomialEqG_4 {σ ι : Type} [Fintype ι] {F : ι → MvPolynomial σ K} (h : ∀ i, (F i).IsHomogeneous e) {G : MvPolynomial σ K}
    (u : G.IsHomogeneous (m + e)) (v : G ∈ Ideal.span (Set.range F)) :
    ∃ q : ι → MvPolynomial σ K, (∀ i, (q i).IsHomogeneous m) ∧ ∑ i, q i * F i = G := by
  obtain ⟨p, hp⟩ := Ideal.mem_span_range_iff_exists_fun.1 v
  refine ⟨fun i => homogeneousComponent m (p i), fun i => homogeneousComponent_isHomogeneous _ _, ?_⟩
  have h2 := congrArg (fun A => (FunctionFieldHeights.mvPolynomialPolynomial_8 A).coeff (m + e)) hp
  simp only [FunctionFieldHeights.polynomialIdentity_23 u, Polynomial.coeff_C_mul_X_pow, if_true] at h2
  rw [← h2, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, FunctionFieldHeights.polynomialIdentity_23 (h i), ← mul_assoc, Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C, FunctionFieldHeights.coeffEqHomogeneousComponent]
namespace EncPrimrecCondition
variable (f : EncPrimrecCondition K N e)
theorem null : ∃ n, ∀ i, MvPolynomial.X i ^ n ∈ Ideal.span (Set.range f.F) := by
  have : ∀ i, MvPolynomial.X i ∈ (Ideal.span (Set.range f.F)).radical := fun i => by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K)]
    intro y hy
    rw [aeval_X, f.wEqZero y fun i => hy _ (Ideal.subset_span ⟨i, rfl⟩)]
    rfl
  choose n hn using this
  exact ⟨_, fun i => Ideal.pow_mem_of_pow_mem _ (hn i) (Finset.le_sup (Finset.mem_univ i))⟩
theorem mvPolynomialEqZero_3 (φ : ModelEmbZetaZetaData K N →+* L) (h : ∀ i, φ (f.F i) = 0) (i) : φ (MvPolynomial.X i) = 0 :=
  let ⟨n, hn⟩ := f.null
  eq_zero_of_pow_eq_zero ((map_pow φ _ n).symm.trans
    ((Ideal.span_le (I := RingHom.ker φ)).2 (by rintro _ ⟨j, rfl⟩; exact h j) (hn i)))
theorem arithmeticActionNeZero {x : MvPolynomialCarrier K N} (h : x ≠ 0) : f.arithmeticActionImpl x ≠ 0 := fun z =>
  h (funext fun i => (eval_X i).symm.trans (f.mvPolynomialEqZero_3 (eval x) (congrFun z) i))
theorem actIdentity (c : K) (x : MvPolynomialCarrier K N) : f.arithmeticActionImpl (c • x) = c ^ e • f.arithmeticActionImpl x := funext fun i => mvPolynomialIdentity_13 (f.hom i) c x
theorem evalIdentity_56 (G : ModelEmbZetaZetaData K N) (x : MvPolynomialCarrier K N) : eval x (bind₁ f.F G) = eval (f.arithmeticActionImpl x) G := evalIdentity_8 _ _ _
theorem bindNeZero (e0 : 0 < e) {G : ModelEmbZetaZetaData K N} (h : G ≠ 0) : bind₁ f.F G ≠ 0 := fun z => by
  let s := algebraMap K (AlgebraicClosure K)
  refine h (map_injective s s.injective (FunctionFieldHeights.EncPrimrecCondition.injectivePull ⟨fun i => MvPolynomial.map s (f.F i), e, e0,
    fun i => (f.hom i).map s, fun y a => f.wEqZero y fun i => (eval_map _ _ _).symm.trans (a i)⟩ ?_))
  rw [map_zero, map_zero]
  exact (map_bind₁ _ _ _).symm.trans (by rw [z, map_zero])
def map (s : K →+* L) : EncPrimrecCondition L N e := ⟨fun i => MvPolynomial.map s (f.F i), fun i => (f.hom i).map s, fun y h =>
  funext fun i => by simpa using f.mvPolynomialEqZero_3 ((aeval y).toRingHom.comp (MvPolynomial.map s)) h i⟩
theorem wittVectorEqArithmeticAction (s : K →+* L) (x : MvPolynomialCarrier K N) : (f.map s).arithmeticActionImpl (s ∘ x) = s ∘ f.arithmeticActionImpl x := funext fun _ => evalEqAeval _ _ _
def comp (g : EncPrimrecCondition K N e') : EncPrimrecCondition K N (e * e') := ⟨fun i => bind₁ f.F (g.F i), fun i => (g.hom i).aeval _ f.hom,
  fun y h => f.wEqZero y (congrFun (g.wEqZero _ fun i => (aeval_bind₁ _ _ _).symm.trans (h i)))⟩
theorem actIdentity_6 (g : EncPrimrecCondition K N e') (x : MvPolynomialCarrier K N) : (f.comp g).arithmeticActionImpl x = g.arithmeticActionImpl (f.arithmeticActionImpl x) := funext fun _ => evalIdentity_8 _ _ _
def finrankEqSubmodule (K : Type) [Field K] (N m : ℕ) : EncPrimrecCondition K N m := ⟨fun i => MvPolynomial.X i ^ m, fun i => isHomogeneous_X_pow i m,
  fun y h => funext fun i => eq_zero_of_pow_eq_zero (n := m) (by simpa only [map_pow, aeval_X] using h i)⟩
theorem arithmeticActionEqPow_3 (x : MvPolynomialCarrier K N) : (finrankEqSubmodule K N m).arithmeticActionImpl x = x ^ m := funext fun _ => by simp [finrankEqSubmodule, arithmeticActionImpl]
def isHomogeneousEqMatrix : ∀ n, EncPrimrecCondition K N (e ^ n)
  | 0 => finrankEqSubmodule K N 1
  | n + 1 => (isHomogeneousEqMatrix n).comp f
theorem arithmeticActionIdentity_35 (n : ℕ) (x : MvPolynomialCarrier K N) : (f.isHomogeneousEqMatrix n).arithmeticActionImpl x = f.arithmeticActionImpl^[n] x := by
  induction n with
  | zero => exact (arithmeticActionEqPow_3 x).trans (pow_one x)
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; exact actIdentity_6 _ _ _
def natDegreeNeEval (u : GL (Fin (N + 1)) K) : EncPrimrecCondition K N 1 := ⟨fun i => ∑ j, C (u.1 i j) * MvPolynomial.X j,
  fun _ => IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _, fun y h =>
    mulVec_injective_iff_isUnit.2 (u.isUnit.map (algebraMap K (AlgebraicClosure K)).mapMatrix)
      (funext fun i => by simpa [mulVec, dotProduct] using h i)⟩
theorem arithmeticActionIdentity_33 (u : GL (Fin (N + 1)) K) (x : MvPolynomialCarrier K N) : (natDegreeNeEval u).arithmeticActionImpl x = u.1 *ᵥ x :=
  funext fun _ => by simp [natDegreeNeEval, arithmeticActionImpl, mulVec, dotProduct]
def ofRealIdentity_3 (h : e = e') : EncPrimrecCondition K N e' := ⟨f.F, h ▸ f.hom, f.wEqZero⟩
def conj (u v : GL (Fin (N + 1)) K) : EncPrimrecCondition K N e := (((natDegreeNeEval u⁻¹).comp f).comp (natDegreeNeEval v)).ofRealIdentity_3 (by simp)
theorem conjEqMatrix (u v : GL (Fin (N + 1)) K) (x : MvPolynomialCarrier K N) : (f.conj u v).arithmeticActionImpl (u.1 *ᵥ x) = v.1 *ᵥ f.arithmeticActionImpl x :=
  (actIdentity_6 _ _ _).trans (by rw [actIdentity_6, arithmeticActionIdentity_33, arithmeticActionIdentity_33, mulVec_mulVec, u.inv_mul, one_mulVec])
theorem diagonalEqZero {G : Fin (N + 1) → ModelEmbZetaZetaData K N} (h : ∀ i, (G i).IsHomogeneous e) (c : ∀ i j, f.F i * G j = f.F j * G i) :
    ∃ t : K, ∀ i, G i = C t * f.F i := by
  obtain ⟨n, hn⟩ := f.null
  choose q q1Impl q2Impl using fun i => mvPolynomialEqG_4 f.hom (isHomogeneous_X_pow i (n + e))
    (Ideal.pow_mem_of_pow_mem _ (hn i) (Nat.le_add_right _ _))
  have a : ∀ i j, MvPolynomial.X i ^ (n + e) * G j = (∑ l, q i l * G l) * f.F j := fun i j => by
    rw [← q2Impl, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, c]; ring
  obtain ⟨j, hj⟩ : ∃ j, f.F j ≠ 0 := by
    by_contra! z
    exact pow_ne_zero _ (X_ne_zero 0) ((q2Impl 0).symm.trans (by simp [z]))
  have b := IsHomogeneous.sum Finset.univ _ _ fun l _ => (q1Impl 0 l).mul (h l)
  refine ⟨(∑ l, q 0 l * G l).coeff (Finsupp.single 0 (n + e)), fun i =>
    mul_left_cancel₀ (pow_ne_zero (n + e) (X_ne_zero 0)) ?_⟩
  rw [a, ← mul_assoc, mul_comm _ (C _), C_mul_X_pow_eq_monomial]
  refine congrArg (· * _) (eq_monomial_of_support_subset_singleton fun μ z => by_contra fun y => ?_)
  have d : μ.degree = n + e := by_contra fun w => mem_support_iff.1 z (b.coeff_eq_zero w)
  obtain ⟨l, analyticAtInProof, hl⟩ : ∃ l, l ≠ 0 ∧ μ l ≠ 0 := by
    by_contra! w
    have : μ = Finsupp.single 0 (μ 0) := Finsupp.ext fun l => by
      by_cases u : l = 0
      · simp [u]
      · simp [u, w l u]
    rw [this, Finsupp.degree_single] at d
    exact y (d ▸ this)
  have w : MvPolynomial.X l ^ (n + e) * ∑ l, q 0 l * G l = MvPolynomial.X 0 ^ (n + e) * ∑ i, q l i * G i :=
    mul_right_cancel₀ hj (by rw [mul_assoc, mul_assoc, ← a, ← a, mul_left_comm])
  replace w := congrArg (·.coeff (Finsupp.single l (n + e) + μ)) w
  beta_reduce at w
  rw [X_pow_eq_monomial, X_pow_eq_monomial, coeff_monomial_mul, coeff_monomial_mul', if_neg, one_mul] at w
  · exact mem_support_iff.1 z w
  · have := Finset.add_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l) (Finset.mem_univ 0) analyticAtInProof
    rw [← Finsupp.degree_eq_sum, d] at this
    rw [Finsupp.single_le_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne analyticAtInProof.symm]
    omega
theorem mulIdentity_528 {G : Fin (N + 1) → ModelEmbZetaZetaData K N} (h : ∀ i, (G i).IsHomogeneous e) (g : GeneralPositionImpl (2 * e) X)
    (c : ∀ x ∈ X, ∀ i j, f.arithmeticActionImpl x i * eval x (G j) = f.arithmeticActionImpl x j * eval x (G i)) : ∃ t : K, ∀ i, G i = C t * f.F i :=
  f.diagonalEqZero h fun i j => sub_eq_zero.1 (gEqZero.1 g _ _ (((f.hom i).mul (h j)).sub ((f.hom j).mul (h i))) (two_mul e).ge
    fun x y => by rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.2 (c x y i j))
variable {f}
theorem IdealMvPolynomialBaseDenData.comp {g : EncPrimrecCondition K N e'} {Z : Set (MvPolynomialCarrier K N)} (h : f.IdealMvPolynomialBaseDenData X Y) (h' : g.IdealMvPolynomialBaseDenData Y Z) : (f.comp g).IdealMvPolynomialBaseDenData X Z := fun x a =>
  let ⟨c, c0, b⟩ := h x a
  let ⟨d, d0, b'⟩ := h' _ b
  ⟨d * c ^ e', mul_ne_zero d0 (pow_ne_zero _ c0), by rwa [actIdentity_6, ← smul_smul, ← actIdentity]⟩
theorem IdealMvPolynomialBaseDenData.map (h : f.IdealMvPolynomialBaseDenData X Y) (s : K →+* L) : (f.map s).IdealMvPolynomialBaseDenData ((s ∘ ·) '' X) ((s ∘ ·) '' Y) := by
  rintro _ ⟨x, a, rfl⟩
  obtain ⟨c, c0, b⟩ := h x a
  exact ⟨s c, (map_ne_zero s).2 c0, _, b, by rw [wittVectorEqArithmeticAction]; exact funext fun i => map_mul s _ _⟩
theorem IdealMvPolynomialBaseDenData.conj (h : f.IdealMvPolynomialBaseDenData X Y) (u v : GL (Fin (N + 1)) K) : (f.conj u v).IdealMvPolynomialBaseDenData ((u.1 *ᵥ ·) '' X) ((v.1 *ᵥ ·) '' Y) := by
  rintro _ ⟨x, a, rfl⟩
  obtain ⟨c, c0, b⟩ := h x a
  exact ⟨c, c0, _, b, by rw [conjEqMatrix]; exact mulVec_smul _ _ _⟩
theorem IdealMvPolynomialBaseDenData.pull (h : f.IdealMvPolynomialBaseDenData X Y) (e0 : 0 < e) {p : MvPolynomialCarrier K N → Prop} (o : subalgebraMvPolynomial k Y p) :
    subalgebraMvPolynomial (e * k) X fun x => ∃ c : K, c ≠ 0 ∧ c • f.arithmeticActionImpl x ∈ Y ∧ p (c • f.arithmeticActionImpl x) :=
  let ⟨G, m, n, u, v, w⟩ := o
  ⟨_, e * m, f.bindNeZero e0 n, u.aeval _ f.hom, Nat.mul_le_mul_left _ v, fun x y z => (h x y).imp fun c a =>
    ⟨a.1, a.2, w _ a.2 (by rw [mvPolynomialIdentity_13 u, ← f.evalIdentity_56]; exact mul_ne_zero (pow_ne_zero _ a.1) z)⟩⟩
theorem IdealMvPolynomialBaseDenData.push (h : f.IdealMvPolynomialBaseDenData X Y) (e0 : 0 < e) (g : GeneralPositionImpl (e * k) X) : GeneralPositionImpl k Y := fun o =>
  g ((h.pull e0 o).mono le_rfl subset_rfl fun _ _ ⟨_, _, _, z⟩ => z)
theorem sizeBound (f : EncPrimrecCondition L N e) (s : K →+* L) (g : GeneralPositionImpl (2 * e) X)
    (h : ∀ x ∈ X, ∃ (c : L) (y : MvPolynomialCarrier K N), f.arithmeticActionImpl (s ∘ x) = c • s ∘ y) :
    ∃ (f₁ : EncPrimrecCondition K N e) (t : L), t ≠ 0 ∧ ∀ i, MvPolynomial.map s (f₁.F i) = C t * f.F i := by
  obtain ⟨j, μ, hj⟩ : ∃ j μ, (f.F j).coeff μ ≠ 0 := by
    by_contra! z
    exact f.arithmeticActionNeZero one_ne_zero (funext fun i => (congrArg _ (MvPolynomial.ext _ 0 (z i))).trans (map_zero _))
  obtain ⟨φ, Φ, a, b, d⟩ := isHomogeneousEqEval_4 (σ := Fin (N + 1)) s hj
  obtain ⟨t, ht⟩ := f.mulIdentity_528 (fun i => ((d _).2.1 e (f.hom i)).map s) ((evalEqMonomial s).2 g) (by
    rintro _ ⟨x, y, rfl⟩ i j
    obtain ⟨c, z, w⟩ := h x y
    have : ∀ i, eval (s ∘ x) (f.F i) = c * s (z i) := congrFun w
    simp only [evalEqAeval, (d _).2.2, arithmeticActionImpl, this, b, map_mul]
    ring)
  have t0 : t ≠ 0 := fun z => a (by simpa [z, coeff_map, (d _).1] using congrArg (·.coeff μ) (ht j))
  refine ⟨⟨_, fun i => (d _).2.1 e (f.hom i), fun y w => funext fun i => ?_⟩, t, t0, ht⟩
  let _ := ((algebraMap L (AlgebraicClosure L)).comp s).toAlgebra
  let ψ : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  refine (map_eq_zero ψ).1 (congrFun (f.wEqZero (fun i => ψ (y i)) fun i => ?_) i)
  have := congrArg (aeval fun i => ψ (y i)) (ht i)
  rw [aeval_def, eval₂_map] at this
  replace this := (comp_aeval_apply y ψ _).trans this
  rw [w, map_zero, map_mul, aeval_C] at this
  exact (mul_eq_zero.1 this.symm).resolve_left ((map_ne_zero _).2 t0)
end EncPrimrecCondition
theorem GeneralPositionImpl.natDegreeNeEval (h : GeneralPositionImpl k X) (u : GL (Fin (N + 1)) K) : GeneralPositionImpl k ((u.1 *ᵥ ·) '' X) :=
  EncPrimrecCondition.IdealMvPolynomialBaseDenData.push (f := EncPrimrecCondition.natDegreeNeEval u) (fun x a => ⟨1, one_ne_zero, x, a, by rw [one_smul, EncPrimrecCondition.arithmeticActionIdentity_33]⟩) one_pos
    (by rwa [one_mul])

def Frame (X : Set (MvPolynomialCarrier K N)) : Prop := (1 : MvPolynomialCarrier K N) ∈ X ∧ ∀ i, ∃ c : K, c ≠ 0 ∧ Pi.single i c ∈ X
theorem existsFrame (h : GeneralPositionImpl (N + 1) X) : ∃ u : GL (Fin (N + 1)) K, Frame ((u.1 *ᵥ ·) '' X) := by
  have sp : Submodule.span K X = ⊤ := by
    by_contra n
    obtain ⟨φ, a, b⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have c : ∀ x, eval x (∑ j, C (φ (Pi.single j 1)) * MvPolynomial.X j) = φ x := fun x => by
      conv_rhs => rw [pi_eq_sum_univ' x]
      simp [mul_comm]
    refine a (LinearMap.ext fun x => ?_)
    rw [← c, gEqZero.1 h _ 1 (IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _) (by omega)
      fun x y => (c x).trans (b (Submodule.subset_span y)), map_zero]
    rfl
  have := Submodule.exists_fun_fin_finrank_span_eq K X
  rw [sp, finrank_top, Module.finrank_fin_fun] at this
  obtain ⟨x, x1, -, x2Impl⟩ := this
  obtain ⟨P, hP⟩ := (linearIndependent_cols_iff_isUnit (A := (of x)ᵀ)).1 x2Impl
  obtain ⟨_, ⟨z, z1Impl, rfl⟩, z2Impl⟩ := (h.natDegreeNeEval P⁻¹).ex (p := fun y => ∀ i, y i ≠ 0) ⟨∏ i, MvPolynomial.X i, _,
    Finset.prod_ne_zero_iff.2 fun i _ => X_ne_zero i, IsHomogeneous.prod _ _ (fun _ => 1) fun i _ => isHomogeneous_X _ i,
    by simp, fun y _ a => by simpa [Finset.prod_eq_zero_iff] using a⟩
  obtain ⟨D, hD⟩ := isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => (inv_ne_zero (z2Impl i)).isUnit)
  refine ⟨D * P⁻¹, ⟨z, z1Impl, funext fun i => ?_⟩, fun i => ⟨_, inv_ne_zero (z2Impl i), x i, x1 i, ?_⟩⟩
  · rw [Units.val_mul, hD]
    beta_reduce
    rw [← mulVec_mulVec, mulVec_diagonal]
    exact inv_mul_cancel₀ (z2Impl i)
  · beta_reduce
    rw [show x i = P.1 *ᵥ Pi.single i 1 by rw [hP, mulVec_single_one]; rfl, mulVec_mulVec, Units.val_mul, mul_assoc,
      P.inv_mul, mul_one, hD, diagonal_mulVec_single, mul_one]
theorem Frame.matrixInProof_189 (h : Frame X) (s s' : K →+* L) {A : Matrix (Fin (N + 1)) (Fin (N + 1)) L}
    (a : ∀ x ∈ X, ∃ c : L, A *ᵥ (s ∘ x) = c • s' ∘ x) : ∃ t : L, A = t • 1 := by
  have d : ∀ i j, j ≠ i → A i j = 0 := fun i j n => by
    obtain ⟨c, c0, b⟩ := h.2 j
    obtain ⟨t, w⟩ := a _ b
    simpa [mulVec, dotProduct, Pi.single_apply, apply_ite s, n.symm, c0] using congrFun w i
  obtain ⟨t, w⟩ := a _ h.1
  refine ⟨t, Matrix.ext fun i j => ?_⟩
  by_cases n : j = i
  · simpa [mulVec, dotProduct, n, Fintype.sum_eq_single i (d i)] using congrFun w i
  · simp [d i j n, Ne.symm n]

end ProjectiveDynamics
