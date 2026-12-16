import P.TranscendenceValuations.ProjectiveEndomorphisms.DPosPull
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial FunctionFieldHeights
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

abbrev filterInProof_6 : Filter ℕ := hyperfilter ℕ
def residueEqZero {X : Type} (a : Germ filterInProof_6 X) : ℕ → X := Quotient.out a
section
variable {X : Type}
theorem germEqA (a : Germ filterInProof_6 X) : ((residueEqZero a : ℕ → X) : Germ filterInProof_6 X) = a := Quotient.out_eq' a
theorem germIdentity_2 (f : ℕ → X) : ∀ᶠ n in filterInProof_6, residueEqZero (f : Germ filterInProof_6 X) n = f n := Germ.coe_eq.1 (germEqA _)
theorem filterIff_5 {a b : Germ filterInProof_6 X} : a = b ↔ ∀ᶠ n in filterInProof_6, residueEqZero a n = residueEqZero b n :=
  ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h => (germEqA a).symm.trans ((Germ.coe_eq.2 h).trans (germEqA b))⟩
theorem cLeI (c : ℕ) : ∀ᶠ n in filterInProof_6, c ≤ n := (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) (eventually_ge_atTop c)
theorem filterInProof_14 {p : ℕ → Prop} (h : ¬ ∀ᶠ n in filterInProof_6, p n) : ∀ᶠ n in filterInProof_6, ¬ p n := Ultrafilter.eventually_not.2 h
theorem constEqC {m : ℕ → ℕ} {b : ℕ} (h : ∀ᶠ n in filterInProof_6, m n ≤ b) : ∃ e ≤ b, ∀ᶠ n in filterInProof_6, m n = e := by
  obtain ⟨e, h1, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (f := hyperfilter ℕ) (P := fun e n => m n = e)
    (Set.finite_Iic b)).1 (h.mono fun n h => ⟨_, h, rfl⟩)
  exact ⟨e, h1, h2⟩
theorem starIffHyperfilter {p : ℕ → X → Prop} (h : ∀ x : ℕ → X, ∀ᶠ n in filterInProof_6, p n (x n)) : ∀ᶠ n in filterInProof_6, ∀ x, p n x := by
  by_contra e
  obtain ⟨x, hx⟩ := ((filterInProof_14 e).mono fun _ => not_forall.1).choice
  obtain ⟨n, a, b⟩ := (hx.and (h x)).exists
  exact a b
def inlIdentity {τ : Type} (n : ℕ) (y : τ → Germ filterInProof_6 X) : τ → X := fun i => residueEqZero (y i) n
theorem germIdentity {τ : Type} [Finite τ] (x : ℕ → τ → X) : ∃ y : τ → Germ filterInProof_6 X, ∀ᶠ n in filterInProof_6, inlIdentity n y = x n :=
  ⟨fun i => (fun n => x n i : ℕ → X), (eventually_all.2 fun i => germIdentity_2 fun n => x n i).mono fun _ => _root_.funext⟩
theorem filterInProof_18 {τ : Type} [Finite τ] {p : ℕ → (τ → X) → Prop} (h : ∀ y : τ → Germ filterInProof_6 X, ∀ᶠ n in filterInProof_6, p n (inlIdentity n y)) :
    ∀ᶠ n in filterInProof_6, ∀ x, p n x := starIffHyperfilter fun x => (germIdentity x).elim fun y e => (e.and (h y)).mono fun _ a => a.1 ▸ a.2
end

variable {K τ τ' : Type} [Field K]
abbrev idealIdentity (K : Type) [Field K] : (ℕ → K) →+* Germ filterInProof_6 K := Germ.coeRingHom filterInProof_6
abbrev germFilter_3 (K : Type) [Field K] : Algebra K (Germ filterInProof_6 K) := ((idealIdentity K).comp (Pi.constRingHom ℕ K)).toAlgebra
instance [CharZero K] : CharZero (Germ filterInProof_6 K) := ((idealIdentity K).comp (Pi.constRingHom ℕ K)).charZero_iff
  (RingHom.injective _) |>.1 inferInstance
instance [IsAlgClosed K] : IsAlgClosed (Germ filterInProof_6 K) := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := idealIdentity K) Quot.mk_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (Pi.evalRingHom (fun _ => K) i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨idealIdentity K x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from _root_.funext fun i =>
    (Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => K) i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)),
    map_zero]
theorem filterInProof_27 {a : Germ filterInProof_6 K} {f : ℕ → K} (h : a = f) : ∀ᶠ n in filterInProof_6, residueEqZero a n = f n := h ▸ germIdentity_2 f
theorem cardInProof_23 : ∀ᶠ n in filterInProof_6, residueEqZero (0 : Germ filterInProof_6 K) n = 0 := germIdentity_2 fun _ => 0
theorem germEqOne : ∀ᶠ n in filterInProof_6, residueEqZero (1 : Germ filterInProof_6 K) n = 1 := germIdentity_2 fun _ => 1
theorem addIdentity_170 (a b : Germ filterInProof_6 K) : ∀ᶠ n in filterInProof_6, residueEqZero (a + b) n = residueEqZero a n + residueEqZero b n :=
  filterInProof_27 (f := residueEqZero a + residueEqZero b) (by rw [Germ.coe_add, germEqA, germEqA])
theorem mulIdentity_94 (a b : Germ filterInProof_6 K) : ∀ᶠ n in filterInProof_6, residueEqZero (a * b) n = residueEqZero a n * residueEqZero b n :=
  filterInProof_27 (f := residueEqZero a * residueEqZero b) (by rw [Germ.coe_mul, germEqA, germEqA])
theorem filterInProof_28 (a : Germ filterInProof_6 K) : ∀ᶠ n in filterInProof_6, residueEqZero (-a) n = -residueEqZero a n := filterInProof_27 (f := -residueEqZero a) (by rw [Germ.coe_neg, germEqA])
theorem filterInProof_35 (a : Germ filterInProof_6 K) : ∀ᶠ n in filterInProof_6, residueEqZero a⁻¹ n = (residueEqZero a n)⁻¹ := filterInProof_27 (f := (residueEqZero a)⁻¹) (by rw [Germ.coe_inv, germEqA])
theorem filterInProof_25 (a b : Germ filterInProof_6 K) : ∀ᶠ n in filterInProof_6, residueEqZero (a / b) n = residueEqZero a n / residueEqZero b n :=
  filterInProof_27 (f := residueEqZero a / residueEqZero b) (by rw [Germ.coe_div, germEqA, germEqA])
theorem filterIff_8 {a : Germ filterInProof_6 K} : a = 0 ↔ ∀ᶠ n in filterInProof_6, residueEqZero a n = 0 :=
  ⟨fun h => h ▸ cardInProof_23, fun h => (germEqA a).symm.trans (Germ.coe_eq.2 h)⟩
theorem valueNeZero_130 {a : Germ filterInProof_6 K} (h : a ≠ 0) : ∀ᶠ n in filterInProof_6, residueEqZero a n ≠ 0 := filterInProof_14 (mt filterIff_8.2 h)
theorem valueNeZero_10 {y : τ → Germ filterInProof_6 K} (h : y ≠ 0) : ∀ᶠ n in filterInProof_6, inlIdentity n y ≠ 0 :=
  (Function.ne_iff.1 h).elim fun i hi => (valueNeZero_130 hi).mono fun _ a => Function.ne_iff.2 ⟨i, a⟩
def subfieldGerm (E : ℕ → Subfield K) : Subfield (Germ filterInProof_6 K) where
  carrier := {a | ∀ᶠ n in filterInProof_6, residueEqZero a n ∈ E n}
  mul_mem' {a b} h h' := by filter_upwards [h, h', mulIdentity_94 a b] with n x y z using z ▸ mul_mem x y
  one_mem' := germEqOne.mono fun _ h => by rw [h]; exact one_mem _
  add_mem' {a b} h h' := by filter_upwards [h, h', addIdentity_170 a b] with n x y z using z ▸ add_mem x y
  zero_mem' := cardInProof_23.mono fun _ h => by rw [h]; exact zero_mem _
  neg_mem' {a} h := by filter_upwards [h, filterInProof_28 a] with n x z using z ▸ neg_mem x
  inv_mem' a h := by filter_upwards [h, filterInProof_35 a] with n x z using z ▸ inv_mem x

def aevalIdentity_5 (n : ℕ) (A : MvPolynomial τ (Germ filterInProof_6 K)) : MvPolynomial τ K := ∑ α ∈ A.support, monomial α (residueEqZero (A.coeff α) n)
variable {A B : MvPolynomial τ (Germ filterInProof_6 K)}
open Classical in
theorem aevalIdentityEqSupport_2 (n : ℕ) (α : τ →₀ ℕ) : (aevalIdentity_5 n A).coeff α = if α ∈ A.support then residueEqZero (A.coeff α) n else 0 := by
  simp only [aevalIdentity_5, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
theorem mvPolynomialEqCoeff_9 : ∀ᶠ n in filterInProof_6, ∀ (A : MvPolynomial τ (Germ filterInProof_6 K)) α, (aevalIdentity_5 n A).coeff α = residueEqZero (A.coeff α) n :=
  (cardInProof_23 (K := K)).mono fun n h A α => by
    rw [aevalIdentityEqSupport_2]
    split_ifs with e
    exacts [rfl, by rw [notMem_support_iff.1 e, h]]
theorem coeffNeZero_7 {n : ℕ} {α : τ →₀ ℕ} (h : (aevalIdentity_5 n A).coeff α ≠ 0) : A.coeff α ≠ 0 := fun e =>
  h (by rw [aevalIdentityEqSupport_2, if_neg (notMem_support_iff.2 e)])
theorem aevalIdentityIsWeightedHomogeneous {M : Type} [AddCommMonoid M] {w : τ → M} {e : M} (h : A.IsWeightedHomogeneous w e) (n : ℕ) :
    (aevalIdentity_5 n A).IsWeightedHomogeneous w e := fun _ a => h (coeffNeZero_7 a)
theorem aevalIdentityIsHomogeneous_2 {e : ℕ} (h : A.IsHomogeneous e) (n : ℕ) : (aevalIdentity_5 n A).IsHomogeneous e := aevalIdentityIsWeightedHomogeneous h n
theorem aevalIdentityEqSupport_3 (A : MvPolynomial τ (Germ filterInProof_6 K)) : ∀ᶠ n in filterInProof_6, (aevalIdentity_5 n A).support = A.support := by
  filter_upwards [mvPolynomialEqCoeff_9 (τ := τ) (K := K), (eventually_all_finset A.support).2 fun α h => valueNeZero_130 (mem_support_iff.1 h)]
    with n a b
  exact Finset.ext fun α => ⟨fun h => mem_support_iff.2 (coeffNeZero_7 (mem_support_iff.1 h)),
    fun h => mem_support_iff.2 ((a A α).trans_ne (b α h))⟩
theorem aevalIdentityEqTotalDegree (A : MvPolynomial τ (Germ filterInProof_6 K)) : ∀ᶠ n in filterInProof_6, (aevalIdentity_5 n A).totalDegree = A.totalDegree :=
  (aevalIdentityEqSupport_3 A).mono fun _ h => by rw [totalDegree, h, totalDegree]
theorem isHomogeneousInProof_53 {e : ℕ} (h : ∀ᶠ n in filterInProof_6, (aevalIdentity_5 n A).IsHomogeneous e) : A.IsHomogeneous e :=
  (h.and (aevalIdentityEqSupport_3 A)).exists.elim fun _ a _ b => a.1 (mem_support_iff.1 (a.2.ge (mem_support_iff.2 b)))
theorem filterIff_14 : A = B ↔ ∀ᶠ n in filterInProof_6, aevalIdentity_5 n A = aevalIdentity_5 n B := ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h =>
  MvPolynomial.ext _ _ fun α => filterIff_5.2 ((h.and mvPolynomialEqCoeff_9).mono fun _ a => by rw [← a.2, ← a.2, a.1])⟩
theorem aevalIdentityEqZero_6 (n : ℕ) : aevalIdentity_5 n (0 : MvPolynomial τ (Germ filterInProof_6 K)) = 0 := by simp [aevalIdentity_5]
theorem aevalIdentityNeZero_4 (h : A ≠ 0) : ∀ᶠ n in filterInProof_6, aevalIdentity_5 n A ≠ 0 := filterInProof_14 fun e => h (filterIff_14.2 (e.mono fun n a => a.trans (aevalIdentityEqZero_6 n).symm))
theorem filterAevalIdentity (h : SubfieldWittVectorCondition A) : ∀ᶠ n in filterInProof_6, SubfieldWittVectorCondition (aevalIdentity_5 n A) :=
  (aevalIdentityNeZero_4 h.1).mono fun n a => (SubfieldWittVectorCondition.totalDegreeEqM (aevalIdentityIsHomogeneous_2 h.2 n) a).1
theorem aevalIdentityEqEvalRingHom (P : MvPolynomial τ (ℕ → K)) : ∀ᶠ n in filterInProof_6, aevalIdentity_5 n (map (idealIdentity K) P) = map (Pi.evalRingHom (fun _ => K) n) P := by
  filter_upwards [mvPolynomialEqCoeff_9 (τ := τ) (K := K), (eventually_all_finset P.support).2 fun α _ => germIdentity_2 (P.coeff α),
    cardInProof_23 (K := K)] with n a b c
  ext α
  rw [a, coeff_map, coeff_map]
  by_cases e : α ∈ P.support
  exacts [b α e, by rw [notMem_support_iff.1 e, map_zero, c, map_zero]]
theorem idealIdentityEqA (A : MvPolynomial τ (Germ filterInProof_6 K)) : ∃ P, map (idealIdentity K) P = A := map_surjective _ Quot.mk_surjective A
theorem aevalIdentityEqP_5 (P : MvPolynomial τ K) : ∀ᶠ n in filterInProof_6, aevalIdentity_5 n (map ((idealIdentity K).comp (Pi.constRingHom ℕ K)) P) = P :=
  (aevalIdentityEqEvalRingHom (map (Pi.constRingHom ℕ K) P)).mono fun _ h => by rw [← map_map, h, map_map]; exact map_id P
theorem aevalIdentityEqBind [Finite τ] (F : τ → MvPolynomial τ' (Germ filterInProof_6 K)) (A : MvPolynomial τ (Germ filterInProof_6 K)) :
    ∀ᶠ n in filterInProof_6, aevalIdentity_5 n (bind₁ F A) = bind₁ (fun i => aevalIdentity_5 n (F i)) (aevalIdentity_5 n A) := by
  obtain ⟨A, rfl⟩ := idealIdentityEqA A
  choose G e using fun i => idealIdentityEqA (F i)
  obtain rfl := _root_.funext e
  filter_upwards [aevalIdentityEqEvalRingHom A, aevalIdentityEqEvalRingHom (bind₁ G A), eventually_all.2 fun i => aevalIdentityEqEvalRingHom (G i)] with n a b c
  rw [← map_bind₁, a, b, map_bind₁, _root_.funext c]
theorem isAdicCompleteInProof_3 (A B : MvPolynomial τ (Germ filterInProof_6 K)) : ∀ᶠ n in filterInProof_6, aevalIdentity_5 n (A + B) = aevalIdentity_5 n A + aevalIdentity_5 n B := by
  obtain ⟨A, rfl⟩ := idealIdentityEqA A
  obtain ⟨B, rfl⟩ := idealIdentityEqA B
  filter_upwards [aevalIdentityEqEvalRingHom A, aevalIdentityEqEvalRingHom B, aevalIdentityEqEvalRingHom (A + B)] with n a b c
  rw [← map_add, a, b, c, map_add]
theorem aevalIdentityIdentity_36 (A B : MvPolynomial τ (Germ filterInProof_6 K)) : ∀ᶠ n in filterInProof_6, aevalIdentity_5 n (A * B) = aevalIdentity_5 n A * aevalIdentity_5 n B := by
  obtain ⟨A, rfl⟩ := idealIdentityEqA A
  obtain ⟨B, rfl⟩ := idealIdentityEqA B
  filter_upwards [aevalIdentityEqEvalRingHom A, aevalIdentityEqEvalRingHom B, aevalIdentityEqEvalRingHom (A * B)] with n a b c
  rw [← map_mul, a, b, c, map_mul]
theorem aevalIdentityIdentity_42 (c : Germ filterInProof_6 K) : ∀ᶠ n in filterInProof_6, aevalIdentity_5 n (C c : MvPolynomial τ _) = C (residueEqZero c n) :=
  (aevalIdentityEqEvalRingHom (C (residueEqZero c) : MvPolynomial τ _)).mono fun _ h => by
    rw [map_C, map_C, show idealIdentity K (residueEqZero c) = c from germEqA c] at h; exact h
theorem aevalIdentityIdentity_56 (i : τ) : ∀ᶠ n in filterInProof_6, aevalIdentity_5 n (X i : MvPolynomial τ (Germ filterInProof_6 K)) = X i :=
  (aevalIdentityEqEvalRingHom (X i : MvPolynomial τ (ℕ → K))).mono fun _ h => by rwa [map_X, map_X] at h
theorem aevalIdentityEqPderiv (i : τ) (A : MvPolynomial τ (Germ filterInProof_6 K)) : ∀ᶠ n in filterInProof_6, aevalIdentity_5 n (pderiv i A) = pderiv i (aevalIdentity_5 n A) := by
  obtain ⟨A, rfl⟩ := idealIdentityEqA A
  filter_upwards [aevalIdentityEqEvalRingHom A, aevalIdentityEqEvalRingHom (pderiv i A)] with n a b
  rw [pderiv_map, a, b, pderiv_map]
theorem evalIdentity_245 (y : τ → Germ filterInProof_6 K) (A : MvPolynomial τ (Germ filterInProof_6 K)) :
    ∀ᶠ n in filterInProof_6, residueEqZero (eval y A) n = eval (inlIdentity n y) (aevalIdentity_5 n A) := by
  obtain ⟨A, rfl⟩ := idealIdentityEqA A
  filter_upwards [aevalIdentityEqEvalRingHom A, filterInProof_27 (a := eval y (map (idealIdentity K) A)) (f := eval (fun i => residueEqZero (y i)) A) (by
    refine Eq.trans ?_ (eval₂_comp (idealIdentity K) (fun i => residueEqZero (y i)) A).symm
    rw [eval_map]
    exact congrArg (eval₂ _ · A) (_root_.funext fun i => (germEqA (y i)).symm))] with n a b
  rw [a, b, eval_map]
  exact eval₂_comp (Pi.evalRingHom (fun _ => K) n) _ A
theorem evalEqZero_9 {y : τ → Germ filterInProof_6 K} : eval y A = 0 ↔ ∀ᶠ n in filterInProof_6, eval (inlIdentity n y) (aevalIdentity_5 n A) = 0 :=
  filterIff_8.trans (eventually_congr ((evalIdentity_245 y A).mono fun _ h => by rw [h]))

variable [Finite τ]
theorem filterIdentity_34 (P : ℕ → MvPolynomial τ K) {b : ℕ} (h : ∀ᶠ n in filterInProof_6, (P n).totalDegree ≤ b) :
    ∃ A, ∀ᶠ n in filterInProof_6, aevalIdentity_5 n A = P n := by
  classical
  refine ⟨_, ((aevalIdentityEqEvalRingHom (∑ α ∈ (Finsupp.finite_of_degree_le (σ := τ) b).toFinset,
    monomial α fun n => (P n).coeff α)).and h).mono fun n a => a.1.trans (MvPolynomial.ext _ _ fun α => ?_)⟩
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with e
  · rfl
  · exact (map_zero _).trans (notMem_support_iff.1 fun q => e ((Set.Finite.mem_toFinset _).2
      ((le_totalDegree q).trans a.2))).symm
theorem filterIff_19 : A ∣ B ↔ ∀ᶠ n in filterInProof_6, aevalIdentity_5 n A ∣ aevalIdentity_5 n B := by
  refine ⟨fun ⟨c, h⟩ => (aevalIdentityIdentity_36 A c).mono fun n a => ⟨_, h ▸ a⟩, fun h => ?_⟩
  rcases eq_or_ne B 0 with rfl | b
  · exact dvd_zero A
  obtain ⟨c, hc⟩ := h.choice
  obtain ⟨c', e⟩ := filterIdentity_34 c (b := B.totalDegree) (by
    filter_upwards [hc, aevalIdentityNeZero_4 b, aevalIdentityEqTotalDegree B] with n x y z
    exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ x.symm) y)
  exact ⟨c', filterIff_14.2 (by filter_upwards [hc, e, aevalIdentityIdentity_36 A c'] with n x y z using by rw [z, y, x])⟩
theorem isUnitIffFilter : IsUnit A ↔ ∀ᶠ n in filterInProof_6, IsUnit (aevalIdentity_5 n A) := by
  rw [isUnit_iff_dvd_one, filterIff_19]
  exact eventually_congr ((aevalIdentityEqP_5 (1 : MvPolynomial τ K)).mono fun _ h => by
    rw [map_one] at h; rw [h, isUnit_iff_dvd_one])
theorem primeIffFilter : Prime A ↔ ∀ᶠ n in filterInProof_6, Prime (aevalIdentity_5 n A) := by
  simp only [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun h => ?_, fun h => ⟨fun u => ((isUnitIffFilter.1 u).and h).exists.elim fun _ a => a.2.not_isUnit a.1,
    fun b c e => ?_⟩⟩
  · filter_upwards [filterInProof_14 (mt isUnitIffFilter.2 h.not_isUnit), starIffHyperfilter (p := fun n (x : _ × _) => aevalIdentity_5 n A = x.1 * x.2 →
      IsUnit x.1 ∨ IsUnit x.2) fun x => by
        by_cases e : ∀ᶠ n in filterInProof_6, aevalIdentity_5 n A = (x n).1 * (x n).2
        · obtain ⟨b, hb⟩ := filterIdentity_34 (fun n => (x n).1) (b := A.totalDegree) (by
            filter_upwards [e, aevalIdentityNeZero_4 h.ne_zero, aevalIdentityEqTotalDegree A] with n x y z
            exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro _ x.symm) y)
          obtain ⟨c, hc⟩ := filterIdentity_34 (fun n => (x n).2) (b := A.totalDegree) (by
            filter_upwards [e, aevalIdentityNeZero_4 h.ne_zero, aevalIdentityEqTotalDegree A] with n x y z
            exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ x.symm) y)
          rcases h.isUnit_or_isUnit (filterIff_14.2 (by
            filter_upwards [e, hb, hc, aevalIdentityIdentity_36 b c] with n x y z w using by rw [w, y, z, x])) with u | u
          exacts [((isUnitIffFilter.1 u).and hb).mono fun _ a _ => .inl (a.2 ▸ a.1),
            ((isUnitIffFilter.1 u).and hc).mono fun _ a _ => .inr (a.2 ▸ a.1)]
        · exact (filterInProof_14 e).mono fun _ a b => (a b).elim] with n a b
    exact ⟨a, fun x y => b (x, y)⟩
  · exact (Ultrafilter.eventually_or.1 ((h.and (aevalIdentityIdentity_36 b c)).mono fun _ a => a.1.isUnit_or_isUnit (e ▸ a.2))).imp
      isUnitIffFilter.2 isUnitIffFilter.2

theorem transfer [IsAlgClosed K] {Z : Set (MvPolynomial τ K)} {H : MvPolynomial τ K}
    (h : ∀ y, (∀ G ∈ Z, eval y G = 0) → eval y H = 0) {L : Type} [Field L] [Algebra K L] (y : τ → L)
    (hy : ∀ G ∈ Z, aeval y G = 0) : aeval y H = 0 := by
  obtain ⟨n, hn⟩ : H ∈ (Ideal.span Z).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
    exact fun x hx => h x fun G e => hx G (Ideal.subset_span e)
  exact eq_zero_of_pow_eq_zero ((map_pow _ _ _).symm.trans
    ((Ideal.span_le (I := RingHom.ker (aeval y : MvPolynomial τ K →ₐ[K] L))).2 hy hn))

end
end ProjectiveDynamics.CurveOrbitUltraproduct
