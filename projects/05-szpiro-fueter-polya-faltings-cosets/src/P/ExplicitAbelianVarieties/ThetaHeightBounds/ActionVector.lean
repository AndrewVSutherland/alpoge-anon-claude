import P.ExplicitAbelianVarieties.ThetaHeightBounds.QuotientAddGroupAddCircle
import P.ExplicitAbelianVarieties.ThetaHeightBounds.PeriodEven
import P.ExplicitAbelianVarieties.ThetaHeightBounds.EncardCondition

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g k m n : ℕ} {L : AddSubgroup (ExplicitBoundsCarrier (Fin g))} {a a' a'' b b' l t : ExplicitBoundsCarrier (Fin g)}

theorem addIdentity_32 (a b : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds_6 (a + b) = explicitBounds_6 a + explicitBounds_6 b := by ext <;> simp [explicitBounds_6]

theorem valueEqZero_101 : explicitBounds_6 (0 : ExplicitBoundsCarrier (Fin g)) = 0 := by ext <;> simp [explicitBounds_6]

theorem actionEq_2 (c : ℚ) (a : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds_6 (c • a) = (c : ℝ) • explicitBounds_6 a := by ext <;> simp [explicitBounds_6]

theorem actionEq (c : ℕ) (a : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds_6 (c • a) = (c : ℝ) • explicitBounds_6 a := by ext <;> simp [explicitBounds_6]

theorem explicitBoundsIdentity_14 (b : FactorialCarrier (Fin g) m) :
    explicitBounds_6 (explicitBounds_9 b) = explicitBounds_4 b := by
      ext <;> simp [explicitBounds_6, explicitBounds_9, explicitBounds_4]

theorem dotProductEq_5 (a b : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds (explicitBounds_6 a) (explicitBounds_6 b) = explicitBounds_7 a b := by
      simp [explicitBounds, explicitBounds_7, explicitBounds_6, dotProduct]

private theorem addIdentity_307 (a a' b : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds_7 (a + a') b = explicitBounds_7 a b + explicitBounds_7 a' b := by
      simp [explicitBounds_7]; ring

private theorem addIdentity_344 (a b b' : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds_7 a (b + b') = explicitBounds_7 a b + explicitBounds_7 a b' := by
      simp [explicitBounds_7]; ring

private theorem mulIdentity_433 (c : ℚ) (a b : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds_7 (c • a) b = c * explicitBounds_7 a b := by simp [explicitBounds_7]; ring

private theorem mulIdentity_287 (c : ℚ) (a b : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds_7 a (c • b) = c * explicitBounds_7 a b := by simp [explicitBounds_7]; ring

theorem mulIdentity_53 (c : ℕ) (a b : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds_7 (c • a) b = c * explicitBounds_7 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, mulIdentity_433]

theorem mulIdentity_57 (c : ℕ) (a b : ExplicitBoundsCarrier (Fin g)) :
    explicitBounds_7 a (c • b) = c * explicitBounds_7 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, mulIdentity_287]

theorem dotProductCommEq_2 (a b : ExplicitBoundsCarrier (Fin g)) : explicitBounds_7 a b = -explicitBounds_7 b a := by
  simp [explicitBounds_7, dotProduct_comm]

theorem aIdentity_9 (n₀ : n ≠ 0) (a : ExplicitBoundsCarrier (Fin g)) : n • (n : ℚ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]

def zmultiplesCarrier (l : (Fin g → ℤ) × (Fin g → ℤ)) : ExplicitBoundsCarrier (Fin g) :=
  (fun i => l.1 i, fun i => l.2 i)

theorem zmultiplesCarrierIdentity (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    explicitBounds_6 (zmultiplesCarrier l) = explicitBounds_2 l := by
  ext <;> simp [explicitBounds_6, explicitBounds_2, zmultiplesCarrier]

theorem submoduleIff_14 : a ∈ submoduleInProof_55 (Fin g) ↔ ∃ l, a = zmultiplesCarrier l := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), by ext <;> simp [zmultiplesCarrier, ← hx, ← hy]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [zmultiplesCarrier]⟩, fun i _ => ⟨l.2 i, by simp [zmultiplesCarrier]⟩⟩

theorem submoduleMembership_12 (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    zmultiplesCarrier l ∈ submoduleInProof_55 (Fin g) :=
  submoduleIff_14.2 ⟨l, rfl⟩

theorem injectiveInProof_33 : Function.Injective (explicitBounds_6 : ExplicitBoundsCarrier (Fin g) → FinInProof (Fin g)) :=
    fun a b h => by
  ext i
  exacts [Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i),
    Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i)]

theorem zIdentity_9 (ha : a ∈ submoduleInProof_55 (Fin g)) (hb : b ∈ submoduleInProof_55 (Fin g)) :
    ∃ z : ℤ, explicitBounds_7 a b = z := by
  obtain ⟨l, rfl⟩ := submoduleIff_14.1 ha
  obtain ⟨l', rfl⟩ := submoduleIff_14.1 hb
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [explicitBounds_7, zmultiplesCarrier, dotProduct]⟩

theorem aMemSubmodule_2 (h : ∀ l ∈ submoduleInProof_55 (Fin g), ∃ z : ℤ, explicitBounds_7 l a = z) :
    a ∈ submoduleInProof_55 (Fin g) := by
  obtain ⟨l, e⟩ :=
    xIdentity_33 (x := explicitBounds_6 a) fun l =>
    (h _ (submoduleMembership_12 l)).imp fun z hz => by
    rw [← zmultiplesCarrierIdentity, dotProductEq_5, hz, Rat.cast_intCast]
  exact submoduleIff_14.2 ⟨l, injectiveInProof_33 (by rw [e, zmultiplesCarrierIdentity])⟩

theorem xIdentity_21 {x : FinInProof (Fin g)} (h : ExplicitBoundsCondition_3 x) :
    ∃ a, explicitBounds_6 a = x := by
  obtain ⟨m, l, m₀, h⟩ := h
  exact ⟨(m : ℚ)⁻¹ • zmultiplesCarrier l, by
    rw [actionEq_2, zmultiplesCarrierIdentity, ← h, Rat.cast_inv, Rat.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 m₀)]⟩

theorem submoduleMembership_32 (a : ExplicitBoundsCarrier (Fin g)) :
    ∃ n ≠ 0, n • a ∈ submoduleInProof_55 (Fin g) := by
  have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by
    positivity, fun i _ => key _ _ ?_, fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem lMembership_2 (h : m • a ∈ L) (hm : m ∣ n) : n • a ∈ L := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, mul_smul]
  exact nsmul_mem h c

namespace MatrixAlgCondition

variable {u v : AddMonoid.End (ExplicitBoundsCarrier (Fin g) ⧸ L)}

theorem add (h : MatrixAlgCondition u n a a') (h' : MatrixAlgCondition u n b b') : MatrixAlgCondition u n (a + b) (a' + b') := by
  rw [MatrixAlgCondition, smul_add, smul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, map_add, h, h']

theorem valuationLeSize (h : MatrixAlgCondition u n a a') (c : ℕ) : MatrixAlgCondition u n (c • a) (c • a') := by
  rw [MatrixAlgCondition, smul_comm, smul_comm _ c, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul,
    map_nsmul, h]

theorem smulSmulMulInv (h : MatrixAlgCondition u (n * m) a a') : MatrixAlgCondition u n ((m : ℚ)⁻¹ • a) ((m : ℚ)⁻¹ • a') := by
  rwa [MatrixAlgCondition, smul_smul, smul_smul, ← mul_inv, ← Nat.cast_mul]

theorem mono (h : MatrixAlgCondition u n a a') (n₀ : n ≠ 0) (hm : m ∣ n) : MatrixAlgCondition u m a a' := by
  obtain ⟨c, rfl⟩ := hm
  simpa only [aIdentity_9 (right_ne_zero_of_mul n₀)] using h.smulSmulMulInv.valuationLeSize c

theorem aEqAdd (h : MatrixAlgCondition u n a a') (h' : MatrixAlgCondition u n a a'') (n₀ : n ≠ 0) :
    ∃ l ∈ L, a'' = a' + n • l :=
  ⟨_, QuotientAddGroup.eq.1 (h.symm.trans h'), by
    rw [smul_add, smul_neg, aIdentity_9 n₀, aIdentity_9 n₀, add_neg_cancel_left]⟩

theorem lMembership (h : MatrixAlgCondition u n a a') (n₀ : n ≠ 0) (ha : m • a ∈ L) : m • a' ∈ L := by
  have e := (h.mono n₀ (one_dvd n)).valuationLeSize m
  rw [MatrixAlgCondition, Nat.cast_one, inv_one, one_smul, one_smul, (QuotientAddGroup.eq_zero_iff _).2 ha,
    map_zero] at e
  exact (QuotientAddGroup.eq_zero_iff _).1 e.symm

theorem aInProof (h : MatrixAlgCondition (v * u) n a a'') (h' : MatrixAlgCondition u n a a') : MatrixAlgCondition v n a' a'' := by
  rw [MatrixAlgCondition, ← h', ← h]
  rfl

end MatrixAlgCondition

namespace SubgroupRingAutMatrixActionData

variable {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {σ : Γ}

variable (X) in
theorem nNeAddSubgroup (a : ExplicitBoundsCarrier (Fin g)) : ∃ n ≠ 0, n • a ∈ X.lattice := by
  obtain ⟨n, n₀, h⟩ := submoduleMembership_32 a
  exact ⟨k * n, mul_ne_zero X.ne_zero n₀, by rw [mul_smul]; exact X.exponent _ h⟩

theorem zIdentity_9 (ha : a ∈ X.lattice) (hb : b ∈ X.lattice) : ∃ z : ℤ, explicitBounds_7 a b = z :=
  ExplicitAbelianVarieties.zIdentity_9 (X.le ha) (X.le hb)

theorem relativeInequalityAtGtInl (σ : Γ) (n₀ : n ≠ 0) (a : ExplicitBoundsCarrier (Fin g)) :
    ∃ a', MatrixAlgCondition (X.action σ) n a a' := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (X.action σ ((n : ℚ)⁻¹ • a : ExplicitBoundsCarrier (Fin g)))
  exact ⟨n • y, by rw [MatrixAlgCondition, smul_comm, aIdentity_9 n₀, hy]⟩

theorem MatrixAlgCondition.actionInProof {m : ℕ} (n₀ : n ≠ 0) (hm : m ∣ n) (h : MatrixAlgCondition (X.action σ) n a a') :
    MatrixAlgCondition (X.action σ) m a a' :=
  h.mono n₀ hm

private theorem actionInProof_10 (h : MatrixAlgCondition (X.action σ) n a a') : MatrixAlgCondition (X.action σ⁻¹) n a' a :=
  MatrixAlgCondition.aInProof (by rw [← map_mul, inv_mul_cancel, map_one]; rfl) h

theorem latticeMembership (σ : Γ) (n₀ : n ≠ 0) (a' : ExplicitBoundsCarrier (Fin g)) :
    ∃ a, MatrixAlgCondition (X.action σ) n a a' ∧ ∀ m : ℕ, m • a' ∈ X.lattice → m • a ∈ X.lattice :=
  (relativeInequalityAtGtInl σ⁻¹ n₀ a').imp fun _ h => ⟨by
    simpa only [inv_inv] using actionInProof_10 h, fun _ => h.lMembership n₀⟩

theorem pairingMonoEq {b b' : ExplicitBoundsCarrier (Fin g)} (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (hb : n • b ∈ X.lattice)
    (h : MatrixAlgCondition (X.action σ) (2 * n) a a') (h' : MatrixAlgCondition (X.action σ) (2 * n) b b') :
    σ.1 (expInProof_3 (explicitBounds_7 a b : ℚ)) = expInProof_3 (explicitBounds_7 a' b' : ℚ) := by
  obtain ⟨m, m₀, e⟩ := X.pairing σ a b
  have n₁ : 2 * n ≠ 0 := by positivity
  have N₀ : 2 * n * m ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := relativeInequalityAtGtInl (X := X) σ N₀ a
  obtain ⟨y, hy⟩ := relativeInequalityAtGtInl (X := X) σ N₀ b
  rw [e x y (hx.mono N₀ (dvd_mul_left _ _)) (hy.mono N₀ (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.aEqAdd (hx.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨l', hl', rfl⟩ := h'.aEqAdd (hy.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨z₁, h₁⟩ := zIdentity_9 (h.lMembership n₁ ha) hl'
  obtain ⟨z₂, h₂⟩ := zIdentity_9 hl (h'.lMembership n₁ hb)
  obtain ⟨z₃, h₃⟩ := zIdentity_9 hl hl'
  refine expIdentity_9 (z₁ + z₂ + 2 * n * n * z₃) ?_
  rw [mulIdentity_53] at h₁
  rw [mulIdentity_57] at h₂
  simp only [addIdentity_307, addIdentity_344, mulIdentity_53, mulIdentity_57, h₃]
  norm_cast
  push_cast
  linear_combination 2 * h₁ + 2 * h₂

end SubgroupRingAutMatrixActionData

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g k q q' r n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (ExplicitBoundsCarrier (Fin g))}
    {F F' F'' G G' : FinInProof (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {σ τ : Γ} {a a' t t' : ExplicitBoundsCarrier (Fin g)}

def VectorCondition (L : AddSubgroup (ExplicitBoundsCarrier (Fin g))) (q : ℕ) (t : ExplicitBoundsCarrier (Fin g)) : Prop :=
  ∀ l ∈ L, ∃ z : ℤ, q * explicitBounds_7 t l = z

def submoduleInProof_79 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (ExplicitBoundsCarrier (Fin g))) (q : ℕ) :
    Submodule ℂ (FinInProof (Fin g) → ℂ) where
  carrier := {F | ActionCondition Ω L q F}
  add_mem' h h' := ⟨h.1.add h'.1, fun l hl => funext fun x =>
    (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (h.2 l hl) x) (congrFun (h'.2 l hl) x))⟩
  zero_mem' := ⟨⟨0, differentiable_const 0, fun _ => (mul_zero _).symm⟩, fun _ _ => funext fun _ =>
    mul_zero _⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun l hl => funext fun x =>
    (mul_left_comm _ _ _).trans (congrArg (c * ·) (congrFun (h.2 l hl) x))⟩

theorem ActionCondition.mul (h : ActionCondition Ω L q F) (h' : ActionCondition Ω L q' G) :
    ActionCondition Ω L (q + q') (F * G) := by
  obtain ⟨⟨f, hf, e⟩, p⟩ := h
  obtain ⟨⟨f', hf', e'⟩, p'⟩ := h'
  refine ⟨⟨f * f', hf.mul hf', fun x => ?_⟩, fun l hl => funext fun x => ?_⟩
  · simp only [Pi.mul_apply, e, e', Nat.cast_add, Complex.ofReal_add, add_mul, expIdentity_4]
    ring
  · rw [Pi.mul_apply, ← congrFun (p l hl) x, ← congrFun (p' l hl) x]
    simp only [expDifferentiable, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, expIdentity_4]
    ring

theorem ActionCondition.evalIdentity_10 (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (h : ActionCondition Ω L q F)
    (ht : VectorCondition L q t) :
    ActionCondition Ω L q (expDifferentiable q (explicitBounds_6 t) F) := by
  refine ⟨h.1.expDifferentiable mvPowerSeriesPderiv _, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  conv_rhs => rw [← h.2 l hl]
  rw [expIdentity_14, expIdentity_14, add_comm,
    dotProductEq_5, dotProductEq_5, dotProductCommEq_2 l]
  refine congrArg (· • _) (expIdentity_9 z ?_)
  have : (q : ℂ) * (explicitBounds_7 t l : ℚ) = z := by exact_mod_cast hz
  push_cast
  linear_combination 2 * this

theorem fEqZero (actionInProof_15 : IsSymmPosDefCondition Ω) {c : ℝ} (h : DifferentiableExpCondition Ω c F)
    (z : ∀ a, F (explicitBounds_6 a) = 0) : F = 0 := by
  exact h.continuousInProof.ext_on denseInProof_9 continuous_zero fun x hx =>
    (xIdentity_21 hx).elim fun a e => e ▸ z a

theorem valueNeZero_52 (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (r₀ : r ≠ 0) (t : ExplicitBoundsCarrier (Fin g)) :
    isOfFinOrderEqValuationIdentity Ω r t ≠ 0 := by
  refine fun e => mvPowerSeriesPderiv.valueNeZero_35 (funext fun x => ?_)
  have := congrFun e ((r : ℝ)⁻¹ • (x - explicitBounds_6 t))
  rw [isOfFinOrderEqValuationIdentity, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀), expDifferentiable, sub_add_cancel] at this
  exact (mul_eq_zero.1 this).resolve_left (expNeZero _)

theorem powGt_3 {c : ℝ} (h : DifferentiableExpCondition Ω c F) (s : ℝ) :
    DifferentiableExpCondition Ω (s ^ 2 * c) fun x => F (s • x) := by
  obtain ⟨f, hf, e⟩ := h
  have cast (v : Fin g → ℝ) : explicitBounds_5 (s • v) = (s : ℂ) • explicitBounds_5 v :=
    funext fun i => by simp [explicitBounds_5]
  refine ⟨fun z => f ((s : ℂ) • z), by fun_prop, fun x => ?_⟩
  have p : explicitBounds_3 Ω (s • x) = (s : ℂ) • explicitBounds_3 Ω x := by
    simp only [explicitBounds_3, Prod.smul_fst, Prod.smul_snd, cast, mulVec_smul, smul_add]
  simp only [e, p, Prod.smul_fst, cast, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem expDifferentiableIdentity_5 (c s : ℝ) (b : FinInProof (Fin g)) (F : FinInProof (Fin g) → ℂ) :
    (expDifferentiable (s ^ 2 * c) b fun x => F (s • x)) = fun x =>
      expDifferentiable c (s • b) F (s • x) := by
  funext x
  rw [expDifferentiable, expDifferentiable, smul_add, explicitBoundsIdentity, explicitBoundsIdentity_2]
  congr 2
  push_cast
  ring

private theorem expDifferentiableIdentity_6 (a : ExplicitBoundsCarrier (Fin g)) (G : FinInProof (Fin g) → ℂ) :
    (expDifferentiable (r ^ 2 : ℕ) (explicitBounds_6 a) fun x => G ((r : ℝ) • x)) = fun x =>
      expDifferentiable 1 (explicitBounds_6 (r • a)) G ((r : ℝ) • x) := by
  rw [actionEq, ← expDifferentiableIdentity_5, mul_one, Nat.cast_pow]

private theorem existsCastNeZeroInvSmulSmul (r₀ : r ≠ 0) (h : DifferentiableExpCondition Ω (r ^ 2 : ℕ) F) :
    ∃ G, DifferentiableExpCondition Ω 1 G ∧ F = fun x => G ((r : ℝ) • x) := by
  have z : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨fun x => F ((r : ℝ)⁻¹ • x), ?_, funext fun x => congrArg F (inv_smul_smul₀ z x).symm⟩
  simpa [z] using powGt_3 h (r : ℝ)⁻¹

private theorem fEqG_15 (r₀ : r ≠ 0) (h : (fun x => F ((r : ℝ) • x)) = fun x =>
    G ((r : ℝ) • x)) :
    F = G :=
  funext fun x => by
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)] using congrFun h ((r : ℝ)⁻¹ • x)

theorem expDifferentiableEqExp_2 (a t : ExplicitBoundsCarrier (Fin g)) :
    expDifferentiable (r ^ 2 : ℕ) (explicitBounds_6 a) (isOfFinOrderEqValuationIdentity Ω r t) =
    expInProof_3 (explicitBounds_7 t (r • a) : ℚ) • isOfFinOrderEqValuationIdentity Ω r (r • a + t) := by
  refine (expDifferentiableIdentity_6 a _).trans (funext fun x => ?_)
  simp [expIdentity_14, dotProductEq_5, isOfFinOrderEqValuationIdentity, addIdentity_32]

theorem fIdentity_15 (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (r₀ : r ≠ 0) (h : DifferentiableExpCondition Ω
    (r ^ 2 : ℕ) F) (e : ∀ a, r • a ∈ submoduleInProof_55 _ →
    expDifferentiable (r ^ 2 : ℕ) (explicitBounds_6 a) F = expInProof_3 ((r • a).1 ⬝ᵥ (r • a).2 : ℚ) • F) :
      ∃ d : ℂ, F = d • isOfFinOrderEqValuationIdentity Ω r 0 := by
  obtain ⟨G, hG, rfl⟩ := existsCastNeZeroInvSmulSmul r₀ h
  refine (mvPowerSeriesPderiv.fIdentity_11 hG fun l => fEqG_15 r₀ ?_).imp fun d hd =>
    funext fun x => by
    simp [hd, isOfFinOrderEqValuationIdentity, expDifferentiable, valueEqZero_101, explicitBounds, expInProof_3]
  have := e ((r : ℚ)⁻¹ • zmultiplesCarrier l) ((aIdentity_9 r₀ _).symm ▸ submoduleMembership_12 l)
  rw [expDifferentiableIdentity_6, aIdentity_9 r₀, zmultiplesCarrierIdentity] at this
  rw [this, ← expEqPow]
  exact congrArg (expInProof_3 · • _) (by simp [zmultiplesCarrier, dotProduct])

theorem expDifferentiableEqExp_4 (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (ha : r • a ∈ submoduleInProof_55 _)
    (t : ExplicitBoundsCarrier (Fin g)) : expDifferentiable (r ^ 2 : ℕ) (explicitBounds_6 a) (isOfFinOrderEqValuationIdentity Ω r t) =
    expInProof_3 ((r • a).1 ⬝ᵥ (r • a).2 + 2 * explicitBounds_7 t (r • a) : ℚ) • isOfFinOrderEqValuationIdentity Ω r t := by
  obtain ⟨l, hl⟩ := submoduleIff_14.1 ha
  have := expIdentity_14 1 (explicitBounds_6 t) (explicitBounds_6 (zmultiplesCarrier l))
    (expInProof_6 Ω)
  rw [zmultiplesCarrierIdentity, mvPowerSeriesPderiv.expDifferentiableEqPow, ← zmultiplesCarrierIdentity,
    expDifferentiableIdentity, ← expEqPow, add_comm, ← addIdentity_32,
    dotProductEq_5, dotProductCommEq_2] at this
  rw [expDifferentiableEqExp_2, hl]
  funext x
  have e := congrFun this ((r : ℝ) • x)
  simp only [Pi.smul_apply, smul_eq_mul, isOfFinOrderEqValuationIdentity] at e ⊢
  rw [Rat.cast_add, expIdentity_4, show (((zmultiplesCarrier l).1 ⬝ᵥ (zmultiplesCarrier l).2 : ℚ) : ℂ) =
    (l.1 ⬝ᵥ l.2 : ℤ) by
    simp [zmultiplesCarrier, dotProduct], mul_right_comm, e, mul_right_comm, ← expIdentity_4]
  congr 2
  push_cast
  ring

private theorem expDifferentiableEqExp_5 (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) (hr : Even r)
    (ha : a ∈ submoduleInProof_55 _) (t : ExplicitBoundsCarrier (Fin g)) :
    expDifferentiable (r ^ 2 : ℕ) (explicitBounds_6 a) (isOfFinOrderEqValuationIdentity Ω r t) = expInProof_3
      ((2 * (r * explicitBounds_7 t a : ℚ) : ℝ) : ℂ) • isOfFinOrderEqValuationIdentity Ω r t := by
  rw [expDifferentiableEqExp_4 mvPowerSeriesPderiv (nsmul_mem ha r), mulIdentity_57]
  obtain ⟨l, rfl⟩ := submoduleIff_14.1 ha
  obtain ⟨s, rfl⟩ := hr
  refine congrArg (· • _) (expIdentity_9 (2 * s ^ 2 * (l.1 ⬝ᵥ l.2)) ?_)
  have : (((zmultiplesCarrier l).1 ⬝ᵥ (zmultiplesCarrier l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by
    simp [zmultiplesCarrier, dotProduct]
  rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
    Int.cast_mul, ← this]
  push_cast
  ring

namespace SubgroupRingAutMatrixActionData

theorem latticeInProof (hr : Even r) (ht : VectorCondition X.lattice r t) :
    ActionCondition X.Ω X.lattice (r ^ 2) (isOfFinOrderEqValuationIdentity X.Ω r t) := by
  have := powGt_3 (X.pNeEval.isOpenUnivDifferentiableOnConst.expDifferentiable X.pNeEval
    (explicitBounds_6 t)) r
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  rw [expDifferentiableEqExp_5 X.pNeEval hr (X.le hl), hz, expIdentity_9 (t := 0) z (by simp)]
  simp [expInProof_3]

private theorem mulEqG (r₀ : r ≠ 0) (h : ActionCondition X.Ω X.lattice (r ^ 2) fun x =>
    G ((r : ℝ) • x)) (l) :
    expDifferentiable 1 (((r * k : ℕ) : ℝ) • explicitBounds_2 l) G = G := fEqG_15 r₀ (by
  rw [← h.2 _ (X.exponent _ (submoduleMembership_12 l)), expDifferentiableIdentity_6, smul_smul, actionEq,
    zmultiplesCarrierIdentity])

theorem powEqSum (r₀ : r ≠ 0) (hr : Even r) (h : ActionCondition X.Ω X.lattice (r ^ 2) F) :
    ∃ c : FactorialCarrier (Fin g) (r * k) → ℂ, (∀ b, ¬ VectorCondition X.lattice r (explicitBounds_9 b) →
      c b = 0) ∧
      F = ∑ b, c b • isOfFinOrderEqValuationIdentity X.Ω r (explicitBounds_9 b) ∧ ∀ b,
        ∃ u : FactorialCarrier (Fin g) (r * k) → ℚ, ((r * k) ^ (2 * g) : ℕ) • c b •
        isOfFinOrderEqValuationIdentity X.Ω r (explicitBounds_9 b) = ∑ l,
          expInProof_3 (u l) • expDifferentiable (r ^ 2 : ℕ) (explicitBounds_6 (k • explicitBounds_9 l)) F := by
  obtain ⟨G, hG, rfl⟩ := existsCastNeZeroInvSmulSmul r₀ h.1
  have := NeZero.mk (mul_ne_zero r₀ X.ne_zero)
  choose c hc using submoduleEqExpDifferentiable X.pNeEval (hr.mul_right k) hG (mulEqG r₀ h)
  have card : Fintype.card (FactorialCarrier (Fin g) (r * k)) = (r * k) ^ (2 * g) := by
    simp [two_mul, pow_add]
  have z : (((r * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  have vector (l : FactorialCarrier (Fin g) (r * k)) :
    r • k • explicitBounds_9 l = zmultiplesCarrier (valuationInteger l) := injectiveInProof_33 (by
    rw [smul_smul, actionEq, explicitBoundsIdentity_14,
      valuationIntegerIdentity, smul_inv_smul₀ (NeZero.ne _), zmultiplesCarrierIdentity])
  have part (b) :
    ∃ u : FactorialCarrier (Fin g) (r * k) → ℚ, c b • isOfFinOrderEqValuationIdentity X.Ω r (explicitBounds_9 b) =
      ∑ l, expInProof_3 (u l) • expDifferentiable (r ^ 2 : ℕ) (explicitBounds_6 (k • explicitBounds_9 l))
        fun x => G ((r : ℝ) • x) := by
    refine ⟨fun l => -2 * explicitBounds_7 (explicitBounds_9 b) (zmultiplesCarrier (valuationInteger l)) +
      ((valuationInteger l).1 ⬝ᵥ (valuationInteger l).2 : ℤ), funext fun x =>
      (explicitBoundsIdentity_14 b ▸ congrFun (hc b).symm ((r : ℝ) • x) :).trans ?_⟩
    simp only [submoduleInProof_135, expExpDifferentiable, expDifferentiableIdentity_6, vector, ← zmultiplesCarrierIdentity,
      ← explicitBoundsIdentity_14, dotProductEq_5, Finset.sum_apply,
      Pi.smul_apply,
      smul_eq_mul, Rat.cast_add, expIdentity_4, Rat.cast_intCast, expEqPow, mul_assoc]
    simp
  refine ⟨fun b => (((r * k) ^ (2 * g) : ℕ) : ℂ)⁻¹ * c b, fun b nd =>
    mul_eq_zero_of_right _ (by_contra fun c₀ =>
    nd fun l hl => ?_), funext fun x => ?_, fun b => (part b).imp fun u e => ?_⟩
  · obtain ⟨u, e⟩ := part b
    have m : isOfFinOrderEqValuationIdentity X.Ω r (explicitBounds_9 b) ∈ submoduleInProof_79 X.Ω X.lattice (r ^ 2) :=
      (Submodule.smul_mem_iff _ c₀).1
      (e ▸ Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (h.evalIdentity_10 X.pNeEval fun y hy => by
        obtain ⟨z, hz⟩ := ExplicitAbelianVarieties.zIdentity_9 (submoduleMembership_12 (valuationInteger a)) (X.le hy)
        exact ⟨r * z, by rw [Int.cast_mul, ← hz, ← vector, mulIdentity_53 r]; push_cast; ring⟩))
    obtain ⟨w, hw⟩ :=
      rEqK_2 (smul_left_injective ℂ (valueNeZero_52 X.pNeEval r₀
      (explicitBounds_9 b))
      (((expDifferentiableEqExp_5 X.pNeEval hr (X.le hl) _).symm.trans (m.2 l hl)).trans
        (one_smul _ _).symm))
    exact ⟨w, by exact_mod_cast hw⟩
  · have := congrFun (submoduleEqCard (m := r * k) (F := G)) ((r : ℝ) • x)
    simp only [hc, card, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, isOfFinOrderEqValuationIdentity,
      explicitBoundsIdentity_14, mul_assoc, ← Finset.mul_sum, this,
      inv_mul_cancel_left₀ z]
  · rw [← e, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ z]

theorem fEqZero_2 (r₀ : r ≠ 0) (hr : Even r) (h : ActionCondition X.Ω X.lattice (r ^ 2) F)
    (z : ∀ a, (r ^ 2 * k ^ 2) • a ∈ X.lattice → F (explicitBounds_6 a) = 0) : F = 0 := by
  obtain ⟨G, hG, rfl⟩ := existsCastNeZeroInvSmulSmul r₀ h.1
  have m₀ := mul_ne_zero r₀ X.ne_zero
  obtain rfl : G = 0 := by_contra fun G₀ => by
    obtain ⟨l, hl⟩ :=
      WittVectorMvPolynomialCondition.evalNeZero_3 (k := 1) ⟨by simpa using hG, by simpa using mulEqG r₀ h⟩
      X.pNeEval (hr.mul_right k) m₀ (by simp) G₀
    have := z ((r : ℚ)⁻¹ • ((r * k : ℕ) : ℚ)⁻¹ • zmultiplesCarrier l) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k * r) by
        ring, mul_smul, mul_smul, aIdentity_9 r₀, aIdentity_9 m₀]
      exact X.exponent _ (submoduleMembership_12 l))
    beta_reduce at this
    rw [← actionEq, aIdentity_9 r₀, actionEq_2, zmultiplesCarrierIdentity, Rat.cast_inv,
      Rat.cast_natCast] at this
    exact hl this
  rfl

end SubgroupRingAutMatrixActionData

end ExplicitAbelianVarieties

end
