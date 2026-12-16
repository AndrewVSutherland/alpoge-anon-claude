import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableEvenCondition
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.QuotientAddGroupSym

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ChartsAndUniformization Matrix

variable {g k m n : ℕ} {L : AddSubgroup (ZmultiplesCarrier (Fin g))} {a a' a'' b b' l t : ZmultiplesCarrier (Fin g)}

theorem addIdentity_32 (a b : ZmultiplesCarrier (Fin g)) : existsEncArr (a + b) = existsEncArr a + existsEncArr b := by ext <;> simp [existsEncArr]

theorem valueEqZero_101 : existsEncArr (0 : ZmultiplesCarrier (Fin g)) = 0 := by ext <;> simp [existsEncArr]

theorem actionEq_2 (c : ℚ) (a : ZmultiplesCarrier (Fin g)) : existsEncArr (c • a) = (c : ℝ) • existsEncArr a := by ext <;> simp [existsEncArr]

theorem actionEq (c : ℕ) (a : ZmultiplesCarrier (Fin g)) : existsEncArr (c • a) = (c : ℝ) • existsEncArr a := by ext <;> simp [existsEncArr]

theorem actionEq_3 (b : toLexInProof (Fin g) m) : existsEncArr (natDegreeEqEval b) = mvPolynomialEqAeval b := by ext <;> simp [existsEncArr, natDegreeEqEval, mvPolynomialEqAeval]

theorem symIdentity_9 (a b : ZmultiplesCarrier (Fin g)) : sym (existsEncArr a) (existsEncArr b) = subIsSymm a b := by simp [sym, subIsSymm, existsEncArr, dotProduct]

theorem addIdentity_307 (a a' b : ZmultiplesCarrier (Fin g)) : subIsSymm (a + a') b = subIsSymm a b + subIsSymm a' b := by simp [subIsSymm]; ring

theorem addIdentity_344 (a b b' : ZmultiplesCarrier (Fin g)) : subIsSymm a (b + b') = subIsSymm a b + subIsSymm a b' := by simp [subIsSymm]; ring

theorem mulIdentity_433 (c : ℚ) (a b : ZmultiplesCarrier (Fin g)) : subIsSymm (c • a) b = c * subIsSymm a b := by simp [subIsSymm]; ring

theorem mulIdentity_287 (c : ℚ) (a b : ZmultiplesCarrier (Fin g)) : subIsSymm a (c • b) = c * subIsSymm a b := by simp [subIsSymm]; ring

theorem mulIdentity_53 (c : ℕ) (a b : ZmultiplesCarrier (Fin g)) : subIsSymm (c • a) b = c * subIsSymm a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, mulIdentity_433]

theorem mulIdentity_57 (c : ℕ) (a b : ZmultiplesCarrier (Fin g)) : subIsSymm a (c • b) = c * subIsSymm a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, mulIdentity_287]

theorem dotProductCommEq_2 (a b : ZmultiplesCarrier (Fin g)) : subIsSymm a b = -subIsSymm b a := by simp [subIsSymm, dotProduct_comm]

theorem aIdentity_9 (n₀ : n ≠ 0) (a : ZmultiplesCarrier (Fin g)) : n • (n : ℚ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]

def zmultiplesCarrier (l : (Fin g → ℤ) × (Fin g → ℤ)) : ZmultiplesCarrier (Fin g) := (fun i => l.1 i, fun i => l.2 i)

theorem zmultiplesCarrierIdentity (l : (Fin g → ℤ) × (Fin g → ℤ)) : existsEncArr (zmultiplesCarrier l) = weierstrassPIdentity l := by
  ext <;> simp [existsEncArr, weierstrassPIdentity, zmultiplesCarrier]

theorem submoduleIff_14 : a ∈ submoduleInProof_19 (Fin g) ↔ ∃ l, a = zmultiplesCarrier l := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), by ext <;> simp [zmultiplesCarrier, ← hx, ← hy]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [zmultiplesCarrier]⟩, fun i _ => ⟨l.2 i, by simp [zmultiplesCarrier]⟩⟩

theorem submoduleMembership_12 (l : (Fin g → ℤ) × (Fin g → ℤ)) : zmultiplesCarrier l ∈ submoduleInProof_19 (Fin g) :=
  submoduleIff_14.2 ⟨l, rfl⟩

theorem injectiveInProof_33 : Function.Injective (existsEncArr : ZmultiplesCarrier (Fin g) → V (Fin g)) := fun a b h => by
  ext i
  exacts [Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i),
    Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i)]

theorem zIdentity_9 (ha : a ∈ submoduleInProof_19 (Fin g)) (hb : b ∈ submoduleInProof_19 (Fin g)) : ∃ z : ℤ, subIsSymm a b = z := by
  obtain ⟨l, rfl⟩ := submoduleIff_14.1 ha
  obtain ⟨l', rfl⟩ := submoduleIff_14.1 hb
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [subIsSymm, zmultiplesCarrier, dotProduct]⟩

theorem aMemSubmodule_2 (h : ∀ l ∈ submoduleInProof_19 (Fin g), ∃ z : ℤ, subIsSymm l a = z) : a ∈ submoduleInProof_19 (Fin g) := by
  obtain ⟨l, e⟩ := xIdentity_35 (x := existsEncArr a) fun l => (h _ (submoduleMembership_12 l)).imp fun z hz => by
    rw [← zmultiplesCarrierIdentity, symIdentity_9, hz, Rat.cast_intCast]
  exact submoduleIff_14.2 ⟨l, injectiveInProof_33 (by rw [e, zmultiplesCarrierIdentity])⟩

theorem xIdentity_21 {x : V (Fin g)} (h : IsRat x) : ∃ a, existsEncArr a = x := by
  obtain ⟨m, l, m₀, h⟩ := h
  exact ⟨(m : ℚ)⁻¹ • zmultiplesCarrier l, by
    rw [actionEq_2, zmultiplesCarrierIdentity, ← h, Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m₀)]⟩

theorem submoduleMembership_32 (a : ZmultiplesCarrier (Fin g)) : ∃ n ≠ 0, n • a ∈ submoduleInProof_19 (Fin g) := by
  have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_, fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem lMembership_2 (h : m • a ∈ L) (hm : m ∣ n) : n • a ∈ L := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, mul_smul]
  exact nsmul_mem h c

namespace MatrixAlgCondition
variable {u v : AddMonoid.End (ZmultiplesCarrier (Fin g) ⧸ L)}

theorem add (h : MatrixAlgCondition u n a a') (h' : MatrixAlgCondition u n b b') : MatrixAlgCondition u n (a + b) (a' + b') := by
  rw [MatrixAlgCondition, smul_add, smul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, map_add, h, h']

theorem valuationLeSize (h : MatrixAlgCondition u n a a') (c : ℕ) : MatrixAlgCondition u n (c • a) (c • a') := by
  rw [MatrixAlgCondition, smul_comm, smul_comm _ c, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul, map_nsmul, h]

theorem smulSmulMulInv (h : MatrixAlgCondition u (n * m) a a') : MatrixAlgCondition u n ((m : ℚ)⁻¹ • a) ((m : ℚ)⁻¹ • a') := by
  rwa [MatrixAlgCondition, smul_smul, smul_smul, ← mul_inv, ← Nat.cast_mul]

theorem mono (h : MatrixAlgCondition u n a a') (n₀ : n ≠ 0) (hm : m ∣ n) : MatrixAlgCondition u m a a' := by
  obtain ⟨c, rfl⟩ := hm
  simpa only [aIdentity_9 (right_ne_zero_of_mul n₀)] using h.smulSmulMulInv.valuationLeSize c

theorem aEqAdd (h : MatrixAlgCondition u n a a') (h' : MatrixAlgCondition u n a a'') (n₀ : n ≠ 0) : ∃ l ∈ L, a'' = a' + n • l :=
  ⟨_, QuotientAddGroup.eq.1 (h.symm.trans h'), by
    rw [smul_add, smul_neg, aIdentity_9 n₀, aIdentity_9 n₀, add_neg_cancel_left]⟩

theorem lMembership (h : MatrixAlgCondition u n a a') (n₀ : n ≠ 0) (ha : m • a ∈ L) : m • a' ∈ L := by
  have e := (h.mono n₀ (one_dvd n)).valuationLeSize m
  rw [MatrixAlgCondition, Nat.cast_one, inv_one, one_smul, one_smul, (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero] at e
  exact (QuotientAddGroup.eq_zero_iff _).1 e.symm

theorem aInProof (h : MatrixAlgCondition (v * u) n a a'') (h' : MatrixAlgCondition u n a a') : MatrixAlgCondition v n a' a'' := by
  rw [MatrixAlgCondition, ← h', ← h]
  rfl

end MatrixAlgCondition

namespace SubgroupRingAutMatrixActionData
variable {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {σ : Γ}

variable (X) in
theorem nNeAddSubgroup (a : ZmultiplesCarrier (Fin g)) : ∃ n ≠ 0, n • a ∈ X.lattice := by
  obtain ⟨n, n₀, h⟩ := submoduleMembership_32 a
  exact ⟨k * n, mul_ne_zero X.ne_zero n₀, by rw [mul_smul]; exact X.exponent _ h⟩

theorem zIdentity_9 (ha : a ∈ X.lattice) (hb : b ∈ X.lattice) : ∃ z : ℤ, subIsSymm a b = z :=
  ExplicitAbelianVarieties.zIdentity_9 (X.le ha) (X.le hb)

theorem relativeInequalityAtGtInl (σ : Γ) (n₀ : n ≠ 0) (a : ZmultiplesCarrier (Fin g)) : ∃ a', MatrixAlgCondition (X.action σ) n a a' := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (X.action σ ((n : ℚ)⁻¹ • a : ZmultiplesCarrier (Fin g)))
  exact ⟨n • y, by rw [MatrixAlgCondition, smul_comm, aIdentity_9 n₀, hy]⟩

theorem MatrixAlgCondition.actionInProof {m : ℕ} (n₀ : n ≠ 0) (hm : m ∣ n) (h : MatrixAlgCondition (X.action σ) n a a') : MatrixAlgCondition (X.action σ) m a a' :=
  h.mono n₀ hm

theorem actionInProof_10 (h : MatrixAlgCondition (X.action σ) n a a') : MatrixAlgCondition (X.action σ⁻¹) n a' a :=
  MatrixAlgCondition.aInProof (by rw [← map_mul, inv_mul_cancel, map_one]; rfl) h

theorem latticeMembership (σ : Γ) (n₀ : n ≠ 0) (a' : ZmultiplesCarrier (Fin g)) :
    ∃ a, MatrixAlgCondition (X.action σ) n a a' ∧ ∀ m : ℕ, m • a' ∈ X.lattice → m • a ∈ X.lattice :=
  (relativeInequalityAtGtInl σ⁻¹ n₀ a').imp fun _ h => ⟨by simpa only [inv_inv] using actionInProof_10 h, fun _ => h.lMembership n₀⟩

theorem pairingMonoEq {b b' : ZmultiplesCarrier (Fin g)} (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice) (hb : n • b ∈ X.lattice)
    (h : MatrixAlgCondition (X.action σ) (2 * n) a a') (h' : MatrixAlgCondition (X.action σ) (2 * n) b b') :
    σ.1 (ex (subIsSymm a b : ℚ)) = ex (subIsSymm a' b' : ℚ) := by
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
  refine SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (z₁ + z₂ + 2 * n * n * z₃) ?_
  rw [mulIdentity_53] at h₁
  rw [mulIdentity_57] at h₂
  simp only [addIdentity_307, addIdentity_344, mulIdentity_53, mulIdentity_57, h₃]
  norm_cast
  push_cast
  linear_combination 2 * h₁ + 2 * h₂

end SubgroupRingAutMatrixActionData

end ExplicitAbelianVarieties
