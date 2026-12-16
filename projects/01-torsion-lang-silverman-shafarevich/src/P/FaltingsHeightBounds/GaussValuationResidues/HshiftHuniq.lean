module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace ArithmeticAbelianHeightsCondition_44
open Matrix Complex

variable {g M : ℕ}

def hshiftInProof (a : GenElimCondition g M) : Fin g ⊕ Fin g → ℤ := fun j => ((a j).val : ℤ)

theorem zModIdentity_268 (hM : 0 < M) (a : GenElimCondition g M) (j : Fin g ⊕ Fin g) :
    ((hshiftInProof a j : ℤ) : ZMod (M ^ 2)) = a j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  simp [hshiftInProof]

theorem submoduleIdentity_20 (hM : 0 < M) (a : GenElimCondition g M) :
    (fun j => ((hshiftInProof a j : ℤ) : ZMod (M ^ 2))) = a :=
  funext (zModIdentity_268 hM a)

theorem powDivisibility_43 (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) (j : Fin g ⊕ Fin g) :
    ((M ^ 2 : ℕ) : ℤ) ∣ hshiftInProof (M := M) (fun j => (n j : ZMod (M ^ 2))) j - n j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [zModIdentity_268 hM]
  simp

theorem powDvdAdd_10 (hM : 0 < M) (a b : GenElimCondition g M) (j : Fin g ⊕ Fin g) :
    ((M ^ 2 : ℕ) : ℤ) ∣ hshiftInProof (a + b) j - (hshiftInProof a j + hshiftInProof b j) := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [zModIdentity_268 hM]

theorem elimEqAdd (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    mapsToIdentity τ (q + q') = mapsToIdentity τ q + mapsToIdentity τ q' := by
  unfold mapsToIdentity
  rw [← mulVec_add]
  congr 1
  funext j
  simp

theorem subIdentity_88 (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    mapsToIdentity τ (q - q') = mapsToIdentity τ q - mapsToIdentity τ q' := by
  unfold mapsToIdentity
  rw [← mulVec_sub]
  congr 1
  funext j
  simp

theorem unfoldMulVecNegEq (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g ⊕ Fin g → ℚ) :
    mapsToIdentity τ (-q) = -mapsToIdentity τ q := by
  unfold mapsToIdentity
  rw [← mulVec_neg]
  congr 1
  funext j
  simp

theorem subGt_43 (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) {a n : Fin g ⊕ Fin g → ℤ}
    (h : ∀ j, ((M ^ 2 : ℕ) : ℤ) ∣ a j - n j) :
    BijectiveCondition τ M (mapsToIdentity τ (fun j => (a j : ℚ) / M) - mapsToIdentity τ (fun j => (n j : ℚ) / M)) := by
  choose k hk using h
  refine ⟨k, ?_⟩
  rw [← subIdentity_88]
  congr 1
  funext j
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : (a j : ℚ) - n j = (M : ℚ) * ((M : ℚ) * k j) := by
    have := hk j
    push_cast at this
    rw [← Int.cast_sub, this]
    push_cast
    ring
  simp only [Pi.sub_apply]
  rw [div_sub_div_same, e, mul_div_cancel_left₀ _ hM']

theorem intCastZModEq (hM : 0 < M) {n n' : Fin g ⊕ Fin g → ℤ} (h : ∀ j, (M : ℤ) ∣ n j - n' j) :
    haveINeZero_5 hM n = haveINeZero_5 hM n' := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have e : ∀ m m' : ℤ, ((k + 1 : ℕ) : ℤ) ∣ m - m' → (Fin.intCast m : Fin (k + 1)) = Fin.intCast m' :=
    fun m m' hm => ((ZMod.intCast_eq_intCast_iff_dvd_sub m' m (k + 1)).2 hm).symm
  simp only [haveINeZero_5, Prod.mk.injEq]
  exact ⟨funext fun i => e _ _ (h _), funext fun i => e _ _ (h _)⟩

theorem zeroApplyInjEqEq (hM : 0 < M) {n : Fin g ⊕ Fin g → ℤ} (h : ∀ j, (M : ℤ) ∣ n j) :
    haveINeZero_5 hM n = arithmeticAbelianHeights_5 hM := by
  rw [intCastZModEq hM (n' := 0) (by simpa using h)]
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  simp only [haveINeZero_5, arithmeticAbelianHeights_5, Pi.zero_apply, Prod.mk.injEq]
  constructor <;> funext i <;> apply Fin.ext <;> simp [Fin.intCast_def'] <;>
    exact (Int.cast_zero : ((0 : ℤ) : ZMod (k + 1)) = 0)

theorem conjIdentityIdentity_20 (a b : Fin g ⊕ Fin g → ℚ) : conjIdentity a b = -conjIdentity b a := by
  simp only [conjIdentity, ← Finset.sum_neg_distrib]
  congr 1
  funext i
  ring

theorem conjIdentityIdentity_25 (a b : Fin g ⊕ Fin g → ℤ) :
    conjIdentity (fun j => (a j : ℚ) / M) (fun j => (b j : ℚ)) =
      -conjIdentity (fun j => (b j : ℚ) / M) (fun j => (a j : ℚ)) := by
  simp only [conjIdentity, ← Finset.sum_neg_distrib]
  congr 1
  funext i
  ring

theorem kIdentity_24 (v : Fin g ⊕ Fin g → ℚ)
    (h : ∀ e : Fin g ⊕ Fin g → ℤ, ∃ k : ℤ, conjIdentity v (fun j => (e j : ℚ)) = k) (j : Fin g ⊕ Fin g) :
    ∃ k : ℤ, v j = k := by
  rcases j with i | i
  · obtain ⟨k, hk⟩ := h fun j => if j = .inr i then 1 else 0
    refine ⟨k, ?_⟩
    simpa [conjIdentity] using hk
  · obtain ⟨k, hk⟩ := h fun j => if j = .inl i then 1 else 0
    refine ⟨-k, ?_⟩
    simp [conjIdentity] at hk
    push_cast
    linarith

theorem algebraMapEqExp_3 [Algebra AlgebraicClosureCarrier ℂ] (q : ℚ) :
    ∃ ζ : AlgebraicClosureCarrier, algebraMap AlgebraicClosureCarrier ℂ ζ = exp (2 * Real.pi * I * q) := by
  have hw : exp (2 * Real.pi * I * q) ^ q.den = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨q.num, ?_⟩
    have : (q : ℂ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    linear_combination (2 * Real.pi * I) * this
  haveI : NeZero q.den := ⟨q.den_nz⟩
  haveI : NeZero ((q.den : ℕ) : AlgebraicClosureCarrier) := ⟨by exact_mod_cast q.den_nz⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic q.den AlgebraicClosureCarrier)
    (Polynomial.degree_cyclotomic_pos q.den AlgebraicClosureCarrier q.den_pos).ne'
  have hprim : IsPrimitiveRoot ζ q.den := Polynomial.isRoot_cyclotomic_iff.mp hζ
  obtain ⟨i, -, hi⟩ := (hprim.map_of_injective (algebraMap AlgebraicClosureCarrier ℂ).injective).eq_pow_of_pow_eq_one hw
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

def addSubgroupInProof_3 (g M : ℕ) : AddSubgroup (GenElimCondition g M) where
  carrier := {a | M • a = 0}
  add_mem' {a b} ha hb := by
    show M • (a + b) = 0
    rw [smul_add, show M • a = 0 from ha, show M • b = 0 from hb, add_zero]
  zero_mem' := smul_zero _
  neg_mem' {a} ha := by
    show M • -a = 0
    rw [smul_neg, show M • a = 0 from ha, neg_zero]

theorem zModIff_17 (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) :
    (fun j => (n j : ZMod (M ^ 2))) ∈ addSubgroupInProof_3 g M ↔ ∀ j, (M : ℤ) ∣ n j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  show M • (fun j => (n j : ZMod (M ^ 2))) = 0 ↔ _
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  rw [show ((M : ZMod (M ^ 2)) * (n j : ZMod (M ^ 2))) = (((M : ℤ) * n j : ℤ) : ZMod (M ^ 2)) by
      push_cast; ring, ZMod.intCast_zmod_eq_zero_iff_dvd,
    show (((M ^ 2 : ℕ) : ℤ)) = (M : ℤ) * M by push_cast; ring]
  exact Int.mul_dvd_mul_iff_left (by exact_mod_cast hM.ne')

section Field

variable [Algebra AlgebraicClosureCarrier ℂ] {τ : Matrix (Fin g) (Fin g) ℂ} {E : Type} [Field E] [Algebra AlgebraicClosureCarrier E]
  {x : CharZeroDerivationRankGermData g M → E}

def matrixIdentity_3 (hM : 0 < M) (x : CharZeroDerivationRankGermData g M → E) (a : GenElimCondition g M) : E :=
  x (haveINeZero_5 hM (hshiftInProof a))

theorem mulDistinct (hM : 0 < M) (hx : x (arithmeticAbelianHeights_5 hM) = 1) {z : Fin g → ℂ}
    (hθ : expInProof_2 M τ z ≠ 0) {ev : E →ₐ[AlgebraicClosureCarrier] ℂ} (h : ExpCondition_5 τ x z ev) :
    expInProof_2 M τ z (arithmeticAbelianHeights_5 hM) ≠ 0 ∧
      ∀ c, expInProof_2 M τ z c = expInProof_2 M τ z (arithmeticAbelianHeights_5 hM) * ev (x c) := by
  obtain ⟨κ, hκ⟩ := h
  have hc : ∀ c, expInProof_2 M τ z c = κ * ev (x c) := fun c => by
    simpa using congrFun hκ c
  have h0 : expInProof_2 M τ z (arithmeticAbelianHeights_5 hM) = κ := by rw [hc, hx, map_one, mul_one]
  refine ⟨?_, fun c => by rw [h0]; exact hc c⟩
  rw [h0]
  rintro rfl
  exact hθ (funext fun c => by rw [hc]; simp)

theorem sIdentity_94 {z₀ : Fin g → ℂ} {hMap_304 : E →ₐ[AlgebraicClosureCarrier] ℂ}
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev → ∀ evalEqZero_5, ExpCondition_5 τ x z evalEqZero_5 → evalEqZero_5 = ev)
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev → ∀ w, ExpCondition_5 τ x w ev ↔ BijectiveCondition τ M (z - w))
    {s s' : E ≃ₐ[AlgebraicClosureCarrier] E} {p p' : Fin g → ℂ}
    (hs : ExpCondition_5 τ x (z₀ + p) (hMap_304.comp (s : E →ₐ[AlgebraicClosureCarrier] E)))
    (hs' : ExpCondition_5 τ x (z₀ + p') (hMap_304.comp (s' : E →ₐ[AlgebraicClosureCarrier] E))) (hp : BijectiveCondition τ M (p - p')) : s = s' := by
  have h1 : ExpCondition_5 τ x (z₀ + p') (hMap_304.comp (s : E →ₐ[AlgebraicClosureCarrier] E)) :=
    (hper _ _ hs _).2 (by rwa [add_sub_add_left_eq_sub])
  have h2 := huniq _ _ h1 _ hs'
  ext y
  have h3 := congrArg (fun f : E →ₐ[AlgebraicClosureCarrier] ℂ => f y) h2
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom] at h3
  exact (hMap_304.toRingHom.injective h3).symm

variable (t : (Fin g ⊕ Fin g → ℚ) → E ≃ₐ[AlgebraicClosureCarrier] E)

def zMod_50 (a : GenElimCondition g M) : E ≃ₐ[AlgebraicClosureCarrier] E := t fun j => (hshiftInProof a j : ℚ) / M

theorem addGtZMod_2 (hM : 0 < M)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev →
      ExpCondition_5 τ x (z + mapsToIdentity τ q) (ev.comp (t q : E →ₐ[AlgebraicClosureCarrier] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev → ∀ w, ExpCondition_5 τ x w ev ↔ BijectiveCondition τ M (z - w))
    (n : Fin g ⊕ Fin g → ℤ) {z : Fin g → ℂ} {ev : E →ₐ[AlgebraicClosureCarrier] ℂ} (h : ExpCondition_5 τ x z ev) :
    ExpCondition_5 τ x (z + mapsToIdentity τ fun j => n j / M)
      (ev.comp (zMod_50 t (fun j => (n j : ZMod (M ^ 2))) : E →ₐ[AlgebraicClosureCarrier] E)) := by
  have h1 := ht (fun j => (hshiftInProof (M := M) (fun j => (n j : ZMod (M ^ 2))) j : ℚ) / M) z ev h
  refine (hper _ _ h1 _).2 ?_
  rw [add_sub_add_left_eq_sub]
  exact subGt_43 hM τ (powDivisibility_43 hM n)

theorem zModIdentity_316 (hM : 0 < M)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev →
      ExpCondition_5 τ x (z + mapsToIdentity τ q) (ev.comp (t q : E →ₐ[AlgebraicClosureCarrier] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev → ∀ w, ExpCondition_5 τ x w ev ↔ BijectiveCondition τ M (z - w))
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev → ∀ evalEqZero_5, ExpCondition_5 τ x z evalEqZero_5 → evalEqZero_5 = ev)
    {z₀ : Fin g → ℂ} {hMap_304 : E →ₐ[AlgebraicClosureCarrier] ℂ} (h₀ : ExpCondition_5 τ x z₀ hMap_304) (a b : GenElimCondition g M) (y : E) :
    zMod_50 t (a + b) y = zMod_50 t a (zMod_50 t b y) := by
  set matrixInProof_10 : Fin g ⊕ Fin g → ℚ := fun j => (hshiftInProof a j : ℚ) / M
  set rNeEval : Fin g ⊕ Fin g → ℚ := fun j => (hshiftInProof b j : ℚ) / M
  have key : zMod_50 t (a + b) = (zMod_50 t b).trans (zMod_50 t a) := by
    have h1 := ht rNeEval _ _ (ht matrixInProof_10 z₀ hMap_304 h₀)
    have e : hMap_304.comp ((zMod_50 t b).trans (zMod_50 t a) : E →ₐ[AlgebraicClosureCarrier] E) =
        (hMap_304.comp (t matrixInProof_10 : E →ₐ[AlgebraicClosureCarrier] E)).comp (t rNeEval : E →ₐ[AlgebraicClosureCarrier] E) := by
      ext y
      rfl
    refine sIdentity_94 huniq hper (ht (fun j => (hshiftInProof (a + b) j : ℚ) / M) z₀ hMap_304 h₀)
      (p' := mapsToIdentity τ matrixInProof_10 + mapsToIdentity τ rNeEval) (by rw [e, ← add_assoc]; exact h1) ?_
    have e2 : matrixInProof_10 + rNeEval = fun j => ((hshiftInProof a j + hshiftInProof b j : ℤ) : ℚ) / M := by
      funext j
      simp only [matrixInProof_10, rNeEval, Pi.add_apply]
      push_cast
      ring
    rw [← elimEqAdd, e2]
    exact subGt_43 hM τ (powDvdAdd_10 hM a b)
  rw [key]
  rfl

theorem mulEqConjIdentity (hM : 0 < M) (hτ : SiegelImpl τ) (hx : x (arithmeticAbelianHeights_5 hM) = 1)
    (hθ : ∀ z, expInProof_2 M τ z ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev →
      ExpCondition_5 τ x (z + mapsToIdentity τ q) (ev.comp (t q : E →ₐ[AlgebraicClosureCarrier] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev → ∀ w, ExpCondition_5 τ x w ev ↔ BijectiveCondition τ M (z - w))
    (hshift : MatrixSiegelCondition_74) {z₀ : Fin g → ℂ} {hMap_304 : E →ₐ[AlgebraicClosureCarrier] ℂ} (h₀ : ExpCondition_5 τ x z₀ hMap_304)
    (n n' : Fin g ⊕ Fin g → ℤ) : ∃ (q : ℚ) (ζ : AlgebraicClosureCarrier), algebraMap AlgebraicClosureCarrier ℂ ζ = exp (2 * Real.pi * I * q) ∧
      x (haveINeZero_5 hM n') * zMod_50 t (fun j => (n' j : ZMod (M ^ 2))) (x (haveINeZero_5 hM n)) =
        algebraMap AlgebraicClosureCarrier E ζ * x (haveINeZero_5 hM (n + n')) ∧
      ∀ l : Fin g ⊕ Fin g → ℤ, (∀ j, n' j = M * l j) →
        ∃ k : ℤ, q = conjIdentity (fun j => n j / M) (fun j => l j) + k := by
  obtain ⟨q, hq, hq'⟩ := hshift g M hM τ hτ n n'
  obtain ⟨ζ, hζ⟩ := algebraMapEqExp_3 q
  refine ⟨q, ζ, hζ, ?_, hq'⟩
  have v₁ := mulDistinct hM hx (hθ z₀) h₀
  have v₂ := mulDistinct hM hx (hθ _) (addGtZMod_2 t hM ht hper n' h₀)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom] at v₂
  apply hMap_304.toRingHom.injective
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, AlgHom.commutes, hζ]
  have e := hq z₀
  rw [v₂.2 (haveINeZero_5 hM n), v₁.2 (haveINeZero_5 hM n'), v₁.2 (haveINeZero_5 hM (n + n'))] at e
  apply mul_left_cancel₀ (mul_ne_zero v₁.1 v₂.1)
  linear_combination e

theorem valueNeZero_151 (hM : 0 < M) (hx : x (arithmeticAbelianHeights_5 hM) = 1)
    (hθ : ∀ z, expInProof_2 M τ z ≠ 0) (hdenseImpl : DenseRange (mapsToIdentity τ))
    (hcont : ∀ c, Continuous fun z => expInProof_2 M τ z c) (hsupp : ∀ c, ∃ z, expInProof_2 M τ z c ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev →
      ExpCondition_5 τ x (z + mapsToIdentity τ q) (ev.comp (t q : E →ₐ[AlgebraicClosureCarrier] E)))
    {z₀ : Fin g → ℂ} {hMap_304 : E →ₐ[AlgebraicClosureCarrier] ℂ} (h₀ : ExpCondition_5 τ x z₀ hMap_304) (c : CharZeroDerivationRankGermData g M) : x c ≠ 0 := by
  obtain ⟨z₁, hz₁⟩ := hsupp c
  have hU : IsOpen ((fun w => z₀ + w) ⁻¹' {z | expInProof_2 M τ z c ≠ 0}) :=
    (isOpen_compl_singleton.preimage (hcont c)).preimage (continuous_const.add continuous_id)
  obtain ⟨q, hq⟩ := hdenseImpl.exists_mem_open hU ⟨z₁ - z₀, by
    show expInProof_2 M τ (z₀ + (z₁ - z₀)) c ≠ 0
    rwa [add_sub_cancel]⟩
  have v := mulDistinct hM hx (hθ _) (ht q z₀ hMap_304 h₀)
  intro h0
  exact hq (by rw [v.2 c]; simp [h0])

theorem zModIffConjIdentity (hM : 0 < M) (hτ : SiegelImpl τ) (hx : x (arithmeticAbelianHeights_5 hM) = 1)
    (hθ : ∀ z, expInProof_2 M τ z ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev →
      ExpCondition_5 τ x (z + mapsToIdentity τ q) (ev.comp (t q : E →ₐ[AlgebraicClosureCarrier] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev → ∀ w, ExpCondition_5 τ x w ev ↔ BijectiveCondition τ M (z - w))
    (hshift : MatrixSiegelCondition_74) {z₀ : Fin g → ℂ} {hMap_304 : E →ₐ[AlgebraicClosureCarrier] ℂ} (h₀ : ExpCondition_5 τ x z₀ hMap_304)
    (hNeInProof : ∀ c, x c ≠ 0) (n l : Fin g ⊕ Fin g → ℤ) :
    zMod_50 t (fun j => ((M * l j : ℤ) : ZMod (M ^ 2))) (x (haveINeZero_5 hM n)) = x (haveINeZero_5 hM n) ↔
      ∃ k : ℤ, conjIdentity (fun j => n j / M) (fun j => l j) = k := by
  obtain ⟨q, ζ, hζ, hidImpl, hq⟩ := mulEqConjIdentity t hM hτ hx hθ ht hper hshift h₀ n (fun j => M * l j)
  obtain ⟨k₀, hk₀⟩ := hq l fun j => rfl
  rw [zeroApplyInjEqEq hM (n := fun j => (M : ℤ) * l j) (fun j => dvd_mul_right _ _), hx, one_mul,
    intCastZModEq hM (n := n + fun j => (M : ℤ) * l j) (n' := n) (fun j => by simp)] at hidImpl
  rw [hidImpl]
  have e1 : algebraMap AlgebraicClosureCarrier E ζ * x (haveINeZero_5 hM n) = x (haveINeZero_5 hM n) ↔ ζ = 1 := by
    constructor
    · intro h
      have h2 : (algebraMap AlgebraicClosureCarrier E ζ - 1) * x (haveINeZero_5 hM n) = 0 := by
        rw [sub_mul, h, one_mul, sub_self]
      have h3 := (mul_eq_zero.1 h2).resolve_right (hNeInProof _)
      exact (algebraMap AlgebraicClosureCarrier E).injective (by rw [map_one]; exact sub_eq_zero.1 h3)
    · rintro rfl
      simp
  have e2 : ζ = 1 ↔ ∃ k : ℤ, q = k := by
    rw [← (algebraMap AlgebraicClosureCarrier ℂ).injective.eq_iff, map_one, hζ, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have h3 : (q : ℂ) = k := mul_left_cancel₀ h2 (by linear_combination hk)
      exact ⟨k, by exact_mod_cast h3⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; ring⟩
  rw [e1, e2, hk₀]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - k₀, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + k₀, by push_cast; linarith⟩

theorem existsHaveINeZero (hM : 0 < M) (hτ : SiegelImpl τ) (hx : x (arithmeticAbelianHeights_5 hM) = 1)
    (hθ : ∀ z, expInProof_2 M τ z ≠ 0) (hinj : Function.Injective (mapsToIdentity τ)) (hdenseImpl : DenseRange (mapsToIdentity τ))
    (hcont : ∀ c, Continuous fun z => expInProof_2 M τ z c) (hsupp : ∀ c, ∃ z, expInProof_2 M τ z c ≠ 0)
    {z₀ : Fin g → ℂ} {hMap_304 : E →ₐ[AlgebraicClosureCarrier] ℂ} (h₀ : ExpCondition_5 τ x z₀ hMap_304)
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev → ∀ evalEqZero_5, ExpCondition_5 τ x z evalEqZero_5 → evalEqZero_5 = ev)
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev → ∀ w, ExpCondition_5 τ x w ev ↔ BijectiveCondition τ M (z - w))
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[AlgebraicClosureCarrier] ℂ), ExpCondition_5 τ x z ev →
      ExpCondition_5 τ x (z + mapsToIdentity τ q) (ev.comp (t q : E →ₐ[AlgebraicClosureCarrier] E)))
    (hshift : MatrixSiegelCondition_74) : ∃ Θ : AddSubgroupAddGtFaithfulRelIndexData E (GenElimCondition g M), MatrixValueZModIntCastData τ x Θ := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hNeInProof := valueNeZero_151 t hM hx hθ hdenseImpl hcont hsupp ht h₀
  have hfix := zModIffConjIdentity t hM hτ hx hθ ht hper hshift h₀ hNeInProof
  have hMulEqOne_2 : (M : ℤ) ∣ ((M ^ 2 : ℕ) : ℤ) := ⟨M, by push_cast; ring⟩
  have hr : ∀ n : Fin g ⊕ Fin g → ℤ, matrixIdentity_3 hM x (fun j => (n j : ZMod (M ^ 2))) = x (haveINeZero_5 hM n) :=
    fun n => congrArg x (intCastZModEq hM fun j => hMulEqOne_2.trans (powDivisibility_43 hM n j))
  have hdivImpl : ∀ v : Fin g ⊕ Fin g → ℤ, (∀ e : Fin g ⊕ Fin g → ℤ,
      ∃ k : ℤ, conjIdentity (fun j => (v j : ℚ) / M) (fun j => (e j : ℚ)) = k) → ∀ j, (M : ℤ) ∣ v j := by
    intro v hvImpl j
    obtain ⟨k, hk⟩ := kIdentity_24 _ hvImpl j
    rw [div_eq_iff hM'] at hk
    exact ⟨k, by rw [mul_comm]; exact_mod_cast hk⟩
  have hrep : ∀ a ∈ addSubgroupInProof_3 g M, ∀ j, (M : ℤ) ∣ hshiftInProof a j := fun a ha =>
    (zModIff_17 hM _).1 (by rw [submoduleIdentity_20 hM a]; exact ha)
  refine ⟨⟨zMod_50 t, addSubgroupInProof_3 g M, matrixIdentity_3 hM x, zModIdentity_316 t hM ht hper huniq h₀, ?_, fun m => hNeInProof _, ?_, ?_, ?_,
    ?_⟩, ⟨fun n z ev h => addGtZMod_2 t hM ht hper n h, ?_, ?_⟩⟩
  ·
    intro a ha
    have h1 := ht (fun j => (hshiftInProof a j : ℚ) / M) z₀ hMap_304 h₀
    have e : hMap_304.comp (t (fun j => (hshiftInProof a j : ℚ) / M) : E →ₐ[AlgebraicClosureCarrier] E) = hMap_304 := by
      ext y
      exact congrArg hMap_304 (ha y)
    rw [e] at h1
    obtain ⟨k, hk⟩ := (hper z₀ hMap_304 h₀ _).1 h1
    rw [sub_add_cancel_left, ← unfoldMulVecNegEq] at hk
    funext j
    have h2 := congrFun (hinj hk) j
    simp only [Pi.neg_apply] at h2
    have h3 : (hshiftInProof a j : ℚ) = -((M : ℚ) * M) * k j := by
      have h4 := congrArg (· * (M : ℚ)) h2
      simp only [neg_mul, div_mul_cancel₀ _ hM'] at h4
      linear_combination -h4
    have h5 : hshiftInProof a j = -((M : ℤ) * M) * k j := by exact_mod_cast h3
    show a j = 0
    rw [← zModIdentity_268 hM a j, h5, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨-k j, by push_cast; ring⟩
  ·
    intro m m'
    obtain ⟨q, ζ, hζ, hidImpl, -⟩ :=
      mulEqConjIdentity t hM hτ hx hθ ht hper hshift h₀ (hshiftInProof m) (hshiftInProof m')
    rw [submoduleIdentity_20 hM m'] at hidImpl
    have hValueNonneg_2 : ζ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hζ
      exact Complex.exp_ne_zero _ hζ.symm
    refine ⟨ζ⁻¹, ?_⟩
    show x (haveINeZero_5 hM (hshiftInProof (m + m'))) =
      ζ⁻¹ • (x (haveINeZero_5 hM (hshiftInProof m')) * zMod_50 t m' (x (haveINeZero_5 hM (hshiftInProof m))))
    rw [hidImpl, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hValueNonneg_2, map_one, one_mul]
    exact congrArg x (intCastZModEq hM fun j => hMulEqOne_2.trans (powDvdAdd_10 hM m m' j))
  ·
    intro l hl
    refine ⟨1, ?_⟩
    show algebraMap AlgebraicClosureCarrier E 1 = x (haveINeZero_5 hM (hshiftInProof l))
    rw [zeroApplyInjEqEq hM (hrep l hl), hx, map_one]
  ·
    intro l hl hshiftInProof_2
    have hl₁ : ∀ j, ∃ c, hshiftInProof l j = M * c := hrep l hl
    choose u hu using hl₁
    have hl' : (fun j => ((M * u j : ℤ) : ZMod (M ^ 2))) = l := by
      funext j
      rw [← hu j, zModIdentity_268 hM]
    have hu' : ∀ j, (M : ℤ) ∣ u j := hdivImpl u fun e => by
      have h1 := hshiftInProof_2 (fun j => (e j : ZMod (M ^ 2)))
      rw [hr e, ← hl'] at h1
      obtain ⟨k, hk⟩ := (hfix e u).1 h1
      rw [conjIdentityIdentity_25] at hk
      exact ⟨-k, by push_cast; linarith⟩
    rw [← hl']
    funext j
    obtain ⟨w, hw⟩ := hu' j
    show ((M * u j : ℤ) : ZMod (M ^ 2)) = 0
    rw [hw, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨w, by push_cast; ring⟩
  ·
    intro m hm
    rw [← submoduleIdentity_20 hM m]
    refine (zModIff_17 hM _).2 (hdivImpl _ fun e => (hfix (hshiftInProof m) e).1 ?_)
    have h1 := hm _ ((zModIff_17 hM (fun j => (M : ℤ) * e j)).2 fun j => dvd_mul_right _ _)
    exact h1
  ·
    intro z
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨fun j => M * m j, ?_, (zModIff_17 hM _).2 fun j => dvd_mul_right _ _⟩
      congr 1
      funext j
      push_cast
      field_simp
    · rintro ⟨n, rfl, hn⟩
      have hn₁ : ∀ j, ∃ c, n j = M * c := (zModIff_17 hM n).1 hn
      choose m hm using hn₁
      refine ⟨m, ?_⟩
      congr 1
      funext j
      rw [hm j]
      push_cast
      field_simp
  ·
    intro l n
    show zMod_50 t _ (matrixIdentity_3 hM x _) = matrixIdentity_3 hM x _ ↔ _
    rw [hr n, hfix n l, conjIdentityIdentity_20]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩

end Field

end ArithmeticAbelianHeightsCondition_44

open ArithmeticAbelianHeightsCondition_44 in
public theorem unfoldHdense : FilterConditionCondition_8 := by
  intro hEqInProof_38 leMaxRight hVMemL zeroRe hTS
  unfold ArithmeticAbelianHeightsCondition_44 ArithmeticAbelianHeightsCondition_143 MatrixEvenCondition_2
  intro inst g M hM τ hE hτ E _ _ x hx
  obtain ⟨hθ, -, -, hdenseImpl, hinj, hfunImpl⟩ := hEqInProof_38 g M hM τ hE hτ
  obtain ⟨-, hgen⟩ := leMaxRight g M hM τ hE hτ E x hx
  obtain ⟨z, ev, hvImpl, -⟩ := (dense_of_mem_residual (hgen Unit)).nonempty
  have hHshift_2 := hVMemL g M hM τ hE hτ E x hx
  choose t ht using zeroRe g M hM τ hE hτ E x hx
  exact existsHaveINeZero t hM hτ.1 hx.2.1 hθ hinj hdenseImpl (fun c => (hfunImpl c).1.continuous) (fun c => (hfunImpl c).2)
    (hvImpl ()) (fun z ev h => (hHshift_2 z ev h).1) (fun z ev h => (hHshift_2 z ev h).2.2.1) ht hTS

end Arithmetic.AbelianHeights.Dual
