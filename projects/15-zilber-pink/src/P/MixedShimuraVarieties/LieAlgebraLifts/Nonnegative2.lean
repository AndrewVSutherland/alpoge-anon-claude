import P.MixedShimuraVarieties.LieAlgebraLifts.HcardHp
import P.MixedShimuraVarieties.LieAlgebraLifts.InjConjI

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.subringConditionYPairCondition
open Matrix Complex SiegelModularVarieties Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {G : ℕ}
def i1Impl (G : ℕ) : Matrix (idealMvPowerSeries_2 G) (Fin G) ℂ := fromRows 1 0
def j2Impl (G : ℕ) : Matrix (Fin G) (idealMvPowerSeries_2 G) ℂ := fromCols 0 1
def nonnegativeInProof (Δ : Pt G) : matrixSymplecticGroup G ℂ := fromBlocks 0 Δ 0 0

theorem matrixEqOne_60 (T : Pt G) : i1Impl G * matrixInProof_36 T + matrixInProof_37 T * j2Impl G = 1 := by
  rw [i1Impl, j2Impl, matrixInProof_36, matrixInProof_37, fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add, ← fromBlocks_one]
  simp
theorem matrixEqZero_69 (T : Pt G) : matrixInProof_36 T * matrixInProof_37 T = 0 := by simp [matrixInProof_36, matrixInProof_37, fromCols_mul_fromRows]
theorem primrecSuccNonneg_9 (Δ : Pt G) : nonnegativeInProof Δ * nonnegativeInProof Δ = 0 := by simp [nonnegativeInProof, fromBlocks_multiply]
theorem nonnegativeIdentity (Δ : Pt G) : nonnegativeInProof (-Δ) = -nonnegativeInProof Δ := by simp [nonnegativeInProof, fromBlocks_neg]
theorem matrixIdentity_883 (T Δ : Pt G) : matrixInProof_36 (T + Δ) = matrixInProof_36 T * (1 - nonnegativeInProof Δ) := by
  rw [Matrix.mul_sub, Matrix.mul_one, matrixInProof_36, matrixInProof_36, nonnegativeInProof, fromCols_mul_fromBlocks]
  ext i (j | j) <;> simp
  ring
theorem matrixEqNonnegative (T Δ : Pt G) : matrixInProof_37 (T + Δ) = (1 + nonnegativeInProof Δ) * matrixInProof_37 T := by
  rw [Matrix.add_mul, Matrix.one_mul, matrixInProof_37, matrixInProof_37, nonnegativeInProof, fromBlocks_mul_fromRows]
  ext (i | i) j <;> simp

def pairIdentity (T : Pt G) : matrixSymplecticGroup G ℂ →ₗ[ℂ] Pt G where
  toFun A := matrixInProof_36 T * A * matrixInProof_37 T
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp
def pairEqBase (T : Pt G) : matrixSymplecticGroup G ℂ →ₗ[ℂ] Matrix (Fin G) (idealMvPowerSeries_2 G) ℂ × Matrix (idealMvPowerSeries_2 G) (Fin G) ℂ where
  toFun A := (matrixInProof_36 T * A, A * matrixInProof_37 T)
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' t A := by simp

theorem finrankIdentity_142 (U : Submodule ℂ (matrixSymplecticGroup G ℂ)) (T : Pt G) : bMemV U T = finrank ℂ (U.map (pairIdentity T)) :=
  congrArg (fun V : Submodule ℂ _ => finrank ℂ V) (Submodule.span_eq (U.map (pairIdentity T)))
theorem finrankIdentity_88 (U : Submodule ℂ (matrixSymplecticGroup G ℂ)) (T : Pt G) : rNeDistBound U T = finrank ℂ (U.map (pairEqBase T)) :=
  congrArg (fun V : Submodule ℂ _ => finrank ℂ V) (Submodule.span_eq (U.map (pairEqBase T)))
theorem minpolyIdentityIdentity (𝔩 : Lie G) (T : Pt G) : OptimalSubvarieties.minpolyIdentity 𝔩 T = bMemV (OptimalSubvarieties.integralBound 𝔩) T := by
  rw [finrankIdentity_142, OptimalSubvarieties.integralBound, Submodule.map_span, Set.image_image]
  rfl

theorem finrankIdentity_93 {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (U : Submodule ℂ V) : finrank ℂ (U.map f) + finrank ℂ ↥(U ⊓ LinearMap.ker f) = finrank ℂ U := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f ∘ₗ U.subtype), LinearMap.range_comp, Submodule.range_subtype,
    LinearMap.ker_comp, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

theorem linearMapIdentity_30 (T : Pt G) (J : matrixSymplecticGroup G ℂ) (h1 : J * matrixInProof_37 T = I • matrixInProof_37 T) (h2 : matrixInProof_36 T * J = -I • matrixInProof_36 T) (h3 : J * J = -1) :
    LinearMap.ker (pairIdentity T) = LinearMap.ker (ad J * ad J - (2 * I) • ad J) ∧
    LinearMap.ker (pairEqBase T) = LinearMap.ker (ad J - (2 * I) • 1) := by
  have i0 : (2 * I : ℂ) ≠ 0 := by simp
  have hL : ∀ {n : Type} (Z : Matrix (idealMvPowerSeries_2 G) n ℂ), matrixInProof_36 T * Z = 0 ↔ J * Z - I • Z = 0 := fun Z => by
    refine ⟨fun h => ?_, fun h => equivEqZero i0 ?_⟩
    · have : Z = matrixInProof_37 T * (j2Impl G * Z) := by
        conv_lhs => rw [← Matrix.one_mul Z, ← matrixEqOne_60 T, Matrix.add_mul, Matrix.mul_assoc, h, Matrix.mul_zero,
          zero_add, Matrix.mul_assoc]
      rw [this, ← Matrix.mul_assoc J, h1, Matrix.smul_mul, sub_self]
    · have := congrArg (matrixInProof_36 T * ·) h
      simp only [Matrix.mul_sub, ← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_zero] at this
      linear_combination (norm := module) -this
  have hR : ∀ Z : matrixSymplecticGroup G ℂ, Z * matrixInProof_37 T = 0 ↔ Z * J + I • Z = 0 := fun Z => by
    refine ⟨fun h => ?_, fun h => equivEqZero i0 ?_⟩
    · have : Z = Z * i1Impl G * matrixInProof_36 T := by
        conv_lhs => rw [← Matrix.mul_one Z, ← matrixEqOne_60 T, Matrix.mul_add, ← Matrix.mul_assoc Z (matrixInProof_37 T), h,
          Matrix.zero_mul, add_zero, ← Matrix.mul_assoc]
      rw [this, Matrix.mul_assoc _ _ J, h2, Matrix.mul_smul, neg_smul, neg_add_cancel]
    · have := congrArg (· * matrixInProof_37 T) h
      simp only [Matrix.add_mul, Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_mul] at this
      linear_combination (norm := module) this
  have l1 : ∀ A, J * (J * A) = -A := fun A => by rw [← mul_assoc, h3, neg_one_mul]
  have l2Impl : ∀ A, A * J * J = -A := fun A => by rw [mul_assoc, h3, mul_neg_one]
  refine ⟨Submodule.ext fun A => ?_, Submodule.ext fun A => ?_⟩
  · show matrixInProof_36 T * A * matrixInProof_37 T = 0 ↔ ad J (ad J A) - (2 * I) • ad J A = 0
    rw [Matrix.mul_assoc, hL, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← Matrix.sub_mul, hR]
    have : ad J (ad J A) - (2 * I) • ad J A = (-2 : ℂ) • ((J * A - I • A) * J + I • (J * A - I • A)) := by
      simp only [cardIdentityIdentity_4, mul_sub, sub_mul, l1, l2Impl, smul_mul_assoc, mul_assoc J A J]
      linear_combination (norm := module) -((2 * I_mul_I) • A)
    rw [this, smul_eq_zero, or_iff_right (by norm_num)]
  · show (matrixInProof_36 T * A, A * matrixInProof_37 T) = 0 ↔ J * A - A * J - (2 * I) • A = 0
    rw [Prod.mk_eq_zero, hL, hR]
    refine ⟨fun h => by linear_combination (norm := module) h.1 - h.2, fun h => ?_⟩
    have a := congrArg (J * ·) h
    have b := congrArg (· * J) h
    simp only [mul_sub, sub_mul, l1, l2Impl, smul_mul_assoc, mul_smul_comm, mul_zero, zero_mul, mul_assoc J A J] at a b
    have c : J * A + A * J = 0 := equivEqZero i0 (by linear_combination (norm := module) -a - b)
    exact ⟨equivEqZero two_ne_zero (by linear_combination (norm := module) c + h),
      equivEqZero two_ne_zero (by linear_combination (norm := module) c - h)⟩

theorem shift (U : Submodule ℂ (matrixSymplecticGroup G ℂ)) (hb : ∀ A ∈ U, ∀ B ∈ U, ad A B ∈ U) (T Δ : Pt G) (h : nonnegativeInProof Δ ∈ U) :
    bMemV U (T + Δ) ≤ bMemV U T ∧ rNeDistBound U (T + Δ) ≤ rNeDistBound U T := by
  have e := primrecSuccNonneg_9 Δ
  have st : ∀ A ∈ U, (1 - nonnegativeInProof Δ) * A * (1 + nonnegativeInProof Δ) ∈ U := fun A a => by
    convert add_mem (sub_mem a (hb _ h _ a)) (U.smul_mem (2 : ℂ)⁻¹ (hb _ h _ (hb _ h _ a))) using 1
    have : ad (nonnegativeInProof Δ) (ad (nonnegativeInProof Δ) A) = (2 : ℂ) • -(nonnegativeInProof Δ * A * nonnegativeInProof Δ) := by
      rw [two_smul]
      simp only [cardIdentityIdentity_4]
      linear_combination (norm := noncomm_ring) e * A + A * e
    rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, cardIdentityIdentity_4]
    noncomm_ring
  have e1 : (1 + nonnegativeInProof Δ) * (1 - nonnegativeInProof Δ) = 1 := by linear_combination (norm := noncomm_ring) -e
  simp only [finrankIdentity_142, finrankIdentity_88]
  constructor
  · refine Submodule.finrank_mono ?_
    rintro _ ⟨A, a, rfl⟩
    refine ⟨_, st A a, ?_⟩
    show matrixInProof_36 T * ((1 - nonnegativeInProof Δ) * A * (1 + nonnegativeInProof Δ)) * matrixInProof_37 T = matrixInProof_36 (T + Δ) * A * matrixInProof_37 (T + Δ)
    simp only [matrixIdentity_883, matrixEqNonnegative, Matrix.mul_assoc]
  · let Ψ : Matrix (Fin G) (idealMvPowerSeries_2 G) ℂ × Matrix (idealMvPowerSeries_2 G) (Fin G) ℂ →ₗ[ℂ]
        Matrix (Fin G) (idealMvPowerSeries_2 G) ℂ × Matrix (idealMvPowerSeries_2 G) (Fin G) ℂ :=
      { toFun := fun p => (p.1 * (1 - nonnegativeInProof Δ), (1 + nonnegativeInProof Δ) * p.2)
        map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul p.1,
          Matrix.mul_add _ p.2, Prod.mk_add_mk]
        map_smul' := fun t p => by simp }
    refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le Ψ _)
    rintro _ ⟨A, a, rfl⟩
    refine ⟨_, ⟨_, st A a, rfl⟩, Prod.ext ?_ ?_⟩
    · show matrixInProof_36 T * ((1 - nonnegativeInProof Δ) * A * (1 + nonnegativeInProof Δ)) * (1 - nonnegativeInProof Δ) = matrixInProof_36 (T + Δ) * A
      simp only [matrixIdentity_883, Matrix.mul_assoc, e1, Matrix.mul_one]
    · show (1 + nonnegativeInProof Δ) * ((1 - nonnegativeInProof Δ) * A * (1 + nonnegativeInProof Δ) * matrixInProof_37 T) = A * matrixInProof_37 (T + Δ)
      simp only [matrixEqNonnegative, ← Matrix.mul_assoc, e1, Matrix.one_mul]

theorem toCIdentity (A B : matrixSymplecticGroup G ℚ) : OptimalSubvarieties.toC (A * B) = OptimalSubvarieties.toC A * OptimalSubvarieties.toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem toCIdentity_3 (A B : matrixSymplecticGroup G ℚ) : OptimalSubvarieties.toC (A - B) = OptimalSubvarieties.toC A - OptimalSubvarieties.toC B := by ext; simp [OptimalSubvarieties.toC]

theorem valueEqZero_49 (𝔩 : Lie G) : ∀ A ∈ OptimalSubvarieties.integralBound 𝔩, ∀ B ∈ OptimalSubvarieties.integralBound 𝔩, ad A B ∈ OptimalSubvarieties.integralBound 𝔩 := by
  have k : ∀ A : matrixSymplecticGroup G ℂ, (∀ B ∈ 𝔩, ad A (OptimalSubvarieties.toC B) ∈ OptimalSubvarieties.integralBound 𝔩) → ∀ B ∈ OptimalSubvarieties.integralBound 𝔩, ad A B ∈ OptimalSubvarieties.integralBound 𝔩 := fun A h =>
    show OptimalSubvarieties.integralBound 𝔩 ≤ (OptimalSubvarieties.integralBound 𝔩).comap (ad A) from Submodule.span_le.2 (by rintro _ ⟨B, b, rfl⟩; exact h B b)
  refine fun A a => k A fun B b => ?_
  have := neg_mem (k (OptimalSubvarieties.toC B) (fun C c => Submodule.subset_span ⟨_, 𝔩.lie_mem b c, by
    rw [Ring.lie_def, toCIdentity_3, toCIdentity, toCIdentity, cardIdentityIdentity_4]⟩) A a)
  rwa [cardIdentityIdentity_4, neg_sub] at this

theorem integralBoundLeGrpOver (𝔩 : Lie G) : OptimalSubvarieties.integralBound 𝔩 ≤ grpOver (OptimalSubvarieties.integralBound 𝔩) := Submodule.span_le.2 (by
  rintro _ ⟨B, b, rfl⟩
  refine Submodule.subset_span ⟨B, b, ?_⟩
  ext
  simp [cjImpl, OptimalSubvarieties.toC])

theorem castInProof_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin G) R).map f = J (Fin G) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem mapMatrixIdentity_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : matrixSymplecticGroup G R} (h : SubringIsHomogeneousOneData a) : SubringIsHomogeneousOneData (a.map f) := by
  have := congrArg (fun A : matrixSymplecticGroup G R => A.map f) h
  simpa only [SubringIsHomogeneousOneData, Matrix.map_add _ (map_add f), Matrix.map_mul, castInProof_5, transpose_map,
    Matrix.map_zero _ (map_zero f)] using this

def submoduleInProof_339 (G : ℕ) : Submodule ℂ (matrixSymplecticGroup G ℂ) where
  carrier := {a | SubringIsHomogeneousOneData a}
  add_mem' a b := by
    simp only [Set.mem_setOf_eq, SubringIsHomogeneousOneData, transpose_add] at a b ⊢
    linear_combination (norm := noncomm_ring) a + b
  zero_mem' := by simp [SubringIsHomogeneousOneData]
  smul_mem' t A a := by
    simp only [Set.mem_setOf_eq, SubringIsHomogeneousOneData, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add] at a ⊢
    rw [a, smul_zero]
end

variable {g r : ℕ}

theorem aEqB_43 {R : Type} {A B : matrixSymplecticGroup (g + r) R} (h : ∀ x y, A (e3Impl g r x) (e3Impl g r y) = B (e3Impl g r x) (e3Impl g r y)) :
    A = B := by
  ext i j
  obtain ⟨i, rfl⟩ := (e3Impl g r).surjective i
  obtain ⟨j, rfl⟩ := (e3Impl g r).surjective j
  exact h i j

theorem fromBlocksIdentity_17 {R : Type} [Field R] (c : R) (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (S : OptimalSubvarieties.subalgebraInProof_3 r R) (x y) :
    analyticAtIdentity c a v S (e3Impl g r x) (e3Impl g r y) = fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0)
      (fromBlocks (-c • 1) S 0 (c • 1)) x y := by
  simp only [analyticAtIdentity, detEqFromCols, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]

theorem mulIdentitySurjectiveEq {R S : Type} [Field R] [Field S] (f : R →+* S) (c : R) (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) (s : OptimalSubvarieties.subalgebraInProof_3 r R) :
    (analyticAtIdentity c a v s).map f = analyticAtIdentity (f c) (a.map f) (v.map f) (s.map f) := by
  refine aEqB_43 fun x y => ?_
  rw [Matrix.map_apply, fromBlocksIdentity_17, fromBlocksIdentity_17, ← castInProof_5 f, ← transpose_map, ← Matrix.map_mul]
  generalize vᵀ * J (Fin g) R = w
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite f]

def subringSubalgebra_2 (g r : ℕ) (R : Type) [Field R] : (R × matrixSymplecticGroup g R × subringInProof_9 g r R × OptimalSubvarieties.subalgebraInProof_3 r R) →ₗ[R] matrixSymplecticGroup (g + r) R where
  toFun p := analyticAtIdentity p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' p q := aEqB_43 fun x y => by
    simp only [Matrix.add_apply, fromBlocksIdentity_17]
    rcases x with x | x | x <;> rcases y with y | y | y <;> simp [Matrix.add_mul, add_mul, add_comm]
  map_smul' t p := aEqB_43 fun x y => by
    simp only [Matrix.smul_apply, fromBlocksIdentity_17]
    rcases x with x | x | x <;> rcases y with y | y | y <;> simp [mul_assoc]

def subringSubalgebra (g r : ℕ) (R : Type) [Field R] : subringInProof_9 g r R →ₗ[R] subringInProof_9 g r R →ₗ[R] OptimalSubvarieties.subalgebraInProof_3 r R := LinearMap.mk₂ R bkImpl
  (fun p p' q => by simp only [bkImpl, transpose_add, Matrix.mul_add, Matrix.add_mul]; abel)
  (fun t p q => by simp [bkImpl, smul_sub])
  (fun p q q' => by simp only [bkImpl, transpose_add, Matrix.mul_add, Matrix.add_mul]; abel)
  (fun t p q => by simp [bkImpl, smul_sub])

theorem isSymmInProof_4 (m1 : SubringSubalgebraCondition) {A : matrixSymplecticGroup (g + r) ℚ} (h : LowLieCondition A) : ∃ c a v S, SubringIsHomogeneousOneData a ∧ A = analyticAtIdentity c a v S := by
  obtain ⟨h1, c, h2⟩ := h
  obtain ⟨a, v, S, k1Impl, -, k2Impl⟩ := ((m1 g r).2.1 ℚ A (-c)).1 ⟨h1, by simpa using h2⟩
  exact ⟨_, a, v, S, k1Impl, k2Impl⟩

def basicInProof (m1 : SubringSubalgebraCondition) (𝔥 : Lie (g + r)) (hp : ∀ A ∈ 𝔥, LowLieCondition A) : RealDepData (idealMvPowerSeries_2 (g + r)) (idealMvPowerSeries_2 g) (Fin r) where
  el := subringSubalgebra_2 g r ℂ
  bkImpl := subringSubalgebra g r ℂ
  sp := submoduleInProof_339 g
  h := OptimalSubvarieties.integralBound 𝔥
  alt p := sub_self _
  inj c a b S h := (((m1 g r).1 ℂ c 0 0 a 0 b 0 S 0).2.1.1 (h.trans (map_zero (subringSubalgebra_2 g r ℂ)).symm)).2
  colIdentity c a b S c' a' b' S' h h' := ((m1 g r).1 ℂ c c' 0 a a' b b' S S').2.2.2.2 h h'
  conj c a b S := mulIdentitySurjectiveEq (starRingEnd ℂ) c a b S
  hMem_18 a h a' h' := by
    have k : SubringIsHomogeneousOneData a := h
    have k' : SubringIsHomogeneousOneData a' := h'
    show SubringIsHomogeneousOneData (a * a' - a' * a)
    simp only [SubringIsHomogeneousOneData, transpose_sub, transpose_mul] at k k' ⊢
    linear_combination (norm := noncomm_ring) a'ᵀ * k - aᵀ * k' - k' * a + k * a'
  par A h := by
    have : OptimalSubvarieties.integralBound 𝔥 ≤ ((submoduleInProof_339 g).comap (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)).map (subringSubalgebra_2 g r ℂ) :=
      Submodule.span_le.2 (by
        rintro _ ⟨B, b, rfl⟩
        obtain ⟨c, a, v, S, k, rfl⟩ := isSymmInProof_4 m1 (hp B b)
        exact ⟨(_, _, _, _), mapMatrixIdentity_5 (Rat.castHom ℂ) k, (mulIdentitySurjectiveEq (Rat.castHom ℂ) c a v S).symm⟩)
    obtain ⟨p, k, rfl⟩ := this h
    exact ⟨_, _, _, _, k, rfl⟩
  hb := valueEqZero_49 𝔥
  hc := integralBoundLeGrpOver 𝔥

theorem matrixIdentity_25 {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) : matrixInProof_12 (A * B) = matrixInProof_12 A * matrixInProof_12 B :=
  Matrix.map_mul (f := ofRealHom)

theorem matrixIdentity_332 (modelInProof : DetMatrixCondition) {T : Pt (g + r)} (h : T ∈ detEqUniv g r) :
    grImpl T * matrixInProof_37 T = I • matrixInProof_37 T ∧ matrixInProof_36 T * grImpl T = -I • matrixInProof_36 T ∧ grImpl T * grImpl T = -1 := by
  obtain ⟨d, k, -⟩ := modelInProof g r T h
  have u := mul_nonsing_inv _ d.isUnit
  have u' := nonsing_inv_mul _ d.isUnit
  refine ⟨((k _).2 rfl).1, ?_, ?_⟩
  · have z : ∀ Z : Pt (g + r), fromCols (0 : Pt (g + r)) Z * (fromBlocks (I • 1) 0 0 (-I • 1) : matrixSymplecticGroup (g + r) ℂ) =
        -I • fromCols (0 : Pt (g + r)) Z := fun Z => by
      rw [fromCols_mul_fromBlocks]
      ext i (j | j) <;> simp
    have : matrixInProof_36 T * vEqZero T * (fromBlocks (I • 1) 0 0 (-I • 1) : matrixSymplecticGroup (g + r) ℂ) = -I • (matrixInProof_36 T * vEqZero T) := by
      rw [vEqZero, mul_fromCols, matrixEqZero_69]
      exact z _
    rw [grImpl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.smul_mul, Matrix.mul_assoc, u, Matrix.mul_one]
  · have : (fromBlocks (I • 1) 0 0 (-I • 1) : matrixSymplecticGroup (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
      rw [← fromBlocks_one, fromBlocks_neg]
      simp [fromBlocks_multiply, smul_smul]
    rw [grImpl]
    generalize (fromBlocks (I • 1) 0 0 (-I • 1) : matrixSymplecticGroup (g + r) ℂ) = D at this
    linear_combination (norm := noncomm_ring) (vEqZero T * D) * u' * (D * (vEqZero T)⁻¹) + vEqZero T * this * (vEqZero T)⁻¹ - u

theorem existsFiniteDimensionalFinrank (l1 : coefficientNormImpl) (m1 : SubringSubalgebraCondition) (modelInProof : DetMatrixCondition) (𝔥 : Lie (g + r)) (hp : ∀ A ∈ 𝔥, LowLieCondition A) {T : Pt (g + r)}
    (h : T ∈ detEqUniv g r) : ∃ x y, (basicInProof m1 𝔥 hp).SubfieldIntermediateFieldCondition (grImpl T) (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))) x y := by
  obtain ⟨k1Impl, k2Impl, -⟩ := (l1 g).1 (rankLeMinpoly T) h.2
  have sq : matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) * matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) = -1 := by
    rw [← matrixIdentity_25, k1Impl]
    ext i j
    simp [matrixInProof_12, one_apply, apply_ite]
  refine ⟨_, _, (modelInProof g r T h).2.2.1, (matrixIdentity_332 modelInProof h).2.2, sq, by ext; simp [cjImpl, matrixInProof_12], mapMatrixIdentity_5 ofRealHom k2Impl, ?_⟩
  rw [matrixIdentity_25, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, sq, Matrix.neg_mul, Matrix.one_mul]
  linear_combination (norm := module) I_mul_I • matrixInProof_12 (morGt T)

def toFunCoeffMembership (g r : ℕ) (R : Type) [Field R] : matrixSymplecticGroup (g + r) R →ₗ[R] matrixSymplecticGroup g R where
  toFun := coeffMembership
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem integralBoundIff_9 (l1 : coefficientNormImpl) (expLeNorm : SubmoduleFinrankCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (m1 : SubringSubalgebraCondition) (modelInProof : DetMatrixCondition) (modelInProof_5 : LieSubmoduleSubmoduleCondition_4) (𝔥 : Lie (g + r)) (T₀ : Pt (g + r))
    (h₀ : OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T₀) (T : Pt (g + r)) (hT : T ∈ detEqUniv g r) :
    OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T ↔ bMemV (OptimalSubvarieties.integralBound 𝔥) T ≤ bMemV (OptimalSubvarieties.integralBound 𝔥) T₀ ∧ rNeDistBound (OptimalSubvarieties.integralBound 𝔥) T ≤ rNeDistBound (OptimalSubvarieties.integralBound 𝔥) T₀ := by
  obtain ⟨a1, hp, a3⟩ := h₀
  obtain ⟨x₀, y₀, P₀⟩ := existsFiniteDimensionalFinrank l1 m1 modelInProof 𝔥 hp a1
  obtain ⟨x, y, P⟩ := existsFiniteDimensionalFinrank l1 m1 modelInProof 𝔥 hp hT
  have finrankIdentity_2 : ∀ T ∈ detEqUniv g r, bMemV (OptimalSubvarieties.integralBound 𝔥) T + finrank ℂ ((basicInProof m1 𝔥 hp).submoduleMatrix_5 (grImpl T)) = finrank ℂ (OptimalSubvarieties.integralBound 𝔥) ∧
      rNeDistBound (OptimalSubvarieties.integralBound 𝔥) T + finrank ℂ ((basicInProof m1 𝔥 hp).submoduleMatrix_9 (grImpl T)) = finrank ℂ (OptimalSubvarieties.integralBound 𝔥) := fun T h => by
    obtain ⟨b1Impl, b2Impl, b3Impl⟩ := matrixIdentity_332 modelInProof h
    obtain ⟨c1, c2⟩ := linearMapIdentity_30 T _ b1Impl b2Impl b3Impl
    rw [finrankIdentity_142, finrankIdentity_88, RealDepData.submoduleMatrix_5, RealDepData.submoduleMatrix_9, ← c1, ← c2]
    exact ⟨finrankIdentity_93 _ _, finrankIdentity_93 _ _⟩
  obtain ⟨r1, r2⟩ := finrankIdentity_2 T hT
  obtain ⟨addBound, zMod_4⟩ := finrankIdentity_2 T₀ a1
  refine ⟨fun h => ?_, fun h => ⟨hT, hp, ?_⟩⟩
  · have e := ((modelInProof_5 g r 𝔥 T₀ ⟨a1, hp, fun A a => valueEqZero_49 𝔥 _ a3 _ (Submodule.subset_span ⟨A, a, rfl⟩)⟩).2.1 T
      ⟨hT, sub_mem h.2.2 a3⟩).2.2
    rw [minpolyIdentityIdentity, minpolyIdentityIdentity] at e
    have := (P₀.aevalIdentity_5 P h.2.2).1
    omega
  have hf := (P.aevalIdentity_5 P₀ a3).2 (by omega)
  have valuationLtOne_3 : ∀ (R : Type) [Field R] (c : R) (a : matrixSymplecticGroup g R) (v : subringInProof_9 g r R) S, coeffMembership (analyticAtIdentity c a v S) = a :=
    fun R _ c a v S => ((m1 g r).1 R c 0 0 a 0 v 0 S 0).2.2.1
  let 𝔨 : Lie g :=
    { 𝔥.toSubmodule.map (toFunCoeffMembership g r ℚ) with
      lie_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        refine ⟨_, 𝔥.lie_mem a b, ?_⟩
        obtain ⟨c, a', v, S, k, rfl⟩ := isSymmInProof_4 m1 (hp A a)
        obtain ⟨c', b', v', S', k', rfl⟩ := isSymmInProof_4 m1 (hp B b)
        show coeffMembership (_ * _ - _ * _) = coeffMembership _ * coeffMembership _ - coeffMembership _ * coeffMembership _
        rw [((m1 g r).1 ℚ c c' 0 a' b' v v' S S').2.2.2.2 k k', valuationLtOne_3, valuationLtOne_3, valuationLtOne_3] }
  have matrixInProof_23 : SiegelModularVarieties.integralBound 𝔨 = (OptimalSubvarieties.integralBound 𝔥).map (toFunCoeffMembership g r ℂ) := by
    rw [OptimalSubvarieties.integralBound, Submodule.map_span, Set.image_image]
    show Submodule.span ℂ (_ '' (toFunCoeffMembership g r ℚ '' _)) = _
    rw [Set.image_image]
    rfl
  have rk : ∀ Y, Y ∈ submoduleInProof_2 𝔨 ↔ matrixInProof_12 Y ∈ (OptimalSubvarieties.integralBound 𝔥).map (toFunCoeffMembership g r ℂ) := fun Y => by
    have := ((expLeNorm g).2.2 𝔨).1 Y 0
    rw [show SiegelModularVarieties.toC (0 : matrixSymplecticGroup g ℝ) = 0 by ext; simp [SiegelModularVarieties.toC], smul_zero, add_zero, matrixInProof_23] at this
    exact ⟨fun k => this.2 ⟨k, zero_mem _⟩, fun k => (this.1 k).1⟩
  have flipCondition : MatrixMatrixCondition 𝔨 := by
    rintro _ ⟨A, a, rfl⟩
    obtain ⟨c, a', v, S, k, rfl⟩ := isSymmInProof_4 m1 (hp A a)
    show SubringIsHomogeneousOneData (coeffMembership (analyticAtIdentity c a' v S))
    rw [valuationLtOne_3]
    exact k
  have matrixInProof_158 : SiegelModularVarieties.IntegralIdentityLogCondition 𝔨 (rankLeMinpoly T₀) := ⟨a1.2, flipCondition, (rk _).2 ⟨_, a3, by rw [P₀.eq]; exact valuationLtOne_3 ℂ _ _ _ _⟩⟩
  obtain ⟨-, -, n1, n2Impl, -⟩ := (dimInProof_5 g _).2.1 𝔨 matrixInProof_158
  have hColIdentityIdentity := (n2Impl _).1 ((n1 (rankLeMinpoly T)).2 ⟨hT.2, flipCondition, fun A a => by
    obtain ⟨B, b, e⟩ := (rk (toR A)).1 (Submodule.subset_span ⟨A, a, rfl⟩)
    obtain ⟨c, a', v, S, -, rfl⟩ := (basicInProof m1 𝔥 hp).par B b
    obtain ⟨v', S', k⟩ := P.norm hf b
    have e' : a' = matrixInProof_12 (toR A) := (valuationLtOne_3 ℂ c a' v S).symm.trans e
    refine (rk _).2 ⟨_, k, (valuationLtOne_3 ℂ _ _ _ _).trans ?_⟩
    rw [e', cardIdentityIdentity_4, ← matrixIdentity_25, ← matrixIdentity_25]
    ext
    simp [matrixInProof_12]⟩)
  obtain ⟨B, b, e⟩ := (rk _).1 hColIdentityIdentity.2.2
  obtain ⟨c, a', v, S, -, rfl⟩ := (basicInProof m1 𝔥 hp).par B b
  have e' : a' = matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) := (valuationLtOne_3 ℂ c a' v S).symm.trans e
  have w := add_mem b ((basicInProof m1 𝔥 hp).h.smul_mem ((1 + c * I) / 2) (sub_mem a3 ((basicInProof m1 𝔥 hp).hc _ a3)))
  rw [P₀.eq, RealDepData.conj, P₀.re, ← map_sub, ← map_smul, ← map_add, e'] at w
  refine P.zModIff hf (b := v + ((1 + c * I) / 2) • (x₀ - cjImpl x₀)) (S := S + ((1 + c * I) / 2) • (y₀ - cjImpl y₀)) ?_
  refine Eq.mp (congrArg (fun p => (basicInProof m1 𝔥 hp).el p ∈ (basicInProof m1 𝔥 hp).h) ?_) w
  refine Prod.ext ?_ (Prod.ext (by simp) rfl)
  simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, conj_I, smul_eq_mul]
  linear_combination c * I_mul_I

end OptimalSubvarieties.subringConditionYPairCondition
