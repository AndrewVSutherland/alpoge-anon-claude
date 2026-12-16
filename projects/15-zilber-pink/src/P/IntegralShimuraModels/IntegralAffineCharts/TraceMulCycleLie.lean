import P.IntegralShimuraModels.IntegralLieConnections.RelativeInequalityAt
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections.P
open Matrix Finset PureShimura.L
open matrixInProof_3 (DepTauCardDepData)
variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] {N N' n : ℕ} {c : Fin N → FlipCondition N B} {L : LieLattice N}

theorem sumMemSubmodule {S ι : Type} [CommRing S] [Algebra S B] (s : Finset ι) (D : ι → Derivation S B B) (x : B) :
    (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x := map_sum (AddMonoidHom.mk' (fun D : Derivation S B B => D x) fun _ _ => rfl) D s
def linearCombinationContinuous (c : Fin N → FlipCondition N B) : MatrixMvPolynomialCondition N B →ₗ[B] FlipCondition N B := Fintype.linearCombination B c
theorem continuousIdentity_4 (c : Fin N → FlipCondition N B) (x : MatrixMvPolynomialCondition N B) : continuousInProof_2 c x = linearCombinationContinuous c x := rfl
theorem continuousIdentity_3 (c : Fin N → FlipCondition N B) (j : Fin N) : continuousInProof_2 c (Pi.single j 1) = c j := by simp [continuousInProof_2, Pi.single_apply]
theorem continuousIdentity (β : B →+* R) (c : Fin N → FlipCondition N B) (x : MatrixMvPolynomialCondition N B) : (continuousInProof_2 c x).map β = continuousInProof_2 (fun i => (c i).map β) (β ∘ x) := by
  ext p q; simp [continuousInProof_2, Matrix.sum_apply]
theorem algebraMapIdentity_2 (β : B →+* R) (x : MatrixMvPolynomialCondition N B) : (ad L B x).map β = ad L R (β ∘ x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem mapMatrixIdentity {ι κ : Type} [Fintype κ] (β : B →+* R) (g : Matrix ι κ B) (x : κ → B) : β ∘ (g *ᵥ x) = g.map β *ᵥ (β ∘ x) :=
  funext fun i => β.map_mulVec g x i
theorem Lie.map (h : Lie c) (β : B →+* R) : Lie fun i => (c i).map β :=
  ⟨fun i j k => (congrArg β (h.1 i j k)).trans (map_neg β _), fun i j => by
    have := congrArg β.mapMatrix (h.2 i j)
    rw [map_sub, map_mul, map_mul] at this
    exact this.trans (continuousIdentity β c fun k => c i k j)⟩
theorem continuousIdentity_14 (h : Lie c) (x y : MatrixMvPolynomialCondition N B) : continuousInProof_2 c (continuousInProof_2 c x *ᵥ y) = continuousInProof_2 c x * continuousInProof_2 c y - continuousInProof_2 c y * continuousInProof_2 c x := by
  have e : ∀ i j, linearCombinationContinuous c (c i *ᵥ Pi.single j 1) = c i * c j - c j * c i := fun i j => by
    rw [h.2, mulVec_single_one]; rfl
  conv_lhs => rw [continuousIdentity_4, continuousInProof_2, pi_eq_sum_univ' y]
  simp only [continuousInProof_2, sum_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, map_sum, map_smul, e, smul_sub, sum_sub_distrib,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sum, smul_smul]
  congr 1
  all_goals first | rfl | exact sum_comm.trans (by simp only [mul_comm])
theorem matrixCast_5 {c' : Fin N' → FlipCondition N' B} {g : Matrix (Fin N') (Fin N) B} (h : ∀ j, g * c j = continuousInProof_2 c' (g *ᵥ Pi.single j 1) * g)
    (x : MatrixMvPolynomialCondition N B) : g * continuousInProof_2 c x = continuousInProof_2 c' (g *ᵥ x) * g := by
  conv_rhs => rw [continuousIdentity_4, pi_eq_sum_univ' x]
  simp only [continuousInProof_2, mulVec_sum, mulVec_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact sum_congr rfl fun j _ => congrArg _ (h j)
theorem continuousIdentity_2 {c' : Fin N' → FlipCondition N' B} {g : Matrix (Fin N') (Fin N) B} (h : ∀ x, g * continuousInProof_2 c x = continuousInProof_2 c' (g *ᵥ x) * g) (β : B →+* R) :
    ∀ x, g.map β * continuousInProof_2 (fun i => (c i).map β) x = continuousInProof_2 (fun i => (c' i).map β) (g.map β *ᵥ x) * g.map β := matrixCast_5 fun j => by
  have := congrArg (·.map β) (h (Pi.single j 1))
  simp only [Matrix.map_mul, continuousIdentity_3, continuousIdentity, mulVec_single_one] at this ⊢
  exact this

section
variable (u : IsUnit (isKillingDistinct L B).det)
include u
theorem sEqT_8 {S T : FlipCondition N B} (h : ∀ z x, z ⬝ᵥ isKillingDistinct L B *ᵥ S *ᵥ x = z ⬝ᵥ isKillingDistinct L B *ᵥ T *ᵥ x) : S = T :=
  ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (mvPolynomialIdentity_4 fun z x => by rw [← mulVec_mulVec, ← mulVec_mulVec, h])
theorem injectiveInProof_32 {x y : MatrixMvPolynomialCondition N B} (e : ad L B x = ad L B y) : x = y :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u) (funext fun i => by
    have := traceIdentity (L := L) (Pi.single i 1) x
    rwa [e, ← traceIdentity, single_one_dotProduct, single_one_dotProduct] at this)
theorem valuationBound_6 {δ : FlipCondition N B} (d : ∀ x, ad L B (δ *ᵥ x) = δ * ad L B x - ad L B x * δ) : ∃ y, δ = ad L B y := by
  let φ : MatrixMvPolynomialCondition N B →ₗ[B] B := traceLinearMap _ B B ∘ₗ LinearMap.mulRight B δ ∘ₗ matrixInProof_14 L B
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ isKillingDistinct L B *ᵥ y = (ad L B x * δ).trace := ⟨(isKillingDistinct L B)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  refine ⟨y, sEqT_8 u fun a b => ?_⟩
  have := e (ad L B b *ᵥ a)
  rw [traceIdentity, mulIdentity_3] at this
  rw [traceIdentity, traceIdentity, d, mulIdentity_3]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L B a) _ (ad L B b)] at this ⊢
  exact this.symm
end

theorem matrixMembershipIdentity (s : DepTauCardDepData) (β : B →+* R) : (matrixMembership s B).map β = matrixMembership s R := by
  rw [matrixMembership, diagonal_map (map_zero β)]; simp [matrixMembership]
theorem matrixMembershipIdentity_5 (s : DepTauCardDepData) : matrixMembership s B ^ 3 = matrixMembership s B := by
  rw [matrixMembership, diagonal_pow]
  refine congrArg _ (funext fun a => ?_)
  rw [Pi.pow_apply]
  generalize s.w a = w
  fin_cases w <;> norm_num
theorem matrixMembershipIdentity_3 (s : DepTauCardDepData) (x : MatrixMvPolynomialCondition s.N B) : ad s.L B (matrixMembership s B *ᵥ x) = matrixMembership s B * ad s.L B x - ad s.L B x * matrixMembership s B := by
  ext p q
  simp only [matrixMembership, ad, mulVec_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
    map_apply, smul_eq_mul, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases z : s.L.c a p q = 0
  · simp [z]
  · have := congrArg (Nat.cast : ℕ → B) (s.grImpl a q p z)
    push_cast at this
    linear_combination (-(x a * (s.L.c a p q : B))) * this

section
variable {I : Ideal B} (hI : I * I = ⊥)
local notation "q" => RingHom.mapMatrix (Ideal.Quotient.mk I)
theorem matrixEqZero_15 {S : FlipCondition N B} : q S = 0 ↔ ∀ i j, S i j ∈ I := by
  simp only [← Matrix.ext_iff, RingHom.mapMatrix_apply, map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
include hI
theorem mulEqY_2 {a b : B} (h : a ∈ I) (h' : b ∈ I) : a * b = 0 := hI.le (Ideal.mul_mem_mul h h')
theorem atTopElim {S T : FlipCondition N B} (h : q S = 0) (h' : q T = 0) : S * T = 0 :=
  Matrix.ext fun i j => mul_apply.trans (sum_eq_zero fun k _ => mulEqY_2 hI (matrixEqZero_15.1 h i k) (matrixEqZero_15.1 h' k j))
theorem isUnitIdeal_2 {g : FlipCondition N B} (h : IsUnit (q g)) : IsUnit g := by
  obtain ⟨b, e⟩ := ((isUnit_iff_isUnit_det _).1 h).exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← RingHom.map_det, ← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at e
  exact (isUnit_iff_isUnit_det _).2 (.of_mul_eq_one (b * (2 - g.det * b)) (by linear_combination -mulEqY_2 hI e e))

theorem addIdentity_1032 (u : IsUnit (isKillingDistinct L B).det) (ρ : MatrixMvPolynomialCondition N B →ₗ[B] FlipCondition N B) (h : ∀ x y, ρ (ρ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (e : ∀ x, q (ρ x) = q (ad L B x)) {η : FlipCondition N B} (a : ∀ x, ad L B (η *ᵥ x) = η * ad L B x - ad L B x * η)
    (b : ∀ x, ρ (η *ᵥ x) = η * ρ x - ρ x * η) :
    ∃ ψ, q ψ = 0 ∧ ψ * η = η * ψ ∧ ∀ x, (1 + ψ) * ρ x = ad L B ((1 + ψ) *ᵥ x) * (1 + ψ) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, ρ = matrixInProof_14 L B + φ := ⟨ρ - matrixInProof_14 L B, (add_sub_cancel _ _).symm⟩
  simp only [LinearMap.add_apply, ← matrixIdentity_13] at h e b ⊢
  replace e : ∀ x, q (φ x) = 0 := fun x => add_eq_left.1 ((map_add _ _ _).symm.trans (e x))
  obtain ⟨T, hT⟩ := toBilin'.surjective (((LinearMap.mul B (FlipCondition N B)).compl₁₂ (matrixInProof_14 L B) φ).compr₂ (traceLinearMap _ B B))
  have k : ∀ z x, z ⬝ᵥ isKillingDistinct L B *ᵥ ((isKillingDistinct L B)⁻¹ * T) *ᵥ x = (ad L B z * φ x).trace := fun z x => by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u, ← toBilin'_apply', hT]; rfl
  have t : q T = 0 := matrixEqZero_15.2 fun i j => by
    rw [← toBilin'_single T i j, hT]
    exact I.sum_mem (t := univ) fun p _ => matrixEqZero_15.1 (show q (ad L B (Pi.single i 1) * φ (Pi.single j 1)) = 0 by
      rw [map_mul, e, mul_zero]) p p
  have z : q ((isKillingDistinct L B)⁻¹ * T) = 0 := by rw [map_mul, t, mul_zero]
  generalize (isKillingDistinct L B)⁻¹ * T = ψ at k z
  have v : ∀ S, q S = 0 → ∀ y, φ (S *ᵥ y) = 0 ∧ q (ad L B (S *ᵥ y)) = 0 := fun S p y => by
    have m : ∀ i, (S *ᵥ y) i ∈ I := fun i => I.sum_mem (t := univ) fun j _ => I.mul_mem_right _ (matrixEqZero_15.1 p i j)
    refine ⟨?_, matrixEqZero_15.2 fun i j => ?_⟩
    · rw [pi_eq_sum_univ' (S *ᵥ y), map_sum]
      exact sum_eq_zero fun i _ => (map_smul _ _ _).trans (Matrix.ext fun _ _ => mulEqY_2 hI (m i) (matrixEqZero_15.1 (e _) _ _))
    · rw [ad, Matrix.sum_apply]
      exact I.sum_mem fun l _ => I.mul_mem_right _ (m l)
  refine ⟨ψ, z, sEqT_8 u fun z x => ?_, fun x => ?_⟩
  · have p : φ (η *ᵥ x) = η * φ x - φ x * η := by linear_combination (norm := noncomm_ring) b x - a x
    have r := k (η *ᵥ z) x
    rw [traceIdentity, a] at r
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, p, traceIdentity, a]
    simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L B z) _ η] at r ⊢
    linear_combination r
  · have p : φ x + ψ * ad L B x = ad L B (ψ *ᵥ x) + ad L B x * ψ := sEqT_8 u fun z y => by
      have r : ad L B (φ x *ᵥ y) + φ (ad L B x *ᵥ y) = ad L B x * φ y - φ y * ad L B x + (φ x * ad L B y - ad L B y * φ x) := by
        have := h x y
        rw [add_mulVec, addIdentity_2, map_add, (v _ (e x) y).1, mulIdentity_3] at this
        linear_combination (norm := noncomm_ring) this + atTopElim hI (e x) (e y) - atTopElim hI (e y) (e x)
      have r1 := k (ad L B z *ᵥ x) y
      have r2 := k (ad L B y *ᵥ z) x
      rw [traceIdentity, mulIdentity_3] at r1 r2
      rw [add_mulVec, add_mulVec, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, k,
        traceIdentity, ← trace_add, ← mul_add, r, traceIdentity, traceIdentity, mulIdentity_3, mulIdentity_3]
      simp only [mul_sub, mul_add, sub_mul, trace_sub, trace_add, ← mul_assoc, trace_mul_cycle (ad L B z) _ (ad L B x),
        trace_mul_cycle (ad L B z) _ (ad L B y)] at r1 r2 ⊢
      linear_combination -r1 - r2
    rw [add_mulVec, one_mulVec, addIdentity_2]
    linear_combination (norm := noncomm_ring) p + atTopElim hI z (e x) - atTopElim hI (v _ z x).2 z
end

theorem existsLeftInvLie : IdealQuotientCondition_2 := fun s A B _ _ P φ ok un I g hI ⟨g1, g2, continuousLinearMapInProof⟩ => by
  obtain ⟨b, hb⟩ := un.1.exists_left_inv
  have lie := Lie.map ok.lie φ
  have c3Impl : P.ad φ (φ ∘ P.h) ^ 3 = P.ad φ (φ ∘ P.h) := by
    have := congrArg φ.mapMatrix ok.grImpl.1
    rwa [map_pow, RingHom.mapMatrix_apply, continuousIdentity] at this
  have mp : ∀ x, (Ideal.Quotient.mk I).mapMatrix (P.ad φ x) = P.ad ((Ideal.Quotient.mk I).comp φ) (Ideal.Quotient.mk I ∘ x) :=
    fun x => continuousIdentity _ _ x
  have e3Impl := matrixMembershipIdentity_5 (B := B) s
  have k3 : (Ideal.Quotient.mk I).mapMatrix (g * P.ad φ (φ ∘ P.h) - matrixMembership s B * g) = 0 := by
    rw [map_sub, map_mul, map_mul, mp, sub_eq_zero]
    exact continuousLinearMapInProof.trans (congrArg (· * _) (matrixMembershipIdentity s _).symm)
  have detIsHomogeneous := continuousIdentity_14 lie (φ ∘ P.h)
  change ∀ y, P.ad φ (P.ad φ _ *ᵥ y) = P.ad φ _ * P.ad φ y - P.ad φ y * P.ad φ _ at detIsHomogeneous
  unfold matrixSubmoduleZMod
  generalize P.ad φ (φ ∘ P.h) = θ at c3Impl k3 detIsHomogeneous
  have de := matrixMembershipIdentity_3 (B := B) s
  generalize matrixMembership s B = η at e3Impl k3 de
  obtain ⟨g₀, a1, a2⟩ : ∃ g₀, g₀ * θ = η * g₀ ∧ (Ideal.Quotient.mk I).mapMatrix g₀ = (Ideal.Quotient.mk I).mapMatrix g := by
    refine ⟨(1 - η ^ 2) * g * (1 - θ ^ 2) + b • (η ^ 2 * g * θ ^ 2 + η * g * θ), ?_, ?_⟩
    · rw [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg₂ (· + b • ·) (by linear_combination (norm := noncomm_ring) e3Impl * g * (1 - θ ^ 2) - (1 - η ^ 2) * g * c3Impl)
        (by linear_combination (norm := noncomm_ring) η ^ 2 * g * c3Impl - e3Impl * g * θ ^ 2)
    · obtain ⟨W, hW⟩ : ∃ W, W = g * θ - η * g := ⟨_, rfl⟩
      have e1 : η ^ 2 * g * θ ^ 2 + η * g * θ = η ^ 2 * g + η ^ 2 * g + (η ^ 2 * (η * W + W * θ) + η * W) := by
        rw [hW]; linear_combination (norm := noncomm_ring) η * e3Impl * g
      have e2 : (1 - η ^ 2) * g * (1 - θ ^ 2) + η ^ 2 * g = g - (1 - η ^ 2) * (η * W + W * θ) := by
        rw [hW]; linear_combination (norm := noncomm_ring) η * e3Impl * g
      rw [← hW] at k3
      rw [e1, smul_add, ← two_smul B (η ^ 2 * g), smul_smul, hb, one_smul, ← add_assoc, e2, Algebra.smul_def]
      simp only [map_add, map_sub, map_mul, k3, mul_zero, zero_mul, add_zero, sub_zero]
  obtain ⟨G, rfl⟩ := isUnitIdeal_2 hI ((congrArg IsUnit a2).mpr g1)
  have a3 : θ * G⁻¹.1 = G⁻¹.1 * η := by rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, ← a1, Units.inv_mul_cancel_left]
  obtain ⟨ψ, p1, p2, p3Impl⟩ := addIdentity_1032 hI un.2 (LinearMap.mulLeft B G.1 ∘ₗ LinearMap.mulRight B G⁻¹.1 ∘ₗ linearCombinationContinuous _ ∘ₗ G⁻¹.1.mulVecLin)
    (fun x y => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mulVecLin_apply, ← continuousIdentity_4]
      rw [mulVec_mulVec, Units.inv_mul_cancel_left, ← mulVec_mulVec, continuousIdentity_14 lie]
      simp only [mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]) (fun x => by
      have := g2 (Ideal.Quotient.mk I ∘ (G⁻¹.1 *ᵥ x))
      rw [← mp, ← RingHom.mapMatrix_apply, ← a2, RingHom.mapMatrix_apply _ G.1, ← mapMatrixIdentity, mulVec_mulVec, Units.mul_inv,
        one_mulVec, ← algebraMapIdentity_2] at this
      refine ((map_mul _ _ _).trans (congrArg _ (map_mul _ _ _))).trans ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) this).trans ?_))
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul, Units.mul_inv_cancel_right]) de fun x => by
      change G.1 * (P.ad φ (G⁻¹.1 *ᵥ η *ᵥ x) * _) = η * (G.1 * (P.ad φ _ * _)) - G.1 * (P.ad φ _ * _) * η
      rw [mulVec_mulVec, ← a3, ← mulVec_mulVec, detIsHomogeneous, ← mul_assoc η, ← a1]
      simp only [mul_sub, sub_mul, mul_assoc, a3]
      rfl
  refine ⟨(1 + ψ) * G.1, ⟨(isUnitIdeal_2 hI (by rw [map_add, p1, add_zero, map_one]; exact isUnit_one)).mul G.isUnit, fun x => ?_,
    by rw [mul_assoc, a1, ← mul_assoc, add_mul, p2, ← mul_assoc, mul_add, one_mul, mul_one]⟩,
    matrixEqZero_15.1 (by rw [map_sub, map_mul, map_add, p1, add_zero, map_one, one_mul, a2, sub_self])⟩
  have := p3Impl (G.1 *ᵥ x)
  change _ * (G.1 * (P.ad φ (G⁻¹.1 *ᵥ G.1 *ᵥ x) * _)) = _ at this
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_mulVec] at this
  rw [← mul_assoc (ad _ _ _), ← this]
  simp only [mul_assoc, Units.inv_mul, mul_one]

end PureShimura.IntegralLieConnections.P
