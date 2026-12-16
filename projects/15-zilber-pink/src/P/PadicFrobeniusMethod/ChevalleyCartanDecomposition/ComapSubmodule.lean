import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Trans
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToSubringSubtype
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open IsLocalRing
variable {ρ : Fin l → ℤ} {Λ : LtImpl l} {S : Set (Fin l → ℤ)} {g g' t u : FlipCondition n R} {y h d : MatrixMvPolynomialCondition n R}

theorem lamEqResidue {B L K : Type} [CommRing B] [Field L] [Field K] (ψ : B →+* L) (s : Function.Surjective ψ) (β : B →+* K)
    (i : Function.Injective β) : ∃ (O : ValuationSubring K) (β' : B →+* O) (lam : L →+* ResidueField O),
      (∀ b, (β' b : K) = β b) ∧ ∀ b, lam (ψ b) = residue O (β' b) := by
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring ((RingHom.ker ψ).map β.rangeRestrict) fun e => by
    obtain ⟨b, b1Impl, b2Impl⟩ := (Ideal.mem_map_iff_of_surjective _ β.rangeRestrict_surjective).1 ((Ideal.eq_top_iff_one _).1 e)
    obtain rfl := i ((congrArg Subtype.val b2Impl).trans (map_one β).symm)
    exact one_ne_zero ((map_one ψ).symm.trans b1Impl)
  exact ⟨O, β.codRestrict O fun b => h1 ⟨b, rfl⟩, ψ.liftOfSurjective s ⟨(residue O).comp (β.codRestrict O fun b => h1 ⟨b, rfl⟩), fun b e =>
    (residue_eq_zero_iff _).2 (O.coe_mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_map_of_mem _ e, rfl⟩))⟩, fun _ => rfl,
    fun b => ψ.liftOfRightInverse_comp_apply _ _ _ b⟩
theorem subringEqMul_6 {K : Type} [Field K] {O : ValuationSubring K} (δ : StdIsUnitSepKaData H O) {g : FlipCondition n K} (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ 1, ∃ t ∈ T H ⊤, ∃ k ∈ G H Λ (⊤ : Subring O), O.subtype.mapMatrix k = t * u * g := by
  obtain ⟨u, a, t, b, _, c, rfl⟩ := Decompositions.StdIsUnitSepKaData.matrixEqSubmodule (O := O) δ (Decompositions.baseElim δ.hasFDerivAtIdentity) hg
  obtain ⟨k, k1Impl, rfl⟩ := Decompositions.gEqSubtype (A := O.toSubring) δ.two c
  obtain ⟨u', u1, -, primrecGtUnpair⟩ := (δ.map O.subtype).invInv a
  obtain ⟨t', t1, -, t2⟩ := mulEqOne_12 b
  exact ⟨u', u1, t', t1, k, k1Impl, by rw [← mul_assoc, Decompositions.mulEqOne_6 t2 primrecGtUnpair, one_mul]; rfl⟩
theorem gMembership_40 (hg : g ∈ G H Λ ⊤) : ∃ s : Finset R, ∀ A : Subring R, ↑s ⊆ (A : Set R) → g ∈ G H Λ A := by
  classical
  exact Decompositions.submonoidOneIdentity (P := fun g => ∃ s : Finset R, ∀ A : Subring R, ↑s ⊆ (A : Set R) → g ∈ G H Λ A)
    (fun u _ => ⟨Finset.univ.image (fun k => (u k).1) ∪ Finset.univ.image fun k => (u k)⁻¹.1, fun A e =>
      gMembership (Decompositions.coeffIff.2 ⟨u, fun k => ⟨e (by simp), e (by simp)⟩, rfl⟩)⟩) (fun i a b c _ => ⟨{c}, fun A e => leSupRightMvPolynomialMem a b (e (by simp))⟩)
    (fun a b ⟨s, c⟩ ⟨t, d⟩ => ⟨s ∪ t, fun A e => mul_mem (c A fun _ f => e (by simp [f])) (d A fun _ f => e (by simp [f]))⟩) hg
theorem valuationIdentity_4 (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Nontrivial B] [Algebra k B] [Algebra.FiniteType k B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal B
  let _ := Ideal.Quotient.field Q
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k Q)⟩
theorem spec {k κ : Type} [Field k] [IsAlgClosed k] [Field κ] (lam : k →+* κ) (h2 : IsUnit (2 : k)) {g : FlipCondition n κ} (hg : g ∈ G H Λ ⊤) (z : κ) :
    ∃ (A : Subring κ) (c : k →+* A) (χ : A →+* k), A.subtype.comp c = lam ∧ χ.comp c = .id k ∧ z ∈ A ∧
      ∃ g₀ ∈ G H Λ (⊤ : Subring A), g = A.subtype.mapMatrix g₀ := by
  classical
  obtain ⟨s, hs⟩ := gMembership_40 hg
  let _ := lam.toAlgebra
  let B := Algebra.adjoin k (↑(insert z s) : Set κ)
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset _)
  obtain ⟨χ⟩ := valuationIdentity_4 k B
  exact ⟨B.toSubring, algebraMap k B, χ.toRingHom, rfl, RingHom.ext χ.commutes, Algebra.subset_adjoin (by simp),
    Decompositions.gEqSubtype (map_ofNat (algebraMap k B) 2 ▸ h2.map (algebraMap k B) : IsUnit (2 : B)) (hs _ fun _ a => Algebra.subset_adjoin (by simp [a]))⟩
open PowerSeries in
theorem existsValuationSubringSubring (k : Type) [Field k] : ∃ (F : Type) (_ : Field F) (ι : k⟦X⟧ →+* F) (O : ValuationSubring F) (B : Subring k⟦X⟧) (j : B →+* O)
    (c : k →+* B) (s : B), O.subtype.comp j = ι.comp B.subtype ∧ B.subtype.comp c = C ∧ s.1 = X ∧ residue O (j s) = 1 ∧
      ∀ r : B, IsUnit (constantCoeff r.1) → IsUnit (residue O (j r)) → IsUnit r := by
  have i := IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)
  obtain ⟨O, β, lam, h1, h2⟩ := lamEqResidue (Polynomial.evalRingHom (1 : k)) (fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩)
    ((algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).comp Polynomial.coeToPowerSeries.ringHom) (i.comp (Polynomial.coe_injective k))
  have m : ∀ p : Polynomial k, (p : k⟦X⟧) ∈ O.toSubring.comap (algebraMap _ _) := fun p => (h1 p ▸ (β p).2 : _ ∈ O)
  refine ⟨_, _, algebraMap _ _, O, O.toSubring.comap (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)), ((algebraMap k⟦X⟧ _).comp (Subring.subtype _)).codRestrict O
    fun r => Subring.mem_comap.1 r.2,
    (C : k →+* k⟦X⟧).codRestrict _ fun a => Polynomial.coe_C a ▸ m _, ⟨_, m Polynomial.X⟩, rfl, rfl, Polynomial.coe_X,
    (congrArg _ (Subtype.ext (h1 _).symm)).trans ((h2 _).symm.trans (by simp)), fun r a b => ?_⟩
  obtain ⟨p, hp⟩ := (isUnit_iff_constantCoeff.2 a).exists_right_inv
  obtain ⟨q, hq⟩ := (isUnit_of_map_unit _ _ b).exists_left_inv
  have : (q : FractionRing k⟦X⟧) = algebraMap _ _ p :=
    left_inv_eq_right_inv (a := algebraMap k⟦X⟧ _ r.1) (congrArg Subtype.val hq) (by rw [← map_mul, hp, map_one])
  exact IsUnit.of_mul_eq_one ⟨p, Subring.mem_comap.2 (this ▸ q.2)⟩ (Subtype.ext hp)
theorem mapMatrixIdentity_18 {B k₀ k₁ : Type} [CommRing B] [CommRing k₀] [CommRing k₁] (c : R →+* B) (e₀ : B →+* k₀) (e₁ : B →+* k₁) {s : B}
    (h0 : e₀ s = 0) (h1 : e₁ s = 1) (hu : ∀ r, IsUnit (e₀ r) → IsUnit (e₁ r) → IsUnit r) (h2 : IsUnit (2 : R)) (hg : g ∈ G H Λ ⊤) :
    ∃ p ∈ G H Λ (⊤ : Subring B), e₀.mapMatrix p = 1 ∧ e₁.mapMatrix p = (e₁.comp c).mapMatrix g := by
  have t2 : IsUnit (2 : B) := map_ofNat c 2 ▸ h2.map c
  let M : Submonoid (FlipCondition n R) := ⟨⟨{g | ∃ p ∈ G H Λ (⊤ : Subring B), e₀.mapMatrix p = 1 ∧ e₁.mapMatrix p = (e₁.comp c).mapMatrix g},
    fun ⟨_, a, b, d⟩ ⟨_, a', b', d'⟩ => ⟨_, mul_mem a a', by rw [map_mul, b, b', one_mul], by rw [map_mul, map_mul, d, d']⟩⟩,
    1, one_mem _, map_one _, by rw [map_one, map_one]⟩
  refine (sup_le (maxBound fun ν u _ _ => ?_) (monotoneLe fun i a b z _ => ⟨_, leSupRightMvPolynomialMem a b (a := s * c z) trivial, ?_, ?_⟩) : _ ≤ M) hg
  · obtain ⟨v, hvImpl⟩ := hu (1 + s * (c u - 1)) (by simp [h0]) (by simpa [h1] using (u.isUnit.map c).map e₁)
    exact ⟨_, gMembership (submonoidSubsetClosureMem ν (u := v) trivial trivial), by rw [mapMatrixEqUnits, ← singleIdentity_10 (H := H) ν]; exact congrArg _ (Units.ext (by simp [hvImpl, h0])),
      by rw [mapMatrixEqUnits, mapMatrixEqUnits]; exact congrArg _ (Units.ext (by simp [hvImpl, h1]))⟩
  · rw [mapMatrixIdentity_3 _ t2, map_mul, h0, zero_mul, oneIdentity_9]
  · rw [mapMatrixIdentity_3 _ t2, mapMatrixIdentity_3 _ h2, map_mul, h1, one_mul]; rfl
section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem mapMatrixIdentity_7 (g : FlipCondition n R) (y : MatrixMvPolynomialCondition n R) : φ.mapMatrix g *ᵥ (φ ∘ y) = φ ∘ (g *ᵥ y) := funext fun i => (φ.map_mulVec g y i).symm
theorem submoduleMembership_39 (a : y ∈ submoduleInProof_108 H R S) : φ ∘ y ∈ submoduleInProof_108 H R' S := fun i b => by simp [a i b]
theorem yMemSubmodule_9 (i : Function.Injective φ) (a : φ ∘ y ∈ submoduleInProof_108 H R' S) : y ∈ submoduleInProof_108 H R S := fun j b => i ((a j b).trans (map_zero φ).symm)
theorem algebraMapIdentity_2 (y : MatrixMvPolynomialCondition n R) : φ.mapMatrix (ad H.L R y) = ad H.L R' (φ ∘ y) := by ext; simp [ad, Matrix.sum_apply]
theorem mapMatrixMemSubmodule (a : g ∈ submoduleInProof_7 H R S) : φ.mapMatrix g ∈ submoduleInProof_7 H R' S := fun i j b => by simp [a i j b]
theorem gMemSubmodule_6 (i : Function.Injective φ) (a : φ.mapMatrix g ∈ submoduleInProof_7 H R' S) : g ∈ submoduleInProof_7 H R S :=
  fun p q b => i ((a p q b).trans (map_zero φ).symm)
variable (H) in
def SubmoduleMapMatrixCondition (k g : FlipCondition n R) : Prop := ∃ k', k * k' = 1 ∧ k * g * k' ∈ submoduleInProof_7 H R (addSubgroupLam (l := l) 1)
theorem SubmoduleMapMatrixCondition.map (a : SubmoduleMapMatrixCondition H t g) : SubmoduleMapMatrixCondition H (φ.mapMatrix t) (φ.mapMatrix g) :=
  let ⟨k, b, c⟩ := a; ⟨φ.mapMatrix k, by rw [← map_mul, b, map_one], by rw [← map_mul, ← map_mul]; exact mapMatrixMemSubmodule φ c⟩
theorem SubmoduleMapMatrixCondition.comapSubmodule (i : Function.Injective φ) (e : t * u = 1) (a : SubmoduleMapMatrixCondition H (φ.mapMatrix t) (φ.mapMatrix g)) : SubmoduleMapMatrixCondition H t g :=
  let ⟨k, b, c⟩ := a
  ⟨u, e, gMemSubmodule_6 φ i (by rwa [map_mul, map_mul, right_inv_eq_right_inv (by rw [← map_mul, e, map_one] : _ * φ.mapMatrix u = 1) b])⟩
end
theorem StdIsUnitSepData.topSubmodule [IsLocalRing R] (γ : StdIsUnitSepData H R) (δ : StdIsUnitSepKaData H R) (hg : g ∈ G H Λ ⊤) (e : g ∈ submoduleInProof_7 H R (addSubgroupLam (l := l) 1)) : ∃ t ∈ T H ⊤, ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ 1, g = t * u := by
  obtain ⟨u, a, v, b, m, c, rfl⟩ := γ.xMemIntegralBound δ hg (isUnitLead_2 (γ.mulEqOne hg).choose_spec.2.1 (Or.inr (gMembership_3 e).2))
  replace c := Decompositions.gMembership_11 (Decompositions.baseElim γ.hasFDerivAtIdentity) c
  obtain ⟨v', v1, v2, -⟩ := γ.invInv b
  obtain ⟨m', m1, prodEqMul, -⟩ := mulEqOne_12 c
  have := mulMemSubmodule e (mulMemSubmodule (γ.uMemSubmodule v1) (submoduleBound_15 (addSubgroupLam (l := l) 1) m1).2 fun _ a _ b => add_mem a b) fun _ a _ b => add_mem a b
  rw [mul_assoc u, mul_assoc u, Decompositions.mulEqOne_6 prodEqMul v2, mul_one] at this
  exact ⟨m, c, v, b, by rw [γ.matrixEqOne_30 a (by rwa [neg_neg]), one_mul]⟩
theorem TwoFamGenSymData.addIdentity_421 (γ : TwoFamGenSymData H R) (hd : ad H.L R h = diagonal d) (h0 : h ∈ submoduleInProof_108 H R {0}) (hy : y - h ∈ submoduleInProof_108 H R (mvPolynomialInProof_3 Λ ρ 0)) :
    ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, ∃ z ∈ submoduleInProof_108 H R (mvPolynomialInProof_3 Λ ρ 0), (∀ a, IsUnit (d a) → z a = 0) ∧ u *ᵥ y = h + z := by
  have : ∀ k, ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, ∃ z ∈ submoduleInProof_108 H R (mvPolynomialInProof_3 Λ ρ 0), (∀ a, IsUnit (d a) → z a = 0) ∧ u *ᵥ y - (h + z) ∈ submoduleInProof_108 H R (mvPolynomialInProof_3 Λ ρ k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, 0, zero_mem _, fun _ _ => rfl, by rwa [one_mulVec, add_zero]⟩
    | succ k ih =>
      obtain ⟨u, u1, z, z1Impl, z2Impl, primrecGtUnpair⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w, u *ᵥ y = h + z + w := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hw, add_sub_cancel_left] at primrecGtUnpair
      have finsuppStrictBound : w ∈ submoduleInProof_108 H R (mvPolynomialInProof_3 Λ ρ 0) := fun a b => primrecGtUnpair a fun c => b ⟨c.1, (Int.natCast_nonneg k).trans_lt c.2⟩
      have e0 : (fun a => Ring.inverse (d a) * w a) ∈ submoduleInProof_108 H R (mvPolynomialInProof_3 Λ ρ k) := fun a b => mul_eq_zero_of_right _ (primrecGtUnpair a b)
      obtain ⟨t, t1, t2⟩ := γ.subMemSubmodule_4 e0
      refine ⟨_, mul_mem t1 u1, z + (w - diagonal d *ᵥ fun a => Ring.inverse (d a) * w a), fun a b => by simp [mulVec_diagonal, z1Impl a b, finsuppStrictBound a b],
        fun a b => by simp [mulVec_diagonal, z2Impl a b, Ring.mul_inverse_cancel_left _ _ b], ?_⟩
      convert add_mem (submoduleMembership_10 t2 h0 (by rintro v a _ rfl; rwa [add_zero])) (submoduleMembership_10 (add_mem (subringInProof_39 t2 k.le_succ) (submoduleMembership_7 e0)) (add_mem z1Impl finsuppStrictBound) fun v a z b =>
        (⟨add_mem a.1 b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩ : _ ∈ mvPolynomialInProof_3 Λ ρ (k + 1))) using 1
      rw [← mulVec_mulVec, hw, sub_add_cancel, sub_mulVec _ (ad _ _ _), mulVecDotProductEq, hd]
      simp only [sub_mulVec, one_mulVec, mulVec_add]; abel
  obtain ⟨k, hk⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ ρ).toNat
  obtain ⟨u, a, z, b, c, e⟩ := this k
  exact ⟨u, a, z, b, c, sub_eq_zero.1 (funext fun b => e b fun c => by have := c.2; have := hk b; omega)⟩
theorem TwoFamGenSymData.mvPolynomialEqMul_14 {k : Type} [Field k] (γ : TwoFamGenSymData H k) {t u : FlipCondition n k} (ht : t ∈ T H ⊤) (hu : u ∈ mvPolynomialInProof_6 H Λ ⊤ ρ) :
    ∃ v ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, ∃ u' ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, v * (t * u) = t * u' * v ∧ t * u' = u' * t := by
  obtain ⟨t', t1, t2, t3Impl⟩ := mulEqOne_12 ht
  obtain ⟨z, -, rfl⟩ := Decompositions.coeffIff.1 t1
  let Λ' : LtImpl l := Λ ⊓ (AddMonoidHom.mk' (fun v => Additive.ofMul (Decompositions.subMemSubmodule z v)) fun a b => congrArg _ (Decompositions.addEqMul_4 z a b)).ker
  have cm : ∀ e ∈ mvPolynomialInProof_6 H Λ' ⊤ ρ, t * e = e * t := fun e a => by
    have : Decompositions.logBound_4 H z * e = e * Decompositions.logBound_4 H z := Matrix.ext fun p q => by
      rw [Decompositions.logBound_4, diagonal_mul, mul_diagonal, mul_comm]
      exact (em (H.wt p - H.wt q ∈ Λ')).elim (fun c => by rw [← sub_add_cancel (H.wt p) (H.wt q), Decompositions.addEqMul_4, show Decompositions.subMemSubmodule z _ = 1 from c.2, one_mul])
        fun c => by rw [(γ.submoduleBound_2 (gMembership_2 a)).2 p q c, zero_mul, zero_mul]
    rw [← mul_one (t * e), ← t3Impl, mul_assoc, ← mul_assoc e, ← this, ← mul_assoc, ← mul_assoc, t2, one_mul]
  have le : mvPolynomialInProof_6 H Λ' (⊤ : Subring k) ρ ≤ mvPolynomialInProof_6 H Λ ⊤ ρ := gMembership_5 fun _ _ a => ⟨a.1.1, a.2⟩
  have : ∀ j, ∃ v ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, ∃ u₁ ∈ mvPolynomialInProof_6 H Λ ⊤ ρ, ∃ u₀ ∈ mvPolynomialInProof_6 H Λ' ⊤ ρ, v * (t * u) = t * u₁ * v ∧ u₁ - u₀ ∈ submoduleInProof_7 H k (mvPolynomialInProof_3 Λ ρ j) := fun j => by
    induction j with
    | zero => exact ⟨1, one_mem _, u, hu, 1, one_mem _, by simp, (γ.lamIff.1 hu).2⟩
    | succ j ih =>
      obtain ⟨v, v1, p, p1, q, q1Impl, e, f⟩ := ih
      have L : ∀ {a b y}, b ∈ mvPolynomialInProof_6 H Λ ⊤ ρ → y ∈ submoduleInProof_108 H k (mvPolynomialInProof_3 Λ ρ j) → a - 1 - ad H.L k y ∈ submoduleInProof_7 H k (mvPolynomialInProof_3 Λ ρ (j + 1)) →
          a * b - b - ad H.L k y ∈ submoduleInProof_7 H k (mvPolynomialInProof_3 Λ ρ (j + 1)) ∧ b * a - b - ad H.L k y ∈ submoduleInProof_7 H k (mvPolynomialInProof_3 Λ ρ (j + 1)) := fun {a b y} h1 h2 h3 => by
        have h4 := add_mem (subringInProof_39 h3 j.le_succ) (submoduleMembership_7 h2)
        exact ⟨by convert add_mem h3 (subringInProof_39 (mulLeMax_3 (Decompositions.addMemMvPolynomialMem Λ) h4 (γ.lamIff.1 h1).2) (by omega)) using 1; noncomm_ring,
          by convert add_mem h3 (subringInProof_39 (mulLeMax_3 (Decompositions.addMemMvPolynomialMem Λ) (γ.lamIff.1 h1).2 h4) (by omega)) using 1; noncomm_ring⟩
      obtain ⟨q', q2Impl, q3Impl, q4Impl⟩ := γ.invInv (le q1Impl)
      obtain ⟨y, y1Impl, y2⟩ := submoduleMembership_46 γ (M := q' * p - 1) (by rw [add_sub_cancel]; exact (γ.lamIff.1 (mul_mem q2Impl p1)).1) (by
        convert add_mem f (subringInProof_39 (mulLeMax_3 (Decompositions.addMemMvPolynomialMem Λ) (γ.lamIff.1 q2Impl).2 f) (by omega)) using 1
        rw [sub_mul, one_mul, add_sub_cancel, mul_sub, q4Impl])
      replace y1Impl : y ∈ submoduleInProof_108 H k (mvPolynomialInProof_3 Λ ρ j) := fun _ => γ.valueEqZero_7 y1Impl
      obtain ⟨y₀, a1, a2, a3⟩ := vMemSubmodule_4 (H := H) Λ' y
      obtain ⟨r, r1, r2⟩ := γ.subMemSubmodule_4 (Λ := Λ') (ν := ρ) (k := j) (y := y₀) fun a b =>
        (em (H.wt a ∈ Λ')).elim (fun c => a3 _ y1Impl a fun s => b ⟨c, s.2⟩) (a1 a)
      have hOneBound_26 : (fun a => ((Decompositions.subMemSubmodule z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) ∈ submoduleInProof_108 H k (mvPolynomialInProof_3 Λ ρ j) := fun a b =>
        mul_eq_zero_of_right _ (sub_mem (a3 _ y1Impl) y1Impl a b)
      have hNormEqBy : Decompositions.logBound_4 H z *ᵥ (fun a => ((Decompositions.subMemSubmodule z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) =
          (fun a => ((Decompositions.subMemSubmodule z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) + (y₀ - y) := funext fun a => by
        rw [Decompositions.logBound_4, mulVec_diagonal, Pi.add_apply, ← sub_eq_iff_eq_add', ← sub_one_mul]
        by_cases c : (y₀ - y) a = 0
        · rw [c, mul_zero, mul_zero]
        exact mul_inv_cancel_left₀ (fun s => c (a2 a (not_not.2 ⟨by_contra fun b => c (sub_mem (a3 _ y1Impl) y1Impl a fun s => b s.1),
          (Units.ext (sub_eq_zero.1 s) : Decompositions.subMemSubmodule z _ = 1)⟩))) _
      generalize (fun a => ((Decompositions.subMemSubmodule z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) = η at hOneBound_26 hNormEqBy
      obtain ⟨s, s1, s2⟩ := γ.subMemSubmodule_4 hOneBound_26
      obtain ⟨s', s3Impl, -, s4Impl⟩ := γ.invInv s1
      have w1Impl := γ.idealEqLog (Λ' := ⊥) (by simp) (gMembership t1) (gMembership ht) t3Impl s1
      have n1 := mul_mem (mul_mem w1Impl p1) s3Impl
      refine ⟨_, mul_mem s1 v1, _, n1, _, mul_mem q1Impl r1, by
        simp only [mul_assoc, e, ← mul_assoc s', s4Impl, ← mul_assoc t (Decompositions.logBound_4 H z), t2, one_mul], ?_⟩
      convert sub_mem (add_mem (sub_mem (L (a := Decompositions.logBound_4 H z * s * t) p1 (add_mem hOneBound_26 (sub_mem (a3 _ y1Impl) y1Impl)) ?_).1 (L n1 hOneBound_26 s2).2) (L (le q1Impl) y1Impl y2).2)
        (L (le q1Impl) (a3 _ y1Impl) (monotoneInProof_6 r2 fun _ a => ⟨a.1.1, a.2⟩)).2 using 1
      · rw [mul_assoc _ s', s4Impl, mul_one, ← mul_assoc q, q3Impl, one_mul, addIdentity_2, subIdentity]; abel
      rw [← hNormEqBy, (Decompositions.logBound_51 z).singleIdentity_3 t3Impl, ← t3Impl, ← sub_mul, ← sub_mul, ← mul_sub_one, ← mul_sub]
      exact mulMemSubmodule (mulMemSubmodule (submoduleBound_15 ⊥ t1).2 s2 (by rintro _ rfl v a; rwa [zero_add])) (submoduleBound_15 ⊥ ht).2 (by rintro v a _ rfl; rwa [add_zero])
  obtain ⟨j, hj⟩ := Finite.exists_le fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ρ).toNat
  obtain ⟨v, a, p, b, q, c, e, f⟩ := this j
  obtain rfl : p = q := sub_eq_zero.1 (Matrix.ext fun a b => f a b fun c => c.2.not_ge (Int.toNat_le.1 (hj (a, b))))
  exact ⟨v, a, p, b, e, cm p c⟩
theorem TwoFamGenSymData.gMemTop [Nontrivial R] (γ : TwoFamGenSymData H R) (h : g ∈ submonoidInProof_7 H R Λ) : g ∈ N H Λ ⊤ :=
  let ⟨a, _, b, _⟩ := h; ⟨a, fun j hj => let ⟨i, e, _⟩ := b.ex γ a j; ⟨i, b.scalarColumnImage hj e⟩⟩

end PureShimura.ChevalleyGroups
