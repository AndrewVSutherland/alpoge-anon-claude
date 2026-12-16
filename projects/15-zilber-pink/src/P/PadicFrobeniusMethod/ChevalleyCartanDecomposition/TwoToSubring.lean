import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Trans
import P.PadicFrobeniusMethod.LocalFrobeniusData.SubalgebraForAllDataCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open ToMonoidHomUnderTheory (intermediateFieldInProof_12 AddMonoidAlgebraCondition)
variable {ν μ : Fin l → ℤ} {Λ : LtImpl l} {g g' : FlipCondition n R} {A : Subring R} {ϖ : Rˣ}

theorem mulEqOne_24 (ν) (ϖ : Rˣ) : H.finrankEqSubmodule (-ν) ϖ * H.finrankEqSubmodule ν ϖ = 1 := mul_eq_one_comm.1 (Decompositions.powIdentity_13 ν ϖ)
theorem intermediateFieldIffIsAlgebraic_2 : intermediateFieldInProof_12 H Λ A ϖ ν g ↔ g ∈ G H Λ A ∧ ∃ y ∈ G H Λ A, g * H.finrankEqSubmodule ν ϖ = H.finrankEqSubmodule ν ϖ * y := and_congr_right fun _ =>
  ⟨fun h => ⟨_, h, by rw [← mul_assoc, ← mul_assoc, Decompositions.powIdentity_13, one_mul]⟩, fun ⟨y, a, b⟩ => by rwa [mul_assoc, b, ← mul_assoc, mulEqOne_24, one_mul]⟩
variable (H Λ A ϖ ν) in
def submonoidInProof_2 : Submonoid (FlipCondition n R) where
  carrier := {g | intermediateFieldInProof_12 H Λ A ϖ ν g}
  one_mem' := intermediateFieldIffIsAlgebraic_2.2 ⟨one_mem _, 1, one_mem _, by simp⟩
  mul_mem' := fun a b => let ⟨a1, _, a2, a3⟩ := intermediateFieldIffIsAlgebraic_2.1 a; let ⟨b1Impl, _, b2Impl, b3Impl⟩ := intermediateFieldIffIsAlgebraic_2.1 b
    intermediateFieldIffIsAlgebraic_2.2 ⟨mul_mem a1 b1Impl, _, mul_mem a2 b2Impl, by rw [mul_assoc, b3Impl, ← mul_assoc, a3, mul_assoc]⟩
theorem submonoidMembership_4 {i} (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) {a : R} (ha : a ∈ A) (hb : (ϖ ^ (-(H.wt i ⬝ᵥ ν)) : Rˣ) * a ∈ A) :
    x H i a ∈ submonoidInProof_2 H ν Λ A ϖ := ⟨leSupRightMvPolynomialMem hi h ha, by rw [mulEqPow_4, mul_assoc, mulEqOne_24, mul_one, dotProduct_neg]; exact leSupRightMvPolynomialMem hi h hb⟩
theorem evalGtLeSubmonoid : G H (evalGt Λ ν) A ≤ submonoidInProof_2 H ν Λ A ϖ := fun _ h =>
  intermediateFieldIffIsAlgebraic_2.2 ⟨biSupMonoComapLe inf_le_left h, _, biSupMonoComapLe inf_le_left h, Decompositions.mulIdentity_231 h (fun _ a => a.2) ϖ⟩
theorem mvPolynomialLeSubmonoid_2 (h : ϖ.1 ∈ A) {ρ} (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ -ν) : mvPolynomialInProof_6 H Λ A ρ ≤ submonoidInProof_2 H ν Λ A ϖ :=
  monotoneLe fun i a b _ c => submonoidMembership_4 a b.1 c (mul_mem (Decompositions.powMemA h (dotProduct_neg (H.wt i) ν ▸ r i b.2)) c)
theorem TwoFamGenSymData.mulIdentity_703 (γ : TwoFamGenSymData H R) (h : g ∈ submonoidInProof_2 H ν Λ A ϖ) : ∃ g' ∈ submonoidInProof_2 H ν Λ A ϖ, g * g' = 1 ∧ g' * g = 1 := by
  obtain ⟨a1, y, a2, a3⟩ := intermediateFieldIffIsAlgebraic_2.1 h
  obtain ⟨g', b1Impl, b2Impl, b3Impl⟩ := γ.mulEqOne a1
  obtain ⟨y', c1, c2, -⟩ := γ.mulEqOne a2
  exact ⟨g', intermediateFieldIffIsAlgebraic_2.2 ⟨b1Impl, y', c1, by rw [← mul_one (g' * _), ← c2, mul_assoc, ← mul_assoc _ y, ← a3, mul_assoc, ← mul_assoc, b3Impl, one_mul]⟩, b2Impl, b3Impl⟩
theorem StdIsUnitSepData.mulLePow_8 [IsLocalRing A] (γ : StdIsUnitSepData H A) (δ : StdIsUnitSepKaData H A) (h : ϖ.1 ∈ A) (hm : ∀ a ∈ IsLocalRing.maximalIdeal A, ϖ⁻¹.1 * a.1 ∈ A)
    (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (ν) (hg : AddMonoidAlgebraCondition H Λ A ϖ μ g) :
    ∃ μ', numberFieldHeight H Λ μ μ' ∧ ∃ k ∈ submonoidInProof_2 H ν Λ A ϖ, ∃ k' ∈ G H Λ A, g = k * H.finrankEqSubmodule μ' ϖ * k' := by
  obtain ⟨_, mvPolynomialInProof, k', k2Impl, rfl⟩ := hg
  obtain ⟨k, k1Impl, rfl⟩ := Decompositions.gEqSubtype γ.two mvPolynomialInProof
  obtain ⟨ρ, r1, r2, -⟩ := γ.hasFDerivAtIdentity.refine (-ν)
  obtain ⟨η, e1, e2, -⟩ := γ.hasFDerivAtIdentity.refine (-μ)
  obtain ⟨u, u1, s, ⟨s1, w, s2, s3Impl⟩, y, y1Impl, v, v1, y2, rfl⟩ := γ.submonoidEqMul_3 δ (fun a b _ => r1 a b) (fun a b _ => e1 a b) k1Impl
  obtain ⟨μ', hμ⟩ := Decompositions.evalIdentity_3 w μ
  obtain ⟨-, z, z1Impl, z2Impl⟩ := intermediateFieldIffIsAlgebraic_2.1 (mul_mem (Submonoid.mem_comap.1 (γ.cardEqLinearMap δ (IsLocalRing.residue A) (M := (submonoidInProof_2 H μ Λ A ϖ).comap A.subtype.mapMatrix)
    (fun i a b c d => Submonoid.mem_comap.2 (mapMatrixIdentity_3 A.subtype γ.two i c ▸ submonoidMembership_4 a b c.2 (by
      have := mul_mem (Decompositions.powMemA h (sub_nonneg.2 (m i))) (hm c ((IsLocalRing.residue_eq_zero_iff c).1 d))
      rwa [← mul_assoc, ← Units.val_mul, ← _root_.zpow_sub_one, sub_sub_cancel_left] at this)))
    (fun t a _ => evalGtLeSubmonoid (Decompositions.generalLinearGroupMembership γ.two (gMembership a))) y1Impl y2)) (mvPolynomialLeSubmonoid_2 h e2 (Decompositions.subtypeMemMvPolynomial γ.two v1)))
  refine ⟨μ', ⟨_, s3Impl, hμ⟩, _, mvPolynomialLeSubmonoid_2 h r2 (Decompositions.subtypeMemMvPolynomial γ.two u1), _, mul_mem (mul_mem (Decompositions.generalLinearGroupMembership γ.two s1) z1Impl) k2Impl, ?_⟩
  rw [mul_assoc (u * s), map_mul, map_mul, map_mul, mul_assoc (_ * A.subtype.mapMatrix s), z2Impl, ← mul_assoc, mul_assoc _ _ (H.finrankEqSubmodule μ ϖ),
    (mapMatrixInProof_4 A.subtype s2).finrankEqSubmodule hμ]
  simp only [mul_assoc]

theorem SubringLamCondition.le {c c' : ℕ} (h : SubringLamCondition c' A) (e : c ≤ c') : SubringLamCondition c A := by
  obtain ⟨b, h1, h2⟩ := h
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial e
  exact ⟨b * d, mul_mem h1 (natCast_mem A d), by rw [← h2, hd]; push_cast; ring⟩
theorem aevalIffLeSelfAdd (aevalIff_3 : LieSubmonoidCondition) : ToMonoidHomUnderTheory.DifferentiableAnalyticAtCondition := fun n l H σ => by
  obtain ⟨c, c0, h1⟩ := σ.existsIsUnitFactorial
  obtain ⟨c', -, h2⟩ := aevalIff_3 n l H σ
  refine ⟨c + c', by omega, fun Λ F _ O ϖ natDegreeBound ok μ ν b m w1Impl w2Impl => ?_⟩
  obtain ⟨γ, δ⟩ := h1 _ le_self_add _ ok.mvPolynomialIdentity
  have γ' := γ.map O.toSubring.subtype
  have u : ∀ {ν ν'}, AddMonoidAlgebraCondition H Λ O.toSubring ϖ ν (H.finrankEqSubmodule ν' ϖ) → numberFieldHeight H Λ ν ν' := fun {ν ν'} h => by
    have k : ∀ {ν g}, AddMonoidAlgebraCondition H Λ O.toSubring ϖ ν g → ∃ η, numberFieldHeight H Λ η ν ∧ (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ η) ∧
        AddMonoidAlgebraCondition H Λ O.toSubring ϖ η g := by
      rintro ν _ ⟨k, k1Impl, k', k2Impl, rfl⟩
      obtain ⟨η, a, d⟩ := σ.mvPolynomialEqAdjoin Λ 1 ν
      obtain ⟨s, s1, s2⟩ := γ.mulIdentity_356 a
      obtain ⟨s', s3Impl, s4Impl, -⟩ := γ'.mulEqOne s1
      exact ⟨η, a, fun i p q => (em (H.wt i = 0)).elim (fun z => by simp [z]) fun z => d _ ⟨⟨i, rfl⟩, p, Decompositions.valuePos_14 q z⟩, _, mul_mem k1Impl s1, _,
        mul_mem s3Impl k2Impl, by rw [mul_assoc k s, s2]; simp only [mul_assoc, ← mul_assoc s, s4Impl, one_mul]⟩
    obtain ⟨η, a, p⟩ := k h
    obtain ⟨η', a', p'⟩ := k (ν := ν') ⟨1, one_mem _, 1, one_mem _, (by simp : H.finrankEqSubmodule ν' ϖ = _)⟩
    obtain rfl := (h2 Λ F O ϖ natDegreeBound (ok.le le_add_self) _ (gMembership (Decompositions.subringMembership_5 ν' ϖ))).unique p p'
    exact a.symm.trans a'
  obtain ⟨-, h, hm⟩ := natDegreeBound
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have m1 := fun i => (abs_le.1 (m i)).2
  have nb := fun ν g => γ.mulLePow_8 (Λ := Λ) (g := g) δ h (fun a p => by
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 (hm.le p)
    exact (Units.inv_mul_cancel_left ϖ z.1).symm ▸ z.2) m1 ν
  obtain ⟨μ', a1, k, a2, y, a3, a4Impl⟩ := nb (-ν) _ w2Impl
  have mvPolynomialInProof : H.finrankEqSubmodule ν ϖ * k * H.finrankEqSubmodule (-ν) ϖ ∈ submonoidInProof_2 H ν Λ O.toSubring ϖ :=
    intermediateFieldIffIsAlgebraic_2.2 ⟨by simpa only [neg_neg] using a2.2, k, a2.1, by rw [mul_assoc, mulEqOne_24, mul_one]⟩
  obtain ⟨r, r1, r2, addBound⟩ := γ'.mulIdentity_703 mvPolynomialInProof
  have ackBound_2 : r * b * H.finrankEqSubmodule ν ϖ = H.finrankEqSubmodule (ν + μ') ϖ * y := by
    rw [← singleEqMul, ← one_mul (_ * y), ← addBound, mul_assoc r, mul_assoc r, mul_assoc (_ * k), ← mul_assoc (H.finrankEqSubmodule (-ν) ϖ), ← mul_assoc (H.finrankEqSubmodule (-ν) ϖ),
      mulEqOne_24, one_mul, mul_assoc _ k, ← mul_assoc k, ← a4Impl, ← mul_assoc (H.finrankEqSubmodule ν ϖ), ← mul_assoc (H.finrankEqSubmodule ν ϖ), Decompositions.powIdentity_13, one_mul]
  obtain ⟨μ'', b1Impl, t, b2Impl, z, b3Impl, b4Impl⟩ := nb (ν + μ') (r * b) (by
    obtain ⟨k, k1Impl, k', k2Impl, rfl⟩ := w1Impl
    exact ⟨_, mul_mem r1.1 k1Impl, k', k2Impl, by simp only [mul_assoc]⟩)
  have q : ∀ {η t z}, t ∈ submonoidInProof_2 H (ν + μ') Λ O.toSubring ϖ → r * b = t * H.finrankEqSubmodule η ϖ * z →
      ∃ y ∈ G H Λ O.toSubring, z * H.finrankEqSubmodule ν ϖ = H.finrankEqSubmodule (ν + μ' - η) ϖ * y := fun {η t z} p e => by
    obtain ⟨t', t1, -, t2⟩ := γ'.mulIdentity_703 p
    obtain ⟨-, y', y1Impl, y2⟩ := intermediateFieldIffIsAlgebraic_2.1 t1
    refine ⟨_, mul_mem y1Impl a3, ?_⟩
    rw [sub_eq_neg_add, ← singleEqMul, mul_assoc, ← mul_assoc _ y', ← y2, mul_assoc t', ← ackBound_2, e]
    simp only [← mul_assoc t', ← mul_assoc (H.finrankEqSubmodule (-η) ϖ), t2, mulEqOne_24, one_mul]
  obtain ⟨y', y1Impl, y2⟩ := q b2Impl b4Impl
  obtain ⟨y'', hRLeY, maxInProof, -⟩ := γ'.mulEqOne y1Impl
  obtain ⟨s, s1, s2⟩ := γ.mulIdentity_356 (σ.evalGt_15 (Λ := Λ) (ν := ν + μ') (σ.rangeMembershipStd (p := (· ≤ 1)) a1.symm m1) (σ.rangeMembershipStd (p := (· ≤ 1)) b1Impl.symm m1)
    ((add_sub_cancel_right ν μ').symm ▸ u ⟨z, b3Impl, y'', hRLeY, by rw [y2, mul_assoc, maxInProof, mul_one]⟩))
  obtain ⟨s', s3Impl, s4Impl, -⟩ := γ'.mulEqOne (biSupMonoComapLe inf_le_left s1)
  have pointSubmoduleLePow : r * b = t * s * H.finrankEqSubmodule μ' ϖ * (s' * z) := by rw [b4Impl, mul_assoc t s, s2]; simp only [mul_assoc, ← mul_assoc s, s4Impl, one_mul]
  have phiInProof := mul_mem b2Impl (evalGtLeSubmonoid s1)
  exact ⟨μ', _, _, _, γ.mulIdentity_356 a1, mvPolynomialInProof, phiInProof, intermediateFieldIffIsAlgebraic_2.2 ⟨mul_mem s3Impl b3Impl, by simpa only [add_sub_cancel_right] using q phiInProof pointSubmoduleLePow⟩, by
    rw [mul_assoc _ (t * s), mul_assoc, ← pointSubmoduleLePow, ← mul_assoc, r2, one_mul]⟩

open Polynomial in
theorem subgroupLeSelfAdd (subgroupInProof_55 : ForAllDataValuationSubringCondition_4) : ToMonoidHomUnderTheory.SubalgebraForAllDataCondition := fun n l H σ => by
  obtain ⟨c, c0, h1⟩ := σ.existsIsUnitFactorial
  obtain ⟨c', -, h2⟩ := subgroupInProof_55 n l H σ
  refine ⟨c + 2 * c', by omega, fun Λ F _ O ϖ h ok ν k kl => ?_⟩
  have γ := (h1 _ le_self_add _ ok.unit').1
  have t2 := (γ.map (C : F →+* F[X])).two
  obtain ⟨s, s1, s2, t, t1, rfl⟩ := h2 Λ F O ϖ h (ok.le (by omega)) ν k kl.1 kl.2
  clear kl
  have cm : ∀ a ∈ O, C a ∈ (mapRingHom O.subtype).range := fun a p => ⟨C ⟨a, p⟩, map_C _⟩
  have inlInProof : 1 - X ∈ (mapRingHom O.subtype).range := sub_mem (one_mem _) ⟨X, map_X _⟩
  suffices ∃ B : FlipCondition n F[X], (∀ i j, (B i j).natDegree ≤ 2 * s.length) ∧ (evalRingHom 0).mapMatrix B = (s.map fun p => x H p.1 p.2).prod * t ∧
      (evalRingHom 1).mapMatrix B = t ∧ B ∈ submonoidInProof_2 H ν Λ (mapRingHom O.subtype).range (Units.map (C : F →+* F[X]).toMonoidHom ϖ) from
    let ⟨B, a, b, d, e⟩ := this; ⟨B, fun i j => (a i j).trans (by omega), b, (show B.map (eval 1) = t from d).symm ▸ t1, e⟩
  clear s1
  induction s with
  | nil =>
    refine ⟨(C : F →+* F[X]).mapMatrix t, by simp, by ext; simp, by ext; simp, evalGtLeSubmonoid (gMembership ?_)⟩
    exact (maxBound fun ν u a b => Submonoid.mem_comap.2 (mapMatrixEqUnits C ν u ▸ submonoidSubsetClosureMem ν (cm _ a) (cm _ b)) : _ ≤ (T H _).comap (C : F →+* F[X]).mapMatrix) t1
  | cons p s ih =>
    obtain ⟨⟨p1, p2, p3Impl, primrecGtPair⟩, s2⟩ := List.forall_mem_cons.1 s2
    obtain ⟨B, b1Impl, b2Impl, b3Impl, b4Impl⟩ := ih s2
    refine ⟨x H p.1 (C p.2 * (1 - X)) * B, fun i j => (congrArg natDegree Matrix.mul_apply).trans_le
      (natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_mul_le.trans ?_),
      by rw [map_mul, mapMatrixIdentity_3 _ t2, b2Impl]; simp [mul_assoc], by rw [map_mul, mapMatrixIdentity_3 _ t2, b3Impl]; simp [oneIdentity_9],
      mul_mem (submonoidMembership_4 p1 p2 (mul_mem (cm _ p3Impl) inlInProof) (by rw [← mul_assoc, ← map_zpow]; exact mul_mem (C_mul (R := F) ▸ cm _ primrecGtPair) inlInProof)) b4Impl⟩
    have e : x H p.1 (C p.2 * (1 - X)) i a = C ((1 : FlipCondition n F) i a) + C (p.2 * (ad H.L F (Pi.single p.1 1)) i a) * (1 - X) +
        C (Ring.inverse 2 * p.2 ^ 2 * ((ad H.L F (Pi.single p.1 1)) ^ 2) i a) * (1 - X) ^ 2 := by
      have : (Ring.inverse 2 : F[X]) = C (Ring.inverse 2) := t2.mul_left_cancel (by
        rw [Ring.mul_inverse_cancel _ t2, ← map_ofNat C 2, ← map_mul, Ring.mul_inverse_cancel _ γ.two, map_one])
      simp only [x, derivativeEqCoeff, pow_two (Matrix.map _ _), Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, map_apply, smul_eq_mul, this, map_mul, map_sum,
        map_intCast, map_pow, one_apply, apply_ite C, map_one, map_zero]
      ring
    have : (x H p.1 (C p.2 * (1 - X)) i a).natDegree ≤ 2 := by rw [e]; compute_degree
    have := b1Impl a j
    rw [List.length_cons]; omega

end PureShimura.ChevalleyGroups
