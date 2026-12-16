import P.PadicFrobeniusMethod.FormalEtaleness.PullBindCondition
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.TakeStd

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.subalgebraInProof_2
open Matrix PureShimura PureShimura.L PureShimura.ChevalleyGroups
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Decompositions (StdIsUnitSepKaData ProjectiveVarietiesCondition diagonalFMembershipDiagonal)
variable {N l R : ℕ} {H : SingleSubmoduleSpanCoprimeData N l}

theorem matrixInProof_747 {K : Type} [Field K] {w : diagonalFMembershipDiagonal l} {g g' : FlipCondition N K} (s : SubMatrixRelEqCases H w g g') (δ : StdIsUnitSepKaData H K) {r : Fin N → Fin N}
    (e : ∀ a, H.wt (r a) = w (H.wt a)) : matrixInProof_2 H H r g' :=
  have m := s.mon.fderivIdentity s.inv
  have i : g' * g = 1 := mul_eq_one_comm.1 s.inv
  ⟨δ, s.hm.fderivIdentity s.inv, fun a p =>
    have z : H.wt (r a) ≠ 0 := fun z => p (w.map_eq_zero_iff.1 ((e a).symm.trans z))
    have c := m.scalarColumnImage z (i := a) (by rw [e, w.symm_apply_apply])
    ⟨z, let ⟨b, f⟩ := Decompositions.valueNeZero_27 i (r a); not_not.1 (mt (c b) f) ▸ f, c, fun j f => m a j fun u =>
      f (H.one _ _ (by rw [e, u, w.apply_symm_apply]) z).symm⟩,
  fun a j p q => m a j fun u => q (w.symm.map_eq_zero_iff.1 (u.symm.trans p)), fun a k p => by
    have := congrFun₂ i a a
    rwa [mul_apply, Finset.sum_eq_single_of_mem (r a) (Finset.mem_univ _) fun c _ u => by rw [s.mon.scalarColumnImage (by simp [p]) (e a) c u, mul_zero],
      s.idealEqLog _ a k p (e a), mul_one, one_apply_eq] at this⟩
theorem existsIsUnitFactorial_5 (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) {w : diagonalFMembershipDiagonal l} (d : ∀ b, ∃ a, H.wt a = w (H.wt b)) (c : ℕ) (e : subgroupInProof R 6 ≤ c) : ∃ δ δ' : FlipCondition N ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : FlipCondition N k, SubMatrixRelEqCases H w g g') →
      ∀ (A : Type) [CommRing A] (r : A), c.factorial * r = 1 → SubMatrixRelEqCases H w (aevalEqPolynomial_2 r δ) (aevalEqPolynomial_2 r δ') := by
  choose r hr using d
  obtain ⟨D', δ', b1Impl, b2Impl, b3Impl⟩ := den σ s s h r
  have MvPolynomialTotalDegreeCondition_10 : 5 * R + 9 ≤ R ^ 5 := le_trans (by nlinarith) (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 5))
  obtain ⟨D, hD⟩ : ∃ D, D = (isKillingDistinct H.L ℤ).det * D' := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (isKillingDistinct H.L ℤ).adjugate * (δ'ᵀ * isKillingDistinct H.L ℤ) := ⟨_, rfl⟩
  have a1 : BoundedDegreeCondition_3 R (2 * R ^ 5) D := hD ▸ ((matrixDet_8 h s.1 s.isKillingDistinct).mul b1Impl).le h
  have a2 : ∀ a b, BoundedDegreeCondition_3 R (2 * R ^ 5) (δ a b) := fun a b => hδ ▸ (matrixDetDet s.1 (fun i j => by
    rw [adjugate_apply]
    refine matrixDet_8 (d := 4) h s.1 fun a b => ?_
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [oneLePowCard h, zeroLeOneLePow, s.isKillingDistinct a b]) (matrixDetDet (A := δ'ᵀ) s.1 (fun i j => b2Impl j i) s.isKillingDistinct) a b).le h
  replace b1Impl : BoundedDegreeCondition_3 R (2 * R ^ 5) D' := b1Impl.le h
  refine ⟨((c.factorial : ℤ) / D) • δ, ((c.factorial : ℤ) / D') • δ', fun ⟨k, _, u, g, g', q⟩ A _ x hx => ?_⟩
  have γ := (subalgebraInProof_57 σ s h ((ackBound_9 h (by omega)).trans e) k u).2.1
  obtain ⟨c3Impl, ofNatCond⟩ := b3Impl k g' (matrixInProof_747 q γ hr)
  have c1 : (D : k) ≠ 0 := by rw [hD, Int.cast_mul, ← detIdentity_10]; exact mul_ne_zero γ.isKillingDistinct.ne_zero c3Impl
  have c2 : δ.map (Int.cast : ℤ → k) = (D : k) • g := by
    have t : g'ᵀ * isKillingDistinct H.L k = isKillingDistinct H.L k * g := by
      conv_lhs => rw [← q.hm.isKillingDistinct q.inv, ← mul_assoc, ← mul_assoc, ← transpose_mul, q.inv, transpose_one, one_mul]
    change (Int.castRingHom k).mapMatrix δ = _
    rw [hδ, hD, map_mul, map_mul, RingHom.map_adjugate, show (Int.castRingHom k).mapMatrix (isKillingDistinct H.L ℤ) = isKillingDistinct H.L k from
      Matrix.ext fun _ _ => by simp [isKillingDistinct], show (Int.castRingHom k).mapMatrix δ'ᵀ = (D' : k) • g'ᵀ from congrArg transpose ofNatCond,
      smul_mul_assoc, t, mul_smul_comm, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_smul, Int.cast_mul, detIdentity_10, mul_comm]
  have AlgebraicNumbersProjCondition : 4 * R ^ 5 + 9 ≤ R ^ 6 := by have := Nat.le_self_pow (n := 5) (by omega) R; rw [pow_succ R 5]; nlinarith
  have z : ∀ {x y : ℤ}, BoundedDegreeCondition_3 R (4 * R ^ 5 + 8) x → BoundedDegreeCondition_3 R (4 * R ^ 5 + 8) y → (x : k) = y → x = y := fun a b f => sub_eq_zero.1 (by_contra fun o =>
    (isUnitIdentity u o (((a.intermediateFieldGt h b).mapDomainEqDegree h AlgebraicNumbersProjCondition).trans e)).ne_zero (by rw [Int.cast_sub, f, sub_self]))
  have i : ∀ D : ℤ, BoundedDegreeCondition_3 R (2 * R ^ 5) D → (D : k) ≠ 0 → ∀ δ : FlipCondition N ℤ, ∃ y : A, y * D = 1 ∧ aevalEqPolynomial_2 x (((c.factorial : ℤ) / D) • δ) = aevalEqPolynomial_2 y δ := fun D a b δ =>
    ⟨x * ((c.factorial : ℤ) / D : ℤ), by
      rw [mul_assoc, ← Int.cast_mul, Int.ediv_mul_cancel (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial
        (Int.natAbs_pos.2 fun o => b (by rw [o, Int.cast_zero])) ((a.mapDomainEqDegree h (by omega)).trans e)))), Int.cast_natCast, mul_comm, hx],
      Matrix.ext fun i j => by simp only [aevalEqPolynomial_2, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_mul, mul_assoc]⟩
  obtain ⟨y, y1Impl, y2⟩ := i D a1 c1 δ
  obtain ⟨y', hRLeY, maxInProof⟩ := i D' b1Impl c3Impl δ'
  have en : ∀ a b, (δ a b : k) = D * g a b := congrFun₂ c2
  have en' : ∀ a b, (δ' a b : k) = D' * g' a b := congrFun₂ ofNatCond
  rw [y2, maxInProof]
  refine ⟨Matrix.ext fun a b => ?_, aevalInProof_4 fun j => Matrix.ext fun a b => ?_, fun a b f => ?_, fun a b j p f => ?_⟩
  · have := congrArg (Int.cast : ℤ → A) (z ((matrixDetDet s.1 a2 b2Impl a b).le h) (((a1.mul b1Impl).mul (e := 0) (y := if a = b then 1 else 0) (by
      split_ifs; exacts [oneLePowCard h, zeroLeOneLePow])).le h) (by
        have := congrFun₂ q.inv a b
        simp only [mul_apply, one_apply] at this ⊢
        push_cast
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [en, en', mul_mul_mul_comm]))
    rw [aevalEqPolynomial_2, aevalEqPolynomial_2, smul_mul_smul_comm]
    simp only [Matrix.smul_apply, mul_apply, map_apply, one_apply, smul_eq_mul] at this ⊢
    push_cast at this
    rw [this, ← mul_assoc, mul_mul_mul_comm, y1Impl, hRLeY, one_mul, one_mul]
  · have := congrArg (Int.cast : ℤ → A) (z ((a1.mul (matrixDetDet s.1 a2 (s.c j) a b)).le h) ((matrixDetDet (A := of fun a i => ∑ t, δ t j * H.L.c t a i) s.1
      (fun a i => boundedDegreeLeRfl (by simpa using s.1) fun t => (a2 t j).mul (s.c t a i)) a2 a b).le h) (by
        have := congrFun₂ (q.hm (Pi.single j 1)) a b
        rw [derivativeEqCoeff] at this
        simp only [ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
        push_cast
        simp only [en, mul_assoc, mul_left_comm _ (D : k), ← Finset.mul_sum, this]))
    rw [derivativeEqCoeff]
    simp only [aevalEqPolynomial_2, ad, mul_apply, map_apply, of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec_single_one, col_apply] at this ⊢
    push_cast at this
    simp only [mul_assoc, mul_left_comm _ y, ← Finset.mul_sum, ← this]
    rw [← mul_assoc y D, y1Impl, one_mul]
  · simp [aevalEqPolynomial_2, z ((a2 a b).le h) zeroLeOneLePow (by rw [en, q.mon a b f, mul_zero, Int.cast_zero])]
  · simpa [aevalEqPolynomial_2, z ((a2 a b).le h) (a1.le h) (by rw [en, q.idealEqLog a b j p f, mul_one])] using y1Impl
theorem isUnitPos (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R) : ∃ c ≤ subgroupInProof R 7, 0 < c ∧ ∀ (A : Type) [CommRing A], IsUnit (c.factorial : A) →
    StdIsUnitSepData H A ∧ StdIsUnitSepKaData H A ∧ subalgebraInProof_8 H A ∧ PullBindCondition H A := ⟨_, le_rfl, Nat.pow_pos (by omega), fun A _ u =>
  let ⟨a, b, c⟩ := subalgebraInProof_57 σ s h (ackBound_9 h (by omega)) A u
  ⟨a, b, c, fun k i φ _ t t' q => let ⟨_, _, e⟩ := existsIsUnitFactorial_5 σ s h (existsSubmoduleMatrixImp q.mon q.inv) _ (ackBound_9 h (by omega : 6 ≤ 7))
    ⟨_, _, e ⟨k, i, map_natCast φ _ ▸ u.map φ, t, t', q⟩ A _ u.exists_right_inv.choose_spec⟩⟩⟩

end PureShimuraBounds.subalgebraInProof_2
