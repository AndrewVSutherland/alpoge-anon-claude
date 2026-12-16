import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.TwoMapMatrix
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R] {Λ : LtImpl l} {A : Subring R} {Ψ toAffinePoint_50 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : FlipCondition n R}

theorem existsMinImageToFinite (ν : Fin l → ℤ) {P : Fin n → Prop} (h : ∀ a, (∀ s, H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν → P s) → P a) (a) : P a := by
  by_contra f
  obtain ⟨b, p, q⟩ := Set.exists_min_image {a | ¬P a} (fun a => H.wt a ⬝ᵥ ν) (Set.toFinite _) ⟨a, f⟩
  exact p (h b fun s r => by_contra fun z => r.not_ge (q s z))
theorem lowMembership (hY : g ∈ submoduleInProof_7 H R (mvPolynomialInProof_3 Λ ν 0)) (e : ∀ a b, g a b ∈ A) {a b} (h : ∀ s, H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν → g' s b ∈ A) :
    (g * g') a b ∈ A := by
  rw [Matrix.mul_apply]
  refine sum_mem fun s _ => ?_
  by_cases f : H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν
  · exact mul_mem (e _ _) (h s f)
  · rw [hY a s fun z => f (by have := z.2; rw [sub_dotProduct] at this; omega), zero_mul]; exact zero_mem _
theorem aMembership_42 (a b) : (1 : FlipCondition n R) a b ∈ A := by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem aMembership_47 (γ : TwoFamGenSymData H R) (h : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν) {a b} (f : H.wt a - H.wt b ∉ mvPolynomialInProof_3 Λ ν 0) : g a b ∈ A := by
  rw [sub_eq_zero.1 (show g a b - (1 : FlipCondition n R) a b = 0 from ((mvPolynomialIffSubmodule γ).1 h).2 a b f)]; exact aMembership_42 a b
theorem aMembership_34 {y : MatrixMvPolynomialCondition n R} (h : ∀ i, y i ∈ A) (a b) : ad H.L R y a b ∈ A := by
  rw [PureShimura.ad, Matrix.sum_apply]
  exact sum_mem fun i _ => mul_mem (h i) (intCast_mem A _)
theorem algebraMapIdentity_2 {R' : Type} [CommRing R'] (φ : R →+* R') (y : MatrixMvPolynomialCondition n R) : φ.mapMatrix (ad H.L R y) = ad H.L R' fun i => φ (y i) := by
  ext a b; simp [PureShimura.ad, Matrix.sum_apply]
theorem singleEqDiagonal_2 (k) : ringHomEqSupport H (Pi.single k (1 : R)) = diagonal fun a => (H.wt a k : R) := by simp [ringHomEqSupport]
theorem diagonalIdentity_18 (γ : TwoFamGenSymData H R) (k) : ∃ z : MatrixMvPolynomialCondition n R, (∀ i, H.wt i ≠ 0 → z i = 0) ∧ ad H.L R z = diagonal fun a => (H.wt a k : R) := by
  obtain ⟨z, hz⟩ := γ.valuationBound_6 (singleIdentity_22 (Pi.single k 1))
  exact ⟨z, fun i e => γ.valueEqZero_7 (S := {0}) (y := z) (hz ▸ submoduleMembership_24 _) e, by rw [← hz, singleEqDiagonal_2]⟩
theorem diagonalIdentity_15 (γ' : TwoFamGenSymData H A) (k) :
    ∃ z : MatrixMvPolynomialCondition n R, (∀ i, z i ∈ A) ∧ (∀ i, H.wt i ≠ 0 → z i = 0) ∧ ad H.L R z = diagonal fun a => (H.wt a k : R) := by
  obtain ⟨z, z1Impl, hz⟩ := diagonalIdentity_18 γ' k
  refine ⟨fun i => A.subtype (z i), fun i => (z i).2, fun i e => congrArg Subtype.val (z1Impl i e), ?_⟩
  rw [← algebraMapIdentity_2, hz, RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  simp only [map_intCast]
theorem StdIsUnitSepKaData.aMembership_37 (γ' : StdIsUnitSepKaData H A) (hu : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν) (h : ∀ a b, H.wt b = 0 → g a b ∈ A) (a b) : g a b ∈ A := by
  have γ := (γ'.map A.subtype).toTwoFamGenSymData
  obtain ⟨p, q⟩ := (mvPolynomialIffSubmodule γ).1 hu
  refine existsMinImageToFinite (H := H) ν (P := fun a => g a b ∈ A) (fun a ih => ?_) a
  by_cases f : H.wt a - H.wt b = 0
  · exact aMembership_47 γ hu fun z => vNeZero z f
  obtain ⟨k, hk⟩ := Function.ne_iff.1 f
  obtain ⟨r, r1, r2⟩ := mulEqOne_25 (γ'.sep a b k hk)
  obtain ⟨z, z1Impl, z2Impl, hz⟩ := diagonalIdentity_15 γ'.toTwoFamGenSymData k
  have y0Impl : ∀ i, ((g - 1) *ᵥ z) i = ∑ s, (g - 1) i s * z s := fun _ => rfl
  have y1Impl : ∀ i, H.wt i ∉ mvPolynomialInProof_3 Λ ν 0 → ((g - 1) *ᵥ z) i = 0 := fun i e => by
    rw [y0Impl]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases c : H.wt s = 0
    · rw [q i s (by rwa [c, sub_zero]), zero_mul]
    · rw [z2Impl s c, mul_zero]
  have y2 : ∀ i, ((g - 1) *ᵥ z) i ∈ A := fun i => by
    rw [y0Impl]
    refine sum_mem fun s _ => ?_
    by_cases c : H.wt s = 0
    · rw [Matrix.sub_apply]; exact mul_mem (sub_mem (h i s c) (aMembership_42 i s)) (z1Impl s)
    · rw [z2Impl s c, mul_zero]; exact zero_mem _
  have y := lowMembership (submoduleMembership_7 y1Impl) (aMembership_34 y2) ih
  rw [sub_mulVec, one_mulVec, subIdentity, sub_mul, ← p, hz, Matrix.sub_apply, mul_diagonal, diagonal_mul] at y
  rw [SubringClass.coe_intCast, Int.cast_sub] at r2
  convert neg_mem (mul_mem r1 y) using 1
  linear_combination (-g a b) * r2
theorem mulIdentity_144 (h : g ∈ T H A) (h' : g' ∈ T H A) : g * g' = g' * g := by
  obtain ⟨u, -, rfl⟩ := coeffIff.1 h
  obtain ⟨v, -, rfl⟩ := coeffIff.1 h'
  rw [logBoundIdentity, logBoundIdentity, mul_comm]
theorem StdIsUnitSepKaData.mulMemMvPolynomial (γ' : StdIsUnitSepKaData H A) {δ : Rˣ} (hd : δ.1 ∈ A) {e : Fin l → Rˣ} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ A, b * (logBound_4 H e i i - 1) = δ)
    (hg : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν) (hz : g' ∈ mvPolynomialInProof_6 H Λ A ν) (f : logBound_4 H e * g = g' * g * logBound_4 H e) : H.finrankEqSubmodule ν δ * g * H.finrankEqSubmodule (-ν) δ ∈ mvPolynomialInProof_6 H Λ A ν := by
  have γ := (γ'.map A.subtype).toTwoFamGenSymData
  obtain ⟨v, v1, v2⟩ := mulIdentity_81 (subringMembership_5 ν δ) hg
  have pi := powIdentity_13 (H := H) ν δ
  rw [v2, mul_assoc, pi, mul_one]
  have q := ((mvPolynomialIffSubmodule γ).1 (gMemMvPolynomial_2 hz)).2
  obtain ⟨Y, y1Impl, y2, hRLeY⟩ : ∃ Y ∈ submoduleInProof_7 H R (mvPolynomialInProof_3 Λ ν 0), (∀ a b, Y a b ∈ A) ∧ H.finrankEqSubmodule ν δ * g' = (1 + δ.1 • Y) * H.finrankEqSubmodule ν δ := by
    refine ⟨of fun a b => (δ ^ ((H.wt a - H.wt b) ⬝ᵥ ν - 1)).1 * (g' - 1) a b, fun a b c => by rw [of_apply, q a b c, mul_zero],
      fun a b => ?_, ?_⟩
    · rw [of_apply]
      by_cases c : H.wt a - H.wt b ∈ mvPolynomialInProof_3 Λ ν 0
      · exact mul_mem (powMemA hd (by have := c.2; omega)) (sub_mem (aMembership_3 γ'.two (gMembership_2 hz) a b) (aMembership_42 a b))
      · rw [q a b c, mul_zero]; exact zero_mem _
    · rw [add_mul, one_mul, ← sub_eq_iff_eq_add', ← mul_sub_one]
      ext a b
      rw [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply, smul_eq_mul,
        show H.wt a ⬝ᵥ ν = 1 + ((H.wt a - H.wt b) ⬝ᵥ ν - 1) + H.wt b ⬝ᵥ ν by rw [sub_dotProduct]; ring, _root_.zpow_add, _root_.zpow_add,
        _root_.zpow_one, Units.val_mul, Units.val_mul]
      ring
  have c := mulIdentity_144 (subringMembership_5 (H := H) ν δ) (logBoundMemSubring e)
  have k : logBound_4 H e * v = (1 + δ.1 • Y) * v * logBound_4 H e := by
    rw [← mul_one (logBound_4 H e * v), ← pi, ← mul_assoc, mul_assoc _ v, ← v2, ← mul_assoc, ← c, mul_assoc _ _ g, f, ← mul_assoc, ← mul_assoc,
      hRLeY, mul_assoc _ _ g, v2, ← mul_assoc, mul_assoc _ _ (logBound_4 H e), c, ← mul_assoc, mul_assoc _ (H.finrankEqSubmodule ν δ), pi, mul_one]
  refine gMemMvPolynomial_4 γ γ'.toTwoFamGenSymData v1 (γ'.aMembership_37 v1 fun a b hb => existsMinImageToFinite (H := H) ν (P := fun a => v a b ∈ A) (fun a ih => ?_) a)
  by_cases s : H.wt a - H.wt b ∈ mvPolynomialInProof_3 Λ ν 0
  · rw [hb, sub_zero] at s
    obtain ⟨r, r1, r2⟩ := h a (vNeZero s) s.1
    have := existsNeZeroInjective k a b
    rw [logBound_4, diagonal_apply_eq] at r2
    rw [logBound_4, diagonal_mul, mul_diagonal, hb, oneIdentity_16, Units.val_one, mul_one, add_mul, one_mul, smul_mul_assoc, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] at this
    convert mul_mem r1 (lowMembership y1Impl y2 ih) using 1
    exact δ.isUnit.mul_left_cancel (by linear_combination r * this - v a b * r2)
  · exact aMembership_47 γ v1 s

theorem existsLeNatAbs_2 : IsAlgClosedLamCondition := fun n l H σ => by
  obtain ⟨c, hc⟩ := existsIsUnitFactorial_3 σ
  obtain ⟨c1, h1⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ 1).natAbs
  refine ⟨c + c1 + 1, by omega, fun Λ K _ O ok d hd η hη h g hg k hk f => ?_⟩
  have γ' := hc _ (by omega) _ ok.mvPolynomialIdentity
  have γ := (γ'.map O.toSubring.subtype).toTwoFamGenSymData
  by_cases d0 : d = 0
  · exact ⟨1, one_mem _, fun i j => by simp [d0]⟩
  obtain ⟨δ, rfl⟩ := isUnit_iff_ne_zero.2 d0
  obtain ⟨u, a1, t, a2, k1Impl, a3, rfl⟩ := γ'.matrixEqSubmodule (baseElim σ) hg
  obtain ⟨t', b1Impl, b2Impl⟩ := mulEqOne_12 a2
  obtain ⟨u1, b3Impl, b4Impl⟩ := mulIdentity_81 b1Impl a1
  obtain ⟨v, pointSubmoduleLePow, phiInProof⟩ := invInv γ b3Impl
  obtain ⟨k', phiInProof_2, aclInProof⟩ := mulEqOne γ a3
  obtain ⟨primrecGtUnpair, c2, c3Impl⟩ := mulIdentity_81 hη b3Impl
  have e1 : t' * (u * t * k1Impl) = u1 * k1Impl := by rw [← mul_assoc, ← mul_assoc, b4Impl, mul_assoc u1, mul_eq_one_comm.1 b2Impl, mul_one]
  have e2 : v * primrecGtUnpair * η = k1Impl * k * k' := by
    rw [mul_assoc, ← c3Impl, ← mul_one u1, ← aclInProof, ← mul_assoc u1, ← e1, ← mul_assoc η, ← mul_assoc η, mulIdentity_144 hη b1Impl, mul_assoc t', f,
      ← mul_assoc t', e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 phiInProof, one_mul]
  obtain ⟨z, z1Impl, z2Impl⟩ := invInv γ (γ'.uMemMvPolynomial (mul_mem pointSubmoduleLePow c2) hη (e2 ▸ aMembership_3 γ'.two (mul_mem (mul_mem a3 hk) phiInProof_2))).1
  obtain ⟨e, -, rfl⟩ := coeffIff.1 hη
  have p1 := γ'.mulMemMvPolynomial hd h pointSubmoduleLePow z1Impl (by
    rw [← mul_one (z * v * _), ← phiInProof, ← mul_assoc, mul_assoc _ _ u1, c3Impl, ← mul_assoc, mul_assoc z, mul_eq_one_comm.1 z2Impl, one_mul])
  obtain ⟨v', p2, p3Impl⟩ := invInv γ p1
  have pi := powIdentity_13 (H := H) 1 δ
  have e3Impl : H.finrankEqSubmodule 1 δ * t' * (u * t * k1Impl) = v' * H.finrankEqSubmodule 1 δ * k1Impl := by
    rw [mul_assoc, e1, ← mul_assoc, ← one_mul (H.finrankEqSubmodule 1 δ * u1), ← mul_eq_one_comm.1 p3Impl, mul_assoc v', mul_assoc _ (H.finrankEqSubmodule (-1) δ),
      ← mul_assoc (H.finrankEqSubmodule (-1) δ), mul_eq_one_comm.1 pi, one_mul, mul_assoc _ v, mul_eq_one_comm.1 phiInProof, mul_one]
  have q : ∀ {A B : FlipCondition n K} (ν), (∀ a, (H.wt a ⬝ᵥ ν).natAbs ≤ c1) → A ∈ G H Λ O.toSubring → B ∈ G H Λ O.toSubring → ∀ i j,
      δ.1 ^ (c + c1 + 1) * (A * H.finrankEqSubmodule ν δ * B) i j ∈ O := fun ν r a b i j => by
    have := normLeCard (normLeCard (aMembership_3 γ'.two a) (g' := δ.1 ^ (c + c1 + 1) • H.finrankEqSubmodule ν δ) fun s t => by
      rw [Matrix.smul_apply, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, diagonal_apply, smul_eq_mul]
      split_ifs
      · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add]
        exact powMemA hd (by have := r s; omega)
      · rw [mul_zero]; exact zero_mem _) (aMembership_3 γ'.two b) i j
    rwa [mul_smul_comm, smul_mul_assoc] at this
  refine ⟨_, mul_mem (subringMembership_5 1 δ) b1Impl, fun i j => ?_⟩
  rw [e3Impl, inv_eq_right_inv (mulEqOne_6 (mulEqOne_6 (mul_eq_one_comm.1 p3Impl) pi) aclInProof), ← mul_assoc k']
  exact ⟨q 1 h1 (gMembership_2 p2) a3 i j, q (-1) (fun a => by rw [dotProduct_neg, Int.natAbs_neg]; exact h1 a) phiInProof_2 (gMembership_2 p1) i j⟩

end PureShimura.ChevalleyGroups.Decompositions
