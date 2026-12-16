import P.PadicFrobeniusMethod.WeightSupportedMatrices.StatementEqProofType
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R] {Λ : LtImpl l} {A : Subring R} {Ψ toAffinePoint_50 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : FlipCondition n R}

theorem matrixSubtype {M : FlipCondition n A} (h : MvPolynomialIsHomogeneousCondition H.L (A.subtype.mapMatrix M)) : MvPolynomialIsHomogeneousCondition H.L M := fun y => Matrix.ext fun a b => Subtype.ext (by
  have := existsNeZeroInjective (h fun i => (y i : R)) a b
  simpa [Matrix.mul_apply, PureShimura.ad, Matrix.sum_apply, mulVec, dotProduct] using this)
theorem gMemMvPolynomial_4 (γ : TwoFamGenSymData H R) (γ' : TwoFamGenSymData H A) (h : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν) (e : ∀ a b, g a b ∈ A) : g ∈ mvPolynomialInProof_6 H Λ A ν := by
  obtain ⟨M, rfl⟩ : ∃ M : FlipCondition n A, g = A.subtype.mapMatrix M := ⟨of fun a b => ⟨g a b, e a b⟩, rfl⟩
  obtain ⟨h1, h2⟩ := (mvPolynomialIffSubmodule γ).1 h
  refine (subringIdentity_8 A γ'.two _).le ⟨M, (mvPolynomialIffSubmodule γ').2 ⟨matrixSubtype h1, fun a b f => Subtype.ext ?_⟩, rfl⟩
  have := h2 a b f
  rwa [← map_one A.subtype.mapMatrix, ← map_sub] at this
theorem oneIdentity_67 (γ : TwoFamGenSymData H R) (h : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν) (a) : g a a = 1 := by
  simpa [diagonalFMembership] using existsNeZeroInjective (diagonalFMembershipIdentity_3 γ h (H.wt a)) a a
theorem normLeCard (h : ∀ a b, g a b ∈ A) (h' : ∀ a b, g' a b ∈ A) (a b) : (g * g') a b ∈ A := by
  rw [Matrix.mul_apply]; exact sum_mem fun s _ => mul_mem (h _ _) (h' _ _)
theorem StdIsUnitSepKaData.uMemMvPolynomial (γ' : StdIsUnitSepKaData H A) {u t : FlipCondition n R} (hu : u ∈ mvPolynomialInProof_6 H Λ ⊤ ν) (ht : t ∈ T H ⊤) (e : ∀ a b, (u * t) a b ∈ A) :
    u ∈ mvPolynomialInProof_6 H Λ A ν ∧ t ∈ T H A := by
  have γ := γ'.map A.subtype
  obtain ⟨v, -, rfl⟩ := coeffIff.1 ht
  have h1 : logBound_4 H v ∈ T H A := γ.tor (logBound_51 v) (logBoundEqOne v) (diagonalMemSubmodule_2 (Set.mem_singleton _) _) fun i => by
    simpa [logBound_4, oneIdentity_67 γ.toTwoFamGenSymData hu] using e i i
  obtain ⟨t', t1, t2⟩ := mulEqOne_12 h1
  refine ⟨gMemMvPolynomial_4 γ.toTwoFamGenSymData γ'.toTwoFamGenSymData hu fun a b => ?_, h1⟩
  rw [← mul_one u, ← t2, ← mul_assoc]
  exact normLeCard e (aMembership_3 γ'.two (gMembership (Λ := Λ) t1)) a b
theorem mulEqOne_25 {z : A} (h : IsUnit z) : ∃ r ∈ A, (z : R) * r = 1 :=
  let ⟨r, hr⟩ := h.exists_right_inv; ⟨r, r.2, by simpa using congrArg Subtype.val hr⟩
section
variable {K : Type} [Field K] {O : ValuationSubring K} (γ' : StdIsUnitSepKaData H O.toSubring) {g : FlipCondition n K}
include γ'
theorem StdIsUnitSepKaData.matrixGeneralLinearGroup (hi : H.wt i ≠ 0) (k1Impl : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) (a : Kˣ) (ha : a.1 ∉ O) :
    ∃ m ρ b, EvalDistinctExpSymCondition H i j m ρ ∧ ∃ k ∈ G H Λ O.toSubring, x H i a.1 = x H j b * H.finrankEqSubmodule ρ a * k := by
  have γ := γ'.map O.toSubring.subtype
  have algebraicIndependentElim : a⁻¹.1 ∈ O.toSubring := by rw [Units.val_inv_eq_inv_val]; exact (O.mem_or_inv_mem a.1).resolve_left ha
  have hj := valueNeZero_30 e hi
  obtain ⟨m, ν, c, hm⟩ := γ'.arithmeticActionIdentity_3 i j hi e
  obtain ⟨r, r1, r2⟩ := mulEqOne_25 hm
  rw [SubringClass.coe_intCast] at r2
  obtain ⟨b, b1Impl, b2Impl⟩ : ∃ b ∈ O.toSubring, 2 * a.1 = 2 + m * a.1 * b := ⟨2 * (1 - a⁻¹.1) * r,
    mul_mem (mul_mem (ofNat_mem _ 2) (sub_mem (one_mem _) algebraicIndependentElim)) r1, by
      linear_combination (-2 * a.1 * (1 - a⁻¹.1)) * r2 + 2 * a.mul_inv⟩
  have := c.ackMembership γ.toTwoFamGenSymData (IsUnit.of_mul_eq_one r r2) a.1 b a b2Impl
  rw [a.mul_inv] at this
  refine ⟨m, ν, b * a⁻¹.1, c, _, mul_mem (leSupRightMvPolynomialMem hi k1Impl (one_mem _)) (leSupRightMvPolynomialMem hj (topMemRangeBound_2 e k1Impl) (neg_mem b1Impl)), ?_⟩
  rw [← mul_assoc, ← this, mul_assoc, mulEqOne_27 γ.toTwoFamGenSymData hj, mul_one]
theorem StdIsUnitSepKaData.matrixEqSubmodule (hμ : subringPadicAlgCl H Λ μ) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ μ, ∃ t ∈ T H ⊤, ∃ k ∈ G H Λ O.toSubring, g = u * t * k := by
  have γ := γ'.map O.toSubring.subtype
  have := valuationIdentity_6 γ.toTwoFamGenSymData γ.hasFDerivAtIdentity (Z := {z | ∃ t, ∃ k ∈ G H Λ O.toSubring, z = logBound_4 H t * k}) ?_ hμ
    ⟨1, 1, one_mem _, by rw [oneIdentity_18, one_mul]⟩ (by rintro t _ ⟨s, k, b, rfl⟩; exact ⟨t * s, k, b, by rw [← mul_assoc, logBoundIdentity]⟩) hg
  · obtain ⟨u, a, _, ⟨t, k, b, rfl⟩, e⟩ := this
    exact ⟨u, a, _, logBoundMemSubring t, k, b, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi k1Impl e a _ ⟨t, k, hk, rfl⟩
  rw [← mul_assoc, logBoundIdentity_6]
  generalize (subMemSubmodule t (H.wt i))⁻¹.1 * a = a
  by_cases ha : a ∈ O
  · exact ⟨0, _, ⟨t, _, mul_mem (leSupRightMvPolynomialMem hi k1Impl (show a ∈ O.toSubring from ha)) hk, rfl⟩, by rw [oneIdentity_9, one_mul, mul_assoc]⟩
  obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => ha (z ▸ zero_mem O)
  obtain ⟨m, ρ, b, -, k', k2Impl, f⟩ := γ'.matrixGeneralLinearGroup hi k1Impl e a ha
  refine ⟨subMemSubmodule t (H.wt j) * b, _, ⟨t * fun s => a ^ ρ s, _, mul_mem k2Impl hk, rfl⟩, ?_⟩
  rw [← logBoundIdentity, mul_assoc (logBound_4 H t) (logBound_4 H _), ← mul_assoc (x H j _), ← logBoundIdentity_5, f, logBoundIdentity_2]
  simp only [mul_assoc]
theorem StdIsUnitSepKaData.int (hg : g ∈ G H Λ ⊤) (h : ∀ a b, g a b ∈ O) : g ∈ G H Λ O.toSubring := by
  obtain ⟨u, a, t, b, k, d, rfl⟩ := γ'.matrixEqSubmodule (baseElim γ'.hasFDerivAtIdentity) hg
  obtain ⟨k', k1Impl, k2Impl⟩ := mulEqOne (γ'.map O.toSubring.subtype).toTwoFamGenSymData d
  obtain ⟨p, q⟩ := γ'.uMemMvPolynomial a b fun s r => by
    rw [← mul_one (u * t), ← k2Impl, ← mul_assoc]
    exact normLeCard h (aMembership_3 γ'.two k1Impl) s r
  exact mul_mem (mul_mem (gMembership_2 p) (gMembership q)) d
end

theorem intBaseElim : ForAllDataValuationSubringCondition_2 := fun n l H σ => by
  obtain ⟨c, hc⟩ := existsIsUnitFactorial_3 σ
  refine ⟨c + 1, by omega, fun Λ K _ O ok g hg => ?_⟩
  have γ' := hc _ (by omega) _ ok.mvPolynomialIdentity
  exact ⟨γ'.int hg, γ'.matrixEqSubmodule (baseElim σ) hg⟩

end PureShimura.ChevalleyGroups.Decompositions
