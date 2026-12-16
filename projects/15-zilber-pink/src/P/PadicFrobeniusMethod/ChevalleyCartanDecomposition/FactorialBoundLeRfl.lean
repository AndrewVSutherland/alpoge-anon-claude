import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.QuotientAddGroupDotProductNeg
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R] {Λ : LtImpl l} {A : Subring R} {Ψ toAffinePoint_50 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : FlipCondition n R}

theorem powIdentity_993 {B : Type} [Ring B] [Algebra R B] {p : ℕ} (hp : p.Prime) (h6Impl : 6 ≤ p) {ε : R} (e1 : ε * ε = 0) (e2 : p * ε = 0) {N : B}
    (h : N ^ 3 = 0) (Y : B) : (N + ε • Y + 1) ^ p = (N + 1) ^ p := by
  have k : ∀ m : ℕ, ∃ W, (N + ε • Y) ^ m = N ^ m + ε • W := fun m => by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨W, e⟩ := ih
      exact ⟨N ^ m * Y + W * (N + ε • Y), by rw [pow_succ, e, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, ← pow_succ, add_assoc, ← smul_add]⟩
  rw [(Commute.one_right _).add_pow, (Commute.one_right _).add_pow]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [one_pow, mul_one, mul_one]
  by_cases m0 : m = 0
  · rw [m0, pow_zero, pow_zero]
  by_cases m1 : m < p
  · obtain ⟨W, e⟩ := k m
    obtain ⟨c, f⟩ := hp.dvd_choose_self m0 m1
    rw [e, add_mul, ← nsmul_eq_mul' (ε • W), ← smul_assoc, nsmul_eq_mul, f, Nat.cast_mul (α := R), mul_right_comm, e2, zero_mul, zero_smul,
      add_zero]
  · obtain ⟨W, e⟩ := k 3
    rw [pow_eq_zero_of_le (by omega) h, pow_eq_zero_of_le (show 3 + 3 ≤ m by omega) (by
      rw [pow_add, e, h, zero_add, smul_mul_smul_comm, e1, zero_smul])]
theorem powEqMul_55 (γ : TwoFamGenSymData H R) (hi : H.wt i ≠ 0) (a : R) (k : ℕ) : x H i a ^ k = x H i (k * a) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, oneIdentity_9]
  | succ k ih => rw [pow_succ, ih, γ.addIdentity_59 hi, Nat.cast_succ, add_mul, one_mul]
theorem powEqZero_67 (γ : TwoFamGenSymData H R) (hi : H.wt i ≠ 0) (a : R) : (x H i a - 1) ^ 3 = 0 := by
  rw [show x H i a - 1 = ad H.L R (Pi.single i 1) * (a • 1 + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single i 1)) by
    rw [x, mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← pow_two, add_assoc, add_sub_cancel_left],
    (((Commute.one_right _).smul_right a).add_right ((Commute.refl _).smul_right _)).mul_pow, γ.expIdentity i hi, zero_mul]
section
variable {R' : Type} [CommRing R'] (φ : R →+* R') {S : Submonoid (FlipCondition n R)}
theorem mapMatrixMemTop_3 (h : g ∈ T H A) : φ.mapMatrix g ∈ T H ⊤ :=
  maxBound (M := (T H ⊤).comap φ.mapMatrix) (fun ν u _ _ => show φ.mapMatrix _ ∈ _ from mapMatrixEqUnits (H := H) φ ν u ▸ subringMembership_5 ν _) h
theorem StdIsUnitSepKaData.gMemS (γ : StdIsUnitSepKaData H R) (k : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → φ a = 0 → x H i a ∈ S) (h : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν) (e : φ.mapMatrix g = 1) :
    g ∈ S := by
  obtain ⟨s, nd, -, hs⟩ := mvPolynomialEqRange (H := H) (mvPolynomialInProof_3 Λ ν 0)
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.toTwoFamGenSymData.centerInvariant (addMemMvPolynomialMem Λ) nd hs ((mvPolynomialIffSubmodule γ.toTwoFamGenSymData).1 h)
  rw [mapMatrixIdentity_12 _ γ.two] at e
  have := ((γ.map φ).toTwoFamGenSymData.centerInvariant (addMemMvPolynomialMem Λ) nd hs (one_mem _)).unique ⟨fun i p => by rw [a1 i p, map_zero], e.symm⟩ ⟨fun _ _ => rfl, (valueEqZero_25 s).symm⟩
  exact lamMemPow fun i p => k i _ (vNeZero ((hs i).1 p)) ((hs i).1 p).1 (congrFun this i)
theorem StdIsUnitSepKaData.cardEqLinearMap [IsLocalRing R] [Nontrivial R'] (γ : StdIsUnitSepKaData H R) (factorialBound : SubringIsUnitCondition H R Λ) (k : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → φ a = 0 → x H i a ∈ S)
    (t : ∀ t ∈ T H ⊤, φ.mapMatrix t = 1 → t ∈ S) (h : g ∈ G H Λ ⊤) (e : φ.mapMatrix g = 1) : g ∈ S := by
  have γ' := γ.map φ
  obtain ⟨g', -, f⟩ := mulEqOne γ.toTwoFamGenSymData h
  obtain ⟨u, a1, u', a2, m, a3, rfl⟩ := factorialBound 1 g h (isUnitLead_2 f fun a b c z => (z.map φ).ne_zero
    ((existsNeZeroInjective e a b).trans (one_apply_ne fun y => by simp [y] at c)))
  have a4Impl := gMembership_11 (baseElim γ.hasFDerivAtIdentity) a3
  have b1Impl : φ.mapMatrix u ∈ mvPolynomialInProof_6 H Λ ⊤ (-1) := mapMatrixMemTop_2 φ γ.two a1
  have b2Impl : φ.mapMatrix u' ∈ mvPolynomialInProof_6 H Λ ⊤ 1 := mapMatrixMemTop_2 φ γ.two a2
  obtain ⟨v, v1, v2⟩ := invInv γ'.toTwoFamGenSymData b1Impl
  rw [map_mul, map_mul, mul_assoc] at e
  have e1 : v * 1 = φ.mapMatrix m * φ.mapMatrix u' := by rw [← e, ← mul_assoc, mul_eq_one_comm.1 v2, one_mul]
  have e2 := γ'.statement_eq_proof_type submonoidDepCondition (by rw [one_mul, mul_one, diagonalFMembershipIdentity]) (gMembership (mapMatrixMemTop_3 φ a4Impl)) (reflInProof (mapMatrixMemTop_3 φ a4Impl)) v1 b2Impl e1
  rw [← e2, mul_one, one_mul] at e1
  have e3Impl := gEqOne γ'.toTwoFamGenSymData b2Impl (e1 ▸ v1)
  rw [← e2, e3Impl, mul_one, mul_one] at e
  exact mul_mem (mul_mem (γ.gMemS φ k a1 e) (t m a4Impl e2.symm)) (γ.gMemS φ k a2 e3Impl)
end
theorem idealIff_2 {I : Ideal R} : ForAllDataStdCondition I g g' ↔ (Ideal.Quotient.mk I).mapMatrix g = (Ideal.Quotient.mk I).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun a b => Ideal.Quotient.eq.2 (h a b), fun h a b => Ideal.Quotient.eq.1 (existsNeZeroInjective h a b)⟩
theorem mapMatrixIdentity_25 (γ : StdIsUnitSepKaData H R) {R' : Type} [CommRing R'] (ψ : R →+* R') {p : ℕ} (hp : p.Prime) (h6Impl : 6 ≤ p) {ε a : R} (e1 : ψ ε * ψ ε = 0)
    (e2 : p * ψ ε = 0) (hi : H.wt i ≠ 0) (h : ForAllDataStdCondition (Ideal.span {ε}) (x H i a) g) : ψ.mapMatrix (g ^ p) = ψ.mapMatrix (x H i (p * a)) := by
  choose Y hY using fun a b => Ideal.mem_span_singleton.1 (h a b)
  have e : ψ.mapMatrix g = x H i (ψ a) - 1 + ψ ε • ψ.mapMatrix (-of Y) + 1 := by
    rw [add_right_comm, sub_add_cancel, ← mapMatrixIdentity_3 ψ γ.two]
    ext b c
    show ψ (g b c) = ψ (x H i a b c) + ψ ε * ψ (-Y b c)
    rw [← map_mul, ← map_add, mul_neg, ← hY, Matrix.sub_apply]
    congr 1; ring
  rw [map_pow, e, powIdentity_993 hp h6Impl e1 e2 (powEqZero_67 (γ.map ψ).toTwoFamGenSymData hi _), sub_add_cancel, ← mapMatrixIdentity_3 ψ γ.two, ← map_pow, powEqMul_55 γ.toTwoFamGenSymData hi]
theorem StdIsUnitSepKaData.existsIdealSpan [IsLocalRing R] (γ : StdIsUnitSepKaData H R) (factorialBound : SubringIsUnitCondition H R Λ) {p : ℕ} (hp : p.Prime) (h6Impl : 6 ≤ p) (nu : ¬IsUnit (p : R))
    {S : Submonoid (FlipCondition n R)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (j : ℕ)
    (h : ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, ForAllDataStdCondition (Ideal.span {(p : R) ^ (j + 1)}) g s) (hg : g ∈ G H Λ ⊤) :
    ∃ s ∈ S, ForAllDataStdCondition (Ideal.span {(p : R) ^ (j + 1 + 1)}) g s := by
  obtain ⟨s, s1, s2⟩ := h g hg
  obtain ⟨s', s3Impl, s4Impl⟩ := mulEqOne γ.toTwoFamGenSymData (h1 s1)
  haveI : Nontrivial (R ⧸ Ideal.span {(p : R) ^ (j + 1)}) := Ideal.Quotient.nontrivial_iff.2 fun z =>
    nu ((isUnit_pow_iff j.succ_ne_zero).1 (Ideal.span_singleton_eq_top.1 z))
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Ideal.Quotient.mk (Ideal.span {(p : R) ^ (j + 1 + 1)}) := ⟨_, rfl⟩
  have z : (p : R ⧸ _) * ψ ((p : R) ^ (j + 1)) = 0 := by
    rw [← map_natCast ψ, ← map_mul, ← pow_succ', hψ, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  suffices key : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → Ideal.Quotient.mk (Ideal.span {(p : R) ^ (j + 1)}) a = 0 →
      x H i a ∈ (S.map ψ.mapMatrix).comap ψ.mapMatrix by
    obtain ⟨r, r1, r2⟩ := γ.cardEqLinearMap _ factorialBound key (fun t a _ => ⟨t, h2 a, rfl⟩) (mul_mem s3Impl hg) (by
      rw [map_mul, idealIff_2.1 s2, ← map_mul, mul_eq_one_comm.1 s4Impl, map_one])
    exact ⟨_, mul_mem s1 r1, idealIff_2.2 (by rw [← hψ, map_mul, r2, ← map_mul, ← mul_assoc, s4Impl, one_mul])⟩
  intro i a p1 p2 p3Impl
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 p3Impl)
  obtain ⟨r, r1, r2⟩ := h _ (leSupRightMvPolynomialMem (a := p ^ j * b) p1 p2 trivial)
  refine ⟨r ^ p, pow_mem r1 p, (mapMatrixIdentity_25 γ ψ hp h6Impl ?_ z p1 r2).trans (congrArg (fun a => ψ.mapMatrix (x H i a)) (by ring))⟩
  have : ψ ((p : R) ^ (j + 1)) = ψ ((p : R) ^ j) * p := by rw [← map_natCast ψ p, ← map_mul]; exact congrArg ψ (pow_succ _ _)
  exact (congrArg (· * _) this).trans ((mul_assoc _ _ _).trans (mul_eq_zero_of_right _ z))

theorem factorialBoundLeRfl (factorialBound : NumberFieldFinrankCondition_2) : SubringAddSubgroupCondition := fun n l H σ => by
  obtain ⟨c, hc⟩ := existsIsLocalRingIsUnit factorialBound σ
  refine ⟨c + 5, by omega, fun Λ p hp k S h1 h2 h g hg j => ?_⟩
  obtain ⟨γ, b⟩ := hc c le_rfl ℤ_[p] (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    (hp.out.coprime_iff_not_dvd.2 fun z => by have := hp.out.dvd_factorial.1 z; omega)))
  have : ∀ j, ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, ForAllDataStdCondition (Ideal.span {(p : ℤ_[p]) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih => exact fun g hg => γ.existsIdealSpan (b Λ) hp.out (by omega) PadicInt.prime_p.not_unit h1 h2 j ih hg
  obtain ⟨s, a, e⟩ := this j g hg
  exact ⟨s, a, fun r t => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ j.le_succ) (e r t)⟩

end PureShimura.ChevalleyGroups.Decompositions
