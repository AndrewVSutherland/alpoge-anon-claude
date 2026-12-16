import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToSubringSubtype
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.Decompositions
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R] {Λ : LtImpl l} {A : Subring R} {Ψ toAffinePoint_50 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : FlipCondition n R}

open IsLocalRing
variable (H Λ R) in
def SubringIsUnitCondition : Prop := ∀ ν, ∀ g ∈ G H Λ (⊤ : Subring R), IsUnit (lead H ν g) →
  ∃ u ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring R) (-ν), ∃ u' ∈ mvPolynomialInProof_6 H Λ (⊤ : Subring R) ν, ∃ m ∈ G H (evalGt Λ ν) (⊤ : Subring R), g = u * m * u'
theorem subringInProof_78 {c : ℕ} (h : IsUnit (c.factorial : R)) : SubringLamCondition c (⊤ : Subring R) := let ⟨b, hb⟩ := h.exists_left_inv; ⟨b, trivial, hb⟩
theorem isUnitFactorial {c c' : ℕ} (h : c ≤ c') (u : IsUnit (c'.factorial : R)) : IsUnit (c.factorial : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) u
theorem existsIsLocalRingIsUnit (factorialBound : NumberFieldFinrankCondition_2) (σ : Std H) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R] [IsLocalRing R],
    IsUnit (c.factorial : R) → StdIsUnitSepKaData H R ∧ ∀ Λ, SubringIsUnitCondition H R Λ := by
  obtain ⟨c1, h1⟩ := existsIsUnitFactorial_3 σ
  obtain ⟨c2, -, h2⟩ := factorialBound n l H σ
  refine ⟨c1 + c2, fun c hc R _ _ u => ?_⟩
  have γ := h1 c (by omega) R u
  refine ⟨γ, fun Λ ν g hg => (h2 Λ R (subringInProof_78 (isUnitFactorial (by omega) u)) ν g ⟨?_, logBoundDiagonal γ.toTwoFamGenSymData hg⟩).2 inferInstance hg⟩
  obtain ⟨g', -, e⟩ := mulEqOne γ.toTwoFamGenSymData hg
  exact ⟨⟨g, g', e, mul_eq_one_comm.1 e⟩, rfl⟩
theorem isUnitLead_2 [IsLocalRing R] (e : g * g' = 1) (h : ∀ a b, (H.wt a - H.wt b) ⬝ᵥ ν < 0 → ¬IsUnit (g a b)) : IsUnit (lead H ν g) := by
  have d := twoBlockTriangular_det ((residue R).mapMatrix g) (fun a => 0 ≤ H.wt a ⬝ᵥ ν) fun a p b q =>
    (residue_eq_zero_iff _).2 (h a b (by
      have p' : ¬0 ≤ H.wt a ⬝ᵥ ν := p
      have q' : 0 ≤ H.wt b ⬝ᵥ ν := q
      rw [sub_dotProduct]; omega))
  have u : IsUnit ((residue R).mapMatrix g).det := by rw [← RingHom.map_det]; exact (isUnit_det_of_right_inverse e).map _
  rw [d] at u
  refine (residue_ne_zero_iff_isUnit _).1 ?_
  rw [lead, RingHom.map_det]
  exact (isUnit_of_mul_isUnit_left u).ne_zero
theorem valueEqZero_978 (γ : TwoFamGenSymData H R) (h : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν) {a b} (e : a ≠ b) (f : (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0) : g a b = 0 := by
  have := ((mvPolynomialIffSubmodule γ).1 h).2 a b fun z => f.not_gt z.2
  rwa [Matrix.sub_apply, one_apply_ne e, sub_zero] at this
theorem gMemMvPolynomial_2 (h : g ∈ mvPolynomialInProof_6 H Λ A ν) : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν :=
  submonoidClosureLe (P := (· ∈ mvPolynomialInProof_6 H Λ ⊤ ν)) (one_mem _) (fun _ _ b _ _ => mvPolynomialMembership_7 b.1 b.2 trivial) (fun _ _ => mul_mem) h
theorem subalgebraIff {v} : v ∈ evalGt Λ ν ↔ v ∈ Λ ∧ v ⬝ᵥ ν = 0 := Iff.rfl
theorem gMembership_11 (r : subringPadicAlgCl H Λ ν) (h : g ∈ G H (evalGt Λ ν) A) : g ∈ T H A :=
  submonoidOneIdentity (Λ := evalGt Λ ν) (P := (· ∈ T H A)) (fun u a => coeffIff.2 ⟨u, a, rfl⟩)
    (fun i a b _ _ => (r i a (subalgebraIff.1 b).1 (subalgebraIff.1 b).2).elim) (fun _ _ => mul_mem) h
theorem StdIsUnitSepKaData.rangeFilterEqMul_4 [IsLocalRing R] (γ : StdIsUnitSepKaData H R) (factorialBound : SubringIsUnitCondition H R Λ) (hμ : subringPadicAlgCl H Λ μ) (hν : subringPadicAlgCl H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ mvPolynomialInProof_6 H Λ ⊤ μ, ∃ s ∈ rangeFilter H Λ ⊤, ∃ v ∈ mvPolynomialInProof_6 H Λ ⊤ (-ν), ∃ t ∈ T H ⊤, ∃ v' ∈ mvPolynomialInProof_6 H Λ ⊤ ν, g = u * s * (v * t * v') := by
  obtain ⟨u, a, s, b, y, ⟨y1Impl, y2⟩, rfl⟩ := γ.rangeFilterEqMul_3 hμ hν (J := {y | y ∈ G H Λ ⊤ ∧ (residue R).mapMatrix y ∈ mvPolynomialInProof_6 H Λ ⊤ ν})
    ⟨one_mem _, by rw [map_one]; exact one_mem _⟩ (fun i a p q r y hy => ⟨mul_mem (leSupRightMvPolynomialMem p q trivial) hy.1, by
      rw [map_mul, mapMatrixIdentity_3 _ γ.two]
      refine r.elim (fun r => mul_mem (mvPolynomialMembership_7 q r trivial) hy.2) fun r => ?_
      rw [(residue_eq_zero_iff _).2 r, oneIdentity_9, one_mul]; exact hy.2⟩) hg
  obtain ⟨y', -, e⟩ := mulEqOne γ.toTwoFamGenSymData y1Impl
  obtain ⟨v, v1, v', v2, t, t1, rfl⟩ := factorialBound ν y y1Impl (isUnitLead_2 e fun a b f => (residue_eq_zero_iff _).1
    (valueEqZero_978 (γ.map (residue R)).toTwoFamGenSymData y2 (fun z => by simp [z] at f) f.le))
  exact ⟨u, a, s, b, v, v1, t, gMembership_11 hν t1, v', v2, rfl⟩
section
variable (h2 : IsUnit (2 : A)) {M : FlipCondition n A}
include h2
theorem subtypeMemMvPolynomial (h : M ∈ mvPolynomialInProof_6 H Λ ⊤ ν) : A.subtype.mapMatrix M ∈ mvPolynomialInProof_6 H Λ A ν := (subringIdentity_8 A h2 _).le ⟨M, h, rfl⟩
theorem generalLinearGroupMembership (h : M ∈ G H Λ ⊤) : A.subtype.mapMatrix M ∈ G H Λ A := (subringIdentity_2 A h2 _).le ⟨M, h, rfl⟩
theorem subtypeMemRangeFilter (h : M ∈ rangeFilter H Λ ⊤) : A.subtype.mapMatrix M ∈ rangeFilter H Λ A :=
  let ⟨a, w, b, c⟩ := h; ⟨generalLinearGroupMembership h2 a, w, fun s t f => congrArg Subtype.val (b s t f), c⟩
theorem gEqSubtype (h : g ∈ G H Λ A) : ∃ M ∈ G H Λ (⊤ : Subring A), g = A.subtype.mapMatrix M :=
  let ⟨M, a, b⟩ := (subringIdentity_2 A h2 Λ).ge h; ⟨M, a, b.symm⟩
end
section
variable [IsLocalRing A] (γ : StdIsUnitSepKaData H A) (factorialBound : SubringIsUnitCondition H A Λ)
include γ factorialBound
theorem StdIsUnitSepKaData.rangeFilterEqMul_2 (hμ : subringPadicAlgCl H Λ μ) (hν : subringPadicAlgCl H Λ ν) (hg : g ∈ G H Λ A) :
    ∃ u ∈ mvPolynomialInProof_6 H Λ A μ, ∃ s ∈ rangeFilter H Λ A, ∃ v ∈ mvPolynomialInProof_6 H Λ A (-ν), ∃ t ∈ T H A, ∃ v' ∈ mvPolynomialInProof_6 H Λ A ν, g = u * s * (v * t * v') := by
  obtain ⟨M, a, rfl⟩ := gEqSubtype γ.two hg
  obtain ⟨u, a1, s, a2, v, a3, t, a4Impl, v', ackBound_2, rfl⟩ := γ.rangeFilterEqMul_4 factorialBound hμ hν a
  exact ⟨_, subtypeMemMvPolynomial γ.two a1, _, subtypeMemRangeFilter γ.two a2, _, subtypeMemMvPolynomial γ.two a3, A.subtype.mapMatrix t, (subringIdentity_15 A).le ⟨t, a4Impl, rfl⟩, _,
    subtypeMemMvPolynomial γ.two ackBound_2, by simp only [map_mul]⟩
theorem StdIsUnitSepKaData.evalIffAeval (hg : g ∈ G H Λ A) (h : ∀ a b, (H.wt a - H.wt b) ⬝ᵥ ν < 0 → ∀ r ∈ A, g a b * r ≠ 1) :
    ∃ u ∈ mvPolynomialInProof_6 H Λ A (-ν), ∃ m ∈ G H (evalGt Λ ν) A, ∃ u' ∈ mvPolynomialInProof_6 H Λ A ν, g = u * m * u' := by
  obtain ⟨M, a, rfl⟩ := gEqSubtype γ.two hg
  obtain ⟨M', -, e⟩ := mulEqOne γ.toTwoFamGenSymData a
  obtain ⟨v, v1, v', v2, t, t1, rfl⟩ := factorialBound ν M a (isUnitLead_2 e fun a b f z => let ⟨r, r1, r2⟩ := mulEqOne_25 z; h a b f r r1 r2)
  exact ⟨_, subtypeMemMvPolynomial γ.two v1, _, generalLinearGroupMembership γ.two t1, _, subtypeMemMvPolynomial γ.two v2, by simp only [map_mul]⟩
end

variable {ϖ : Rˣ} {r : ℤ}
theorem powMemA (h : ϖ.1 ∈ A) (hr : 0 ≤ r) : (ϖ ^ r).1 ∈ A := by
  lift r to ℕ using hr; rw [_root_.zpow_natCast, Units.val_pow_eq_pow_val]; exact pow_mem h _
theorem iffSubmoduleIffIntermediateField (h : ϖ.1 ∈ A) (h' : ϖ⁻¹.1 ∉ A) : (ϖ ^ r).1 ∈ A ↔ 0 ≤ r := ⟨fun a => by_contra fun f => h' (by
  have := mul_mem a (powMemA h (r := -r - 1) (by omega))
  rwa [← Units.val_mul, ← _root_.zpow_add, show r + (-r - 1) = -1 by ring, _root_.zpow_neg_one] at this), powMemA h⟩
theorem powIdentity_13 (ν) (ϖ : Rˣ) : H.finrankEqSubmodule ν ϖ * H.finrankEqSubmodule (-ν) ϖ = 1 := by rw [singleEqMul, add_neg_cancel]; simp [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule]
theorem subringMembership_5 (ν) (ϖ : Rˣ) : H.finrankEqSubmodule ν ϖ ∈ T H (⊤ : Subring R) := logBoundIdentity_2 (H := H) ν ϖ ▸ logBoundMemSubring _
theorem ProjectiveVarietiesCondition.finrankEqSubmodule {w : diagonalFMembershipDiagonal l} (h : ProjectiveVarietiesCondition H w g) (e : ∀ v, w v ⬝ᵥ μ = v ⬝ᵥ ν) (ϖ : Rˣ) : g * H.finrankEqSubmodule ν ϖ = H.finrankEqSubmodule μ ϖ * g := Matrix.ext fun a b => by
  rw [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a = w (H.wt b)
  · rw [f, e, mul_comm]
  · rw [h a b f, zero_mul, mul_zero]
theorem mulIdentity_231 (h : g ∈ G H Λ A) (k : ∀ v ∈ Λ, v ⬝ᵥ ν = 0) (ϖ : Rˣ) : g * H.finrankEqSubmodule ν ϖ = H.finrankEqSubmodule ν ϖ * g := Matrix.ext fun a b => by
  rw [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a - H.wt b ∈ Λ
  · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (k _ f)), mul_comm]
  · rw [gMemSubmodule h a b f, zero_mul, mul_zero]
theorem evalIdentity_3 (w : diagonalFMembershipDiagonal l) (ν : Fin l → ℤ) : ∃ μ, ∀ v, w v ⬝ᵥ μ = v ⬝ᵥ ν := by
  refine ⟨fun k => w.symm (Pi.single k 1) ⬝ᵥ ν, fun v => ?_⟩
  conv_rhs => rw [← w.symm_apply_apply v, pi_eq_sum_univ' (w v), map_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_dotProduct, smul_eq_mul]
variable (H Λ A) in
def unpairPair (a b : FlipCondition n R) : Prop := ∃ k ∈ G H Λ A, a = b * k
variable {a b c : FlipCondition n R}
theorem unpairPair.rfl : unpairPair H Λ A a a := ⟨1, one_mem _, (mul_one _).symm⟩
theorem unpairPair.of_eqImpl (h : a = b) : unpairPair H Λ A a b := h ▸ .rfl
theorem unpairPair.trans (h : unpairPair H Λ A a b) (h' : unpairPair H Λ A b c) : unpairPair H Λ A a c :=
  let ⟨_, p, q⟩ := h; let ⟨_, p', q'⟩ := h'; ⟨_, mul_mem p' p, by rw [q, q', mul_assoc]⟩
theorem unpairPair.symm (h : unpairPair H Λ A a b) (γ : TwoFamGenSymData H R) : unpairPair H Λ A b a :=
  let ⟨_, p, q⟩ := h; let ⟨k, p', q'⟩ := mulEqOne γ p; ⟨k, p', by rw [q, mul_assoc, q', mul_one]⟩
theorem unpairPair.mul (h : unpairPair H Λ A a b) (c : FlipCondition n R) : unpairPair H Λ A (c * a) (c * b) := let ⟨k, p, q⟩ := h; ⟨k, p, by rw [q, mul_assoc]⟩
theorem submoduleZMod_26 (h : ϖ.1 ∈ A) (hg : g ∈ U H A Ψ) (k : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0) :
    unpairPair H Λ A (g * H.finrankEqSubmodule ν ϖ) (H.finrankEqSubmodule ν ϖ) := by
  obtain ⟨y, y1Impl, y2⟩ := mulIdentity_418 (g := H.finrankEqSubmodule (-ν) ϖ) (G H Λ A) (fun i p q s t => ⟨_, leSupRightMvPolynomialMem p (k i p q).1 (mul_mem (powMemA h (by
    have := (k i p q).2; rw [dotProduct_neg]; omega)) t), mulEqPow_4 _ _ i s⟩) hg
  exact ⟨y, y1Impl, by rw [← one_mul g, ← powIdentity_13 (H := H) ν ϖ, mul_assoc _ _ g, y2, mul_assoc, mul_assoc, mul_eq_one_comm.1 (powIdentity_13 ν ϖ), mul_one]⟩
theorem unpairPair_3 (hg : g ∈ T H A) : unpairPair H Λ A (g * H.finrankEqSubmodule ν ϖ) (H.finrankEqSubmodule ν ϖ) := ⟨g, gMembership hg, (reflInProof hg).finrankEqSubmodule (fun _ => _root_.rfl) ϖ⟩
theorem StdIsUnitSepKaData.existsTwo (γ : StdIsUnitSepKaData H A) (c : EvalDistinctExpSymCondition H i j m ν) (hm : IsUnit (m : A)) : ∃ b ∈ A, ProjectiveVarietiesCondition H (ratFuncEqTop _ ν c.two) (x H i 1 * x H j b * x H i 1) := by
  obtain ⟨p, hp, up⟩ := mulMemOfReal γ.toTwoFamGenSymData hm
  obtain ⟨r, r1, r2⟩ := mulEqOne_25 up
  have addBound : A.subtype p * r = 1 := r2
  exact ⟨-r, neg_mem r1, twoInProof_4 (γ.map A.subtype).toTwoFamGenSymData c (p := A.subtype p)
    (by simpa only [map_mul, map_ofNat, map_intCast] using congrArg A.subtype hp) (by linear_combination -addBound)⟩

end PureShimura.ChevalleyGroups.Decompositions
