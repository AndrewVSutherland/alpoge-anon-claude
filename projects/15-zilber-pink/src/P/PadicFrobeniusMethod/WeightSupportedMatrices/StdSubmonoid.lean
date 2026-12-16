import P.PadicFrobeniusMethod.WeightSupportedMatrices.TwoMatchScalars
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : LtImpl l} {A : Subring R} {Ψ toAffinePoint_50 S : Set (Fin l → ℤ)} {g t : FlipCondition n R}

variable (H R) in
structure StdIsUnitSepData : Prop extends TwoFamGenSymData H R where
  hasFDerivAtIdentity : Std H
  arithmeticActionIdentity_3 : ∀ {i j m ν}, EvalDistinctExpSymCondition H i j m ν → IsUnit (m : R)
  sep : ∃ μ, ∀ a b, H.wt a ≠ H.wt b → IsUnit ((H.wt a ⬝ᵥ μ - H.wt b ⬝ᵥ μ : ℤ) : R)
theorem gen {ι : Type} [Fintype ι] (v : ι → Fin l → ℤ) (h : ∀ i, v i ≠ 0) : ∃ μ, ∀ i, v i ⬝ᵥ μ ≠ 0 := by
  by_contra! e
  have ev : ∀ i μ, MvPolynomial.eval μ (∑ k, MvPolynomial.C (v i k) * MvPolynomial.X k) = v i ⬝ᵥ μ := by simp [dotProduct]
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 (MvPolynomial.funext
    (p := ∏ i, ∑ k, MvPolynomial.C (v i k) * MvPolynomial.X k) (q := 0) fun μ => by
      obtain ⟨i, hi⟩ := e μ
      rw [map_prod, map_zero]; exact Finset.prod_eq_zero (Finset.mem_univ i) ((ev i μ).trans hi))
  exact h i (dotProduct_self_eq_zero.1 (by rw [← ev, hi, map_zero]))
theorem EvalDistinctExpSymCondition.mEqMul (c : EvalDistinctExpSymCondition H i j m ν) : m = (H.L.c i * H.L.c j - H.L.c j * H.L.c i) i i := by
  have := congrFun₂ c.colIdentity i i
  simp only [Matrix.smul_apply, diagonal_apply_eq, c.two, smul_eq_mul] at this
  omega
theorem Std.mvPolynomialInProof_10 (σ : Std H) : ∃ c, 0 < c ∧ (∀ {i j m ν}, EvalDistinctExpSymCondition H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → StdIsUnitSepData H R := by
  obtain ⟨μ, hμ⟩ := gen (fun p : {p : Fin n × Fin n // H.wt p.1 ≠ H.wt p.2} => H.wt p.1.1 - H.wt p.1.2) fun p => sub_ne_zero.2 p.2
  obtain ⟨c, hc⟩ := Finite.exists_le fun p : Fin n × Fin n =>
    ((H.L.c p.1 * H.L.c p.2 - H.L.c p.2 * H.L.c p.1) p.1 p.1).natAbs + (H.wt p.1 ⬝ᵥ μ - H.wt p.2 ⬝ᵥ μ).natAbs
  have h1 : ∀ {i j m ν}, EvalDistinctExpSymCondition H i j m ν → m.natAbs ≤ c := fun {i j _ _} d => by
    rw [d.mEqMul]; exact le_of_add_le_left (hc (i, j))
  exact ⟨(PureShimura.isKillingDistinct H.L ℤ).det.natAbs + 3 + c, by omega, fun d => (h1 d).trans le_add_self, fun c' e R _ u =>
    ⟨σ.valuationLtOne (le_of_add_le_left e) u, σ, fun d => isUnitIdentity u d.ne ((h1 d).trans (le_of_add_le_right e)), μ, fun a b f =>
      isUnitIdentity u (by rw [← sub_dotProduct]; exact hμ ⟨(a, b), f⟩) ((le_of_add_le_right (hc (a, b))).trans (le_of_add_le_right e))⟩⟩
theorem StdIsUnitSepData.map (γ : StdIsUnitSepData H R) {R' : Type} [CommRing R'] (φ : R →+* R') : StdIsUnitSepData H R' :=
  ⟨⟨map_ofNat φ 2 ▸ γ.two.map φ, map_ofNat φ 3 ▸ γ.three.map φ, by
    rw [detIdentity_10, ← map_intCast φ, ← detIdentity_10]; exact γ.isKillingDistinct.map φ, fun i hi => by
      have := congrArg (Int.castRingHom R').mapMatrix (γ.hasFDerivAtIdentity.expIdentity i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from derivativeEqCoeff i] at this
      rw [derivativeEqCoeff]; exact this⟩, γ.hasFDerivAtIdentity, fun d => map_intCast φ _ ▸ (γ.arithmeticActionIdentity_3 d).map φ,
    γ.sep.imp fun _ h a b e => map_intCast φ _ ▸ (h a b e).map φ⟩
theorem Std.existsTop_2 (σ : Std H) (hi : H.wt i ≠ 0) : ∃ j m ν, EvalDistinctExpSymCondition H i j m ν := ⟨_, σ.arithmeticActionIdentity_3 hi (σ.topInProof i).choose_spec.1⟩

theorem submonoidSubsetClosureMem_2 (hi : H.wt i ≠ 0) (h : H.wt i ∈ Ψ) {a : R} (ha : a ∈ A) : x H i a ∈ U H A Ψ :=
  Submonoid.subset_closure ⟨i, hi, h, a, ha, rfl⟩
theorem submonoidSubsetClosureMem (ν) {u : Rˣ} (h : u.1 ∈ A) (h' : u⁻¹.1 ∈ A) : H.finrankEqSubmodule ν u ∈ T H A := Submonoid.subset_closure ⟨ν, u, h, h', rfl⟩
theorem monotoneLe {M : Submonoid (FlipCondition n R)} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, x H i a ∈ M) : U H A Ψ ≤ M :=
  Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact h i a b c d)
theorem maxBound {M : Submonoid (FlipCondition n R)} (h : ∀ ν (u : Rˣ), u.1 ∈ A → u⁻¹.1 ∈ A → H.finrankEqSubmodule ν u ∈ M) : T H A ≤ M :=
  Submonoid.closure_le.2 (by rintro _ ⟨ν, u, a, b, rfl⟩; exact h ν u a b)
theorem gMembership_5 (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ toAffinePoint_50) : U H A Ψ ≤ U H A toAffinePoint_50 := monotoneLe fun i a b _ c => submonoidSubsetClosureMem_2 a (h i a b) c
theorem gMembership : T H A ≤ G H Λ A := le_sup_left
theorem leSupRightGMembershipLe : U H A Λ ≤ G H Λ A := le_sup_right
theorem gMembership_2 : mvPolynomialInProof_6 H Λ A ν ≤ G H Λ A := (gMembership_5 fun _ _ a => a.1).trans leSupRightGMembershipLe
theorem leSupRightMvPolynomialMem (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) {a : R} (ha : a ∈ A) : x H i a ∈ G H Λ A := leSupRightGMembershipLe (submonoidSubsetClosureMem_2 hi h ha)
theorem biSupMonoComapLe {Λ' : LtImpl l} (h : Λ ≤ Λ') : G H Λ A ≤ G H Λ' A := sup_le_sup_left (gMembership_5 fun _ _ a => h a) _
theorem submonoidOneIdentity {p : FlipCondition n R → Prop} (h1 : p 1) (ht : ∀ t ∈ T H A, ∀ g ∈ G H Λ A, p g → p (t * g))
    (hx : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a ∈ A, ∀ g ∈ G H Λ A, p g → p (x H i a * g)) (hg : g ∈ G H Λ A) : p g := by
  have e : G H Λ A = Submonoid.closure (_ ∪ _) := (Submonoid.closure_union _ _).symm
  rw [e] at hg
  induction hg using Submonoid.closure_induction_left with
  | one => exact h1
  | mul_left y hy g hg ih =>
    rcases hy with hy | ⟨i, a, b, c, d, rfl⟩
    exacts [ht y (Submonoid.subset_closure hy) g (e.ge hg) ih, hx i a b c d g (e.ge hg) ih]
def submonoidInProof_6 {X : Type} [Monoid X] (M : Submonoid X) : Submonoid X where
  carrier := {g | ∃ g' ∈ M, g * g' = 1 ∧ g' * g = 1}
  one_mem' := ⟨1, one_mem _, one_mul _, one_mul _⟩
  mul_mem' := fun {a b} ⟨a', a1, a2, a3⟩ ⟨b', b1Impl, b2Impl, b3Impl⟩ => ⟨b' * a', mul_mem b1Impl a1,
    by rw [mul_assoc, ← mul_assoc b, b2Impl, one_mul, a2], by rw [mul_assoc, ← mul_assoc a', a3, one_mul, b3Impl]⟩
theorem mulEqOne_12 : T H A ≤ submonoidInProof_6 (T H A) := maxBound fun ν u a b => ⟨_, submonoidSubsetClosureMem ν (u := u⁻¹) b a, by simp [ofIsomorphicEquiv, singleIdentity_10]⟩
theorem TwoFamGenSymData.invInv (γ : TwoFamGenSymData H R) : U H A Ψ ≤ submonoidInProof_6 (U H A Ψ) := monotoneLe fun i a b c d =>
  ⟨_, submonoidSubsetClosureMem_2 a b (neg_mem d), by simp [γ.addIdentity_59 a, oneIdentity_9]⟩
theorem TwoFamGenSymData.mulEqOne (γ : TwoFamGenSymData H R) : G H Λ A ≤ submonoidInProof_6 (G H Λ A) :=
  sup_le (fun _ h => (mulEqOne_12 h).imp fun _ a => ⟨gMembership a.1, a.2⟩) fun _ h => (γ.invInv h).imp fun _ a => ⟨leSupRightGMembershipLe a.1, a.2⟩
theorem diagonalMemSubmodule (h : 0 ∈ S) (d : Fin n → R) : diagonal d ∈ submoduleInProof_7 H R S := fun _ _ a => diagonal_apply_ne _ fun e => a (by simpa [e])
theorem subMemSubmodule_7 (h : H.wt i ∈ S) (h' : H.wt i + H.wt i ∈ S) (a : R) : x H i a - 1 ∈ submoduleInProof_7 H R S := by
  rw [x, add_assoc, add_sub_cancel_left, pow_two (ad H.L R (Pi.single i 1))]
  exact add_mem (Submodule.smul_mem _ _ (singleMemSubmodule_2 h)) (Submodule.smul_mem _ _
    (mulMemSubmodule (singleMemSubmodule_2 (S := {H.wt i}) rfl) (singleMemSubmodule_2 (S := {H.wt i}) rfl) (by rintro _ rfl _ rfl; exact h')))
theorem gMemSubmodule_8 (h0 : 0 ∈ S) (h : g - 1 ∈ submoduleInProof_7 H R S) : g ∈ submoduleInProof_7 H R S := sub_add_cancel g 1 ▸ add_mem h (diagonalMemSubmodule h0 _)
variable (H R) in
def submoduleInProof_11 (C : AddSubmonoid (Fin l → ℤ)) : Submonoid (FlipCondition n R) where
  carrier := {g | MvPolynomialIsHomogeneousCondition H.L g ∧ g ∈ submoduleInProof_7 H R C}
  one_mem' := ⟨submonoidDepCondition, diagonalMemSubmodule (zero_mem C) _⟩
  mul_mem' := fun a b => ⟨a.1.mul b.1, mulMemSubmodule a.2 b.2 fun _ c _ d => add_mem c d⟩
theorem submoduleBound_15 (C) : T H A ≤ submoduleInProof_11 H R C := maxBound fun ν u _ _ => ⟨aevalSingleIdentity ν u, diagonalMemSubmodule (zero_mem C) _⟩
theorem TwoFamGenSymData.submoduleBound_7 (γ : TwoFamGenSymData H R) {C : AddSubmonoid (Fin l → ℤ)} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ C) : U H A Ψ ≤ submoduleInProof_11 H R C :=
  monotoneLe fun i a b c _ => ⟨γ.mulInverseCancelTwo a c, gMemSubmodule_8 (zero_mem C) (subMemSubmodule_7 (h i a b) (add_mem (h i a b) (h i a b)) c)⟩
theorem TwoFamGenSymData.submoduleBound_2 (γ : TwoFamGenSymData H R) : G H Λ A ≤ submoduleInProof_11 H R Λ.toAddSubmonoid := sup_le (submoduleBound_15 _) (γ.submoduleBound_7 fun _ _ a => a)
theorem TwoFamGenSymData.lieInProof_4 (γ : TwoFamGenSymData H R) (h : g ∈ G H Λ A) : Lie.IsUnitCondition H.L g :=
  let ⟨g', _, a, b⟩ := γ.mulEqOne h; ⟨⟨⟨g, g', a, b⟩, rfl⟩, (γ.submoduleBound_2 h).1⟩
theorem aMembership_3 (h2 : IsUnit (2 : A)) (h : g ∈ G H Λ A) (a b) : g a b ∈ A := by
  obtain ⟨g, -, rfl⟩ := (subringIdentity_2 A h2 Λ).ge h; exact (g a b).2
theorem mulIdentity_1154 (h : MvPolynomialIsHomogeneousCondition H.L g) (e : ∀ a, a ≠ j → g a i = 0) (a : R) : g * x H i a = x H j (g j i * a) * g := mulIdentity_286 (by
  rw [h, ← smul_mul_assoc, ← matrixMapSmulEq]
  congr 2
  ext b
  by_cases f : b = j <;> simp [f, e]) a
theorem tEqDiagonal (h : t ∈ T H A) : ∃ d, t = diagonal d :=
  (maxBound (M := MonoidHom.mrange (diagonalRingHom (Fin n) R)) (fun _ _ _ _ => ⟨_, rfl⟩) h).imp fun _ a => a.symm
theorem mulIdentity_532 (h : t ∈ T H A) (i) (a : R) : t * x H i a = x H i (t i i * a) * t :=
  mulIdentity_1154 (submoduleBound_15 ⊤ h).1 (fun b e => by obtain ⟨d, rfl⟩ := tEqDiagonal h; exact diagonal_apply_ne _ e) a
theorem TwoFamGenSymData.lamIff (γ : TwoFamGenSymData H R) : g ∈ mvPolynomialInProof_6 H Λ ⊤ ν ↔ MvPolynomialIsHomogeneousCondition H.L g ∧ g - 1 ∈ submoduleInProof_7 H R (mvPolynomialInProof_3 Λ ν 0) :=
  have := γ.aevalIdentityInl_6 (S := Λ) (ν := ν) fun _ a _ b => add_mem a b
  ⟨fun h => this.ge h, fun h => this.le h⟩

theorem StdIsUnitSepData.specIdentity_2 (γ : StdIsUnitSepData H R) (hi : H.wt i ≠ 0) (hj : H.wt j ≠ 0) (e : H.wt i + H.wt j ≠ 0) (a b : R) :
    ∃ y ∈ U H ⊤ {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j}, x H i a * x H j b = x H j b * x H i a * y := by
  obtain ⟨ν, h1, h2⟩ := γ.hasFDerivAtIdentity.mulMemOfReal hi hj e
  let S : ℕ → ℕ → Set (Fin l → ℤ) := fun s t => {v | ∃ p q : ℕ, v = (p + s) • H.wt i + (q + t) • H.wt j}
  have k : ∀ s t s' t', ∀ v ∈ S s t, ∀ w ∈ S s' t', v + w ∈ S (s + s') (t + t') := by
    rintro s t s' t' _ ⟨p, q, rfl⟩ _ ⟨p', q', rfl⟩; exact ⟨p + p', q + q', by module⟩
  have z : ∀ s t, ∀ v ∈ S s t, v ∈ S 0 0 := by rintro s t _ ⟨p, q, rfl⟩; exact ⟨p + s, q + t, rfl⟩
  have P : ∀ a : R, x H i a - 1 ∈ submoduleInProof_7 H R (S 1 0) := subMemSubmodule_7 ⟨0, 0, by module⟩ ⟨1, 0, by module⟩
  have Q : ∀ a : R, x H j a - 1 ∈ submoduleInProof_7 H R (S 0 1) := subMemSubmodule_7 ⟨0, 0, by module⟩ ⟨0, 1, by module⟩
  have o : (0 : Fin l → ℤ) ∈ S 0 0 := ⟨0, 0, by module⟩
  have e1 : x H i (-a) * x H j (-b) * (x H j b * x H i a) = 1 := by
    rw [mul_assoc, ← mul_assoc (x H j _)]; simp [γ.addIdentity_59 hi, γ.addIdentity_59 hj, oneIdentity_9]
  refine ⟨x H i (-a) * x H j (-b) * (x H i a * x H j b), gMembership_5 (fun _ _ a => a.1) ((γ.aevalIdentityInl_6 (S := S 1 1) (ν := ν)
    fun v a w b => k 1 1 0 0 v a w (z _ _ w b)).le ⟨((γ.mulInverseCancelTwo hi _).mul (γ.mulInverseCancelTwo hj _)).mul ((γ.mulInverseCancelTwo hi _).mul (γ.mulInverseCancelTwo hj _)), ?_⟩),
    by rw [← mul_assoc, mul_eq_one_comm.1 e1, one_mul]⟩
  rw [← e1, ← mul_sub, show x H i a * x H j b - x H j b * x H i a =
    (x H i a - 1) * (x H j b - 1) - (x H j b - 1) * (x H i a - 1) by noncomm_ring]
  refine monotoneInProof_6 (mulMemSubmodule (mulMemSubmodule (gMemSubmodule_8 o (monotoneInProof_6 (P _) (z _ _))) (gMemSubmodule_8 o (monotoneInProof_6 (Q _) (z _ _))) (k 0 0 0 0))
    (sub_mem (mulMemSubmodule (P a) (Q b) (k 1 0 0 1)) (mulMemSubmodule (Q b) (P a) (k 0 1 1 0))) (k 0 0 1 1)) fun v h => ⟨h, ?_⟩
  obtain ⟨p, q, rfl⟩ := h
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_zero]
  positivity
theorem valuationIdentityIdentity_5 (h2 : IsUnit (2 : R)) : H.K A = G H ⊤ A := by
  rw [G, T, U, ← Submonoid.closure_union, SingleSubmoduleSpanCoprimeData.K]
  refine congrArg _ (Set.ext fun g => or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨i, a, b, c, h, d, rfl⟩
    exact ⟨i, a, trivial, b, c, by rw [x, ← h2.mul_left_cancel (d.trans (Ring.mul_inverse_cancel _ h2).symm)]⟩
  · rintro ⟨i, a, -, b, c, rfl⟩
    exact ⟨i, a, b, c, _, Ring.mul_inverse_cancel _ h2, rfl⟩

theorem genSubmodule : MvPolynomialCardCondition := fun n l H σ => by
  obtain ⟨c, c0, c1, c2⟩ := σ.mvPolynomialInProof_10
  refine ⟨c, c0, fun Λ R _ A ok => ?_⟩
  have γ := c2 c le_rfl _ ok.mvPolynomialIdentity
  have γ' := c2 c le_rfl _ ok.unit'
  refine ⟨valuationIdentityIdentity_5 γ'.two, fun g h => ⟨γ'.lieInProof_4 h, aMembership_3 γ.two h, (γ'.mulEqOne h).imp fun _ a => ⟨a.1, a.2.1⟩⟩, fun i hi =>
    ⟨γ'.addIdentity_59 hi, (σ.topInProof i).imp fun _ a => a.1, fun ν u a => mulEqPow_4 ν u i a, fun j hj => ⟨fun e a ha b hb => ?_, fun e => ?_⟩⟩⟩
  · obtain ⟨y, h1, h2⟩ := γ.specIdentity_2 hi hj e ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨_, (subringIdentity_8 A γ.two _).le ⟨y, h1, rfl⟩, ?_⟩
    have := congrArg A.subtype.mapMatrix h2
    simp only [map_mul, mapMatrixIdentity_3 _ γ.two] at this
    exact this
  · obtain ⟨m, ν, d⟩ := σ.arithmeticActionIdentity_3 hi e
    exact ⟨m, ν, Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 d.ne) (c1 d))), d.two,
      d.ackMembership γ'.toTwoFamGenSymData (γ'.arithmeticActionIdentity_3 d)⟩

theorem smulIdentity (z : ℤ) (ν) (u : Rˣ) : H.finrankEqSubmodule (z • ν) u = H.finrankEqSubmodule ν (u ^ z) := by
  simp only [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, dotProduct_smul, smul_eq_mul, _root_.zpow_mul]
theorem univIdentitySupIdentityEq (ν) (u : Rˣ) (c : ℕ) : H.finrankEqSubmodule ν u ^ c = H.finrankEqSubmodule ν (u ^ c) := by
  induction c with
  | zero => simp [singleIdentity_10]
  | succ c ih => rw [pow_succ, ih, ofIsomorphicEquiv, pow_succ]
theorem StdIsUnitSepData.topMembership_4 (γ : StdIsUnitSepData H R) (c : EvalDistinctExpSymCondition H i j m ν) (hi : H.wt i ∈ Ψ) (hj : H.wt j ∈ Ψ) (u : Rˣ) : H.finrankEqSubmodule ν u ∈ U H ⊤ Ψ := by
  obtain ⟨w, hw⟩ := (γ.arithmeticActionIdentity_3 c).exists_right_inv
  have := c.ackMembership γ.toTwoFamGenSymData (γ.arithmeticActionIdentity_3 c) (w * (2 * u - 2)) 1 u (by rw [← mul_assoc, hw]; ring)
  generalize w * (2 * u - 2) = a at this
  rw [show H.finrankEqSubmodule ν u = x H j (-(1 * u⁻¹.1)) * (x H i a * x H j 1) * x H i (-(a * u⁻¹.1)) by
    simp only [this, ← mul_assoc, γ.addIdentity_59 c.valueNeZero_32]; simp [mul_assoc, γ.addIdentity_59 c.differentiableAtGtIntegral, oneIdentity_9]]
  exact mul_mem (mul_mem (submonoidSubsetClosureMem_2 c.valueNeZero_32 hj trivial) (mul_mem (submonoidSubsetClosureMem_2 c.differentiableAtGtIntegral hi trivial) (submonoidSubsetClosureMem_2 c.valueNeZero_32 hj trivial))) (submonoidSubsetClosureMem_2 c.differentiableAtGtIntegral hi trivial)
theorem Std.detNeSingle (σ : Std H) : ∃ V : Matrix (Fin l) (Fin l) ℤ, V.det ≠ 0 ∧
    ∀ k, ∃ i j m, H.wt i = Pi.single k 1 ∧ EvalDistinctExpSymCondition H i j m (V k) := by
  choose s hs using σ.base.1
  choose j m V c using fun k => σ.existsTop_2 (i := s k) (by simp [hs])
  refine ⟨of V, fun e => ?_, fun k => ⟨_, _, _, hs k, c k⟩⟩
  obtain ⟨v, v0, hvImpl⟩ := exists_vecMul_eq_zero_iff.2 e
  refine v0 (funext fun k => mul_left_cancel₀ (c k).aIdentity.ne' ?_)
  have : ∑ k', v k' * (2 * ∑ a, H.wt a ⬝ᵥ V k' * H.wt a k) = 2 * ∑ a, H.wt a ⬝ᵥ (v ᵥ* of V) * H.wt a k := by
    simp only [vecMul_eq_sum, dotProduct_sum, dotProduct_smul, Finset.mul_sum, Finset.sum_mul, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by show _ = 2 * (_ * _ ⬝ᵥ V _ * _); ring
  simp only [(c _).form, hs, hvImpl] at this
  simpa [Pi.single_apply, mul_comm] using this
theorem mvPolynomialLeMulOfPosRight : MonotoneCharZeroCondition := fun n l H σ => by
  obtain ⟨c, c0, -, c2⟩ := σ.mvPolynomialInProof_10
  obtain ⟨V, v0, hV⟩ := σ.detNeSingle
  have c3Impl := Nat.le_mul_of_pos_right c (Int.natAbs_pos.2 v0)
  refine ⟨_, c0.trans_le c3Impl, fun _ R _ A ok => ?_⟩
  have γ := c2 _ c3Impl _ ok.mvPolynomialIdentity
  have γ' := c2 _ c3Impl _ ok.unit'
  refine ⟨fun g hg => submonoidOneIdentity (p := fun g => ∃ t ∈ T H A, ∃ e ∈ U H A Set.univ, g = t * e) ⟨1, one_mem _, 1, one_mem _, by simp⟩
    ?_ ?_ ((valuationIdentityIdentity_5 γ'.two).le hg), fun t ht => ?_⟩
  · rintro t ht _ - ⟨t', a, e, b, rfl⟩
    exact ⟨_, mul_mem ht a, e, b, (mul_assoc _ _ _).symm⟩
  · rintro i hi - a ha _ - ⟨t, b, e, d, rfl⟩
    obtain ⟨t', t1, t2, t3Impl⟩ := mulEqOne_12 b
    refine ⟨t, b, _, mul_mem (submonoidSubsetClosureMem_2 (Ψ := Set.univ) hi trivial (mul_mem (aMembership_3 γ.two (gMembership (Λ := ⊤) t1) i i) ha)) d, ?_⟩
    rw [← one_mul (x H i a), ← t2, mul_assoc t, mulIdentity_532 t1, mul_assoc, mul_assoc, ← mul_assoc t', t3Impl, one_mul]
  obtain ⟨t, h, rfl⟩ := (subringIdentity_15 A).ge ht
  refine (subringIdentity_8 A γ.two _).le ⟨_, ?_, map_pow _ t _⟩
  clear ht
  induction h using Submonoid.closure_induction with
  | one => rw [one_pow]; exact one_mem _
  | mul a b ha hb h1 h2 =>
    obtain ⟨a, rfl⟩ := tEqDiagonal ha
    obtain ⟨b, rfl⟩ := tEqDiagonal hb
    rw [(commute_diagonal a b).mul_pow]; exact mul_mem h1 h2
  | mem t h =>
    obtain ⟨ν, u, -, -, rfl⟩ := h
    obtain ⟨e, he⟩ : V.det ∣ (V.det.natAbs : ℤ) := Int.dvd_natAbs.2 dvd_rfl
    rw [univIdentitySupIdentityEq, pow_mul, ← zpow_natCast, he, mul_comm, _root_.zpow_mul, ← smulIdentity, ← vecMul_one ν, ← vecMul_smul, ← adjugate_mul,
      ← vecMul_vecMul, vecMul_eq_sum]
    generalize (u ^ c) ^ e = z
    refine Finset.sum_induction _ (fun ν => H.finrankEqSubmodule ν z ∈ U H ⊤ Set.univ) (fun a b c d => by rw [← singleEqMul]; exact mul_mem c d)
      (by simp [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule]) fun k _ => ?_
    obtain ⟨i, j, m, -, d⟩ := hV k
    rw [smulIdentity]; exact γ.topMembership_4 (Ψ := Set.univ) d trivial trivial _

end PureShimura.ChevalleyGroups
