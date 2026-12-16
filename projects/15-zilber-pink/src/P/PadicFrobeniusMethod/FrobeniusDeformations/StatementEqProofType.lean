import P.PadicFrobeniusMethod.WeightSupportedMatrices.CoprimeInvEqRightInv
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPolynomialPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.X
open Matrix Dt K FrobeniusMatrices IsLocalRing
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates Over MvPolynomialIsHomogeneousCondition_4)
open SubgroupZModCondition (isAlgebraicIff)

abbrev MulIdentityMvPolynomialCondition := ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → Prop
abbrev subringInProof_10 (P : MulIdentityMvPolynomialCondition) : Prop := SubgroupTopCondition_2 fun e _ => P e
theorem subringInProof_10.depGt {P Q : MulIdentityMvPolynomialCondition} (a : subringInProof_10 P) (b : subringInProof_10 Q) : subringInProof_10 fun e => P e ∧ Q e := fun D C g s =>
  let ⟨c, h, u⟩ := a D C g s; let ⟨c', _, v⟩ := b D C g s
  ⟨c + c', by omega, fun p _ e t l => ⟨u p e t (by omega), v p e t (by omega)⟩⟩
theorem subringInProof_10.mono {P Q : MulIdentityMvPolynomialCondition} (a : subringInProof_10 P) (h : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : padicAlgCl D C p), P e → Q e) : subringInProof_10 Q :=
  fun D C g s => let ⟨c, h0, u⟩ := a D C g s; ⟨c, h0, fun p _ e t l => h e (u p e t l)⟩
theorem subringGt_3 : subringInProof_10 fun {_ _ p _} _ => 3 < p := fun _ _ _ _ => ⟨3, three_pos, fun _ _ _ _ l => l⟩
section
variable {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B] {I J : Ideal A} {x y z : R →+* A}
theorem subSelfZeroMem : distLeAdd I x x := fun f => (sub_self (x f)).symm ▸ I.zero_mem
theorem negSubNegMem (h : distLeAdd I x y) : distLeAdd I y x := fun f => neg_sub (y f) (x f) ▸ I.neg_mem (h f)
theorem matrixInProof_85 (h : distLeAdd I x y) (k : distLeAdd I y z) : distLeAdd I x z := fun f => sub_add_sub_cancel (z f) (y f) (x f) ▸ I.add_mem (k f) (h f)
theorem idealComap (h : distLeAdd I x y) (η : R' →+* R) : distLeAdd I (x.comp η) (y.comp η) := fun f => h (η f)
theorem ringHomMapDetGt (h : distLeAdd I x y) (β : A →+* B) {J : Ideal B} (l : I ≤ J.comap β) : distLeAdd J (β.comp x) (β.comp y) := fun f =>
  map_sub β (y f) (x f) ▸ l (h f)
theorem idealLeComap {a : A} (β : A →+* B) {J : Ideal B} (h : β a ∈ J) : Ideal.span {a} ≤ J.comap β := (Ideal.span_singleton_le_iff_mem _).2 h
theorem idealBound_15 {p : ℕ} (β : A →+* B) : Ideal.span {(p : A)} ≤ (Ideal.span {(p : B)}).comap β :=
  idealLeComap β (map_natCast β p ▸ Ideal.mem_span_singleton_self _)
end
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ}
theorem valuationBound (e : Loc p) (a : e.w.V) : a ∈ maximalIdeal e.w.V ↔ e.v.ν a.1 < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← not_le, not_iff_not]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, h⟩ := h.exists_right_inv
    have := congrArg (fun z : e.w.V => e.v.ν z.1) h
    simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
    exact this ▸ mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.valuationLePow_2 _).1 u.2)
  · exact .of_mul_eq_one ⟨a.1⁻¹, (e.valuationLePow_2 _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩
      (Subtype.ext (mul_inv_cancel₀ (e.v.ν.pos_iff.1 (one_pos.trans_le h))))
theorem finsuppLeN (s : submoduleInProof_7) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega
theorem matrixIff_15 (s : submoduleInProof_7) {A : Type} [CommRing A] {g : FlipCondition s.s.N A} : matrixInProof_3.AddSubgroupMonoEqZeroOfNegEqZeroOf g ↔ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ g := forall₂_congr fun i j =>
  imp_congr_left (by have := s.hH.2.2 i; have := s.hH.2.2 j; rw [Fin.lt_def]; omega)
theorem injectiveInProof_4 (e : Loc p) : Function.Injective e.ι := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun v : e.w.V => v.1) h))
theorem mvPolynomialBound (e : Loc p) (k : FlipCondition e.s.N e.W) : e.C (k.map e.W.subtype) = (k.map e.ι).map e.w.V.subtype := rfl
theorem polynomialNatAbs (e : Loc p) (g h : FlipCondition e.s.N e.K) : e.C (g * h) = e.C g * e.C h := Matrix.map_mul
theorem subtypeIdentity_5 (e : Loc p) (k : FlipCondition e.s.N e.W) : (k.map e.toRingHomSubtype).map e.W.subtype = (k.map e.W.subtype).map e.σ := rfl
variable {L L' M d d' : ℕ} {α β : FlipCondition D.n ℚ} {y y' : MatrixMvPolynomialCondition D.n ℝ} {γ : memPts D.n}
theorem matrixInProof_272 {v : matrixInProof_3.valuationSubringInProof p} {j} (h : MvPolynomialIsHomogeneousCondition_4 v 𝒞 y) : matrixInProof_3.submoduleAddSubmonoid v 𝒞 M j y y := let ⟨i, c⟩ := h; ⟨i, c, c, fun _ _ _ => by simp⟩
theorem matrixInProof_187 {v : matrixInProof_3.valuationSubringInProof p} {j} (h : matrixInProof_3.submoduleAddSubmonoid v 𝒞 M j y y') : matrixInProof_3.submoduleAddSubmonoid v 𝒞 M j y' y :=
  let ⟨i, a, b, c⟩ := h; ⟨i, b, a, fun f u w => (Valuation.map_sub_swap _ _ _).trans_lt (c f u w)⟩
theorem matrixZModEqOne {s : matrixInProof_3.DepTauCardDepData} {E} (h : matrixInProof_3.Frame s y E) : ∃ S : Matrix (Fin D.n) (Fin s.N) ℂ, E * S = 1 := by
  obtain ⟨g, k⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq (h.1.trans (by simp)))
  exact ⟨LinearMap.toMatrix' g, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact k)⟩
theorem mulEqOne_7 (h : DenEqvCondition D D d α) : idealEqFinrank α * idealEqFinrank α⁻¹ = 1 := by rw [← castEqMatrix, mulEqOne_3 h, singleIdentity_4]
theorem mulEqOne_15 (h : DenEqvCondition D D d α) : idealEqFinrank α⁻¹ * idealEqFinrank α = 1 := mul_eq_one_comm.1 (mulEqOne_7 h)
theorem eIdentity_10 {m : ℕ} {E E' : Matrix (Fin m) (Fin D.n) ℂ} (h : DenEqvCondition D D d α) (k : E * idealEqFinrank α = E' * idealEqFinrank α) : E = E' := by
  simpa only [Matrix.mul_assoc, mulEqOne_7 h, Matrix.mul_one] using congrArg (fun M : Matrix (Fin m) (Fin D.n) ℂ => M * idealEqFinrank α⁻¹) k
theorem yIdentity_18 (h : DenEqvCondition D D d α) : algebraicIndependentEqZero α⁻¹ (algebraicIndependentEqZero α y) = y := by rw [← mulIdentity_6, mulEqOne_2 h, adjoinIff]
theorem mulOneInProof_3 (h : DenEqvCondition D D d α) (k : 0 < d') : DenEqvCondition D D (d * d') α := mul_one α ▸ mulApplyOfRealAdd h (mulOneMatrix k)
theorem mulIdentity_1475 (h : D.Hom D α) : idealEqFinrank α * D.ofRealIdentity_2 y = D.ofRealIdentity_2 (algebraicIndependentEqZero α y) * idealEqFinrank α := by
  have k : ∀ v, idealEqFinrank α * ad D.L ℂ v = ad D.L ℂ (idealEqFinrank α *ᵥ v) * idealEqFinrank α := fun v => by
    have a : ∀ x : MatrixMvPolynomialCondition D.n ℚ, idealEqFinrank (ad D.L ℚ x) = ad D.L ℂ fun i => x i := fun x => by ext; simp [ad, Matrix.sum_apply]
    conv_lhs => rw [pi_eq_sum_univ' v]
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp only [mulVec_sum, L.sumIdentity_2, mulVec_smul, L.matrixMapSmulEq, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg idealEqFinrank (h.1 (Pi.single i 1))
    rw [castEqMatrix, castEqMatrix, a, a] at this
    convert this using 3 <;> ext j <;> simp [Pi.single_apply, apply_ite]
  rw [Dt.ofRealIdentity_2, k]
  congr 2; ext i; simp [comapIdentity, algebraicIndependentEqZero, mulVec, dotProduct]
theorem matrixInProof_416 (s : submoduleInProof_7) {E E'} {Γ : FlipCondition s.s.N ℂ} {c : ℂ} (f : matrixInProof_3.Frame s.s y E) (f' : matrixInProof_3.Frame s.s (algebraicIndependentEqZero α y) E') (h : D.Hom D α)
    (k : c • (E' * idealEqFinrank α) = Γ * E) : matrixInProof_3.AddSubgroupMonoEqZeroOfNegEqZeroOf Γ := by
  obtain ⟨S, hS⟩ := matrixZModEqOne f
  obtain ⟨S', hS'⟩ := matrixZModEqOne f'
  let Q : FlipCondition s.s.N ℂ → FlipCondition s.s.N ℂ := fun J => (2 : ℂ)⁻¹ • (Complex.I • J - J ^ 2)
  have mapDomainEqDegree : ∀ {m : ℕ} (W : Matrix (Fin s.s.N) (Fin m) ℂ) (A : FlipCondition m ℂ) B, W * A = B * W →
      W * ((2 : ℂ)⁻¹ • (Complex.I • A - A ^ 2)) = Q B * W := fun W A B t => by
    simp only [Q, pow_two, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, t]
    rw [Matrix.mul_assoc B W, t, Matrix.mul_assoc]
  have row : ∀ {y E}, matrixInProof_3.Frame s.s y E → ∀ a b, (s.s.w a ≠ 2 → Q (-ad s.s.L ℂ (E *ᵥ comapIdentity y)) a b = 0) ∧
      (s.s.w a = 0 → (1 - Q (ad s.s.L ℂ (E *ᵥ comapIdentity y))) a b = 0) := fun {y E} f a b => by
    obtain ⟨S, hS⟩ := matrixZModEqOne f
    have z : ∀ X : FlipCondition s.s.N ℂ, (X * E) a = 0 → X a b = 0 := fun X t => by
      rw [← mul_one X, ← hS, ← Matrix.mul_assoc, mul_apply, t]; simp
    refine ⟨fun t => z _ ?_, fun t => z _ ?_⟩
    · rw [← mapDomainEqDegree E (-D.ofRealIdentity_2 y) _ (by rw [Matrix.mul_neg, Matrix.neg_mul]; exact congrArg _ (f.2.1 _))]
      refine (congrArg (E a ᵥ* ·) ?_).trans ((f.2.2.2.2 a).1 t)
      simp only [natDegreeNeEval_2, smul_neg, neg_sq, ← neg_add']
    · rw [Matrix.sub_mul, ← mapDomainEqDegree E (D.ofRealIdentity_2 y) _ (f.2.1 _), Matrix.one_mul]
      exact sub_eq_zero.2 ((f.2.2.2.2 a).2 t).symm
  set J := ad s.s.L ℂ (E *ᵥ comapIdentity y)
  set J' := ad s.s.L ℂ (E' *ᵥ comapIdentity (algebraicIndependentEqZero α y))
  have i : Γ * J = J' * Γ := by
    rw [← mul_one (Γ * J), ← mul_one (J' * Γ), ← hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Γ, ← f.2.1,
      Matrix.mul_assoc J', ← Matrix.mul_assoc Γ, ← k, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc E', ← Matrix.mul_assoc J',
      ← f'.2.1, Matrix.mul_assoc E']
    exact congrArg (fun X => (c • (E' * X)) * S) (mulIdentity_1475 h)
  have u : IsUnit (isKillingDistinct s.s.L ℂ).det := by
    have t : ∀ (S : Type) [CommRing S], (isKillingDistinct s.s.L S).det = ((isKillingDistinct s.s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (isKillingDistinct s.s.L ℤ)).symm
    have := s.hH.1.isKillingDistinct
    rw [s.hH.2.1, t] at this
    exact t ℂ ▸ Ne.isUnit (by exact_mod_cast this)
  have g : ∀ a b, (s.s.w a : ℕ) + s.s.w b ≠ 2 → isKillingDistinct s.s.L ℂ a b = 0 := fun a b t => Int.cast_eq_zero.2
    (Finset.sum_eq_zero fun i _ => Matrix.mul_apply.trans <| Finset.sum_eq_zero fun j _ => by_contra fun z => by
      have := s.s.grImpl _ _ _ (left_ne_zero_of_mul z); have := s.s.grImpl _ _ _ (right_ne_zero_of_mul z); omega)
  have du : ∀ x, isKillingDistinct s.s.L ℂ * Q (ad s.s.L ℂ x) = (Q (-ad s.s.L ℂ x))ᵀ * isKillingDistinct s.s.L ℂ := fun x => by
    rw [mapDomainEqDegree _ _ (-ad s.s.L ℂ x)ᵀ (by rw [transpose_neg, neg_mul, L.mulIdentity_13, neg_neg])]
    simp [Q, transpose_pow]
  have col : ∀ (X Y : FlipCondition s.s.N ℂ) b, isKillingDistinct s.s.L ℂ * X = Yᵀ * isKillingDistinct s.s.L ℂ → (∀ a u, (s.s.w a : ℕ) + s.s.w b = 2 → Y a u = 0) →
      ∀ a, (Γ * X) a b = 0 := fun X Y b t z a => by
    rw [← nonsing_inv_mul_cancel_left _ X u, t, ← Matrix.mul_assoc, mul_apply]
    exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (Matrix.mul_apply.trans <| Finset.sum_eq_zero fun a _ => (em _).elim
      (fun t => mul_eq_zero_of_left (z a u t) _) fun t => mul_eq_zero_of_right _ (g a b t))
  have opMvPolynomial : ∀ (X : FlipCondition s.s.N ℂ) a b, (∀ u, X a u = 0) → (X * Γ) a b = 0 := fun X a b t => by simp [mul_apply, t]
  intro a b t
  rw [Fin.lt_def] at t
  have := (s.s.w b).2
  by_cases z : s.s.w a = 0
  · have h1 := col _ _ b (du _) (fun a u t => (row f a u).1 fun z => by rw [z] at t; omega) a
    have h2 := opMvPolynomial _ a b fun u => (row f' a u).2 z
    rwa [sub_mul, one_mul, ← mapDomainEqDegree Γ J J' i, Matrix.sub_apply, h1, sub_zero] at h2
  · have z' : (s.s.w a : ℕ) ≠ 0 := fun t => z (Fin.ext t)
    have h1 := col (1 - Q (-J)) (1 - Q J) b (by
      have := du (-(E *ᵥ comapIdentity y)); rw [L.matrixMapNegEq, neg_neg] at this
      rw [mul_sub, this, transpose_sub, sub_mul, mul_one, transpose_one, one_mul])
      (fun a u t => (row f a u).2 (Fin.ext (by show _ = 0; omega))) a
    have h2 := opMvPolynomial _ a b fun u => (row f' a u).1 fun z => by rw [z] at t; omega
    rwa [mul_sub, mul_one, mapDomainEqDegree Γ (-J) (-J') (by rw [mul_neg, neg_mul, i]), Matrix.sub_apply, h2, sub_zero] at h1
variable [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {a : EtaleCoordinates e.w 𝒞 e.s L} {b : EtaleCoordinates e.w 𝒞 e.s L'} {x x' : a.R →+* e.w.V} {E E' : subringInProof_4 e}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {P Q T : Pt e}
theorem powIdentity_29 (h : M.Coprime p) : 0 < M := Nat.pos_of_ne_zero fun z => (mvPolynomialIsHomogeneous (p := p)).ne_one (by simpa [z] using h)
theorem existsCoprime {j : ℕ} (h : DenEqvCondition D D (d * p ^ j) α) (c : d.Coprime p) (u : ∀ q, PosLinMonLinData q 1 (matrixInProof_10 p α)) (u' : ∀ q, PosLinMonLinData q 1 (matrixInProof_10 p α⁻¹)) :
    DenEqvCondition D D (p ^ j) α := by
  have k : ∀ α : FlipCondition D.n ℚ, (∃ A, isAlgebraicIff A = ((d * p ^ j : ℕ) : ℚ) • α) → (∀ q, PosLinMonLinData q 1 (matrixInProof_10 p α)) → ∃ A, isAlgebraicIff A = ((p ^ j : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ i => isIntegralIffPolynomial.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
    by_cases z : l = p
    · have e' : (p ^ j : ℕ) * α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast (powIdentity_29 c).ne'), mul_comm, ← mul_assoc]
        exact_mod_cast (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · refine denDivisibility (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
      rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]
      exact mul_le_one₀ (normLeHouse _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := addIff_2.1 h
  exact addIff_2.2 ⟨pow_pos mvPolynomialIsHomogeneous.pos j, h1, h2, h3, k _ h4 u, k _ h5 u'⟩
theorem kMemExistsSingle_2 {k} (h : k ∈ existsSingle D p L) (l : M ∣ L) : k ∈ existsSingle D p M :=
  ⟨h.1, normIff_2.2 fun q => (normIff_2.1 h.2.1 q).mono (oneDivisibility q l), h.2.2⟩
theorem matrixMemExistsSingle_2 (h : γ ∈ D.subMembership M) : matrixInProof_10 p (algebraMapIffMul γ) ∈ existsSingle D p M :=
  ⟨matrixMemSubgroupZMod (subMembershipAddIff h), matrixInProof_200 h mvPolynomialIsHomogeneous, iffSubZeroCastOne.2 fun _ => by rw [matrixIdentity_45 (subMembershipAddIff h), invEqRightInvMemPtsEq]; exact matrixInProof_127 _⟩
theorem evalEqZero_7 (h : a.subringInProof_3 x y E) : MvPolynomialIsHomogeneousCondition_4 e.w 𝒞 y := (a.fr _ _ _ h).1
theorem yMembership (h : a.subringInProof_3 x y E) : y ∈ D.X := (evalEqZero_7 h).elim fun _ c => c.1
theorem overEqLift (h : a.subringInProof_3 x y E) {A B : FlipCondition e.s.N ℂ} (k : A * E = B * E) : A = B := by
  obtain ⟨S, t⟩ := matrixZModEqOne (a.fr _ _ _ h).2.1
  simpa only [Matrix.mul_assoc, t, Matrix.mul_one] using congrArg (fun M : subringInProof_4 e => M * S) k
theorem subringIffEval (h : a.subringInProof_3 x y E) : a.subringInProof_3 x y' E' ↔ ∃ γ ∈ D.subMembership L, y' = algebraicIndependentEqZero (algebraMapIffMul γ) y ∧ E' * idealEqFinrank (algebraMapIffMul γ) = E := by
  simp only [arithmeticActionMulIdentity, castInProof_4]; exact (a.fr _ _ _ h).2.2 y' E'
theorem subringInProof_195 (u : γ ∈ D.subMembership L) (h : a.subringInProof_3 x (algebraicIndependentEqZero (algebraMapIffMul γ) y) E) : a.subringInProof_3 x y (E * idealEqFinrank (algebraMapIffMul γ)) := (subringIffEval h).2 ⟨γ⁻¹, inv_mem u, by
  rw [← invEqRightInvMemPtsEq, yIdentity_18 (subMembershipAddIff u)], by rw [← invEqRightInvMemPtsEq, Matrix.mul_assoc, mulEqOne_7 (subMembershipAddIff u), Matrix.mul_one]⟩
theorem valuationIffMaximalIdeal_2 : (∀ f, e.w.V.valuation (x f - x' f : ℂ) < 1) ↔ distLeAdd (maximalIdeal _) x' x :=
  forall_congr' fun f => (e.w.V.valuation_lt_one_iff (x f - x' f)).symm
theorem metricStrictBound (h : a.subringInProof_3 x y E) (s : matrixInProof_3.submoduleAddSubmonoid e.w 𝒞 L 0 y y') : ∃! x', (∃ E', a.subringInProof_3 x' y' E') ∧ distLeAdd (maximalIdeal _) x' x := by
  simpa only [valuationIffMaximalIdeal_2] using (a.metricStrictBound _ _ _ h y').1 s
theorem statement_eq_proof_type (h : a.subringInProof_3 x y E) (h' : a.subringInProof_3 x' y E') (m : distLeAdd (maximalIdeal _) x x') : x = x' :=
  (metricStrictBound h' (matrixInProof_272 (evalEqZero_7 h))).unique ⟨⟨_, h⟩, m⟩ ⟨⟨_, h'⟩, subSelfZeroMem⟩
theorem aMemSpectrum (h : a.subringInProof_3 x y E) (h' : a.subringInProof_3 x' y' E') (m : distLeAdd (maximalIdeal _) x x') : matrixInProof_3.submoduleAddSubmonoid e.w 𝒞 L 0 y y' :=
  (a.metricStrictBound _ _ _ h y').2 ⟨x', ⟨⟨_, h'⟩, valuationIffMaximalIdeal_2.2 (negSubNegMem m)⟩, fun _ ⟨⟨_, t⟩, u⟩ => statement_eq_proof_type t h' (matrixInProof_85 (valuationIffMaximalIdeal_2.1 u) m)⟩
theorem subringEqOver {b : EtaleCoordinates e.w 𝒞 e.s (3 * M)} (hb : b ∈ e.𝒜 _) {z} (l : L = 3 * M * d ^ 2) (c : M.Coprime p) (c' : d.Coprime p)
    (h : DenEqvCondition D D d α) (m : y ∈ D.X) (o : b.subringInProof_3 z (algebraicIndependentEqZero α y) E) : ∃ a ∈ e.𝒜 L, ∃ x η g E, a.subringInProof_3 x y E ∧ x.comp η = z ∧ Over a b η g α := by
  subst l
  obtain ⟨a, u, x, η, g, ⟨E, h1⟩, h2⟩ := e.matrixInProof_50.subringEqOver M d α y b hb z E c c' h m o
  exact ⟨a, u, x, η, g, E, h1, h2⟩
theorem prodIdentity_3 (i) : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
theorem overInProof_6 : Over a a (.id _) 1 1 := ⟨fun i => by
  have : (1 : FlipCondition e.s.N a.R).map (a.d i) = 0 := by ext j k; by_cases c : j = k <;> simp [c]
  simp only [RingHom.id_apply, prodIdentity_3, Units.val_one, this, zero_add, one_mul, mul_one],
  fun _ _ h => one_apply_ne fun z => h.ne (z ▸ rfl), fun _ => by simp, fun x y E h => ⟨E, E, h, (adjoinIff y).symm ▸ h, by
    rw [singleIdentity_4, Units.val_one, Matrix.map_one _ (by simp) (by simp)]; simp⟩⟩
theorem isUnitOneSmul (o : Over a b η g α) : DerivationSubmoduleDiagonalCondition e.H ⊤ g.1 :=
  ⟨⟨g.isUnit, fun v => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 v)⟩, fun _ _ _ => trivial⟩
theorem matrixIffOver (o : Over a b η g α) : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ g.1 := (matrixIff_15 e.tosubmoduleInProof_7).1 o.2.1
theorem prodIdentityMatrix (o : Over a b η g α) (φ φ' i) : MvPowerSeriesLiftCondition e.H (e.subMemSubmodule a φ) (e.subMemSubmodule b φ') (a.d i) (.id _) η g.1 := by
  have := o.1 i
  rwa [← e.hH.2.1, ← prodIdentity_3 (a := a) i] at this
theorem mulEqOne_23 {A : Type} [CommRing A] (x : a.R →+* A) : g.1.map x * g⁻¹.1.map x = 1 := by
  rw [← Matrix.map_mul, g.mul_inv, Matrix.map_one _ (map_zero x) (map_one x)]
theorem mulEqOne_18 {A : Type} [CommRing A] (x : a.R →+* A) : g⁻¹.1.map x * g.1.map x = 1 := mul_eq_one_comm.1 (mulEqOne_23 x)
def valuationStrictBound (α : FlipCondition D.n ℚ) (P : Pt e) : Pt e := ⟨algebraicIndependentEqZero α P.y, matrixInProof_10 p α * P.a, P.E * idealEqFinrank α⁻¹⟩
theorem mulIdentity_403 (h : DenEqvCondition D D d α) : (valuationStrictBound α P).E * idealEqFinrank α = P.E := by rw [valuationStrictBound, Matrix.mul_assoc, mulEqOne_15 h, Matrix.mul_one]
theorem valueEqZero_74 (h : DenEqvCondition D D d α) (c : d.Coprime p) : Eq P (valuationStrictBound α P) := ⟨d, c, α, h, rfl, rfl, mulIdentity_403 h⟩
theorem coprimeOneLeftEqRefl (u : γ ∈ D.subMembership M) (h : Q.y = algebraicIndependentEqZero (algebraMapIffMul γ) P.y ∧ Q.a = matrixInProof_10 p (algebraMapIffMul γ) * P.a ∧ Q.E * idealEqFinrank (algebraMapIffMul γ) = P.E) : Eq P Q :=
  ⟨1, Nat.coprime_one_left p, _, subMembershipAddIff u, h⟩
theorem eq_refl : Eq P P := ⟨1, Nat.coprime_one_left p, 1, botLtIdentity, (adjoinIff _).symm, by rw [matrixIdentity_22, one_mul], by rw [singleIdentity_4, Matrix.mul_one]⟩
theorem mulIdentityAdjoinIff (h : Eq P Q) : Eq Q P := let ⟨d, c, _, k, h1, h2, h3⟩ := h; ⟨d, c, _, addIff k, by rw [h1, yIdentity_18 k],
  by rw [h2, ← mul_assoc, matrixEqOne_8 k, one_mul], by rw [← h3, Matrix.mul_assoc, mulEqOne_7 k, Matrix.mul_one]⟩
theorem mulLeftMulIdentity (h : Eq P Q) (h' : Eq Q T) : Eq P T := let ⟨_, c, _, k, h1, h2, h3⟩ := h; let ⟨_, c', _, k', g1, g2, continuousLinearMapInProof⟩ := h'
  ⟨_, c'.mul_left c, _, mulApplyOfRealAdd k' k, by rw [g1, h1, mulIdentity_6], by rw [g2, h2, matrixIdentity_17, mul_assoc], by
    rw [castEqMatrix, ← Matrix.mul_assoc, continuousLinearMapInProof, h3]⟩
theorem mulAssocFinrankIdentity (h : Eq P Q) (θ) : Eq (P.existsDetNatAbs θ) (Q.existsDetNatAbs θ) := let ⟨d, c, α, k, h1, h2, h3⟩ := h
  ⟨d, c, α, k, h1, (congrArg (· * θ) h2).trans (mul_assoc _ _ _), h3⟩
theorem finrankIdentity_5 (h : Eq P Q) (g) : Eq (P.finrankIdentity g) (Q.finrankIdentity g) := let ⟨d, c, α, k, h1, h2, h3⟩ := h
  ⟨d, c, α, k, h1, h2, (Matrix.mul_assoc _ _ _).trans (congrArg _ h3)⟩
theorem traceIdentityDualPair (h : Eq P Q) (o : P.SubringLamCondition) : Q.SubringLamCondition := let ⟨d, _, α, k, h1, h2, _⟩ := h
  ⟨h1 ▸ e.valuationLePow d α _ k o.1, h2 ▸ mulMemSubgroupZMod (matrixMemSubgroupZMod k) o.2⟩
theorem relativeInequalityAtIff {c z h} (t : Eq P Q) (u : RelativeInequalityAt P c z h) : RelativeInequalityAt Q c z h :=
  let ⟨u1, primrecGtUnpair, T, wittVector, u4⟩ := u; ⟨u1, traceIdentityDualPair t primrecGtUnpair, T, mulLeftMulIdentity (mulIdentityAdjoinIff t) wittVector, u4⟩
theorem finsuppEqS {h b} (t : Eq P Q) (u : intermediateFieldMatrix P h b) : intermediateFieldMatrix Q h b := let ⟨u1, c, z, primrecGtUnpair, wittVector⟩ := u; ⟨u1, c, z, relativeInequalityAtIff t primrecGtUnpair, wittVector⟩
variable (h3 : 3 < p)
include h3
theorem vEqAlgebraicIndependent (i : MvPolynomialIsHomogeneousCondition_4 e.w 𝒞 y) (u : γ ∈ D.subMembership 3) (f : y = algebraicIndependentEqZero (algebraMapIffMul γ) y) : algebraMapIffMul γ = 1 := matrixIdentity_52 ((aEqB_6 mvPolynomialIsHomogeneous h3 fun M l => matrixInProof_200
  (subMembershipLePow (dvd_mul_left M 3) (((e.oneLtLog.towerImpl M 0 l.2.2).1 y y (matrixInProof_272 i)).2 γ u (by
    rw [← arithmeticActionMulIdentity, ← f]; exact matrixInProof_272 i)).1) mvPolynomialIsHomogeneous).trans matrixIdentity_22.symm)
theorem eIdentity_6 (l : 3 ∣ L) (h : a.subringInProof_3 x y E) (h' : a.subringInProof_3 x y E') : E' = E := by
  obtain ⟨γ, u, t, rfl⟩ := (subringIffEval h).1 h'
  rw [vEqAlgebraicIndependent h3 (evalEqZero_7 h) (subMembershipLePow l u) t, singleIdentity_4, Matrix.mul_one]
theorem subringEqSubtype (l : 3 ∣ L) (o : Over a b η g α) (h : a.subringInProof_3 x y E) :
    ∃ E', b.subringInProof_3 (x.comp η) (algebraicIndependentEqZero α y) E' ∧ E' * idealEqFinrank α = (g.1.map x).map e.w.V.subtype * E := by
  obtain ⟨E₁, E', h1, h2, t⟩ := o.2.2.2 x y E h
  rw [Nat.cast_one, one_smul, eIdentity_6 h3 l h h1] at t
  exact ⟨E', h2, t⟩
theorem subringSubtype_2 (l : 3 ∣ L) (o : Over a b η g 1) (h : a.subringInProof_3 x y E) : b.subringInProof_3 (x.comp η) y ((g.1.map x).map e.w.V.subtype * E) := by
  obtain ⟨E', t, u⟩ := subringEqSubtype h3 l o h
  rwa [← u, singleIdentity_4, Matrix.mul_one, ← adjoinIff y]
theorem coprimeOneLeftCoprimeMatrix (h : Eq P Q) (u : P.a ∈ existsSingle D p 3) (v : Q.a ∈ existsSingle D p 3) :
    ∃ γ ∈ D.subMembership 3, Q.y = algebraicIndependentEqZero (algebraMapIffMul γ) P.y ∧ Q.a = matrixInProof_10 p (algebraMapIffMul γ) * P.a ∧ Q.E * idealEqFinrank (algebraMapIffMul γ) = P.E := by
  obtain ⟨d, c, α, k, t⟩ := h
  obtain ⟨γ, w, rfl⟩ := ratLog k c three_pos (c3Impl h3) (by
    have := mulMemExistsSingle v (existsSingleMembership h3 u); rwa [t.2.1, mul_assoc, mulEqOne_4 h3 u.1, mul_one] at this)
  exact ⟨γ, w, t⟩
theorem subringEqMul {c z h} (t : RelativeInequalityAt P c z h) (u : P.a ∈ existsSingle D p 3) : ∃ E, c.subringInProof_3 z P.y E ∧ P.E = h * E := by
  obtain ⟨-, -, Q, t, v, E, o, w⟩ := t
  obtain ⟨γ, m, h1, -, h2⟩ := coprimeOneLeftCoprimeMatrix h3 t u v
  exact ⟨_, subringInProof_195 m (h1 ▸ o), by rw [← h2, w, Matrix.mul_assoc]⟩
theorem existsSingleIff {k k'} (h : k ∈ existsSingle D p 3) (h' : k' ∈ existsSingle D p 3) : SubfieldCoprimeCondition M k k' ↔ k'⁻¹ * k ∈ existsSingle D p M :=
  have i := existsSingleMembership h3 h'
  ⟨fun t => ⟨(mulMemExistsSingle i h).1, normIff_2.2 fun q => mulEqOne_5 h3 h'.1 ▸ (haPowZero (norm_nonneg _)).coeffMemW (normIff_2.1 t q) (norm_nonneg _)
    (existsSingleNormNonneg i) (existsSingleNormNonneg h'), (mulMemExistsSingle i h).2.2⟩, fun t => normIff_2.2 fun q => by
      have := (haPowZero (a := k') (norm_nonneg _)).coeffMemW (normIff_2.1 t.2.1 q) (norm_nonneg _) (existsSingleNormNonneg h') outEqF
      rwa [← mul_assoc, mulEqOne_4 h3 h'.1, one_mul, mul_one] at this⟩

end PureShimura.PadicFrobenius.X
