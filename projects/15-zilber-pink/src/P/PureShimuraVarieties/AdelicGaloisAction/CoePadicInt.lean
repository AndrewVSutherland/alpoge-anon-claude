import P.PureShimuraVarieties.AdelicGaloisAction.MkIffToZModPow
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MvPolynomialIdentity
import P.PureShimuraVarieties.HermitianSymmetricDomains.SubmoduleIffSubmodule
import P.PureShimuraVarieties.AdelicGaloisAction.PadicAlgClCompletion

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicPlaces.M
open Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.Z.subringInProof Filter Topology
open MvPolynomial (eval X aeval aeval_X pderiv)
open NormedSpace (exp)
open Complex (ofReal)
variable {n : ℕ} {D : Dt} {Q : MvPolynomial (Fin D.n) ℚ}

lemma polynomialIdentity_3 {σ A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B] (f : A →+* B) (x : σ → A) (Q : MvPolynomial σ ℚ) :
    f (aeval x Q) = aeval (f ∘ x) Q := MvPolynomial.comp_aeval_apply x f.toRatAlgHom Q
lemma mvPolynomialIdentity_646 {F A : Type} [CommRing F] [CommRing A] (f : F →+* A) (g : FlipCondition n F) (x : MatrixMvPolynomialCondition n A) :
    MvPolynomial.eval₂Hom f x ∘ (g.map MvPolynomial.C *ᵥ X) = g.map f *ᵥ x := funext fun i => by simp [mulVec, dotProduct]
lemma nonunitsCondition {F : Type} [Field F] [CharZero F] {g : FlipCondition D.n F} (h : ∀ Q, IsAlgebraicInlIdentityCondition D Q → ∀ x, aeval (g *ᵥ x) Q = aeval x Q) : NonunitsCondition D g := by
  intro Q i A _ _ f x
  have k : ∀ {A : Type} [CommRing A] [Algebra ℚ A] (f : F →+* A) (x : MatrixMvPolynomialCondition D.n A), MvPolynomial.eval₂Hom f x
      (aeval (g.map MvPolynomial.C *ᵥ X) Q - aeval X Q) = aeval (g.map f *ᵥ x) Q - aeval x Q := fun f x => by
    rw [map_sub, polynomialIdentity_3, polynomialIdentity_3, mvPolynomialIdentity_646]
    exact congrArg (_ - aeval · Q) (funext (MvPolynomial.eval₂Hom_X' f x))
  rw [← sub_eq_zero, ← k, MvPolynomial.funext (q := 0) fun x => (k (RingHom.id F) x).trans (sub_eq_zero.2 (h Q i x)), map_zero]
lemma nonunitsCondition_2 {F : Type} [Field F] [CharZero F] {g : FlipCondition D.n F} (j : F →+* ℂ) (h : ∀ Q, IsAlgebraicInlIdentityCondition D Q → ∀ x, aeval (g.map j *ᵥ x) Q = aeval x Q) :
    NonunitsCondition D g := nonunitsCondition fun Q i x => j.injective (by rw [polynomialIdentity_3, polynomialIdentity_3, mapMatrixIdentity]; exact h Q i _)
lemma singleIdentity_6 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (i : Fin n) : f ∘ Pi.single i 1 = Pi.single i 1 :=
  funext fun k => by simp [Pi.single_apply, apply_ite f]
lemma mapMatrixInProof {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {g : FlipCondition D.n R} (h : MvPolynomialIsHomogeneousCondition D.L g) : MvPolynomialIsHomogeneousCondition D.L (g.map f) := fun x => by
  have k : ∀ i, g.map f * ad D.L R' (Pi.single i 1) = ad D.L R' (g.map f *ᵥ Pi.single i 1) * g.map f := fun i => by
    have := congrArg f.mapMatrix (h (Pi.single i 1))
    rwa [map_mul, map_mul, algebraMapIdentity_2, algebraMapIdentity_2, mapMatrixIdentity, singleIdentity_6] at this
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, sumIdentity_2, matrixMapSmulEq, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, k]
lemma hasDerivAtGtAeval_7 {σ : Type} [Fintype σ] {u : ℂ → σ → ℂ} {u' : σ → ℂ} {t : ℂ} (h : ∀ o, HasDerivAt (u · o) (u' o) t)
    (Q : MvPolynomial σ ℚ) : HasDerivAt (fun z => aeval (u z) Q) (∑ o, aeval (u t) (pderiv o Q) * u' o) t := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t (a : ℂ)
  | add P Q a b => simpa [add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X P i a =>
    simp only [map_mul, aeval_X]
    convert a.fun_mul (h i) using 1
    rw [add_comm, mul_comm _ (u t i)]
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, Finset.mul_sum, mul_assoc, apply_ite (aeval (u t))]
lemma hasDerivAtGtExp_6 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ 𝔸] (δ : 𝔸) (Φ : 𝔸 →ₗ[ℂ] ℂ) (t : ℂ) :
    HasDerivAt (fun t : ℂ => Φ (exp (t • δ))) (Φ (δ * exp (t • δ))) t :=
  Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)
variable (D) in
def dualNumber (φ : MatrixMvPolynomialCondition D.n ℂ → ℂ) : Prop := ∀ x v, φ (exp (ad D.L ℂ x) *ᵥ v) = φ v
open scoped Matrix.Norms.Operator in
lemma aevalIff_8 (h : IsAlgebraicInlIdentityCondition D Q) : dualNumber D (aeval · Q) := fun x v => by
  have k : ∀ v, ∑ i, aeval v (pderiv i Q) * (ad D.L ℂ x *ᵥ v) i = 0 := fun v => by
    have k : ∀ j, ∑ i, aeval v (pderiv i Q) * (ad D.L ℂ (Pi.single j 1) *ᵥ v) i = 0 := fun j => by
      have := congrArg (aeval v) (h (Pi.single j 1))
      rw [← singleIdentity_6 (algebraMap ℚ ℂ), ← algebraMapIdentity_2]
      simpa [mulVec, dotProduct] using this
    rw [pi_eq_sum_univ' x]
    simp only [sumIdentity_2, matrixMapSmulEq, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm _ (x _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, k, mul_zero, Finset.sum_const_zero]
  have d1 : ∀ (t : ℂ) i, HasDerivAt (fun t : ℂ => (exp (t • ad D.L ℂ x) *ᵥ v) i) (((ad D.L ℂ x * exp (t • ad D.L ℂ x)) *ᵥ v) i) t :=
    fun t i => hasDerivAtGtExp_6 (ad D.L ℂ x) (LinearMap.proj i ∘ₗ (mulVecBilin ℂ ℂ).flip v) t
  simp only [← mulVec_mulVec] at d1
  have d : ∀ t : ℂ, HasDerivAt (fun t : ℂ => aeval (exp (t • ad D.L ℂ x) *ᵥ v) Q) 0 t := fun t =>
    (hasDerivAtGtAeval_7 (u := fun t => exp (t • ad D.L ℂ x) *ᵥ v) (d1 t) Q).congr_deriv (k _)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
lemma dualNumber.comp {φ} (h : dualNumber D φ) {g : FlipCondition D.n ℂ} (u : IsUnit g) (a : MvPolynomialIsHomogeneousCondition D.L g) : dualNumber D fun v => φ (g *ᵥ v) := fun x v => by
  have d := (isUnit_iff_isUnit_det g).1 u
  have := h (g *ᵥ x) (g *ᵥ v)
  rwa [a.singleIdentity_3 (mul_nonsing_inv g d), Matrix.exp_conj _ _ u, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ d, ← mulVec_mulVec] at this
lemma dualNumber.existsEncArr {φ} (h : dualNumber D φ) (x : MatrixMvPolynomialCondition D.n ℝ) (v) : φ ((exp (ad D.L ℝ x)).map ofReal *ᵥ v) = φ v := by rw [N.HasStrictFDerivAtExpZeroMapExpTheory.expIdentity_26, ← comapIdentityEqOfRealHom, h]
lemma tendstoStrictBound {k k' : FlipCondition n ℝ} (e : k * k' = 1) {B : ℝ} (b : ∀ i r s, |(k ^ i) r s| ≤ B ∧ |(k' ^ i) r s| ≤ B) {O : Set (FlipCondition n ℝ)}
    (o : O ∈ 𝓝 1) : ∃ m, 0 < m ∧ k ^ m ∈ O := by
  have c := isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := -B) (b := B)
  obtain ⟨a, -, φ, m, t⟩ := (c.prod c).tendsto_subseq (x := fun i => (fun r s => (k ^ i) r s, fun r s => (k' ^ i) r s)) fun i =>
    ⟨fun r _ s _ => abs_le.1 (b i r s).1, fun r _ s _ => abs_le.1 (b i r s).2⟩
  have t1 : Tendsto (fun i => k ^ φ i) atTop (𝓝 (of a.1)) := t.fst_nhds
  have t2 : Tendsto (fun i => k' ^ φ i) atTop (𝓝 (of a.2)) := t.snd_nhds
  have q : ∀ i, k ^ i * k' ^ i = 1 := fun i => pow_mul_pow_eq_one i e
  rw [tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (t1.mul t2) (.of_forall fun i => (q _).symm)] at o
  obtain ⟨i, h⟩ := (((t1.comp (tendsto_add_atTop_nat 1)).mul t2).eventually o).exists
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (m i.lt_succ_self)
  refine ⟨d + 1, d.succ_pos, Set.mem_of_eq_of_mem ?_ h⟩
  rw [Function.comp_apply, show φ (i + 1) = d + 1 + φ i from hd.trans (by omega), pow_add k (d + 1), mul_assoc, q, mul_one]
lemma mapsToIdentity {g : FlipCondition D.n ℝ} (r : AutomorphicForms.StarCastGtCondition D g) : ∃ m, 0 < m ∧ ∀ φ, dualNumber D φ → ∀ v, φ (g.map ofReal ^ m *ᵥ v) = φ v := by
  obtain ⟨Y, -, e, -⟩ := InvariantKernel.A.vIdentity_3 AutomorphicForms.P.mvPolynomialEqSum (r.2 _ AutomorphicForms.P.mvPolynomialEqSum)
  obtain ⟨k, rk, mvPolynomialInProof, rfl⟩ : ∃ k, AutomorphicForms.StarCastGtCondition D k ∧ k *ᵥ D.y₀ = D.y₀ ∧ g = exp (ad D.L ℝ Y) * k :=
    ⟨_, Z.submonoidCondition.detMulMulVecMulVec (expMembership_2 D (-Y)) r, by
      rw [← mulVec_mulVec, e, mulVec_mulVec, matrixMapNegEq, mul_eq_one_comm.1 (expEqOne_2 _), one_mulVec], by
      rw [← mul_assoc, matrixMapNegEq, expEqOne_2, one_mul]⟩
  have p : ∀ i, N.IsUnitCondition D (k ^ i) ∧ k ^ i *ᵥ D.y₀ = D.y₀ := fun i => by
    induction i with
    | zero => exact ⟨N.AddEqOfEqSubTransposePowTheory.mulOneOneMulVec, one_mulVec _⟩
    | succ i h => exact ⟨pow_succ k i ▸ N.AddEqOfEqSubTransposePowTheory.mulAssocMulNonsingInvCancelLeft h.1 rk.1, by rw [pow_succ, ← mulVec_mulVec, mvPolynomialInProof, h.2]⟩
  obtain ⟨B, b⟩ := AutomorphicForms.P.sqrtBound (D := D)
  obtain ⟨m, m0, h⟩ := tendstoStrictBound (mul_nonsing_inv k rk.1.1) (fun i r s => by
    have := b _ (p i).1 r s
    rwa [(p i).2, ← inv_pow'] at this) (InvariantKernel.A.isOpenMemTarget univ_mem)
  obtain ⟨x, -, h⟩ := h (p m).1
  have a := Z.submonoidCondition.ofRealInProof rk.1
  have q : ∀ i φ, dualNumber D φ → ∀ v, φ ((exp (ad D.L ℝ Y) * k).map ofReal ^ i *ᵥ v) = φ ((k ^ i).map ofReal *ᵥ v) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro φ f v
      rw [pow_succ', pow_succ', Z.submonoidCondition.ofRealIdentity_16 k, ← mulVec_mulVec, ← mulVec_mulVec, ← ih _ (f.comp ((isUnit_iff_isUnit_det _).2 a.1) a.2)]
      generalize (exp (ad D.L ℝ Y) * k).map ofReal ^ i *ᵥ v = w
      rw [Z.submonoidCondition.ofRealIdentity_16, ← mulVec_mulVec, f.existsEncArr]
  exact ⟨m, m0, fun φ f v => by rw [q m φ f, ← h, f.existsEncArr]⟩
lemma wEqZero_14 {σ : Type} (d : ℕ) (w : MvPolynomial σ ℤ) (h : ¬ 3 ∣ d) (k : ∀ i, ∃ b, d ^ i • w = 3 ^ i • b) : w = 0 := by
  ext m
  obtain ⟨b, e⟩ := k (w.coeff m).natAbs
  replace e := (MvPolynomial.coeff_smul m _ w).symm.trans ((congrArg (·.coeff m) e).trans (MvPolynomial.coeff_smul m _ b))
  rw [nsmul_eq_mul, nsmul_eq_mul] at e
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((Nat.isCoprime_iff_coprime.2 ((Nat.prime_three.coprime_iff_not_dvd.2 h).pow _
    _)).dvd_of_dvd_mul_left ⟨_, e⟩) (by rw [Int.natAbs_natCast]; exact Nat.lt_pow_self (by norm_num))
lemma castRingHomIdentity {Λ : Type} [AddCommGroup Λ] (s : ∀ (d : ℕ) (w : Λ), ¬ 3 ∣ d → (∀ i, ∃ b, d ^ i • w = 3 ^ i • b) → w = 0)
    (t : ∀ w : Λ, 3 • w = 0 → w = 0) (P : Λ) (m : ℕ) :
    0 < m → ∀ N T : AddMonoid.End Λ, T = 1 + 3 • N → (T ^ m) P = P → 3 • N P = 0 := by
  have key : ∀ (d : ℕ) (S : AddMonoid.End Λ) w, ¬ 3 ∣ d → (d : AddMonoid.End Λ) w + 3 • S w = 0 → w = 0 := fun d S w h e =>
    s d w h fun i => ⟨((-S) ^ i) w, by
      rw [AddMonoid.End.natCast_apply] at e
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', mul_smul, ih, smul_comm, ← map_nsmul _ d, eq_neg_of_add_eq_zero_left e, ← smul_neg, map_nsmul, ← mul_smul]
        rfl⟩
  induction m using Nat.strong_induction_on with | _ m ih =>
  rintro m0 N _ rfl h
  by_cases c : 3 ∣ m
  · obtain ⟨e, rfl⟩ := c
    rw [pow_mul] at h
    exact key 1 (N + N * N) _ (by norm_num) (t _ (ih e (by omega) (by omega) (((1 : ℕ) + 3 • (N + N * N)) * 3 • N) _
      (by rw [Nat.cast_one]; noncomm_ring) h))
  obtain ⟨S, e⟩ : ∃ S, (1 + 3 • N) ^ m = 1 + (m + 3 • S) * 3 • N := by
    clear ih m0 h c
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih => exact ih.elim fun S e => ⟨S + N * (m + 3 • S), by rw [pow_succ', e, Nat.cast_succ]; noncomm_ring⟩
  rw [e] at h
  exact key m S _ c (add_eq_left.1 h)
lemma valuationEqAeval {σ : Type} (Q : MvPolynomial σ ℚ) : ∃ (d : ℕ) (P : MvPolynomial σ ℤ), d ≠ 0 ∧ ∀ v : σ → ℂ, aeval v P = d * aeval v Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨a.den, .C a.num, a.den_ne_zero, fun v => by simp [Rat.cast_def, mul_div_cancel₀]⟩
  | add P Q a b =>
    obtain ⟨⟨d, P, d0, a⟩, e, Q, e0, b⟩ := a, b
    exact ⟨d * e, e * P + d * Q, mul_ne_zero d0 e0, fun v => by simp only [map_add, map_mul, map_natCast, a, b, Nat.cast_mul]; ring⟩
  | mul_X P i a =>
    obtain ⟨d, P, d0, a⟩ := a
    exact ⟨d, P * X i, d0, fun v => by simp only [map_mul, aeval_X, a, mul_assoc]⟩
lemma nonunitsConditionMatrix {γ : memPts D.n} (g : γ ∈ D.subMembership 3) : NonunitsCondition D (matrixInProof_3.isAlgebraicIff γ.1) := nonunitsCondition_2 (Rat.castHom ℂ) fun Q i v => by
  obtain ⟨m, m0, h⟩ := mapsToIdentity (Z.submonoidCondition.idealIdentity_7 (((canonicalHeights D 3).1 γ).1 g).1)
  obtain ⟨d, P, d0, e⟩ := valuationEqAeval Q
  choose G hG using zModEqOne g
  let T := aeval (R := ℤ) (γ.1.map MvPolynomial.C *ᵥ X : MatrixMvPolynomialCondition D.n (MvPolynomial (Fin D.n) ℤ))
  have t : ∀ P, ∃ P', T P = P + 3 • P' := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨0, by simp⟩
    | add P Q a b => obtain ⟨⟨P', a⟩, Q', b⟩ := a, b; exact ⟨P' + Q', by rw [map_add, a, b, smul_add]; abel⟩
    | mul_X P i a =>
      obtain ⟨P', a⟩ := a
      have : T (X i) = X i + 3 * ∑ j, .C (G i j) * X j := by
        simp only [T, aeval_X, mulVec, dotProduct, map_apply, fun j => sub_eq_iff_eq_add'.1 (hG i j)]
        simp [add_mul, Finset.sum_add_distrib, one_apply, Finset.mul_sum, mul_assoc]
      exact ⟨P' * T (X i) + P * ∑ j, .C (G i j) * X j, by rw [map_mul, a, add_mul, smul_mul_assoc, smul_add, this]; ring⟩
  choose N hN using t
  let N' : AddMonoid.End (MvPolynomial (Fin D.n) ℤ) := AddMonoidHom.mk' N fun a b => smul_right_injective _ three_ne_zero
    (add_left_cancel (a := a + b) ((hN _).symm.trans (by simp only [map_add, hN a, hN b, smul_add]; abel)))
  obtain ⟨T', hT⟩ : ∃ T' : AddMonoid.End (MvPolynomial (Fin D.n) ℤ), ∀ P, T' P = T P := ⟨T.toRingHom.toAddMonoidHom, fun _ => rfl⟩
  have k : ∀ v P, aeval v (T P) = aeval (idealIdentity ℂ γ *ᵥ v) P := fun v P =>
    (MvPolynomial.comp_aeval_apply _ (aeval v) P).trans (congrArg (aeval · P) (mvPolynomialIdentity_646 (algebraMap ℤ ℂ) _ v))
  have k' : ∀ (i : ℕ) v, aeval v ((T' ^ i) P) = aeval (idealIdentity ℂ γ ^ i *ᵥ v) P := fun i => by
    induction i with
    | zero => simp
    | succ i ih => exact fun v => by rw [pow_succ', pow_succ, ← mulVec_mulVec, ← ih, ← k, ← hT]; rfl
  have z : 3 • N P = 0 := castRingHomIdentity wEqZero_14 (fun w h => (smul_eq_zero.1 h).resolve_left three_ne_zero) P m m0 N' T'
    (AddMonoidHom.ext fun P => (hT P).trans (hN P)) (MvPolynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective
      (MvPolynomial.funext fun v => by
        rw [MvPolynomial.eval_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def, k', e, e,
          ← show (idealIdentity ℝ γ).map ofReal = idealIdentity ℂ γ from Matrix.ext fun _ _ => Complex.ofReal_intCast _]
        exact congrArg _ (h _ (aevalIff_8 i) v)))
  have := k v P
  rw [hN, z, add_zero, e, e] at this
  rw [show (matrixInProof_3.isAlgebraicIff γ.1).map (Rat.castHom ℂ) = idealIdentity ℂ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 d0) this).symm
lemma idealMemAdjoin {T : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)} {c : MatrixMvPolynomialCondition D.n ℝ} (m : c ∈ D.X) (t : c ∈ T) (h : ∀ y, y ∈ T ↔ ∀ x ∈ T, ad D.L ℝ x *ᵥ y = 0) :
    ∃ a ∈ T, ∀ v, ad D.L ℝ a *ᵥ ad D.L ℝ a *ᵥ v = 0 → v ∈ T := by
  have cm : ∀ a ∈ T, ∀ b ∈ T, Commute (ad D.L ℝ a) (ad D.L ℝ b) := fun a p b q => sub_eq_zero.1 (by rw [← mulIdentity_3, (h b).1 q a p, valueEqZero])
  obtain ⟨a, p, aevalEqZero⟩ := (measure fun a => Module.finrank ℝ (LinearMap.ker (ad D.L ℝ a).mulVecLin)).wf.has_min T ⟨c, t⟩
  have sk : ∀ v, ad D.L ℝ a *ᵥ ad D.L ℝ a *ᵥ v = 0 → ad D.L ℝ a *ᵥ v = 0 := fun v z => by_contra fun o =>
    ((matrixPosDef (yMemPts m)).dotProduct_mulVec_pos o).ne' (by
      rw [star_trivial, matrixInProof_17, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, vecMulTransposeDotProductMulVecEq, mulVec_mulVec _ (ad D.L ℝ a), matrixInProof_21,
        ((Commute.one_right _).add_right (((cm a p c t).pow_right 2).smul_right _)).eq, ← mulVec_mulVec, z]
      simp)
  refine ⟨a, p, fun v z => (h v).2 fun b q => ?_⟩
  let f := fun x => LinearMap.toContinuousLinearMap ((ad D.L ℝ x).mulVecLin ∘ₗ (LinearMap.range (ad D.L ℝ a).mulVecLin).subtype)
  have addBound_2 : Continuous fun s : ℝ => f a + s • f b := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨s, s1, s0⟩ := ((((addBound_2.tendsto' 0 (f a) ((congrArg (f a + ·) (zero_smul ℝ _)).trans (add_zero _))).eventually
    (ContinuousLinearMap.isOpen_injective.mem_nhds ((injective_iff_map_eq_zero _).2 (by
      rintro ⟨_, w, rfl⟩ k
      exact Subtype.ext (sk w k))))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  have r := add_mem p (T.smul_mem s q)
  have e := Submodule.eq_of_le_of_finrank_le (S₁ := LinearMap.ker (ad D.L ℝ (a + s • b)).mulVecLin) (fun w k =>
    congrArg Subtype.val ((injective_iff_map_eq_zero _).1 s1 ⟨_, w, rfl⟩ (by
      change ad D.L ℝ a *ᵥ ad D.L ℝ a *ᵥ w + s • ad D.L ℝ b *ᵥ ad D.L ℝ a *ᵥ w = 0
      rw [← smul_mulVec, ← add_mulVec, ← matrixMapSmulEq, ← addIdentity_2, mulVec_mulVec, (cm _ r a p).eq, ← mulVec_mulVec,
        show ad D.L ℝ (a + s • b) *ᵥ w = 0 from k, mulVec_zero]))) (not_lt.1 (aevalEqZero _ r))
  have k : ad D.L ℝ (a + s • b) *ᵥ v = 0 := e.ge (sk v z)
  rw [addIdentity_2, matrixMapSmulEq, add_mulVec, sk v z, zero_add, smul_mulVec] at k
  exact (smul_eq_zero.1 k).resolve_left s0
lemma aevalIff_3 {𝔱 : CoeffConstantZeroCondition D.n} {c : MatrixMvPolynomialCondition D.n ℝ} (A : D.IntegralIdentityLogCondition 𝔱 c) (h : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0) {g : FlipCondition D.n ℂ} (u : IsUnit g)
    (a : MvPolynomialIsHomogeneousCondition D.L g) (f : ∀ t ∈ 𝔱, g *ᵥ comapIdentity (isAdicCompleteIdeal t) = comapIdentity (isAdicCompleteIdeal t)) (Q) (i : IsAlgebraicInlIdentityCondition D Q) (v : MatrixMvPolynomialCondition D.n ℂ) : aeval (g *ᵥ v) Q = aeval v Q := by
  have h' : ∀ y, y ∈ submoduleInProof_2 𝔱 ↔ ∀ x ∈ submoduleInProof_2 𝔱, ad D.L ℝ x *ᵥ y = 0 := fun y => by
    rw [← submoduleIff_4, show D.cenImpl 𝔱 = 𝔱 from Submodule.ext fun z => by simp only [cenIff, h z, mulVecDotProductEq z, neg_eq_zero]]
  obtain ⟨b, m, r⟩ := idealMemAdjoin A.1 A.2.2 h'
  obtain ⟨π, hπ⟩ := (submoduleInProof_2 𝔱).subtype.exists_leftInverse_of_injective (submoduleInProof_2 𝔱).ker_subtype
  obtain ⟨l, l1, l2Impl⟩ := hasStrictFDerivAtIdentity_2 (matrixInProof_14 D.L ℝ) (LinearMap.toMatrix' ((submoduleInProof_2 𝔱).subtype ∘ₗ π)) b
  simp only [LinearMap.toMatrix'_mulVec, ← matrixIdentity_13] at l1 l2Impl
  have e := l2Impl.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero _).2 fun w z => by
      replace z := (l1 w).symm.trans z
      have k := congrArg (ad D.L ℝ b *ᵥ ·) z
      simp only [mulVec_add, mulVec_zero] at k
      rw [show ad D.L ℝ b *ᵥ ((submoduleInProof_2 𝔱).subtype ∘ₗ π) w = 0 from (h' _).1 (π w).2 b m, zero_add, mulVecDotProductEq w, mulVec_neg, neg_eq_zero] at k
      rw [(h' b).1 m w (r w k), add_zero] at z
      exact (congrArg Subtype.val (LinearMap.congr_fun hπ ⟨w, r w k⟩)).symm.trans z)))
  have f' : ∀ t ∈ submoduleInProof_2 𝔱, g *ᵥ comapIdentity t = comapIdentity t := fun t k => (submoduleIff (W := LinearMap.eqLocus (g.mulVecLin.restrictScalars ℝ ∘ₗ ofRealAmToLinearMap _) (ofRealAmToLinearMap _))).2 f k
  have o : ∀ᶠ w in map (fun v => exp (ad D.L ℝ v) *ᵥ (b + ((submoduleInProof_2 𝔱).subtype ∘ₗ π) v)) (𝓝 0), aeval (g *ᵥ comapIdentity w) Q = aeval (comapIdentity w) Q :=
    eventually_map.2 (.of_forall fun w => by
      rw [comapIdentityEqOfReal]
      exact (((aevalIff_8 i).comp u a).existsEncArr _ _).trans ((congrArg (aeval · Q) (f' _ (add_mem m (π w).2))).trans ((aevalIff_8 i).existsEncArr _ _).symm))
  rw [e] at o
  obtain ⟨z, ε, e0, o⟩ : ∃ z, ∃ ε > 0, ∀ w ∈ Metric.ball z ε, aeval (g *ᵥ comapIdentity w) Q = aeval (comapIdentity w) Q :=
    ⟨_, Metric.eventually_nhds_iff_ball.1 o⟩
  have k : ∀ x : MatrixMvPolynomialCondition D.n ℂ, eval x (aeval (g.map MvPolynomial.C *ᵥ X) Q - aeval X Q) = aeval (g *ᵥ x) Q - aeval x Q := fun x => by
    rw [map_sub, polynomialIdentity_3, polynomialIdentity_3]
    exact congrArg₂ (aeval · Q - aeval · Q) (mvPolynomialIdentity_646 (RingHom.id ℂ) g x) (funext MvPolynomial.eval_X)
  refine sub_eq_zero.1 ((k v).symm.trans ((congrArg (eval v) (MvPolynomial.funext_set (q := 0) (fun i => ofReal '' Metric.ball (z i) ε)
    (fun i => (infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ e0)).image Complex.ofReal_injective.injOn) fun x hx => ?_)).trans (map_zero _)))
  choose w w1Impl w2Impl using fun i => hx i trivial
  rw [k, ← show comapIdentity w = x from funext w2Impl, o w ((dist_pi_lt_iff e0).2 w1Impl), sub_self, map_zero]

theorem fromColsGt_2 (evalEqSum : CoreConditionSpanInsertCondition) : SubmonoidInrGtCondition := fun D C p hp => ⟨fun _ => nonunitsConditionMatrix, fun 𝔱 c A h => ⟨fun δ i f => nonunitsCondition_2 (Rat.castHom ℂ) (aevalIff_3 A h
  (((isUnit_iff_isUnit_det δ).2 (isUnitDet_4 i)).map (Rat.castHom ℂ).mapMatrix) (mapMatrixInProof _ i.2.2.1) fun t m =>
    (mapMatrixIdentity (Rat.castHom ℂ) δ t).symm.trans (congrArg _ (f t m))), fun σ w y y' a m k => by
  obtain ⟨b, hb⟩ := powIdentity_205 (p := p) m
  have differentiableOnIdentity := lieInProof_17 (mk_iff.2 ⟨w, m, hb⟩)
  obtain ⟨e⟩ := ToMonoidHomUnderTheory.ContinuousMapMemZmultiplesOfPrimeTheory.topEqAlg p
  let j := e.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p])
  have ib : NonunitsCondition D (evalEqFderivGt b) := nonunitsCondition_2 j (aevalIff_3 A h (g := b.map (j.comp PadicInt.Coe.ringHom)) (differentiableOnIdentity.1.map (RingHom.mapMatrix _))
    (mapMatrixInProof _ differentiableOnIdentity.2) fun t ht => by
      obtain ⟨d, T, -, d0, hT, -⟩ := existsElimInl t t
      have z := evalEqSum D C σ c w m T (by
        rw [mulVecDotProductEq, submoduleIff_4.1 ((show D.cenImpl 𝔱 = 𝔱 from Submodule.ext fun z => by
          simp only [cenIff, h z, mulVecDotProductEq z, neg_eq_zero]).symm ▸ A.2.2) _ (submoduleMembership (hT ▸ 𝔱.smul_mem _ ht)), neg_zero])
      have z1Impl : b *ᵥ (Int.castRingHom _ ∘ T) = Int.castRingHom _ ∘ T := funext fun i => PadicInt.ext_of_toZModPow.1 fun l => by
        refine (congrFun (mapMatrixIdentity (PadicInt.toZModPow l) b _) i).trans ?_
        rw [← fractionRingAlgebraMap, hb, show PadicInt.toZModPow l ∘ Int.castRingHom ℤ_[p] ∘ T = Int.castRingHom _ ∘ T from funext fun i =>
          map_intCast _ _, algebraMapEqSingle, ← mapMatrixIdentity]
        exact ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 (z _ i inlGtInr)).symm.trans (map_intCast _ _).symm
      have z2Impl := (mapMatrixIdentity (j.comp PadicInt.Coe.ringHom) b _).symm.trans (congrArg _ z1Impl)
      rw [show j.comp PadicInt.Coe.ringHom ∘ Int.castRingHom ℤ_[p] ∘ T = (d : ℂ) • comapIdentity (isAdicCompleteIdeal t) from funext fun i =>
        (map_intCast _ _).trans (by simpa [zeroLocusGt, comapIdentity, isAdicCompleteIdeal] using congrArg (Rat.cast : ℚ → ℂ) (congrFun hT i)), mulVec_smul] at z2Impl
      exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') z2Impl)
  have ap : ∀ l, ∃ β ∈ D.subMembership 3, fractionRingAlgebraMap l (residueIdentity β.1 * b) = fractionRingAlgebraMap l a := fun l => by
    obtain ⟨u, k', -⟩ := id k
    obtain ⟨c', v, v1, v2⟩ := (linExpSym C).tot _ σ y y' u (measurableGtMvPolynomial (p := p) (j := l)) (dvd_mul_right _ _) k' c A.1
    obtain ⟨β, g, -, r⟩ := (linExpSym C).valuationStrictBound m (one_mem _) ((AutomorphicForms.P.arithmeticActionEqEval c).symm ▸ v1 :)
    have := r _ (measurableGtMvPolynomial (p := p) (j := l))
    rw [Units.val_one, mul_one] at this
    exact ⟨β, g, by rw [expSym_10 k k' measurableGtMvPolynomial (dvd_mul_left _ _) (expSym_2 (isSymmInProof v2) this), map_mul, map_mul, residueIdentity_2,
      expSym_10 (mk_iff.2 ⟨w, m, hb⟩) m measurableGtMvPolynomial (dvd_mul_left _ 3) expSym_3]⟩
  choose β g r using ap
  have t : Tendsto (fun l => residueIdentity (β l).1 * b) atTop (𝓝 a) := tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun k' =>
    tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_order.2 ⟨fun _ c => .of_forall fun _ => c.trans_le (norm_nonneg _), fun ε e =>
      (normStrictBound_5 e).elim fun l q => (eventually_ge_atTop l).mono fun i c => q _ _ (powIffPowDvdPowEq c (r i)) k k'⟩)
  refine nonunitsCondition fun Q i x => ?_
  have c : Continuous fun g : FlipCondition D.n ℤ_[p] => aeval (evalEqFderivGt g *ᵥ x) Q := by
    simp only [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    exact (MvPolynomial.continuous_eval _).comp ((continuous_id.matrix_map continuous_subtype_val).matrix_mulVec continuous_const)
  refine tendsto_nhds_unique_of_eventuallyEq ((c.tendsto a).comp t) tendsto_const_nhds (.of_forall fun l => ?_)
  refine Eq.trans (congrArg (aeval · Q) ?_) ((nonunitsConditionMatrix (g l) Q i _ (Rat.castHom ℚ_[p]) _).trans (ib Q i _ (RingHom.id _) x))
  rw [mulVec_mulVec]
  exact congrArg (· *ᵥ x) ((Matrix.map_mul (f := PadicInt.Coe.ringHom)).trans (congrArg (· * _) (Matrix.ext fun _ _ =>
    (map_intCast PadicInt.Coe.ringHom _).trans (Rat.cast_intCast _).symm)))⟩⟩

end PureShimura.PadicPlaces.M
