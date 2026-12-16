import P.PureShimuraVarieties.AdelicGaloisAction.CoePadicInt

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicPlaces.M
open Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.Z.subringInProof
open MvPolynomial (eval X aeval)
variable {p n : ℕ} [hp : Fact p.Prime] {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {S : mvPolynomialInProof_6 p → (valuationSubringArithmeticAction → FlipCondition D.n ℤ_[p]) → FlipCondition D.n ℂ} {u : mvPolynomialInProof_6 p}
  {ρ ρ' : valuationSubringArithmeticAction → FlipCondition D.n ℤ_[p]} {y : MatrixMvPolynomialCondition D.n ℝ} {θ θ' : MatrixMvPolynomialCondition D.n ℂ} {b : Finset ℂ}

lemma mulIdentity_168 (a b : FlipCondition n ℤ_[p]) : evalEqFderivGt (a * b) = evalEqFderivGt a * evalEqFderivGt b := Matrix.map_mul (f := PadicInt.Coe.ringHom)
omit hp in
lemma continuousOnGtFderiv_2 {K ι : Type} [Field K] [Fintype ι] (ν : AbsoluteValue K ℝ) (P : MvPolynomial ι K) (z : ι → K) {η : ℝ} (h : 0 < η) :
    ∃ ε > 0, ∀ z', (∀ i, ν (z' i - z i) < ε) → ν (eval z' P - eval z P) < η := by
  letI := ν.toNormedField
  obtain ⟨ε, e, k⟩ := Metric.continuous_iff.1 P.continuous_eval z η h
  exact ⟨ε, e, fun z' a => (dist_eq_norm _ _).symm.trans_lt (k z' ((dist_pi_lt_iff e).2 fun i => (dist_eq_norm _ _).trans_lt (a i)))⟩
lemma subalgebraBound_2 {σ : valuationSubringArithmeticAction} (h : σ ∈ u.G b) : σ ∈ u.G ∅ := ⟨h.1, h.2.1, by simp⟩
lemma volumeProd (r : u.InlCondition ∅ ρ) (a : u.IsAlgebraicSubringCondition b) : u.InlCondition b ρ := ⟨a, r.2.1, fun σ s τ t => r.2.2.1 σ (subalgebraBound_2 s) τ (subalgebraBound_2 t),
  fun ε e => (r.2.2.2 ε e).imp fun _ h => ⟨h.1, fun σ s => h.2 σ (subalgebraBound_2 s)⟩⟩
lemma oneIdentity_415 (r : u.InlCondition ∅ ρ) (j : ℕ) : ∃ b, u.IsAlgebraicSubringCondition b ∧ ∀ σ ∈ u.G ∅, (∀ a ∈ b, σ a = a) → fractionRingAlgebraMap j (ρ σ) = 1 :=
  (r.2.2.2 _ (zpow_pos (Nat.cast_pos.2 hp.out.pos) (-j : ℤ))).imp fun _ h => ⟨h.1, fun σ s f =>
    (normIff_7.2 fun k k' => (h.2 σ s f k k').le).trans (map_one _)⟩
omit hp in
lemma ofRealIdentity_8 {g : FlipCondition D.n ℂ} (i : IsUnit g) (a : MvPolynomialIsHomogeneousCondition D.L g) (e : g * ad D.L ℂ θ = ad D.L ℂ θ' * g) : θ' = g *ᵥ θ :=
  injectiveLieAlgebra D.mem (i.mul_right_cancel (e.symm.trans (a θ)))
lemma aevalEqPolynomial (s : MatrixMatrixCondition_2 S) (r : u.InlCondition ∅ ρ) (a : ∀ σ ∈ u.G ∅, MvPolynomialIsHomogeneousCondition D.L (ρ σ)) : ∃ θ, S u ρ = ad D.L ℂ θ := by
  have aevalEqOptionEquivLeft : ∀ {R : Type} [CommRing R] (j : ℚ_[p] →+* R) (A : FlipCondition D.n R) i k l, ev j ((mvPolynomialX _ _ _ * ad D.L _ (Pi.single i 1) -
      ad D.L _ (mvPolynomialX _ _ _ *ᵥ Pi.single i 1) * mvPolynomialX _ _ _ : FlipCondition D.n _) k l) A =
      (A * ad D.L R (Pi.single i 1) - ad D.L R (A *ᵥ Pi.single i 1) * A) k l := fun j A i k l => by
    change (MvPolynomial.eval₂Hom j fun i : Fin D.n × Fin D.n => A i.1 i.2).mapMatrix _ k l = _
    have : (MvPolynomial.eval₂Hom j fun i : Fin D.n × Fin D.n => A i.1 i.2).mapMatrix (mvPolynomialX _ _ _) = A :=
      Matrix.ext fun k l => MvPolynomial.eval₂Hom_X' j (fun i : Fin D.n × Fin D.n => A i.1 i.2) (k, l)
    rw [map_sub, map_mul, map_mul, algebraMapIdentity_2, algebraMapIdentity_2, mapMatrixIdentity, singleIdentity_6, this]
  have k1Impl : ∀ i, ad D.L ℂ (S u ρ *ᵥ Pi.single i 1) = S u ρ * ad D.L ℂ (Pi.single i 1) - ad D.L ℂ (Pi.single i 1) * S u ρ := fun i =>
    (sub_eq_zero.1 (Matrix.ext fun k l => by
      have t := s.loc u ∅ ρ _ r (fun σ m => (aevalEqOptionEquivLeft _ _ i k l).trans (congrFun (congrFun (sub_eq_zero.2
        (mapMatrixInProof PadicInt.Coe.ringHom (a σ m) _)) k) l)) 2
      generalize S u ρ = Θ at t ⊢
      have e : ∀ A B E : FlipCondition D.n (Polynomial ℂ), ∀ x : Polynomial ℂ, (1 + x • A) * E - (E + x • B) * (1 + x • A) =
          x • (A * E - E * A - B) - x ^ 2 • (B * A) := fun A B E x => by
        simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module
      rw [aevalEqOptionEquivLeft, show ∑ i ∈ Finset.range 2, (Polynomial.X : Polynomial ℂ) ^ i • (((i.factorial : ℂ)⁻¹ • Θ ^ i).map Polynomial.C) =
        1 + (Polynomial.X : Polynomial ℂ) • Polynomial.C.mapMatrix Θ by simp [Finset.sum_range_succ], add_mulVec, one_mulVec, smul_mulVec, addIdentity_2, matrixMapSmulEq,
        e, ← singleIdentity_6 Polynomial.C, ← mapMatrixIdentity, ← algebraMapIdentity_2, ← algebraMapIdentity_2, ← map_mul, ← map_mul, ← map_sub, ← map_sub] at t
      exact (Polynomial.coeff_C_zero.symm.trans (Polynomial.coeff_X_mul _ 0).symm).trans
        (Polynomial.X_pow_dvd_iff.1 ((dvd_sub_left (dvd_mul_right _ _)).1 t) 1 one_lt_two))).symm
  refine existsIsUnitTraceLinearMap D.mem fun x => ?_
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, sumIdentity_2, matrixMapSmulEq, k1Impl, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]
omit hp in
lemma totalDegreeEqElim {A : FlipCondition n ℤ} {α : FlipCondition n ℚ} {q : ℚ} (q0 : q ≠ 0) (h : isAlgebraicIff A = q • α) : A.det = 0 ↔ α.det = 0 := by
  rw [← Int.cast_eq_zero (α := ℚ), Int.cast_det, show A.map _ = q • α from h, det_smul, mul_eq_zero, or_iff_right (pow_ne_zero _ q0)]
lemma factorialBoundCut (fn : YUCondition) {σ : valuationSubringArithmeticAction} {α : FlipCondition D.n ℚ} {A : FlipCondition D.n ℤ} {q : ℚ} (hA : isAlgebraicIff A = q • α) (i : D.Hom D α) {a a' : FlipCondition D.n ℤ_[p]}
    (m : intermediateFieldMatrix C σ y y a) (m' : intermediateFieldMatrix C σ (matrixInProof_4 α *ᵥ y) (matrixInProof_4 α *ᵥ y) a') :
    ∃ β B, isAlgebraicIff B = q • β ∧ D.Hom D β ∧ matrixInProof_4 α *ᵥ y = matrixInProof_4 β *ᵥ y ∧ a' * residueIdentity A = residueIdentity B * a := by
  obtain ⟨w, k, r⟩ := mk_iff.1 m
  obtain ⟨w', k', r'⟩ := mk_iff.1 m'
  obtain ⟨v, k₁, o⟩ := C.inv _ _ _ _ k
  obtain ⟨β, j, ⟨d, A₀, B₀, d0, h1, h2, l⟩, e⟩ := fn D D C C σ α y y _ w w' i k k'
  have c : ExpSymMatrixCondition w := (C.wf _ _ _ _ k).2.2.2.1
  have c' : ExpSymMatrixCondition w' := (C.wf _ _ _ _ k').2.2.2.1
  have e1 := mapMatrixEqMul l
  rw [mulEqSurjective w' fun _ => A₀, mulEqSurjective (fun _ => B₀) w, ofRealHomInProof, ofRealHomInProof, isAlgebraicIff, isAlgebraicIff, h1, h2, map_smul, map_smul, mul_smul_comm, smul_mul_assoc,
    overEqLift d0] at e1
  have e2 : mvPolynomialIsHomogeneous_2 (fun N => w' N * A) = idealSpan_2 (q • β) * mvPolynomialIsHomogeneous_2 w := by
    rw [mulEqSurjective w' fun _ => A, ofRealHomInProof, hA, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, e1]
  obtain ⟨B, hB⟩ := existsNumMatrix ((c'.mul (.const A)).mul (C.wf _ _ _ _ k₁).2.2.2.1) (β := q • β) (by
    rw [mulEqSurjective (fun N => w' N * A) v, e2, mul_assoc, ← mulEqSurjective, mapMatrixEqMul (v := fun _ => 1) fun N p => expSym_9 (o N p), submonoidDepCondition, mul_one])
  rw [hB, ← ofRealHomInProof, ← mulEqSurjective] at e2
  exact ⟨β, B, hB.symm, j, e, xEqY_32 fun j => by
    rw [map_mul, map_mul, r, r', residueIdentity_2, residueIdentity_2, ← map_mul, ← map_mul]
    exact expSymIffCastRingHom.1 ((subalgebraIffIdeal (c'.mul (.const A)) ((ExpSymMatrixCondition.const B).mul c)).2 e2 _ inlGtInr)⟩
lemma castHomIdentity (fn : YUCondition) (s : MatrixMatrixCondition_2 S) {q : ℕ} {α : FlipCondition D.n ℚ} (h : matrixInProof_3.DenEqvCondition D D q α) (v : Val C S u y θ) (v' : Val C S u (matrixInProof_3.algebraicIndependentEqZero α y) θ') :
    θ' = α.map (Rat.castHom ℂ) *ᵥ θ := by
  classical
  obtain ⟨q0, i, α', -, -, e, d⟩ := h
  obtain ⟨⟨m, -⟩, ρ, k, r, t⟩ := v
  obtain ⟨-, ρ', k', r', t'⟩ := v'
  have q1Impl : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  obtain ⟨A, hA⟩ : ∃ A : FlipCondition D.n ℤ, isAlgebraicIff A = (q : ℚ) • α := ⟨fun i j => (q * α i j).num, Matrix.ext fun i j =>
    Rat.coe_int_num_of_den_eq_one (d i j).1⟩
  have a0 := (isUnit_det_of_right_inverse e).ne_zero
  obtain ⟨K, hK⟩ := AutomorphicForms.P.sqrtBound (D := AutomorphicForms.P.normLeC m)
  have valuationLePow : ∀ β B, isAlgebraicIff B = (q : ℚ) • β → D.Hom D β → β.det ≠ 0 → ∀ i j, |(B i j : ℝ)| ≤ q * (K * (1 + ‖matrixInProof_4 β *ᵥ y‖)) :=
    fun β B h j z k l => by
    have : (B k l : ℝ) = q * matrixInProof_4 β k l := by simpa [matrixInProof_4] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun h k) l)
    rw [this, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hK (matrixInProof_4 β) ⟨(((Rat.castHom ℝ).map_det β).symm.trans_ne ((map_ne_zero _).2 z)).isUnit,
      (matrixIdentity_14 j :)⟩ k l).1 q.cast_nonneg
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (q * (K * (1 + ‖matrixInProof_4 α *ᵥ y‖)) + q * (K * (1 + ‖matrixInProof_4 α *ᵥ y‖))) (Nat.one_lt_cast.2 hp.out.one_lt)
  obtain ⟨b, b1Impl, b2Impl⟩ := oneIdentity_415 r N
  obtain ⟨b', b3Impl, b4Impl⟩ := oneIdentity_415 r' N
  have al : u.IsAlgebraicSubringCondition (b ∪ b') := fun a h => (Finset.mem_union.1 h).elim (b1Impl a) (b3Impl a)
  have c := s.valuationIdentity_10 u _ ρ ρ' (evalEqFderivGt (residueIdentity A)) (volumeProd r al) (volumeProd r' al) fun σ g => by
    obtain ⟨β, B, h, j, e1, e2⟩ := factorialBoundCut fn hA i (k σ (subalgebraBound_2 g)) (k' σ (subalgebraBound_2 g))
    have z : β.det ≠ 0 := fun z => a0 ((totalDegreeEqElim q1Impl hA).1 (by
      have := congrArg det e2
      rwa [det_mul, det_mul, residueIdentity, ← RingHom.map_det, ← RingHom.map_det, (totalDegreeEqElim q1Impl h).2 z, map_zero, zero_mul,
        ((isUnit_iff_isUnit_det _).1 (lieInProof_17 (k' σ (subalgebraBound_2 g))).1).mul_right_eq_zero, eq_intCast, Int.cast_eq_zero] at this))
    have := congrArg (fractionRingAlgebraMap N) e2
    rw [map_mul, map_mul, b2Impl σ (subalgebraBound_2 g) fun a h => g.2.2 a (Finset.mem_union_left _ h),
      b4Impl σ (subalgebraBound_2 g) fun a h => g.2.2 a (Finset.mem_union_right _ h), one_mul, mul_one, residueIdentity_2, residueIdentity_2] at this
    obtain rfl : A = B := sub_eq_zero.1 (Matrix.ext fun k l => Int.eq_zero_of_abs_lt_dvd (expSymIffCastRingHom.2 this k l) (by
      have := ((abs_sub _ _).trans (add_le_add (valuationLePow _ _ hA i a0 k l) (e1 ▸ valuationLePow _ _ h j z k l :))).trans_lt hN
      exact_mod_cast this))
    rw [← mulIdentity_168, ← mulIdentity_168, e2]
  rw [t, t', show (evalEqFderivGt (residueIdentity A)).map u.j = (q : ℂ) • α.map (Rat.castHom ℂ) from Matrix.ext fun k l =>
    (map_intCast (u.j.comp PadicInt.Coe.ringHom) _).trans (by
      simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun hA k) l)), smul_mul_assoc, mul_smul_comm] at c
  exact ofRealIdentity_8 (((isUnit_iff_isUnit_det α).2 a0.isUnit).map (Rat.castHom ℂ).mapMatrix) (mapMatrixInProof _ i.1)
    (smul_right_injective _ (Nat.cast_ne_zero.2 q0.ne') c)
lemma toRingHomIdentity_9 (s : MatrixMatrixCondition_2 S) {u' : mvPolynomialInProof_6 p} {τ : valuationSubringArithmeticAction} {y' : MatrixMvPolynomialCondition D.n ℝ} {a : FlipCondition D.n ℤ_[p]} (i : subsemiringDep u u' τ) (m : intermediateFieldMatrix C τ y y' a)
    (v : Val C S u y θ) (v' : Val C S u' y' θ') : θ' = (evalEqFderivGt a).map u'.j *ᵥ (τ.toRingHom ∘ θ) := by
  obtain ⟨-, ρ, k, r, t⟩ := v
  obtain ⟨-, ρ', k', r', t'⟩ := v'
  obtain ⟨b, m', e⟩ := invEqOfMulEqOneRightEq m
  have e' : ∀ c, a * (b * c) = c := fun c => by rw [← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  have r1 : u'.InlCondition ∅ fun σ => b * (ρ' σ * a) := ⟨r'.1, by simp only [r'.2.1, one_mul, e], fun σ g σ' g' => by
    simp only [r'.2.2.1 σ g σ' g', mul_assoc, e'], fun ε p => (normStrictBound_5 p).elim fun j q => (oneIdentity_415 r' j).imp fun c h => ⟨h.1, fun σ g f =>
      q _ _ (by rw [map_mul, map_mul, h.2 σ g f, one_mul, ← map_mul, e])⟩⟩
  have c := s.valuationIdentity_10 u' ∅ _ ρ' (evalEqFderivGt a) r1 r' fun σ _ => by rw [← mulIdentity_168, ← mulIdentity_168, e']
  rw [s.nat u u' τ.toRingHom ∅ ∅ ρ _ i.1 (fun a => (i.2 a).2) r r1 fun σ g σ' g' h => aEqB_52
    ((show τ⁻¹ * (σ' * τ) = σ from RingEquiv.ext fun z => τ.symm_apply_eq.2 (h ⟨z, trivial⟩ ⟨_, trivial⟩ rfl)) ▸
      mulEqAdd_5 (mulEqAdd_5 m (k' σ' g')) m' :) (k σ g), t, t', show (ad D.L ℂ θ).map τ.toRingHom = _ from algebraMapIdentity_2 τ.toRingHom θ] at c
  exact ofRealIdentity_8 ((lieInProof_17 m).1.map (u'.j.comp PadicInt.Coe.ringHom).mapMatrix) (mapMatrixInProof (u'.j.comp PadicInt.Coe.ringHom) (lieInProof_17 m).2) c

omit hp in
theorem repInr : YUConditionSubgroupZModCondition_3 := fun fn _ rep inr oneDivPosOfNatDvdMulRight D C p _ S s => by
  have ex : ∀ (u : mvPolynomialInProof_6 p) y, RationalPointInProof C u.K y → ∃ θ, Val C S u y θ := fun u y h => by
    obtain ⟨ρ, k, r⟩ := (rep D C p).2.2 _ y h
    have r' : u.InlCondition ∅ ρ := ⟨by simp [mvPolynomialInProof_6.IsAlgebraicSubringCondition], r.1, fun σ g τ g' => r.2.1 σ g.2.1 τ g'.2.1, fun ε e =>
      (r.2.2 ε e).imp fun b h => ⟨h.1, fun σ g => h.2 σ g.2.1⟩⟩
    exact (aevalEqPolynomial s r' fun σ g => (lieInProof_17 (k σ g.2.1)).2).imp fun θ e => ⟨h, ρ, fun σ g => k σ g.2.1, r', e⟩
  refine ⟨fun u y h => existsUnique_of_exists_of_unique (ex u y h) fun θ θ' ⟨_, ρ, k, r, t⟩ ⟨_, ρ', k', r', t'⟩ => injectiveLieAlgebra D.mem ?_,
    fun Q i => ⟨fun u u' τ y y' θ θ' a j m n v v' => ?_, fun u j α y θ θ' h n v v' => ?_, fun u y θ c η ⟨m, ρ, k, r, t⟩ n hValuePos_3 => ?_⟩⟩
  · simpa [t, t'] using s.valuationIdentity_10 u ∅ ρ ρ' 1 r r' fun σ g => by rw [aEqB_52 (k σ g) (k' σ g), one_mul, mul_one]
  · rw [toRingHomIdentity_9 s j m v v', n Q i, ← polynomialIdentity_3]; rfl
  · rw [castHomIdentity fn s h v v', n Q i]
  obtain ⟨π, hπ⟩ := (matrixInProof_14 D.L ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (injectiveLieAlgebra D.mem))
  obtain ⟨P, hP⟩ : ∃ P : addSubmonoidInProof D.n ℂ, ∀ θ, eval (fun i => ad D.L ℂ θ i.1 i.2) P = aeval θ Q :=
    ⟨aeval (fun l => ∑ i, X i * .C (π (single i.1 i.2 1) l)) Q, fun θ => (polynomialIdentity_3 _ _ _).trans (congrArg (aeval · Q) (funext fun l => by
      refine Eq.trans ?_ (congrFun ((congrArg π (matrix_eq_sum_single _).symm).trans (LinearMap.congr_fun hπ θ)) l)
      simp only [Function.comp_apply, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Fintype.sum_prod_type, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrFun ((π.map_smul _ _).symm.trans
        (congrArg π ((smul_single _ _ _ _).trans (congrArg _ (mul_one _))))) l))⟩
  obtain ⟨ε, e0, he⟩ := continuousOnGtFderiv_2 u.v.ν P (fun i => ad D.L ℂ θ i.1 i.2) hValuePos_3
  obtain ⟨η', e1, h1⟩ := s.continuousOnGtFderiv_2 u ∅ ρ r ε e0
  obtain ⟨ε', e2, h2⟩ := oneDivPosOfNatDvdMulRight D C p u.v y c η' m.1 n e1
  refine ⟨ε', e2, fun y' θ' v h => ?_⟩
  obtain ⟨γ, g, h3⟩ := h2 y' v.1.1 h
  obtain ⟨θ₁, v₁⟩ := ex u (arithmeticAction γ y') ⟨addSubgroupMembership g v.1.1, v.1.2.1, fun i j => (mulDivMulLeftMulNeZeroIffLeftEq (arithmeticActionInProof_2 (b3Impl C) g v.1.1) j i).symm ▸ v.1.2.2 i j⟩
  have q := castHomIdentity (α := matrixInProof_3.isAlgebraicIff γ.1) fn s ⟨one_pos, (subsemiringDep_4 g).2.2, _, (subsemiringDep_4 (inv_mem g)).2.2, (idealIdentityIdentity γ).2, (idealIdentityIdentity γ).1, fun i j =>
    ⟨by simp, by simp [algebraMapIffMul]⟩⟩ v ((arithmeticActionIdentity_13 γ y').symm ▸ v₁ :)
  obtain ⟨-, ρ₁, k₁, r₁, t₁⟩ := v₁
  rw [← (inr D C p).1 γ g Q i _ (Rat.castHom ℂ) θ', ← q, ← hP, ← hP]
  exact he _ fun i => by simpa only [t, t₁, Matrix.sub_apply] using h1 ρ₁ r₁ (fun σ g => h3 σ _ _ g.1 (k σ g) (k₁ σ g)) i.1 i.2

end PureShimura.PadicPlaces.M
