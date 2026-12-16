import P.PadicFrobeniusMethod.WeightSupportedMatrices.MtPass

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction subringInProof Eqv isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 natDegreeBound)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p n : ℕ}
theorem castEqMatrix (α β : FlipCondition n ℚ) : matrixInProof_3.idealEqFinrank (α * β) = matrixInProof_3.idealEqFinrank α * matrixInProof_3.idealEqFinrank β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem singleIdentity_4 : matrixInProof_3.idealEqFinrank (1 : FlipCondition n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrixIdentity_83 (k : ℕ) (α : FlipCondition n ℚ) : matrixInProof_10 p ((k : ℚ) • α) = (k : expAevalIdentity p) • matrixInProof_10 p α := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact map_nsmul (subringMonomial p).mapMatrix k α
theorem iffMatrixMatrix {a : FlipCondition n (expAevalIdentity p)} : SubfieldCoprimeCondition 1 a 0 ↔ ∀ q, PosLinMonLinData q 1 a := by simp [normIff_2]
theorem matrixIdentity_1081 (t : MatrixMvPolynomialCondition D.n ℚ) : ad D.L (expAevalIdentity p) (isAdicCompleteIdeal_2 p t) = matrixInProof_10 p (ad D.L ℚ t) := Matrix.ext fun i j => funext fun q => by
  simp [ad, isAdicCompleteIdeal_2, matrixInProof_10, Matrix.sum_apply]
theorem matrixIdentity_138 {t : MatrixMvPolynomialCondition D.n ℚ} {θ : FlipCondition D.n ℚ} (h : θ ∈ Algebra.adjoin ℚ {ad D.L ℚ t}) {g : FlipCondition D.n (expAevalIdentity p)} (a : Lie.IsUnitCondition D.L g)
    (f : g *ᵥ isAdicCompleteIdeal_2 p t = isAdicCompleteIdeal_2 p t) : g * matrixInProof_10 p θ = matrixInProof_10 p θ * g := by
  induction h using Algebra.adjoin_induction with
  | mem z hz => rw [Set.mem_singleton_iff.1 hz, ← matrixIdentity_1081, a.2, f]
  | algebraMap r =>
    rw [show matrixInProof_10 p (algebraMap ℚ (FlipCondition D.n ℚ) r) = scalar _ (subringMonomial p r) from diagonal_map (map_zero (subringMonomial p))]
    exact (scalar_commute _ (fun _ => Commute.all _ _) g).symm
  | add x y _ _ hx hy => rw [show matrixInProof_10 p (x + y) = matrixInProof_10 p x + matrixInProof_10 p y from map_add (subringMonomial p).mapMatrix x y, mul_add, add_mul, hx, hy]
  | mul x y _ _ hx hy => rw [matrixIdentity_17, ← Matrix.mul_assoc, hx, Matrix.mul_assoc, hy, Matrix.mul_assoc]
theorem matIdentity {U : CoeffConstantZeroCondition D.n} {θ : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ submoduleInProof_2 U) (h : ∀ a ∈ U, θ *ᵥ a = a) : matrixInProof_3.algebraicIndependentEqZero θ y = y := by
  refine LinearMap.eqOn_span (f := (θ.map (Rat.cast : ℚ → ℝ)).mulVecLin) (g := LinearMap.id) ?_ hy
  rintro _ ⟨a, ha, rfl⟩
  exact funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) θ a i).symm.trans (by rw [h a ha]; rfl)
theorem valueEqZero_166 {a b : MatrixMvPolynomialCondition D.n ℚ} (h : ad D.L ℚ a *ᵥ b = 0) : ad D.L ℚ b *ᵥ a = 0 := funext fun k => by
  have := congrFun h k
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Finset.sum_mul,
    Pi.zero_apply] at this ⊢
  rw [Finset.sum_comm, ← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [D.L.alt i j k]; push_cast; ring
theorem matrixNormNonnegEq (hp : p.Prime) (h3 : 3 < p) {u : ℕ → FlipCondition n ℤ} {γ : FlipCondition n (expAevalIdentity p)} (hu : subfieldInProof_3 u γ) {t : MatrixMvPolynomialCondition n ℤ}
    (h : ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ t - t) i) : γ *ᵥ isAdicCompleteIdeal_2 p (zeroLocusGt t) = isAdicCompleteIdeal_2 p (zeroLocusGt t) := by
  let Z : FlipCondition n ℤ := .of fun i _ => t i
  have : γ * matrixInProof_10 p (isAlgebraicIff Z) = matrixInProof_10 p (isAlgebraicIff Z) := aEqB_6 hp h3 fun M l => normIff_2.2 fun q => by
    refine ((normIff_2.1 (hu M l.1 l.2.2) q).coeffMemW (haPowZero (norm_nonneg _)) (norm_nonneg _) (matrixInProof_126 _) (matrixInProof_126 Z)).symm.trans ?_
    choose k hk using fun i => h M i l.1
    refine matrixIdentity_17 _ _ ▸ mulIdentity_7 _ _ ▸ normIff_2.1 (matrixInProof_124 hp ⟨0, .of fun i _ => k i, Matrix.ext fun i j => ?_⟩) q
    simpa [isAlgebraicIff, Z, Matrix.mul_apply, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) (hk i)
  exact funext fun i => congrFun (congrFun this i) i
theorem existsNumMatrix {α : FlipCondition n ℚ} {A : FlipCondition n ℤ} {d : ℕ} (hd : d.Coprime p) (h0 : 0 < d) (a : isAlgebraicIff A = (d : ℚ) • α)
    (h : ∀ q : primesSubringMonomial p, PosLinMonLinData q 1 (matrixInProof_10 p α)) : ∃ B, isAlgebraicIff B = α := by
  refine ⟨.of fun i j => (α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one
    (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l hl e => denDivisibility (h ⟨⟨l, hl⟩, fun e' => ?_⟩ i j) e)⟩
  have h2 : α i j = Rat.divInt (A i j) d := by
    rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h0.ne'), mul_comm]
    exact (congrFun (congrFun a i) j).symm
  exact hl.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hd (e.trans (Int.natCast_dvd_natCast.1 (h2 ▸ Rat.den_dvd _ _))) (dvd_of_eq e'))
theorem matrixMapInjectiveEq (k : ℕ) (A : FlipCondition n ℤ) : isAlgebraicIff ((k : ℤ) • A) = (k : ℚ) • isAlgebraicIff A := Matrix.ext fun i j => by
  simp only [isAlgebraicIff, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
theorem MvPolynomialIsHomogeneousCondition_2.detIdentity_13 {N N' : ℕ} {α β : FlipCondition n ℚ} (h : MvPolynomialIsHomogeneousCondition_2 N α) (h' : MvPolynomialIsHomogeneousCondition_2 N' β) : MvPolynomialIsHomogeneousCondition_2 (N * N') (α * β) := by
  obtain ⟨a0, a1, A, B, a, b⟩ := h
  obtain ⟨b0Impl, b1Impl, A', B', a', b'⟩ := h'
  exact ⟨Nat.mul_pos a0 b0Impl, det_mul α β ▸ mul_ne_zero a1 b1Impl, A * A', B' * B,
    by rw [mulIdentity_7, a, a', smul_mul_smul_comm, Nat.cast_mul],
    by rw [mulIdentity_7, b, b', smul_mul_smul_comm, Matrix.mul_inv_rev, Nat.cast_mul, mul_comm]⟩
theorem MvPolynomialIsHomogeneousCondition_2.fderivIdentity {N : ℕ} {α β : FlipCondition n ℚ} (h : MvPolynomialIsHomogeneousCondition_2 N α) (e : β * α = 1) : MvPolynomialIsHomogeneousCondition_2 N β := by
  obtain ⟨a0, -, A, B, a, b⟩ := h
  exact ⟨a0, left_ne_zero_of_mul (b := α.det) (by rw [← det_mul, e, det_one]; exact one_ne_zero), B, A,
    by rw [b, inv_eq_left_inv e], by rw [a, inv_eq_right_inv e]⟩
theorem IsUnitMvPolynomialCondition.pow {N : ℕ} {η : FlipCondition n (expAevalIdentity p)} (h : IsUnitMvPolynomialCondition N η) (m : ℕ) : IsUnitMvPolynomialCondition (N ^ m) (η ^ m) :=
  ⟨pow_pos h.1 m, h.2.1.pow m, iffMatrixMatrix.2 fun q => by rw [Nat.cast_pow, ← smul_pow]; exact (iffMatrixMatrix.1 h.2.2.1 q).pow m,
    iffMatrixMatrix.2 fun q => by rw [Nat.cast_pow, ← inv_pow', ← smul_pow]; exact (iffMatrixMatrix.1 h.2.2.2 q).pow m⟩
theorem existsCoprime {d N : ℕ} {δ : FlipCondition D.n ℚ} (h : matrixInProof_3.DenEqvCondition D D d δ) (h' : MvPolynomialIsHomogeneousCondition_2 N δ) : matrixInProof_3.DenEqvCondition D D N δ := by
  obtain ⟨-, a, β, b, e, e', -⟩ := h
  obtain ⟨h0, -, A, B, hA, hB⟩ := h'
  rw [inv_eq_left_inv e] at hB
  exact ⟨h0, a, β, b, e, e', fun i j => ⟨(congrArg Rat.den (congrFun (congrFun hA i) j)).symm.trans (Rat.den_intCast _),
    (congrArg Rat.den (congrFun (congrFun hB j) i)).symm.trans (Rat.den_intCast _)⟩⟩
section
variable {a a' η : FlipCondition n (expAevalIdentity p)} {δ : FlipCondition n ℚ} {d N : ℕ} (e : a * a' = 1) (ha : ∀ q, PosLinMonLinData q 1 a ∧ PosLinMonLinData q 1 a') (hd : d.Coprime p)
  (totalDegreeIffEval : MvPolynomialIsHomogeneousCondition_2 d δ) (h : matrixInProof_10 p δ * a = a * η)
include e h in
theorem matrixEqMulEqOneComm : matrixInProof_10 p δ = cjImpl e (mul_eq_one_comm.1 e) η := by
  rw [show cjImpl e _ η = a * η * a' from rfl, ← h, Matrix.mul_assoc, e, Matrix.mul_one]
include e ha hd totalDegreeIffEval h
theorem matrixInProof_242 (hη : IsUnitMvPolynomialCondition N η) : MvPolynomialIsHomogeneousCondition_2 N δ := by
  obtain ⟨h0, h1, A, B, hA, hB⟩ := totalDegreeIffEval
  have k : ∀ {α : FlipCondition n ℚ} {A z}, isAlgebraicIff A = (d : ℚ) • α → matrixInProof_10 p α = a * z * a' → SubfieldCoprimeCondition 1 ((N : expAevalIdentity p) • z) 0 →
      ∃ B, isAlgebraicIff B = (N : ℚ) • α := fun hA e' c => existsNumMatrix hd h0 (by rw [matrixMapInjectiveEq, hA, smul_comm]) fun q => by
    rw [matrixIdentity_83, e', ← Matrix.smul_mul, ← Matrix.mul_smul]
    exact ((ha q).1.valuationIdentity_13 (iffMatrixMatrix.1 c q)).valuationIdentity_13 (ha q).2
  obtain ⟨A', hA'⟩ := k hA (matrixEqMulEqOneComm e h) hη.2.2.1
  obtain ⟨B', hB'⟩ := k hB (matrixEqA_4 h1 (by
    rw [matrixEqMulEqOneComm e h]
    exact (map_mul (cjImpl e _) η η⁻¹).symm.trans (by
      rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hη.2.1), map_one]))) hη.2.2.2
  exact ⟨hη.1, h1, A', B', hA', hB'⟩
theorem bMemO (hη : ValuationConditionSubfieldCondition_2 N η) : IsIntegral ℤ ((N : ℚ) • δ) := by
  obtain ⟨h0, -, A, -, hA, -⟩ := totalDegreeIffEval
  obtain ⟨-, d', h1, h2⟩ := hη
  let f : FlipCondition n ℤ →ₗ[ℤ] FlipCondition n ℚ := ((DistribSMul.toAddMonoidHom _ (d' : ℚ)⁻¹).comp
    (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom).toIntLinearMap
  refine isIntegral_of_submodule_noetherian (Algebra.adjoin ℤ {(N : ℚ) • δ}) (isNoetherian_of_le (t := LinearMap.range f) ?_) _
    (Algebra.self_mem_adjoin_singleton _ _)
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro z hz
  obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.1 hz
  obtain ⟨B, hB⟩ := existsNumMatrix (α := (d' : ℚ) • ((N : ℚ) • δ) ^ k) (A := (d' : ℤ) • ((N : ℤ) • A) ^ k) (hd.pow_left k) (pow_pos h0 k)
    (by rw [matrixMapInjectiveEq, powIdentity_76, matrixMapInjectiveEq, hA, smul_comm (N : ℚ), smul_pow, smul_comm, Nat.cast_pow]) fun q => by
      rw [matrixIdentity_83, matrixIdentity_103, matrixIdentity_83, matrixEqMulEqOneComm e h, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_pow, ← map_nsmul,
        ← Nat.cast_smul_eq_nsmul (expAevalIdentity p), ← Nat.cast_smul_eq_nsmul (expAevalIdentity p)]
      exact ((ha q).1.valuationIdentity_13 (iffMatrixMatrix.1 (h2 k) q)).valuationIdentity_13 (ha q).2
  exact ⟨B, show (d' : ℚ)⁻¹ • isAlgebraicIff B = _ by rw [hB, inv_smul_smul₀ (Nat.cast_ne_zero.2 h1.ne')]⟩
omit ha hd totalDegreeIffEval in
theorem minpolyBound_3 (q : primesSubringMonomial p) : (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree ≤ (minpoly ℚ δ).natDegree := by
  let φ : FlipCondition n ℚ →+* FlipCondition n ℚ_[q.1.1] := (Pi.evalRingHom (fun q : primesSubringMonomial p => ℚ_[q.1.1]) q).mapMatrix.comp
    ((cjImpl (mul_eq_one_comm.1 e) e).comp (subringMonomial p).mapMatrix)
  have h1 : φ.toRatAlgHom δ = η.map (· q) := congrArg (·.map (· q)) (show a' * matrixInProof_10 p δ * a = η by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, mul_eq_one_comm.1 e, Matrix.one_mul])
  have m := minpoly.monic (Matrix.isIntegral δ)
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ ?_) (m.map (algebraMap ℚ _)).ne_zero).trans Polynomial.natDegree_map_le
  rw [Polynomial.aeval_map_algebraMap, ← h1, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
end
theorem ValuationConditionSubfieldCondition_2.pow {N : ℕ} {η : FlipCondition n (expAevalIdentity p)} (h : ValuationConditionSubfieldCondition_2 N η) (m : ℕ) : ValuationConditionSubfieldCondition_2 (N ^ m) (η ^ m) :=
  let ⟨a, d, b, c⟩ := h
  ⟨pow_pos a m, d, b, fun k => by rw [Nat.cast_pow, ← smul_pow, ← pow_mul]; exact c _⟩
variable [Fact p.Prime] {e : padicAlgCl D C p}
theorem KillingFormToSubmoduleCondition.fieldIdentity {P : Pt e} {y a E} (h : KillingFormToSubmoduleCondition P ⟨y, a, E⟩) (E' : subringInProof_4 e) : KillingFormToSubmoduleCondition P ⟨y, a, E'⟩ := by
  obtain ⟨P', Q', a1, ⟨d, c, α, hk, e1, e2, -⟩, a2⟩ := h
  obtain ⟨-, -, β, -, e3Impl, -⟩ := id hk
  exact ⟨P', ⟨Q'.y, Q'.a, E' * matrixInProof_3.idealEqFinrank β⟩, a1, ⟨d, c, α, hk, e1, e2, by rw [Matrix.mul_assoc, ← castEqMatrix, e3Impl, singleIdentity_4, Matrix.mul_one]⟩, a2⟩
theorem matrixEqMul_12 {Z : Pt e} {η j} {𝔱 : CoeffConstantZeroCondition D.n} (h : Eq (Z.existsDetNatAbs η) (Z.finrankIdentity j)) (z : Z.a * Z.a⁻¹ = 1) (ta : subalgebraExpSym Z.a 𝔱 η) :
    ∃ β, DetTopCondition D 𝔱 β ∧ matrixInProof_10 p β * Z.a = Z.a * η := by
  obtain ⟨d, -, α, ⟨-, -, β, b, e1, -⟩, -, e2, -⟩ := h
  have e3Impl : matrixInProof_10 p β * Z.a = Z.a * η := (congrArg (matrixInProof_10 p β * ·) e2).trans (by
    rw [← Matrix.mul_assoc, ← matrixIdentity_17, e1, matrixIdentity_22, Matrix.one_mul]; rfl)
  refine ⟨β, ⟨b, left_ne_zero_of_mul (b := α.det) (by rw [← det_mul, e1, det_one]; exact one_ne_zero), fun x hx => injectiveInProof_64 (p := p) ?_⟩, e3Impl⟩
  have := ta x hx
  rwa [← e3Impl, mulVec_mulVec, Matrix.mul_assoc, z, Matrix.mul_one, matrixIdentity_136] at this
omit [Fact p.Prime] in
theorem leTopLeRfl {e : Loc p} {Λ ϱ} (h : e.DimFinrankCondition Λ ϱ) : e.DimFinrankCondition ⊤ ϱ :=
  ⟨isEmptyOrNonemptyZeroDivLe le_top le_rfl h.1, h.2.1, fun τ a => ⟨isEmptyOrNonemptyZeroDivLe le_top le_rfl (h.2.2 τ a).1, (h.2.2 τ a).2⟩⟩

def Le (Z a : ℝ) (i : ℕ) : Prop := 2 ≤ Z ∧ 0 ≤ a ∧ a ≤ Z ^ i
section
variable {Z a b : ℝ} {i j : ℕ}
theorem Le.mul (h : Le Z a i) (h' : Le Z b j) : Le Z (a * b) (i + j) :=
  ⟨h.1, mul_nonneg h.2.1 h'.2.1, pow_add Z i j ▸ mul_le_mul h.2.2 h'.2.2 h'.2.1 (h.2.1.trans h.2.2)⟩
theorem Le.pow (h : Le Z a i) (k : ℕ) : Le Z (a ^ k) (i * k) :=
  ⟨h.1, pow_nonneg h.2.1 k, pow_mul Z i k ▸ pow_le_pow_left₀ h.2.1 h.2.2 k⟩
theorem Le.up (h : Le Z a i) (e : i ≤ j) : a ≤ Z ^ j := h.2.2.trans (pow_le_pow_right₀ (by linarith [h.1]) e)
theorem Le.add (h : Le Z a i) (h' : Le Z b j) : Le Z (a + b) (i + j + 1) := ⟨h.1, add_nonneg h.2.1 h'.2.1, by
  have := h.up (Nat.le_add_right i j)
  have := h'.up (Nat.le_add_left j i)
  rw [pow_succ]
  nlinarith [h.1, h.2.1]⟩
theorem Le.subringLinearMap (h : Le Z a i) (h0 : 0 ≤ b) (e : b ≤ a) : Le Z b i := ⟨h.1, h0, e.trans h.2.2⟩
theorem Le.c (h : 2 ≤ Z) (c : ℕ) : Le Z c c := ⟨h, c.cast_nonneg, (by exact_mod_cast Nat.lt_two_pow_self.le : (c : ℝ) ≤ 2 ^ c).trans
  (pow_le_pow_left₀ two_pos.le h c)⟩
theorem Le.nonnegativeInProof {a b : ℕ} (h : Le Z a i) (e : b ≤ a) : Le Z b i := h.subringLinearMap b.cast_nonneg (Nat.cast_le.2 e)
theorem Le.dNotMemAdjoin {a b : ℕ} (h : Le Z a i) (h' : Le Z b j) : Le Z (a * b : ℕ) (i + j) := Nat.cast_mul (α := ℝ) a b ▸ h.mul h'
theorem Le.sumLeMul {a b : ℕ} (h : Le Z a i) (h' : Le Z b j) : Le Z (a + b : ℕ) (i + j + 1) := Nat.cast_add (R := ℝ) a b ▸ h.add h'
theorem Le.valuationIdentity_7 {a : ℕ} (h : Le Z a i) (k : ℕ) : Le Z (a ^ k : ℕ) (i * k) := Nat.cast_pow (α := ℝ) a k ▸ h.pow k
end
theorem logBound_111 (a k : ℕ) : Real.log (a ^ k : ℕ) ≤ (k * a : ℕ) := by
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Real.log_le_self a.cast_nonneg) k.cast_nonneg

end PureShimura.PadicFrobenius
