import P.PadicFrobeniusMethod.FrobeniusEigenvalues.NormIntCastLtOneIffIsUltrametricDist

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction subringInProof Eqv isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
variable {D : Dt} {p n : ℕ}
theorem mulIdentity_6 (α β : FlipCondition D.n ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_3.algebraicIndependentEqZero (α * β) y = matrixInProof_3.algebraicIndependentEqZero α (matrixInProof_3.algebraicIndependentEqZero β y) := by
  unfold matrixInProof_3.algebraicIndependentEqZero
  rw [mulVec_mulVec]
  exact congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))
theorem adjoinIff (y : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_3.algebraicIndependentEqZero (1 : FlipCondition D.n ℚ) y = y := by
  unfold matrixInProof_3.algebraicIndependentEqZero
  rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem mvPowerSeriesIdentity_3 : D.Hom D 1 := ⟨fun x => by simp, fun y h => show matrixInProof_3.algebraicIndependentEqZero 1 y ∈ D.X by rwa [adjoinIff]⟩
theorem mulEqAntidiagonal {α β : FlipCondition D.n ℚ} (a : D.Hom D α) (b : D.Hom D β) : D.Hom D (α * β) :=
  ⟨fun x => by rw [Matrix.mul_assoc, b.1, ← Matrix.mul_assoc, a.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y h => show matrixInProof_3.algebraicIndependentEqZero (α * β) y ∈ D.X by rw [mulIdentity_6]; exact a.2 _ (b.2 y h)⟩
theorem botLtIdentity : matrixInProof_3.DenEqvCondition D D 1 1 := ⟨one_pos, mvPowerSeriesIdentity_3, 1, mvPowerSeriesIdentity_3, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem mulVecMulVecSubmoduleIdentityEq {α : FlipCondition D.n ℚ} (a : D.Hom D α) (x z : MatrixMvPolynomialCondition D.n ℚ) : ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ z = α *ᵥ ad D.L ℚ x *ᵥ z := by
  rw [mulVec_mulVec, mulVec_mulVec, a.1]
theorem submoduleIdentity_3 (β : FlipCondition D.n ℚ) {U : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ submoduleInProof_2 U) : matrixInProof_3.algebraicIndependentEqZero β y ∈ submoduleInProof_2 (U.map β.mulVecLin) := by
  refine (Submodule.span_le (p := (submoduleInProof_2 (U.map β.mulVecLin)).comap (β.map (Rat.cast : ℚ → ℝ)).mulVecLin)).2 ?_ h
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.subset_span ⟨_, ⟨x, hx, rfl⟩, funext fun i => RingHom.map_mulVec (Rat.castHom ℝ) β x i⟩
variable {α β δ δ' : FlipCondition D.n ℚ} {𝔱 : CoeffConstantZeroCondition D.n} {x : MatrixMvPolynomialCondition D.n ℝ}
theorem DetTopCondition_2.map (h : DetTopCondition_2 D 𝔱 x) (b : D.Hom D β) (e : β * α = 1) (e' : α * β = 1) :
    DetTopCondition_2 D (𝔱.map β.mulVecLin) (matrixInProof_3.algebraicIndependentEqZero β x) := by
  refine ⟨⟨b.2 x h.1.1, ?_, submoduleIdentity_3 β h.1.2.2⟩, fun z => ⟨?_, fun k => ⟨α *ᵥ z, (h.2 _).2 fun a ha => ?_, ?_⟩⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    exact ⟨_, h.1.2.1 a ha a' ha', (mulVecMulVecSubmoduleIdentityEq b a a').symm⟩
  · rintro ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    exact (mulVecMulVecSubmoduleIdentityEq b a' a).trans (by rw [(h.2 a).1 ha a' ha', mulVec_zero])
  · have := mulVecMulVecSubmoduleIdentityEq b a (α *ᵥ z)
    rw [mulVec_mulVec z β α, e, one_mulVec, show ad D.L ℚ (β *ᵥ a) *ᵥ z = 0 from k _ ⟨a, ha, rfl⟩] at this
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← e', ← mulVec_mulVec, ← this, mulVec_zero]
  · show β *ᵥ α *ᵥ z = z
    rw [mulVec_mulVec, e, one_mulVec]
theorem DetTopCondition.map (h : DetTopCondition D 𝔱 δ) (a : D.Hom D α) (b : D.Hom D β) (e : β * α = 1) (e' : α * β = 1) :
    DetTopCondition D (𝔱.map β.mulVecLin) (β * δ * α) := by
  refine ⟨mulEqAntidiagonal (mulEqAntidiagonal b h.1) a, ?_, ?_⟩
  · rw [det_mul, det_mul, mul_right_comm, ← det_mul, e, det_one, one_mul]
    exact h.2.1
  · rintro _ ⟨z, hz, rfl⟩
    show _ *ᵥ β *ᵥ z = β *ᵥ z
    rw [mulVec_mulVec, Matrix.mul_assoc, e', Matrix.mul_one, ← mulVec_mulVec, h.2.2 z hz]
theorem DetTopCondition.mul (h : DetTopCondition D 𝔱 δ) (h' : DetTopCondition D 𝔱 δ') : DetTopCondition D 𝔱 (δ * δ') := ⟨mulEqAntidiagonal h.1 h'.1,
  det_mul δ δ' ▸ mul_ne_zero h.2.1 h'.2.1, fun a ha => by rw [← mulVec_mulVec, h'.2.2 a ha, h.2.2 a ha]⟩
theorem DetTopCondition.pow (h : DetTopCondition D 𝔱 δ) (k : ℕ) : DetTopCondition D 𝔱 (δ ^ k) := by
  induction k with
  | zero => exact pow_zero δ ▸ ⟨mvPowerSeriesIdentity_3, by simp, fun a _ => one_mulVec a⟩
  | succ k ih => exact pow_succ δ k ▸ ih.mul h
def cjImpl {R : Type} [Ring R] {a b : R} (e : b * a = 1) (e' : a * b = 1) : R →+* R where
  toFun z := b * z * a
  map_one' := by rw [mul_one, e]
  map_mul' z z' := by simp only [mul_assoc]; rw [← mul_assoc a b, e', one_mul]
  map_zero' := by simp
  map_add' z z' := by rw [mul_add, add_mul]
theorem isIntegralInProof_84 {R : Type} [Ring R] {z : R} {k : ℕ} (hk : 0 < k) (h : IsIntegral ℤ (z ^ k)) : IsIntegral ℤ z :=
  let ⟨f, m, e⟩ := h
  ⟨Polynomial.expand ℤ k f, m.expand hk, by rw [← Polynomial.aeval_def, Polynomial.expand_aeval]; exact e⟩
theorem MvPolynomialIsHomogeneousCondition_2.mul {N : ℕ} {γ : FlipCondition n ℚ} (h : MvPolynomialIsHomogeneousCondition_2 N γ) {k : ℕ} (hk : 0 < k) : MvPolynomialIsHomogeneousCondition_2 (k * N) γ := by
  obtain ⟨h0, h1, A, B, a, b⟩ := h
  have : ∀ A : FlipCondition n ℤ, isAlgebraicIff ((k : ℤ) • A) = (k : ℚ) • isAlgebraicIff A := fun A => Matrix.ext fun i j => by
    simp only [isAlgebraicIff, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  exact ⟨Nat.mul_pos hk h0, h1, (k : ℤ) • A, (k : ℤ) • B, by rw [this, a, smul_smul, Nat.cast_mul],
    by rw [this, b, smul_smul, Nat.cast_mul]⟩
theorem existsEqvOnePos (hp : p.Prime) {N E : ℕ} {γ : FlipCondition n ℚ} {A : FlipCondition n ℤ} (h0 : 0 < N) (a : isAlgebraicIff A = (N : ℚ) • γ) (hE : N ≤ p ^ E)
    (h : ∀ q : primesSubringMonomial p, PosLinMonLinData q 1 (matrixInProof_10 p γ)) : ∃ B, isAlgebraicIff B = ((p ^ E : ℕ) : ℚ) • γ := by
  have : ∀ i j, ∃ k, p ^ E = (γ i j).den * k := fun i j => by
    have h1 := Nat.eq_prime_pow_of_unique_prime_dvd (p := p) (γ i j).den_ne_zero fun {l} hl e => by_contra fun e' =>
      denDivisibility (h ⟨⟨l, hl⟩, e'⟩ i j) e
    have h2 : γ i j = Rat.divInt (A i j) N := by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h0.ne'), mul_comm]
      exact (congrFun (congrFun a i) j).symm
    have h3 : (γ i j).den ≤ N := Nat.le_of_dvd h0 (Int.natCast_dvd_natCast.1 (h2 ▸ Rat.den_dvd _ _))
    rw [h1] at h3 ⊢
    exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).1 (h3.trans hE))
  choose k hk using this
  refine ⟨.of fun i j => (γ i j).num * k i j, Matrix.ext fun i j => ?_⟩
  simp only [isAlgebraicIff, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, of_apply, Int.cast_mul, Int.cast_natCast,
    ← Rat.mul_den_eq_num]
  rw [hk i j, Nat.cast_mul]
  ring
theorem matrixEqA_4 {γ : FlipCondition n ℚ} (h : γ.det ≠ 0) {a : FlipCondition n (expAevalIdentity p)} (e : matrixInProof_10 p γ * a = 1) : matrixInProof_10 p γ⁻¹ = a := by
  rw [← Matrix.mul_one (matrixInProof_10 p γ⁻¹), ← e, ← Matrix.mul_assoc, ← matrixIdentity_17, nonsing_inv_mul _ (Ne.isUnit h), matrixIdentity_22, Matrix.one_mul]

theorem primeOut_2 {C : D.BaseBaseIsAlgebraicYData} {v : MatrixSubmoduleArithmeticAction p} [Fact p.Prime] {r₀ c F E N₀ d₀ : ℕ} {y : MatrixMvPolynomialCondition D.n ℝ} {u : ℕ → FlipCondition D.n ℤ} {w : ℕ → memPts D.n}
    {γ γ' a w' : FlipCondition D.n (expAevalIdentity p)} {δ₀ : FlipCondition D.n ℚ} (hr : subringInProof p (3 * r₀)) (hu : subfieldInProof_3 u γ) (hw : subfieldInProof_3 (fun M => (w M).1) w')
    (e : γ * γ' = 1) (hγ : ∀ q, PosLinMonLinData q 1 γ') (e₁ : a * w' = 1) (ha : ∀ q, PosLinMonLinData q 1 a) (m : DetTopCondition_2 D 𝔱 x)
    (ta : ∀ z ∈ 𝔱, γ *ᵥ w' *ᵥ isAdicCompleteIdeal_2 p z = w' *ᵥ isAdicCompleteIdeal_2 p z) (i₀ : DetTopCondition D 𝔱 δ₀) (n₀ : MvPolynomialIsHomogeneousCondition_2 N₀ δ₀) (fx : ∀ z, δ₀ *ᵥ z = z ↔ z ∈ 𝔱)
    (sep : (minpoly ℚ δ₀).Separable ∧ D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱)
    (den : ∀ δ (N : ℕ), DetTopCondition D 𝔱 δ → 0 < N → IsIntegral ℤ ((N : ℚ) • δ) → ∃ d ≤ d₀, MvPolynomialIsHomogeneousCondition_2 (d * N) δ)
    (i : DetTopCondition D 𝔱 δ) (int : IsIntegral ℤ ((p : ℚ) ^ c • δ)) (hF : 0 < F) (iooCarrier : w' * matrixInProof_10 p (δ ^ F) = γ ^ (c * F) * w')
    (e3Impl : ∀ q : primesSubringMonomial p, q.1.1 ∣ 3 * r₀ → (w' * matrixInProof_10 p δ).map (· q) = (γ ^ c * w').map (· q))
    (st : ∀ M, subringInProof p M → w M ∈ D.subMembership 3 ∧ SubgroupZModCondition.MatrixTranslateIsSymmPhaseCases C v E M y (arithmeticAction (w M) x) ∧ SubgroupZModCondition.MatrixTranslateIsSymmPhaseCases C v E M (arithmeticAction (w M) x) y)
    (b₁ : N₀ ≤ E) (b₂ : d₀ * p ^ c ≤ E) (b₃ : d₀ + (c + 1) * F ≤ E) : MulFinTwoEtaFinTwoTheory.SubmoduleParSubalgebraMatrixBindData C v r₀ y u c E F x w 𝔱 δ₀ δ := by
  have hp : p.Prime := Fact.out
  have e₂ : w' * a = 1 := mul_eq_one_comm.1 e₁
  have key : ∀ M (k : ℕ) (z : FlipCondition D.n ℚ) (q : primesSubringMonomial p), subringInProof p M → (w' * matrixInProof_10 p z).map (· q) = (γ ^ k * w').map (· q) →
      PosLinMonLinData q 1 (matrixInProof_10 p z) ∧ PosLinMonLinData q ‖(M : ℚ_[q.1.1])‖ (matrixInProof_10 p (isAlgebraicIff (w M).1 * z) - matrixInProof_10 p (isAlgebraicIff (u M ^ k * (w M).1))) := fun M k z q l h => by
    have h0 : PosLinMonLinData q ‖(M : ℚ_[q.1.1])‖ (w' * matrixInProof_10 p z - γ ^ k * w') := fun i j => by
      exact (norm_eq_zero.2 (sub_eq_zero.2 (congrFun (congrFun h i) j))).trans_le (norm_nonneg _)
    have h1 : PosLinMonLinData q 1 (matrixInProof_10 p z) := by
      rw [← Matrix.one_mul (matrixInProof_10 p z), ← e₁, Matrix.mul_assoc]
      exact (ha q).valuationIdentity_13 (h0.subAddCancelMono (normLeHouse q M) ((hu.int.pow k).valuationIdentity_13 hw.int))
    have h2 := normIff_2.1 (hw M l.1 l.2.2) q
    refine ⟨h1, ?_⟩
    rw [mulIdentity_7, powIdentity_76, matrixIdentity_17, matrixIdentity_17, matrixIdentity_103]
    exact ((h2.coeffMemW (haPowZero (norm_nonneg _)) (norm_nonneg _) (matrixInProof_126 _) h1).trans h0).trans
      (((normIff_2.1 (hu M l.1 l.2.2) q).computableGtPow (norm_nonneg _) (matrixInProof_126 _) hu.int k).coeffMemW h2 (norm_nonneg _)
        ((matrixInProof_126 _).pow k) hw.int).symm
  refine ⟨⟨m.1, m.2, fun z => (fx z).symm⟩, ⟨i₀.1, N₀, b₁, n₀⟩, sep, fun M l => ⟨(st M l).1, fun M' l' d => ?_⟩,
    ⟨hF, by nlinarith, i.1, i.2.2, ?_, ?_, int, fun M l => eqvInProof_5 l.1 (normIff_2.2 fun q => (key M _ _ q l (by rw [iooCarrier])).2)⟩,
    fun j => ?_, fun M l => (st M l).2, fun M l z hz k => ?_⟩
  · exact expSym_12 l.1 l.2.2 (normIff_2.2 fun q => (normIff_2.1 (hw M l.1 l.2.2) q).trans
      ((normIff_2.1 (hw M' l'.1 l'.2.2) q).mono (oneDivisibility q d)).symm)
  · obtain ⟨d, h1, h2⟩ := den δ (p ^ c) i (pow_pos hp.pos c) (by exact_mod_cast int)
    exact ⟨_, (Nat.mul_le_mul_right _ h1).trans b₂, h2⟩
  · obtain ⟨d, h1, h2, h3, A, B, hA, hB⟩ := den (δ ^ F) (p ^ (c * F)) (i.pow F) (pow_pos hp.pos _)
      (by rw [Nat.cast_pow, pow_mul, ← smul_pow]; exact int.pow F)
    have h4 : d * p ^ (c * F) ≤ p ^ E := (Nat.mul_le_mul_right _ (Nat.lt_pow_self hp.one_lt).le).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by nlinarith))
    obtain ⟨A', hA'⟩ := existsEqvOnePos hp h2 hA h4 fun q => (key _ _ _ q hr (by rw [iooCarrier])).1
    obtain ⟨B', hB'⟩ := existsEqvOnePos hp h2 hB h4 fun q => by
      rw [matrixEqA_4 h3 (a := a * γ' ^ (c * F) * w') (mul_eq_one_comm.1 (by
        rw [Matrix.mul_assoc, iooCarrier, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ w',
          ← (show Commute γ' γ from (mul_eq_one_comm.1 e).trans e.symm).mul_pow, mul_eq_one_comm.1 e, one_pow,
          Matrix.one_mul, e₁]))]
      exact ((ha q).valuationIdentity_13 ((hγ q).pow _)).valuationIdentity_13 hw.int
    exact ⟨pow_pos hp.pos E, h3, A', B', hA', hB'⟩
  · have l : subringInProof p ((3 * r₀) ^ (j + 1)) := ⟨pow_pos hr.1 _, hr.2.1.trans (dvd_pow_self _ j.succ_ne_zero), hr.2.2.pow_left _⟩
    obtain ⟨d, A, -, h1, h2⟩ := finitePlaceEqAlgebraMap {q : primesSubringMonomial p | q.1.1 ∣ 3 * r₀} l.1 fun q hq => matrixIdentity_198 _ _ ▸ (key _ c δ q l (e3Impl q hq)).2
    refine ⟨d, A, Nat.coprime_of_dvd fun k hk h3 h4 => h1 ⟨⟨k, hk⟩, fun h5 => ?_⟩ h4 h3, h2⟩
    exact hk.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hr.2.2 h4 (dvd_of_eq h5))
  · let Z : FlipCondition D.n ℤ := .of fun i _ => z i
    have h1 : γ * (w' * matrixInProof_10 p (isAlgebraicIff Z)) = w' * matrixInProof_10 p (isAlgebraicIff Z) := Matrix.ext fun i _ => congrFun (ta _ hz) i
    refine expSym_12 (A := u M * ((w M).1 * Z)) (B := (w M).1 * Z) l.1 l.2.2 (normIff_2.2 fun q => ?_) k k
    have h2 := (normIff_2.1 (hw M l.1 l.2.2) q).coeffMemW (haPowZero (norm_nonneg _)) (norm_nonneg _) (matrixInProof_126 _) (matrixInProof_126 Z)
    rw [mulIdentity_7, mulIdentity_7, matrixIdentity_17, matrixIdentity_17]
    exact ((normIff_2.1 (hu M l.1 l.2.2) q).coeffMemW h2 (norm_nonneg _) (matrixInProof_126 _) (hw.int.valuationIdentity_13 (matrixInProof_126 Z))).trans (h1.symm ▸ h2.symm)

end PureShimura.PadicFrobenius
