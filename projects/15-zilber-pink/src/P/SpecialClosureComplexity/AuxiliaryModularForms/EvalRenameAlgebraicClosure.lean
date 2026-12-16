import P.PureShimuraVarieties.SiegelSets.MvPolynomialEqT
import P.PureShimuraVarieties.GaloisActionOnPoints.BijDenNeZero
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Z.subringInProof
open Matrix Complex MvPolynomial PureShimura.Dt PureShimura.H PureShimura.L PureShimura.AdelicGaloisAction
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (totalDegreeEqAeval AlgebraicNumbersImpl)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.AutomorphicForms (BasisAevalIdentityCondition)
open PureShimura.AutomorphicForms.P (subalgebraInProof_6)
variable {M k l : ℕ} {D : Dt} {α : FlipCondition D.n ℚ} {γ : memPts D.n} {x y : MatrixMvPolynomialCondition D.n ℝ} {f f' : MatrixMvPolynomialCondition D.n ℝ → ℂ} {ι ι' : Type}

def ZcImpl (E : Set (ι → ℂ)) (z : ι → ℂ) : Prop := ∀ P : MvPolynomial ι ℂ, (∀ e ∈ E, eval e P = 0) → eval z P = 0
theorem ZcImpl.map {E : Set (ι → ℂ)} {E' : Set (ι' → ℂ)} {z : ι → ℂ} (h : ZcImpl E z) (g : ι' → ι) (m : ∀ e ∈ E, e ∘ g ∈ E') :
    ZcImpl E' (z ∘ g) := fun P a => (eval_rename _ _ _).symm.trans (h _ fun e b => (eval_rename _ _ _).trans (a _ (m e b)))
theorem ZcImpl.eq {E : Set (ι → ℂ)} {z : ι → ℂ} (h : ZcImpl E z) (P Q : MvPolynomial ι ℂ) (a : ∀ e ∈ E, eval e P = eval e Q) :
    eval z P = eval z Q := sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h _ fun e b => (map_sub _ _ _).trans (sub_eq_zero.2 (a e b))))
theorem mvPolynomialIdentity_11 [Fintype ι] {P : MvPolynomial ι ℂ} (h : P.IsHomogeneous k) (c : ℂ) (u : ι → ℂ) :
    eval (c • u) P = c ^ k * eval u P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d a => ?_
  rw [← h (mem_support_iff.1 a), Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, mul_left_comm,
    ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by simp [mul_pow])
theorem intermediateFieldIdentity_7 (θ : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ) (c₀ : ι) (x : MatrixMvPolynomialCondition D.n ℝ) : totalDegreeEqAeval θ c₀ x = (θ x c₀)⁻¹ • θ x :=
  _root_.funext fun _ => div_eq_inv_mul _ _
theorem existsEvalXMapOne [Fintype ι] {θ : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ} {𝒯} (h : D.Base M θ 𝒯) {c₀ : ι} {u : ι → ℂ}
    (z : ZcImpl {e | ∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ e = totalDegreeEqAeval θ c₀ x} u) (t : ∃ T ∈ 𝒯, ∏ i ∈ T, u i ≠ 0) :
    ∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ u = totalDegreeEqAeval θ c₀ x := by
  have o : u c₀ = 1 := by
    simpa only [eval_X, map_one] using z.eq (MvPolynomial.X c₀) 1 (by
      rintro _ ⟨x, -, a, rfl⟩
      rw [eval_X, map_one]; exact div_self a)
  obtain ⟨x, m, p⟩ := h.model.image u (Function.ne_iff.2 ⟨c₀, o.trans_ne one_ne_zero⟩) t fun k P a b => z P (by
    rintro _ ⟨x, m, -, rfl⟩
    rw [intermediateFieldIdentity_7, mvPolynomialIdentity_11 a, b x m, mul_zero])
  exact ⟨x, m, (parNeZero p c₀).1 (o.trans_ne one_ne_zero), _root_.funext fun b =>
    ((congrArg (u b / ·) o).trans (div_one _)).symm.trans (mulDivMulLeftMulNeZeroIffLeftEq p c₀ b)⟩

theorem subringGtMul (h : D.subringInProof_4 M k f) (h' : D.subringInProof_4 M l f') : D.subringInProof_4 M (k + l) fun y => f y * f' y :=
  ⟨(subalgebraInProof_6 D).mul_mem h.1 h'.1, fun γ g y m => by beta_reduce; rw [h.2 γ g y m, h'.2 γ g y m]; ring⟩
theorem subringGtPow (h : D.subringInProof_4 M k f) (l : ℕ) : D.subringInProof_4 M (k * l) fun y => f y ^ l :=
  ⟨(subalgebraInProof_6 D).pow_mem h.1 l, fun γ g y m => by beta_reduce; rw [h.2 γ g y m]; ring⟩
variable (cn : BasisAevalIdentityCondition) (c : MatrixIsOpenConvexIsConnectedData D) (I : D.subsemiringDep D α) (L : ∀ γ ∈ D.subMembership M, ∃ δ ∈ D.subMembership 3, α * algebraMapIffMul γ = algebraMapIffMul δ * α)
include cn c I L
theorem existsSubringIdeal (h : D.subringInProof_4 3 k f) : D.subringInProof_4 M k (GaloisActionOnPoints.idealInProof D (matrixInProof_4 α) k f) := by
  refine ⟨GaloisActionOnPoints.K.idealMembership_4 cn lieInProof_3 lieInProof_6 c (GaloisActionOnPoints.K.comapIdentity_6 I) h.1, fun γ g y m => ?_⟩
  obtain ⟨δ, d, e⟩ := L γ g
  have z : ∀ γ : memPts D.n, (idealIdentity ℝ γ).map ofReal = γ.1.map (Int.cast : ℤ → ℂ) := fun γ => Matrix.ext fun _ _ => ofReal_intCast _
  have e0 := congrArg (fun A => (matrixInProof_4 A).map ofRealHom) e
  simp only [mulIdentity_4, matrixEqArithmeticAction, Matrix.map_mul] at e0
  have e1 := ((GaloisActionOnPoints.K.castGtDistinct cn (GaloisActionOnPoints.K.idealIdentity_7 cn g) m).2 _).symm.trans ((congrArg (D.castGt · y) e0).trans
    ((GaloisActionOnPoints.K.castGtDistinct cn (GaloisActionOnPoints.K.comapIdentity_6 I) m).2 _))
  have e2 : D.castGt ((matrixInProof_4 α).map ofReal) (arithmeticAction γ y) * D.castGt (γ.1.map Int.cast) y =
      D.castGt (δ.1.map Int.cast) (valuationStrictBound D α y) * D.castGt ((matrixInProof_4 α).map ofReal) y := by rw [← z, ← z]; exact e1
  have e3Impl : valuationStrictBound D α (arithmeticAction γ y) = arithmeticAction δ (valuationStrictBound D α y) := by rw [← arithmeticActionIdentity_13, ← arithmeticActionIdentity_13, ← mulIdentity_18, e, mulIdentity_18]
  change f (valuationStrictBound D α (arithmeticAction γ y)) / _ = _ * (f (valuationStrictBound D α y) / _)
  rw [e3Impl, h.2 δ d _ (subsemiringDepMemOfEqOfMemMem I m), mul_div_assoc', div_eq_div_iff (pow_ne_zero _ (GaloisActionOnPoints.K.castGtDistinct cn (GaloisActionOnPoints.K.comapIdentity_6 I) (addSubgroupMembership g m)).1)
    (pow_ne_zero _ (GaloisActionOnPoints.K.castGtDistinct cn (GaloisActionOnPoints.K.comapIdentity_6 I) m).1), mul_right_comm, ← mul_pow, ← e2, mul_pow]
  ring
theorem inrIdentity_16 (C : D.BaseBaseIsAlgebraicYData) (M0 : 0 < M) (M3Impl : 3 ∣ M) {c₀ : Fin (C.r M)} {a : Fin (C.r 3)} {z : Fin (C.r M) ⊕ Fin (C.r 3) → ℂ}
    (h : ZcImpl {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ e ∘ .inl = totalDegreeEqAeval (C.θ M) c₀ x ∧ e ∘ .inr = totalDegreeEqAeval (C.θ 3) a (valuationStrictBound D α x)} z)
    (m : x ∈ D.X) (n : C.θ M x c₀ ≠ 0) (e : z ∘ .inl = totalDegreeEqAeval (C.θ M) c₀ x) : z ∘ .inr = totalDegreeEqAeval (C.θ 3) a (valuationStrictBound D α x) := by
  obtain ⟨k, -, h3⟩ := (b3Impl C).full
  obtain ⟨K, K0, hM⟩ := (C.base M M0 M3Impl).1.full
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero K0.ne'
  have f := fun b => existsSubringIdeal cn c I L ((h3 1 fun y => C.θ 3 y b).2 ⟨_, isHomogeneous_X ℂ b, fun y _ => (eval_X _).symm⟩)
  choose B b1Impl b2Impl using fun a b => (hM (k * 1) _).1 ((show k * 1 * K + k * 1 = (K + 1) * (k * 1) by ring) ▸
    subringGtMul (subringGtPow (f a) K) (f b))
  have mvPolynomialInProof : ∀ x ∈ D.X, C.θ M x c₀ ≠ 0 → ∃ J, J ≠ 0 ∧ ∀ a b,
      eval (totalDegreeEqAeval (C.θ M) c₀ x) (B a b) = J * (C.θ 3 (valuationStrictBound D α x) a ^ K * C.θ 3 (valuationStrictBound D α x) b) := fun x m n =>
    ⟨_, mul_ne_zero (pow_ne_zero (k * 1) (inv_ne_zero n)) (pow_ne_zero (K + 1) (inv_ne_zero (pow_ne_zero (k * 1)
      (GaloisActionOnPoints.K.castGtDistinct cn (GaloisActionOnPoints.K.comapIdentity_6 I) m).1))), fun a b => by
        rw [intermediateFieldIdentity_7, mvPolynomialIdentity_11 (b1Impl a b), ← b2Impl a b x m]
        change _ * ((C.θ 3 (valuationStrictBound D α x) a / _) ^ K * (C.θ 3 (valuationStrictBound D α x) b / _)) = _
        generalize D.castGt ((matrixInProof_4 α).map ofReal) x ^ (k * 1) = j
        ring⟩
  have r : ∀ (s t s' t' : Fin (C.r 3)) (P Q : MvPolynomial (Fin (C.r 3)) ℂ), (∀ w : Fin (C.r 3) → ℂ,
      w s ^ K * w t * eval (fun b => w b / w a) P = w s' ^ K * w t' * eval (fun b => w b / w a) Q) →
      C.θ 3 (valuationStrictBound D α x) s ^ K * C.θ 3 (valuationStrictBound D α x) t * eval (z ∘ .inr) P =
        C.θ 3 (valuationStrictBound D α x) s' ^ K * C.θ 3 (valuationStrictBound D α x) t' * eval (z ∘ .inr) Q := fun s t s' t' P Q w => by
    have := h.eq (rename .inl (B s t) * rename .inr P) (rename .inl (B s' t') * rename .inr Q) (by
      rintro y ⟨x, m, n, e, e'⟩
      obtain ⟨J, -, hJImpl⟩ := mvPolynomialInProof x m n
      simp only [map_mul, eval_rename, e, e', hJImpl, mul_assoc J]
      exact congrArg _ (w _))
    obtain ⟨J, J0Impl, hJImpl⟩ := mvPolynomialInProof x m n
    simp only [map_mul, eval_rename, e, hJImpl, mul_assoc J] at this
    exact mul_left_cancel₀ J0Impl this
  funext b
  change z (.inr b) = C.θ 3 (valuationStrictBound D α x) b / C.θ 3 (valuationStrictBound D α x) a
  obtain ⟨s, s0⟩ := Function.ne_iff.1 ((b3Impl C).model.ne _ (subsemiringDepMemOfEqOfMemMem I m))
  have r1 := r a a a b (MvPolynomial.X b) (MvPolynomial.X a) fun w => by simp only [eval_X]; ring
  have r2 := r a a a a (MvPolynomial.X a) 1 fun w => by by_cases o : w a = 0 <;> simp [o]
  have addBound := r s s a a (MvPolynomial.X b) (MvPolynomial.X s ^ (K + 1) * MvPolynomial.X b) fun w => by
    by_cases o : w a = 0
    · simp [o]
    · simp only [map_mul, map_pow, eval_X, div_pow]
      field_simp
      ring
  simp only [eval_X, map_one, Function.comp_apply] at r1 r2 addBound
  generalize C.θ 3 (valuationStrictBound D α x) = w at r1 r2 addBound s0
  by_cases o : w a = 0
  · rw [o, mul_zero, zero_mul] at addBound
    rw [o, div_zero]
    exact (mul_eq_zero.1 addBound).resolve_left (mul_ne_zero (pow_ne_zero _ s0) s0)
  · rw [mul_left_cancel₀ (mul_ne_zero (pow_ne_zero K o) o) r2, mul_one, mul_assoc] at r1
    exact (eq_div_iff o).2 ((mul_comm _ _).trans (mul_left_cancel₀ (pow_ne_zero K o) r1))
omit cn c I L

variable (C : D.BaseBaseIsAlgebraicYData) {σ : ℂ ≃+* ℂ}
theorem algebraicNumbersMembership (M0 : 0 < M) (M3Impl : 3 ∣ M) : C.ζ M ∈ AlgebraicNumbersImpl := mem_algebraicClosure_iff.2 (C.base M M0 M3Impl).2
theorem vEqZero_3 {θ : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ} (h : SiegelModularVarieties.F.ClosedConditionDimCondition_2 D.X θ σ x y) (a : ι) : θ y a ≠ 0 ↔ θ x a ≠ 0 :=
  (parNeZero h.2.2 a).trans (map_ne_zero σ)
theorem mapDivSubMembershipEq {θ : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ} (h : SiegelModularVarieties.F.ClosedConditionDimCondition_2 D.X θ σ x y) (a b : ι) : σ (totalDegreeEqAeval θ a x b) = totalDegreeEqAeval θ a y b :=
  (map_div₀ σ _ _).trans (mulDivMulLeftMulNeZeroIffLeftEq h.2.2 a b).symm
theorem powEqZero (M0 : 0 < M) (M3Impl : 3 ∣ M) (powMemAddSubmonoid : σ (C.ζ 3) = C.ζ 3) (wittVectorLow : σ (C.ζ M) = C.ζ M) (m : x ∈ D.X) {c₁}
    (n : C.θ 3 x c₁ ≠ 0) (h : ∀ i, σ (totalDegreeEqAeval (C.θ 3) c₁ x i) = totalDegreeEqAeval (C.θ 3) c₁ x i) :
    ∃ γ ∈ D.subMembership 3, ∃ u, C.SrcTgtCoreConditionToRData σ x (arithmeticAction γ x) u ∧ expSym M (u M) 1 := by
  obtain ⟨x', u, a, b⟩ := (C.ex M σ M0 M3Impl wittVectorLow).1 x m
  have j := (C.ex 3 σ three_pos dvd_rfl powMemAddSubmonoid).2 _ _ _ a (C.wf _ _ _ _ a).2.2.1
  obtain ⟨γ, g, rfl⟩ := ((b3Impl C).sep _ m _ j.2.1).1 (lamInProof_9 n ((vEqZero_3 j _).2 n) fun i => (mapDivSubMembershipEq j _ i).symm.trans (h i))
  exact ⟨γ, g, u, a, b⟩

theorem subMembership (cn : BasisAevalIdentityCondition) (ch : MonodromyFramework.BasisDifferentiableCondition) (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (cjImpl : AlgebraicNumbersEvalCondition) (ga : FiniteDimensionalFinrankCondition) : SubringSubCondition := by
  intro D C M a 𝒜 c₀ L p m n
  obtain ⟨c, -⟩ := ch D
  have M3Impl := aevalIdentity_8 L
  refine ⟨fun y hy t => ?_, fun c₁ j n1 => ?_⟩
  · have z : ZcImpl {e | ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ e = subringMembership C M 𝒜 c₀ x} y := fun P h => hy P (cjImpl _ _ P fun σ s => by
      have wittVectorLow := s _ (algebraicNumbersMembership C L.1 M3Impl)
      obtain ⟨x, u, a1, a2⟩ := (C.ex M σ L.1 M3Impl wittVectorLow).1 p m
      have j := (C.ex M σ L.1 M3Impl wittVectorLow).2 _ _ _ a1 a2
      exact h _ ⟨x, j.2.1, (vEqZero_3 j _).2 n, _root_.funext
        (ga D C M a 𝒜 σ p x u L (s _ (algebraicNumbersMembership C three_pos dvd_rfl)) wittVectorLow a1 a2 c₀)⟩)
    obtain ⟨x, a1, a2, a3⟩ := existsEvalXMapOne (C.base M L.1 M3Impl).1 (z.map .inl (by
      rintro _ ⟨x, a1, a2, rfl⟩; exact ⟨x, a1, a2, rfl⟩)) t
    refine ⟨x, a1, a2, _root_.funext ?_⟩
    rintro (j | ⟨i, s, b⟩)
    · exact (congrFun a3 j).symm
    · exact (congrFun (inrIdentity_16 cn c (L.2.1.choose_spec.2 i).1.1 (L.2.2 i) C L.1 M3Impl (a := s)
        (z.map (Sum.map id fun b => (i, s, b)) (by rintro _ ⟨x, a1, a2, rfl⟩; exact ⟨x, a1, a2, rfl, rfl⟩)) a1 a2 a3) b).symm
  · rw [← IntermediateField.isAlgebraic_adjoin_iff]
    have k : ∀ i, totalDegreeEqAeval (C.θ 3) c₁ p i ∈ IntermediateField.adjoin ℚ (Set.range (totalDegreeEqAeval (C.θ 3) c₁ p)) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    haveI : Countable (IntermediateField.adjoin ℚ (Set.range (totalDegreeEqAeval (C.θ 3) c₁ p))) := Cardinal.mk_le_aleph0_iff.1
      ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans (max_le (max_le Cardinal.mk_le_aleph0
        (Set.finite_range _).countable.le_aleph0) le_rfl))
    generalize IntermediateField.adjoin ℚ (Set.range (totalDegreeEqAeval (C.θ 3) c₁ p)) = F at *
    haveI : Countable (FlipCondition D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
    haveI : Countable (memPts D.n) := Units.val_injective.countable
    have z : ∀ M, 0 < M → 3 ∣ M → C.ζ M ∈ algebraicClosure F ℂ := fun M a b =>
      mem_algebraicClosure_iff.2 ((C.base M a b).2.tower_top F)
    have : IsAlgebraic (algebraicClosure F ℂ) (subringMembership C M 𝒜 c₀ p j) := (auImpl (algebraicClosure F ℂ).toSubfield
      ((Algebraic.countable F ℂ).mono fun a h => mem_algebraicClosure_iff.1 h).to_subtype).2.1 _
        ((Set.countable_range fun γ : memPts D.n => subringMembership C M 𝒜 c₀ (arithmeticAction γ p) j).mono (by
          rintro _ ⟨σ, s, rfl⟩
          have powMemAddSubmonoid := s _ (z 3 three_pos dvd_rfl)
          have wittVectorLow := s _ (z M L.1 M3Impl)
          obtain ⟨γ, -, u, a1, a2⟩ := powEqZero C L.1 M3Impl powMemAddSubmonoid wittVectorLow m n1 fun i =>
            s _ ((algebraicClosure F ℂ).algebraMap_mem ⟨_, k i⟩)
          exact ⟨γ, (ga D C M a 𝒜 σ p _ u L powMemAddSubmonoid wittVectorLow a1 a2 c₀ j).symm⟩))
    exact this.restrictScalars F

end PureShimura.Z.subringInProof
