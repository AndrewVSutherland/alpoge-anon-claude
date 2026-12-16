import P.InvariantKernelsAndNorms.TraceFormEmbeddings.CommuteSelfMemAdjoinSingleton
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MulVecMulVecTraceSum

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.sourceInProof
open Matrix Finset PureShimura.L PureShimura.Top.U
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition PrimeMatrixCondition)
open E.TraceCompCommExtIffMulVecTheory (prodGt mvPolynomialIff_2 polynomialEqCastHom mvPolynomialMemProdGt mulIdentity_40 subIdentity_130)
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {ε : FlipCondition n F} {P : Matrix (Fin n) (Fin m) F}
abbrev AddSubmonoidTotalDegreeCondition_2 (F : Type) [Field F] [NumberField F] : F →ₗ[ℚ] ℚ := Algebra.trace ℚ F
theorem aEqB_78 {A B : Matrix (Fin n) (Fin m) F} (h : ∀ f : F, (f • A).map (AddSubmonoidTotalDegreeCondition_2 F) = (f • B).map (AddSubmonoidTotalDegreeCondition_2 F)) : A = B := Matrix.ext fun i j =>
  sub_eq_zero.1 ((traceForm_nondegenerate ℚ F).1 _ fun f => by
    rw [Algebra.traceForm_apply, mul_comm, mul_sub, map_sub, sub_eq_zero]; exact congrFun₂ (h f) i j)
variable (P) in
def subalgebraInProof_9 : Subalgebra ℚ (FlipCondition n F × FlipCondition m ℚ) := ((mapDomainEqDegree P).restrictScalars ℚ).comap ((AlgHom.id ℚ _).prodMap (subringMonomial F))
theorem pderivGt {A B} : (A, B) ∈ subalgebraInProof_9 P ↔ P * mvPolynomialInProof_5 F B = A * P := .rfl
theorem matrixEqMul_28 (τ : F →+* ℝ) {A B} (h : (A, B) ∈ subalgebraInProof_9 P) : P.map τ * matrixInProof_6 B = A.map τ * P.map τ := by
  rw [← Matrix.map_mul, ← pderivGt.1 h, Matrix.map_mul, mvPolynomialIdentity_76]; rfl
variable (P) in
def isHomogeneousIdentity (ψ : FlipCondition n ℚ) : FlipCondition m ℚ := (Pᵀ * mvPolynomialInProof_5 F ψ * P).map (AddSubmonoidTotalDegreeCondition_2 F)
theorem countableLeIntermediateField {ψ : FlipCondition n ℚ} {A B A' B'} (h : (A, B) ∈ subalgebraInProof_9 P) (h' : (A', B') ∈ subalgebraInProof_9 P) (e : Aᵀ * mvPolynomialInProof_5 F ψ = mvPolynomialInProof_5 F ψ * A') :
    Bᵀ * isHomogeneousIdentity P ψ = isHomogeneousIdentity P ψ * B' := by
  rw [isHomogeneousIdentity, ← mvPolynomialEqMul_3, ← mvPolynomialEqMul_4, Matrix.mul_assoc _ P, pderivGt.1 h', ← Matrix.mul_assoc (_ * _), Matrix.mul_assoc _ _ A', ← e, ← Matrix.mul_assoc Pᵀ,
    ← transpose_mul, ← pderivGt.1 h, transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; rfl
theorem matrixIdentity_586 {κ : Type} [Fintype κ] {τ : κ → F →+* ℝ} (h : ∀ x, (AddSubmonoidTotalDegreeCondition_2 F x : ℝ) = ∑ i, τ i x) (ψ : FlipCondition n ℚ) :
    matrixInProof_6 (isHomogeneousIdentity P ψ) = ∑ i, (P.map (τ i))ᵀ * matrixInProof_6 ψ * P.map (τ i) := Matrix.ext fun a b => (h _).trans (by
  rw [Matrix.sum_apply]
  exact sum_congr rfl fun i _ => by rw [show matrixInProof_6 ψ = _ from (mvPolynomialIdentity_76 (τ i) ψ).symm, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]; rfl)
variable (ε P) in
structure MulNeZeroMapMulCondition : Prop where
  fix : ε * P = P
  inj : ∀ x, P *ᵥ subIffIdeal F x = 0 → x = 0
  gEqInl : ∀ w, ∃ x, P *ᵥ subIffIdeal F x = ε *ᵥ w
namespace MulNeZeroMapMulCondition
variable (h : MulNeZeroMapMulCondition ε P)
include h
theorem xEqY_12 {x y : MatrixMvPolynomialCondition m ℚ} (e : P *ᵥ subIffIdeal F x = P *ᵥ subIffIdeal F y) : x = y := sub_eq_zero.1 (h.inj _ (by rw [subIdentity_130, mulVec_sub, e, sub_self]))
theorem injectiveMatrixZMod {A B : Matrix (Fin m) (Fin k) ℚ} (e : P * mvPolynomialInProof_5 F A = P * mvPolynomialInProof_5 F B) : A = B :=
  ext_iff_mulVec.2 fun v => h.xEqY_12 (by rw [← mvPolynomialIdentity_22, ← mvPolynomialIdentity_22, mulVec_mulVec, mulVec_mulVec, e])
theorem mvPolynomialEqMul (A : Matrix (Fin n) (Fin k) F) : ∃ B : Matrix (Fin m) (Fin k) ℚ, P * mvPolynomialInProof_5 F B = ε * A := by
  choose x hx using fun j => h.gEqInl fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem addIdentity_21 {A B : FlipCondition n F} (e : A * P = B * P) : A * ε = B * ε := by
  obtain ⟨C, c⟩ := h.mvPolynomialEqMul (1 : FlipCondition n F)
  rw [← mul_one ε, ← c, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem idImpl : ε * ε = ε := (h.addIdentity_21 (h.fix.trans (Matrix.one_mul P).symm)).trans (one_mul ε)
theorem ex {A : FlipCondition n F} (c : Commute A ε) : ∃ B, (A, B) ∈ subalgebraInProof_9 P :=
  (h.mvPolynomialEqMul (A * P)).imp fun _ e => pderivGt.2 (e.trans (by rw [← Matrix.mul_assoc, ← c.eq, Matrix.mul_assoc, h.fix]))
variable {A A' : FlipCondition n F} {B B' : FlipCondition m ℚ}
theorem submoduleEqM (a : (A, B) ∈ subalgebraInProof_9 P) (b : (A', B') ∈ subalgebraInProof_9 P) (e : A = A') : B = B' := h.injectiveMatrixZMod ((pderivGt.1 a).trans (e ▸ (pderivGt.1 b).symm))
theorem mvPolynomialNeAeval (a : (A, B) ∈ subalgebraInProof_9 P) (b : (A', B') ∈ subalgebraInProof_9 P) (e : Commute A A') : B * B' = B' * B := h.submoduleEqM (forallFinTwoSignIdentityMap a b) (forallFinTwoSignIdentityMap b a) e
theorem mulIdentity_541 (a : (A, B) ∈ subalgebraInProof_9 P) (b : (A', B') ∈ subalgebraInProof_9 P) (c : A * ε = A) (c' : Commute A' ε) (e : B * B' = B' * B) : A * A' = A' * A := by
  have := h.addIdentity_21 ((pderivGt.1 (forallFinTwoSignIdentityMap a b :)).symm.trans ((congrArg (P * mvPolynomialInProof_5 F ·) e).trans (pderivGt.1 (forallFinTwoSignIdentityMap b a :))))
  rwa [mul_assoc, c'.eq, ← mul_assoc, c, mul_assoc, c] at this
theorem algebraicIndependentEqZero (e : (A, B) ∈ subalgebraInProof_9 P) : B.trace = AddSubmonoidTotalDegreeCondition_2 F (A * ε).trace := by
  let T : MatrixMvPolynomialCondition m ℚ →ₗ[ℚ] MatrixMvPolynomialCondition n F := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin m)
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h.inj)
  have s : ∀ x, S (P *ᵥ subIffIdeal F x) = x := LinearMap.congr_fun hS
  have : toLin' B = (S ∘ₗ ε.mulVecLin.restrictScalars ℚ) ∘ₗ (A.mulVecLin.restrictScalars ℚ ∘ₗ T) := LinearMap.ext fun x => by
    change B *ᵥ x = S (ε *ᵥ A *ᵥ P *ᵥ subIffIdeal F x)
    rw [mulVec_mulVec _ A, ← pderivGt.1 e, ← mulVec_mulVec, mulVec_mulVec _ ε, h.fix, mvPolynomialIdentity_22, s]
  rw [← trace_toLin'_eq, this, LinearMap.trace_comp_comm', ← E.TraceCompCommExtIffMulVecTheory.linearMapEqTrace]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  change A *ᵥ P *ᵥ subIffIdeal F (S (ε *ᵥ w)) = (A * ε) *ᵥ w
  obtain ⟨x, hx⟩ := h.gEqInl w
  rw [← hx, s, hx, mulVec_mulVec]
theorem evalIdentity_3 {ψ : FlipCondition n ℚ} (s : εᵀ * mvPolynomialInProof_5 F ψ = mvPolynomialInProof_5 F ψ * ε) {C : Matrix (Fin m) (Fin n) ℚ} {f : F} (e : P * mvPolynomialInProof_5 F C = f • ε) :
    (f • (mvPolynomialInProof_5 F ψ * P)).map (AddSubmonoidTotalDegreeCondition_2 F) = Cᵀ * isHomogeneousIdentity P ψ := by
  rw [isHomogeneousIdentity, ← mvPolynomialEqMul_3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show mvPolynomialInProof_5 F Cᵀ = (mvPolynomialInProof_5 F C)ᵀ from rfl, ← transpose_mul, e, transpose_smul,
    Matrix.smul_mul, Matrix.smul_mul, s, Matrix.mul_assoc, h.fix]
theorem det {ψ : FlipCondition n ℚ} (s : εᵀ * mvPolynomialInProof_5 F ψ = mvPolynomialInProof_5 F ψ * ε) (d : ψ.det ≠ 0) : (isHomogeneousIdentity P ψ).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  have : mvPolynomialInProof_5 F ψ * P * mvPolynomialInProof_5 F (replicateCol (Fin 1) x) = 0 := aEqB_78 fun f => by
    obtain ⟨C, c⟩ := h.mvPolynomialEqMul (f • 1 : FlipCondition n F)
    rw [← Matrix.smul_mul, mvPolynomialEqMul_4, h.evalIdentity_3 s (c.trans (by rw [mul_smul_comm, mul_one])), Matrix.mul_assoc, ← replicateCol_mulVec, e]
    simp
  refine x0 (h.inj x (mulVec_injective_of_isUnit (((isUnit_iff_isUnit_det ψ).2 d.isUnit).map (subringMonomial F)) ?_))
  rw [mulVec_mulVec, mulVec_zero]
  exact funext fun i => congrFun₂ this i 0
theorem transitionMapImpl {c : FlipCondition m ℚ} (o : ∀ f : F, ∃ Ω, (f • 1, Ω) ∈ subalgebraInProof_9 P ∧ c * Ω = Ω * c) : ∃ C, (C, c) ∈ subalgebraInProof_9 P ∧ C * ε = C := by
  obtain ⟨C, e⟩ := h.mvPolynomialEqMul (1 : FlipCondition n F)
  rw [mul_one] at e
  have : ∀ w, ∃ x, P *ᵥ subIffIdeal F x = ε *ᵥ w ∧ (P * mvPolynomialInProof_5 F (c * C)) *ᵥ w = P *ᵥ subIffIdeal F (c *ᵥ x) := fun w => valuationBound_5 (W :=
    { carrier := {w | ∃ x, P *ᵥ subIffIdeal F x = ε *ᵥ w ∧ (P * mvPolynomialInProof_5 F (c * C)) *ᵥ w = P *ᵥ subIffIdeal F (c *ᵥ x)}
      add_mem' := fun ⟨x, a, b⟩ ⟨y, a', b'⟩ => ⟨x + y, by
        simp only [mulVec_add, show ∀ x y : MatrixMvPolynomialCondition m ℚ, subIffIdeal F (x + y) = subIffIdeal F x + subIffIdeal F y from fun _ _ => funext fun _ => Rat.cast_add _ _, a, b, a', b',
          and_self]⟩
      zero_mem' := ⟨0, by simp [show subIffIdeal F (0 : MatrixMvPolynomialCondition m ℚ) = 0 from funext fun _ => Rat.cast_zero]⟩
      smul_mem' := fun f w ⟨x, a, b⟩ => let ⟨Ω, u, v⟩ := o f; ⟨Ω *ᵥ x, by
        rw [mulVec_mulVec _ c, v, ← mulVec_mulVec _ Ω, mulVec_smul, mulVec_smul, ← a, b, ← mvPolynomialIdentity_22 Ω, ← mvPolynomialIdentity_22 Ω, mulVec_mulVec, mulVec_mulVec,
          pderivGt.1 u]
        simp [smul_mulVec]⟩ }) fun φ => ⟨C *ᵥ (φ ∘ w), by rw [← mvPolynomialIdentity_22, mulVec_mulVec, e]; rfl, by
      rw [mulVec_mulVec _ c, ← mvPolynomialIdentity_22, mulVec_mulVec]; rfl⟩
  have k : P * mvPolynomialInProof_5 F c = P * mvPolynomialInProof_5 F (c * C) * P := Matrix.ext fun i j => by
    obtain ⟨x, a, b⟩ := this (P *ᵥ subIffIdeal F (Pi.single j 1))
    rw [mulVec_mulVec, h.fix] at a
    rw [h.xEqY_12 a, ← mvPolynomialIdentity_22, mulVec_mulVec, mulVec_mulVec, E.TraceCompCommExtIffMulVecTheory.singleIdentity_27, mulVec_single_one, mulVec_single_one] at b
    exact (congrFun b i).symm
  exact ⟨_, pderivGt.2 k, by rw [← e, ← Matrix.mul_assoc, ← k, mvPolynomialIdentity_15, Matrix.mul_assoc]⟩
end MulNeZeroMapMulCondition
structure subalgebraInProof_8 (D₀ D : Dt) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ω : F →+* FlipCondition D.n ℚ) (ε : FlipCondition D₀.n F) (G : Matrix (Fin D₀.n) (Fin D.n) F) :
    Prop where
  cenImpl : ∀ c, c ∈ TrdegOverCondition_2 D ↔ ∃ x, ω x = c
  g : MulNeZeroMapMulCondition ε G
  c : ε ∈ prodGt D₀.L F
  i : G * mvPolynomialInProof_5 F ι = ε
  o : ∀ f, G * mvPolynomialInProof_5 F (ω f) = f • G
  l : SubalgebraMatrixCondition_2 D.L D₀.L G
variable {D₀ D : Dt} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {ω : F →+* FlipCondition D.n ℚ}
theorem existsSubalgebra_2 (s₀ : IsStarProjectionCondition D₀) (b : PrimeMatrixCondition D₀ D ι N X) (h : ∀ c, c ∈ TrdegOverCondition_2 D ↔ ∃ x, ω x = c) : ∃ ε G, subalgebraInProof_8 D₀ D ι ω ε G := by
  have c : ∀ f, ω f ∈ TrdegOverCondition_2 D := fun f => (h _).2 ⟨f, rfl⟩
  have u := (detNeZero (R := ℚ) D₀.mem).isUnit
  obtain ⟨M, hM⟩ : ∃ M, isKillingDistinct D₀.L ℚ * M = ιᵀ * isKillingDistinct D.L ℚ := ⟨_, mul_nonsing_inv_cancel_left _ _ u⟩
  obtain ⟨H, hH⟩ : ∃ H : Matrix _ _ F, ∀ f : F, (f • H).map (AddSubmonoidTotalDegreeCondition_2 F) = M * ω f := ⟨of fun i j =>
    ((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm ((entryAddMonoidHom ℚ i j).comp
      ((addMonoidHomMulLeft M).comp ω.toAddMonoidHom)).toRatLinearMap, fun f => Matrix.ext fun i j =>
      (congrArg (AddSubmonoidTotalDegreeCondition_2 F) (mul_comm _ _)).trans (LinearMap.BilinForm.apply_toDual_symm_apply (hB := traceForm_nondegenerate ℚ F) _ f)⟩
  have ho : ∀ f, H * mvPolynomialInProof_5 F (ω f) = f • H := fun f => aEqB_78 fun g => by
    rw [← Matrix.smul_mul, mvPolynomialEqMul_4, smul_smul, hH, hH, map_mul, Matrix.mul_assoc]
  have mapDomainEqDegree : ∀ A₀ A A₀' A', ι * A₀' = A' * ι → A₀'ᵀ * isKillingDistinct D₀.L ℚ = isKillingDistinct D₀.L ℚ * A₀ → A'ᵀ * isKillingDistinct D.L ℚ = isKillingDistinct D.L ℚ * A →
      (∀ f, ω f * A = A * ω f) → H * mvPolynomialInProof_5 F A = mvPolynomialInProof_5 F A₀ * H := fun A₀ A A₀' A' e e₀ e₁ k => aEqB_78 fun f => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, mvPolynomialEqMul_4, mvPolynomialEqMul_3, hH, Matrix.mul_assoc, k, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← nonsing_inv_mul_cancel_left _ (M * A) u, ← Matrix.mul_assoc _ M, hM, Matrix.mul_assoc ιᵀ, ← e₁, ← Matrix.mul_assoc ιᵀ, ← transpose_mul, ← e,
      transpose_mul, Matrix.mul_assoc A₀'ᵀ, ← hM, ← Matrix.mul_assoc A₀'ᵀ, e₀, Matrix.mul_assoc _ A₀, nonsing_inv_mul_cancel_left _ _ u]
  have ha : ∀ x, H * mvPolynomialInProof_5 F (ad D.L ℚ (ι *ᵥ x)) = mvPolynomialInProof_5 F (ad D₀.L ℚ x) * H := fun x => mapDomainEqDegree _ _ (-_) (-_)
    (by rw [Matrix.mul_neg, Matrix.neg_mul, b.2.2.1 x]) (by rw [transpose_neg, neg_mul, mulIdentity_13, neg_neg])
    (by rw [transpose_neg, neg_mul, mulIdentity_13, neg_neg]) fun f => c f _
  have hi : ∀ x, H *ᵥ subIffIdeal F x = 0 → x = 0 := fun x e => eq_zero_of_mulVec_eq_zero (detNeZero D.mem) (dotProduct_eq_zero _ fun v =>
    Bc.gen b (P := LinearMap.ker (dotProductBilin ℚ ℚ (isKillingDistinct D.L ℚ *ᵥ x))) (fun w m y => by
      obtain ⟨f, rfl⟩ := (h w).1 m
      have : (M * ω f) *ᵥ x = 0 := funext fun i => by
        simpa [← hH, mulVec, dotProduct, subIffIdeal, mul_sum, mul_comm _ ((x _ : ℚ) : F), mul_left_comm f, pm, mul_comm (x _)] using
          congrArg (fun v => AddSubmonoidTotalDegreeCondition_2 F (f * v i)) e
      refine (dotProduct_comm (isKillingDistinct D.L ℚ *ᵥ x) _).trans ?_
      rw [ mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, transpose_mul, Matrix.mul_assoc,
        (Bc.ofRealIdentity_6 m).isKillingDistinct, ← Matrix.mul_assoc, ← hM, Matrix.mul_assoc, ← mulVec_mulVec, this, mulVec_zero, dotProduct_zero]) v)
  have i0 : H * mvPolynomialInProof_5 F ι ≠ 0 := fun e => (Bc.valuationIdentity_7 s₀).ne' (by
    rw [← b.2.1, show ι = 0 from ext_iff_mulVec.2 fun x => (hi _ (by rw [← mvPolynomialIdentity_22, mulVec_mulVec, e, zero_mulVec])).trans (zero_mulVec _).symm,
      rank_zero])
  have h0 : H ≠ 0 := fun e => i0 (by rw [e, Matrix.zero_mul])
  have : ∀ a ∈ prodGt D₀.L ℚ, ∃ f : F, mvPolynomialInProof_5 F a * H = f • H := fun a m => by
    obtain ⟨w, m', e⟩ := Bc.mulIdentity_102 s₀ b (mvPolynomialIff_2.1 m)
    obtain ⟨f, rfl⟩ := (h w).1 m'
    exact ⟨f, (mapDomainEqDegree _ _ _ _ e (Bc.ofRealIdentity_6 (mvPolynomialIff_2.1 m)).isKillingDistinct (Bc.ofRealIdentity_6 m').isKillingDistinct fun g => by rw [← map_mul, mul_comm, map_mul]).symm.trans (ho f)⟩
  choose! j hj using this
  obtain ⟨ε, e1, e2, e3Impl, e4, e5⟩ := E.TraceCompCommExtIffMulVecTheory.traceLeCard s₀ j (smul_left_injective F h0 ((hj 1 (one_mem _)).symm.trans (by simp [mvPolynomialEqOne])))
    fun a p a' q => ⟨smul_left_injective F h0 ((hj _ (add_mem p q)).symm.trans (by
      rw [mvPolynomialEqSubringMonomial, map_add, Matrix.add_mul, ← mvPolynomialEqSubringMonomial, ← mvPolynomialEqSubringMonomial, hj a p, hj a' q]; exact (add_smul _ _ _).symm)),
      smul_left_injective F h0 ((hj _ (mul_mem p q)).symm.trans (by
        rw [mvPolynomialIdentity_15, Matrix.mul_assoc, hj a' q, Matrix.mul_smul, hj a p, smul_smul, mul_comm]))⟩
  have fx : ε * H = H := by
    obtain ⟨t, a, b⟩ := xMemW_3 (X := ε) {
      carrier := {X | ∃ t : F, X * H = t • H ∧ X * ε = t • ε}
      add_mem' := fun ⟨t, a, b⟩ ⟨s, a', b'⟩ => ⟨t + s, by simp only [Matrix.add_mul, add_smul, a, b, a', b', and_self]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun f _ ⟨t, a, b⟩ => ⟨f * t, by simp only [Matrix.smul_mul, smul_smul, a, b, and_self]⟩ } fun φ =>
      have := mvPolynomialIff_2.2 (traceIdentityMulVecNegMem φ e1); ⟨_, hj _ this, e4 _ this⟩
    rw [a, smul_left_injective F e3Impl (b.symm.trans (e2.trans (one_smul F ε).symm)), one_smul]
  have c1 : H * mvPolynomialInProof_5 F ι ∈ prodGt D₀.L F := E.TraceCompCommExtIffMulVecTheory.xMemProdGt fun x => by
    rw [Matrix.mul_assoc, ← mvPolynomialIdentity_15, b.2.2.1, mvPolynomialIdentity_15, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  obtain ⟨t, ht⟩ := e5 _ c1
  rw [mulIdentity_40 D₀.mem c1 e1, ← Matrix.mul_assoc, fx] at ht
  have t0 : t ≠ 0 := fun e => i0 (by rw [ht, e, zero_smul])
  have g1 : t⁻¹ • H * mvPolynomialInProof_5 F ι = ε := by rw [Matrix.smul_mul, ht, inv_smul_smul₀ t0]
  have g2 : ∀ f, t⁻¹ • H * mvPolynomialInProof_5 F (ω f) = f • t⁻¹ • H := fun f => by rw [Matrix.smul_mul, ho, smul_comm]
  have continuousLinearMapInProof : ε * t⁻¹ • H = t⁻¹ • H := by rw [Matrix.mul_smul, fx]
  have subgroupInProof_2 : ∀ x, t⁻¹ • H * mvPolynomialInProof_5 F (ad D.L ℚ (ι *ᵥ x)) = mvPolynomialInProof_5 F (ad D₀.L ℚ x) * t⁻¹ • H := fun x => by rw [Matrix.smul_mul, Matrix.mul_smul, ha]
  have decayLog : ∀ x, (t⁻¹ • H) *ᵥ subIffIdeal F x = 0 → x = 0 := fun x e => hi x ((smul_eq_zero.1 ((smul_mulVec _ _ _).symm.trans e)).resolve_left
    (inv_ne_zero t0))
  generalize t⁻¹ • H = G at g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog
  let W : Submodule F (MatrixMvPolynomialCondition D.n F) := LinearMap.eqLocus (mulLinearMap F G ∘ₗ matrixInProof_14 D.L F)
    ((mulLinearMap F).flip G ∘ₗ matrixInProof_14 D₀.L F ∘ₗ G.mulVecLin)
  refine ⟨ε, G, h, ⟨continuousLinearMapInProof, decayLog, fun w => valuationBound_5 (W :=
    { carrier := {w | ∃ x, G *ᵥ subIffIdeal F x = ε *ᵥ w}
      add_mem' := fun ⟨x, a⟩ ⟨y, a'⟩ => ⟨x + y, by rw [mulVec_add, ← a, ← a', ← mulVec_add]; exact congrArg _ (funext fun _ => Rat.cast_add _ _)⟩
      zero_mem' := ⟨0, by simp [show subIffIdeal F (0 : MatrixMvPolynomialCondition D.n ℚ) = 0 from funext fun _ => Rat.cast_zero]⟩
      smul_mem' := fun f w ⟨x, a⟩ => ⟨ω f *ᵥ x, by rw [← mvPolynomialIdentity_22, mulVec_mulVec, g2, smul_mulVec, a, mulVec_smul]⟩ }) fun φ =>
    ⟨ι *ᵥ (φ ∘ w), by rw [← mvPolynomialIdentity_22, mulVec_mulVec, g1]; rfl⟩⟩, e1, g1, g2, fun x => valuationBound_5 (W := W) fun φ => Bc.gen b
      (P := (W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ F).compLeft _)) (fun w m y => ?_) (φ ∘ x)⟩
  obtain ⟨f, rfl⟩ := (h w).1 m
  change G * ad D.L F (subIffIdeal F _) = ad D₀.L F (G *ᵥ subIffIdeal F _) * G
  rw [mvPolynomialIdentity_24, (Bc.ofRealIdentity_6 m).ad, mvPolynomialIdentity_15, ← Matrix.mul_assoc, g2, Matrix.smul_mul, subgroupInProof_2, ← mvPolynomialIdentity_22, ← mvPolynomialIdentity_22, mulVec_mulVec, mulVec_mulVec, g2,
    Matrix.smul_mul, g1, smul_mulVec, matrixMapSmulEq, polynomialEqCastHom e1, mvPolynomialIff_2.1 e1, Matrix.smul_mul, Matrix.mul_assoc, continuousLinearMapInProof, mvPolynomialIdentity_24]
variable {ε : FlipCondition D₀.n F} {G : Matrix (Fin D₀.n) (Fin D.n) F} (g : subalgebraInProof_8 D₀ D ι ω ε G)
include g
theorem subalgebraInProof_8.aevalEqU (x) : ε *ᵥ G *ᵥ x = G *ᵥ x := by rw [mulVec_mulVec, g.g.fix]
theorem subalgebraInProof_8.subringIdentity (f) : (f • 1, ω f) ∈ subalgebraInProof_9 G := pderivGt.2 ((g.o f).trans (by simp))
theorem subalgebraInProof_8.isKillingDistinct : isKillingDistinct D.L ℚ = isHomogeneousIdentity G (isKillingDistinct D₀.L ℚ) := Matrix.ext fun i j => by
  have k := fun i => (pderivGt (A := ad D₀.L F (G *ᵥ Pi.single i 1))).2 (by rw [← g.l, ← mvPolynomialIdentity_24, E.TraceCompCommExtIffMulVecTheory.singleIdentity_27])
  have := g.g.algebraicIndependentEqZero (forallFinTwoSignIdentityMap (k i) (k j))
  rw [← traceIdentity, mul_assoc, ← mvPolynomialIff_2.1 g.c, ← polynomialEqCastHom g.c, g.aevalEqU, ← traceIdentity, ← vecMul_transpose G (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec] at this
  rw [isHomogeneousIdentity, show mvPolynomialInProof_5 F (PureShimura.isKillingDistinct D₀.L ℚ) = PureShimura.isKillingDistinct D₀.L F from Matrix.ext fun _ _ => Rat.cast_intCast _]
  simpa using this
variable (b : PrimeMatrixCondition D₀ D ι N X)
include b
theorem subalgebraInProof_8.mapDomainEqDegree {t₀ t} (e : t * ι = ι * t₀) (c : ∀ w ∈ TrdegOverCondition_2 D, w * t = t * w) (c₀ : ∀ w ∈ TrdegOverCondition_2 D₀, w * t₀ = t₀ * w) :
    (mvPolynomialInProof_5 F t₀, t) ∈ subalgebraInProof_9 G ∧ Commute (mvPolynomialInProof_5 F t₀) ε := by
  have k : Commute (mvPolynomialInProof_5 F t₀) ε := xMemW_3 (LinearMap.eqLocus (.mulLeft F (mvPolynomialInProof_5 F t₀)) (.mulRight F (mvPolynomialInProof_5 F t₀))) fun φ =>
    Commute.map (c₀ _ (traceIdentityMulVecNegMem φ g.c)).symm (subringMonomial F)
  obtain ⟨t', h⟩ := g.g.ex k
  refine ⟨Bc.toPIdentity b (fun w m => ?_) c (g.g.injectiveMatrixZMod ?_) ▸ h, k⟩
  · obtain ⟨f, rfl⟩ := (g.cenImpl w).1 m
    exact g.g.mvPolynomialNeAeval (g.subringIdentity f) h ((Commute.one_left _).smul_left f)
  · rw [e, mvPolynomialIdentity_15, mvPolynomialIdentity_15, ← Matrix.mul_assoc, ← Matrix.mul_assoc, pderivGt.1 h, Matrix.mul_assoc, g.i, k.eq]
variable (s₀ : IsStarProjectionCondition D₀)
include s₀
theorem subalgebraInProof_8.matrixDep {c} (m : c ∈ TrdegOverCondition_2 D₀) : ∃ f, ι * c = ω f * ι ∧ ε * mvPolynomialInProof_5 F c = f • ε := by
  obtain ⟨w, m', e⟩ := Bc.mulIdentity_102 s₀ b m
  obtain ⟨f, rfl⟩ := (g.cenImpl w).1 m'
  exact ⟨f, e, by rw [← g.i, Matrix.mul_assoc, ← mvPolynomialIdentity_15, e, mvPolynomialIdentity_15, ← Matrix.mul_assoc, g.o, Matrix.smul_mul]⟩
theorem subalgebraInProof_8.degreeEqValuation (s : IsStarProjectionCondition D) : (D₀.n : ℚ) • ε.map (AddSubmonoidTotalDegreeCondition_2 F) = (D.n : ℚ) • 1 := sub_eq_zero.1 (E.TraceCompCommExtIffMulVecTheory.mulEqZero s₀ (sub_mem
    (Subalgebra.smul_mem _ (mvPolynomialIff_2.2 (traceIdentityMulVecNegMem _ g.c)) _) (Subalgebra.smul_mem _ (one_mem _) _)) fun c m => by
  obtain ⟨f, e, k⟩ := g.matrixDep b s₀ (mvPolynomialIff_2.1 m)
  have t := Bc.singleEqProdIdentity s₀ s b (A₀ := matrixInProof_4 c) (A := matrixInProof_4 (ω f)) (by rw [← mulIdentity_4, ← e, mulIdentity_4]) fun P p => p.specIdentity_2 (Bc.submoduleFgSpanIffFgSpanFinset ((g.cenImpl _).2 ⟨f, rfl⟩))
  have q : ∀ {n} (A : FlipCondition n ℚ), (matrixInProof_4 A).trace = A.trace := fun A => (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm
  rw [q, q, g.g.algebraicIndependentEqZero (g.subringIdentity f), smul_mul_assoc, one_mul, ← k, AddMonoidHom.map_trace (AddSubmonoidTotalDegreeCondition_2 F), mvPolynomialEqMul_4] at t
  rw [sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc, one_mul, trace_smul, trace_smul, sub_eq_zero]
  exact_mod_cast t)

end PureShimura.FixedLocusForms.sourceInProof
