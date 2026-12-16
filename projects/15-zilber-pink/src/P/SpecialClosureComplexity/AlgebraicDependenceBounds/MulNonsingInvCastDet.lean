import P.SpecialClosureComplexity.AlgebraicDependenceBounds.HImageDisjointAckConditionCondition
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix
import P.PureShimuraVarieties.DerivativeEstimates.ArithmeticActionIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AlgebraicCoordinates.SubmoduleMatrixCondition
open Matrix PureShimura.L PureShimura.AdelicGaloisAction
open W (aevalIff_2)
variable {D D' : Dt} {l m n : ℕ}

def c (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ := A.map Int.cast
theorem completionIdentity_2 (A : Matrix (Fin l) (Fin m) ℤ) (B : Matrix (Fin m) (Fin n) ℤ) : c (A * B) = c A * c B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem addMembership_13 (A B : Matrix (Fin m) (Fin n) ℤ) : c (A + B) = c A + c B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem subMembership_20 (A B : Matrix (Fin m) (Fin n) ℤ) : c (A - B) = c A - c B := Matrix.ext fun _ _ => Int.cast_sub _ _
theorem matrixCastMulEq (k : ℤ) (A : Matrix (Fin m) (Fin n) ℤ) : c (k • A) = (k : ℚ) • c A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem completionEqU_2 : c (1 : FlipCondition n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem expSymIffAdd {N : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} (h : expSym N A B) : ∃ R, A = B + (N : ℤ) • R := by
  choose R hR using h
  exact ⟨of R, sub_eq_iff_eq_add'.1 (Matrix.ext hR)⟩
theorem expSymIffCastRingHom_2 {N : ℕ} {A B : FlipCondition n ℤ} : expSym N A B ↔ (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm
theorem aevalIffIdentity (α : Matrix (Fin l) (Fin m) ℚ) (β : Matrix (Fin m) (Fin n) ℚ) (y : MatrixMvPolynomialCondition n ℝ) : aevalIff_2 (α * β) y = aevalIff_2 α (aevalIff_2 β y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem aevalIffEqY_2 (y : MatrixMvPolynomialCondition n ℝ) : aevalIff_2 (1 : FlipCondition n ℚ) y = y := (congrArg (· *ᵥ y) matrixEqOne).trans (one_mulVec y)
theorem arithmeticActionEqAevalIff {M : ℕ} (d : 3 ∣ M) {A : FlipCondition D.n ℤ} (g : expSym M A 1) (h : D.Hom D (c A)) : ∃ γ ∈ D.subMembership M, ∀ y, arithmeticAction γ y = aevalIff_2 (c A) y := by
  have e : matrixInProof_4 (c A) = A.map (Int.cast : ℤ → ℝ) := Matrix.ext fun _ _ => Rat.cast_intCast _
  have d0 : A.det ≠ 0 := fun z => by
    have := congrArg det (expSymIffCastRingHom_2.1 (expSym_4 d g))
    rw [← RingHom.map_det, z, map_zero, map_one, det_one] at this
    exact zero_ne_one this
  have r : AutomorphicForms.StarCastGtCondition D (A.map (Int.cast : ℤ → ℝ)) := ⟨⟨((Int.cast_det A).symm.trans_ne (Int.cast_ne_zero.2 d0)).isUnit, e ▸ matrixIdentity_14 h⟩,
    e ▸ (h.2 : ∀ y ∈ D.X, matrixInProof_4 (c A) *ᵥ y ∈ D.X)⟩
  have k := congrArg det (MvPolynomialIsHomogeneousCondition.isKillingDistinct r.1.2 (mul_nonsing_inv _ r.1.1))
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (detNeZero D.mem)] at k
  have u : IsUnit A.det := IsUnit.of_mul_eq_one A.det (Int.cast_injective (α := ℝ) (by
    rw [Int.cast_mul, Int.cast_det, Int.cast_one]; exact k))
  have inj : Function.Injective ((Int.castRingHom ℝ).mapMatrix : FlipCondition D.n ℤ →+* FlipCondition D.n ℝ) := Matrix.map_injective Int.cast_injective
  refine ⟨⟨A, A⁻¹, mul_nonsing_inv _ u, nonsing_inv_mul _ u⟩, Subgroup.subset_closure ⟨⟨fun x => inj ?_, Set.Subset.antisymm
    (Set.image_subset_iff.2 r.2) fun x hx => ⟨_, (AutomorphicForms.P.fderivIdentityMulNonsingInv r).2 x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x)
      (mul_nonsing_inv _ r.1.1)).trans (one_mulVec x))⟩⟩, g⟩, fun y => (congrArg (· *ᵥ y) e).symm⟩
  rw [map_mul, map_mul, ← AutomorphicForms.Y.castRingHomIdentity_2, ← AutomorphicForms.Y.castRingHomIdentity_2]
  exact (r.1.2 _).trans (congrArg (fun v => ad D.L ℝ v * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℝ) _ x i).symm))

variable (D D') in
structure valuationSubringTotalDegree (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (α' : Matrix (Fin D.n) (Fin D'.n) ℚ) (q : ℕ) : Prop where
  hom : D.Hom D' α ∧ D'.Hom D α'
  inv : α * α' = 1 ∧ α' * α = 1
  den : ∃ (a a' : ℕ), ∃ A A', c A = (a : ℚ) • α ∧ c A' = (a' : ℚ) • α' ∧ q = a * a'
variable {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {α' : Matrix (Fin D.n) (Fin D'.n) ℚ} {q : ℕ}
theorem valuationSubringTotalDegree.symm (h : valuationSubringTotalDegree D D' α α' q) : valuationSubringTotalDegree D' D α' α q :=
  ⟨h.hom.symm, h.inv.symm, let ⟨a, a', A, A', e, e', f⟩ := h.den; ⟨a', a, A', A, e', e, f.trans (mul_comm _ _)⟩⟩
theorem existsDetNatAbs_3 (h : D.subsemiringDep D' α) {N : ℕ} (d : ∀ i k, (α i k).den ∣ N) : ∃ α', valuationSubringTotalDegree D D' α α' (N ^ 2 * (isKillingDistinct D.L ℤ).det.natAbs) := by
  have sj := (bijectiveSubsetMatrix h).2
  obtain ⟨n, L, y₀, p⟩ := D
  obtain ⟨n', L', subtypeInProof_4, p'⟩ := D'
  obtain ⟨rk, rfl : n = n', h⟩ := h
  change FlipCondition n ℚ at α
  have u : IsUnit α.det := (isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (rk.symm.trans (rank_eq_finrank_span_cols _)))))
  have i := mul_nonsing_inv α u
  have i' := nonsing_inv_mul α u
  have a : ∀ x, ad L' ℚ (α *ᵥ x) = α * ad L ℚ x * α⁻¹ := fun x => by
    rw [show α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α from h.1 x, mul_assoc, i, mul_one]
  have k : αᵀ * (isKillingDistinct L' ℚ * α) = isKillingDistinct L ℚ := mvPolynomialIdentity_4 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, traceIdentity, traceIdentity, a, a, mul_assoc α, mul_assoc α,
      trace_mul_comm]
    simp only [mul_assoc, i', mul_one]
    rw [← mul_assoc α⁻¹, i', one_mul]
  choose A hA using fun i k => show ∃ z : ℤ, (z : ℚ) = N * α i k from let ⟨t, e⟩ := d i k
    ⟨(α i k).num * t, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]⟩
  have eA : c (of A) = (N : ℚ) • α := Matrix.ext hA
  obtain ⟨s, hs⟩ : (isKillingDistinct L ℤ).det ∣ (isKillingDistinct L ℤ).det.natAbs := Int.dvd_natAbs.2 dvd_rfl
  refine ⟨α⁻¹, ⟨h, fun x => ?_, fun x hx => ?_⟩, ⟨i, i'⟩, N, N * (isKillingDistinct L ℤ).det.natAbs, _, s • ((isKillingDistinct L ℤ).adjugate * ((of A)ᵀ * isKillingDistinct L' ℤ)),
    eA, ?_, by rw [sq, mul_assoc]⟩
  · have := a (α⁻¹ *ᵥ x)
    rw [mulVec_mulVec, i, one_mulVec] at this
    show α⁻¹ * ad L' ℚ x = ad L ℚ (α⁻¹ *ᵥ x) * α⁻¹
    rw [this, ← mul_assoc, ← mul_assoc, i', one_mul]
  · obtain ⟨y, hy, rfl⟩ := sj hx
    exact Set.mem_of_eq_of_mem ((aevalIffIdentity α⁻¹ α y).symm.trans (by rw [i', aevalIffEqY_2])) hy
  have k1Impl : αᵀ * c (isKillingDistinct L' ℤ) = c (isKillingDistinct L ℤ) * α⁻¹ := by
    rw [show c (isKillingDistinct L ℤ) = αᵀ * (c (isKillingDistinct L' ℤ) * α) from k.symm, mul_assoc, mul_assoc, i, mul_one]
  show c (s • ((isKillingDistinct L ℤ).adjugate * ((of A)ᵀ * isKillingDistinct L' ℤ))) = ((N * (isKillingDistinct L ℤ).det.natAbs : ℕ) : ℚ) • α⁻¹
  rw [matrixCastMulEq, completionIdentity_2, completionIdentity_2, show c (of A)ᵀ = (N : ℚ) • αᵀ from congrArg transpose eA, smul_mul_assoc, k1Impl, mul_smul_comm, ← mul_assoc, ← completionIdentity_2,
    adjugate_mul, matrixCastMulEq, completionEqU_2, smul_mul_assoc, one_mul, Nat.cast_mul, ← Int.cast_natCast (isKillingDistinct L ℤ).det.natAbs, hs, Int.cast_mul]
  module

theorem move (fn : YUCondition) (b : valuationSubringTotalDegree D D' α α' q) {C : D.BaseBaseIsAlgebraicYData} (C' : D'.BaseBaseIsAlgebraicYData) {M L : ℕ} (p : 0 < M) (d : 3 ∣ M) (hLNonneg : 0 < L) (natDegreeBound : q * M ∣ L)
    {σ : ℂ ≃+* ℂ} (z : σ (C'.ζ M) = C'.ζ M) {y y' u} (m : C.SrcTgtCoreConditionToRData σ y y' u) (g : expSym L (u L) 1) :
    SiegelModularVarieties.F.ClosedConditionDimCondition_2 D'.X (C'.θ M) σ (aevalIff_2 α y) (aevalIff_2 α y') := by
  have w := C.wf _ _ _ _ m
  obtain ⟨x, v, m', g'⟩ := (C'.ex M σ p d z).1 _ (b.hom.1.2 y w.1)
  obtain ⟨β, J, ⟨t, A, B, t0, hA, hB, l⟩, rfl⟩ := fn D D' C C' σ α y y' x u v b.hom.1 m m'
  obtain ⟨u', -, e⟩ := C.inv _ _ _ _ m
  have inlInr_2 := Nat.mul_pos t0 hLNonneg
  have c1 : expSym L (u' (t * L)) 1 := by
    have := expSym_5 (expSym_3 (A := u' (t * L))) (expSym_2 (isSymmInProof (w.2.2.2.1 _ _ inlInr_2 (dvd_mul_left L t))) g)
    rw [mul_one] at this
    exact expSym_2 (isSymmInProof this) (expSym_4 (dvd_mul_left _ _) (e _ inlInr_2))
  obtain ⟨T, e1⟩ := expSymIffAdd c1
  have e2 := expSym_2 (isSymmInProof ((C'.wf _ _ _ _ m').2.2.2.1 M _ inlInr_2 (((dvd_mul_left M q).trans natDegreeBound).mul_left t))) g'
  obtain ⟨R', e3Impl⟩ := expSymIffAdd (expSym_9 (e _ inlInr_2))
  obtain ⟨R, e4⟩ := expSymIffAdd (l _ inlInr_2)
  generalize v (t * L) = V at e2 e4
  have e5 : V * A * u' (t * L) - ((t * L : ℕ) : ℤ) • (R * u' (t * L) + B * R') = B := by
    rw [e4, Matrix.add_mul, Matrix.mul_assoc B, e3Impl, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    abel
  generalize R * u' (t * L) + B * R' = Y at e5
  have e6 : c V * α * c (u' (t * L)) - (L : ℚ) • c Y = β := smul_right_injective _ (Nat.cast_ne_zero.2 t0.ne' : (t : ℚ) ≠ 0) (by
    have := congrArg c e5
    rw [subMembership_20, completionIdentity_2, completionIdentity_2, matrixCastMulEq, show c A = _ from hA, show c B = _ from hB, Matrix.mul_smul, Matrix.smul_mul, Int.cast_natCast,
      Nat.cast_mul, mul_smul, ← smul_sub] at this
    exact this)
  obtain ⟨a, a', A₀, A₁, pairIdentity, f1, rfl⟩ := b.den
  obtain ⟨k, hk⟩ := natDegreeBound
  have e7Impl : c (V + (M : ℤ) • ((k : ℤ) • (V * (A₀ * (T * A₁))) - (a * k : ℤ) • (Y * A₁))) = β * α' := by
    rw [← e6, e1]
    simp only [addMembership_13, subMembership_20, matrixCastMulEq, completionIdentity_2, completionEqU_2, pairIdentity, f1, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, b.inv.1, hk]
    push_cast
    module
  obtain ⟨γ, g1, g2⟩ := arithmeticActionEqAevalIff d (expSym_2 (fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl) e2) (by
    rw [e7Impl]
    exact ⟨fun x => by rw [Matrix.mul_assoc, b.hom.2.1, ← Matrix.mul_assoc, J.1, Matrix.mul_assoc, mulVec_mulVec], fun x hx =>
      Set.mem_of_eq_of_mem (aevalIffIdentity β α' x) (J.2 _ (b.hom.2.2 x hx))⟩ :
        D'.Hom D' (c (V + (M : ℤ) • ((k : ℤ) • (V * (A₀ * (T * A₁))) - (a * k : ℤ) • (Y * A₁)))))
  have h1 := b.hom.1.2 y' w.2.1
  obtain ⟨h0, h2, s, s0, hs⟩ := (C'.ex M σ p d z).2 _ _ _ m' g'
  obtain ⟨s', s1, hs'⟩ := ((C'.base M p d).1.sep _ h1 _ h2).2 ⟨γ, g1, ((g2 (aevalIff_2 α y')).trans (by
    rw [e7Impl, ← aevalIffIdentity, Matrix.mul_assoc, b.inv.2, Matrix.mul_one]; rfl)).symm⟩
  exact ⟨h0, h1, s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, by rw [mul_smul]; exact (eq_inv_smul_iff₀ s1).2 (hs'.symm.trans hs)⟩

end PureShimura.AlgebraicCoordinates.SubmoduleMatrixCondition
