import P.PureShimuraVarieties.GaloisActionOnPoints.MemOfMemNhdsWithinTendstoNhdsUniqueOfEventuallyEq
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.MapTraceIntCastEqIntCastIffDvdSubTheory
open Matrix Complex Filter Topology PureShimura.L EqLocusMemConsSelfTheory EventuallyMemNhdsWithinIffEqOrNeTheory Polynomial
variable {D : Dt} {e : FlipCondition D.n ℝ} {π g : FlipCondition D.n ℚ}

theorem polynomialIdentity {R : Type} [CommRing R] {p c : FlipCondition D.n R} (h : subalgebraMatrix p) (hc : c ∈ subalgebraInProof_19 D R) :
    ∃ b ∈ Algebra.adjoin R (Set.range fun x => ad D.L R (p *ᵥ x)), p * b = p * c :=
  h.adjoinEqTop ((Subalgebra.toSubmodule (Algebra.adjoin R (Set.range fun x => ad D.L R (p *ᵥ x)))).map (LinearMap.mulLeft R p))
    ⟨1, Subalgebra.one_mem _, mul_one p⟩
    (fun x => ⟨_, Algebra.subset_adjoin (R := R) ⟨x, rfl⟩, by
      show p * ad D.L R _ = _
      rw [← h.l, ← mul_assoc, h.id]⟩)
    (fun _ _ _ _ ⟨u, u1, primrecGtUnpair⟩ ⟨v, v1, v2⟩ => ⟨u * v, Subalgebra.mul_mem _ u1 v1, by
      rw [← primrecGtUnpair, ← v2]; exact h.mul (Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) u1) v⟩) hc
theorem sym {R : Type} [CommRing R] {p : FlipCondition D.n R} (h : subalgebraMatrix p) : pᵀ * isKillingDistinct D.L R = isKillingDistinct D.L R * p := mvPolynomialIdentity_4 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, traceIdentity, traceIdentity, ← h.r, ← h.l, mul_assoc]
theorem matrixEqMul_55 (l : ℝ →ₗ[ℚ] ℚ) (a : FlipCondition D.n ℚ) : (e * matrixInProof_4 a).map l = e.map l * a := Matrix.ext fun i j => by
  simp [mul_apply, matrixInProof_4, mul_comm (e _ _), ← Rat.smul_def, mul_comm (l _)]
theorem matrixEqMul_62 (l : ℝ →ₗ[ℚ] ℚ) (a : FlipCondition D.n ℚ) : (matrixInProof_4 a * e).map l = a * e.map l := Matrix.ext fun i j => by
  simp [mul_apply, matrixInProof_4, ← Rat.smul_def]
theorem traceEqMatrix_2 (l : ℝ →ₗ[ℚ] ℚ) (a : FlipCondition D.n ℚ) : (e.map l * a).trace = l (e * matrixInProof_4 a).trace := by
  rw [← matrixEqMul_55]; exact (AddMonoidHom.map_trace l _).symm
structure diagonalFMembership (e : FlipCondition D.n ℝ) (π : FlipCondition D.n ℚ) : Prop where
  subIdentity_4 : SubmoduleSpanCondition_4 D e
  ce : subalgebraMatrix π
  epImpl : e * matrixInProof_4 π = e
  z : ∀ v, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ isAdicCompleteIdeal v = 0) → π *ᵥ v = 0
  inj : ∀ B B', e.map (algebraMap ℝ ℂ) * mvPolynomialInProof_5 ℂ B = e.map (algebraMap ℝ ℂ) * mvPolynomialInProof_5 ℂ B' → π * B = π * B'
theorem inlGtInr (addBound_3 : F.LieSubmoduleCondition) (epImpl : IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : OfRealCondition) (h : SubmoduleSpanCondition_4 D e) {U : CoeffConstantZeroCondition D.n} (t : D.valuationPrimes U D.y₀) (s : D.submoduleSubmodule U D.y₀ = D.X) :
    ∃ π, diagonalFMembership e π ∧ ∀ v, π *ᵥ v ∈ U := by
  obtain ⟨π, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.continuousLinearMapProj addBound_3 epImpl epsilonMulVecMulVec h t s
  exact ⟨π, ⟨h, ⟨(primrecGtPair π 1 (by rw [p2, map_one, mul_one])).trans (mul_one π), fun v => (primrecGt v).2.symm, fun v => ((primrecGt v).2.trans (primrecGt v).1).symm⟩,
    Matrix.map_injective ofReal_injective ((Matrix.map_mul (f := ofRealHom)).trans (by rwa [← ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.aevalAevalIdentity_12] at p2)),
    fun v k => p3Impl v (ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.aevalIffSumAlgEquiv epsilonMulVecMulVec h k), primrecGtPair⟩, p1⟩
theorem diagonalFMembership.aevalEqU (h : diagonalFMembership e π) (a : SubsemiringDepSubringCondition D g) : g * (1 - π) = 1 - π := mulVec_injective (funext fun v => by
  rw [← mulVec_mulVec]
  refine a.2 _ fun y hy => ?_
  have := (h.subIdentity_4.2 (isAdicCompleteIdeal ((1 - π) *ᵥ v))).2 y hy
  rwa [← matrixIdentity_8, mulVec_mulVec _ e, show matrixInProof_4 (1 - π) = matrixInProof_4 1 - matrixInProof_4 π from map_sub (mvPolynomialInProof_5 ℝ) _ _, matrixEqOne, mul_sub, mul_one, h.epImpl, sub_self,
    zero_mulVec, sub_zero, ← matrixEqOne, ← show matrixInProof_4 (1 - π) = matrixInProof_4 1 - matrixInProof_4 π from map_sub (mvPolynomialInProof_5 ℝ) _ _, matrixIdentity_8] at this)
theorem diagonalFMembership.mvPolynomialNeAeval (el : IsAlgebraicSubDepCondition) (h : diagonalFMembership e π) (a : SubsemiringDepSubringCondition D g) : g * π = π * g := by
  have b := isUnitNeZero el a
  have k : (1 - π)ᵀ * isKillingDistinct D.L ℚ = isKillingDistinct D.L ℚ * (1 - π) := by rw [transpose_sub, transpose_one, sub_mul, mul_sub, one_mul, mul_one, sym h.ce]
  have : (1 - π) * g = 1 - π := ((isUnit_iff_isUnit_det _).2 (detNeZero D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← k]
    conv_lhs => rw [← h.aevalEqU a, transpose_mul, mul_assoc, mul_assoc, ← mul_assoc gᵀ, MvPolynomialIsHomogeneousCondition.isKillingDistinct b.2 (mul_nonsing_inv _ b.1)])
  have := this.trans (h.aevalEqU a).symm
  rwa [sub_mul, mul_sub, one_mul, mul_one, sub_right_inj, eq_comm] at this
theorem diagonalFMembership.algebraMapIdentity_422 (h : diagonalFMembership e π) : e.map (algebraMap ℝ ℂ) * mvPolynomialInProof_5 ℂ π = e.map (algebraMap ℝ ℂ) := by
  have := congrArg (algebraMap ℝ ℂ).mapMatrix h.epImpl
  rwa [map_mul, show matrixInProof_4 π = mvPolynomialInProof_5 ℝ π from rfl, algebraMapEqMvPolynomial_3] at this

theorem diagonalFMembership.mulEqZero (epImpl : IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : OfRealCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (h : diagonalFMembership e π) : ∀ b ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)),
    (∀ ε ∈ Set.range fun l : ℝ →ₗ[ℚ] ℚ => e.map l, ∀ b' ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)),
      (ε * π * b' * b).trace = 0) → π * b = 0 := fun b hb k => by
  obtain ⟨V, t, s⟩ := isGaloisLeFinrank dimInProof_2 D
  obtain ⟨e', i, -, -, n⟩ := epImpl D
  rw [← ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.eIdentity_12 epsilonMulVecMulVec h.subIdentity_4 i, ← countableLeIntermediateField h.subIdentity_4] at n
  have matrixInProof_11 := EventuallyMemNhdsWithinIffEqOrNeTheory.ofRealIdentity_6 epsilonMulVecMulVec h.subIdentity_4
  have m : ∀ b ∈ Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)), matrixInProof_4 b ∈ subalgebraInProof_19 D ℝ := fun b hb =>
    mvPolynomialMemB_4 (subalgebraInProof_19 D ℝ) (by rintro _ ⟨x, rfl⟩; rw [mvPolynomialEqAlgebraMap_5]; exact sMembership_5 _) hb
  obtain ⟨a, a1, a2⟩ := polynomialIdentity matrixInProof_11 (m b hb)
  let W := Submodule.span ℝ ((fun b => e * matrixInProof_4 b) '' (Algebra.adjoin ℚ (Set.range fun x => ad D.L ℚ (π *ᵥ x)) : Set (FlipCondition D.n ℚ)))
  have w : W * W ≤ W := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨u, u1, rfl⟩, _, ⟨v, v1, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨u * v, mul_mem u1 v1, by simp only [mulIdentity_4]; exact matrixInProof_11.mul (m u u1) _⟩
  have := (n V t s).2 a a1 fun c hc => by
    have hc : c ∈ subalgebraInProof_19 D ℝ := Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hc
    rw [a2, trace_mul_comm, ← mul_assoc, ← matrixInProof_11.mvPolynomialNeAeval hc]
    refine Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulRight ℝ (matrixInProof_4 b))) |>.2 ?_
      (matrixInProof_11.adjoinEqTop W (Submodule.subset_span ⟨1, one_mem _, by simp only [matrixEqOne, mul_one]⟩)
        (EqLocusMemConsSelfTheory.top (W.comap (LinearMap.mulLeft ℝ e ∘ₗ matrixInProof_14 D.L ℝ)) (algebraMap ℚ ℝ) fun x => Submodule.subset_span
          ⟨_, Algebra.subset_adjoin ⟨x, rfl⟩, by
            show e * matrixInProof_4 (ad D.L ℚ _) = e * ad D.L ℝ (isAdicCompleteIdeal x)
            rw [← h.ce.l, mulIdentity_4, ← mul_assoc, h.epImpl, matrixIdentity_12]⟩) (fun _ _ _ _ u v => w (Submodule.mul_mem_mul u v)) hc)
    rintro _ ⟨u, u1, rfl⟩
    refine (Module.forall_dual_apply_eq_zero_iff ℚ (e * matrixInProof_4 u * matrixInProof_4 b).trace).1 fun l => ?_
    rw [← k _ ⟨l, rfl⟩ u u1, mul_assoc (e.map l * π), mul_assoc (e.map l), traceEqMatrix_2, mulIdentity_4, ← mul_assoc, h.epImpl, mulIdentity_4, mul_assoc]
  refine (h.inj b 0 ?_).trans (mul_zero π)
  have := congrArg (algebraMap ℝ ℂ).mapMatrix (a2.symm.trans this)
  rwa [map_mul, show matrixInProof_4 b = mvPolynomialInProof_5 ℝ b from rfl, algebraMapEqMvPolynomial_3, map_zero, ← mul_zero (e.map (algebraMap ℝ ℂ)), ← map_zero (mvPolynomialInProof_5 ℂ)] at this

theorem diagonalFMembership.isAlgClosedIsLocalRing (epImpl : IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : OfRealCondition) (el : IsAlgebraicSubDepCondition) (h : diagonalFMembership e π) {δ δ' : FlipCondition D.n ℚ} {y x} {η : FlipCondition D.n ℂ} (a : AnalyticOnNhdBallMapsToKroneckerData D δ y x) (a' : SubsemiringDepSubringCondition D δ')
    (b : N.IsUnitCondition D η) (c : η * e.map ofReal = e.map ofReal * η) (d : (e * matrixInProof_4 δ').map ofReal * η = η * (e * matrixInProof_4 δ).map ofReal) :
    ∃ x', submoduleResidueField π δ x (π * δ') x' := by
  have mvPolynomialBound : subalgebraMatrix (e.map (algebraMap ℝ ℂ)) := (EventuallyMemNhdsWithinIffEqOrNeTheory.ofRealIdentity_6 epsilonMulVecMulVec h.subIdentity_4).map (algebraMap ℝ ℂ)
  have g1 := mvPolynomialIdentity_8 epImpl epsilonMulVecMulVec el h.subIdentity_4 ℂ a.1
  have g2 := mvPolynomialIdentity_8 epImpl epsilonMulVecMulVec el h.subIdentity_4 ℂ a'
  have f : ∀ g, (e * matrixInProof_4 g).map ofReal = e.map (algebraMap ℝ ℂ) * mvPolynomialInProof_5 ℂ g := fun g => by
    rw [← algebraMapEqMvPolynomial_3 (F := ℝ)]; exact map_mul (algebraMap ℝ ℂ).mapMatrix _ _
  rw [f, f] at d
  have k := submoduleResidueField.conj (x := x) mvPolynomialBound b c (by rw [mul_assoc, g1]) (by rw [mul_assoc, g2]) d (submoduleResidueField.self mvPolynomialBound g1.symm)
  have e1 := h.algebraMapIdentity_422
  have e2 : mvPolynomialInProof_5 ℂ π * e.map (algebraMap ℝ ℂ) = e.map (algebraMap ℝ ℂ) := ((isUnit_iff_isUnit_det _).2 (detNeZero D.mem).isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← sym (p := mvPolynomialInProof_5 ℂ π) (h.ce.map (algebraMap ℚ ℂ)), mul_assoc, ← sym mvPolynomialBound, ← mul_assoc, ← transpose_mul, e1])
  have hi := h.inj
  generalize e.map (algebraMap ℝ ℂ) = p at *
  generalize η *ᵥ _ = z at k
  have q : ∀ P, p * aeval (p * mvPolynomialInProof_5 ℂ δ') P = p * mvPolynomialInProof_5 ℂ (aeval (π * δ') P) := fun P => by
    have := aevalIdentity_349 (η := 1) (r := p * mvPolynomialInProof_5 ℂ δ') (r' := mvPolynomialInProof_5 ℂ (π * δ')) (by simp) mvPolynomialBound.id (by rw [mul_assoc, g2]) (by
      rw [map_mul, mul_assoc, g2, ← mul_assoc, ← mul_assoc, e1, e2]) (by
      rw [one_mul, mul_one, map_mul, ← mul_assoc, ← mul_assoc, mvPolynomialBound.id, e1]) P
    rwa [one_mul, mul_one, aeval_algHom_apply] at this
  obtain ⟨P₀, h0⟩ := subringEqFromBlocks a
  obtain ⟨m, m1, prodEqMul⟩ : ∃ m, π * m = m ∧ p * mvPolynomialInProof_5 ℂ m = p * ad D.L ℂ z :=
    ⟨π * aeval (π * δ') P₀, by rw [← mul_assoc, h.ce.id], by rw [map_mul, ← mul_assoc, e1, ← q, (k P₀).2 h0]⟩
  obtain ⟨x', rfl⟩ := existsIsUnitTraceLinearMap D.mem (δ := m) fun v => by
    have := hi (ad D.L ℚ (m *ᵥ v)) (m * ad D.L ℚ v - ad D.L ℚ v * m) (by
      rw [map_sub, map_mul, map_mul, mvPolynomialEqAlgebraMap_5, mvPolynomialEqAlgebraMap_5, ← mapMatrixIdentity, mvPolynomialBound.l, mulVec_mulVec, mul_sub, ← mul_assoc, ← mul_assoc,
        mvPolynomialBound.mvPolynomialNeAeval (sMembership_5 _), mul_assoc _ p, show (algebraMap ℚ ℂ).mapMatrix m = mvPolynomialInProof_5 ℂ m from rfl, prodEqMul, mvPolynomialBound.l, mulIdentity_3])
    rwa [h.ce.l, mulVec_mulVec, mul_sub, ← mul_assoc, ← mul_assoc, h.ce.mvPolynomialNeAeval (sMembership_5 _), mul_assoc _ π, m1] at this
  refine ⟨x', fun P => ⟨fun u => hi _ _ ?_, fun u => hi _ _ (by rw [prodEqMul, (k P).2 u, q])⟩⟩
  have := aevalIdentity_349 (η := 1) (r := ad D.L ℂ z) (r' := mvPolynomialInProof_5 ℂ (ad D.L ℚ x')) (by simp) mvPolynomialBound.id (mvPolynomialBound.mvPolynomialNeAeval (sMembership_5 _)) (by
    rw [mvPolynomialEqAlgebraMap_5]; exact mvPolynomialBound.mvPolynomialNeAeval (sMembership_5 _)) (by rw [one_mul, mul_one, prodEqMul]) P
  rwa [one_mul, mul_one, aeval_algHom_apply, ← (k P).1 u] at this
theorem mvPolynomialAlgebraMap_6 (K : Type) [CommRing K] [Algebra ℚ K] {α r x x'} (h : submoduleResidueField π α x r x') :
    submoduleResidueField (mvPolynomialInProof_5 K π) α x (mvPolynomialInProof_5 K r) (algebraMap ℚ K ∘ x') := fun P =>
  ⟨fun u => by rw [← mvPolynomialEqAlgebraMap_5, aeval_algHom_apply, ← map_mul, ← (h P).1 u], fun u => by
    rw [← mvPolynomialEqAlgebraMap_5, aeval_algHom_apply, ← map_mul, ← map_mul, (h P).2 u]⟩

end PureShimura.GaloisActionOnPoints.MapTraceIntCastEqIntCastIffDvdSubTheory
