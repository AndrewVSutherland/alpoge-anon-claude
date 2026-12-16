import P.PureShimuraVarieties.GaloisActionOnPoints.RelativeInequalityAt
import P.PureShimuraVarieties.GaloisActionOnPoints.PolynomialMvPolynomial
import P.PureShimuraVarieties.GaloisActionOnPoints.EvalEqProdRootsGrw
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory
open Matrix Complex PureShimura.L NormedSpace
open AutomorphicForms (adjoinEqA)
open AutomorphicForms.G (algebraMapIdentity_2 hasDerivAtGtNormedSpace)
def AnalyticOnNhdMetricCondition : Prop := ∀ (D : Dt) M, 0 < M → 3 ∣ M → ∃ U, D.valuationPrimes U D.y₀ ∧ D.submoduleSubmodule U D.y₀ = D.X ∧
  ∀ x ∈ U, ad D.L ℚ x ∈ Submodule.span ℚ ((fun γ => algebraMapIffMul γ - 1) '' (D.subMembership M : Set (memPts D.n)))
theorem valuationLePow (bs : SubringBaseCondition) (fpImpl : TorCondition) (al : CharZeroFamCondition) (fkImpl : F.IsCompactRelBoundCondition) (dimInProof_2 : F.LieValuationPrimesCondition) : AnalyticOnNhdMetricCondition := fun D M M0 M3Impl => by
  obtain ⟨r, θ, 𝒯, hB⟩ := bs D M M0 M3Impl
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have n0 : D.SubSubmoduleCondition ⊤ D.y₀ := ⟨ho, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩
  have hW := (al D M _ θ 𝒯 M0 M3Impl hB _ _ n0).1
  obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, h4⟩ := fpImpl D M _ θ 𝒯 M0 M3Impl hB _ hW
  obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
  obtain ⟨t, sub⟩ := h3 y hy
  have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D M _ θ 𝒯 M0 M3Impl hB _ _ t.1).1.1
    ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
      (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
      fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
  obtain ⟨γ, hγ, h6Impl⟩ := (fkImpl D U y t.1).2 M _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m,
    ((congrArg (· *ᵥ x) idealIdentityEqOne).trans (one_mulVec x)).symm⟩
  have h7 : D.X ⊆ D.submoduleSubmodule U y := by
    have := Set.image_mono (f := arithmeticAction γ⁻¹) (show D.X ⊆ _ from fun x m => h6Impl ⟨m, yMemSubmodule⟩)
    rwa [(((canonicalHeights D M).1 _).1 (inv_mem hγ)).1.2, ← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval] at this
  refine ⟨U, ((dimInProof_2 D U y).2 t).1 _ (h7 ho), Set.ext fun x => ⟨And.left, fun m => ⟨m, ?_⟩⟩, fun x m => ?_⟩
  · exact sub_sub_sub_cancel_right x D.y₀ y ▸ sub_mem (h7 m).2 (h7 ho).2
  · obtain ⟨_, c, γ, a, e⟩ := h4 x m
    exact e ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ i, (a i).1, rfl⟩)

variable {D : Dt} {e : FlipCondition D.n ℝ} {w : MatrixMvPolynomialCondition D.n ℝ}
theorem valueEqZero_288 (h : ∀ y ∈ D.X, w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ (y - D.y₀) = 0) : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w = 0 := fun y hy =>
  AutomorphicForms.G.vEqZero_7 (yMemPts hy) (by
    generalize matrixInProof_21 D.L y *ᵥ _ = v
    have := hasDerivAtGtNormedSpace (ad D.L ℝ v) (w ᵥ* isKillingDistinct D.L ℝ) y 0
    rw [show (fun s : ℝ => _) = fun _ => w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ D.y₀ from funext fun s => by
      have := h _ (expMembership (s • v) hy)
      rwa [mulVec_sub, dotProduct_sub, sub_eq_zero, matrixMapSmulEq, dotProduct_mulVec] at this] at this
    have := this.unique (hasDerivAt_const _ _)
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec, ← dotProduct_mulVec] at this
    rw [vecMulTransposeDotProductMulVecEq, mulVecDotProductEq y v, mulVec_neg, dotProduct_neg, this, neg_zero, neg_zero])
theorem mulIdentity_832 (epImpl : OfRealCondition) (h : SubmoduleSpanCondition_4 D e) (v : MatrixMvPolynomialCondition D.n ℝ) : ad D.L ℝ v * e = ad D.L ℝ (e *ᵥ v) :=
  Matrix.map_injective ofReal_injective (by
    have := ((epImpl D e h).2.1 (comapIdentity v)).2
    rw [← comapIdentityEqOfReal, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom] at this
    exact (Matrix.map_mul (f := ofRealHom)).trans this)
theorem aevalIffSumAlgEquiv (epImpl : OfRealCondition) (h : SubmoduleSpanCondition_4 D e) (k : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w = 0) : e *ᵥ w = 0 :=
  xEqZero_2 D.mem (mulVec_injective (funext fun v => by
    rw [← mulIdentity_832 epImpl h, ← mulVec_mulVec, zero_mulVec]
    exact Submodule.span_le (p := LinearMap.ker (ad D.L ℝ w).mulVecLin) |>.2 (fun y hy =>
      (mulVecDotProductEq w y).trans (neg_eq_zero.2 (k y hy))) (h.2 v).1))
theorem eIdentity_12 (epImpl : OfRealCondition) (h : SubmoduleSpanCondition_4 D e) {e'} (h' : SubmoduleSpanCondition_4 D e') : e = e' := mulVec_injective (funext fun v => by
  have := aevalIffSumAlgEquiv epImpl h (h'.2 v).2
  rw [mulVec_sub, sub_eq_zero] at this
  exact this.trans (Submodule.span_le (p := LinearMap.eqLocus e.mulVecLin LinearMap.id) |>.2 h.1 (h'.2 v).1))
abbrev ι {n : ℕ} : FlipCondition n ℚ →+* FlipCondition n ℂ := (Rat.castHom ℂ).mapMatrix
theorem aevalAevalIdentity_12 {n : ℕ} (B : FlipCondition n ℚ) : (matrixInProof_4 B).map ofReal = ι B := Matrix.ext fun _ _ => ofReal_ratCast _
theorem comapIdentityIdentity_53 {n : ℕ} (B : FlipCondition n ℚ) (v : MatrixMvPolynomialCondition n ℚ) : ι B *ᵥ comapIdentity (isAdicCompleteIdeal v) = comapIdentity (isAdicCompleteIdeal (B *ᵥ v)) := by rw [← aevalAevalIdentity_12, ← comapIdentityEqOfReal, matrixIdentity_8]
theorem comapIdentityIdentity_62 (v : MatrixMvPolynomialCondition D.n ℚ) : ι (ad D.L ℚ v) = ad D.L ℂ (comapIdentity (isAdicCompleteIdeal v)) := by rw [comapIdentityEqOfRealHom, matrixIdentity_12, aevalAevalIdentity_12]
theorem aEqB_97 {n : ℕ} {A B : FlipCondition n ℂ} (h : ∀ j, A *ᵥ comapIdentity (isAdicCompleteIdeal (Pi.single j 1)) = B *ᵥ comapIdentity (isAdicCompleteIdeal (Pi.single j 1))) : A = B :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [← show comapIdentity (isAdicCompleteIdeal (Pi.single j 1)) = Pi.single j 1 from funext fun k => by
      by_cases e : k = j <;> simp [comapIdentity, isAdicCompleteIdeal, e]]
    exact h j
theorem continuousLinearMapProj (addBound_3 : F.LieSubmoduleCondition) (epImpl : IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : OfRealCondition) (h : SubmoduleSpanCondition_4 D e) {U : CoeffConstantZeroCondition D.n} (t : D.valuationPrimes U D.y₀) (s : D.submoduleSubmodule U D.y₀ = D.X) :
    ∃ π : FlipCondition D.n ℚ, (∀ v, π *ᵥ v ∈ U) ∧ e.map ofReal * ι π = e.map ofReal ∧ (∀ v, e *ᵥ isAdicCompleteIdeal v = 0 → π *ᵥ v = 0) ∧
      (∀ B B', e.map ofReal * ι B = e.map ofReal * ι B' → π * B = π * B') ∧
      ∀ v, π * ad D.L ℚ v = ad D.L ℚ v * π ∧ ad D.L ℚ (π *ᵥ v) = π * ad D.L ℚ v := by
  obtain ⟨N, inlInr_2, hN⟩ := (addBound_3 D U _ t.1).1
  have h0 : ∀ j, ∃ u ∈ U, ∀ x ∈ U, (Pi.single j 1 - u) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0 := fun j => by
    obtain ⟨b, m, k⟩ := hN (Pi.single j 1)
    refine ⟨_, U.smul_mem (N : ℚ)⁻¹ m, fun x i => ?_⟩
    rw [← smul_zero (N : ℚ)⁻¹, ← k x i, ← smul_dotProduct, smul_sub, inv_smul_smul₀ (Nat.cast_ne_zero.2 inlInr_2.ne'),
      show zeroLocusGt (Pi.single j 1) = Pi.single j 1 from funext fun k => by by_cases e : k = j <;> simp [zeroLocusGt, e]]
  choose u u1 primrecGtUnpair using h0
  obtain ⟨π, hπ⟩ : ∃ π : FlipCondition D.n ℚ, ∀ j, π *ᵥ Pi.single j 1 = u j := ⟨(of u)ᵀ, fun j => mulVec_single_one _ j⟩
  have p1 : ∀ v, π *ᵥ v ∈ U := fun v => by
    rw [pi_eq_sum_univ' v, mulVec_sum]
    exact sum_mem fun j _ => by rw [mulVec_smul, hπ]; exact U.smul_mem _ (u1 j)
  have p2 : e.map ofReal * ι π = e.map ofReal := aEqB_97 fun j => by
    have := aevalIffSumAlgEquiv epsilonMulVecMulVec h (w := isAdicCompleteIdeal (Pi.single j 1 - u j)) (valueEqZero_288 fun y hy => submoduleIff (W := LinearMap.ker
      (dotProductBilin ℝ ℝ (isAdicCompleteIdeal (Pi.single j 1 - u j)) ∘ₗ (isKillingDistinct D.L ℝ).mulVecLin)) |>.2 (fun x m => by
        simpa [isAdicCompleteIdeal, dotProduct, mulVec, isKillingDistinct] using congrArg (Rat.cast : ℚ → ℝ) (primrecGtUnpair j x m)) (s.ge hy).2)
    rw [show isAdicCompleteIdeal (Pi.single j 1 - u j) = isAdicCompleteIdeal _ - isAdicCompleteIdeal _ from funext fun _ => Rat.cast_sub _ _, mulVec_sub, sub_eq_zero] at this
    rw [← mulVec_mulVec, comapIdentityIdentity_53, hπ, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal, this]
  have p3Impl : ∀ v v', e.map ofReal *ᵥ comapIdentity (isAdicCompleteIdeal v) = e.map ofReal *ᵥ comapIdentity (isAdicCompleteIdeal v') → π *ᵥ v = π *ᵥ v' := fun v v' k => by
    obtain ⟨e', a, -, -, b⟩ := epImpl D
    refine sub_eq_zero.1 ((b U t s).1 _ (sub_mem (p1 v) (p1 v')) ?_)
    rw [← p2, ← mulVec_mulVec, ← mulVec_mulVec, comapIdentityIdentity_53, comapIdentityIdentity_53, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal] at k
    rw [← eIdentity_12 epsilonMulVecMulVec h a, show isAdicCompleteIdeal (π *ᵥ v - π *ᵥ v') = isAdicCompleteIdeal _ - isAdicCompleteIdeal _ from funext fun _ => Rat.cast_sub _ _, mulVec_sub,
      sub_eq_zero]
    exact funext fun i => ofReal_injective (congrFun k i)
  have primrecGtPair : ∀ B B', e.map ofReal * ι B = e.map ofReal * ι B' → π * B = π * B' := fun B B' k =>
    mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact p3Impl _ _ (by rw [← comapIdentityIdentity_53, ← comapIdentityIdentity_53, mulVec_mulVec, mulVec_mulVec, k]))
  have primrecGt : isKillingDistinct D.L ℚ * π = πᵀ * isKillingDistinct D.L ℚ * π := Matrix.ext fun i j => by
    have := primrecGtUnpair i _ (u1 j)
    rw [sub_dotProduct, sub_eq_zero, ← hπ, ← hπ, ← vecMul_transpose π (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
      mulVec_mulVec, ← mul_assoc] at this
    simp only [single_one_dotProduct, mulVec_single_one] at this
    exact this
  have mulVecAddMulVecSmul : πᵀ * isKillingDistinct D.L ℚ = isKillingDistinct D.L ℚ * π := by
    have := congrArg transpose primrecGt
    rwa [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, matrixCastEq, ← mul_assoc, ← primrecGt] at this
  have baseInProof : ∀ v, π * ad D.L ℚ v = ad D.L ℚ v * π := fun v => by
    have a := primrecGtPair (ad D.L ℚ v * π) (ad D.L ℚ v) (by
      rw [map_mul, comapIdentityIdentity_62, ← mul_assoc, ((epsilonMulVecMulVec D e h).2.1 _).1, ← ((epsilonMulVecMulVec D e h).2.1 _).2, mul_assoc, p2])
    have b := congrArg (·ᵀ * isKillingDistinct D.L ℚ) a
    simp only [transpose_mul, mul_assoc, mulVecAddMulVecSmul] at b
    simp only [← mul_assoc _ (isKillingDistinct D.L ℚ), mulIdentity_13, neg_mul, mul_neg, neg_inj, mul_assoc (isKillingDistinct D.L ℚ), mulVecAddMulVecSmul, a] at b
    exact ((isUnit_iff_isUnit_det _).2 (detNeZero D.mem).isUnit).mul_left_cancel b
  exact ⟨π, p1, p2, fun v k => (p3Impl v 0 (by
    rw [← comapIdentityEqOfReal, ← comapIdentityEqOfReal, k, show isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero])).trans
    (mulVec_zero _), primrecGtPair, fun v => ⟨baseInProof v, mulVec_injective (funext fun z => by
      rw [mulVecDotProductEq, mulVec_mulVec, ← baseInProof, ← mulVec_mulVec, ← mulVec_mulVec, mulVecDotProductEq z, mulVec_neg, neg_neg])⟩⟩

theorem specIdentity_2 (addBound_3 : F.LieSubmoduleCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (valuationLePow : AnalyticOnNhdMetricCondition) (finrankEqSubmodule : NumberFieldSubfieldCondition) (epImpl : IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : OfRealCondition) (ch : AnalyticAtIsLinearMapCondition) (matrixIdentityEqToP : LamBijectiveCondition) : SubsemiringDepMatrixCondition_4 := by
  intro D e c Γ h σ1 hc singleMembership hΓ
  obtain ⟨U, t, s, sp⟩ := valuationLePow D 3 three_pos dvd_rfl
  obtain ⟨π, p1, p2, p3Impl, primrecGtPair, primrecGt⟩ := continuousLinearMapProj addBound_3 epImpl epsilonMulVecMulVec h t s
  obtain ⟨K⟩ := ch D
  have tr := ((matrixIdentityEqToP D K c).2.2.2.2.2.2.2.2.1 σ1).1
  obtain ⟨e1, e2, -⟩ := epsilonMulVecMulVec D e h
  have e3Impl : ∀ γ ∈ D.subMembership 3, ι (algebraMapIffMul γ) = adjoinEqA D γ ∧ e.map ofReal * adjoinEqA D γ = adjoinEqA D γ * e.map ofReal := fun γ m => by
    obtain ⟨e', a, -, b, -⟩ := epImpl D
    have := congrArg (·.map ofRealHom) (b _ ((cn D).2.2.1 γ (((canonicalHeights D 3).1 γ).1 m).1))
    simp only [Matrix.map_mul, ← eIdentity_12 epsilonMulVecMulVec h a] at this
    refine ⟨Matrix.ext fun _ _ => Rat.cast_intCast _, ?_⟩
    rw [show adjoinEqA D γ = (γ.1.map (Int.cast : ℤ → ℝ)).map ofRealHom from Matrix.ext fun _ _ => (ofReal_intCast _).symm]
    exact this.symm
  replace e1 : e.map ofReal * e.map ofReal = e.map ofReal :=
    (Matrix.map_mul (f := ofRealHom)).symm.trans (congrArg (·.map ofReal) e1)
  have eyImpl : e.map ofReal *ᵥ comapIdentity c.y = comapIdentity c.y := by rw [← comapIdentityEqOfReal, h.1 _ c.ok.1]
  have e0 : ∀ v, e.map ofReal *ᵥ comapIdentity v = 0 → e *ᵥ v = 0 := fun v k =>
    funext fun i => ofReal_injective (congrFun ((comapIdentityEqOfReal e v).trans k) i)
  have em : ∀ a, (e * matrixInProof_4 a).map ofReal = e.map ofReal * ι a := fun a =>
    (Matrix.map_mul (f := ofRealHom)).trans (congrArg _ (aevalAevalIdentity_12 a))
  simp only [em]
  generalize e.map ofReal = E at *
  have e4 := fun x => (e2 x).1.trans (e2 x).2.symm
  obtain ⟨g, u⟩ := ((isUnit_iff_isUnit_det _).2 c.ok.2.2.1.1).exists_right_inv
  have u' := mul_eq_one_comm.1 u
  have hg := MvPolynomialIsHomogeneousCondition.fderivIdentity c.ok.2.2.1.2 u
  have inlInProof_2 : g * E = E * g := by rw [← mul_one (g * E), ← u, ← mul_assoc, mul_assoc g, ← hc, ← mul_assoc, u', one_mul]
  have am : ∀ q : ℚ, ι (algebraMap ℚ (FlipCondition D.n ℚ) q) = q • 1 := fun q => by
    rw [Algebra.algebraMap_eq_smul_one, map_rat_smul, map_one]
  let 𝒜 : Subalgebra ℚ (FlipCondition D.n ℚ) :=
    { carrier := {A | E * ι A = ι A * E ∧ ∃ B : FlipCondition D.n ℚ, E * ι A * c.h = E * c.h * ι B}
      mul_mem' := fun ⟨a, B, b⟩ ⟨a', B', b'⟩ => ⟨by rw [map_mul, ← mul_assoc, a, mul_assoc, a', mul_assoc], B * B', by
        rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← b, a, mul_assoc _ E, mul_assoc, b', ← mul_assoc, ← mul_assoc]⟩
      add_mem' := fun ⟨a, B, b⟩ ⟨a', B', b'⟩ => ⟨by rw [map_add, mul_add, add_mul, a, a'], B + B', by
        rw [map_add, map_add, mul_add, add_mul, mul_add, b, b']⟩
      algebraMap_mem' := fun q => ⟨by simp only [am, mul_smul_comm, smul_mul_assoc, mul_one, one_mul], algebraMap _ _ q, by
        simp only [am, mul_smul_comm, smul_mul_assoc, mul_one]⟩ }
  have a1 : ∀ γ ∈ D.subMembership 3, algebraMapIffMul γ ∈ 𝒜 := fun γ m => by
    obtain ⟨d, d0, -, k⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero singleMembership m
    obtain ⟨β, b, q⟩ := hΓ _ k
    refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_) (finrankEqSubmodule _ γ d d0 (((canonicalHeights D 3).1 γ).1 m).2)
    rw [show algebraMapIffMul γ ^ d = algebraMapIffMul (γ ^ d) from (map_pow (Int.castRingHom ℚ).mapMatrix γ.1 d).symm.trans
      (congrArg _ (Units.val_pow_eq_pow_val γ d).symm)]
    exact ⟨(e3Impl _ k.2).1.symm ▸ (e3Impl _ k.2).2, algebraMapIffMul β, by rw [(e3Impl _ k.2).1, (e3Impl _ b).1, q]⟩
  have a2 : ∀ x, ∃ x', E *ᵥ comapIdentity (isAdicCompleteIdeal x') = (E * g) *ᵥ comapIdentity (isAdicCompleteIdeal x) := fun x => by
    obtain ⟨-, B, b⟩ := Submodule.span_le (p := 𝒜.toSubmodule) |>.2 (by
      rintro _ ⟨γ, m, rfl⟩
      exact 𝒜.sub_mem (a1 γ m) 𝒜.one_mem) (sp _ (p1 x))
    have b1Impl : E * ι B = E * ad D.L ℂ (g *ᵥ comapIdentity (isAdicCompleteIdeal x)) := by
      rw [(primrecGt x).2, map_mul, ← mul_assoc, p2, comapIdentityIdentity_62, ← hc] at b
      rw [hg.singleIdentity_3 u', ← mul_assoc, ← mul_assoc, ← inlInProof_2, mul_assoc g, mul_assoc g, b, ← mul_assoc, ← mul_assoc, u', one_mul]
    rw [← mulVec_mulVec]
    generalize g *ᵥ comapIdentity (isAdicCompleteIdeal x) = z at b1Impl
    obtain ⟨x', k⟩ := existsIsUnitTraceLinearMap D.mem (δ := π * B) fun v => by
      rw [← mulVec_mulVec, (primrecGt _).2, ← mul_assoc, ← (primrecGt v).1, mul_assoc, mul_assoc, ← mul_sub]
      refine primrecGtPair _ _ ?_
      rw [map_sub, map_mul, map_mul, comapIdentityIdentity_62, comapIdentityIdentity_62, (e2 _).1, ← comapIdentityIdentity_53, mulVec_mulVec, b1Impl, ← mulVec_mulVec, ← (e2 _).1, mulIdentity_3,
        mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, b1Impl, e4 (comapIdentity (isAdicCompleteIdeal v)), mul_assoc _ E, mul_assoc _ E, b1Impl]
    exact ⟨x', injectiveLieAlgebra D.mem (by rw [← (e2 _).1, ← (e2 _).1, ← comapIdentityIdentity_62, ← k, map_mul, ← mul_assoc, p2, b1Impl])⟩
  obtain ⟨b, b1Impl, b2Impl, b3Impl⟩ : ∃ b : FlipCondition D.n ℚ, E * ι b = E * g ∧ (1 - π) * b = 1 - π ∧ b * (1 - π) = 1 - π := by
    choose f hf using a2
    have k : E * ι (of fun j => f (Pi.single j 1))ᵀ = E * g := aEqB_97 fun j => by
      rw [← hf, ← mulVec_mulVec, comapIdentityIdentity_53, mulVec_single_one]
      rfl
    generalize (of fun j => f (Pi.single j 1))ᵀ = b at k
    have i := primrecGtPair π 1 (by rw [p2, map_one, mul_one])
    have j := primrecGtPair (b * π) b (by rw [map_mul, ← mul_assoc, k, ← inlInProof_2, mul_assoc, p2])
    refine ⟨π * b + (1 - π), by rw [map_add, map_mul, map_sub, mul_add, mul_sub, ← mul_assoc, p2, k, map_one, mul_one,
      sub_self, add_zero], ?_, ?_⟩
    · linear_combination (norm := noncomm_ring) i - i * b
    · linear_combination (norm := noncomm_ring) i - j
  have b4Impl : MvPolynomialIsHomogeneousCondition D.L b := fun v => by
    have i := primrecGtPair (b * ad D.L ℚ v) (ad D.L ℚ (b *ᵥ v) * b) (by
      rw [map_mul, map_mul, comapIdentityIdentity_62, comapIdentityIdentity_62, ← mul_assoc, ← mul_assoc, b1Impl, mul_assoc, hg, (e2 _).1, ← comapIdentityIdentity_53, mulVec_mulVec, b1Impl,
        ← mulVec_mulVec, ← (e2 _).2, mul_assoc, b1Impl, ← mul_assoc, e4, mul_assoc])
    have j := congrArg (fun M => ad D.L ℚ (M *ᵥ v)) b2Impl
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, subIdentity, (primrecGt _).2] at j
    linear_combination (norm := noncomm_ring) i + b2Impl * ad D.L ℚ v - j - ad D.L ℚ (b *ᵥ v) * b2Impl + (primrecGt (b *ᵥ v)).1 * b -
      (primrecGt (b *ᵥ v)).1
  obtain ⟨a, v⟩ := (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero b.mulVecLin).2 fun v (k : b *ᵥ v = 0) => by
    have i := congrArg (· *ᵥ v) b2Impl
    simp only [← mulVec_mulVec, k, mulVec_zero, sub_mulVec, one_mulVec] at i
    rwa [p3Impl v (e0 _ (by
      rw [← one_mul E, ← u, mul_assoc, inlInProof_2, ← b1Impl, ← mulVec_mulVec, ← mulVec_mulVec, comapIdentityIdentity_53, k,
        show comapIdentity (isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition D.n ℚ)) = 0 from funext fun _ => by simp [comapIdentity, isAdicCompleteIdeal], mulVec_zero, mulVec_zero])), sub_zero,
      eq_comm] at i)).exists_right_inv
  have v' := mul_eq_one_comm.1 v
  have c1 : E * ι a = E * c.h := by
    rw [← hc, ← mul_one (c.h * E), ← map_one ι, ← v, map_mul, mul_assoc, ← mul_assoc E, b1Impl, ← inlInProof_2, ← mul_assoc, ← mul_assoc, u,
      one_mul]
  have c2 : MvPolynomialIsHomogeneousCondition D.L (matrixInProof_4 a) := fun x => by
    rw [pi_eq_sum_univ' x, mulVec_sum, sumIdentity_2, sumIdentity_2, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Pi.single j (1 : ℝ) = isAdicCompleteIdeal (Pi.single j 1) from funext fun k => by by_cases e : k = j <;> simp [isAdicCompleteIdeal, e],
      mulVec_smul, matrixMapSmulEq, matrixMapSmulEq, matrixIdentity_8, matrixIdentity_12, matrixIdentity_12, mul_smul_comm, smul_mul_assoc, ← mulIdentity_4, ← mulIdentity_4, b4Impl.fderivIdentity v]
  have c3Impl : c.y' = matrixInProof_4 a *ᵥ c.y := AutomorphicForms.Y.yIdentity_3 (by
    have i : ι a *ᵥ comapIdentity c.y = c.h *ᵥ comapIdentity c.y := injectiveLieAlgebra D.mem (by
      have j : MvPolynomialIsHomogeneousCondition D.L (ι a) := aevalAevalIdentity_12 a ▸ AutomorphicForms.G.ofRealHomInProof c2
      conv_rhs => rw [← eyImpl, mulVec_mulVec, hc, ← c1, ← mulVec_mulVec, ← (e2 _).2]
      rw [j.singleIdentity_3 (g' := ι b) (by rw [← map_mul, v', map_one]), ← eyImpl, ← (e2 _).2]
      simp only [mul_assoc, b1Impl]
      rw [inlInProof_2, ← mul_assoc E, e1])
    rw [N.ComapIdentitySubmoduleCondition, aevalAevalIdentity_12, i]
    exact tr)
  refine ⟨a, ⟨⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ v')).trans (Fintype.card_fin _), rfl, b4Impl.fderivIdentity v, fun x m => ?_⟩,
    fun x k => ?_⟩, c1, c3Impl.symm⟩
  · exact (connectedComponentIn_eq c.ok.2.1).ge ((isPreconnected_connectedComponentIn.image (matrixInProof_4 a *ᵥ ·)
      (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := pts D.L)
      ⟨_, c.ok.1, c3Impl.symm⟩ (Set.image_subset_iff.2 fun z m => c2.pts (g' := matrixInProof_4 b) (by rw [← mulIdentity_4, v', matrixEqOne])
        (yMemPts m)) ⟨x, m, rfl⟩)
  · have i := congrArg (fun M => a *ᵥ M *ᵥ x) b3Impl
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, p3Impl x (aevalIffSumAlgEquiv epsilonMulVecMulVec h k), sub_zero] at i
    rw [← i, mulVec_mulVec, v', one_mulVec]
end PureShimura.GaloisActionOnPoints.ExistsPowMemOfRelIndexNeZeroNeOrEqTheory
