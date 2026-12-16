import P.PureShimuraVarieties.GaloisActionOnPoints.MemOfMemNhdsWithinMulNonsingInvCancelLeft
import P.PureShimuraVarieties.GaloisActionOnPoints.AnalyticOnNhdMetricCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.EventuallyMemNhdsWithinIffEqOrNeTheory
open Matrix Complex Filter Topology PureShimura.L EqLocusMemConsSelfTheory
variable {D : Dt} {e : FlipCondition D.n ℝ}

theorem ofRealIdentity_6 (epImpl : OfRealCondition) (h : SubmoduleSpanCondition_4 D e) : subalgebraMatrix e := ⟨(epImpl D e h).1, fun v => Matrix.map_injective ofReal_injective (by
    have := ((epImpl D e h).2.1 (comapIdentity v)).1
    rw [← comapIdentityEqOfReal, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom] at this
    exact (Matrix.map_mul (f := ofRealHom)).trans this), ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.mulIdentity_832 epImpl h⟩
theorem isGaloisLeFinrank (dimInProof_2 : F.LieValuationPrimesCondition) (D : Dt) : ∃ V, D.valuationPrimes V D.y₀ ∧ D.submoduleSubmodule V D.y₀ = D.X := by
  obtain ⟨V, -, t, s⟩ := (dimInProof_2 D ⊤ D.y₀).1 ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩
  exact ⟨V, t, s.trans (Set.ext fun _ => ⟨And.left, fun m => ⟨m, yMemSubmodule⟩⟩)⟩
theorem coeffIffRange (el : IsAlgebraicSubDepCondition) (h : SubmoduleSpanCondition_4 D e) {V} (t : D.valuationPrimes V D.y₀) (s : D.submoduleSubmodule V D.y₀ = D.X) (x) : e *ᵥ x ∈ submoduleInProof_2 V :=
  Submodule.span_le.2 (fun y hy => submoduleIff_2.2 ((el D).2.2.2.2 V t s y hy).1 (subDep_2 hy).2.2) (h.2 x).1
theorem countableLeIntermediateField (h : SubmoduleSpanCondition_4 D e) : Algebra.adjoin ℝ (Set.range fun x => ad D.L ℝ (e *ᵥ x)) = Algebra.adjoin ℝ (ad D.L ℝ '' D.X) :=
  le_antisymm (Algebra.adjoin_le (by
    rintro _ ⟨x, rfl⟩
    exact Submodule.span_le (p := (Subalgebra.toSubmodule (Algebra.adjoin ℝ (ad D.L ℝ '' D.X))).comap (matrixInProof_14 D.L ℝ)) |>.2
      (fun y hy => Algebra.subset_adjoin (R := ℝ) ⟨y, hy, rfl⟩) (h.2 x).1))
    (Algebra.adjoin_mono (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, congrArg _ (h.1 y hy)⟩))
theorem mvPolynomialIdentity_8 (epImpl : IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : OfRealCondition) (el : IsAlgebraicSubDepCondition) (h : SubmoduleSpanCondition_4 D e) (K : Type) [CommRing K] [Algebra ℝ K] [Algebra ℚ K] {g} (a : SubsemiringDepSubringCondition D g) :
    mvPolynomialInProof_5 K g * e.map (algebraMap ℝ K) = e.map (algebraMap ℝ K) * mvPolynomialInProof_5 K g := by
  obtain ⟨e', i, -, b, -⟩ := epImpl D
  have := congrArg (algebraMap ℝ K).mapMatrix (b _ ((el D).2.1 g a).2.1)
  rwa [map_mul, map_mul, ← ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.eIdentity_12 epsilonMulVecMulVec h i, show matrixInProof_4 g = mvPolynomialInProof_5 ℝ g from rfl, algebraMapEqMvPolynomial_3] at this

theorem matrixEqMvPolynomial_4 (epImpl : IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : OfRealCondition) (el : IsAlgebraicSubDepCondition) (fx : CharZeroIsAlgClosedCondition) (mapDomainEqDegree : InjectiveSubringMonomialCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (he : SubmoduleSpanCondition_4 D e) {K : Type} [CommRing K] [Algebra ℝ K]
    [Algebra ℚ K] {c U} (cm : D.FiniteDimensionalStarCondition c) (hU : U ∈ 𝓝[D.X] c) {p} (hp : p = e.map (algebraMap ℝ K)) (η : MatrixMvPolynomialCondition D.n ℝ → FlipCondition D.n K)
    (h1 : ∀ q ∈ U, N.IsUnitCondition D (η q) ∧ η q * p = p * η q) (h2 : ∀ g, SubsemiringDepSubringCondition D g → ∀ q ∈ U, matrixInProof_4 g *ᵥ q ∈ U → matrixInProof_4 g *ᵥ c ∈ U →
      η (matrixInProof_4 g *ᵥ q) * mvPolynomialInProof_5 K g * (η q)⁻¹ * p = η (matrixInProof_4 g *ᵥ c) * mvPolynomialInProof_5 K g * (η c)⁻¹ * p) :
    ∃ u, N.IsUnitCondition D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧
      ∀ g, SubsemiringDepSubringCondition D g → U ∈ 𝓝[D.X] (matrixInProof_4 g *ᵥ c) → η (matrixInProof_4 g *ᵥ c) * mvPolynomialInProof_5 K g * (η c)⁻¹ * u * p = u * mvPolynomialInProof_5 K g * p := by
  obtain ⟨V, t, s⟩ := isGaloisLeFinrank dimInProof_2 D
  have cUImpl : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  have matrixInProof_11 := ofRealIdentity_6 epsilonMulVecMulVec he
  have toXInProof : subalgebraMatrix p := hp ▸ matrixInProof_11.map (algebraMap ℝ K)
  have G : ∀ g, SubsemiringDepSubringCondition D g → mvPolynomialInProof_5 K g * p = p * mvPolynomialInProof_5 K g := fun g a => hp ▸ mvPolynomialIdentity_8 epImpl epsilonMulVecMulVec el he K a
  have C : ∀ g, SubsemiringDepSubringCondition D g → ∀ q ∈ U, ∀ q' ∈ U, η q' * mvPolynomialInProof_5 K g * (η q)⁻¹ * p = p * (η q' * mvPolynomialInProof_5 K g * (η q)⁻¹) := fun g a q m q' m' => by
    rw [mul_assoc, mulIdentity_296 (h1 q m).1 (h1 q m).2, ← mul_assoc, mul_assoc (η q'), G g a, ← mul_assoc, (h1 q' m').2]
    simp only [mul_assoc]
  refine isPrimitiveRootIdentity el mapDomainEqDegree fx t s matrixInProof_11 (coeffIffRange el he t s) cm hU hp G {1} (fun b hb k => ?_) (fun g => η (matrixInProof_4 g *ᵥ c) * mvPolynomialInProof_5 K g * (η c)⁻¹) fun g a m =>
    ⟨endMulApply (endMulApply (h1 _ m).1 (mapMatrixInProof_5 (algebraMap ℚ K) (isUnitNeZero el a))) (isUnitNonsingInvDetIsUnit (h1 c cUImpl).1), C g a c cUImpl _ m, fun g' a' m' m'' => ?_,
      fun q hq f => ?_⟩
  · obtain ⟨e', i, -, -, n⟩ := epImpl D
    rw [← ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.eIdentity_12 epsilonMulVecMulVec he i, ← countableLeIntermediateField he] at n
    refine (n V t s).2 b hb fun b' hb' => ?_
    have := k 1 rfl b' hb'
    rwa [one_mul, matrixInProof_11.mvPolynomialNeAeval (Algebra.adjoin_mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩) hb'), mul_assoc, trace_mul_comm] at this
  · rw [mulIdentity_4, ← mulVec_mulVec] at m'' ⊢
    rw [mul_assoc _ _ p, mul_assoc (_ * _ * _) _ p, C g' a' c cUImpl _ m', ← mul_assoc _ p, ← h2 g a _ m' m'' m, mul_assoc _ p,
      ← C g' a' c cUImpl _ m', map_mul]
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ (h1 _ m').1.1]
  · have k := h2 g a q hq (f.symm ▸ hq) m
    rw [f] at k
    refine ⟨fun ε i => ?_, fun x _ => ⟨_, submoduleResidueField.conj toXInProof (h1 q hq).1 (h1 q hq).2 (by rw [mul_assoc, G g a]) (by
      rw [mul_assoc _ _ p, C g a c cUImpl _ m]) ?_ (submoduleResidueField.self toXInProof (G g a).symm)⟩⟩
    · rw [i, Matrix.map_one _ (map_zero _) (map_one _), one_mul, one_mul, ← k, C g a q hq q hq, ← mul_assoc, ← mul_assoc,
        ← (h1 q hq).2, trace_mul_comm, mul_assoc (η q), nonsing_inv_mul_cancel_left _ _ (h1 q hq).1.1, hp, ← algebraMapEqMvPolynomial_3 (F := ℝ),
        AddMonoidHom.map_trace (algebraMap ℝ K)]
      exact congrArg trace (map_mul (algebraMap ℝ K).mapMatrix _ _).symm
    · rw [← C g a c cUImpl _ m, ← k, C g a q hq q hq, mul_assoc, nonsing_inv_mul_cancel_right _ _ (h1 q hq).1.1, ← mul_assoc,
        ← (h1 q hq).2, mul_assoc]

variable {ι : Type} (𝓕 : Filter ι)
def submonoidEnd_2 : Subalgebra ℝ (ι → ℂ) where
  carrier := {f | ∃ a, Tendsto f 𝓕 (𝓝 a)}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩
  algebraMap_mem' := fun r => ⟨r, tendsto_const_nhds⟩
def idealInProof_8 : Ideal (submonoidEnd_2 𝓕) where
  carrier := {f | ∀ᶠ i in 𝓕, f.1 i = 0}
  add_mem' := fun a b => (a.and b).mono fun i k => (congrArg₂ (· + ·) k.1 k.2).trans (add_zero 0)
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' := fun c _ a => a.mono fun i k => (congrArg (c.1 i * ·) k).trans (mul_zero _)
def submonoidEnd_19 (i : ι) : submonoidEnd_2 𝓕 →+* ℂ := (Pi.evalRingHom _ i).comp (submonoidEnd_2 𝓕).val.toRingHom
abbrev mk := Ideal.Quotient.mk (idealInProof_8 𝓕)
variable {𝓕} {n : ℕ}
theorem comapAlgebraMap_2 (A B : FlipCondition n (submonoidEnd_2 𝓕)) : (mk 𝓕).mapMatrix A = (mk 𝓕).mapMatrix B ↔
    ∀ᶠ i in 𝓕, (submonoidEnd_19 𝓕 i).mapMatrix A = (submonoidEnd_19 𝓕 i).mapMatrix B := by
  simp only [← Matrix.ext_iff, eventually_all]
  exact forall₂_congr fun a b => Ideal.Quotient.eq.trans (eventually_congr (.of_forall fun i => sub_eq_zero))
theorem lift {M : ι → FlipCondition n ℂ} {a} (h : Tendsto M 𝓕 (𝓝 a)) : ∃ A : FlipCondition n (submonoidEnd_2 𝓕), ∀ i, (submonoidEnd_19 𝓕 i).mapMatrix A = M i :=
  ⟨of fun j k => ⟨(M · j k), _, tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h j) k⟩, fun _ => rfl⟩
theorem mvPolynomialIffHyperfilter (A : FlipCondition n (submonoidEnd_2 𝓕)) : ∃ a, Tendsto (fun i => (submonoidEnd_19 𝓕 i).mapMatrix A) 𝓕 (𝓝 a) :=
  ⟨of fun j k => (A j k).2.choose, tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => (A j k).2.choose_spec⟩
theorem surjectiveMulVec (a : FlipCondition n (submonoidEnd_2 𝓕 ⧸ idealInProof_8 𝓕)) : ∃ A, (mk 𝓕).mapMatrix A = a :=
  ⟨a.map (Function.surjInv Ideal.Quotient.mk_surjective), Matrix.ext fun _ _ => Function.surjInv_eq _ _⟩
theorem mapMatrixIff {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : FlipCondition D.n R) : MvPolynomialIsHomogeneousCondition D.L (f.mapMatrix A) ↔ ∀ j,
    f.mapMatrix (A * ad D.L R (Pi.single j 1)) = f.mapMatrix (ad D.L R (A *ᵥ Pi.single j 1) * A) := by
  simp only [map_mul, algebraMapIdentity_2, ← mapMatrixIdentity, singleIdentity_18]
  refine ⟨fun h j => h _, fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, sumIdentity_2, matrixMapSmulEq, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h]
theorem aevalIff_30 (A : FlipCondition D.n (submonoidEnd_2 𝓕)) : MvPolynomialIsHomogeneousCondition D.L ((mk 𝓕).mapMatrix A) ↔ ∀ᶠ i in 𝓕, MvPolynomialIsHomogeneousCondition D.L ((submonoidEnd_19 𝓕 i).mapMatrix A) := by
  simp only [mapMatrixIff, comapAlgebraMap_2, eventually_all]
theorem mapMatrixEqMvPolynomial {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S) (g : FlipCondition n ℚ) :
    f.mapMatrix (mvPolynomialInProof_5 R g) = mvPolynomialInProof_5 S g := Matrix.ext fun _ _ =>
  DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) _
theorem tendstoGt_10 {M : ι → FlipCondition n ℂ} (h : Tendsto M 𝓕 (𝓝 1)) : Tendsto (fun i => (M i)⁻¹) 𝓕 (𝓝 1) := by
  have := (continuousAt_matrix_inv (1 : FlipCondition n ℂ) (by rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℂˣ))).tendsto.comp h
  rwa [inv_one] at this

theorem arg (epImpl : IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : OfRealCondition) (el : IsAlgebraicSubDepCondition) (fx : CharZeroIsAlgClosedCondition) (mapDomainEqDegree : InjectiveSubringMonomialCondition) (dimInProof_2 : F.LieValuationPrimesCondition) : FilterTendstoCondition := by
  intro D e ι 𝓕 h c he cm U hU UX h1 h2
  rcases eq_or_neBot 𝓕 with rfl | nb
  · exact ⟨fun _ => 1, tendsto_bot, eventually_bot, fun _ _ _ => eventually_bot⟩
  have cUImpl : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  choose! H hH using fun q m => lift (h1 q m).1
  choose! H' hHImpl using fun q m => lift (tendstoGt_10 (h1 q m).1)
  obtain ⟨E, e1, e2⟩ : ∃ E : FlipCondition D.n (submonoidEnd_2 𝓕), (∀ i, (submonoidEnd_19 𝓕 i).mapMatrix E = e.map ofReal) ∧
    (mk 𝓕).mapMatrix E = e.map (algebraMap ℝ _) := ⟨e.map (algebraMap ℝ _), fun _ => rfl, rfl⟩
  have q1Impl : ∀ g, mvPolynomialInProof_5 ℂ g = idealEqFinrank D g := fun g => Matrix.ext fun _ _ => (ofReal_ratCast _).symm
  have i1Impl : ∀ q ∈ U, (mk 𝓕).mapMatrix (H q) * (mk 𝓕).mapMatrix (H' q) = 1 := fun q m => by
    rw [← map_mul, ← map_one (mk 𝓕).mapMatrix, comapAlgebraMap_2]
    exact (h1 q m).2.mono fun i k => by rw [map_mul, map_one, hH q m, hHImpl q m, mul_nonsing_inv _ k.1.1]
  obtain ⟨u, u1, primrecGtUnpair, wittVector, u4⟩ := matrixEqMvPolynomial_4 epImpl epsilonMulVecMulVec el fx mapDomainEqDegree dimInProof_2 he cm hU e2 (fun q => (mk 𝓕).mapMatrix (H q))
    (fun q m => ⟨⟨isUnit_det_of_right_inverse (i1Impl q m), (aevalIff_30 _).2 ((h1 q m).2.mono fun i k => (hH q m i).symm ▸ k.1.2)⟩, by
      rw [← map_mul, ← map_mul, comapAlgebraMap_2]
      exact (h1 q m).2.mono fun i k => by rw [map_mul, map_mul, hH q m, e1, k.2]⟩) fun g a q m m' m'' => by
      rw [inv_eq_right_inv (i1Impl q m), inv_eq_right_inv (i1Impl c cUImpl), ← mapMatrixEqMvPolynomial (mk 𝓕)]
      simp only [← map_mul, comapAlgebraMap_2]
      exact (h2 g a q m m' m'').mono fun i k => by simp only [map_mul, hH _ m', hH _ m'', hHImpl q m, hHImpl c cUImpl, e1, mapMatrixEqMvPolynomial, q1Impl, k]
  obtain ⟨v, hvImpl⟩ := surjectiveMulVec u⁻¹
  obtain ⟨u, rfl⟩ := surjectiveMulVec u
  obtain ⟨a, ha⟩ := mvPolynomialIffHyperfilter u
  obtain ⟨b, hb⟩ := mvPolynomialIffHyperfilter v
  have v0 := mul_nonsing_inv _ u1.1
  rw [← hvImpl, ← map_mul, ← map_one (mk 𝓕).mapMatrix, comapAlgebraMap_2] at v0
  rw [← map_mul, ← map_mul, comapAlgebraMap_2] at primrecGtUnpair
  rw [← map_one (mk 𝓕).mapMatrix, ← map_sub, ← map_mul, comapAlgebraMap_2] at wittVector
  have v1 := (aevalIff_30 _).1 u1.2
  simp only [map_mul, map_sub, map_one, e1] at v0 primrecGtUnpair wittVector
  have gLePow : ∀ g, SubsemiringDepSubringCondition D g → U ∈ 𝓝[D.X] (matrixInProof_4 g *ᵥ c) → ∀ᶠ i in 𝓕, h (matrixInProof_4 g *ᵥ c) i * idealEqFinrank D g * (h c i)⁻¹ * (submonoidEnd_19 𝓕 i).mapMatrix u *
      e.map ofReal = (submonoidEnd_19 𝓕 i).mapMatrix u * idealEqFinrank D g * e.map ofReal := fun g k m => by
    have := u4 g k m
    rw [inv_eq_right_inv (i1Impl c cUImpl), ← mapMatrixEqMvPolynomial (mk 𝓕)] at this
    simp only [← map_mul, comapAlgebraMap_2] at this
    simpa only [map_mul, hH _ (mem_of_mem_nhdsWithin (((el D).2.1 g k).2.1.2 c cm.1) m), hHImpl c cUImpl, e1, mapMatrixEqMvPolynomial, q1Impl] using this
  refine ⟨_, ?_, (v0.and (v1.and primrecGtUnpair)).mono fun i k => ⟨⟨isUnit_det_of_right_inverse k.1, k.2.1⟩, k.2.2⟩, gLePow⟩
  have a2 := tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) (ha.const_mul _) primrecGtUnpair
  have a3 := tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) tendsto_const_nhds wittVector
  obtain ⟨V, t, s⟩ := isGaloisLeFinrank dimInProof_2 D
  have matrixInProof_11 := ofRealIdentity_6 epsilonMulVecMulVec he
  have a4Impl : a * e.map ofReal = e.map ofReal := (mapDomainEqDegree D V ℝ ℂ e t s matrixInProof_11.id (fun x => ⟨matrixInProof_11.l x, matrixInProof_11.r x, coeffIffRange el he t s x⟩) c cm.1 _
    self_mem_nhdsWithin _ (((continuous_id.matrix_mulVec continuous_const).tendsto' 1 c (one_mulVec c)).eventually
      (eventually_nhdsWithin_iff.1 (eventually_mem_nhdsWithin_iff.2 hU)))).1 a
    ⟨isUnit_det_of_right_inverse (tendsto_nhds_unique_of_eventuallyEq (ha.mul hb) tendsto_const_nhds v0), fun x =>
      tendsto_nhds_unique_of_eventuallyEq (ha.mul_const _) (((((matrixInProof_14 D.L ℂ).continuous_of_finiteDimensional.comp
        (continuous_id.matrix_mulVec continuous_const)).tendsto a).comp ha).mul ha) (v1.mono fun i k => k x)⟩
    (fun α ⟨⟨y, _, x, k⟩, o⟩ => by
      have x1 := ((el D).2.1 α k.1).2.1.2 c cm.1
      have := tendsto_nhds_unique_of_eventuallyEq (((((h1 _ (mem_of_mem_nhdsWithin x1 (o x1))).1.mul_const _).mul
        (tendstoGt_10 (h1 c cUImpl).1)).mul ha).mul_const _) ((ha.mul_const _).mul_const _) (gLePow α k.1 (o x1))
      have g : mvPolynomialInProof_5 ℂ α * e.map ofReal = e.map ofReal * mvPolynomialInProof_5 ℂ α := mvPolynomialIdentity_8 epImpl epsilonMulVecMulVec el he ℂ k.1
      show a * (e.map ofReal * mvPolynomialInProof_5 ℂ α) = e.map ofReal * mvPolynomialInProof_5 ℂ α * a
      rw [← g, mul_assoc, ← a2, q1Impl, ← mul_assoc, ← this, one_mul, mul_one, mul_assoc]) a2
  rwa [show a = 1 by rw [mul_sub, mul_one, a4Impl] at a3; exact sub_left_injective a3] at ha

end PureShimura.GaloisActionOnPoints.EventuallyMemNhdsWithinIffEqOrNeTheory
