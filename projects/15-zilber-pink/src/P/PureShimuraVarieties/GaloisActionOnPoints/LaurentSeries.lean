import P.PureShimuraVarieties.GaloisActionOnPoints.MapMatrixMapTrace
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.MapTraceIntCastEqIntCastIffDvdSubTheory
open Matrix Complex Filter Topology PureShimura.L EqLocusMemConsSelfTheory EventuallyMemNhdsWithinIffEqOrNeTheory
variable {D : Dt} {n : Fin D.n → ℕ} (C : ∀ i, Fin (n i) → FlipCondition D.n ℤ) {R S : Type} [CommRing R] [CommRing S]

def laurentSeries (Θ : ∀ i, Fin (n i) → FlipCondition D.n R) : FlipCondition D.n R :=
  of fun k i => ∑ j, ∑ l, (C i j k l : R) * (ad D.L R (Pi.single l 1) * Θ i j).trace
theorem mapMatrixEqLaurentSeries (f : R →+* S) (Θ) : f.mapMatrix (laurentSeries C Θ) = laurentSeries C fun i j => f.mapMatrix (Θ i j) := Matrix.ext fun k i => by
  simp only [laurentSeries, RingHom.mapMatrix_apply, map_apply, of_apply, map_sum, map_mul, map_intCast]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => congrArg _ ((AddMonoidHom.map_trace f _).trans ?_)
  rw [← singleIdentity_18 f, ← algebraMapIdentity_2]
  exact congrArg trace (map_mul f.mapMatrix _ _)
theorem laurentSeriesEqV [Algebra ℚ R] {c : ∀ i, Fin (n i) → ℚ} {N T : ℕ} (inlInr_2 : 0 < N) (hC : ∀ i j, isAlgebraicIff ℚ (C i j) = (N * c i j) • (isKillingDistinct D.L ℚ)⁻¹)
    {Θ : ∀ i, Fin (n i) → FlipCondition D.n R} {v : FlipCondition D.n R} (h : ∀ i, ∑ j, c i j • (N * T) • Θ i j = ad D.L R (v *ᵥ Pi.single i 1)) :
    T • laurentSeries C Θ = v := by
  have k : mvPolynomialInProof_5 R (isKillingDistinct D.L ℚ)⁻¹ * isKillingDistinct D.L R = 1 := by
    rw [show isKillingDistinct D.L R = mvPolynomialInProof_5 R (isKillingDistinct D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ R) _).symm, ← map_mul,
      nonsing_inv_mul _ (detNeZero D.mem).isUnit, map_one]
  rw [← one_mul v, ← k, mul_assoc]
  ext a i
  rw [mul_apply, Matrix.smul_apply, laurentSeries, of_apply, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := traceIdentity (L := D.L) (Pi.single l 1) (v *ᵥ Pi.single i 1)
  rw [single_one_dotProduct, mulVec_mulVec, mulVec_single_one, ← h] at this
  rw [show (isKillingDistinct D.L R * v) l i = _ from this, Finset.mul_sum, trace_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_intCast (algebraMap ℚ R), show ((C i j a l : ℤ) : ℚ) = _ from congrFun₂ (hC i j) a l, mul_smul_comm, mul_smul_comm,
    trace_smul, trace_smul, Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, map_natCast, Algebra.smul_def (c i j), nsmul_eq_mul,
    nsmul_eq_mul, show mvPolynomialInProof_5 R (isKillingDistinct D.L ℚ)⁻¹ a l = algebraMap ℚ R ((isKillingDistinct D.L ℚ)⁻¹ a l) from rfl]
  push_cast; ring
theorem castRingHomIdentity_10 (f : R →+* S) (a : MatrixMvPolynomialCondition D.n ℤ) : f ∘ Int.castRingHom R ∘ a = Int.castRingHom S ∘ a := funext fun _ => map_intCast f _

theorem lieInProof_69 (addBound_3 : F.LieSubmoduleCondition) (valuationLePow : ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.AnalyticOnNhdMetricCondition) (epImpl : IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : OfRealCondition) (el : IsAlgebraicSubDepCondition) (fx : CharZeroIsAlgClosedCondition) (mapDomainEqDegree : InjectiveSubringMonomialCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (lieClosure : F.LieClosureCondition) : lieInProof := by
  intro D e he
  obtain ⟨V, t, s, sp⟩ := valuationLePow D 3 three_pos dvd_rfl
  obtain ⟨π, h, coeffIffRange⟩ := inlGtInr addBound_3 epImpl epsilonMulVecMulVec he t s
  choose n c g hg using fun i => Submodule.mem_span_set'.1 (sp _ (coeffIffRange (Pi.single i 1)))
  choose γ gcdInProof_2 gcdInProof_3 using fun i j => (g i j).2
  obtain ⟨⟨b, b0Impl⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : (Σ i, Fin (n i)) × Fin D.n × Fin D.n => c p.1.1 p.1.2 * (isKillingDistinct D.L ℚ)⁻¹ p.2.1 p.2.2
  choose z hz using hb
  have inlInr_2 : 0 < b.natAbs * b.natAbs := mul_self_pos.2 (Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero b0Impl))
  obtain ⟨C, hC⟩ : ∃ C : ∀ i, Fin (n i) → FlipCondition D.n ℤ, ∀ i j, isAlgebraicIff ℚ (C i j) = ((b.natAbs * b.natAbs : ℕ) * c i j) • (isKillingDistinct D.L ℚ)⁻¹ :=
    ⟨fun i j => of fun k l => b * z (⟨i, j⟩, k, l), fun i j => Matrix.ext fun k l => by
      have : ((z (⟨i, j⟩, k, l) : ℤ) : ℚ) = b • (c i j * (isKillingDistinct D.L ℚ)⁻¹ k l) := hz _
      show ((b * z _ : ℤ) : ℚ) = _ * _
      rw [Int.cast_mul, this, ← Int.cast_natCast, Int.natAbs_mul_self, zsmul_eq_mul]; push_cast; ring⟩
  generalize b.natAbs * b.natAbs = N₀ at inlInr_2 hC
  refine ⟨N₀, inlInr_2, fun M ν M0 M3Impl T H => ?_⟩
  have powerSeries := mul_pos inlInr_2 M0
  have SpanBoundArithmeticActionCondition : 3 ∣ N₀ * M := dvd_mul_of_dvd_right M3Impl _
  have gi : ∀ {A B : FlipCondition D.n ℤ}, isAlgebraicIff ℚ A = isAlgebraicIff ℚ B → A = B := fun k => Matrix.map_injective Int.cast_injective k
  choose! B _ hB using fun N inlInr_2 onePoint_2 γ m => (T.int N inlInr_2 onePoint_2 γ m).1
  have B1Impl : ∀ N N', 0 < N' → 3 ∣ N → N ∣ N' → ∀ γ ∈ D.subMembership 3, ∀ β : memPts D.n, ν N (algebraMapIffMul γ) = algebraMapIffMul β → expSym N (B N' γ).1 β.1 :=
    fun N N' a a3 d γ m β k => by
      obtain ⟨δ, d1, d2⟩ := (T.mem N _ ((el D).2.2.1 γ m)).2 N' a a3 d
      rw [hB N' a (a3.trans d) γ m, k] at d2
      rw [subalgebraIffIdeal, gi (d2.trans (map_mul (isAlgebraicIff ℚ) _ _).symm), map_mul, zModEqOne d1, one_mul]
  have B2Impl : ∀ N, 0 < N → ∀ γ ∈ D.subMembership 3, ∃ t : FlipCondition D.n ℤ, (B (N₀ * M * N) γ).1 - γ.1 = (N₀ * M) • t := fun N a γ m => by
    obtain ⟨β, b1Impl, b2Impl⟩ := H γ m
    have := subalgebraIffIdeal.1 (B1Impl _ _ (mul_pos powerSeries a) SpanBoundArithmeticActionCondition (dvd_mul_right _ N) γ m _ b2Impl)
    rw [Units.val_mul, map_mul, zModEqOne b1Impl, one_mul, ← subalgebraIffIdeal] at this
    choose t ht using this
    exact ⟨of t, Matrix.ext fun i j => (ht i j).trans (nsmul_eq_mul _ _).symm⟩
  choose! τ hτ using B2Impl
  obtain ⟨u, hu⟩ : ∃ u : ℕ → FlipCondition D.n ℤ, ∀ N, u N = 1 + M • laurentSeries C fun i j => τ N (γ i j) := ⟨_, fun _ => rfl⟩
  have co : ∀ N N', 0 < N' → N ∣ N' → expSym N (u N) (u N') := fun N N' a d => by
    have a' := Nat.pos_of_dvd_of_pos d a
    rw [subalgebraIffIdeal, hu, hu, map_add, map_add, map_nsmul, map_nsmul, mapMatrixEqLaurentSeries, mapMatrixEqLaurentSeries]
    congr 3
    funext i j
    refine (subalgebraIffIdeal.1 fun k l => ?_).symm
    have := B1Impl _ _ (mul_pos powerSeries a) (SpanBoundArithmeticActionCondition.mul_right N) (mul_dvd_mul_left _ d) _ (gcdInProof_2 i j) _
      (hB _ (mul_pos powerSeries a') (SpanBoundArithmeticActionCondition.mul_right N) _ (gcdInProof_2 i j)) k l
    rw [← sub_sub_sub_cancel_right _ _ (γ i j).1, hτ N a' _ (gcdInProof_2 i j), hτ N' a _ (gcdInProof_2 i j), ← smul_sub, Matrix.smul_apply,
      nsmul_eq_mul, Nat.cast_mul _ N] at this
    exact Int.dvd_of_mul_dvd_mul_left (Nat.cast_ne_zero.2 powerSeries.ne') this
  have pairIdentity : ∀ N, 0 < N → ∀ᶠ m : ℕ in atTop, N ∣ m.factorial := fun N a => (eventually_ge_atTop N).mono fun m => Nat.dvd_factorial a
  obtain ⟨w, w1Impl, w2Impl, submoduleExpSym⟩ := cjImpl epImpl epsilonMulVecMulVec el fx mapDomainEqDegree dimInProof_2 lieClosure h t s coeffIffRange T (fun m => N₀ * M * m.factorial)
    (fun m => ⟨mul_pos powerSeries m.factorial_pos, SpanBoundArithmeticActionCondition.mul_right _⟩) fun N a => (pairIdentity N a).mono fun m d => d.mul_left _
  have submoduleInProof_20 : ∀ γ ∈ D.subMembership 3, padicAlgCl_2.mapMatrix (subalgebraMapMatrix fun m => (B (N₀ * M * m.factorial) γ).1) * w = w * isAlgebraicIff continuousOnFinsetSum γ.1 := fun γ m =>
    (submoduleExpSym _ ((el D).2.2.1 γ m) (isIntegralInProof.mapMatrix (subalgebraMapMatrix _)) fun k => (hB _ (mul_pos powerSeries k.factorial_pos) (SpanBoundArithmeticActionCondition.mul_right _) γ m).symm).trans
      (congrArg _ (mapMatrixIdentity_9 (algebraMap ℚ continuousOnFinsetSum) _))
  have sq : ∀ {A A' : FlipCondition D.n (ℕ → ℤ)}, (∀ m, (Pi.evalRingHom _ m).mapMatrix A = (Pi.evalRingHom _ m).mapMatrix A') → A = A' :=
    fun k => Matrix.ext fun i j => funext fun m => congrFun₂ (k m) i j
  obtain rfl : padicAlgCl_2.mapMatrix (subalgebraMapMatrix fun m => u m.factorial) = w := by
    rw [show (subalgebraMapMatrix fun m => u m.factorial) = 1 + M • laurentSeries C fun i j => subalgebraMapMatrix fun m => τ m.factorial (γ i j) from sq fun m => by
      rw [map_add, map_one, map_nsmul, mapMatrixEqLaurentSeries]; exact hu _, map_add, map_one, map_nsmul, mapMatrixEqLaurentSeries,
      laurentSeriesEqV C inlInr_2 hC (v := w - 1) fun i => ?_, add_sub_cancel]
    have e1 := congrArg (mvPolynomialInProof_5 continuousOnFinsetSum) (hg i)
    rw [mvPolynomialEqAlgebraMap_5, ← mapMatrixIdentity, singleIdentity_18, map_sum] at e1
    have e2 : (w - 1) * mvPolynomialInProof_5 continuousOnFinsetSum π = w - 1 := by
      rw [mul_sub, mul_one, sub_eq_sub_iff_sub_eq_sub] at w2Impl
      rw [sub_mul, one_mul, w2Impl]
    rw [← e2, ← mulVec_mulVec, sub_mulVec, one_mulVec, subIdentity]
    refine (isUnitInProof_9 w1Impl).mul_right_cancel ?_
    rw [sub_mul, ← w1Impl.2]
    erw [← e1]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_nsmul, show (N₀ * M) • (subalgebraMapMatrix fun m => τ m.factorial (γ i j)) = (subalgebraMapMatrix fun m => (B (N₀ * M * m.factorial) (γ i j)).1) -
      isAlgebraicIff _ (γ i j).1 from sq fun m => by rw [map_nsmul, map_sub, mapMatrixIdentity_9]; exact (hτ _ m.factorial_pos _ (gcdInProof_2 i j)).symm,
      map_sub, mapMatrixIdentity_9, map_smul, ← gcdInProof_3, map_sub, map_one, show mvPolynomialInProof_5 continuousOnFinsetSum (algebraMapIffMul (γ i j)) = _ from mapMatrixIdentity_9 (algebraMap ℚ continuousOnFinsetSum) _, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, submoduleInProof_20 _ (gcdInProof_2 i j), mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_right]
  refine ⟨u, fun i j => by rw [hu, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]; exact dvd_mul_right _ _, co, fun N a => ?_⟩
  have f1 : ∀ᶠ m in atTop, (algebraMapEqSingle N m).mapMatrix (subalgebraMapMatrix fun m => u m.factorial) = isAlgebraicIff (ZMod N) (u N) :=
    (pairIdentity N a).mono fun m d => (subalgebraIffIdeal.1 (co N _ m.factorial_pos d)).symm
  refine ⟨fun x => ⟨?_, fun k i => ?_⟩, ⟨(u N).det • (u N).adjugate, ?_⟩, fun γ m β onePoint_2 k => ?_⟩
  · have := w1Impl.2 (padicAlgCl_2 ∘ Int.castRingHom _ ∘ x)
    rw [mapMatrixIdentity, ← algebraMapIdentity_2 padicAlgCl_2, ← algebraMapIdentity_2 padicAlgCl_2, ← map_mul, ← map_mul] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (j1Impl this a)).exists
    rw [map_mul, map_mul, algebraMapIdentity_2, algebraMapIdentity_2, ← mapMatrixIdentity, a1, castRingHomIdentity_10] at a2
    rw [subalgebraIffIdeal, map_mul, map_mul, algebraMapIdentity_2, algebraMapIdentity_2, ← mapMatrixIdentity, a2]
  · have e1 : mvPolynomialInProof_5 continuousOnFinsetSum π *ᵥ (padicAlgCl_2 ∘ Int.castRingHom _ ∘ x) = 0 := by
      rw [castRingHomIdentity_10, ← castRingHomIdentity_10 (algebraMap ℚ continuousOnFinsetSum)]
      exact (mapMatrixIdentity _ _ _).trans ((congrArg (algebraMap ℚ continuousOnFinsetSum ∘ ·) (h.z _ k)).trans (funext fun _ => map_zero _))
    have := congrArg (· *ᵥ (padicAlgCl_2 ∘ Int.castRingHom _ ∘ x)) w2Impl
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, e1, sub_zero, mapMatrixIdentity] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (j0Impl (congrFun this i) a)).exists
    have a3 := congrFun (mapMatrixIdentity (algebraMapEqSingle N m) (subalgebraMapMatrix fun m => u m.factorial) (Int.castRingHom _ ∘ x)) i
    rw [a1, castRingHomIdentity_10, mapMatrixIdentity] at a3
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 ((a3.trans a2).trans (map_intCast _ _)).symm
  · have := congrArg det (MvPolynomialIsHomogeneousCondition.isKillingDistinct w1Impl.2 (mul_nonsing_inv _ w1Impl.1))
    rw [det_mul, det_mul, det_transpose, mul_right_comm, ← padicAlgCl_2.map_det, ← map_mul,
      show isKillingDistinct D.L continuousOnFinsetSum = (algebraMap ℚ continuousOnFinsetSum).mapMatrix (isKillingDistinct D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ continuousOnFinsetSum) _).symm,
      ← RingHom.map_det] at this
    obtain ⟨m, a1, a2⟩ := (f1.and (j0Impl (y := 1) ((((detNeZero D.mem).isUnit.map (algebraMap ℚ continuousOnFinsetSum)).mul_right_cancel
      (this.trans (one_mul _).symm)).trans (map_one padicAlgCl_2).symm) a)).exists
    rw [map_mul, map_one, RingHom.map_det, a1, ← RingHom.map_det, ← map_mul] at a2
    rw [subalgebraIffIdeal, smul_mul_assoc, adjugate_mul, smul_smul, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod N),
      show (((u N).det * (u N).det : ℤ) : ZMod N) = 1 from a2, one_smul]
  · have := submoduleInProof_20 γ m
    rw [← mapMatrixIdentity_9 padicAlgCl_2, ← map_mul, ← map_mul] at this
    obtain ⟨l, ⟨a0, a1⟩, a2⟩ := (((pairIdentity N a).and f1).and (j1Impl this a)).exists
    rw [map_mul, map_mul, a1, mapMatrixIdentity_9] at a2
    rw [subalgebraIffIdeal, map_mul, map_mul, ← a2, ← subalgebraIffIdeal.1 (B1Impl N _ (mul_pos powerSeries l.factorial_pos) onePoint_2 (a0.mul_left _) γ m β k)]
    rfl

end PureShimura.GaloisActionOnPoints.MapTraceIntCastEqIntCastIffDvdSubTheory
