import P.PureShimuraVarieties.GaloisActionOnPoints.AevalAlgHomApplySym
set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.MapTraceIntCastEqIntCastIffDvdSubTheory
open Matrix Complex Filter Topology PureShimura.L EqLocusMemConsSelfTheory EventuallyMemNhdsWithinIffEqOrNeTheory
def subalgebraInProof_3 : Subalgebra ℚ (ℕ → ℚ) where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∀ m, ∃ z : ℤ, d * x m = z}
  mul_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * d', mul_pos a a', fun m => by
    obtain ⟨z, h⟩ := b m; obtain ⟨z', h'⟩ := b' m
    exact ⟨z * z', by push_cast; rw [← h, ← h', Pi.mul_apply]; ring⟩⟩
  add_mem' := fun ⟨d, a, b⟩ ⟨d', a', b'⟩ => ⟨d * d', mul_pos a a', fun m => by
    obtain ⟨z, h⟩ := b m; obtain ⟨z', h'⟩ := b' m
    exact ⟨d' * z + d * z', by push_cast; rw [← h, ← h', Pi.add_apply]; ring⟩⟩
  algebraMap_mem' := fun q => ⟨q.den, q.den_pos, fun _ => ⟨q.num, q.den_mul_eq_num⟩⟩
def idealInProof_8 : Ideal subalgebraInProof_3 where
  carrier := {x | ∀ M : ℕ, 0 < M → ∀ᶠ m in atTop, ∃ z : ℤ, x.1 m = M * z}
  add_mem' := fun a b M h => ((a M h).and (b M h)).mono fun _ ⟨⟨z, u⟩, z', v⟩ =>
    ⟨z + z', (congrArg₂ (· + ·) u v).trans (by push_cast; ring)⟩
  zero_mem' := fun _ _ => .of_forall fun _ => ⟨0, by simp⟩
  smul_mem' := fun ⟨c, d, d0, hc⟩ x a M h => (a (M * d) (mul_pos h d0)).mono fun m ⟨z, u⟩ => by
    obtain ⟨w, v⟩ := hc m
    exact ⟨w * z, (congrArg (c m * ·) u).trans (by push_cast; rw [← v]; ring)⟩
abbrev continuousOnFinsetSum := subalgebraInProof_3 ⧸ idealInProof_8
abbrev mk : subalgebraInProof_3 →+* continuousOnFinsetSum := Ideal.Quotient.mk idealInProof_8
def ev (m : ℕ) : subalgebraInProof_3 →+* ℚ := (Pi.evalRingHom _ m).comp subalgebraInProof_3.val.toRingHom
def isIntegralInProof : (ℕ → ℤ) →+* subalgebraInProof_3 := ((Int.castRingHom ℚ).compLeft ℕ).codRestrict subalgebraInProof_3 fun x => ⟨1, one_pos, fun m => ⟨x m, by simp⟩⟩
def algebraMapEqSingle (N m : ℕ) : (ℕ → ℤ) →+* ZMod N := (Int.castRingHom _).comp (Pi.evalRingHom _ m)
def padicAlgCl_2 : (ℕ → ℤ) →+* continuousOnFinsetSum := mk.comp isIntegralInProof
abbrev isAlgebraicIff {n : ℕ} (R : Type) [CommRing R] : FlipCondition n ℤ →+* FlipCondition n R := (Int.castRingHom R).mapMatrix
def subalgebraMapMatrix {n : ℕ} (B : ℕ → FlipCondition n ℤ) : FlipCondition n (ℕ → ℤ) := of fun i j m => B m i j
variable {n : ℕ} {D : Dt} {e : FlipCondition D.n ℝ} {π : FlipCondition D.n ℚ}
theorem ext {A B : FlipCondition n subalgebraInProof_3} (h : ∀ m, (ev m).mapMatrix A = (ev m).mapMatrix B) : A = B :=
  Matrix.ext fun i j => Subtype.ext (funext fun m => congrFun₂ (h m) i j)
theorem mapMatrixIdentity_31 (B : ℕ → FlipCondition n ℤ) (m) : (ev m).mapMatrix (isIntegralInProof.mapMatrix (subalgebraMapMatrix B)) = isAlgebraicIff ℚ (B m) := rfl
theorem mapMatrixIdentity_9 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : FlipCondition n ℤ) : f.mapMatrix (isAlgebraicIff R A) = isAlgebraicIff S A :=
  Matrix.ext fun _ _ => map_intCast f _
theorem j0Impl {x y} (h : padicAlgCl_2 x = padicAlgCl_2 y) {N} (inlInr_2 : 0 < N) : ∀ᶠ m in atTop, algebraMapEqSingle N m x = algebraMapEqSingle N m y :=
  (Ideal.Quotient.eq.1 h N inlInr_2).mono fun m ⟨z, u⟩ => ((ZMod.intCast_eq_intCast_iff_dvd_sub (y m) (x m) N).2 ⟨z, by
    have : (x m : ℚ) - y m = N * z := u
    exact_mod_cast this⟩).symm
theorem j1Impl {A B : FlipCondition n (ℕ → ℤ)} (h : padicAlgCl_2.mapMatrix A = padicAlgCl_2.mapMatrix B) {N} (inlInr_2 : 0 < N) :
    ∀ᶠ m in atTop, (algebraMapEqSingle N m).mapMatrix A = (algebraMapEqSingle N m).mapMatrix B := by
  simp only [← Matrix.ext_iff, eventually_all] at h ⊢
  exact fun i j => j0Impl (h i j) inlInr_2
theorem subalgebraIffIdeal {N : ℕ} {A B : FlipCondition n ℤ} : expSym N A B ↔ isAlgebraicIff (ZMod N) A = isAlgebraicIff (ZMod N) B :=
  (forall₂_congr fun i j => ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).symm.trans eq_comm)).trans Matrix.ext_iff
theorem subMembershipLePow {N N' : ℕ} (h : N ∣ N') : D.subMembership N' ≤ D.subMembership N := Subgroup.closure_mono fun _ a =>
  ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩
theorem zModEqOne {N : ℕ} {β} (h : β ∈ D.subMembership N) : isAlgebraicIff (ZMod N) β.1 = 1 := (subalgebraIffIdeal.1 (((canonicalHeights D N).1 β).1 h).2).trans (map_one _)
theorem isOpenMemTarget {A B : FlipCondition D.n subalgebraInProof_3} (h : ∀ N, 0 < N → 3 ∣ N → ∀ᶠ m in atTop, ∃ β ∈ D.subMembership N,
    (ev m).mapMatrix A = algebraMapIffMul β * (ev m).mapMatrix B) : mk.mapMatrix A = mk.mapMatrix B := Matrix.ext fun i j =>
  Ideal.Quotient.eq.2 fun M M0 => by
    choose d d0 z hz using fun k => (B k j).2
    refine (h (3 * M * ∏ k, d k) (mul_pos (mul_pos three_pos M0) (Finset.prod_pos fun k _ => d0 k))
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mono fun m ⟨β, b, c⟩ => ?_
    choose t ht using (((canonicalHeights D _).1 β).1 b).2 i
    choose s hs using fun k => Finset.dvd_prod_of_mem d (Finset.mem_univ k)
    refine ⟨∑ k, 3 * s k * t k * z k m, ?_⟩
    show ((ev m).mapMatrix A - (ev m).mapMatrix B) i j = _
    rw [c, ← sub_one_mul, show algebraMapIffMul β - 1 = isAlgebraicIff ℚ (β.1 - 1) by rw [map_sub, map_one]; rfl, mul_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    show (((β.1 - 1) i k : ℤ) : ℚ) * (B k j).1 m = _
    rw [ht, hs k, ← hz]; push_cast; ring
theorem mapMulMemPts {A : FlipCondition D.n subalgebraInProof_3} (h : ∀ m, MvPolynomialIsHomogeneousCondition D.L ((ev m).mapMatrix A)) : MvPolynomialIsHomogeneousCondition D.L A := fun x => ext fun m => by
  rw [map_mul, map_mul, algebraMapIdentity_2, algebraMapIdentity_2, ← mapMatrixIdentity, h m]
theorem isIntegralGt_4 (el : IsAlgebraicSubDepCondition) (κ : ℕ → memPts D.n) (h : ∀ m, κ m ∈ D.subMembership 3) : N.IsUnitCondition D (isIntegralInProof.mapMatrix (subalgebraMapMatrix fun m => (κ m).1)) :=
  ⟨isUnit_det_of_right_inverse (B := isIntegralInProof.mapMatrix (subalgebraMapMatrix fun m => (κ m)⁻¹.1)) (ext fun m => by
    rw [map_mul, map_one, mapMatrixIdentity_31, mapMatrixIdentity_31, ← map_mul, Units.mul_inv, map_one]), mapMulMemPts fun m => (isUnitNeZero el ((el D).2.2.1 _ (h m))).2⟩

theorem cjImpl (epImpl : IsAlgebraicSubringCondition_2) (epsilonMulVecMulVec : OfRealCondition) (el : IsAlgebraicSubDepCondition) (fx : CharZeroIsAlgClosedCondition) (mapDomainEqDegree : InjectiveSubringMonomialCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (lieClosure : F.LieClosureCondition) (h : diagonalFMembership e π) {V} (t : D.valuationPrimes V D.y₀)
    (s : D.submoduleSubmodule V D.y₀ = D.X) (coeffIffRange : ∀ v, π *ᵥ v ∈ V) {ν} (T : subgroupInProof D e ν) (a : ℕ → ℕ) (a0 : ∀ m, 0 < a m ∧ 3 ∣ a m)
    (a1 : ∀ N, 0 < N → ∀ᶠ m in atTop, N ∣ a m) : ∃ u, N.IsUnitCondition D u ∧ u * (1 - mvPolynomialInProof_5 continuousOnFinsetSum π) = 1 - mvPolynomialInProof_5 continuousOnFinsetSum π ∧ ∀ g, SubsemiringDepSubringCondition D g →
      ∀ A : FlipCondition D.n subalgebraInProof_3, (∀ m, (ev m).mapMatrix A = ν (a m) g) → mk.mapMatrix A * u = u * mvPolynomialInProof_5 continuousOnFinsetSum g := by
  have h0 : ∀ g, SubsemiringDepSubringCondition D g → ∃ A : FlipCondition D.n subalgebraInProof_3, ∀ m, (ev m).mapMatrix A = ν (a m) g := fun g k => by
    choose β _ b using fun m => (T.mem 3 g k).2 (a m) (a0 m).1 dvd_rfl (a0 m).2
    exact ⟨isIntegralInProof.mapMatrix (subalgebraMapMatrix fun m => (β m).1) * mvPolynomialInProof_5 subalgebraInProof_3 (ν 3 g), fun m => by rw [map_mul, b, mapMatrixEqMvPolynomial]; rfl⟩
  choose! R hR using h0
  obtain ⟨c, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (lieClosure D).2.2 ⊤ D.y₀ ⟨t.1.1, fun _ _ _ _ => trivial, yMemSubmodule⟩⟩
  obtain ⟨e', i, -, polynomialEqMvPolynomial, -⟩ := epImpl D
  rw [← ExistsPowMemOfRelIndexNeZeroNeOrEqTheory.eIdentity_12 epsilonMulVecMulVec h.subIdentity_4 i] at polynomialEqMvPolynomial
  have idealIdentity : ∀ {g g'}, SubsemiringDepSubringCondition D g → SubsemiringDepSubringCondition D g' → SubsemiringDepSubringCondition D (g * g') := fun a b => ((el D).2.1 _ a).2.2.1 _ b
  have mu : ∀ g g', SubsemiringDepSubringCondition D g → SubsemiringDepSubringCondition D g' → mk.mapMatrix (R (g * g')) = mk.mapMatrix (R g) * mk.mapMatrix (R g') := fun g g' k k' => by
    rw [← map_mul]
    refine isOpenMemTarget fun N inlInr_2 onePoint_2 => ?_
    obtain ⟨N', b0Impl, b1Impl, b2Impl⟩ := T.mul N g g' inlInr_2 onePoint_2 k k'
    refine (a1 N' b0Impl).mono fun m d => ?_
    obtain ⟨β, c1, c2⟩ := b2Impl _ (a0 m).1 d
    obtain ⟨β₁, c3Impl, ofNatCond⟩ := (T.mem N _ (idealIdentity k k')).2 _ (a0 m).1 onePoint_2 (b1Impl.trans d)
    obtain ⟨β₂, ofNatCond_2, dvdRflAlg⟩ := (T.mem N _ k).2 _ (a0 m).1 onePoint_2 (b1Impl.trans d)
    refine ⟨β₁ * β * β₂⁻¹, mul_mem (mul_mem c3Impl c1) (inv_mem ofNatCond_2), ?_⟩
    rw [map_mul, hR _ (idealIdentity k k'), hR _ k, hR _ k', ofNatCond, c2, dvdRflAlg, ← mul_assoc (algebraMapIffMul (_ * _)), ← mul_assoc (algebraMapIffMul (_ * _)),
      show algebraMapIffMul (β₁ * β * β₂⁻¹) * algebraMapIffMul β₂ = algebraMapIffMul β₁ * algebraMapIffMul β from (idealIdentityIdentity_2 _ _).symm.trans (by rw [inv_mul_cancel_right, idealIdentityIdentity_2]; rfl)]
    simp only [mul_assoc]
  have cp : ∀ (z : FlipCondition D.n ℚ) (A : FlipCondition D.n subalgebraInProof_3), (∀ m, (ev m).mapMatrix A * z = z * (ev m).mapMatrix A) →
      mk.mapMatrix A * mvPolynomialInProof_5 continuousOnFinsetSum z = mvPolynomialInProof_5 continuousOnFinsetSum z * mk.mapMatrix A := fun z A k => by
    rw [← mapMatrixEqMvPolynomial mk, ← map_mul, ← map_mul]
    exact congrArg _ (ext fun m => by rw [map_mul, map_mul, mapMatrixEqMvPolynomial]; exact k m)
  have toXInProof : subalgebraMatrix (mvPolynomialInProof_5 continuousOnFinsetSum π) := h.ce.map (algebraMap ℚ continuousOnFinsetSum)
  have G : ∀ g, SubsemiringDepSubringCondition D g → mvPolynomialInProof_5 continuousOnFinsetSum g * mvPolynomialInProof_5 continuousOnFinsetSum π = mvPolynomialInProof_5 continuousOnFinsetSum π * mvPolynomialInProof_5 continuousOnFinsetSum g := fun g k => by rw [← map_mul, h.mvPolynomialNeAeval el k, map_mul]
  have G' : ∀ g, SubsemiringDepSubringCondition D g → mk.mapMatrix (R g) * mvPolynomialInProof_5 continuousOnFinsetSum π = mvPolynomialInProof_5 continuousOnFinsetSum π * mk.mapMatrix (R g) := fun g k =>
    cp _ _ fun m => by rw [hR g k]; exact h.mvPolynomialNeAeval el (T.mem _ g k).1
  obtain ⟨u, u1, -, wittVector, u4⟩ := isPrimitiveRootIdentity (p := mvPolynomialInProof_5 continuousOnFinsetSum π) el mapDomainEqDegree fx t s h.ce (fun x => Submodule.subset_span ⟨_, coeffIffRange x, rfl⟩) cm
    self_mem_nhdsWithin rfl G _ (h.mulEqZero epImpl epsilonMulVecMulVec dimInProof_2) (fun g => mk.mapMatrix (R g)) fun g k _ => ⟨⟨by
      choose β b1Impl b2Impl using fun m => (T.int _ (a0 m).1 (a0 m).2 1 (one_mem _)).1
      have g1 := (el D).2.2.1 1 (one_mem _)
      have := (mapMatrixInProof_5 mk (isIntegralGt_4 el β b1Impl)).1
      rw [← show R (algebraMapIffMul 1) = isIntegralInProof.mapMatrix (subalgebraMapMatrix fun m => (β m).1) from ext fun m => (hR _ g1 m).trans (b2Impl m), show algebraMapIffMul (1 : memPts D.n) = g * g⁻¹ from
        idealIdentityEqOne.trans (mul_nonsing_inv _ (isUnitNeZero el k).1).symm, mu _ _ k ((el D).2.1 g k).1, det_mul] at this
      exact isUnit_of_mul_isUnit_left this, (mapMatrixIff _ _).2 fun j => congrArg _ (mapMulMemPts (fun m => by
        rw [hR g k]; exact (isUnitNeZero el (T.mem _ g k).1).2) _)⟩, G' g k, fun g' k' _ _ => by rw [mu g g' k k'], fun q hq f => by
      obtain ⟨δ, η, d1, d2, d3, mulLePow, valuationIdentity_8⟩ := T.normLeN g q hq k f
      choose κ k1Impl β k2Impl k3 using fun m => valuationIdentity_8 _ (a0 m).1 (a0 m).2
      have z1Impl := mapMatrixInProof_5 mk (isIntegralGt_4 el κ k1Impl)
      have z2Impl := cp π (isIntegralInProof.mapMatrix (subalgebraMapMatrix fun m => (κ m).1)) fun m => h.mvPolynomialNeAeval el ((el D).2.2.1 _ (k1Impl m))
      have powMemAddSubmonoid := fun l : ℝ →ₗ[ℚ] ℚ => cp (e.map l) (isIntegralInProof.mapMatrix (subalgebraMapMatrix fun m => (κ m).1)) fun m => (matrixEqMul_62 l _).symm.trans
        ((congrArg (·.map l) (polynomialEqMvPolynomial _ ((el D).2.1 _ ((el D).2.2.1 _ (k1Impl m))).2.1)).trans (matrixEqMul_55 l _))
      have finCasesExacts := isOpenMemTarget (A := R g * isIntegralInProof.mapMatrix (subalgebraMapMatrix fun m => (κ m).1)) (B := isIntegralInProof.mapMatrix (subalgebraMapMatrix fun m => (κ m).1) * mvPolynomialInProof_5 subalgebraInProof_3 δ)
        fun N inlInr_2 _ => (a1 N inlInr_2).mono fun m d => ⟨β m, subMembershipLePow d (k2Impl m), by
          rw [map_mul, map_mul, hR g k, k3, mapMatrixEqMvPolynomial, mapMatrixIdentity_31, mul_assoc, show algebraMapIffMul (κ m)⁻¹ * isAlgebraicIff ℚ (κ m).1 = 1 from (idealIdentityIdentity _).2,
            mul_one, show algebraMapIffMul (β m * κ m) = algebraMapIffMul (β m) * isAlgebraicIff ℚ (κ m).1 from idealIdentityIdentity_2 _ _, mul_assoc]; rfl⟩
      rw [map_mul, map_mul, mapMatrixEqMvPolynomial] at finCasesExacts
      generalize mk.mapMatrix (isIntegralInProof.mapMatrix (subalgebraMapMatrix fun m => (κ m).1)) = w at z1Impl z2Impl powMemAddSubmonoid finCasesExacts
      refine ⟨?_, fun x b => ?_⟩
      · rintro _ ⟨l, rfl⟩
        have t1 : (e * matrixInProof_4 δ).trace = (e * matrixInProof_4 g).trace := ofReal_injective (by
          have := congrArg (fun M => (M * η⁻¹).trace) mulLePow
          simp only [mul_nonsing_inv_cancel_right _ _ d2.1] at this
          rw [trace_mul_comm, nonsing_inv_mul_cancel_left _ _ d2.1] at this
          exact (AddMonoidHom.map_trace ofRealHom _).trans (this.trans (AddMonoidHom.map_trace ofRealHom _).symm))
        show (mvPolynomialInProof_5 continuousOnFinsetSum (e.map l) * _).trace = algebraMap ℚ continuousOnFinsetSum (e.map l * π * g).trace
        rw [← mul_nonsing_inv_cancel_right w (mvPolynomialInProof_5 continuousOnFinsetSum (e.map l) * _) z1Impl.1, mul_assoc _ _ w, mul_assoc _ _ w, ← z2Impl, ← mul_assoc _ w, finCasesExacts,
          mul_assoc w, ← mul_assoc _ w, ← powMemAddSubmonoid, trace_mul_comm, mul_assoc w, nonsing_inv_mul_cancel_left _ _ z1Impl.1, ← map_mul, ← map_mul,
          h.mvPolynomialNeAeval el d1, mul_assoc, traceEqMatrix_2, mulIdentity_4, ← mul_assoc e, h.epImpl, ← t1, ← h.epImpl, mul_assoc, ← mulIdentity_4, ← traceEqMatrix_2, h.epImpl]
        exact (AddMonoidHom.map_trace (algebraMap ℚ continuousOnFinsetSum) _).symm
      · obtain ⟨x', c⟩ := h.isAlgClosedIsLocalRing epImpl epsilonMulVecMulVec el b d1 d2 d3 mulLePow
        exact ⟨_, submoduleResidueField.conj toXInProof z1Impl z2Impl (by rw [map_mul, mul_assoc, G δ d1]) (by rw [mul_assoc, G' g k]) (by
          rw [mul_assoc, finCasesExacts, map_mul, ← mul_assoc, ← z2Impl, mul_assoc]) (mvPolynomialAlgebraMap_6 continuousOnFinsetSum c)⟩⟩
  refine ⟨u, u1, wittVector, fun g k A hA => ?_⟩
  obtain rfl : A = R g := ext fun m => (hA m).trans (hR g k m).symm
  have v1 := congrArg (mvPolynomialInProof_5 continuousOnFinsetSum) (h.aevalEqU k)
  have v2 := congrArg mk.mapMatrix (ext (A := R g * mvPolynomialInProof_5 subalgebraInProof_3 (1 - π)) (B := mvPolynomialInProof_5 subalgebraInProof_3 (1 - π)) fun m => by
    rw [map_mul, mapMatrixEqMvPolynomial, hR g k]; exact h.aevalEqU (T.mem _ g k).1)
  rw [map_mul, mapMatrixEqMvPolynomial] at v2
  rw [map_mul] at v1
  rw [map_sub, map_one] at v1 v2
  rw [← mul_one (_ * u), ← mul_one (u * _), ← add_sub_cancel (mvPolynomialInProof_5 continuousOnFinsetSum π) 1, add_sub_assoc', add_sub_assoc, mul_add, mul_add,
    u4 g k self_mem_nhdsWithin, mul_assoc _ u (1 - _), wittVector, v2, mul_assoc u _ (1 - _), v1, wittVector]

end PureShimura.GaloisActionOnPoints.MapTraceIntCastEqIntCastIffDvdSubTheory
