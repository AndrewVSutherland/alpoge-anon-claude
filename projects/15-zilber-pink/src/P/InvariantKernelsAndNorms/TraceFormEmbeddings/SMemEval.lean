import P.PureShimuraVarieties.GaloisActionOnPoints.StarMapMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.MulLeftRightNsmulMemTheory
open Matrix Finset
variable {n : ℕ} {ψ a e : M n ℚ} {A C : Subalgebra ℚ (M n ℚ)} {U : Fin 2 → Submodule ℚ (M n ℚ)} {Ψ : M n (MvPolynomial (Fin n × Fin n) ℚ)}
theorem algebraMapEqX_3 (R : Type) [Ring R] [Algebra ℚ R] [StarRing R] [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R] :
    ∃ (Z : Type) (_ : CommRing Z) (_ : Algebra ℚ Z) (_ : StarRing Z) (_ : Algebra Z R) (_ : IsScalarTower ℚ Z R) (_ : StarModule Z R)
      (_ : Z →+* ℂ), Function.Injective (algebraMap Z R) ∧ ∀ x, (∀ y, Commute y x) → ∃ z, algebraMap Z R z = x := by
  let Z := Subalgebra.center ℝ R
  obtain ⟨𝔪, _⟩ := Ideal.exists_maximal Z
  letI : Algebra Z R := ⟨Z.val.toRingHom, fun z x => (Subalgebra.mem_center_iff.1 z.2 x).symm, fun _ _ => rfl⟩
  letI : StarRing Z := {
    star z := ⟨star z.1, Subalgebra.mem_center_iff.2 fun x => by simpa using congrArg star (Subalgebra.mem_center_iff.1 z.2 (star x)).symm⟩
    star_involutive z := Subtype.ext (star_star _)
    star_mul x y := Subtype.ext (star_mul _ _)
    star_add x y := Subtype.ext (star_add _ _) }
  exact ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨fun z x => (star_mul _ _).trans
    (Subalgebra.mem_center_iff.1 (star z).2 _)⟩, (IsAlgClosed.lift (R := ℝ) (S := Z ⧸ 𝔪) (M := ℂ)).toRingHom.comp (Ideal.Quotient.mk 𝔪),
    Subtype.val_injective, fun x h => ⟨⟨x, Subalgebra.mem_center_iff.2 h⟩, rfl⟩⟩
theorem sMemEval (f : modularFormInProof ψ a e A C U Ψ) : ∃ (S S' : Set (M n ℚ)) (c₀ : ℕ), S.Finite ∧ S'.Finite ∧ S ⊆ B a ∧ S' ⊆ A ∧ 0 < c₀ ∧
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [StarRing R] [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R] (κ : M n ℚ →ₗ[ℚ] R) q Λ₀ Λ E tr,
    DenEqvCondition ψ a κ → NumberFieldFinrankCondition_4 q Λ₀ Λ E tr → 0 < q → c₀ ∣ q → (∀ x ∈ S, q • κ x ∈ Λ₀ ∧ tr (κ x) ≤ q) → (∀ x ∈ S', q • κ x ∈ Λ) →
    ∀ (N : ℕ) (g u : R), 0 < N → g = 1 + (q ^ 8 * N) • u → u ∈ Λ → star g * g = 1 → g * star g = 1 → g * (1 - κ e) = 1 - κ e →
    (∀ c ∈ C, e * c * e = c → κ c ∈ E ∧ star g * κ c * g ∈ E) → ∃ G, ∃ v ∈ Λ, G = 1 + N • v ∧ star G * G = 1 ∧ G * κ e = g * κ e ∧
      (∀ c ∈ C, Commute (κ c) G) ∧ ∀ j (W : Submodule ℚ R), (∀ z, (∀ y, Commute y z) → ∀ y ∈ U j, (z + star z) * κ y ∈ W) →
        ∀ x ∈ U j, G * κ x * star G ∈ W := by
  have sk := f.fx.sk
  obtain ⟨AB, CardBoxCondition, ofRealIdentity_2, UniformBoundsImpl⟩ := f.le
  obtain ⟨e1, e2, eCImpl⟩ := f.eeImpl
  obtain ⟨_, b, b', ν, hb, n1, n2Impl⟩ := f.fx.isUnitIffEval
  obtain ⟨toSubringInProof, c, c', hc, -⟩ := traceEqOne f.nd
  let C₀ := C.toSubmodule ⊓ LinearMap.eqLocus (LinearMap.mulLeftRight ℚ (e, e)) .id
  have modularFormDiscriminant_2 : ∀ x ∈ C₀, ringHomEqSupport ψ x ∈ C₀ := fun x p => ⟨f.modularFormDiscriminant_2 x p.1, by
    simpa only [sk.mul, e2, ← mul_assoc] using! congrArg (ringHomEqSupport ψ) (show e * x * e = x from p.2)⟩
  obtain ⟨_, d, hd, d0⟩ := traceNeZero_2 (U := C₀) (ringHomEqSupport ψ) modularFormDiscriminant_2 sk.ddImpl (fun x y => by rw [← sk.algebraicIndependentEqZero, sk.mul, sk.ddImpl]) fun x p h => by_contra fun z =>
    (f.pos x p.1 p.2 z).ne' ((trace_mul_comm _ _).trans (h _ (modularFormDiscriminant_2 x p)))
  have finsuppStrictBound : ∀ i, 0 < (ringHomEqSupport ψ (d i) * d i).trace⁻¹ := fun i => inv_pos.2 (f.pos _ (hd.m i).1 (hd.m i).2 fun z => d0 i (by simp [z]))
  generalize hw : (fun i => (ringHomEqSupport ψ (d i) * d i).trace⁻¹) = w
  simp only [congrFun hw] at hd finsuppStrictBound
  have hLinearMapEqInfLeLeft : ∀ y, (∀ x ∈ A, Commute x y) → ∀ x ∈ C₀, y * x ∈ C₀ ∧ x * y ∈ C₀ := fun y p x r => by
    have : e * x * e = x := r.2
    exact ⟨⟨C.mul_mem (f.mvPolynomialNeAeval y p).1 r.1, show e * (y * x) * e = y * x by
      rw [← mul_assoc, (f.mvPolynomialNeAeval y p).2, mul_assoc y, mul_assoc y, this]⟩, C.mul_mem r.1 (f.mvPolynomialNeAeval y p).1, show e * (x * y) * e = x * y by
      rw [← mul_assoc, mul_assoc _ y, ← (f.mvPolynomialNeAeval y p).2, ← mul_assoc, this]⟩
  have InrGtCondition : ∀ x, ∑ i, d i * x * w i • ringHomEqSupport ψ (d i) ∈ A := fun x => xMemA f.nd fun y p => (hd.mvPolynomialNeAeval (hLinearMapEqInfLeLeft y p) x).symm
  have dBImpl : ∀ i, d i ∈ B a ∧ w i • ringHomEqSupport ψ (d i) ∈ B a := fun i => ⟨CardBoxCondition (hd.m i).1, CardBoxCondition (hd.m' i).1⟩
  obtain ⟨c₁, c1, hc1⟩ := valuationEqAeval fun i : (Fin toSubringInProof ⊕ Fin toSubringInProof) × Fin n × Fin n => i.1.elim c c' i.2.1 i.2.2
  choose c₂ c2 hc2Impl using fun i : Fin n × Fin n => starRingEndEqPadicAlgCl (Ψ i.1 i.2)
  refine ⟨{1, ∑ i, w i • ringHomEqSupport ψ (d i) * d i} ∪ (Set.range b ∪ Set.range fun i => b' i * ν), Set.range c ∪ (Set.range c' ∪ Set.range
    fun j => ∑ i, d i * c' j * w i • ringHomEqSupport ψ (d i)), 3 * (c₁ * ∏ i, c₂ i), Set.toFinite _, Set.toFinite _, ?_, ?_,
    mul_pos three_pos (mul_pos c1 (prod_pos fun i _ => c2 i)), ?_⟩
  · rintro _ ((rfl | rfl) | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [one_mem _, sum_mem fun i _ => mul_mem (dBImpl i).2 (dBImpl i).1, hb.m i, (B a).mul_mem (hb.m' i) (n2Impl a (Commute.refl a))]
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [hc.m i, hc.m' i, InrGtCondition _]
  intro R _ _ _ _ _ _ κ q Λ₀ Λ E tr k r q0 natDegreeBound hS hS' N g u inlInr_2 eg hSInlInr g1 g2 continuousLinearMapInProof inlInProof_2
  obtain ⟨Z, _, _, _, _, _, _, τ, inj, surjectiveMulVec⟩ := algebraMapEqX_3 R
  obtain ⟨s, π, t, hT⟩ := polynomialMvPolynomial f.fx hb n1 n2Impl k inj surjectiveMulVec
  obtain ⟨q', hq⟩ := (dvd_mul_right _ _).trans natDegreeBound
  have factorialBound : ∀ x ∈ _, ∀ j, 2 * tr (κ x) < (q ^ (j + 2) * N : ℕ) := fun x p j => (mul_le_mul_of_nonneg_left (hS x p).2 two_pos.le).trans_lt (by
    have := mul_pos (pow_pos q0 j) inlInr_2
    have : 3 ≤ q := by omega
    exact_mod_cast (by rw [pow_add, mul_right_comm, sq]; nlinarith : 2 * q < q ^ (j + 2) * N))
  let O := Λ.comap (algebraMap Z R)
  have cm : ∀ {j}, c j ∈ B a ∧ c' j ∈ B a := ⟨AB (hc.m _), AB (hc.m' _)⟩
  have T1 : ∀ x y, (s (x * y)).trace = (s (y * x)).trace := fun x y => by rw [t.smImpl, t.smImpl, trace_mul_comm]
  have T2Impl : ∀ x ∈ Λ, q ^ 2 • (s x).trace ∈ O := fun x p => by
    obtain ⟨A, A', i, i', h⟩ := r.cjImpl
    refine (h _).2 ?_
    rw [← Algebra.commutes, mul_assoc, i', mul_one, ← one_mul x, ← i, mul_assoc, T1, map_nsmul, hT, smul_sum]
    refine sum_mem fun i _ => ?_
    simpa only [smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (hS _ (.inr (.inl ⟨i, rfl⟩))).1 ((h x).1 p)) (hS _ (.inr (.inr ⟨i, rfl⟩))).1
  have SpanBoundArithmeticActionCondition : ∀ y ∈ _, ∀ x ∈ Λ, q ^ 3 • (s (κ y * x)).trace ∈ O := fun y p x m => by
    simpa only [smul_mul_assoc, map_nsmul, trace_smul, smul_smul, ← pow_succ] using T2Impl _ (mul_mem (hS' y p) m)
  have ArithmeticActionSpanBoundCondition : ∀ (z : Fin toSubringInProof → Z) j, (∀ i, q ^ j • z i ∈ O) → q ^ (j + 1) • π (∑ i, z i • up Z (c i)) ∈ Λ := fun z j h => by
    simpa only [map_sum, map_smul, t.pu cm.1, smul_sum, map_nsmul, smul_mul_smul_comm, ← pow_succ, ← Algebra.smul_def] using
      Λ.sum_mem (t := univ) fun i _ => mul_mem (show algebraMap Z R _ ∈ Λ from h i) (hS' _ (.inl ⟨i, rfl⟩))
  have isAdicCompleteSpan : ∀ (i : Fin toSubringInProof ⊕ Fin toSubringInProof) j l, q • up Z (i.elim c c') j l ∈ O := fun i j l => by
    obtain ⟨_, rfl⟩ := ((dvd_mul_right _ _).mul_left 3).trans natDegreeBound
    obtain ⟨z, h⟩ := hc1 (i, j, l)
    rw [mul_comm, mul_smul, algebraMapIdentity_87, ← map_nsmul, h, map_intCast]
    exact nsmul_mem (intCast_mem O z) _
  have sc : ∀ {y x}, y ∈ B a → Commute (κ y) x → Commute (up Z y) (s x) := fun p h =>
    (t.sl p _).1.symm.trans ((congrArg s h).trans (t.sl p _).2)
  have ex : ∀ x, (∀ y, (∀ x ∈ A, Commute x y) → Commute (κ y) x) → ∑ j, (s (κ (c' j) * x)).trace • up Z (c j) = s x := fun x h => by
    simpa only [t.sl cm.2] using hc.traceEqX fun y p => (sc (CardBoxCondition (f.mvPolynomialNeAeval y p).1) (h y p)).symm
  obtain ⟨P, hP⟩ : ∃ P : R →+ R, ∀ x, ∑ i, κ (w i • ringHomEqSupport ψ (d i)) * (x * κ (d i)) = P x := ⟨AddMonoidHom.mk'
    (fun x => ∑ i, κ (w i • ringHomEqSupport ψ (d i)) * (x * κ (d i))) fun x y => by
    simp only [mul_add, add_mul, sum_add_distrib], fun _ => rfl⟩
  have colIdentityMemValuationSubring : ∀ x ∈ Λ, q ^ 4 • P x ∈ Λ := fun x m => by
    rw [← t.psImpl (P x), ← ex _ fun y p => ?_]
    · refine ArithmeticActionSpanBoundCondition _ 3 fun j => ?_
      convert SpanBoundArithmeticActionCondition _ (.inr (.inr ⟨j, rfl⟩)) x m using 2
      simp only [← hP, mul_sum, sum_mul, map_sum, trace_sum, k.mul (dBImpl _).1 (mul_mem cm.2 (dBImpl _).2), k.mul cm.2 (dBImpl _).2, mul_assoc,
        T1 (κ (d _))]
    have : ∑ i, κ (y * w i • ringHomEqSupport ψ (d i)) * (x * κ (d i)) = ∑ i, κ (w i • ringHomEqSupport ψ (d i)) * (x * κ (d i * y)) :=
      hd.symm.isNilpotentMemSubmodule (((LinearMap.mul ℚ R).compl₂ (LinearMap.mulLeft ℚ x)).compl₁₂ κ κ) (hLinearMapEqInfLeLeft y p)
    simpa only [Commute, SemiconjBy, ← hP, mul_sum, sum_mul, mul_assoc, k.mul (CardBoxCondition (f.mvPolynomialNeAeval y p).1) (dBImpl _).2,
      k.mul (dBImpl _).1 (CardBoxCondition (f.mvPolynomialNeAeval y p).1)] using this
  have hAddMemIdentity : g ∈ Λ := eg ▸ add_mem (one_mem _) (nsmul_mem hSInlInr _)
  have sg : star g = 1 + (q ^ 8 * N) • star u := by rw [eg, star_add, star_one, star_nsmul]
  have maxInProof_7 : ∀ x ∈ C₀, Commute (κ x) g := fun x p => by
    obtain ⟨-, -, j, hj⟩ := r.st _ (add_mem (mul_mem (colIdentityMemValuationSubring _ (r.st u hSInlInr).1) hAddMemIdentity) (nsmul_mem (mul_mem (colIdentityMemValuationSubring 1 (one_mem _)) hSInlInr) q))
    have := starStarMulEq r.existsSubalgebraIsAlgebraic r.pos (w := w) (k := fun i => κ (d i)) (k' := fun i => star g * κ (d i) * g) (N := q ^ 3 * N) (t := -j)
      (fun i => ⟨finsuppStrictBound i, (inlInProof_2 _ (hd.m i).1 (hd.m i).2).1, (inlInProof_2 _ (hd.m i).1 (hd.m i).2).2, by
        simp only [star_mul, star_star, mul_assoc, r.algebraMapIdentity_3 (star g), g2, mul_one, ← mul_assoc g, one_mul]⟩) (by
        have p1 := hP 1
        have p2 := congrArg (· * g) (hP (star g))
        simp only [map_smul, k.st (dBImpl _).1, one_mul, sum_mul, mul_assoc _ _ g] at p1 p2
        simp only [mul_assoc _ _ g, p1, p2, Int.cast_neg, ← hj, mul_neg, ← nsmul_eq_mul, ← map_nsmul tr, ← map_sub, ← map_neg]
        rw [sg, map_add, add_mul, show P 1 * g = P 1 + (q ^ 8 * N) • (P 1 * u) by
          rw [eg, mul_add, mul_one, mul_smul_comm]]
        simp only [smul_mul_assoc, map_nsmul P]
        congr 1
        module) (by simpa only [map_sum, k.mul (dBImpl _).2 (dBImpl _).1, map_smul, k.st (dBImpl _).1] using factorialBound _ (.inl (.inr rfl)) 1)
    rw [← hd.e x p, map_sum]
    refine Commute.sum_left _ _ _ fun i _ => map_smul κ _ _ ▸ Commute.smul_left ?_ _
    simpa only [← mul_assoc, g2, one_mul] using! (congrArg (g * ·) (this i)).symm
  have hLNonneg := mul_pos (pow_pos q0 8) inlInr_2
  have submoduleInProof_54 : ∀ {x}, Commute x g → Commute x u := fun h => xEqY_4 hLNonneg (by
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using h.eq)
  have valuationIdentity_15 : u * κ e = u := (sub_eq_zero.1 (xEqY_4 hLNonneg (by
    rwa [eg, add_mul, one_mul, smul_mul_assoc, add_eq_left, mul_one_sub, ← smul_zero (q ^ 8 * N)] at continuousLinearMapInProof))).symm
  have expBound_6 := ex u fun y p => by
    have h1 := submoduleInProof_54 (maxInProof_7 e ⟨eCImpl, show e * e * e = e by rw [e1, e1]⟩)
    have h2 := (submoduleInProof_54 (maxInProof_7 _ (hLinearMapEqInfLeLeft y p e ⟨eCImpl, show e * e * e = e by rw [e1, e1]⟩).1)).eq
    rwa [k.mul (CardBoxCondition (f.mvPolynomialNeAeval y p).1) (CardBoxCondition eCImpl), mul_assoc, h1.eq, valuationIdentity_15, ← k.mul (CardBoxCondition (f.mvPolynomialNeAeval y p).1) (CardBoxCondition eCImpl), ← (f.mvPolynomialNeAeval y p).2,
      k.mul (CardBoxCondition eCImpl) (CardBoxCondition (f.mvPolynomialNeAeval y p).1), ← mul_assoc, valuationIdentity_15] at h2
  have y1Impl : ∀ i j, (q ^ 4 • s u) i j ∈ O := fun i j => by
    simpa only [← expBound_6, Matrix.smul_apply, Matrix.sum_apply, smul_sum, smul_mul_smul_comm, ← pow_succ, smul_eq_mul] using!
      O.sum_mem (t := univ) fun l _ => mul_mem (SpanBoundArithmeticActionCondition _ (.inr (.inl ⟨l, rfl⟩)) u hSInlInr) (isAdicCompleteSpan (.inl l) i j)
  have y2 : ∀ i j, (q ^ 5 • (s u + grpOver (s u))) i j ∈ O := fun i j => by
    have : q • star ((q ^ 4 • s u) i j) ∈ O := by
      simpa only [← algebraMap_star_comm, ← map_nsmul] using! (r.st _ (y1Impl i j)).1
    simpa only [Matrix.smul_apply, Matrix.add_apply, smul_add, star_nsmul, smul_smul, ← pow_succ'] using!
      add_mem (nsmul_mem (y1Impl i j) q) this
  have botGt : a ∈ B a := Commute.refl a
  obtain ⟨l, hl⟩ := surjectiveMulVec (κ a) (k.surjectiveMulVec _ fun y p => (k.mul p botGt).symm.trans ((congrArg κ (Commute.symm p)).trans (k.mul botGt p)))
  have a1 : ∀ x, up Z a * s x = l • s x ∧ s x * up Z a = l • s x := fun x => by
    simp only [← (t.sl botGt x).1, ← (t.sl botGt x).2, ← hl, ← Algebra.commutes, ← Algebra.smul_def, map_smul, and_self]
  have a2 : ∀ x, up Z a * grpOver (s x) = -l • grpOver (s x) := fun x => by
    simpa only [map_mul, mapMatrixIdentity_4, grpOverEqStar, show star l = -l from inj (by
      rw [algebraMap_star_comm, map_neg, hl, ← k.st botGt, f.fx.as, map_neg])] using congrArg grpOver (a1 x).1
  have oneMemPow : ∀ x y, s x * grpOver (s y) = 0 := fun x y => by
    refine (((f.fx.detIdentity_2 a fun _ p => Commute.symm p).2 f.fx.a0).map (up Z)).mul_right_eq_zero.1 (xEqY_4 two_pos ?_)
    have := mul_assoc (s x) (up Z a) (grpOver (s y))
    rw [(a1 x).2, a2, smul_mul_assoc, mul_smul_comm, neg_smul] at this
    rw [← mul_assoc, (a1 x).1, smul_mul_assoc, two_smul, smul_zero, add_eq_zero_iff_eq_neg, ← this]
  have powBoundInProof : ∀ x y, grpOver (s x) * s y = 0 := fun x y => by simpa only [map_mul, grpOverIdentity_11, map_zero] using congrArg grpOver (oneMemPow x y)
  have mulBoundInProof : ∀ x, Commute (up Z a) (s x) := fun x => (a1 x).1.trans (a1 x).2.symm
  obtain ⟨x, hx⟩ : ∃ x, (q ^ 8 * N) • u = x := ⟨_, rfl⟩
  have m1 : (1 + s (star x)) * (1 + s x) = 1 := by
    have : star x + x + star x * x = 0 := by
      rw [eg, hx, star_add, star_one] at g1
      linear_combination (norm := noncomm_ring) g1
    have := congrArg s this
    rw [map_add, map_add, t.smImpl, map_zero] at this
    linear_combination (norm := noncomm_ring) this
  have d2 : (1 + grpOver (s x)).det = star (1 + s x).det := by
    rw [show 1 + grpOver (s x) = grpOver (1 + s x) by rw [map_add, map_one]]; exact ((starRingEnd Z).map_det _).symm
  have d1 : (1 + s x).det = 1 := by
    obtain ⟨z, m, h⟩ := matrixEqOne_11 y1Impl (q ^ 4 * N)
    rw [smul_smul, mul_right_comm, ← pow_add, ← map_nsmul, hx] at h
    obtain ⟨-, -, j, hj⟩ := r.st _ m
    refine inj ((starStarMulEq r.existsSubalgebraIsAlgebraic r.pos (w := fun _ : Unit => 1) (k := fun _ => algebraMap Z R 1) (N := q ^ 4 * N) (t := -j) (fun _ =>
      ⟨one_pos, (r.cenImpl _ fun _ => (Algebra.commutes _ _).symm).1, (r.cenImpl _ fun _ => (Algebra.commutes _ _).symm).1, by
        simp only [← algebraMap_star_comm, ← map_mul, ← d2]
        rw [← sk.det, map_add, sk.ackMembership, ← t.hStarEqGrpOver, ← det_mul, m1, det_one, star_one, one_mul]⟩) ?_ ?_ ()).symm)
    · simp only [h, univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, map_add, map_nsmul, hj, Int.cast_neg]
      push_cast; ring
    simpa only [univ_unique, sum_singleton, map_one, star_one, one_smul, one_mul, k.one] using factorialBound _ (.inl (.inl rfl)) 2
  have e3Impl : 1 + s x + grpOver (s x) = 1 + (q ^ 3 * N) • q ^ 5 • (s u + grpOver (s u)) := by
    simp only [← hx, map_nsmul]; module
  have rangeMeasure : s x * up Z e = s x := by rw [← (t.sl (CardBoxCondition eCImpl) x).2, ← hx, smul_mul_assoc, valuationIdentity_15]
  obtain ⟨h1, h2, h3, h4⟩ := f.pull (O := O) τ (fun z m => ⟨(isIntegral_algHom_iff (algebraMap Z R).toIntAlgHom inj).1 (r.st _ m).2.1,
    fun h => by_contra fun z0 => by
      obtain ⟨v, hvImpl⟩ := (r.cenImpl _ fun _ => (Algebra.commutes z _).symm).2 m ((map_ne_zero_iff _ inj).2 z0)
      obtain ⟨z', hz⟩ := surjectiveMulVec ↑v⁻¹ fun y => Commute.units_inv_right (hvImpl ▸ (Algebra.commutes z y).symm)
      simpa [h] using congrArg τ (inj (by rw [map_mul, hz, ← hvImpl, v.mul_inv, map_one]) : z * z' = 1)⟩)
    (y := (q ^ 2 * q' * N) • q ^ 5 • (s u + grpOver (s u))) rfl (by rw [e3Impl, smul_smul 3, pow_succ q 2]; congr 2; rw [hq]; ring)
    (fun i j => nsmul_mem (y2 i j) _) (oneMemPow x x) (a1 x).1 (a2 x) d1 (by rw [d2, d1, star_one]) (by
      have prodEqMul := congrArg grpOver m1
      simp only [map_mul, map_add, map_one] at prodEqMul
      rw [map_add, map_add, sk.ackMembership, ← t.hStarEqGrpOver, show ringHomEqSupport ψ (s x) = grpOver (s (star x)) by rw [t.hStarEqGrpOver, mapMatrixIdentity_11, grpOverIdentity_11]]
      linear_combination (norm := noncomm_ring) m1 + prodEqMul + oneMemPow (star x) x + powBoundInProof (star x) x) (by
      have := congrArg grpOver rangeMeasure
      rw [map_mul, mapMatrixIdentity_4] at this
      linear_combination (norm := noncomm_ring) -rangeMeasure - this) fun y p h => by
      have := sc (CardBoxCondition p) (hx ▸ (submoduleInProof_54 (maxInProof_7 y ⟨p, h⟩)).smul_right _ : Commute (κ y) x)
      exact ((Commute.one_right _).add_right this).add_right (by simpa only [mapMatrixIdentity_4] using this.map grpOver)
  have bG : grpOver (subringInProof_10 Ψ (1 + s x + grpOver (s x))) = subringInProof_10 Ψ (1 + s x + grpOver (s x)) := by
    rw [aevalIdentity_11, map_add, map_add, map_one, grpOverIdentity_11, add_right_comm]
  obtain ⟨y, hRLeY, maxInProof⟩ : ∃ y : M n Z, (∀ i j, y i j ∈ O) ∧ subringInProof_10 Ψ (1 + s x + grpOver (s x)) = 1 + (q ^ 2 * N) • y := by
    choose y hRLeY maxInProof using fun i => (hc2Impl i Z O (q ^ 3 * N) (fun j => (1 : M n Z) j.1 j.2) (fun j => (q ^ 5 • (s u + grpOver (s u))) j.1 j.2)
      fun j => ⟨O.matrix.one_mem j.1 j.2, y2 _ _⟩).2
    choose v hvImpl using fun i => (((dvd_prod_of_mem c₂ (mem_univ i)).mul_left c₁).mul_left 3).trans natDegreeBound
    refine ⟨of fun i j => v (i, j) • y (i, j), fun i j => nsmul_mem (hRLeY _) _, ?_⟩
    rw [e3Impl]
    nth_rw 2 [← f.ackMembership]
    ext i j
    refine xEqY_4 (c2 (i, j)) ((maxInProof (i, j)).trans ?_)
    rw [Matrix.add_apply, smul_add, Matrix.smul_apply, of_apply, smul_smul, smul_smul, mul_right_comm (c₂ _), ← hvImpl, ← mul_assoc, ← pow_succ']
    rfl
  generalize subringInProof_10 Ψ (1 + s x + grpOver (s x)) = G at h1 h2 h3 h4 bG maxInProof
  have aG := h3 a ofRealIdentity_2
  have p1 : π 1 = 1 := by rw [← map_one (up Z), t.pu (one_mem _), k.one]
  have monoMvPolynomial : star (π G) = π (ringHomEqSupport ψ G) := by rw [← t.hGrpOverEqStar aG, bG]
  refine ⟨π G, q ^ 2 • π y, ?_, by rw [maxInProof, map_add, p1, map_nsmul, smul_smul, mul_comm], by
    rw [monoMvPolynomial, ← t.pm (sk.mvPolynomialNeAeval (by rw [algebraMapDetEq, f.fx.as, map_neg]) aG), h2, p1], ?_, fun y p => ?_, fun j W h y p => ?_⟩
  · rw [← hc.traceEqX (X := y) fun z p => xEqY_4 (mul_pos (pow_pos q0 2) inlInr_2) (by
      simpa only [maxInProof, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using (h3 z (f.mvPolynomialNeAeval z p).1).symm.eq)]
    refine ArithmeticActionSpanBoundCondition _ 1 fun i => ?_
    simpa only [pow_one, trace, diag_apply, mul_apply, smul_sum, smul_mul_assoc] using!
      O.sum_mem (t := univ) fun j _ => O.sum_mem (t := univ) fun l _ => mul_mem (isAdicCompleteSpan (.inr i) j l) (hRLeY l j)
  · have : π (grpOver (s x) * up Z e) = 0 := by rw [← one_mul (π _), ← t.psImpl 1, ← t.pm (mulBoundInProof 1), ← mul_assoc, oneMemPow, zero_mul, map_zero]
    rw [← t.pu (CardBoxCondition eCImpl), ← t.pm aG, h1, add_mul, map_add, this, add_zero, t.pm ((Commute.one_right _).add_right (mulBoundInProof x)), map_add, p1,
      t.psImpl, eg, hx]
  · rw [← t.pu (CardBoxCondition p), Commute, SemiconjBy, ← t.pm aG, ← t.pm (Commute.map (CardBoxCondition p) (up Z)), (h3 y p).eq]
  obtain ⟨z, v, hvImpl, ez⟩ := h4 j y p
  have hBp := congrArg grpOver ez
  simp only [map_mul, mapMatrixIdentity_11, bG, mapMatrixIdentity_4, map_sum, grpOverEqStar] at hBp
  refine (W.smul_mem_iff (two_ne_zero (α := ℚ))).1 ?_
  rw [monoMvPolynomial, ← t.pu (UniformBoundsImpl j y p), ← t.pm aG, ← t.pm (aG.mul_right (Commute.map (UniformBoundsImpl j y p) (up Z))), two_smul, ← map_add,
    congrArg₂ (· + ·) ez hBp, ← sum_add_distrib, map_sum]
  exact sum_mem fun i _ => by simpa only [← add_smul, map_smul, t.pu (UniformBoundsImpl j _ (hvImpl i)), ← algebraMap_star_comm, ← map_add,
    ← Algebra.smul_def] using h _ (fun _ => (Algebra.commutes (z i) _).symm) _ (hvImpl i)

end PureShimura.MulLeftRightNsmulMemTheory
