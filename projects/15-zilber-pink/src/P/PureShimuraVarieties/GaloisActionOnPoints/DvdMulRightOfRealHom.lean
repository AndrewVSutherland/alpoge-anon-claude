import P.PureShimuraVarieties.GaloisActionOnPoints.TransitionMap
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.TendstoUniformlyOnHasSum

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.subgroupInProof_12
open Matrix Complex Filter Topology PureShimura.GaloisActionOnPoints.Ab
open AutomorphicForms (adjoinEqA)
open AutomorphicForms.P (arithmeticActionMembership arithmeticActionIdentity)
open MonodromyFramework.AlgImpl (canonicalHeightsMulNonneg)
variable {D : Dt} {K : HasDerivAtCondition D} (H : filterInProof_5) (lv : F.CanonicalHeightsImpl) (ixImpl : mvPolynomialInProof_2.OneCardCondition) (bs : BSImpl) {k w r N M : ℕ} {x y : MatrixMvPolynomialCondition D.n ℝ} {c d : numberFieldHeight D}
  {β γ : memPts D.n} {e : FlipCondition D.n ℝ} {θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} {a a' g : FlipCondition D.n ℚ} {f f' : DerivationMatrixCondition D}

theorem subMembershipLePow (v : M ∣ N) : D.subMembership N ≤ D.subMembership M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 v).trans (h.2 i j)⟩
theorem subringInProof_174 (v : M ∣ N) (m : D.subringInProof_4 M w f) : D.subringInProof_4 N w f := ⟨m.1, fun γ h => m.2 γ (subMembershipLePow v h)⟩
theorem mulIdentity_35 (β γ : memPts D.n) : algebraMapIffMul (β * γ) = algebraMapIffMul β * algebraMapIffMul γ := L.idealIdentityIdentity_2 β γ
def TwoNegPosLieSubalgebraData (K : HasDerivAtCondition D) (k : ℕ) (θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) (c : numberFieldHeight D) (N : ℕ) (d : numberFieldHeight D) : Prop := d.σ = c.σ ∧ K.idealInProof_4 d k θ θ ∧
  ∀ w f f', k ∣ w → CardMonoCondition D w f → D.subringInProof_4 N w f' → K.J c w f f' → K.J d w f f'
def InlCondition (K : HasDerivAtCondition D) (k : ℕ) (c : numberFieldHeight D) (N : ℕ) (g a : FlipCondition D.n ℚ) : Prop := SubsemiringDepSubringCondition D a ∧
  ∀ w f f', k ∣ w → CardMonoCondition D w f → D.subringInProof_4 N w f' → K.J c w f f' → K.J c w (idealInProof D (matrixInProof_4 g) w f) (idealInProof D (matrixInProof_4 a) w f')
theorem InlCondition.le (v : M ∣ N) (h : InlCondition K k c N g a) : InlCondition K k c M g a := ⟨h.1, fun w f f' p q m => h.2 w f f' p q (subringInProof_174 v m)⟩

theorem inj (subIdentity_4 : SubmoduleSpanCondition_4 D e) (q : SubsemiringDepSubringCondition D a) (q' : SubsemiringDepSubringCondition D a') (h : e.map ofReal * idealEqFinrank D a = e.map ofReal * idealEqFinrank D a') : a = a' := by
  replace h : e * matrixInProof_4 a = e * matrixInProof_4 a' := Matrix.map_injective ofReal_injective
    ((Matrix.map_mul (f := ofRealHom)).trans (h.trans (Matrix.map_mul (f := ofRealHom)).symm))
  refine Matrix.map_injective (Rat.cast_injective (α := ℝ)) (Matrix.ext fun i j => ?_)
  obtain ⟨u, hu⟩ : ∃ u, u = matrixInProof_4 a *ᵥ isAdicCompleteIdeal (Pi.single j 1) - matrixInProof_4 a' *ᵥ isAdicCompleteIdeal (Pi.single j 1) := ⟨_, rfl⟩
  have z : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ u = 0 := fun y hy => by
    have := (subIdentity_4.2 u).2 y hy
    rwa [show e *ᵥ u = 0 by rw [hu, mulVec_sub, mulVec_mulVec, mulVec_mulVec, h, sub_self], sub_zero] at this
  have submoduleEqM : u = isAdicCompleteIdeal (a *ᵥ Pi.single j 1 - a' *ᵥ Pi.single j 1) := by
    rw [hu, L.matrixIdentity_8, L.matrixIdentity_8]
    exact funext fun _ => (Rat.cast_sub _ _).symm
  have key : ∀ b, SubsemiringDepSubringCondition D b → ∀ v, (matrixInProof_4 b *ᵥ v) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ u = v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ u := fun b p v => by
    have : matrixInProof_4 b *ᵥ u = u := by rw [submoduleEqM, L.matrixIdentity_8, p.2 _ (submoduleEqM ▸ z)]
    conv_rhs => rw [← L.MvPolynomialIsHomogeneousCondition.isKillingDistinct (GaloisActionOnPoints.K.comapIdentity_6 p.1).1.2 (GaloisActionOnPoints.K.matrixEqOne_35 p.1), ← mulVec_mulVec, this, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose]
  have u0 : u = 0 := by_contra fun n => (D.mem.2.dotProduct_mulVec_pos n).ne' (by
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, z _ AutomorphicForms.P.mvPolynomialEqSum,
      mulVec_zero, smul_zero, add_zero, dotProduct_neg, neg_eq_zero]
    nth_rw 1 [hu]
    rw [sub_dotProduct, key a q, key a' q', sub_self])
  have := congrFun (submoduleEqM.symm.trans u0) i
  simpa [isAdicCompleteIdeal, sub_eq_zero] using this

include H
theorem arithmeticActionIffSubring (m : γ ∈ D.subMembership N) (hy : y ∈ D.X) :
    f (arithmeticAction γ y) = D.castGt (adjoinEqA D γ) y ^ w * f y ↔ AutomorphicForms.idealInProof D γ w f y = f y :=
  (mul_comm (f y) _ ▸ div_eq_iff (pow_ne_zero w (AutomorphicForms.P.valuationSubringValuation H.cn (canonicalHeightsMulNonneg m) hy).1)).symm
theorem idealIdentity_143 (q : SubsemiringDepSubringCondition D a') (hx : x ∈ D.X) : idealInProof D (matrixInProof_4 a') w (idealInProof D (matrixInProof_4 a) w f) x = idealInProof D (matrixInProof_4 (a * a')) w f x := by
  rw [GaloisActionOnPoints.K.idealIdentity_13 H.cn _ (aevalMemSubmodule H q) hx, L.mulIdentity_4]
theorem intermediateFieldEqTop_5 (q : SubsemiringDepSubringCondition D a) (q' : SubsemiringDepSubringCondition D a') : SubsemiringDepSubringCondition D (a * a') := ((H.el D).2.1 a q).2.2.1 a' q'
include ixImpl in
theorem subMembershipInlInr (inlInr_2 : 0 < N) (m : D.subringInProof_4 N w f) : CardMonoCondition D w f := by
  obtain ⟨Δ, a1, a2, a3⟩ := GaloisActionOnPoints.K.submoduleZModEqAlg (Γ := D.subMembership N) (Λ := D.subMembership 3) fun z => ((ixImpl D).1 _ inlInr_2).2.index_ne_zero
    (Subgroup.relIndex_eq_zero_of_le_right ((ixImpl D).1 3 three_pos).1 z)
  refine ⟨m.1, (a1.image fun γ (y : D.X) => AutomorphicForms.idealInProof D γ w f y).subset ?_⟩
  rintro _ ⟨γ, b, rfl⟩
  obtain ⟨δ, b1Impl, b2Impl⟩ := a3 γ b
  refine ⟨δ, b1Impl, funext fun y => (subringIdentity_25 (fun x hx => (arithmeticActionIffSubring H b2Impl hx).1 (m.2 _ b2Impl x hx)) (a2 b1Impl) y.2).symm.trans ?_⟩
  rw [mulEqAdd_3 H.cn (a2 b1Impl) y.2, inv_mul_cancel_right]
include lv
theorem subMembershipMembership_7 {r : ℕ} {ξ η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (B : BsImpl N w η) (v : 3 ∣ N) (s : d.σ = c.σ) (p : d.y = c.y) (evalInProof : K.idealInProof_4 c w ξ η)
    (jd : K.idealInProof_4 d w ξ η) (m : β ∈ D.subMembership 3) (z : d.y' = arithmeticAction β c.y') : β ∈ D.subMembership N := by
  obtain ⟨⟨_, b, -⟩, -⟩ := B
  have s0 := pow_ne_zero w d.ok.2.2.2.1
  obtain ⟨γ, n, t⟩ := (b.sep _ c.ok.2.1 _ d.ok.2.1).1 ⟨c.s ^ w / d.s ^ w, div_ne_zero (pow_ne_zero w c.ok.2.2.2.1) s0,
    funext fun i => mul_left_cancel₀ s0 (by
      rw [← (fIff H (jd i)).2.2.1, s, p, (fIff H (evalInProof i)).2.2.1, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ s0])⟩
  have := AutomorphicForms.P.vEqAlgebraicIndependent lv dvd_rfl c.ok.2.1 ⟨β⁻¹ * γ, mul_mem (inv_mem m) (subMembershipLePow v n)⟩ (by rw [arithmeticActionIdentity, ← t, z, arithmeticActionIdentity_2])
  rwa [inv_mul_eq_one.1 (congrArg Subtype.val this)]

variable (B : BsImpl 3 k θ) (subIdentity_4 : SubmoduleSpanCondition_4 D e)
include B
include ixImpl K in
theorem existsSubringIdeal (q : SubsemiringDepSubringCondition D a) (inlInr_2 : 0 < N) : ∃ d, 0 < d ∧ ∀ w f, k ∣ w → D.subringInProof_4 N w f → D.subringInProof_4 (N * d) w (idealInProof D (matrixInProof_4 a) w f) := by
  obtain ⟨d, d0, h⟩ := GaloisActionOnPoints.K.conj H.cn lv q.1
  refine ⟨d, d0, fun w f v m => ⟨(idealGt (K := K) H B v (subMembershipInlInr H ixImpl inlInr_2 m) q).1, fun γ n y hy => (arithmeticActionIffSubring H n hy).2 ?_⟩⟩
  obtain ⟨β, b, z⟩ := h N γ n
  rw [GaloisActionOnPoints.K.subringEqIdeal, GaloisActionOnPoints.K.idealIdentity_13 H.cn _ (GaloisActionOnPoints.K.idealIdentity_7 H.cn n) hy, ← z, ← GaloisActionOnPoints.K.idealIdentity_13 H.cn _ (aevalMemSubmodule H q) hy, ← GaloisActionOnPoints.K.subringEqIdeal]
  exact congrArg (· / _) ((arithmeticActionIffSubring H b ((aevalMemSubmodule H q).2 y hy)).1 (m.2 β b _ ((aevalMemSubmodule H q).2 y hy)))
include subIdentity_4
include K in
theorem derivativeNotMemQ (c : numberFieldHeight D) (q : SubsemiringDepSubringCondition D a) (q' : SubsemiringDepSubringCondition D a') (hx : x ∈ D.X)
    (h : ∀ i, idealInProof D (matrixInProof_4 a) k (θ · i) =ᶠ[𝓝[D.X] x] idealInProof D (matrixInProof_4 a') k (θ · i)) : ∃ β ∈ D.subMembership 3, a = algebraMapIffMul β * a' ∧
      ∀ N w r (η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ), BsImpl N w η → 3 ∣ N →
        (∀ i, idealInProof D (matrixInProof_4 a) w (η · i) =ᶠ[𝓝[D.X] x] idealInProof D (matrixInProof_4 a') w (η · i)) → β ∈ D.subMembership N := by
  obtain ⟨m, m1, prodEqMul, -, modelInProof, -, modelInProof_3⟩ := matrixEqExp K H c q hx
  obtain ⟨n, n1, n2Impl, -, powBoundInProof_3, -, mulLePow_4⟩ := matrixEqExp K H c q' hx
  have p : ∀ w f, f ∈ D.castGtDet → idealInProof D (matrixInProof_4 a) w f =ᶠ[𝓝[D.X] x] idealInProof D (matrixInProof_4 a') w f →
      K.J n w (idealInProof D (matrixInProof_4 a') w f) f ∧ K.J m w (idealInProof D (matrixInProof_4 a') w f) f := fun w f z y => ⟨mulLePow_4 w f (differentiableAtGtTop H z ((aevalMemSubmodule H q').2 x hx)),
    (iffSubMembershipSubring K H.matrixIdentityEqToP (modelInProof_3 w f (differentiableAtGtTop H z ((aevalMemSubmodule H q).2 x hx)))).2 (prodEqMul ▸ y)⟩
  obtain ⟨β, b1Impl, b2Impl, b3Impl, -⟩ := subringIff_16 H B subIdentity_4 (η := idealMatrix D a' k θ) (fun i => (p _ _ (B.2.2.1 i).1 (h i)).1) (m1.trans n1.symm)
    (prodEqMul.trans n2Impl.symm) fun i => (p _ _ (B.2.2.1 i).1 (h i)).2
  have q2Impl := intermediateFieldEqTop_5 H (subringMatrix_11 H b1Impl) q'
  exact ⟨β, b1Impl, inj subIdentity_4 q q2Impl (by rw [← ofRealIdentity_5 K H c subIdentity_4 q, ← ofRealIdentity_5 K H c subIdentity_4 q2Impl, castEqMatrix, matrixMatrixEq_3, ← modelInProof, ← powBoundInProof_3, b3Impl n1]),
    fun N w r η C v h => subMembershipMembership_7 H lv (ξ := idealMatrix D a' w η) C v (m1.trans n1.symm) (prodEqMul.trans n2Impl.symm)
      (fun i => (p _ _ (C.2.2.1 i).1 (h i)).1) (fun i => (p _ _ (C.2.2.1 i).1 (h i)).2) b1Impl b2Impl⟩
include bs ixImpl
variable (evalInProof : K.idealInProof_4 c k θ θ) (t : inrIdentitySubmodule c.σ (K.idealInProof_4 · k θ θ)) (inlInr_2 : 0 < N) (v : 3 ∣ N)
include evalInProof t inlInr_2 v
theorem totalDegreeEqAeval_2 (q : SubsemiringDepSubringCondition D a) (q' : SubsemiringDepSubringCondition D a') (h : ∀ w f f', k ∣ w → CardMonoCondition D w f → D.subringInProof_4 N w f' → K.J c w f f' →
    ∃ F, K.J d w F (idealInProof D (matrixInProof_4 a) w f') ∧ K.J d w F (idealInProof D (matrixInProof_4 a') w f')) : ∃ β ∈ D.subMembership N, a = algebraMapIffMul β * a' := by
  have p : ∀ w f', k ∣ w → D.subringInProof_4 N w f' → idealInProof D (matrixInProof_4 a) w f' =ᶠ[𝓝[D.X] d.y'] idealInProof D (matrixInProof_4 a') w f' := fun w f' u m => by
    obtain ⟨f, z, -⟩ := transitionMapImpl H B evalInProof t (ι := Unit) (fun _ => u) fun _ => subMembershipInlInr H ixImpl inlInr_2 m
    obtain ⟨F, j, j'⟩ := h w _ f' u (z ()).1 m (z ()).2
    exact ((fIff H j).2.2.2 _).1 j'
  obtain ⟨β, -, b, z⟩ := derivativeNotMemQ (K := K) H lv B subIdentity_4 c q q' d.ok.2.1 fun i => p _ _ dvd_rfl (subringInProof_174 v (B.2.2.1 i))
  obtain ⟨j, r, η, C⟩ := bs D N k inlInr_2 v B.2.1
  exact ⟨β, z _ _ _ η C v fun i => p _ _ (dvd_mul_right k j) (C.2.2.1 i), b⟩
theorem aEqMul_3 (h : InlCondition K k c N g a) (h' : InlCondition K k c N g a') : ∃ β ∈ D.subMembership N, a = algebraMapIffMul β * a' :=
  totalDegreeEqAeval_2 H lv ixImpl bs B subIdentity_4 evalInProof t inlInr_2 v h.1 h'.1 fun w f f' p q m j => ⟨_, h.2 w f f' p q m j, h'.2 w f f' p q m j⟩
theorem aevalIff_3 (hx : x ∈ D.X) : (∃ d, TwoNegPosLieSubalgebraData K k θ c N d ∧ d.y = x) ∧ ∃ d, TwoNegPosLieSubalgebraData K k θ c N d ∧ d.y' = x := by
  obtain ⟨j, r, η, C⟩ := bs D N k inlInr_2 v B.2.1
  have R := fun i => subMembershipInlInr H ixImpl inlInr_2 (C.2.2.1 i)
  obtain ⟨ξ, x1, x2Impl⟩ := transitionMapImpl H B evalInProof t (fun _ => dvd_mul_right k j) R
  have key : ∀ d : numberFieldHeight D, d.σ = c.σ → K.idealInProof_4 d k θ θ → (∀ i, K.J d (k * j) (ξ i) (η · i)) → TwoNegPosLieSubalgebraData K k θ c N d :=
    fun d s jd p => ⟨s, jd, fun w f f' u m m' J => by
      obtain ⟨F, f1, f2⟩ := transitionMapImpl H B evalInProof t (w := fun o : Option (Fin r) => o.elim w fun _ => k * j)
        (f' := fun o => o.elim f' fun i => (η · i)) (Option.forall.2 ⟨u, fun _ => dvd_mul_right k j⟩)
        (Option.forall.2 ⟨subMembershipInlInr H ixImpl inlInr_2 m', R⟩)
      obtain ⟨d', d1, d2, d3, mulLePow⟩ := f2 _ d.ok.1
      obtain ⟨β, b1Impl, b2Impl, -, b4Impl⟩ := subringIff_16 H B subIdentity_4 d3 (s.trans d1.symm) d2.symm jd
      have b := subMembershipMembership_7 H lv (ξ := fun y i => ξ i y) C v (s.trans d1.symm) d2.symm (fun i => eventuallyMemNhdsWithinMono H (mulLePow (some i)) (isPreconnectedConnectedComponentIn H
        (f1 _).1.1 (x1 i).1.1 c.ok.1 ((iffSubMembershipSubring K H.matrixIdentityEqToP (f1 (some i)).2).1 (x1 i).2)) fun _ _ => rfl) p b1Impl b2Impl
      exact (b4Impl w f f' u).2 (eventuallyMemNhdsWithinMono H (mulLePow none) (isPreconnectedConnectedComponentIn H (f1 _).1.1 m.1 c.ok.1 ((iffSubMembershipSubring K H.matrixIdentityEqToP (f1 none).2).1 J))
        fun y hy => ((arithmeticActionIffSubring H b hy).1 (m'.2 β b y hy)).symm)⟩
  obtain ⟨η', y1Impl, y2⟩ := up H B evalInProof (fun x hx => (t x hx).2) (fun _ => dvd_mul_right k j) fun i => (x1 i).1
  exact ⟨(x2Impl x hx).imp fun d h => ⟨key d h.1 h.2.2.1 h.2.2.2, h.2.1⟩, (y2 x hx).imp fun d h => ⟨key d h.1.1 h.1.2.2 fun i =>
    eventuallyMemNhdsWithinMono H (h.2 i) (fun _ _ => rfl) (isPreconnectedConnectedComponentIn H (y1Impl i).1.1 (R i).1 c.ok.2.1 (((fIff H (y1Impl i).2).2.2.2 _).1 (x1 i).2)), h.1.2.1⟩⟩

omit B subIdentity_4 evalInProof t inlInr_2 v in
theorem hk0Impl (existsCastSubmatrix : PlaceMaxPrimeCondition) : SubgroupSubsemiringDepCondition := by
  intro D K k r θ B e c subIdentity_4 he evalInProof t
  classical
  have ex : ∀ N g, ∃ a, SubsemiringDepSubringCondition D g → SubsemiringDepSubringCondition D a ∧ (0 < N → 3 ∣ N → InlCondition K k c N g a) := fun N g => by
    by_cases h : SubsemiringDepSubringCondition D g ∧ 0 < N ∧ 3 ∣ N
    · obtain ⟨d, ⟨d1, d2, d3⟩, mulLePow⟩ := (aevalIff_3 H lv ixImpl bs B subIdentity_4 evalInProof t h.2.1 h.2.2 ((aevalMemSubmodule H h.1).2 _ c.ok.1)).1
      obtain ⟨a, q, -, -, p⟩ := (existsCastSubmatrix D K k r θ B e c subIdentity_4 he evalInProof t).2 g d h.1 d1 mulLePow d2
      exact ⟨a, fun _ => ⟨q, fun _ _ => ⟨q, by
        rintro _ f f' ⟨j, rfl⟩ m m' J
        exact p j f f' (d3 _ f f' (dvd_mul_right k j) m m' J)⟩⟩⟩
    · exact ⟨g, fun q => ⟨q, fun a b => (h ⟨q, a, b⟩).elim⟩⟩
  choose ν hν using ex
  have U := fun N g a a' (inlInr_2 : 0 < N) (v : 3 ∣ N) => aEqMul_3 (g := g) (a := a) (a' := a') H lv ixImpl bs B subIdentity_4 evalInProof t inlInr_2 v
  refine ⟨ν, ⟨fun N g q => ⟨(hν N g q).1, fun N' inlInr_2 v u => U N g _ _ (Nat.pos_of_dvd_of_pos u inlInr_2) v
      (((hν N' g q).2 inlInr_2 (v.trans u)).le u) ((hν N g q).2 (Nat.pos_of_dvd_of_pos u inlInr_2) v)⟩, fun N g g' inlInr_2 v q q' => ?_,
    fun N inlInr_2 v γ m => ⟨?_, ?_⟩, fun δ p hp q z => ?_⟩,
    fun N j f f' g inlInr_2 v q => ((hν N g q).2 inlInr_2 v).2 _ f f' (dvd_mul_right k j)⟩
  · obtain ⟨d, d0, h⟩ := existsSubringIdeal (K := K) H lv ixImpl B (hν N g q).1 inlInr_2
    refine ⟨_, mul_pos inlInr_2 d0, dvd_mul_right N d, fun M M0 u => ?_⟩
    have p := (hν M g' q').2 M0 ((v.mul_right d).trans u)
    simp only [mul_assoc]
    exact U N _ _ _ inlInr_2 v ((hν N _ (intermediateFieldEqTop_5 H q q')).2 inlInr_2 v) ⟨intermediateFieldEqTop_5 H (hν N g q).1 p.1, fun w f f' s m m' J =>
      eventuallyMemNhdsWithinMono H (p.2 w _ _ s (idealGt (K := K) H B s m q) (subringInProof_174 u (h w f' s m')) (((hν N g q).2 inlInr_2 v).2 w f f' s m m' J))
        (fun _ => idealIdentity_143 H q') fun _ => idealIdentity_143 H p.1⟩
  · have p := (hν N _ (subringMatrix_11 H m)).2 inlInr_2 v
    have s : ∀ i, ∀ x ∈ D.X, idealInProof D (matrixInProof_4 (algebraMapIffMul γ)) k (θ · i) x = θ x i := fun i x hx => by rw [idealEqSubring, subringIdentity_5 H.cn (B.2.2.1 i) m hx]
    obtain ⟨β, b, z, -⟩ := derivativeNotMemQ (K := K) H lv B subIdentity_4 c p.1 (subringMatrix_11 H m) c.ok.2.1 fun i => ((fIff H (p.2 _ _ _ dvd_rfl (finiteSingletonSubset H B i)
      (subringInProof_174 v (B.2.2.1 i)) (evalInProof i))).2.2.2 _).1 (eventuallyMemNhdsWithinMono H (evalInProof i) (fun x hx => (s i x hx).symm) fun x hx => (s i x hx).symm)
    exact ⟨_, mul_mem b m, z.trans (mulIdentity_35 β γ).symm⟩
  · obtain ⟨u, u1, -, wittVector, -, hNLeT_2⟩ := post K H c (subringMatrix_11 H m)
    obtain ⟨d, ⟨d1, d2, d3⟩, mulLePow⟩ := (aevalIff_3 H lv ixImpl bs B subIdentity_4 evalInProof t inlInr_2 v u.ok.2.1).2
    obtain ⟨-, β, b, -, -, p⟩ := H.un D K k r θ B e u d θ subIdentity_4 (fun i => (hNLeT_2 _ _ _ (B.2.2.1 i).1).2 (eventuallyMemNhdsWithinMono H (evalInProof i)
      (fun _ _ => rfl) fun x hx => by rw [idealEqSubring, subringIdentity_5 H.cn (B.2.2.1 i) m hx])) (d1.trans u1.symm) mulLePow d2
    simp only [mulIdentity_35]
    refine ⟨β, b, U N _ _ _ inlInr_2 v ((hν N _ (subringMatrix_11 H b)).2 inlInr_2 v) ⟨subringMatrix_11 H m, ?_⟩⟩
    rintro _ f f' ⟨j, rfl⟩ n n' J
    exact (hNLeT_2 _ _ _ n'.1).1 (idealEqSubring (γ := β) ▸ (p j f f').1 (d3 _ f f' (dvd_mul_right k j) n n' J))
  obtain ⟨d, d1, rfl, d3⟩ := (t p hp).1
  have heImpl : ∀ i j, d.σ (e i j) = e i j := d1 ▸ he
  obtain ⟨δ', q', -, p1, p2⟩ := (existsCastSubmatrix D K k r θ B e d subIdentity_4 heImpl d3 (d1 ▸ t)).2 δ d q rfl z.symm d3
  have ch := (H.epImpl D e subIdentity_4).2.2.1 d heImpl
  refine ⟨δ', d.h, q', d.ok.2.2.1, ch, ?_, fun N inlInr_2 v => ?_⟩
  · rw [show (e * matrixInProof_4 δ').map ofReal = e.map ofReal * idealEqFinrank D δ' from Matrix.map_mul (f := ofRealHom),
      show (e * matrixInProof_4 δ).map ofReal = e.map ofReal * idealEqFinrank D δ from Matrix.map_mul (f := ofRealHom), ← ofRealIdentity_5 K H c subIdentity_4 q, ← ofRealIdentity_5 K H c subIdentity_4 q',
      mul_assoc, ← ch, ← mul_assoc, p1, mul_assoc]
  have p := (hν N δ q).2 inlInr_2 v
  obtain ⟨n, n0, h⟩ := existsSubringIdeal (K := K) H lv ixImpl B p.1 inlInr_2
  obtain ⟨d', ⟨e1, e2, e3Impl⟩, e4⟩ := (aevalIff_3 H lv ixImpl bs B subIdentity_4 evalInProof t (mul_pos inlInr_2 n0) (v.mul_right n) hp).1
  obtain ⟨κ, k1Impl, -, -, k2Impl⟩ := subringIff_16 H B subIdentity_4 d3 (e1.trans d1.symm) e4 e2
  have k3 := subringMatrix_11 H k1Impl
  obtain ⟨β, b, y⟩ := totalDegreeEqAeval_2 (d := d) H lv ixImpl bs B subIdentity_4 evalInProof t inlInr_2 v (intermediateFieldEqTop_5 H p.1 k3) (intermediateFieldEqTop_5 H k3 q') fun w f f' s m m' J =>
    ⟨idealInProof D (matrixInProof_4 δ) w f, eventuallyMemNhdsWithinMono H ((k2Impl _ _ _ s).1 (e3Impl _ _ _ s (idealGt (K := K) H B s m q) (h w f' s m') (p.2 w f f' s m m' J)))
      (fun _ _ => rfl) fun x hx => by rw [← idealEqSubring, idealIdentity_143 H k3 hx], by
      obtain ⟨j, rfl⟩ := id s
      exact eventuallyMemNhdsWithinMono H (p2 j _ _ ((k2Impl _ _ _ s).1 (e3Impl _ _ _ s m (subringInProof_174 (dvd_mul_right N n) m') J))) (fun _ _ => rfl)
        fun x hx => by rw [← idealEqSubring, idealIdentity_143 H q' hx]⟩
  exact ⟨κ, k1Impl, β, b, by rw [mulIdentity_35, mul_assoc (algebraMapIffMul β), ← y, mul_assoc, show algebraMapIffMul κ * algebraMapIffMul κ⁻¹ = 1 from (L.idealIdentityIdentity κ).1, mul_one]⟩

omit H B subIdentity_4 evalInProof t inlInr_2 v in
theorem hk2Impl (cn : AutomorphicForms.BasisAevalIdentityCondition) (ofRealIdentity : ToRCondition) (matrixIdentityEqToP : LamBijectiveCondition) (epImpl : OfRealCondition) (it : DifferentiableAnalyticOnNhdCondition) (rk : ProConditionIdealCondition) (un : MatrixIsNilpotentCondition) (natDegreeEqQ : ProConditionSubmoduleCondition) (fromBlocksIdentity : ContractibleSpaceIsPreconnected) (el : IsAlgebraicSubDepCondition)
    (existsCastSubmatrix : PlaceMaxPrimeCondition) : SubgroupSubsemiringDepCondition := hk0Impl ⟨cn, ofRealIdentity, matrixIdentityEqToP, epImpl, it, rk, un, natDegreeEqQ, fromBlocksIdentity, el⟩ lv ixImpl bs existsCastSubmatrix

end PureShimura.GaloisActionOnPoints.subgroupInProof_12
