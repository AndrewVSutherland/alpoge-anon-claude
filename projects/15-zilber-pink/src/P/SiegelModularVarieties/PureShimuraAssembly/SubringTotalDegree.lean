import P.PureShimuraVarieties.HermitianSymmetricDomains.EigenspaceFlat
import P.SiegelThetaBounds.ThetaMapImages.BasNatCastMem
import P.PureShimuraVarieties.DerivativeEstimates.BijMulVecMulVec
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.SiegelThetaBounds.ThetaNullValues.MemNonunitsIffOrValuationSubring

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeWronskians.BallEncardCondition
open Matrix Complex MvPolynomial PureShimura.Dt PureShimura.H PureShimura.H.PowFstPowSndTheory PureShimura.H.SubringClassBasTheory PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P
open SiegelModularVarieties.IntegralClosureBounds (mvPolynomialInProof_8)
open SiegelModularVarieties.IntegralClosureBounds.hMap_9 (PbImpl)
variable {n l : ℕ} {O : ValuationSubring ℂ} {A B : FlipCondition n ℂ} {D : Dt}

theorem aevalIdentity_45 {κ : Type} {j : ℕ} {p : Polynomial (MvPolynomial κ ℤ)} (h : IsHomogeneousIsNoetherianRing j p) {t t' : κ → ℂ} {s : ℂ} (e : ∀ i, t' i = s * t i)
    (y : ℂ) : p.eval₂ (mvPolynomialInProof_8 t') (s ^ j * y) = s ^ (j * p.natDegree) * p.eval₂ (mvPolynomialInProof_8 t) y := by
  obtain rfl : t' = s • t := _root_.funext e
  have ev : ∀ (t : κ → ℂ) f, mvPolynomialInProof_8 t f = eval t (MvPolynomial.map (Int.castRingHom ℂ) f) := fun t f => (eval_map _ _ _).symm
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [ev, ev, SiegelModularVarieties.InrInlCondition.mvPolynomialIdentity_13 ((h i).map _), l, Nat.add_sub_cancel_left]
  ring
theorem matrixIdentity_5 (a : ∀ i j, A i j ∈ O) (b : ∀ i j, O.valuation (B i j) < 1) :
    (∀ i j, O.valuation ((A * B) i j) < 1) ∧ ∀ i j, O.valuation ((B * A) i j) < 1 := by
  have k := fun i j i' j' => (map_mul O.valuation _ _).trans_lt (PureShimura.N.mulStrictBound ((O.valuation_le_one_iff _).2 (a i j)) (b i' j'))
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> rw [Matrix.mul_apply] <;> refine O.valuation.map_sum_lt one_ne_zero fun r _ => ?_
  exacts [k i r r j, mul_comm (A r j) _ ▸ k r j i r]
theorem maximalIdealIff (lp : l.Prime) (h : O.valuation (l : ℂ) < 1) (a : ℤ) : O.valuation (a : ℂ) < 1 ↔ (l : ℤ) ∣ a := by
  refine ⟨fun e => by_contra fun d => e.ne ?_, fun ⟨b, e⟩ => ?_⟩
  · have := SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.valuationEqOne_16 O h lp (mt Int.natCast_dvd.2 d)
    obtain ⟨c, rfl | rfl⟩ := a.eq_nat_or_neg <;> simpa using this
  · rw [e, Int.cast_mul, mul_comm, map_mul, Int.cast_natCast]
    exact PureShimura.N.mulStrictBound ((O.valuation_le_one_iff _).2 (intCast_mem O b)) h
theorem arithmeticActionEqMul_2 (cn : BasisAevalIdentityCondition) {γ : memPts D.n} (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (y : MatrixMvPolynomialCondition D.n ℝ) : D.natDegreeNeEval_2 (arithmeticAction γ y) = adjoinEqA D γ * D.natDegreeNeEval_2 y * adjoinEqA D γ⁻¹ := by
  have e : (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = adjoinEqA D γ := Matrix.ext fun _ _ => ofReal_intCast _
  have a : adjoinEqA D γ * D.ofRealIdentity_2 y = D.ofRealIdentity_2 (arithmeticAction γ y) * adjoinEqA D γ := by
    have := (AdelicGaloisAction.Ab.ofRealInProof_3 ((cn D).2.2.1 γ h).1).2 (comapIdentity y)
    rw [← e, Dt.ofRealIdentity_2, this]
    exact congrArg (fun x => ad D.L ℂ x * _) (_root_.funext fun i => (RingHom.map_mulVec ofRealHom _ y i).symm)
  have b : adjoinEqA D γ * D.natDegreeNeEval_2 y = D.natDegreeNeEval_2 (arithmeticAction γ y) * adjoinEqA D γ := by
    simp only [Dt.natDegreeNeEval_2, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, pow_two, ← mul_assoc, a]
    rw [mul_assoc _ (adjoinEqA D γ), a, mul_assoc]
  rw [b, mul_assoc, show adjoinEqA D γ * adjoinEqA D γ⁻¹ = 1 from (L.idealIdentityIdentity γ).1, mul_one]
theorem maximalIdealMembership {γ : memPts D.n} {g : FlipCondition D.n ℚ} {w s : FlipCondition D.n ℤ} {P : FlipCondition D.n ℂ} (u : IsUnit g.det) (e : g * algebraMapIffMul γ⁻¹ * countableAlgebraicNumbers w = countableAlgebraicNumbers s * (g * algebraMapIffMul γ⁻¹))
    (h : ∀ i j, O.valuation ((idealEqFinrank g * P : FlipCondition D.n ℂ) i j) < 1 ∧ ((1 - P) * idealEqFinrank g⁻¹ : FlipCondition D.n ℂ) i j ∈ O) (i j) :
    O.valuation (((1 - adjoinEqA D γ * P * adjoinEqA D γ⁻¹) * w.map (Int.cast : ℤ → ℂ) * (adjoinEqA D γ * P * adjoinEqA D γ⁻¹) : FlipCondition D.n ℂ) i j) < 1 := by
  have z : ∀ a : FlipCondition D.n ℤ, (Rat.castHom ℂ).mapMatrix (countableAlgebraicNumbers a) = a.map Int.cast := fun a => Matrix.ext fun _ _ => Rat.cast_intCast _
  have e' : idealEqFinrank g * adjoinEqA D γ⁻¹ * w.map Int.cast = s.map Int.cast * (idealEqFinrank g * adjoinEqA D γ⁻¹) := by
    have := congrArg (Rat.castHom ℂ).mapMatrix e
    rwa [map_mul, map_mul, map_mul, map_mul, z, z, show algebraMapIffMul γ⁻¹ = countableAlgebraicNumbers (γ⁻¹).1 from rfl, z] at this
  have g1 : idealEqFinrank g⁻¹ * idealEqFinrank g = 1 := (map_mul (Rat.castHom ℂ).mapMatrix _ _).symm.trans (by rw [nonsing_inv_mul g u, map_one])
  have g2 : adjoinEqA D γ * adjoinEqA D γ⁻¹ = 1 := (L.idealIdentityIdentity γ).1
  have continuousLinearMapInProof : adjoinEqA D γ⁻¹ * adjoinEqA D γ = 1 := (L.idealIdentityIdentity γ).2
  have : (1 - adjoinEqA D γ * P * adjoinEqA D γ⁻¹) * w.map (Int.cast : ℤ → ℂ) * (adjoinEqA D γ * P * adjoinEqA D γ⁻¹) =
      adjoinEqA D γ * ((1 - P) * idealEqFinrank g⁻¹ * (s.map Int.cast * (idealEqFinrank g * P * adjoinEqA D γ⁻¹))) := by
    have k : adjoinEqA D γ⁻¹ * w.map (Int.cast : ℤ → ℂ) * adjoinEqA D γ = idealEqFinrank g⁻¹ * s.map Int.cast * idealEqFinrank g := by
      rw [← one_mul (adjoinEqA D γ⁻¹), ← g1, mul_assoc (idealEqFinrank g⁻¹), mul_assoc (idealEqFinrank g⁻¹), e', mul_assoc, mul_assoc, mul_assoc, continuousLinearMapInProof, mul_one, mul_assoc]
    calc _ = adjoinEqA D γ * (1 - P) * (adjoinEqA D γ⁻¹ * w.map (Int.cast : ℤ → ℂ) * adjoinEqA D γ) * (P * adjoinEqA D γ⁻¹) := by
          nth_rewrite 1 [← g2]; noncomm_ring
      _ = _ := by rw [k]; simp only [mul_assoc]
  rw [this]
  exact (matrixIdentity_5 (fun _ _ => intCast_mem O _) (matrixIdentity_5 (fun i j => (h i j).2) (matrixIdentity_5 (fun _ _ => intCast_mem O _)
    (matrixIdentity_5 (fun _ _ => intCast_mem O _) fun i j => (h i j).1).2).1).1).1 i j

theorem subringTotalDegree : DetConditionSubIffCondition := by
  intro lv lieClosure subringInProof_26 cn m0 pc hk core mulIdentityCard cos factorialBoundCut lab subInProof_6 boundedDegreeRename_2 sep cardDistinct S D
  generalize S.C D = C
  obtain ⟨c, -⟩ := subringInProof_26 D
  obtain ⟨k, w⟩ := (powIdentity_2 C).full
  obtain ⟨ζ, z, G⟩ := subInProof_6 D C c k w
  obtain ⟨y, -, cm⟩ := Set.Nonempty.of_closure ⟨_, (lieClosure D).2.2 ⊤ D.y₀ ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, L.yMemSubmodule⟩⟩
  obtain ⟨al, mulIdentityCard⟩ := mulIdentityCard D y cm
  obtain ⟨N₀, Δ, inlInr_2, core⟩ := core D y cm.1 al
  obtain ⟨c1, mulIdentityCard⟩ := mulIdentityCard N₀ inlInr_2
  obtain ⟨c0, cardDistinct⟩ := cardDistinct D C c k w ζ z y G cm
  have x1 := fMembership_5 c1 SiegelModularVarieties.IntegralClosureBounds.hMap_9.PbImpl.idImpl
  obtain ⟨c2, h2⟩ := (x1.add (fMembership_5 (D.n ^ 2) ((SiegelModularVarieties.IntegralClosureBounds.hMap_9.PbImpl.const 3).mul (fMembership_5 3 x1)))).add (fMembership_5 c0 (x1.add (SiegelModularVarieties.IntegralClosureBounds.hMap_9.PbImpl.const 2)))
  refine ⟨ζ, Fintype.card (toLexInProof C c), G.1, c2, fun Z N DerivationMvPowerSeriesCondition n0 hInlEqBy_3 => ?_⟩
  obtain ⟨l, q, O, lp, subringInProof_37, lamIdentity, lq, q0, hAddEqLeTrans_3, polynomialMvPolynomial_3, nIdentity_3, fl⟩ := mulIdentityCard Z N DerivationMvPowerSeriesCondition n0 hInlEqBy_3
  obtain ⟨r, p, tendstoGtAtTop, p1, p2, p3Impl⟩ := cardDistinct q q0
  obtain ⟨_, -, -, cos⟩ := cos D q q0
  replace h2 := h2 Z DerivationMvPowerSeriesCondition
  dsimp only at h2
  have b1Impl : (3 * q ^ 3) ^ D.n ^ 2 ≤ (3 * (Z ^ c1) ^ 3) ^ D.n ^ 2 := by gcongr
  have b2Impl : (q + 2) ^ c0 ≤ (Z ^ c1 + 2) ^ c0 := by gcongr
  have b3Impl := Nat.le_of_dvd q0 lq
  have aut := fun γ h => (((lv D 3).1 γ).1 h).1
  have aevalMemSubmodule_2 : ∀ γ ∈ D.subMembership 3, ∀ x ∈ D.X, ∀ i, C.θ 3 (arithmeticAction γ x) i = D.castGt (adjoinEqA D γ) x ^ k * C.θ 3 x i := fun γ a x b i =>
    mul_one k ▸ ((w.2 1 fun y => C.θ 3 y i).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩).2 γ a x b
  generalize hj : (c.N + 1) * k + 1 = j at p2
  have existsMatrixPts : ∀ α, D.subsemiringDep D α → ∀ γ ∈ D.subMembership 3, ∀ a, ∀ x ∈ D.X, r * (z * bbImpl C c k α a (arithmeticAction γ x)) =
      (D.castGt (adjoinEqA D γ) x ^ k) ^ j * (r * (z * bbImpl C c k (α * algebraMapIffMul γ) a x)) := fun α i γ g a x b => by
    have := (valuationSubringValuation cn (aut γ g) b).1
    rw [((boundedDegreeRename_2 D C c k w α i a).2 γ g x b).2, AutomorphicForms.idealInProof, hj, pow_mul]
    field_simp
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Set (FlipCondition D.n ℚ), ∀ α, α ∈ 𝒜 ↔ Dd D q α ∧ ∀ a, ∀ x ∈ D.X,
    p.eval₂ (mvPolynomialInProof_8 (C.θ 3 x)) (r * (z * bbImpl C c k α a x)) = 0 := ⟨setOf _, fun _ => Iff.rfl⟩
  have hSubMembershipEqCos : ∀ α ∈ 𝒜, ∀ γ ∈ D.subMembership 3, α * algebraMapIffMul γ ∈ 𝒜 := fun α h γ g => (h𝒜 _).2 ⟨(cos α ((h𝒜 α).1 h).1).2 γ g, fun a x b => by
    have := ((h𝒜 α).1 h).2 a _ (arithmeticActionMembership (aut γ g) b)
    rw [existsMatrixPts α ((h𝒜 α).1 h).1.1.1 γ g a x b, aevalIdentity_45 p2 (aevalMemSubmodule_2 γ g x b)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ (valuationSubringValuation cn (aut γ g) b).1))⟩
  refine ⟨l, lp, subringInProof_37, by omega, lamIdentity, lab D C ζ l q j _ 𝒜 _ (fun α a x => r * (z * bbImpl C c k α ((Fintype.equivFin _).symm a) x))
    ⟨⟨q0, lq, by omega⟩, fun α h => ⟨((h𝒜 α).1 h).1, fun a => (subalgebraInProof_6 D).smul_mem ((subalgebraInProof_6 D).smul_mem
      (boundedDegreeRename_2 D C c k w α ((h𝒜 α).1 h).1.1.1 _).1 z) (r : ℂ)⟩, fun α h γ g => ⟨hSubMembershipEqCos α h γ g, fun a x b => ⟨?_, fun i => ?_⟩⟩,
    fun σ x x' u e mk α h => ?_, ⟨p, MonicScaleRootsIffCoeffScaleRootsTheory.natDegreeScaleRoots p1 (by omega), fun α h i x b t a => ?_⟩, fun α h β h' x b e => ?_, fun v a b d e => ?_⟩⟩
  · rw [((boundedDegreeRename_2 D C c k w α ((h𝒜 α).1 h).1.1.1 _).2 γ g x b).1]
  · rw [existsMatrixPts α ((h𝒜 α).1 h).1.1.1 γ g _ x b, aevalMemSubmodule_2 γ g x b]; ring
  · obtain ⟨d, h⟩ := (h𝒜 α).1 h
    obtain ⟨x'', v, mk', -⟩ := (C.ex 3 σ three_pos dvd_rfl (intermediateFieldAdjoinSimpleLeIffEq G.1 e)).1 _ (d.1.1.2.2.2 x (C.wf _ _ _ _ mk).1)
    obtain ⟨β, i, prodEqZero, -, un⟩ := hk D D _ _ σ α x x' x'' u v (pc D D C C) d.1.1 mk mk'
    obtain ⟨M, M0, un⟩ := un 1 one_pos
    have g := G.2.2 σ u α β M e d.1.1 i M0 fun a b m => (un a b m).imp fun _ => And.left
    rw [hj] at g
    obtain ⟨⟨u', -, subalgebraIdentity_2, lieLeNorm⟩, -, -, totalDegreeIffEval⟩ := m0 D (AdelicGaloisAction.linExpSym C) σ x x' u mk
    refine ⟨β, (h𝒜 β).2 ⟨factorialBoundCut D C σ _ _ u _ _ v α β q mk mk' prodEqZero i d, fun a t b => ?_⟩, ⟨_, _, v, mk', prodEqZero⟩, fun i a => ?_⟩
    · have M3Impl := mul_pos three_pos M0
      obtain ⟨t', m⟩ := (AdelicGaloisAction.linExpSym C).tot (3 * M) _ _ _ u' M3Impl (dvd_mul_right _ _) subalgebraIdentity_2 t b
      obtain ⟨s, -, s1, s2⟩ := g t' t ((totalDegreeIffEval _ _ _ M3Impl (dvd_mul_right _ _) ((lieLeNorm _ M3Impl _ _).2 m)).1 M (dvd_mul_left _ _))
      have := congrArg σ.toRingHom (h a t' (m.elim fun _ m => (C.wf _ _ _ _ m.1).2.1))
      rw [Polynomial.hom_eval₂, map_mul, map_natCast, map_zero, show σ.toRingHom.comp (mvPolynomialInProof_8 (C.θ 3 t')) = mvPolynomialInProof_8 fun i => σ (C.θ 3 t' i) from
        RingHom.ext (aevalIdentity_56 σ.toRingHom _)] at this
      rw [s2, mul_left_comm, aevalIdentity_45 p2 (t' := C.θ 3 t) (t := fun i => σ (C.θ 3 t' i)) fun i => (s1 i).1]
      exact mul_eq_zero_of_right _ this
    · obtain ⟨s, s0, s1, s2⟩ := g x x' ⟨u, mk, fun _ _ => by simp⟩
      rw [s2, show C.θ 3 x' i = s * σ (C.θ 3 x i) from (s1 i).1, mul_pow, mul_left_comm (r : ℂ) (s ^ j),
        mul_div_mul_left _ _ (pow_ne_zero _ s0), map_div₀, map_mul, map_natCast, map_pow]
  · rw [div_eq_inv_mul, ← inv_pow, aevalIdentity_45 p2 (t := C.θ 3 x) (t' := SiegelModularVarieties.F.totalDegreeEqAeval (C.θ 3) i x) fun _ => div_eq_inv_mul _ _, ((h𝒜 α).1 h).2 _ x b, mul_zero]
  · exact sep D C c k w q α β ((h𝒜 α).1 h).1 ((h𝒜 β).1 h').1 x b fun a => by
      simpa [tendstoGtAtTop.ne', G.2.1] using e (Fintype.equivFin _ a)
  have lt := maximalIdealIff lp polynomialMvPolynomial_3
  have mvPolynomialInProof_15 := Int.natCast_dvd_natCast.2 lq
  refine fun i j => (lt _).1 (core O v nIdentity_3 (((O.valuation_le_one_iff _).2 (intCast_mem O _)).eq_or_lt.resolve_right fun h =>
    (Nat.prime_iff_prime_int.1 lp).not_unit (a.isUnit_of_dvd' ((lt _).1 h) mvPolynomialInProof_15)) (fun a i j => (lt _).2 (mvPolynomialInProof_15.trans (b a i j)))
    (fun a h i => (lt _).2 (mvPolynomialInProof_15.trans (d a h i))) (fun δ _ σ i j => ?_) i j)
  obtain ⟨g, g1, g2, continuousLinearMapInProof⟩ := fl σ
  obtain ⟨s, hs⟩ := e _ (hSubMembershipEqCos g ((h𝒜 g).2 ⟨g1, p3Impl g g1 g2⟩) _ (inv_mem δ.2))
  have zzImpl : ∀ γ, (adjoinEqA D γ).map σ = adjoinEqA D γ := fun γ => Matrix.ext fun _ _ => map_intCast σ _
  rw [arithmeticActionEqMul_2 cn (aut _ δ.2), Matrix.map_mul, Matrix.map_mul, zzImpl, zzImpl]
  exact maximalIdealMembership ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (g1.1.1.1.symm.trans (rank_eq_finrank_span_row g)))))) hs continuousLinearMapInProof i j

end PureShimura.HeckeWronskians.BallEncardCondition
