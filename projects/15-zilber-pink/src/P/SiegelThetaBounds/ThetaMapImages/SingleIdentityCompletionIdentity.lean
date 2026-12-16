import P.SiegelThetaBounds.ThetaMapImages.NatAbsDvdMemAlgebraicClosureIff
import P.SiegelThetaBounds.ThetaMapImages.BasNatCastMem
import P.SiegelThetaBounds.ThetaMapImages.NatCastMemPowMem

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.H.SubringClassBasTheory
open MvPolynomial SiegelModularVarieties.IntegralClosureBounds.hMap_9 PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory PureShimura.H.PowFstPowSndTheory PureShimura.Dt
open SiegelModularVarieties.IntegralClosureBounds hiding PbImpl
open SiegelModularVarieties.F (totalDegreeEqAeval)
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
open PureShimuraBounds.IdealMvPolynomialCondition_6 (valuationSubringInProof)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} {c₀ : Fin (C.r 3)}
theorem valuationSubringSubring (hm : MvPolynomialAevalCondition_10) (spanBound : PureShimuraBounds.IdealMvPolynomialCondition_6.ValuationSubringVolumeCondition) (hz : IsIntegralSubgroupCondition C ζ) (m : ℕ) (G : subalgebraInProof_8 (Option (Option (Fin (C.r 3))))) {Z : ℕ} (factorialBoundIdentity : SiegelOptimalBounds.ContainsSpecialLinearImpl Z)
    (l1 : G.n ≤ Z) (l2Impl : G.M ≤ Z) (expLeNorm : m ≤ Z) (logLeMul : C.r 3 ≤ Z) (int : ∀ i, PureShimuraBounds.IdealMvPolynomialCondition_6.subringInProof_5 G.x (G.M * G.ξ i) Z) (g1 : G.j (G.ξ (some none)) = ζ)
    (hG : ∀ s : _ → ℂ, s (some none) = ζ → (∀ f : MvPolynomial _ ℤ, aeval G.ξ f = 0 → aeval s f = 0) →
      ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ ∀ o, s (some o) = elimMvPolynomial C ζ c₀ x o) : ∀ Y (Λ : Σ l, Ls C ζ m l Y), 2 ≤ Y →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ SiegelOptimalBounds.E 1 (SiegelOptimalBounds.E 2 Z) ∧ ∀ x ∈ D.X, C.θ 3 x c₀ ≠ 0 → ∀ (O : ValuationSubring ℂ) (φ : subringInProof_12 G.x →+* ℂ),
      (∀ o, val φ (G.ξ (some o)) = elimMvPolynomial C ζ c₀ x o) → (∀ i, val φ (G.ξ i) ∈ O) → O.valuation (N : ℂ) = 1 →
      ∀ ω ω', (∀ a, O.valuation (Λ.2.U c₀ x (a, ω) - Λ.2.U c₀ x (a, ω')) < 1) → ω = ω' := by
  obtain ⟨p, hp, p0, h1⟩ := hG (fun i => G.j (G.ξ i)) g1 fun f e => by rw [← aevalIdentity_56, e, map_zero]
  obtain ⟨q, hq, eq⟩ := PureShimuraBounds.IdealMvPolynomialCondition_6.evalEqZero_28 factorialBoundIdentity ((Fintype.card_fin _).trans_le logLeMul) fun c => int (some (some c))
  replace spanBound := spanBound G.n Z factorialBoundIdentity l1
  have b1Impl : SiegelOptimalBounds.E 1 Z ≤ SiegelOptimalBounds.E 2 Z := SiegelOptimalBounds.up le_rfl
  have b2Impl : G.n ^ G.n + (m + 2) ≤ SiegelOptimalBounds.E 1 Z := PureShimuraBounds.IdealMvPolynomialCondition_6.expIdentity_5 factorialBoundIdentity
  have b3Impl := SiegelOptimalBounds.rBound 1 Z
  replace factorialBoundIdentity := factorialBoundIdentity.E 2
  generalize SiegelOptimalBounds.E 2 Z = c2 at spanBound b1Impl factorialBoundIdentity ⊢
  generalize SiegelOptimalBounds.E 1 Z = c1 at hq b1Impl b2Impl b3Impl
  have y := ((valuationSubringInProof.idImpl (X := c2)).add (valuationSubringInProof.const c1)).add (valuationSubringInProof.const G.M)
  have he := ((valuationSubringInProof.const (X := c2) G.M).add ((valuationSubringInProof.idImpl.mul valuationSubringInProof.idImpl).mul ((((valuationSubringInProof.const (X := c2) (m + 2)).add (y.rtImpl.rtImpl.add (valuationSubringInProof.const 1))).add
    ((((((valuationSubringInProof.const (X := c2) (G.n ^ G.n)).mul y).pow (Fintype.card (Fin (C.r 3))) (by rw [Fintype.card_fin]; omega)).mul y).pow 2).pow m)).pow
      c2))).ex factorialBoundIdentity
  clear b1Impl b2Impl b3Impl l1 l2Impl expLeNorm logLeMul
  rintro Y ⟨l, Λ⟩ hY
  replace he := he Y hY
  obtain ⟨q', V, hq', hV⟩ := evalIdentity_72 Λ hp p0 G.j fun c => h1 (some c)
  obtain ⟨R, r1, r2⟩ := powEquivSubmoduleMatrix G.bas (Y := Y + c1 + G.M) (natDegreeScaleRoots hq' (by omega)) (natDegreeScaleRoots hq (by omega)) G.pos
    (boundedDegree_13 Nat.lt_two_pow_self.le (by omega)) (fun i => ⟨(HsImpl.existsArithmeticAbelianHeights i).mono (by omega) (powBoundInProof_73 _), intermediateFieldSubsetAdjoinMem _ i⟩) eq
  generalize Y + c1 + G.M = Y' at *
  have M0 : (G.M : ℂ) ^ rtImpl Y' ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 G.pos.ne')
  have subIffIdeal : ∀ a, V a ∈ subringInProof_12 G.x := fun a => aMembership_10 (pow_pos G.pos (rtImpl Y')) (aMembership_6 (by simpa using (r2 _ (hV a).2).1))
  have ev : ∀ (φ : subringInProof_12 G.x →+* ℂ) a b, val φ (G.M ^ rtImpl Y' * (V a - V b)) = G.M ^ rtImpl Y' * (val φ (V a) - val φ (V b)) := fun φ a b => by
    rw [algebraMapInProof_2 φ (pow_mem (natCast_mem _ _) _) (sub_mem (subIffIdeal a) (subIffIdeal b)), valuationEqUnder φ (natCast_mem _ _), padicValNatIdentity,
      valuationBound_11 φ (subIffIdeal a) (subIffIdeal b)]
  have sp := fun x a b => spec (x := x) (A := subringInProof_12 G.x) hm hz Λ hp p0 a b G.j h1 fun a => (hV a).1
  have key : ∀ w : Fin Λ.k × Fin Λ.k, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ (m + 2 + (rtImpl (rtImpl Y') + 1) +
      (((G.n ^ G.n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2) ^ m) ^ c2 ∧ (w.1 ≠ w.2 → ∀ 𝔪 : Ideal (subringInProof_15 G.x), 𝔪.IsPrime →
        (∀ a h, ⟨G.M ^ rtImpl Y' * (V (a, w.1) - V (a, w.2)), h⟩ ∈ 𝔪) → (N : subringInProof_15 G.x) ∈ 𝔪) := fun w => by
    by_cases ne : w.1 = w.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun h => (h ne).elim⟩
    refine (spanBound G.K G.x (Fin m) (fun a => G.M ^ rtImpl Y' * (V (a, w.1) - V (a, w.2))) _ G.bas (by omega) (by rw [Fintype.card_fin]; omega)
      (fun a => monoLeRfl ((r2 _ (hV _).2).2 _ (hV _).2).1 (by omega))
      ((finrankLeCard_5 G.bas fun g a => ((r2 _ (hV _).2).2 _ (hV _).2).2 g).trans ((Fintype.card_fin m).symm ▸
        (Nat.pow_le_pow_left r1 m).trans (Nat.le_add_left _ _))) fun φ => ?_).imp fun N h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
    have pderivGt : ∀ (φ : subringInProof_12 G.x →+* ℂ) (f : MvPolynomial _ ℤ), aeval G.ξ f = 0 → aeval (fun i => val φ (G.ξ i)) f = 0 := fun φ f e => by
      rw [← mvPolynomialIdentity_3 φ G.aMembership, e, valueEqZero_2]
    obtain ⟨s, hs⟩ := aIdentity_48 hz.1 (b := val φ (G.ξ (some none))) (by
      have := pderivGt φ (Polynomial.aeval (X (some none)) (minpoly ℤ ζ)) (G.j.injective (by
        rw [aevalIdentity_56, ← Polynomial.aeval_algHom_apply, aeval_X, g1, minpoly.aeval, map_zero]))
      rwa [← Polynomial.aeval_algHom_apply, aeval_X] at this)
    obtain ⟨x, a, b, c⟩ := hG _ ((unfoldIsUnitEq φ s.toRingHom _).trans hs) (pderivGt _)
    obtain ⟨g, hg⟩ := sp x a b _ (fun _ => G.aMembership _) subIffIdeal c
    by_contra! z
    refine ne (g.1.injective (aevalElimInr Λ a b fun i => (hg (i, w.1)).symm.trans (.trans ?_ (hg (i, w.2)))))
    rw [unfoldIsUnitEq, unfoldIsUnitEq, sub_eq_zero.1 ((mul_eq_zero.1 ((ev φ _ _).symm.trans (z i))).resolve_left M0)]
  choose N n0 n1 n2Impl using key
  refine ⟨G.M * ∏ w, N w, mul_pos G.pos (Finset.prod_pos fun w _ => n0 w), boundedDegree_13 (spanLeCard_2 Nat.lt_two_pow_self.le (prodLeCard_4 n1))
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul Λ.card.1 Λ.card.1)) _) he),
    fun x a b O φ c d u ω ω' h => ?_⟩
  obtain ⟨g, hg⟩ := sp x a b φ (fun _ => G.aMembership _) subIffIdeal c
  have matrixInProof_133 := isUnitInProof_7 (dvd_mul_right _ _) u
  have spanInProof_21 : ∀ y : subringInProof_15 G.x, val φ y ∈ O := fun y => aMemO.1 (subringGt_7 φ (aMembershipSubringMembershipMem _) (aMembership_6 y.2) y.2) O fun i => by
    obtain ⟨f, hf⟩ := G.mNePolynomial i
    refine rMemOnePoint matrixInProof_133 ?_
    rw [← padicValNatIdentity φ, ← algebraMapInProof_2 φ (natCast_mem _ _) (aMembershipSubringMembershipMem _ i), ← hf]
    exact (mvPolynomialIdentity_3 φ G.aMembership f).symm ▸ aevalMemAdjoin O d f
  let ψ : subringInProof_15 G.x →+* O := (φ.comp (Subring.inclusion fun _ => aMembership_6)).codRestrict O fun y => valInProof φ (aMembership_6 y.2) ▸ spanInProof_21 y
  have hψ : ∀ y, y ∈ (IsLocalRing.maximalIdeal O).comap ψ ↔ O.valuation (val φ y) < 1 := fun y =>
    (O.valuation_lt_one_iff _).trans (by rw [valInProof φ (aMembership_6 y.2)]; rfl)
  by_contra ne
  have := (hψ _).1 (n2Impl (g.1⁻¹ ω, g.1⁻¹ ω') (g.1⁻¹.injective.ne ne) _ inferInstance fun i _ => (hψ _).2 (by
    show O.valuation (val φ (_ * _)) < 1
    rw [ev, map_mul, map_pow, matrixInProof_133, one_pow, one_mul, hg, hg]
    simpa [Ls.mapDomainEqDegree] using h i))
  rw [SubringClass.coe_natCast, padicValNatIdentity] at this
  exact this.ne (isUnitInProof_7 ((Finset.dvd_prod_of_mem N (Finset.mem_univ _)).mul_left _) u)
theorem singleIdentityCompletionIdentity : PureShimuraBounds.IdealMvPolynomialCondition_6.ValuationCondition_20 := by
  intro singleIdentity _ completionIdentity spanBound eqn hm D C ζ hz m R zeroLocusGt matrixInProof_60 l Y Λ hY x a c₀ b
  classical
  have factorialBoundIdentity : SiegelOptimalBounds.ContainsSpecialLinearImpl R := zeroLocusGt.1
  have colIdentity := zeroLocusGt.2.1
  have key : ∀ T : C.𝒯 3, ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ SiegelOptimalBounds.E 1 (SiegelOptimalBounds.E 2 (SiegelOptimalBounds.E ((0 + R + 9) * (R + 1)) R)) ∧
      ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 → (∀ c, totalDegreeEqAeval (C.θ 3) c₀ x c ∈ O) →
        O.valuation (∏ c ∈ T.1, totalDegreeEqAeval (C.θ 3) c₀ x c) = 1 → ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω' := by
    rintro ⟨T, t1⟩
    by_cases t0 : ∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ x c = 0
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun O _ _ t2 => by simp [t0] at t2⟩
    obtain ⟨G, φ, Z, z1Impl, z2Impl, -, g⟩ := completionIdentity _ (fun o : Option (Option _) => o.elim (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ x c)⁻¹ (elimMvPolynomial C ζ c₀ x)) 0 R factorialBoundIdentity
      (by simp only [Fintype.card_option, Fintype.card_fin]; exact colIdentity)
    obtain ⟨p, p1, p2, hp⟩ := PureShimuraBounds.IdealMvPolynomialCondition_6.elimDistinct_2 zeroLocusGt z1Impl g (Option.some_injective _) a b fun _ => rfl
    have cd := T.card_le_univ.trans_eq (Fintype.card_fin _)
    have r := g.rel _ ((((submoduleInProof_10.X none).mul (SiegelModularVarieties.GaloisOrbitLemmas.I.submoduleMemCard T fun c => some (some c))).intermediateFieldGt (submoduleInProof_10.ackMembership.mono (Nat.zero_le _) le_rfl)).mono
      (by omega) (le_trans (by norm_num) (le_self_pow₀ one_le_two (by omega)))) (by simpa [sub_eq_zero] using inv_mul_cancel₀ t0)
    obtain ⟨N, n0, n1, n2Impl⟩ := valuationSubringSubring (c₀ := c₀) hm spanBound hz m G (factorialBoundIdentity.mono z1Impl) g.le.1 g.le.2 (by omega) (by omega) g.int (hp none)
      (fun s s1 s2 => by
        obtain ⟨𝓔, e⟩ := eqn D C ζ hz c₀
        have u : s none * ∏ c ∈ T, s (some (some c)) = 1 := by simpa [sub_eq_zero] using s2 _ r
        have u' : G.j (G.ξ none) * ∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ p c = 1 := by simpa [sub_eq_zero, hp] using congrArg G.j r
        obtain ⟨x, a, b, d⟩ := (e (fun c => s (some (some c))) ⟨_, t1, right_ne_zero_of_mul_eq_one u⟩).1 fun f hf => by
          have := s2 (rename some f) (G.j.injective (by
            rw [aevalIdentity_56, aeval_rename, map_zero, show (fun i => G.j (G.ξ i)) ∘ some = elimMvPolynomial C ζ c₀ p from _root_.funext hp]
            exact (e _ ⟨_, t1, right_ne_zero_of_mul_eq_one u'⟩).2 ⟨p, p1, p2, rfl⟩ f hf))
          rw [← this, aeval_rename]
          congr 2; funext o; cases o <;> simp [s1]
        exact ⟨x, a, b, fun o => by cases o <;> simp [s1, d]⟩) Y ⟨l, Λ⟩ hY
    refine ⟨N, n0, boundedDegree_13 n1 (Nat.pow_le_pow_right (by omega) (SiegelOptimalBounds.stepIffWIdentityLe 1 (SiegelOptimalBounds.stepIffWIdentityLe 2 z2Impl))), fun O u d t2 =>
      n2Impl x a b O φ (fun o => g.ev _) (fun i => g.ev i ▸ ?_) u⟩
    rcases i with _ | _ | c
    · exact (O.valuation_le_one_iff _).1 (by rw [Option.elim, map_inv₀, t2, inv_one])
    · exact (isIntegralIffPolynomial (Int.castRingHom ℂ)).1 hz.1 O (intCast_mem O)
    · exact d c
  choose N n0 n1 n2Impl using key
  refine ⟨∏ T, N T, Finset.prod_pos fun T _ => n0 T, boundedDegree_13 (prodLeCard_4 n1) ?_, fun O u d ⟨T, t1, t2⟩ =>
    n2Impl ⟨T, t1⟩ O (isUnitInProof_7 (Finset.dvd_prod_of_mem N (Finset.mem_univ _)) u) d t2⟩
  have c1 : Fintype.card (C.𝒯 3) ≤ Y ^ C.r 3 := (Fintype.card_subtype_le _).trans
    (by rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_left hY _)
  refine (Nat.mul_le_mul_right _ c1).trans ((pow_add ..).ge.trans (Nat.pow_le_pow_right (by omega) ?_))
  rw [SiegelOptimalBounds.addIdentity_3, SiegelOptimalBounds.addIdentity_3]
  have := SiegelOptimalBounds.rBound (1 + 2 + (0 + R + 9) * (R + 1)) R
  exact (PureShimuraBounds.IdealMvPolynomialCondition_6.expIdentity_5 (factorialBoundIdentity.E (1 + 2 + (0 + R + 9) * (R + 1)))).trans ((SiegelOptimalBounds.addIdentity_3 ..).le.trans (singleIdentity _ R factorialBoundIdentity (PureShimuraBounds.IdealMvPolynomialCondition_6.expIdentity_5 factorialBoundIdentity)))
end PureShimura.H.SubringClassBasTheory
