import P.SiegelThetaBounds.MonodromyBounds.ProofCondition
import P.SiegelThetaBounds.MonodromyBounds.FderivLeNonnegative
import P.SiegelThetaBounds.ThetaMapImages.Rel

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.R
open Matrix Complex MvPolynomial PureShimura PureShimura.H PureShimura.Dt NumberField
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.GaloisOrbitLemmas (CardNatAbsCondition mvPolynomialInProof_16 ArithmeticSubmoduleMatrixCondition finrankBound)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule MvPolynomialSubgroupMemZeroLocusData submoduleAddSubmonoid)
open OptimalSubvarieties.ThetaGaloisOrbits (rtImpl ht submoduleInProof_3 NotInPrimeSubalgebraCondition)
open Classical in
def IsLocalizationAwayCondition : Prop := SubmonoidEndCondition fun D C ζ => ∀ (m₀ n N e M X : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (j : K →+* ℂ)
  (Ψ : Finset K) (t : Fin n → K) (b : Option (Fin (C.r 3)) → K) c₀, ∀ p ∈ D.X, 0 < N → 0 < e → 0 < M → C.θ 3 p c₀ ≠ 0 →
  IsTranscendenceBasis ℚ t → (∀ o, b o ∈ insert 0 Ψ ∧ j (b o) = M * o.elim ζ (totalDegreeEqAeval (C.θ 3) c₀ p)) →
  PureShimuraBounds.ContainsSpecialLinearImpl X → C.r 3 + m₀ + n + N + e + M + Ψ.card < X → PureShimuraBounds.IdealMvPolynomialCondition_6.ValuationSubringValuationCondition_3 C ζ m₀ X → (∀ ψ ∈ Ψ, PureShimuraBounds.IdealMvPolynomialCondition_6.subringInProof_5 t (N * ψ) X) →
  ∀ a m (I : CardZModCondition C m) (s : K → Fin m) (s' : Fin n → Fin m) x (k : snocLast) [NumberField k] (y : Fin m → k) (P : ℕ) (𝒬 : valuationSubringInProof),
    DepCondition Ψ N e a t → I.c₀ = c₀ → ¬ I.t → RelativeInequalityAt I ζ x (fun i => y i) → SiegelOptimalBounds.E 9 X ≤ P → y I.z ≠ 0 →
    (∀ f : MvPolynomial ↥(insert 0 Ψ) ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => y (s ψ.1)) f = 0) →
    (∀ o, y (s (b o)) = M * y (o.elim I.ζ (I.u false))) → (∀ i, y (s (t i)) = y I.z ^ a (t i) * y (s' i)) →
    (∀ O, 𝒬 O → let w := O.comap (algebraMap k ℂ); (∀ i, y i ∈ w) ∧
      (∀ ψ ∈ Ψ, a ψ < P ∧ w.valuation (y (s ψ)) = w.valuation (y I.z) ^ a ψ) ∧ ∃ (π : k) (i : ℕ), 0 < i ∧ i ≤ P ∧
        w.valuation π < 1 ∧ (∀ z, w.valuation z < 1 → w.valuation z ≤ w.valuation π) ∧ w.valuation (y I.z) = w.valuation π ^ i) →
    PrimeValuationCondition I ζ m₀ (SiegelOptimalBounds.E 9 X) P x y 𝒬
end MixedShimura.R
namespace PureShimura.H.TowEqFalseIffTheory.EqFalseIffHqTheory
open MvPolynomial SiegelModularVarieties.IntegralClosureBounds.hMap_9 PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory PureShimura.H.SubringClassBasTheory PureShimura.H.PowFstPowSndTheory PureShimura.Dt
open SiegelModularVarieties.IntegralClosureBounds hiding PbImpl
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelOptimalBounds (E)
open PureShimuraBounds.IdealMvPolynomialCondition_6 (subringInProof_5)

open Classical in
theorem mulIdentity_221 (uniformPoints_3 : SubringSpanBoundCondition) (hm : MvPolynomialAevalCondition_10) (powDvdIdeal : ForAllDataIsLocalRingCondition) (pu : ForAllDataValuationSubringCondition) (algebraicIndependent : PureShimura.N.ValueGroupValuationSubringCondition) : MixedShimura.R.IsLocalizationAwayCondition := by
  intro D C ζ hz m₀ n N e M B K _ _ _ j Ψ t b c₀ p hp inlInr_2 e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = matrixMvPolynomial_41
  intro hb hB lt fr hψ
  have h0 : Ψ ⊆ matrixMvPolynomial_41 := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  have h2 : ∀ ψ ∈ matrixMvPolynomial_41, subringInProof_5 t (N * ψ) B := fun ψ h => ((@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ h)).elim
    (fun h => by rw [h, mul_zero]; exact PureShimuraBounds.IdealMvPolynomialCondition_6.subringInProof_105 hB) (hψ _)
  have h3 : matrixMvPolynomial_41.card ≤ B := hΨ ▸ (@Finset.card_insert_le _ _ (_) _).trans (by omega)
  have cr : Fintype.card (Fin (C.r 3)) ≤ B := by rw [Fintype.card_fin]; omega
  obtain ⟨q, hq, eq⟩ := PureShimuraBounds.IdealMvPolynomialCondition_6.evalEqZero_28 hB (T := t) (a := fun c => N * b (some c)) cr fun c => h2 _ (hb _).1
  obtain ⟨W, ofNatCond, dvdRflAlg, rootsInProof_2, v0, v1, v2, v3, gLePow, isDedekindDomainHeightOneSpectrum, v6, hCardEqCardFin⟩ := ackBound hB (N := N) (M := M) (n := n) (by omega) (by omega) (by omega)
  generalize E 1 B = c1 at hq v1
  have x1 := (PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof.const (X := W) e).mul .idImpl
  have x2Impl := x1.mul .idImpl
  have y1Impl := (x2Impl.add .idImpl).add (PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof.const (X := W) (c1 + N * M + 1))
  have z1Impl := (y1Impl.rtImpl.rtImpl.add (PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof.const (X := W) 1)).add (((((PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof.const (X := W) (n ^ n)).mul y1Impl).pow
    (Fintype.card (Fin (C.r 3)))).mul y1Impl).pow 2)
  have powBoundInProof_2 := (PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof.const (X := W) m₀).mul .idImpl
  have h4 := ((((PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof.const (X := W) (N * M)).add (PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof.idImpl.pow B)).add (x1.add (x2Impl.mul x2Impl))).add
    ((powBoundInProof_2.mul powBoundInProof_2).mul (((z1Impl.mul z1Impl).mul (z1Impl.mul z1Impl)).add ((z1Impl.add (PureShimuraBounds.IdealMvPolynomialCondition_6.valuationSubringInProof.const (X := W) 1)).mul z1Impl)))).ex rootsInProof_2
  rw [gLePow] at h4
  generalize E 9 B = mkHu at isDedekindDomainHeightOneSpectrum hCardEqCardFin
  refine fun a m I s s' x k _ y P 𝒬 tow hI ht' loc countablePolynomial z0 r1 r2 addBound hQ =>
    ⟨fun O h => ?_, fun l Y Λ lp Pl hMap_6 => ?_⟩
  · obtain ⟨c, -, π, i, i0, -, d, -, f⟩ := hQ O h
    exact ⟨c, (SiegelModularVarieties.hPowIdentity_8.comapIffValuation_6 O (algebraMap k ℂ) _).1 (f ▸ pow_lt_one₀ zero_le' d i0.ne')⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => ⟨0, fun O _ h => (ha fun ψ b => ((hQ O h).2.1 ψ b).1).elim⟩⟩
  subst hI
  obtain ⟨𝓔, g1, g2⟩ := aevalEqRange hB j matrixMvPolynomial_41 ht.1 (fun r => h0 (tow.2.1 r)) h3 inlInr_2 (by omega) h2
  rw [v6] at g1
  replace h4 := h4 (P + Y) (by omega)
  obtain ⟨L, _, _, _, i, J, T, hT, hJImpl, mon, tr⟩ := chartImpl ht j fun r => e * Nat.card Λ.G * a (t r)
  have coreInProof_2 : (M : L) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hu : ∀ o, M * (i (b o) / M) = i (b o) := fun o => mul_div_cancel₀ _ coreInProof_2
  have ju : ∀ o, J (i (b o) / M) = elimMvPolynomial C ζ I.c₀ p o := fun o => by
    rw [map_div₀, hJImpl, (hb o).2, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')]
  obtain ⟨q', V, hq', hV⟩ := evalIdentity_72 Λ hp p0 J fun c => ju (some c)
  have mvPolynomialInl : Nat.card Λ.G ≤ P + Y := Λ.card.2.trans (Nat.le_add_left _ _)
  have eXImpl : ∀ {c}, c ≤ P → e * Nat.card Λ.G * c ≤ e * (P + Y) * (P + Y) := fun h =>
    Nat.mul_le_mul (Nat.mul_le_mul_left e mvPolynomialInl) (h.trans (Nat.le_add_right _ _))
  obtain ⟨R, zMod_4, hboundaryEq⟩ := powEquivSubmoduleMatrix hT (t := fun r => i (t r)) (Y := e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1))
    (natDegreeScaleRoots hq' (by omega)) (natDegreeScaleRoots hq (by omega)) (mul_pos inlInr_2 M0) (boundedDegree_13 Nat.lt_two_pow_self.le (by omega)) (fun r => by
      rw [mon]
      exact ⟨(((HsImpl.existsArithmeticAbelianHeights _).pow _).mul (HsImpl.existsArithmeticAbelianHeights _)).mono (by have := eXImpl (ha _ (tow.2.1 r)).le; omega) (by simpa using powBoundInProof_73 _),
        mul_mem (pow_mem (intermediateFieldSubsetAdjoinMem T _) _) (intermediateFieldSubsetAdjoinMem T _)⟩) (u := fun c => i (b (some c)) / M) fun c => by
      rw [Nat.cast_mul, mul_assoc, hu, ← map_natCast i, ← map_mul,
        show mvPolynomialInProof_8 (fun r => i (t r)) = i.comp (mvPolynomialInProof_8 t) from RingHom.ext fun f => (aevalIdentity_56 i t f).symm, ← Polynomial.hom_eval₂, eq, map_zero]
  generalize e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1) = Y' at h4 zMod_4 hboundaryEq
  generalize hZImpl : rtImpl (rtImpl Y') + 1 + ((n ^ n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2 = Z at h4
  rw [← Nat.cast_pow] at hboundaryEq
  have S : mvPolynomialInProof_2 Λ I.c₀ p Ψ t N e M ((N * M) ^ rtImpl Y') a i J T (fun o => i (b o) / M) V := ⟨hm, hz, hp, p0, tow, hT, mon, M0,
    mul_pos e0 Nat.card_pos, fun o => ⟨ju o, (h1 o).imp (fun h => by rw [h, map_zero, zero_div]) fun h => ⟨_, h, hu o⟩⟩,
    fun z => ⟨(hV z).1, (hboundaryEq _ (hV z).2).1⟩⟩
  have key : ∀ z : Λ.A × Λ.A, ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) ∧ (V z.1 ≠ V z.2 →
      ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (mvPolynomialInProof_8 T) (((N * M) ^ rtImpl Y' : ℕ) * (V z.1 - V z.2)) = 0 ∧
        μ.degree = (Q.coeff 0).totalDegree ∧ N' = ((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs) := fun z => by
    by_cases h : V z.1 = V z.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun a => (a h).elim⟩
    have := (hboundaryEq _ (hV z.1).2).2 _ (hV z.2).2
    obtain ⟨Q, μ, N', a1, a2, a3, a4Impl, ackBound_2⟩ := evalEqDegree hT (Z := Z) (mul_ne_zero (Nat.cast_ne_zero.2 (pow_pos (mul_pos inlInr_2 M0) _).ne')
      (sub_ne_zero.2 h)) (monoLeRfl this.1 (by omega)) ((cardBound_53 hT this.2).trans (by omega))
    exact ⟨N', a4Impl, ackBound_2, fun _ => ⟨Q, μ, a1, a2, a3⟩⟩
  choose N' n0 n1 n2Impl using key
  obtain ⟨NF, pairIdentity, f1, f2⟩ := fr l Y Λ hMap_6 p hp _ p0
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z,
    mul_pos (mul_pos (mul_pos (mul_pos inlInr_2 M0) pairIdentity) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    boundedDegree_13 (spanLeCard_2 (spanLeCard_2 (spanLeCard_2 Nat.lt_two_pow_self.le (boundedDegree_13 f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) B)))
      (spanLeCard_2 (boundedDegree_13 Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e mvPolynomialInl)) (factorialLePow (eXImpl le_rfl))))
      (boundedDegree_13 (prodLeCard_4 n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun v aevalIff_3 => ⟨0, fun valuationSubringRatFunc_4 O h _ nd hO => ?_⟩⟩
  obtain ⟨w2Impl, submoduleExpSym, π, j', j0Impl, fromBlocksInProof_2, submoduleInProof_20, hValuationEqMax, mvPolynomialEval⟩ := hQ valuationSubringRatFunc_4 h
  rw [← hO] at w2Impl submoduleExpSym submoduleInProof_20 hValuationEqMax mvPolynomialEval
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy smImpl
  replace smImpl : ∀ f, matrixInProof_9 f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    smImpl f a ((aevalIdentity_56 (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := comapIffValuation_3 hO nd
  have arithmeticActionDistBound := isUnitInProof_7 (dvd_mul_right _ _) u
  have ub := isUnitInProof_7 (dvd_mul_right _ _) arithmeticActionDistBound
  have submoduleInProof_54 := isUnitInProof_7 (dvd_mul_left _ _) arithmeticActionDistBound
  have isUnitDet := isUnitInProof_7 (dvd_mul_right _ _) ub
  have z1Impl : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have finrankEqSubmodule : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, SiegelModularVarieties.hPowIdentity_8.comapIffValuation_7, map_pow, map_pow] at h; exact h
  have k1Impl : ∀ f : MvPolynomial matrixMvPolynomial_41 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    g2 F G.j _ fun f hf => (aeval_rename _ _ _).symm.trans (smImpl (rename (fun ψ : matrixMvPolynomial_41 => s ψ) f)
      (PureShimuraBounds.IdealMvPolynomialCondition_6.matrixRename _ (matrixInProof_46 (g1 f hf).1 (by omega))) ((aeval_rename _ _ _).trans (r1 f (g1 f hf).2)))
  clear g1 g2
  have k2Impl : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false)) := (fun o => by
      simpa [sub_eq_zero] using smImpl _ (matrixInProof_46 (matrixAck (matrixInProof_46 (matrixMvPolynomial_2 (s (b o))) (Nat.le_add_left 1 M)) (matrixInProof_99
        (matrixMvPolynomial_8 (n := M) Nat.lt_two_pow_self.le) (matrixMvPolynomial_2 (o.elim I.ζ (I.u false))))) (by omega)) (by simp [r2]))
  have k3 : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r) := fun r => by
      simpa [sub_eq_zero] using smImpl _ ((((submoduleInProof_10.X (s (t r))).mono (by omega) le_rfl).intermediateFieldGt ((((submoduleInProof_10.X I.z).pow (a (t r))).mul
        (submoduleInProof_10.X (s' r))).mono (by have := ha _ (tow.2.1 r); omega) (B' := 1) (by simp))).mono le_rfl
        (by simpa [one_add_one_eq_two] using logHeightLeLog (a := 1) (b := P) (by omega))) (by simp [addBound])
  have k4 : ∀ z, V z ∈ subringInProof_15 fun o => i (b o) / M := fun z => subringMembership_12 (.id L)
    (fun c => subringMembership_6 (fun o => i (b o) / M) (some c)) (subringIffIsIntegralElem.2 ⟨q', hq'.1, (hV z).2⟩)
  have k5 : ξ I.z ≠ 0 := fun h => z1Impl ((hy _).symm.trans (by rw [h, valueEqZero_2]))
  obtain ⟨φ, g, g0Impl, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := S.mvPolynomialEqAeval tr h0 (fun o => ⟨(hb o).1, hu o⟩) k4 G ok k5 k1Impl k2Impl k3
  obtain ⟨q'', V', hq'', hV'⟩ := evalIdentity_72 Λ (ok.1.2 false).1 (ok.1.2 false).2.1 G.j (ok.1.2 false).2.2
  refine S.valuationBound uniformPoints_3 powDvdIdeal pu algebraicIndependent loc aevalIff_3 lp z1Impl w2Impl (fun ψ h => ⟨(submoduleExpSym ψ h).1.le, finrankEqSubmodule (submoduleExpSym ψ h).2⟩) ((SiegelModularVarieties.hPowIdentity_8.comapIffValuation_6 O _ _).1 submoduleInProof_20)
    (fun z h c => (SiegelModularVarieties.hPowIdentity_8.finrankLeDegree O _ _ _).1 (hValuationEqMax ⟨z, h⟩ ((SiegelModularVarieties.hPowIdentity_8.comapIffValuation_6 O _ _).2 c))) (finrankEqSubmodule mvPolynomialEval)
    (Nat.not_dvd_of_pos_of_lt j0Impl (by omega)) f2 ?_ (isUnitInProof_7 (dvd_mul_right _ _) submoduleInProof_54) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g g0Impl g1 g2 continuousLinearMapInProof subgroupInProof_2
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, isUnitDet, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, isUnitInProof_7 (dvd_mul_right _ _) isUnitDet, isUnitInProof_7 (dvd_mul_left _ _) submoduleInProof_54, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := n2Impl (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ isUnitInProof_7 ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact subringMembership_12 (.id F) (fun c => subringMembership_6 ξ _) (subringIffIsIntegralElem.2 ⟨q'', hq''.1, (hV' z).2⟩)
end PureShimura.H.TowEqFalseIffTheory.EqFalseIffHqTheory
