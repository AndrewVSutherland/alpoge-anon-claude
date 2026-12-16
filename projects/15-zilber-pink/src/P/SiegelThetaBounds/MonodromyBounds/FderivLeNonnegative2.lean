import P.SiegelThetaBounds.MonodromyBounds.OfRealIdentity
import P.SiegelThetaBounds.MonodromyBounds.IsUnitCondition
import P.SiegelThetaBounds.ThetaNullValues.MemNonunitsIffOrValuationSubring

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.TowEqFalseIffTheory
open MvPolynomial SiegelModularVarieties.IntegralClosureBounds.hMap_9 PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory PureShimura.H.SubringClassBasTheory PureShimura.H.PowFstPowSndTheory PureShimura.Dt
open SiegelModularVarieties.IntegralClosureBounds hiding PbImpl
open SiegelModularVarieties.F (totalDegreeEqAeval)

theorem factorialLePow {a b : ℕ} (h : a ≤ b) : a.factorial ≤ 2 ^ (b * b) := (Nat.factorial_le h).trans
  ((Nat.factorial_le_pow _).trans (by rw [pow_mul 2]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))

open Classical in
theorem fderivLeNonnegative : SubalgebraFinrankCondition_4 := by
  intro uniformPoints_3 hm free _ powDvdIdeal pu algebraicIndependent D C ζ hz m₀ n N e M K _ _ _ j Ψ t b c₀ p hp aevalIff_3 inlInr_2 e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = matrixMvPolynomial_41
  intro hb
  have h0 : Ψ ⊆ matrixMvPolynomial_41 := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  by_cases hψ : ∀ ψ ∈ Ψ, N * ψ ∈ subringInProof_15 t
  swap
  · exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tow => (hψ tow.2.2.1).elim⟩
  obtain ⟨q, c1, hq, eq⟩ := evalEqZero_16 (T := t) (a := fun c => N * b (some c)) fun c =>
    (h1 _).elim (fun h => by rw [h, mul_zero]; exact zero_mem _) (hψ _)
  obtain ⟨𝓖, hCover_6⟩ := IsNoetherian.noetherian (RingHom.ker (mvPolynomialInProof_8 (Subtype.val : matrixMvPolynomial_41 → K)))
  choose sz heightLeFinrank using existsMatrix_12 (τ := matrixMvPolynomial_41)
  obtain ⟨c3Impl, fr⟩ := free D C ζ hz m₀
  have x1 := (hMap_9.PbImpl.const e).mul hMap_9.PbImpl.idImpl
  have x2Impl := x1.mul hMap_9.PbImpl.idImpl
  have y1Impl := (x2Impl.add hMap_9.PbImpl.idImpl).add (hMap_9.PbImpl.const (c1 + N * M + 1))
  have z1Impl := ((constGt_3 (constGt_3 y1Impl)).add (hMap_9.PbImpl.const 1)).add (fMembership_5 2 ((fMembership_5 (Fintype.card (Fin (C.r 3)))
    ((hMap_9.PbImpl.const (n ^ n)).mul y1Impl)).mul y1Impl))
  have powBoundInProof_2 := (hMap_9.PbImpl.const m₀).mul hMap_9.PbImpl.idImpl
  obtain ⟨ofNatCond, h4⟩ := (((hMap_9.PbImpl.const (N * M)).add (fMembership_5 c3Impl hMap_9.PbImpl.idImpl)).add (x1.add (x2Impl.mul x2Impl))).add
    ((powBoundInProof_2.mul powBoundInProof_2).mul (((z1Impl.mul z1Impl).mul (z1Impl.mul z1Impl)).add ((z1Impl.add (hMap_9.PbImpl.const 1)).mul z1Impl)))
  refine ⟨ofNatCond + 𝓖.sup sz + M + 3, fun a m I s s' x k _ y U N₀ P v 𝒬 w tow hI ht' loc countablePolynomial z0 ad pr r1 r2 addBound hQ =>
    ⟨fun p h => ?_, fun l Y Λ lp Pl hMap_6 => ?_⟩⟩
  · obtain ⟨a, b, c, -, π, i, i0, -, d, -, f⟩ := hQ p h
    exact ⟨a, b, c, f ▸ pow_lt_one₀ zero_le' d i0.ne'⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, 0, one_pos, Nat.one_le_two_pow, fun p h => (ha fun ψ b => ((hQ p h).2.2.2.1 ψ b).1).elim⟩
  subst hI
  replace h4 := h4 (P + Y) (by omega)
  dsimp only at h4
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
  obtain ⟨NF, pairIdentity, f1, f2⟩ := fr l Y Λ hMap_6
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z, 0,
    mul_pos (mul_pos (mul_pos (mul_pos inlInr_2 M0) pairIdentity) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    boundedDegree_13 (spanLeCard_2 (spanLeCard_2 (spanLeCard_2 Nat.lt_two_pow_self.le (boundedDegree_13 f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) c3Impl)))
      (spanLeCard_2 (boundedDegree_13 Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e mvPolynomialInl)) (factorialLePow (eXImpl le_rfl))))
      (boundedDegree_13 (prodLeCard_4 n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun p' h nd O hO => ?_⟩
  obtain ⟨pp, w1Impl, w2Impl, submoduleExpSym, π, j', j0Impl, fromBlocksInProof_2, submoduleInProof_20, hValuationEqMax, mvPolynomialEval⟩ := hQ p' h
  rw [← hO] at w1Impl w2Impl submoduleExpSym submoduleInProof_20 hValuationEqMax mvPolynomialEval
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy smImpl
  replace smImpl : ∀ f, matrixInProof_9 f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    smImpl f a ((aevalIdentity_56 (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition.valuationEqOne_16 O (map_natCast (algebraMap k ℂ) p' ▸ (SiegelModularVarieties.hPowIdentity_8.comapIffValuation_6 O _ _).1 w1Impl) pp nd
  have arithmeticActionDistBound := isUnitInProof_7 (dvd_mul_right _ _) u
  have ub := isUnitInProof_7 (dvd_mul_right _ _) arithmeticActionDistBound
  have submoduleInProof_54 := isUnitInProof_7 (dvd_mul_left _ _) arithmeticActionDistBound
  have isUnitDet := isUnitInProof_7 (dvd_mul_right _ _) ub
  have z1Impl : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have finrankEqSubmodule : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, SiegelModularVarieties.hPowIdentity_8.comapIffValuation_7, map_pow, map_pow] at h; exact h
  have k1Impl : ∀ f : MvPolynomial matrixMvPolynomial_41 ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    (fun f hf => (Ideal.span_le (I := RingHom.ker (mvPolynomialInProof_8 fun ψ : matrixMvPolynomial_41 => ξ (s ψ)))).2 (fun f hf => (aeval_rename _ _ _).symm.trans
      (smImpl (rename (fun ψ : matrixMvPolynomial_41 => s ψ) f) (fun t ρ a c => aeval_rename (fun ψ : matrixMvPolynomial_41 => s ψ) t f ▸ matrixInProof_46 (heightLeFinrank f)
        ((Finset.le_sup hf).trans (by omega)) _ ρ a fun _ => c _) ((aeval_rename _ _ _).trans (r1 f (hCover_6.le (Ideal.subset_span hf))))))
      (hCover_6.ge hf))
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
  refine S.ofRealIdentity_4 uniformPoints_3 powDvdIdeal pu algebraicIndependent aevalIff_3 loc ad pr lp z1Impl w2Impl (fun ψ h => ⟨(submoduleExpSym ψ h).1.le, finrankEqSubmodule (submoduleExpSym ψ h).2⟩) ((SiegelModularVarieties.hPowIdentity_8.comapIffValuation_6 O _ _).1 submoduleInProof_20)
    (fun z h c => (SiegelModularVarieties.hPowIdentity_8.finrankLeDegree O _ _ _).1 (hValuationEqMax ⟨z, h⟩ ((SiegelModularVarieties.hPowIdentity_8.comapIffValuation_6 O _ _).2 c))) (finrankEqSubmodule mvPolynomialEval)
    (Nat.not_dvd_of_pos_of_lt j0Impl (by omega)) (fun O => f2 p hp _ O p0) ?_ (isUnitInProof_7 (dvd_mul_right _ _) submoduleInProof_54) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g g0Impl g1 g2 continuousLinearMapInProof subgroupInProof_2
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, isUnitDet, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, isUnitInProof_7 (dvd_mul_right _ _) isUnitDet, isUnitInProof_7 (dvd_mul_left _ _) submoduleInProof_54, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := n2Impl (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ isUnitInProof_7 ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact subringMembership_12 (.id F) (fun c => subringMembership_6 ξ _) (subringIffIsIntegralElem.2 ⟨q'', hq''.1, (hV' z).2⟩)

end PureShimura.H.TowEqFalseIffTheory
