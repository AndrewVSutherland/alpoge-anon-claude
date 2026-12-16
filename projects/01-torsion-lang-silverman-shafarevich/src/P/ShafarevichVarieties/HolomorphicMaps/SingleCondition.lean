import P.ShafarevichVarieties.HarmonicForms.NodalEqLagrange

noncomputable section

open Complex
open scoped ComplexOrder

namespace ProjectiveVarieties.Hodge.AddValuationCondition

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V)

theorem addIdentity_426 (w : E n) : G.lieLeNorm w = (1 / 2 : ℂ) • (G.i w + (-I) • G.i (I • w)) := by
  rw [NormedAddCommGroupNormedSpaceCond.lieLeNorm, neg_smul, ← sub_eq_add_neg]

theorem starRingEndMapNegEq (j : Fin n) (w : E n) : totalDegreeEqElim j w = w j := rfl
theorem starRingEndIdentity_2 (ξ : E n →L[ℝ] ℂ) (w : E n) : cjImpl ξ w = starRingEnd ℂ (ξ w) := rfl
theorem zIdentity_13 (ξ : E n →L[ℝ] ℂ) : cjImpl (cjImpl ξ) = ξ := by
  apply ContinuousLinearMap.ext
  intro w
  rw [starRingEndIdentity_2, starRingEndIdentity_2, Complex.conj_conj]

theorem singleEqMatrixIdentity (j k : Fin n) : (Pi.single k 1 : E n) j = matrixIdentity_10 j k := by
  rw [Pi.single_apply, matrixIdentity_10]

theorem starRingEndEqMatrixIdentity (j k : Fin n) : starRingEnd ℂ (matrixIdentity_10 j k) = matrixIdentity_10 j k := by
  unfold matrixIdentity_10
  split_ifs <;> simp

theorem aevalIff_3 [FiniteDimensional ℂ V] (hD : SingleCondition) : TwoNegPosLieSubalgebraData G.a G.b G.a' G.b' := by
  have h := (hD n V G).1
  have hI : I * I = -1 := I_mul_I
  refine ⟨fun j k => G.eeImpl _ _, fun j k => G.eeImpl _ _, fun j k => G.eeImpl _ _, fun j k => ?_, fun j k => ?_, fun j k => ?_,
    fun j k => ?_, fun j k => ?_, fun j k => ?_, fun j k => ?_⟩
  · rw [NormedAddCommGroupNormedSpaceCond.a', NormedAddCommGroupNormedSpaceCond.a', addIdentity_426, addIdentity_426]
    exact addEqZero_16 (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · rw [NormedAddCommGroupNormedSpaceCond.a', NormedAddCommGroupNormedSpaceCond.b', addIdentity_426, NormedAddCommGroupNormedSpaceCond.singleInProof_2]
    exact addEqZero_16 (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · rw [NormedAddCommGroupNormedSpaceCond.b', NormedAddCommGroupNormedSpaceCond.b', NormedAddCommGroupNormedSpaceCond.singleInProof_2, NormedAddCommGroupNormedSpaceCond.singleInProof_2]
    exact addEqZero_16 (G.ii _ _) (G.ii _ _) (G.ii _ _) (G.ii _ _) _ _ _
  · refine (h (totalDegreeEqElim j) (Pi.single k 1)).1.trans ?_
    congr 1
    rw [starRingEndMapNegEq, starRingEndMapNegEq, Pi.smul_apply, singleEqMatrixIdentity, smul_eq_mul]
    linear_combination (-(1 / 2 : ℂ) * matrixIdentity_10 j k) * hI
  · refine (h (totalDegreeEqElim j) (Pi.single k 1)).2.1.trans ?_
    rw [← zero_smul ℂ (1 : V →L[ℂ] V)]
    congr 1
    rw [starRingEndMapNegEq, starRingEndMapNegEq, Pi.smul_apply, singleEqMatrixIdentity, smul_eq_mul]
    linear_combination ((1 / 2 : ℂ) * matrixIdentity_10 j k) * hI
  · refine (h (cjImpl (totalDegreeEqElim j)) (Pi.single k 1)).1.trans ?_
    rw [← zero_smul ℂ (1 : V →L[ℂ] V)]
    congr 1
    rw [starRingEndIdentity_2, starRingEndIdentity_2, starRingEndMapNegEq, starRingEndMapNegEq, Pi.smul_apply, singleEqMatrixIdentity, smul_eq_mul, map_mul, starRingEndEqMatrixIdentity, conj_I]
    linear_combination ((1 / 2 : ℂ) * matrixIdentity_10 j k) * hI
  · refine (h (cjImpl (totalDegreeEqElim j)) (Pi.single k 1)).2.1.trans ?_
    congr 1
    rw [starRingEndIdentity_2, starRingEndIdentity_2, starRingEndMapNegEq, starRingEndMapNegEq, Pi.smul_apply, singleEqMatrixIdentity, smul_eq_mul, map_mul, starRingEndEqMatrixIdentity, conj_I]
    linear_combination (-(1 / 2 : ℂ) * matrixIdentity_10 j k) * hI

theorem sumIdentity_502 : G.L 1 = I • ∑ j, G.a j * G.b j := by
  simp [NormedAddCommGroupNormedSpaceCond.L, Matrix.one_apply]

theorem sumIdentity_626 : G.Λ 1 = (-I) • ∑ j, G.b' j * G.a' j := by
  simp [NormedAddCommGroupNormedSpaceCond.Λ, Matrix.one_apply]

theorem sumIdentity_438 (h : TwoNegPosLieSubalgebraData G.a G.b G.a' G.b') : G.T 1 = ∑ k, sumIffAeval G.a G.b G.a' G.b' k := by
  rw [NormedAddCommGroupNormedSpaceCond.T, sumIdentity_502, sumIdentity_626, smul_sub, smul_smul, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, neg_smul, one_smul,
    NormedAddCommGroupNormedSpaceCond.N, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e := h.hAddEqMatrixIdentity k k
  rw [matrixIdentity_10, if_pos rfl, one_smul] at e
  unfold sumIffAeval
  linear_combination (norm := noncomm_ring) - e

theorem projectiveVarieties_47 {X Y : V →L[ℂ] V} (h : G.ContDiffAtCondition_4 X Y) : G.ContDiffAtCondition_4 Y X := fun u v => by
  rw [← G.hStarRingEndIdentity, ← h, G.hStarRingEndIdentity]

theorem mulIdentity_1012 [FiniteDimensional ℂ V] (hP : ProjectiveVarietiesCondition_7) (hD : SingleCondition) (j : Fin n) : G.σ 1 * G.a j = G.b' j * G.σ 1 ∧
    G.σ 1 * G.b' j = G.a j * G.σ 1 ∧ G.σ 1 * G.a' j = G.b j * G.σ 1 ∧ G.σ 1 * G.b j = G.a' j * G.σ 1 :=
  (aevalIff_3 G hD).mulEqSubmonoid hP j _ (by rw [NormedAddCommGroupNormedSpaceCond.σ, sumIdentity_438 G (aevalIff_3 G hD)])

theorem mulIdentitySingleEq [FiniteDimensional ℂ V] (hP : ProjectiveVarietiesCondition_7) (hD : SingleCondition) (j : Fin n) (u v : V) :
    G.q (G.a j u) (G.σ 1 v) = G.q u (G.σ 1 (G.a' j v)) ∧ G.q (G.a' j u) (G.σ 1 v) = G.q u (G.σ 1 (G.a j v)) ∧
    G.q (G.b j u) (G.σ 1 v) = G.q u (G.σ 1 (G.b' j v)) ∧ G.q (G.b' j u) (G.σ 1 v) = G.q u (G.σ 1 (G.b j v)) := by
  obtain ⟨s1, s2, s3Impl, s4Impl⟩ := mulIdentity_1012 G hP hD j
  have q1Impl : G.ContDiffAtCondition_4 (G.a j) (G.b j) := fun u v => G.ofRealIdentity_5 _ u v
  have q2Impl : G.ContDiffAtCondition_4 (G.a' j) (G.b' j) := ((hD n V G).1 0 (Pi.single j 1)).2.2.1
  refine ⟨(q1Impl _ _).trans ?_, (q2Impl _ _).trans ?_, (projectiveVarieties_47 G q1Impl _ _).trans ?_, (projectiveVarieties_47 G q2Impl _ _).trans ?_⟩
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) s3Impl.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) s1.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) s2.symm
  · exact congrArg (fun f : V →L[ℂ] V => G.q u (f v)) s4Impl.symm

theorem topIdentity_54 [FiniteDimensional ℂ V] (hP : ProjectiveVarietiesCondition_7) (hL : PosDefCommuteCondition) {g : FlipCondition n} (hg : g.PosDef) : G.σ g G.top = G.top := by
  have h := (hL n V G g hg).2.2.2.2.2.2.1
  have := ((hP (V →L[ℂ] V) n (G.T g)).2.2.2 V
    (AlgHom.ofLinearMap (ContinuousLinearMap.coeLM ℂ) rfl fun _ _ => rfl) 0 G.top (Nat.zero_le n)
      (h.trans (by simp [existsIdealMvPolynomial]))).2
  rw [pow_zero, one_smul] at this
  exact this

theorem valuePos_114 [FiniteDimensional ℂ V] (hP : ProjectiveVarietiesCondition_7) (hD : SingleCondition) (hL : PosDefCommuteCondition) (u : V) (hu : u ≠ 0) :
    0 < (G.q u (G.σ 1 u)).re := by
  have c := aevalIff_3 G hD
  have ad := mulIdentitySingleEq G hP hD
  refine valuePos_134 (Sum.elim G.a G.b') (Sum.elim G.a' G.b) (fun u => G.q u ∘L G.σ 1) ?_ ?_ ?_ ?_ ?_ ?_ u hu
  · rintro (i | i) (k | k)
    · exact c.aaImpl i k
    · exact c.mulEqZero_6 i k
    · exact (add_comm _ _).trans (c.mulEqZero_6 k i)
    · exact c.hAddEqZero_4 i k
  · rintro (i | i)
    · exact (c.aa' i i).trans (by rw [matrixIdentity_10, if_pos rfl, one_smul])
    · exact ((add_comm _ _).trans (c.hAddEqMatrixIdentity i i)).trans (by rw [matrixIdentity_10, if_pos rfl, one_smul])
  · rintro (i | i) (k | k) hik
    · exact (c.aa' i k).trans (by rw [matrixIdentity_10, if_neg fun e => hik (congrArg _ e), zero_smul])
    · exact c.differentiableOnIdentity i k
    · exact (add_comm _ _).trans (c.hAddEqZero_6 k i)
    · exact ((add_comm _ _).trans (c.hAddEqMatrixIdentity k i)).trans (by rw [matrixIdentity_10, if_neg fun e => hik (congrArg _ e.symm), zero_smul])
  · rintro (i | i) u v
    · exact (ad i u v).1
    · exact (ad i u v).2.2.2
  · rintro (i | i) u v
    · exact (ad i u v).2.1
    · exact (ad i u v).2.2.1
  · intro u hu h
    obtain ⟨s, rfl⟩ := (hD n V G).2.2.2.2.2.2.2.2.2.2.2.1 u fun j => ⟨h (.inl j), h (.inr j)⟩
    have hs : s ≠ 0 := fun e => hu (by rw [e, zero_smul])
    have cardLeIntermediateField : G.q G.top G.top = 1 := G.topEqOne_2
    show 0 < (G.q (s • G.top) (G.σ 1 (s • G.top))).re
    rw [map_smul (G.σ 1), topIdentity_54 G hP hL Matrix.PosDef.one, map_smul (G.q (s • G.top)), map_smulₛₗ G.q, ContinuousLinearMap.smul_apply, cardLeIntermediateField,
      smul_eq_mul, smul_eq_mul, mul_one, Complex.mul_conj, ofReal_re]
    exact normSq_pos.2 hs

end ProjectiveVarieties.Hodge.AddValuationCondition

namespace ProjectiveVarieties.Hodge
open AddValuationCondition

theorem singleCondition_3 : ProjectiveVarietiesCondition_7 → DetPullCondition → ContinuousLinearMapContDiffCondition → SingleCondition → PosDefCommuteCondition → PosDefCommuteCondition_2 := by
  intro hP hgateInProof hΓ hD hL n V _ _ _ G g hg
  obtain ⟨sl, c1, c2, -, linearMapCompLeft, hAaInProof_2, -, -⟩ := hL n V G g hg
  obtain ⟨-, -, A, A', submoduleSubfield_3, -, i1Impl, i2Impl, dA, eg⟩ := (hgateInProof n).2.1 g hg
  obtain ⟨gcdInProof_2, gcdInProof_3, -, -, hAaInProof, -⟩ := hΓ n V G
  obtain ⟨-, -, -, totalDegreeIffEval, matrixInProof_52, -, -, hPowEqDvdPowSelf_2, -⟩ := hD n V G
  obtain ⟨-, -, idealInProof_5, hIdealMatrix, hZDistinct⟩ := (hL n V G 1 Matrix.PosDef.one).2.2.2.2.2.2.2 A submoduleSubfield_3 dA.ne'
  rw [← eg] at idealInProof_5 hIdealMatrix hZDistinct
  have inv : G.Γ A * G.Γ A' = 1 := by rw [← gcdInProof_3, i2Impl, gcdInProof_2]
  have nN : G.Γ A * G.N = G.N * G.Γ A := by
    have : Jm n ∘L A = A ∘L Jm n := ContinuousLinearMap.ext fun y => (submoduleSubfield_3 y).symm
    rw [matrixInProof_52, mul_smul_comm, smul_mul_assoc, (totalDegreeIffEval A _ _ this).1]
  have tNotMem : G.T g * G.Γ A = G.Γ A * G.T 1 := by
    simp only [NormedAddCommGroupNormedSpaceCond.T, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, nN, idealInProof_5, hIdealMatrix]
  have g1 : AevalLagrangeCondition n (G.T 1) := by
    rw [sumIdentity_438 G (aevalIff_3 G hD)]
    exact (aevalIff_3 G hD).grImpl
  have grImpl : AevalLagrangeCondition n (G.T g) := by
    unfold AevalLagrangeCondition at g1 ⊢
    have := aevalIdentity_291 tNotMem (Lagrange.nodal (Finset.range (n + 1)) (existsIdealMvPolynomial n))
    rw [g1, mul_zero] at this
    rw [← mul_one (Polynomial.aeval (G.T g) _), ← inv, ← mul_assoc, this, zero_mul]
  refine ⟨grImpl, ?_, fun u hu => ?_, addIdentity_457 hP sl c1 c2 grImpl, ?_⟩
  · refine ((hP _ n (G.T g)).2.1 G.ContDiffAtCondition_4 (G.T g) (fun u v => rfl) (fun u v => ?_) (fun x x' y y' hx hy => ⟨fun u v => ?_, fun u v => ?_⟩)
      fun c x x' hx u v => ?_).2
    · have e1 := hPowEqDvdPowSelf_2 u v
      have e2 : G.q (G.L g u) v = -G.q u (G.L g v) := (linearMapCompLeft u v).trans (map_neg (G.q u) (G.L g v))
      have e3Impl : G.q (G.Λ g u) v = -G.q u (G.Λ g v) := (hAaInProof_2 u v).trans (map_neg (G.q u) (G.Λ g v))
      show G.q (G.N u + I • (G.L g u - G.Λ g u)) v = G.q u (G.N v + I • (G.L g v - G.Λ g v))
      rw [map_add G.q, map_smulₛₗ G.q, map_sub G.q, map_add (G.q u), map_smul (G.q u), map_sub (G.q u), conj_I,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, e1, e2, e3Impl,
        smul_eq_mul, smul_eq_mul]
      ring
    · show G.q (x u + y u) v = G.q u (x' v + y' v)
      rw [map_add G.q, map_add (G.q u), ContinuousLinearMap.add_apply, hx, hy]
    · exact (hx (y u) v).trans (hy u (x' v))
    · show G.q ((c : ℂ) • x u) v = G.q u ((c : ℂ) • x' v)
      rw [map_smulₛₗ G.q, map_smul (G.q u), ContinuousLinearMap.smul_apply, conj_ofReal, hx]
  · have euImpl : G.Γ A (G.Γ A' u) = u := congrArg (fun f : V →L[ℂ] V => f u) inv
    have hu' : G.Γ A' u ≠ 0 := fun e => hu (by rw [← euImpl, e, map_zero])
    have mvPolynomialSubring : G.Γ A (G.σ 1 (G.Γ A' u)) = G.σ g (G.Γ A (G.Γ A' u)) := congrArg (fun f : V →L[ℂ] V => f (G.Γ A' u)) hZDistinct
    have := hAaInProof A (G.Γ A' u) (G.σ 1 (G.Γ A' u))
    rw [mvPolynomialSubring, euImpl] at this
    rw [this, re_ofReal_mul]
    exact mul_pos dA (valuePos_114 G hP hD hL _ hu')
  · have : G.T g * G.N = G.N * G.T g := ((Commute.refl G.N).add_right ((c1.sub_right c2).smul_right I)).symm.eq
    exact ((hP _ n (G.T g)).1 _ _ this).2.symm

end ProjectiveVarieties.Hodge
