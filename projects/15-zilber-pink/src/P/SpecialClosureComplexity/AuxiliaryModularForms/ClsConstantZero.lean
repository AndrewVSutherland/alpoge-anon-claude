import P.SpecialClosureComplexity.AuxiliaryModularForms.ContinuousGtOfReal
import P.SpecialClosureComplexity.AuxiliaryModularForms.MatrixEqExp
set_option autoImplicit false
noncomputable section

namespace PureShimura.IsAlgebraicSubringCondition_2.Q
open Matrix Complex Asymptotics PureShimura.Z.subringInProof
open SubgroupZModCondition (ValuationLamCondition MvPolynomialIsHomogeneousCondition_2 isAlgebraicIff dNotMemAdjoin)
open W (Le CardCondition aevalIff_2)
open E (snocLast)
open PureShimura.AdelicGaloisAction (expSym_2 isSymmInProof expSym_3 expSym_5 expSym_9)
variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {σ : ℂ ≃+* ℂ} {x y : MatrixMvPolynomialCondition D.n ℝ}

theorem logLeLogHeight {k : snocLast} (h : C.subalgebraInProof k y) (e : ∀ a ∈ k, σ a = a) : ∃ u, C.SrcTgtCoreConditionToRData σ y y u := by
  obtain ⟨⟨x, u, m, c⟩, q⟩ := (C.ex 3 σ three_pos dvd_rfl (e _ h.2.2.1)).imp_left (· y h.1)
  have q := q y x u m c
  obtain ⟨a, n⟩ := Function.ne_iff.1 ((b3Impl C).model.ne y h.1)
  obtain ⟨γ, g, z⟩ := ((b3Impl C).sep x q.2.1 y h.1).1 (lamInProof_9 ((vEqZero_3 q a).2 n) n fun b =>
    (e _ (h.2.2.2 b a)).symm.trans (mapDivSubMembershipEq q a b))
  have := ((AdelicGaloisAction.matrixEqZero_4 D (AdelicGaloisAction.linExpSym C) σ y x u m).2.2.1 γ g).1
  rw [← z] at this
  exact ⟨_, this⟩
theorem elimBound_3 {N u u₀ x'} (p : 0 < N) (h : C.CoreConditionGeneralPosition σ u N x' x) (m : C.SrcTgtCoreConditionToRData σ x x u₀) :
    ∃ γ ∈ D.subMembership 3, x' = arithmeticAction γ x ∧ expSym N (u N * γ.1) (u₀ N) := by
  obtain ⟨v, a, c⟩ := h
  obtain ⟨v', a', i⟩ := C.inv _ _ _ _ a
  have := C.mul _ _ _ _ _ _ _ m a'
  rw [RingEquiv.self_trans_symm] at this
  obtain ⟨γ, g, e, q⟩ := (C.one x (C.wf _ _ _ _ m).1 _ _).1 this
  have := expSym_5 (expSym_9 (i N p)) (expSym_3 (A := u₀ N))
  rw [one_mul, mul_assoc] at this
  exact ⟨γ, g, e, expSym_2 (isSymmInProof (expSym_5 c (q N p))) this⟩
theorem ackBound {ρ m E n w B d s Y : ℝ} {a b : ℕ} (ackBound_4 : 0 < ρ) (subalgebraInProof_4 : 0 < E) (n0 : 0 ≤ n) (finsuppStrictBound : 0 ≤ w) (constantZeroImpl : 0 ≤ B) (d0 : 0 ≤ d)
    (s0 : 0 ≤ s) (hMap_6 : 2 ≤ Y) (h1 : E ≤ Y) (h2 : d ≤ Y) (h3 : s ≤ Y ^ a)
    (h : ρ * m / E - E * (ρ * (n * w)) ≤ 2 * d * s * (ρ * (n * B) + ρ * (n * w) * Y ^ b)) :
    m ≤ n * (w + B) * Y ^ (a + b + 4) := by
  have hMap_4 : 1 ≤ Y := one_le_two.trans hMap_6
  have k : m ≤ E * (n * (E * w + 2 * d * s * (B + w * Y ^ b))) := le_of_mul_le_mul_left (by
    rw [sub_le_iff_le_add, div_le_iff₀ subalgebraInProof_4] at h
    exact h.trans_eq (by ring)) ackBound_4
  have a1 := one_le_pow₀ (n := a + b) hMap_4
  have a2 := one_le_pow₀ (n := b) hMap_4
  calc m ≤ Y * (n * (Y * Y ^ (a + b) * (w + B) + 2 * Y * Y ^ a * (B * Y ^ b + w * Y ^ b))) := by
        refine k.trans ?_
        gcongr
        exacts [h1.trans (le_mul_of_one_le_right (by positivity) a1), le_add_of_nonneg_right constantZeroImpl, le_mul_of_one_le_right constantZeroImpl a2]
    _ = n * (w + B) * (Y ^ (a + b + 2) * 3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (show 3 ≤ Y ^ 2 by nlinarith) (by positivity)).trans_eq
        (by ring)) (by positivity)

theorem clsConstantZero (S : EvenAevalIdentityValuationData) : SubmoduleSubmoduleSubmoduleDep S := by
  intro pf addBoundMinpolyIdentity continuousGtOfReal detNeDiagonal cls matrixEqExp hLogIdentity_7 D cr
  obtain ⟨c, hc⟩ := hLogIdentity_7 D cr
  refine ⟨2 * D.n ^ 2 + 2 * c + 4, fun X B N k x y p v E n w m ψ lv ixImpl isIntegralZMod ho hX constantZeroImpl st h o factorialBound => by_contra fun ne => ?_⟩
  generalize S.C D = C at hc ixImpl isIntegralZMod ho st h o
  obtain ⟨inlInr_2, onePoint_2, cp⟩ := id lv
  obtain ⟨k₀, wt⟩ := (b3Impl C).full
  have aevalMemSubmodule_2 : ∀ i, D.subringInProof_4 N k₀ fun x => C.θ 3 x i := fun i =>
    ⟨(b3Impl C).differentiableAtGtTop i, fun γ g => (HeckeWronskians.P.subringGt wt i).2 γ (AdelicGaloisAction.subMembershipLePow onePoint_2 g)⟩
  obtain ⟨r, tendstoGtAtTop, cjImpl⟩ := continuousGtOfReal D C N k₀ inlInr_2 onePoint_2 wt
  obtain ⟨e, f, e0, isHomogeneousIdentity, hf⟩ := detNeDiagonal D _ (C.θ 3) N k₀ w n B ψ aevalMemSubmodule_2 h r tendstoGtAtTop
  obtain ⟨cl, s, s1, s2, s3Impl⟩ := cls D p E N v.hp.1 cp
  have nz := (b3Impl C).model.ne
  have gMemIdeal : ∀ g ∈ submoduleResidueField D p E N, aevalIff_2 g y ∈ D.X := fun g q => q.1.2 y isIntegralZMod.1
  have ac : ∀ (γ : memPts D.n) g, aevalIff_2 (isAlgebraicIff γ.1 * g) y = arithmeticAction γ (aevalIff_2 g y) := fun γ g => (mulIdentity_18 (algebraMapIffMul γ) g y).trans (arithmeticActionIdentity_13 γ _)
  obtain ⟨-, j, -, E1Impl, -⟩ := st 0 0 0 ⟨(AutomorphicForms.P.subalgebraInProof_6 D).zero_mem, fun _ _ => by simp, fun _ _ _ _ _ _ => by simp⟩ (isBigO_zero _ _)
  have subalgebraInProof_4 : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le E1Impl)
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have xNeZeroIsHomogeneousXNotMem := ho.1
  have := pf p v k _ _ s (fun g => f (aevalIff_2 g y)) (fun g => C.θ 3 (aevalIff_2 g y)) _ _ ((X + 2) ^ (2 * c))
    ((r * (e * m) : ℕ) / E - E * (r * (e * n * w) : ℕ)) isIntegralZMod.2.1 (by positivity) (by positivity) (fun g q => ⟨fun z => ?_,
      (hf _ (gMemIdeal g (s2 q))).1, ?_⟩) fun σ hσ => ?_
  · refine (ackBound (ρ := r * e) (by positivity) subalgebraInProof_4 n.cast_nonneg w.cast_nonneg constantZeroImpl d0 s.card.cast_nonneg (by linarith)
      (by linarith) (by linarith) ((Nat.cast_le.2 s1).trans ((Nat.cast_pow _ _).trans_le
        (pow_le_pow_left₀ subalgebraInProof_4.le (by linarith) _))) ?_).not_gt factorialBound
    push_cast at this
    simpa only [mul_assoc] using this
  · obtain ⟨γ, a, i, z⟩ := (hf _ (gMemIdeal g (s2 q))).2.1 z
    exact ne ⟨_, (cl g (s2 q) γ (AdelicGaloisAction.subMembershipLePow onePoint_2 a)).2 a, i, (congrArg _ (ac γ g)).trans z⟩
  · obtain ⟨g1, ⟨j, l, d⟩, -⟩ := s2 q
    obtain ⟨a, t, t0, b⟩ := hc y isIntegralZMod.1 X g _ xNeZeroIsHomogeneousXNotMem ⟨nz y isIntegralZMod.1, ho.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).2⟩⟩ g1 d
    have := (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 l)
    have := Real.log_natCast_nonneg (p ^ j)
    exact ⟨a, t, t0, fun i => W.ConsInjectiveIffLinearIndependentTheory.mono (b i) ((pow_le_pow_left₀ (by positivity) (by nlinarith) c).trans_eq
      (pow_mul _ 2 c).symm)⟩
  obtain ⟨u, mu⟩ := logLeLogHeight C isIntegralZMod hσ
  obtain ⟨u₀, setoidInProof_21⟩ := logLeLogHeight C ixImpl hσ
  have powMemAddSubmonoid := hσ _ isIntegralZMod.2.2.1
  obtain ⟨f', hUniformBoundsEqBy, hf'⟩ := cjImpl σ y y u _ _ f powMemAddSubmonoid mu isHomogeneousIdentity fun x q => (hf x q).1
  generalize r * (e * n * w) = K at isHomogeneousIdentity hUniformBoundsEqBy hf hf' ⊢
  obtain ⟨x', matrixInProof_6⟩ := gEqInl C inlInr_2 onePoint_2 mu x ixImpl.1
  obtain ⟨γ, g, rfl, cg⟩ := elimBound_3 C inlInr_2 matrixInProof_6 setoidInProof_21
  obtain ⟨v', hCardEqBy_5, comapIffValuation⟩ := matrixInProof_6
  obtain ⟨α, j, a1, a2, a3, a4Impl, l⟩ := st K _ f' ⟨hUniformBoundsEqBy.1, fun x q => by
      obtain ⟨x₁, matrixInProof_6⟩ := gEqInl C inlInr_2 onePoint_2 mu x q
      obtain ⟨t, -, t1, t2⟩ := hf' _ _ matrixInProof_6
      exact leCiSupOfLeLeRflLe v ((congrArg₂ (Le _ K) t2 t1).mpr (actSmul (comapToRingHom (hf _ (C.wf _ _ _ _ matrixInProof_6.choose_spec.1).1).1 σ) t)) (nz x q),
    fun γ a x q t b => by
      rw [hUniformBoundsEqBy.2 γ a x q, pow_mul, smul_left_injective ℂ (nz x q) (b.symm.trans (Z.idealMvPolynomial_2.arithmeticActionDistinct aevalMemSubmodule_2 a q))]; rfl⟩
    (addBoundMinpolyIdentity D C σ _ x v' N _ _ (Option _) (fun i => i.elim f fun i x => C.θ 3 x i ^ K) (fun i => i.elim f' fun i x => C.θ 3 x i ^ K)
      inlInr_2 onePoint_2 powMemAddSubmonoid hCardEqBy_5 (fun i => by cases i; exacts [⟨isHomogeneousIdentity, hUniformBoundsEqBy⟩, ⟨subringGtPow (aevalMemSubmodule_2 _) K, subringGtPow (aevalMemSubmodule_2 _) K⟩])
      (fun x q => (Function.ne_iff.1 (nz x q)).elim fun i n => ⟨some i, pow_ne_zero K n⟩) (fun z z' ⟨t, a, b⟩ => by
        obtain ⟨t, t0, t1, t2⟩ := hf' z z' ⟨t, a, expSym_2 b comapIffValuation⟩
        refine ⟨t ^ K, pow_ne_zero K t0, funext fun i => ?_⟩
        cases i
        exacts [t2, (congrArg (· ^ K) (congrFun t1 _)).trans ((mul_pow _ _ _).trans (congrArg _ (map_pow σ _ _).symm))]) none
      ((hf _ (addSubgroupMembership g ixImpl.1)).2.2 m fun δ a => by
        rw [← AutomorphicForms.P.arithmeticActionIdentity]
        refine o _ (mul_mem (AdelicGaloisAction.subMembershipLePow onePoint_2 a) g) u u₀ ⟨σ, hσ, mu⟩ ⟨σ, hσ, setoidInProof_21⟩ (expSym_2 (expSym_5 expSym_3 ?_) cg)
        simpa using expSym_5 (zModEqOne a) (expSym_3 (A := γ.1))))
  obtain ⟨g', q, matrixInProof_6⟩ := matrixEqExp D C σ y u p E N v.hp.1 lv mu α ⟨a1, ⟨j, a2, a3⟩, a4Impl⟩
  obtain ⟨δ, a, g₀, q₀, rfl⟩ := s3Impl g' q
  obtain ⟨t, t0, t1, t2⟩ := hf' _ _ matrixInProof_6
  have n1 := nz _ (gMemIdeal _ q)
  rw [ac, Z.idealMvPolynomial_2.arithmeticActionDistinct aevalMemSubmodule_2 a (gMemIdeal _ (s2 q₀))] at t1 n1
  rw [ac, isHomogeneousIdentity.2 δ a _ (gMemIdeal _ (s2 q₀)), pow_mul, map_mul, map_pow σ _ K, ← mul_assoc, ← mul_pow] at t2
  have p0 := v.ν.pos (mul_ne_zero t0 ((map_ne_zero σ).2 (left_ne_zero_of_smul n1)))
  refine ⟨g₀, q₀, le_of_mul_le_mul_left (le_of_eq_of_le ?_ (l.trans_eq ?_)) (pow_pos p0 K)⟩
  · exact ((congrArg v.ν t2).trans ((map_mul _ _ _).trans (congrArg (· * _) (map_pow _ _ _)))).symm
  · rw [neg_sub, ← mul_assoc (v.ν _ ^ K), ← mul_pow, Real.mul_iSup_of_nonneg p0.le]
    refine congrArg (· ^ K * _) (iSup_congr fun i => (congrArg v.ν ((congrFun t1 i).trans ?_)).trans (map_mul _ _ _))
    exact (congrArg (t * ·) (map_mul σ _ _)).trans (mul_assoc _ _ _).symm

end PureShimura.IsAlgebraicSubringCondition_2.Q
