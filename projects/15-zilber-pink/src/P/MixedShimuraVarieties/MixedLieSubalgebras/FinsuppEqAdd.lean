import P.MixedShimuraVarieties.MixedLieSubalgebras.StarIdentity
import P.MixedShimuraVarieties.MixedLieSubalgebras.ContainsSpecialLinearPolynomial
import P.MixedShimuraVarieties.CutOutByForms.PtrHp
import P.MixedShimuraVarieties.MixedLieSubalgebras.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.matrixInProof_16
open PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData
open SiegelOptimalBounds (E Le)
open MixedSiegelBounds.S (ad evalGtIdentity evalIdentity_4 finrankEqSubmodule)
attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower

theorem topEqLam {Q n n' n'' M i x r w e c K z N B : ℕ} (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl Q) (hn : n ≤ Q) (h1 : n' ≤ Q) (h2 : n'' ≤ Q) (hM : M ≤ Q) (hi : i ≤ Q)
    (hr : r ≤ Q) (hx : x ≤ r * r + 1) (he : e ≤ Q) (hc : c ≤ Q) (hK : K ≤ Q) (hz : z ≤ i.factorial * (4 * M) ^ (x * i) * (M ^ n') ^ n')
    (hw : w ≤ Q * Q) (hB : B ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n))) + (2 * c + 2) * (n'' * n''))) :
    z * B + 1 ≤ (N + 2) ^ E 1 Q ∧ (w + 1) * (K * (i ^ x * (z * B))) + 1 ≤ (N + 2) ^ E 1 Q := by
  have A : ∀ {a}, a ≤ Q → Le 0 Q a := .subInProof_2
  have n1 : Le 0 Q 1 := .ackBound
  have n2Impl : Le 0 Q 2 := .ackBound
  have powBoundInProof_3 : Le 0 Q 4 := .ackBound
  have ofRealIdentity : Le 2 Q x := (ad (evalGtIdentity (A hr) (A hr)) n1).lamInProof_2 hx
  have cg : Le 9 Q z := ((evalGtIdentity (evalGtIdentity (A hi).primrecGtFactorial (evalIdentity_4 (evalGtIdentity powBoundInProof_3 (A hM)) (evalGtIdentity ofRealIdentity (A hi)))) (evalIdentity_4 (evalIdentity_4 (A hM) (A h1)) (A h1))).lamInProof_2 hz).mono (by norm_num)
  have c2 := ad (A hn) (A hn)
  have ce : Le 98 Q _ := (ad (evalGtIdentity (ad n2Impl (A he)) (evalGtIdentity (evalGtIdentity c2 c2) (evalGtIdentity c2 c2))) (evalGtIdentity (ad (evalGtIdentity n2Impl (A hc)) n2Impl) (evalGtIdentity (A h2) (A h2)))).mono (by norm_num)
  have fin : ∀ a, Le 98 Q a → a * B + 1 ≤ (N + 2) ^ E 1 Q := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hB)).trans ((finrankEqSubmodule _ _ _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (SiegelOptimalBounds.integralBoundEqMin hR (h.add ce))))
  refine ⟨fin _ (cg.mono (by norm_num)), le_of_eq_of_le ?_ (fin _ ((evalGtIdentity (ad ((evalGtIdentity (A le_rfl) (A le_rfl)).lamInProof_2 hw) n1)
    (evalGtIdentity (A hK) (evalGtIdentity (evalIdentity_4 (A hi) ofRealIdentity) cg))).mono (by norm_num)))⟩
  ring

theorem finsuppEqAdd_3 (a : SubmoduleFrameSubalgebraEmbGraphData) (x₀ : LieCanonicalHeightsAddBoundGraphData) (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (expLeNorm : IsOpenIsConnectedCondition_2) (fx : SiegelOptimalBounds.subgroupRingAut) (finrankIdentity_2 : SiegelModularVarieties.N.ArithmeticActionPolynomialIdentity) (idealIdentity : MixedSiegelBounds.SubringSubCondition_2) (ms : OptimalSubvarieties.ContainsSpecialLinearLieCondition)
    (denIsIntegral : PureShimuraBounds.K.IsIntegralFactorialCondition) : BallCondition_9 := by
  intro F S pxImpl cn g M lv ⟨r, 𝔲, D, B⟩ f R finiteTypeEqSpec
  have grImpl := pxImpl.grImpl.1
  have addLePow_2 : MixedSiegelBounds.subringInProof 6 g M := lv.mono (by norm_num) le_rfl
  have lt := rStrictBound grImpl R
  have ft' := matrixCastNeZero finiteTypeEqSpec lt.le
  replace cn : addSubgroupToAffine (intermediateFieldIdentity (OptimalSubvarieties.co (r := r) M) ((S.C B.D).θ M)) (F R) (F (F R)) := cn g M addLePow_2 _ f _ ft'
  obtain ⟨⟨finiteTypeEqSpec, f1, f2, -⟩, s1, -, s3Impl, -⟩ := finiteTypeEqSpec
  dsimp only at finiteTypeEqSpec f1 f2 s1 s3Impl
  have hg := (idealIdentity g M addLePow_2).good
  obtain ⟨m1, prodEqMul⟩ := (idealIdentity g M addLePow_2).pure.1.1.le
  have hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R := s1.1
  have intermediateFieldFrame : 65536 ≤ R := hR
  have g1 : g ≤ R := (Nat.le_add_right _ _).trans finiteTypeEqSpec.2
  have r1 : r ≤ R := (Nat.le_add_left _ _).trans finiteTypeEqSpec.2
  have h3 : 3 ∣ M := lv.aDvdM three_pos (SiegelOptimalBounds.cardLeMinpoly _ (by omega))
  have hb := ((S.C B.D).base M lv.1 h3).1
  obtain ⟨e, e1, ms⟩ := MixedSiegelBounds.S.containsSpecialLinearMono_2 finrankIdentity_2 ms g M addLePow_2 r R finiteTypeEqSpec
  obtain ⟨G, g2, hG⟩ := cardBound_12 (r := r) (B := B) a x₀ lv.1 (dvd_trans ⟨2, rfl⟩ hg.maxIdentity.2.1)
  have red : ∀ z ∈ B.X r, ∃ γ, OptimalSubvarieties.baseVarInProof γ ∧ ∃ δ ∈ B.D.subMembership 3, subringInProof_35 (F R) (valuationStrictBound γ δ z) := fun z m =>
    let ⟨γ, u, v⟩ := OptimalSubvarieties.PolynomialBounds.mvPolynomialEqAlgebraMap_4 a.G.f.coeffX a.l.extInProof_7 a.l.extInProof_10 a.l.extInProof_8 finrankIdentity_2 m.1
    let ⟨δ, u', v'⟩ := (pxImpl.red _ R s1).1 _ m.2
    ⟨γ, u, δ, u', v, v'⟩
  have q0 : R ≤ F^[3] R := powBoundInProof_28 (m := 0) grImpl (by norm_num) R
  have q1Impl : F R ≤ F^[3] R := powBoundInProof_28 (m := 1) grImpl (by norm_num) R
  have q2Impl : F (F R) ≤ F^[3] R := powBoundInProof_28 (m := 2) grImpl (by norm_num) R
  have q3Impl : F (E 9 (F R)) ≤ F^[3] R := powBoundInProof_66 grImpl (ackBoundPowBound (m := 1) grImpl (hR.mono lt.le) le_rfl)
  have q4Impl : ∀ k ≤ 999, E k R ≤ F R := fun k l => ackBoundPowBound (m := 0) grImpl hR le_rfl l
  have up : E 1 (F^[3] R) ≤ PureShimuraBounds.casesZero F R := (ackBoundPowBound grImpl (hR.mono q0) le_rfl).trans (powBoundInProof_28 (n := 99) grImpl (by norm_num) R)
  have hLeTransIdentity_32 := (pxImpl.nm.nm _ M R s1 ⟨lv.1, h3, m1.trans finiteTypeEqSpec.1⟩).r
  refine ⟨?_, fun N => ?_⟩
  · obtain ⟨𝔥, T, t1, t2, t3Impl⟩ := OptimalSubvarieties.PolynomialBounds.aMembershipSubalgebra a.G a.l D hR g1 r1
    have c := ((q4Impl 9 (by norm_num)).trans q1Impl).trans ((SiegelOptimalBounds.rBound 1 _).trans up)
    have y0Impl : B.D.y₀ ∈ B.D.X := N.EventuallyNhdsIffBallGermTheory.y0Impl
    refine ⟨(𝔥, ⊤), (T, B.D.y₀), ⟨t1, MixedShimura.L.filterMembership ⟨t1.1, y0Impl⟩, fun _ _ _ _ => trivial, L.yMemSubmodule⟩, ⟨OptimalSubvarieties.prodLeDegree t2 c, 1,
      le_trans (by omega) ((SiegelOptimalBounds.rBound 9 R).trans c), one_pos, fun v => ⟨v, trivial, fun _ _ => by simp⟩⟩, Set.ext fun z => ⟨fun m => ?_, ?_⟩⟩
    · obtain ⟨γ, u, T', v, w⟩ := t3Impl.le m.1
      exact ⟨γ, u, 1, one_mem _, (T', z.2), ⟨v, MixedShimura.L.filterMembership ⟨v.1, m.2⟩, L.yMemSubmodule⟩, Prod.ext w (arithmeticActionEqY_3 _).symm⟩
    · rintro ⟨γ, u, δ, v, y, w, rfl⟩
      exact ⟨OptimalSubvarieties.arithmeticActionMembership a.G a.l (OptimalSubvarieties.baseVarInProof_2 a.l u) w.1.1, mvPolynomialInProof_2.arithmeticActionMembership x₀.lv v (MixedShimura.L.xMembership_6 w.1.1 w.2.1).2⟩
  obtain ⟨𝒩, n1, subringInProof_503⟩ := mvPolynomialLeFinrank (b := F R) x₀ ms (fun y q => containsSpecialLinearPolynomial a finrankIdentity_2 denIsIntegral g r B _ (g1.trans lt.le) ft'.2 y q.1 q.2)
    (pxImpl.red _ _ (castLeMatrix s3Impl (lt.le.trans (SiegelOptimalBounds.rBound 9 _)))).2.1 N
  have nu := fun w (hw : w ≤ F^[3] R * F^[3] R) => topEqLam (i := Fintype.card (SiegelModularVarieties.toLexInProof g M)) (x := Fintype.card (OptimalSubvarieties.Ox r)) (hR.mono q0)
    (finiteTypeEqSpec.2.trans q0) (s1.2.1.1.trans q0) (s3Impl.2.1.1.trans q0) ((m1.trans finiteTypeEqSpec.1).trans q0)
    (le_trans (by simpa [two_mul] using prodEqMul.trans finiteTypeEqSpec.1) q0) (r1.trans q0) (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp)))
    ((e1.trans (q4Impl 29 (by norm_num))).trans q1Impl) q3Impl q2Impl (g2.trans_eq (by rw [Fintype.card_prod])) hw n1
  replace up := Nat.pow_le_pow_right (n := N + 2) (Nat.succ_pos _) up
  refine ⟨(ncardLeCard a x₀ hg hb traceMemSpan l1 red hG subringInProof_503).trans ((Nat.le_succ _).trans ((nu 0 (Nat.zero_le _)).1.trans up)), fun Z h1 h2 c => ?_⟩
  have mvPolynomialInProof_9 := (f.spec.sub Z h1).1
  obtain ⟨P, p1, ⟨⟨k, p2, p3Impl⟩, -⟩, primrecGtPair⟩ := MixedSiegelBounds.S.pNeAlgebraicNumbers fx f.model f.spec (mem_algebraicClosure_iff.2 f.alg) h1 rfl
    (cardBox a x₀ hg hb traceMemSpan l1 red hG subringInProof_503 expLeNorm cn D (fun i => (f2 i).trans_lt lt) (by omega) mvPolynomialInProof_9.1 h2) c
  rw [Fintype.card_fun (α := OptimalSubvarieties.Ox r)] at p2
  exact ⟨P, p1, ⟨⟨k, p2.trans ((nu _ ((SiegelOptimalBounds.SubmoduleCondition_4.dimBound fx f.model mvPolynomialInProof_9).trans (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul (f1.trans q0) (hLeTransIdentity_32.trans q1Impl)))).2.trans up), p3Impl⟩, fun _ => trivial⟩, primrecGtPair⟩
end MixedShimuraBounds.matrixInProof_16
