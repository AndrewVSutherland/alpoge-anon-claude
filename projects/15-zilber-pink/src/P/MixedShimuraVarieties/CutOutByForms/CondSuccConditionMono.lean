import P.MixedShimuraVarieties.ThetaFormComparison.NumDivDenNatAbsMul
import P.SiegelSubdomainBounds.SubdomainZilberPink.VanishingIdealLie
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.SndInvRelIndex
import P.SiegelModularVarieties.UniformOptimalBounds.AckAckLeAck2
import P.SiegelSubdomainBounds.SubdomainZilberPink.SubgroupRingAut

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B
attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower
open Matrix PureShimura
open SiegelModularVarieties (Pt adjoinLeSubmodule CoreCondition)
open SiegelOptimalBounds (ContainsSpecialLinearImpl E Le MvPolynomialEvalCondition_9 polynomialIdentity_2 integralBoundEqMin up cardLeMinpoly rBound)
open SiegelOptimalBounds.U (A)

theorem SubgroupClosedCondition_2.mono {n : ℕ} {L : LieLattice n} {J Γ} {C C' : ℕ → ℕ} (h : OptimalBound L J Γ C) (l : ∀ δ, C δ ≤ C' δ) : OptimalBound L J Γ C' :=
  fun V v => ⟨(h V v).1, fun δ c => let ⟨a, b, d⟩ := (h V v).2 δ c
    ⟨a, b.trans (l δ), fun W w => let ⟨Z, ⟨T, t1, t2⟩, z⟩ := d W w
      ⟨Z, ⟨T, fun f m => (t1 f m).imp fun _ k => ⟨k.1.trans (l δ), k.2⟩, t2⟩, z⟩⟩⟩
theorem CondSuccCondition.mono {D : Dt} {R R' : ℕ} (h : CondSuccCondition D R) (l : R ≤ R') : CondSuccCondition D R' :=
  ⟨h.1.mono l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩,
    h.2.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).trans (Nat.cast_le.2 l)⟩⟩
theorem comapDistinctCardCarrier {n g m R R' : ℕ} {L : LieLattice n} {J} {c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition L J g m} (h : MatrixCondition_22 c R) (l : R ≤ R') : MatrixCondition_22 c R' :=
  ⟨h.1.trans l, h.2.1.trans l, fun i a b => logHeightBound_2 (h.2.2.1 i a b) l, fun i a b => logHeightBound_2 (h.2.2.2 i a b) l⟩
theorem comapDistinct {n R R' : ℕ} {L : LieLattice n} {J Γ} (h : Index L J Γ R) (l : R ≤ R') : Index L J Γ R' :=
  ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem isHomogeneousIdentity {κ : Type} {a b : ℕ} {P : MvPolynomial κ ℂ} (h : SiegelOptimalBounds.SubfieldWittVectorCondition Set.univ a P) (l : a ≤ b) : SiegelOptimalBounds.SubfieldWittVectorCondition Set.univ b P :=
  ⟨h.1.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.2⟩
theorem aE {m x k a : ℕ} (powBoundCastInjective : ContainsSpecialLinearImpl x) (h : A m x k a) (j : ℕ) : A m x (k + 2 * j) (E j a) := by
  induction j with
  | zero => rwa [SiegelOptimalBounds.rIdentity_4]
  | succ j ih => rw [add_comm j, ← SiegelOptimalBounds.addIdentity_3, mul_add, add_comm (2 * 1), ← add_assoc]; exact ih.E1Impl powBoundCastInjective
theorem computableGtPow_5 (M y : ℕ) (b : ContainsSpecialLinearImpl y) (l : M ≤ y) (n : ℕ) : A 3 y (3 * n) ((fun δ => ack 8 (δ + M + 3))^[n] y) := by
  induction n with
  | zero => exact A.subInProof_2 le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (A.analyticAtIdentity b (Le.add (Le.add (Le.subInProof_2 ih) (Le.subInProof_2 (A.subInProof_2 l))) Le.ackBound)).polynomialIdentityAckLeAck
theorem fin (x : ℕ) : ack 10 (x + 65536 + 400) ≤ ack 12 (x + 1) := by
  have a : x + 12 ≤ ack 12 x := (add_comm x 12).trans_le (add_lt_ack 12 x).le
  refine le_trans ?_ ((ack_le_ack (le_refl 11) a).trans_eq (ack_succ_succ 11 x).symm)
  refine SiegelOptimalBounds.U.ackBound_19 10 (y := x + 11) (le_trans ?_ (SiegelOptimalBounds.U.ackBound_19 10 (y := x + 10) (add_lt_ack _ _).le))
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 10 by norm_num) le_rfl)
  have := Nat.lt_two_pow_self (n := x)
  rw [ack_three, show 10 + 1 + (x + 10) + 3 = x + 24 by ring, pow_add]
  omega
theorem ackBound {s g R M N q b Δ R' δ : ℕ} (g1 : g ≤ E 8 (s + 65536)) (r : R = E 8 (s + 65536) + E 20 (SiegelOptimalBounds.subMembership g)) (m : M ≤ E 21 R) (n : N ≤ M)
    (q1Impl : q ≤ R) (b1Impl : b ≤ E 1 M) (d : Δ ≤ E 60 R) (r' : R' ≤ E 60 R) :
    E 1 (2 * q * b * ((fun δ => ack 8 (δ + M + 3))^[g ^ 2 + 2] (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) ^ (g ^ 2 + 2) + 4 ^ g) + R') ≤
      ack 12 (δ + s + 1) := by
  refine le_trans ?_ (fin (δ + s))
  have powBoundCastInjective : ContainsSpecialLinearImpl (δ + s + 65536) := Nat.le_add_left _ _
  have a0 : A 4 (δ + s + 65536) 16 (E 8 (s + 65536)) := aE powBoundCastInjective (A.subInProof_2 (k := 0) (by omega)) 8
  have elimMono : A 4 (δ + s + 65536) 16 g := g1.trans a0
  have a1 : A 4 (δ + s + 65536) 21 (SiegelOptimalBounds.subMembership g) := A.analyticAtIdentity powBoundCastInjective (Le.primrecGtFactorial (Le.subInProof_2 (A.analyticAtIdentity powBoundCastInjective (Le.add (Le.subInProof_2 elimMono) Le.ackBound)).polynomialIdentityAckLeAck))
  have a2 : A 4 (δ + s + 65536) 63 R := r.trans_le (A.analyticAtIdentity powBoundCastInjective (Le.add (Le.subInProof_2 a0.mono) (Le.subInProof_2 (aE powBoundCastInjective a1 20))))
  have a3 : A 4 (δ + s + 65536) 183 (E 60 R) := aE powBoundCastInjective a2 60
  have am : A 4 (δ + s + 65536) 183 M := (up m).trans a3
  have differentiableOnIdentity : A 4 (δ + s + 65536) 185 b := b1Impl.trans (am.E1Impl powBoundCastInjective)
  have a4Impl : A 4 (δ + s + 65536) 186 (ack 8 (Δ + M + 3)) := (A.analyticAtIdentity powBoundCastInjective (Le.add (Le.add (Le.subInProof_2 (d.trans a3)) (Le.subInProof_2 am)) Le.ackBound)).polynomialIdentityAckLeAck
  have ackBound_2 : A 4 (δ + s + 65536) 187 (E 1 (δ + R')) := (A.analyticAtIdentity powBoundCastInjective (Le.add (Le.subInProof_2 (A.subInProof_2 (by omega))) (Le.subInProof_2 (r'.trans a3)))).E1Impl powBoundCastInjective
  have l : M + 65536 ≤ ack 8 (Δ + M + 3) := by
    refine le_trans ?_ (SiegelOptimalBounds.U.ackBound_19 7 (y := Δ + M + 2) (SiegelOptimalBounds.U.ackBound_19 7 (y := Δ + M + 1) (add_lt_ack _ _).le))
    refine le_trans ?_ (ack_le_ack (show 3 ≤ 7 by norm_num) (add_lt_ack _ _).le)
    have := Nat.lt_two_pow_self (n := Δ + M)
    rw [ack_three, show 7 + (7 + 1 + (Δ + M + 1)) + 3 = Δ + M + 19 by ring, pow_add _ _ 19]
    omega
  have ackBound_3 : A 4 (δ + s + 65536) 189 (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) := A.analyticAtIdentity powBoundCastInjective (Le.add (Le.mul (Le.subInProof_2
    (d.trans a3.mono)) (Le.mul (Le.mul Le.ackBound (Le.subInProof_2 differentiableOnIdentity.mono)) (Le.subInProof_2 ackBound_2))) (Le.subInProof_2 a4Impl.mono))
  have i := computableGtPow_5 M (Δ * (2 * b * E 1 (δ + R')) + ack 8 (Δ + M + 3)) (le_trans (by omega) (l.trans (Nat.le_add_left _ _)))
    (le_trans (by omega) (l.trans (Nat.le_add_left _ _))) (g ^ 2 + 2)
  have gg : ∀ k j, Le (j + 3) (ack (4 + 6) (δ + s + 65536 + (16 + k))) (g ^ 2 + 2) := fun k j =>
    Le.add (Le.pow (Le.subInProof_2 (elimMono.mono (Nat.le_add_right _ _))) Le.ackBound) Le.ackBound
  have a7 := i.trans (A.analyticAtIdentity powBoundCastInjective (Le.add (Le.subInProof_2 ackBound_3) (Le.mul Le.ackBound (gg 173 _)))).polynomialIdentityAckLeAck
  exact ((A.analyticAtIdentity powBoundCastInjective (Le.add (Le.mul (Le.mul (Le.mul Le.ackBound (Le.subInProof_2 (q1Impl.trans a2.mono))) (Le.subInProof_2 differentiableOnIdentity.mono)) (Le.add (Le.pow (Le.subInProof_2 a7)
    (gg 176 _)) (Le.pow Le.ackBound (Le.subInProof_2 elimMono.mono)))) (Le.subInProof_2 (r'.trans a3.mono)))).E1Impl powBoundCastInjective).mono

theorem top (pt : SymplecticEmbeddingZilberPink.FamIsAlgClosedCondition) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) : HImageDisjointAckConditionCondition := fun commuteRefl bal convexOnIcc den sep colLeSpan evalEqAlgebraMap mul isAlgebraicInProof_9 evalIdentityDetDistinct fib algInProof_12 mvPolynomialLeFinrank traceIdentity_3 pullIdentity ixImpl good powBoundInProof_36
    n L J₀ Γ s g₀ m₀ c₀ h₀ h₁ h₂ h₃ h₄ => by
  let D : Dt := ⟨n, L, J₀, h₀⟩
  have n0 : CondSuccCondition D (s + 65536) := ⟨Nat.le_add_left _ _, ⟨h₁.1.trans (Nat.le_add_right _ _), fun i j k => (h₁.2 i j k).trans
    (Nat.cast_le.2 (Nat.le_add_right _ _))⟩, h₄.imp fun _ a => ⟨a.1, fun i => (a.2 i).trans (Nat.cast_le.2 (Nat.le_add_right _ _))⟩⟩
  obtain ⟨g, m, c, q, q0, q1Impl, cs, fromBlocksIdentity⟩ := bal D g₀ m₀ c₀ _ n0 (comapDistinctCardCarrier h₃ (Nat.le_add_right _ _))
  obtain ⟨y, u, tr, -⟩ := commuteRefl D _ n0
  choose! τ natDegreeEqQ using on g _ m _ _ c D.mem
  obtain ⟨R, hR⟩ : ∃ R, R = E 8 (s + 65536) + E 20 (SiegelOptimalBounds.subMembership g) := ⟨_, rfl⟩
  have r1 : E 8 (s + 65536) ≤ R := (Nat.le_add_right _ _).trans_eq hR.symm
  have r2 : E 20 (SiegelOptimalBounds.subMembership g) ≤ R := (Nat.le_add_left _ _).trans_eq hR.symm
  have n1 := n0.mono ((rBound 8 _).trans r1)
  have b := n1.1
  have c1 := comapDistinctCardCarrier cs r1
  have g0Impl := good g _ (Nat.factorial_pos _) dvd_rfl
  have residueEqZero : (0 : ℝ) < 1 / SiegelModularVarieties.N.polynomialIdentity g := one_div_pos.2 (by exact_mod_cast SiegelModularVarieties.N.polynomialIdentityPos g)
  have aevalIff_2 : (1 / SiegelModularVarieties.N.polynomialIdentity g : ℝ)⁻¹ ≤ R := by rw [one_div, inv_inv]; exact_mod_cast g0Impl.red.2.2.trans r2
  have fractionRingAlgebraMap : ∀ k, ArithmeticActionSubmoduleCondition g (E k R) := fun k => ⟨_, residueEqZero, SiegelOptimalBounds.xBound_4 k aevalIff_2, fun σ h => (g0Impl.red.1 σ h).imp fun _ => g0Impl.red.2.1 _⟩
  obtain ⟨B, b1Impl, comapIffValuation⟩ := convexOnIcc D g m c R n1 c1 q τ q0 fromBlocksIdentity natDegreeEqQ
  obtain ⟨N₀, d1, d2⟩ := den D g m c R n1 c1
  obtain ⟨N, inlInr_2, submoduleMatrix, sp⟩ := sep D g m c R n1 c1 (SiegelOptimalBounds.rIdentity_4 R ▸ fractionRingAlgebraMap 0) τ natDegreeEqQ
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * N * SiegelOptimalBounds.subMembership g := ⟨_, rfl⟩
  have M0 : 0 < M := (Nat.mul_pos (Nat.mul_pos three_pos inlInr_2) (Nat.factorial_pos _)).trans_eq hM.symm
  have M1Impl : M ≤ E 21 R := hM.trans_le (polynomialIdentity_2 b (.mul (.mul .ackBound (.subInProof_2 submoduleMatrix)) (.subInProof_2 (cardLeMinpoly _ ((rBound 20 _).trans r2)))))
  have M2 : ∀ k, E k M ≤ E (k + 21) R := fun k => (SiegelOptimalBounds.stepIffWIdentityLe k M1Impl).trans_eq (SiegelOptimalBounds.addIdentity_3 _ _ _)
  have minpolyIdentity : SiegelOptimalBounds.subMembership g ∣ M := by rw [hM]; exact dvd_mul_left _ _
  obtain ⟨bM, intermediateFieldInProof_7⟩ := SiegelOptimalBounds.U.containsSpecialLinearLeM M0 minpolyIdentity
  obtain ⟨lv, algebraMapIdentity_3, submoduleInProof_37⟩ := mvPolynomialLeFinrank g M M0 minpolyIdentity
  obtain ⟨submoduleInProof_8, cg⟩ := mul g M _ lv.1
  obtain ⟨𝒥, polynomialMvPolynomial⟩ := evalEqAlgebraMap D g _ τ B q y u comapIffValuation tr
  have fx : ∀ v : MatrixMvPolynomialCondition D.n ℝ, W.matrixInProof_6 1 *ᵥ v = v := fun v => by rw [show W.matrixInProof_6 1 = 1 from PureShimura.L.matrixEqOne, one_mulVec]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (memPts D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ adjoinLeSubmodule g M, IsNeronIsProperCondition τ γ δ :=
    ⟨(InvariantKernel.R.PrImpl comapIffValuation 1 ⊓ (adjoinLeSubmodule g M).comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x ⟨hx, fx x⟩⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  have lm : submoduleRatFunc τ M Λ := ⟨hΛ, fun δ d x hx x' hx' e => by
    have natDegreeBound : (N : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (by rw [hM]; exact ((dvd_mul_left N 3).mul_right _).mul_left 2)
    obtain k | k := (good g M M0 minpolyIdentity).base.idealIdentity_2 δ d
    · exact sp δ (fun i j => natDegreeBound.trans (k i j)) x hx x' hx' e
    have valuationSubringInProof_2 := fun x hx => SubdomainZilberPink.Top.arithmeticActionIdentity_28 SiegelModularVarieties.zmultiplesInProof δ (natDegreeEqQ x hx).1.1
    obtain ⟨γ, t⟩ := sp ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => natDegreeBound.trans (by
      rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (valuationSubringInProof_2 x hx).symm)
    exact ⟨γ, t.1, fun x hx => (t.2 x hx).trans (valuationSubringInProof_2 x hx)⟩⟩
  have i1Impl := colLeSpan D g _ τ B q (2 * M ^ 2) (E 22 R) Λ (n1.mono (rBound _ _)) comapIffValuation (fractionRingAlgebraMap 22) (cardLeMinpoly _ c1.1) (up b1Impl) (cardLeMinpoly _ (q1Impl.trans r1))
    (by positivity) (polynomialIdentity_2 b (.mul .ackBound (.pow (.subInProof_2 M1Impl) .ackBound))) (fun γ h => ((hΛ γ).1 h).elim fun _ k => InvariantKernel.R.subgroupEquiv_2 k.2.1)
    fun γ δ k t => (hΛ γ).2 ⟨δ, cg δ k, t⟩
  have ad := SymplecticEmbeddingZilberPink.B.subIff_2 SiegelModularVarieties.submoduleIdentityLie (natDegreeEqQ _ AutomorphicForms.P.mvPolynomialEqSum)
  obtain ⟨⟨Z, z1Impl, z2Impl⟩, up'⟩ := algInProof_12 g M _ _ _ lv ad (fib g M _ _ (E 44 R) N₀ _ _ (good g M M0 minpolyIdentity) algebraMapIdentity_3 (up (M2 20)) (M2 23)
    ((powBoundInProof_36 g _ R b c1.1 residueEqZero aevalIff_2).mono (SiegelOptimalBounds.castLeRBound le_rfl)) ad d2 (up d1))
  rw [SiegelOptimalBounds.addIdentity_3] at i1Impl z1Impl up'
  have b0Impl : 0 < 8 * M ^ 2 * (Fintype.card (SiegelModularVarieties.toLexInProof g M)).factorial := by positivity
  have b2Impl : 8 * M ^ 2 * (Fintype.card (SiegelModularVarieties.toLexInProof g M)).factorial ≤ E 1 M := integralBoundEqMin bM (.mul (.mul .ackBound (.pow (.subInProof_2 le_rfl) .ackBound))
    (.primrecGtFactorial (.lamInProof_2 (by simp) (.pow (.subInProof_2 le_rfl) (.add (.subInProof_2 intermediateFieldInProof_7) (.subInProof_2 intermediateFieldInProof_7))))))
  have ev : Even (8 * M ^ 2 * (Fintype.card (SiegelModularVarieties.toLexInProof g M)).factorial) := ((show Even 8 by decide).mul_right _).mul_right _
  generalize 8 * M ^ 2 * (Fintype.card (SiegelModularVarieties.toLexInProof g M)).factorial = β at submoduleInProof_8 b0Impl b2Impl ev
  have cm : Monotone fun δ => ack 8 (δ + M + 3) := fun _ _ h => ack_le_ack le_rfl (by omega)
  have am : Monotone fun k => E (2 + 44) R * (2 * β * k) + ack 8 (E (2 + 44) R + M + 3) := fun _ _ h => by beta_reduce; gcongr
  have t3Impl : 3 ∣ M := by rw [hM]; exact (dvd_mul_right 3 N).mul_right _
  refine SubgroupClosedCondition_2.mono (ixImpl D Λ Γ _ _ (b.E _) i1Impl (comapDistinct h₂ (cardLeMinpoly _ ((Nat.le_add_right _ _).trans ((rBound 8 _).trans r1)))) ?_
    (pullIdentity D g m c τ M Λ _ (fun ω => 2 * q * β * (ω + 4 ^ g)) _ natDegreeEqQ lv lm am
      (fun x => (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (isAlgebraicInProof_9 D g m c τ M _ Λ _ β 𝒥 natDegreeEqQ lv.1 t3Impl lm (by omega) b0Impl ev submoduleInProof_8 polynomialMvPolynomial) (fun k f h => ?_) fun δ V v o =>
        traceIdentity_3 g M _ _ _ V lv cm (fun x => le_trans (by omega) (lt_ack_right 8 _).le) submoduleInProof_37 z2Impl.1 (((submoduleInProof_37 _ Z z1Impl).2.2 _ z2Impl).imp fun _ k =>
          ⟨fun P p => isHomogeneousIdentity (k.1 P p) (Nat.le_add_left _ _), k.2⟩) v o))
    fun δ => ackBound cs.1 hR M1Impl le_rfl (q1Impl.trans r1) b2Impl (up le_rfl) (up le_rfl)
  · exact fun _ _ h => Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left (cm.iterate _ (am h)) _) _)
  obtain ⟨w, w1Impl, w2Impl⟩ := evalIdentityDetDistinct D g m c τ M _ Λ _ β 𝒥 natDegreeEqQ lv.1 t3Impl lm (by omega) b0Impl ev submoduleInProof_8 polynomialMvPolynomial k f h
  have e : τ '' cardIdentity_2 D f = {σ ∈ SiegelModularVarieties.existsSurjectiveMapRingHom c.prodMemF | w σ = 0} := Set.ext fun σ => ⟨by
    rintro ⟨x, hx, rfl⟩
    exact ⟨(natDegreeEqQ x hx.1).1, (w2Impl x hx.1).2 hx⟩, fun ⟨h1, h2⟩ => by
      obtain ⟨x, hx, o⟩ := pt g _ m _ _ c D.mem σ h1
      obtain rfl : τ x = σ := (SiegelModularVarieties.coefficientNormInProof_2 g).2.1 (natDegreeEqQ x hx).1.1 h1.1 ((natDegreeEqQ x hx).2.trans o.2.symm)
      exact ⟨x, (w2Impl x hx).1 h2, rfl⟩⟩
  rw [e]
  exact ⟨(up' _ w w1Impl).1, fun Y y1Impl y2 hRLeY => ((up' _ w w1Impl).2 Y y1Impl y2 hRLeY).imp fun _ k => ⟨isHomogeneousIdentity k.1 (Nat.le_add_right _ _), k.2⟩⟩

end PureShimuraBounds.B
