import P.SiegelModularVarieties.UniformOptimalBounds.HImageDisjoint
import P.SiegelModularVarieties.UniformOptimalBounds.AckAckLeAck

set_option autoImplicit false
namespace SiegelOptimalBounds.U
open SiegelModularVarieties

theorem ackBound_19 (m : ℕ) {a y : ℕ} (h : a ≤ ack (m + 1) y) : ack m a ≤ ack (m + 1) (y + 1) := by
  rw [ack_succ_succ]; exact ack_le_ack le_rfl h
theorem ackBound_10 (k R : ℕ) : E k R ≤ ack 5 (R + 2 * k) := ackBound_12 (lt_ack_right 5 R).le k
def A (m x k a : ℕ) : Prop := a ≤ ack (m + 6) (x + k)
namespace A
variable {m x k a : ℕ}
theorem mono {k' : ℕ} (h : A m x k a) (hk : k ≤ k' := by norm_num) : A m x k' a :=
  h.trans (ack_le_ack le_rfl (Nat.add_le_add_left hk x))
theorem subInProof_2 (h : a ≤ x) : A m x k a := h.trans ((Nat.le_add_right x k).trans (lt_ack_right _ _).le)
theorem polynomialIdentityAckLeAck {r : ℕ} (h : A m x k a) (hr : r ≤ m + 5 := by norm_num) : A m x (k + 1) (ack r a) :=
  (ack_le_ack hr le_rfl).trans (ackBound_19 (m + 5) h)
theorem expIdentity_5 (powBoundCastInjective : ContainsSpecialLinearImpl x) (h : a ≤ E 1 (_root_.ack (m + 6) (x + k))) : A m x (k + 2) a := by
  have h1 : A m x (k + 1) (_root_.ack (m + 6) (x + k) + 2 * 1) := by
    refine le_trans ?_ (polynomialIdentityAckLeAck (r := 2) (show A m x k _ from le_rfl) (by omega))
    rw [ack_two]; omega
  exact (h.trans (ackBound_10 1 _)).trans (h1.polynomialIdentityAckLeAck (by omega))
theorem factorialBound (powBoundCastInjective : ContainsSpecialLinearImpl x) : ContainsSpecialLinearImpl (_root_.ack (m + 6) (x + k)) := powBoundCastInjective.mono (subInProof_2 le_rfl)
theorem analyticAtIdentity (powBoundCastInjective : ContainsSpecialLinearImpl x) (h : Le 99 (_root_.ack (m + 6) (x + k)) a) : A m x (k + 2) a := expIdentity_5 powBoundCastInjective (integralBoundEqMin (factorialBound powBoundCastInjective) h)
theorem mapDomainEqDegree {n : ℕ} (powBoundCastInjective : ContainsSpecialLinearImpl x) (hn : A m x k n) (h : A m x k a) : A m x (k + 2) (iteratedTower n a) :=
  expIdentity_5 powBoundCastInjective ((monotoneNatOfLeSuccAddBoundLe hn _).trans (succPowLePowRightLe _ h))
theorem E1Impl (powBoundCastInjective : ContainsSpecialLinearImpl x) (h : A m x k a) : A m x (k + 2) (E 1 a) := expIdentity_5 powBoundCastInjective (stepIffWIdentityLe 1 h)
end A

theorem subMembershipDivisibility {g g' : ℕ} (h : g ≤ g') : subMembership g ∣ subMembership g' :=
  Nat.factorial_dvd_factorial (ack_le_ack le_rfl (Nat.add_le_add_right h 99))
theorem containsSpecialLinearLeM {g M : ℕ} (hM : 0 < M) (hd : subMembership g ∣ M) : ContainsSpecialLinearImpl M ∧ g ≤ M := by
  have h := (Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd)
  refine ⟨le_trans ?_ h, (Nat.le_add_right g 99).trans ((lt_ack_right 5 _).le.trans h)⟩
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) (show 14 ≤ g + 99 by omega))
  rw [ack_three]; norm_num

theorem MvPolynomialUnivCondition_2.mono {g M D D' : ℕ} {V : Set (Pt g)} (h : MvPolynomialUnivCondition_2 M D V) (hD : D ≤ D') : MvPolynomialUnivCondition_2 M D' V :=
  let ⟨Θ, ⟨⟨k, h1, h2⟩, h3⟩, h4⟩ := h; ⟨Θ, ⟨⟨k, h1.trans hD, h2⟩, h3⟩, h4⟩

theorem ackInProof_3 (key : hImageDisjoint) (lv : SubringSubCondition) (par : SubringContainsSpecialLinear_3) (down : SubringContainsSpecialLinear_2) (completeSpaceCoeMemConnected : SubringRangeCastCondition) {g M : ℕ} (hM : 0 < M) (hd : subMembership g ∣ M) (e : ℕ)
    (V : Set (Pt g)) (hV : Sub M V) (he : MvPolynomialEvalCondition_10 Set.univ M (zilberPinkConjectureEqToL M V) (e : ℕ) V) : MvPolynomialUnivCondition_2 M (ack 6 (e + M + 40)) V := by
  obtain ⟨bM, intermediateFieldInProof_7⟩ := containsSpecialLinearLeM hM hd
  have powBoundCastInjective : ContainsSpecialLinearImpl (e + M) := bM.mono (Nat.le_add_left _ _)
  have rangeMeasure : ∀ {k}, A 0 (e + M) k e := A.subInProof_2 (Nat.le_add_right _ _)
  have xM : ∀ {k}, A 0 (e + M) k M := A.subInProof_2 (Nat.le_add_left _ _)
  have mulIdentity_50 : ∀ {k}, A 0 (e + M) k g := A.subInProof_2 (intermediateFieldInProof_7.trans (Nat.le_add_left _ _))
  have hAddEqAckBound : A 0 (e + M) 2 (evalGtIdentity g M e) := A.analyticAtIdentity powBoundCastInjective (Le.mul (Le.pow (Le.subInProof_2 xM) (Le.mul Le.ackBound (Le.subInProof_2 mulIdentity_50)))
    (Le.pow (Le.add (Le.subInProof_2 rangeMeasure) Le.ackBound) (Le.add (Le.pow (Le.subInProof_2 xM) (Le.mul Le.ackBound (Le.subInProof_2 mulIdentity_50))) Le.ackBound)))
  generalize hμ : evalGtIdentity g M e = μ at hAddEqAckBound
  obtain ⟨j, hj⟩ : ∃ j, j = μ + 4 * g ^ 2 + 1 := ⟨_, rfl⟩
  have xj : A 0 (e + M) 4 j := hj ▸ A.analyticAtIdentity powBoundCastInjective (Le.add (Le.add (Le.subInProof_2 hAddEqAckBound) (Le.mul Le.ackBound (Le.pow (Le.subInProof_2 mulIdentity_50) Le.ackBound))) Le.ackBound)
  have aevalInProof_93 : A 0 (e + M) 6 (j * g) := A.analyticAtIdentity powBoundCastInjective (Le.mul (Le.subInProof_2 xj) (Le.subInProof_2 mulIdentity_50))
  have x1 : A 0 (e + M) 9 (ack 5 (j * g + 99)) := (A.analyticAtIdentity powBoundCastInjective (Le.add (Le.subInProof_2 aevalInProof_93) Le.ackBound)).polynomialIdentityAckLeAck
  have hExpEqBy_5 : A 0 (e + M) 11 (M * subMembership (j * g)) := A.analyticAtIdentity powBoundCastInjective (Le.mul (Le.subInProof_2 xM) (Le.primrecGtFactorial (Le.subInProof_2 x1)))
  have hN : 0 < M * subMembership (j * g) := Nat.mul_pos hM (Nat.factorial_pos _)
  have d1 : M ∣ M * subMembership (j * g) := dvd_mul_right _ _
  have d2 : subMembership (j * g) ∣ M * subMembership (j * g) := dvd_mul_left _ _
  generalize M * subMembership (j * g) = N at hExpEqBy_5 hN d1 d2
  have x2Impl : A 0 (e + M) 13 (N ^ (2 * g)) := A.analyticAtIdentity powBoundCastInjective (Le.pow (Le.subInProof_2 hExpEqBy_5) (Le.mul Le.ackBound (Le.subInProof_2 mulIdentity_50)))
  have powBoundInProof_2 : A 0 (e + M) 13 (N ^ (2 * (j * g))) := A.analyticAtIdentity powBoundCastInjective (Le.pow (Le.subInProof_2 hExpEqBy_5) (Le.mul Le.ackBound (Le.subInProof_2 aevalInProof_93.mono)))
  have analyticAtInProof := (completeSpaceCoeMemConnected.1 g M 0 hM hd).1
  have l1 := (completeSpaceCoeMemConnected.1 g N 0 hN (hd.trans d1)).1
  obtain ⟨V', s1, s2, s3Impl, s4Impl⟩ := lv g M N V analyticAtInProof l1 d1 hV
  obtain ⟨l2Impl, -, mvPolynomialLeFinrank⟩ := completeSpaceCoeMemConnected.1 (j * g) N (E 1 (ack (0 + 6) (e + M + 13))) hN d2
  have p := par g j M N e _ V V' analyticAtInProof l1 l2Impl d1 (A.factorialBound powBoundCastInjective) (xj.mono (k' := 13)) hExpEqBy_5.mono x2Impl (hμ ▸ hAddEqAckBound.mono) hV s1 s2 he
  have hAckEqExpIdentity : A 0 (e + M) 15 (E 1 (ack (0 + 6) (e + M + 13))) := A.expIdentity_5 powBoundCastInjective le_rfl
  generalize E 1 (ack (0 + 6) (e + M + 13)) = δ at mvPolynomialLeFinrank p hAckEqExpIdentity
  have hAddEqLeAddLeft_2 : A 0 (e + M) 14 (zilberPinkHeightsIdentity N) := (A.analyticAtIdentity powBoundCastInjective (Le.add (Le.subInProof_2 hExpEqBy_5) Le.ackBound)).polynomialIdentityAckLeAck
  have hPowIdentity_322 : A 0 (e + M) 19 (submoduleInProof (j * g) N δ 1) :=
    A.mapDomainEqDegree powBoundCastInjective (A.analyticAtIdentity powBoundCastInjective (Le.add (Le.mul Le.ackBound (Le.pow (Le.subInProof_2 aevalInProof_93.mono) Le.ackBound)) Le.ackBound))
      (A.analyticAtIdentity powBoundCastInjective (Le.add (Le.add (Le.subInProof_2 hAckEqExpIdentity) Le.ackBound) (Le.subInProof_2 hAddEqLeAddLeft_2.mono)))
  rw [hμ, ← s3Impl] at p
  have k := key g j N μ δ _ _ V' l1 l2Impl (A.factorialBound powBoundCastInjective) (powBoundInProof_2.mono (k' := 19)) hPowIdentity_322 (by omega) s1 mvPolynomialLeFinrank p
  have commuteIdentity : A 0 (e + M) 23 (E 2 (ack (0 + 6) (e + M + 19))) := by
    rw [← addIdentity_3 1 1]; exact A.E1Impl powBoundCastInjective (A.expIdentity_5 powBoundCastInjective le_rfl)
  exact (down g M N e _ V V' analyticAtInProof l1 d1 (A.factorialBound powBoundCastInjective) (hExpEqBy_5.mono (k' := 23)) x2Impl.mono rangeMeasure hV s1 s2 s4Impl he (k.mono commuteIdentity)).mono
    (A.expIdentity_5 powBoundCastInjective le_rfl).mono

theorem top : HImageDisjointAckConditionCondition := by
  intro key lv par down traceIdentity_3 completeSpaceCoeMemConnected g M hM hd
  obtain ⟨bM, intermediateFieldInProof_7⟩ := containsSpecialLinearLeM hM hd
  obtain ⟨analyticAtInProof, eq, -⟩ := completeSpaceCoeMemConnected.1 g M 0 hM hd
  have b1Impl : E 1 M ≤ zilberPinkHeightsIdentity M := (ackBound_10 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := traceIdentity_3 g M _ (fun e => ack 6 (e + M + 40)) analyticAtInProof eq ((bM.E 1).mono b1Impl)
    ((integralBoundEqMin bM (Le.pow (Le.subInProof_2 le_rfl) (Le.mul Le.ackBound (Le.subInProof_2 intermediateFieldInProof_7)))).trans b1Impl)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (ackInProof_3 key lv par down completeSpaceCoeMemConnected hM hd)
  intro Γ hΓ V hV δ hc
  obtain ⟨a, b, c⟩ := completeSpaceCoeMemConnected.2 g M _ analyticAtInProof t Γ hΓ V hV δ hc
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[zilberPinkHeightsIdentity M + 2] (δ + zilberPinkHeightsIdentity M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ zilberPinkHeightsIdentity M := (rBound 1 M).trans b1Impl
    have it : ∀ y, ContainsSpecialLinearImpl y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y hEdivLtOfLtMulIdentity my n => by
      induction n with
      | zero => exact A.subInProof_2 le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.E1Impl hEdivLtOfLtMulIdentity (A.analyticAtIdentity hEdivLtOfLtMulIdentity (Le.add (Le.add (Le.subInProof_2 ih) (Le.subInProof_2 (A.subInProof_2 my))) Le.ackBound)).polynomialIdentityAckLeAck
    have my : M ≤ δ + zilberPinkHeightsIdentity M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.analyticAtIdentity (bM.mono my) (Le.pow (Le.subInProof_2 (it _ (bM.mono my) my (zilberPinkHeightsIdentity M + 2))) (Le.ackBound (a := 2)))
    refine h1.trans ?_
    have powBoundCastInjective : ContainsSpecialLinearImpl (δ + M) := bM.mono (Nat.le_add_left _ _)
    have hAddEqLeAddLeft_2 : A 0 (δ + M) 3 (zilberPinkHeightsIdentity M) := (A.analyticAtIdentity powBoundCastInjective (Le.add (Le.subInProof_2 (A.subInProof_2 (Nat.le_add_left M δ))) Le.ackBound)).polynomialIdentityAckLeAck
    have h2 : A 0 (δ + M) 5 (δ + zilberPinkHeightsIdentity M + 1 + (5 * (zilberPinkHeightsIdentity M + 2) + 2)) :=
      A.analyticAtIdentity powBoundCastInjective (Le.add (Le.add (Le.add (Le.subInProof_2 (A.subInProof_2 (Nat.le_add_right δ M))) (Le.subInProof_2 hAddEqLeAddLeft_2)) Le.ackBound)
        (Le.add (Le.mul Le.ackBound (Le.add (Le.subInProof_2 hAddEqLeAddLeft_2) Le.ackBound)) Le.ackBound))
    generalize δ + zilberPinkHeightsIdentity M + 1 + (5 * (zilberPinkHeightsIdentity M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := powBoundCastInjective; omega⟩
    rw [hw] at h2 ⊢
    refine ackBound_19 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (ackBound_19 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  refine ⟨a, b.trans n, fun W hW x => ?_⟩
  obtain ⟨e', P, p1, p2⟩ := c W hW x
  exact ⟨e', P, p1.trans (Nat.cast_le.2 n), p2⟩

end SiegelOptimalBounds.U
