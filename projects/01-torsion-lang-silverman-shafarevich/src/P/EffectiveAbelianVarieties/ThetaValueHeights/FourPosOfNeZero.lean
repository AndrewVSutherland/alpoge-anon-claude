import P.EffectiveAbelianVarieties.ThetaValueHeights.MulLtMulOfPosLeft
import P.EffectiveAbelianVarieties.ThetaValueHeights.PIdentity

namespace ExplicitAbelianVarieties.ThetaHeights.IndexLatticeConditionCondition

open ThetaCharacteristics.K ChartsAndUniformization GaloisIsCommMonObjOfIsProperOfTheory SubgroupRingAutMatrixActionData

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem smulSmulApply {Ω : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (ZmultiplesCarrier (Fin g))} {q : ℕ}
    {F : V (Fin g) → ℂ} (h : ActionCondition Ω Λ q F) (c : ℂ) : ActionCondition Ω Λ q (c • F) :=
  ⟨h.1.smul c, fun l hl => funext fun x => by
    have := congrFun (h.2 l hl) x
    simp only [algebraicIndependentEqZero, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [mul_left_comm, this]⟩

theorem fourPosOfNeZero (red : PrimeMatrixCondition_11) {X : SubgroupRingAutMatrixActionData g k Γ} {N : ℕ} (N₀ : N ≠ 0)
    (four : 4 ∣ N) (form : ∀ b, ActionCondition X.Ω X.lattice (N ^ 2) (valuationIdentity_18 N X.Ω b)) {p : ℕ}
    [Fact p.Prime] (p₂ : p ≠ 2) {e : AlgebraicNumbers →+* ℂ} {ι : AlgebraicNumbers →+* PadicAlgCl p} {σ : Γ} {γ : RingAut AlgebraicNumbers}
    (hσ : ∀ z, σ.1 (e z) = e (γ z)) (hγ : SubalgebraMatrixCondition ι 1 γ) {y : toLexInProof (Fin g) 8 → AlgebraicNumbers}
    (hy : IdealSpanCondition e y (intermediateFieldInProof_3 8 X.Ω)) (subMembership : RealCondition_8 ι y) (comapBound : X.DifferentiableOnIccCondition σ (valuationIdentity_18 N X.Ω)) :
    X.ActionCondition_3 σ p := by
  obtain ⟨c, hc⟩ := four
  have c₀ : 0 < c := Nat.pos_of_ne_zero fun h => N₀ (by rw [hc, h, mul_zero])
  have h4 : c * 4 = N := by rw [hc, mul_comm]
  obtain ⟨d, -, hd⟩ := comapBound
  intro n P hn hP
  refine pIdentity_10 (fun m m₀ P => pIdentity_26 _ m₀ P) (X.action σ) Fact.out (l := k * c)
    (mul_ne_zero X.ne_zero c₀.ne') (fun m Q hm hQ => ?_) n P hn hP
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective Q
  have m₀ : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have ht : m • t ∈ X.lattice := (QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hQ)
  obtain ⟨t', mv⟩ := X.relativeInequalityAtGtInl σ (n := 2 * m) (by positivity) t
  have act : X.action σ (t : ZmultiplesCarrier (Fin g) ⧸ X.lattice) = t' := by
    have h₁ := MatrixAlgCondition.actionInProof (by positivity) (one_dvd _) mv
    rwa [MatrixAlgCondition, Nat.cast_one, inv_one, one_smul, one_smul] at h₁
  have ht' : m • t' ∈ X.lattice := mv.lMembership (by positivity) ht
  have val (b) : σ.1 (valuationIdentity_18 N X.Ω b (existsEncArr t)) = d * valuationIdentity_18 N X.Ω b (existsEncArr t') := by
    simpa using oneNeZeroOneSmulEq (smulSmulApply (form b) d) (hd b) m₀ ht mv
  have rel : σ.1 ∘ (valuationIdentity_18 4 X.Ω · (existsEncArr (c • t))) = d • (valuationIdentity_18 4 X.Ω · (existsEncArr (c • t'))) := by
    funext b
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, actionEq, smulSmulValuationIdentityEq c₀ h4]
    exact val _
  have mem : c • t - c • t' ∈ submoduleInProof_19 (Fin g) := red g p X.Ω e ι y σ.1 γ (c • t) (c • t') m d X.pNeEval p₂ hy subMembership
    hσ hγ hm (by rw [← smul_sub, smul_comm, smul_sub m t t']; exact nsmul_mem (X.le (sub_mem ht ht')) c) rel
  have z := (QuotientAddGroup.eq_zero_iff _).2 (X.exponent _ mem)
  rw [act, ← neg_eq_zero, ← z]
  simp only [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_sub, smul_sub, mul_smul, neg_sub]

end ExplicitAbelianVarieties.ThetaHeights.IndexLatticeConditionCondition
