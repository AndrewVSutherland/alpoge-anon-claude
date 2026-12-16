import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.TraceHeightBounds.NegOneSmul
import P.EffectiveAbelianVarieties.TraceHeightBounds.EvalEqZero
import P.EffectiveAbelianVarieties.RationalPeriodLattices.Submodule
import P.EffectiveAbelianVarieties.ComputableUniformBounds.LeftNeZeroOfMulRightNeZeroOfMul

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K ChartsAndUniformization MvPolynomial

namespace EvenFactorialCondition

variable {g k q : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {ι : Type} {ψ : ι → V (Fin g) → ℂ}

theorem mulAssocExac {F : V (Fin g) → ℂ} (h : ActionCondition X.Ω X.lattice q F) :
    WittVectorMvPolynomialCondition (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : ZmultiplesCarrier (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ submoduleInProof_19 (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • weierstrassPIdentity l = existsEncArr (2 • k • m) := by
    ext <;> simp [existsEncArr, weierstrassPIdentity, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

theorem latticeGtEval (h : ∀ l, ActionCondition X.Ω X.lattice q (ψ l)) {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : ActionCondition X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(WittVectorMvPolynomialCondition.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l => mulAssocExac (h l))
    fun d hd => ?_).differentiableAtGtTop, fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = ex ((q : ℝ) * sym (existsEncArr l) a) • (ψ · (a + existsEncArr l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, mvPolynomialIdentity_5 hQ, algebraicIndependentEqZero, ← zpow_natCast, ← mulEqPow_3]
    push_cast
    rw [mul_assoc]

theorem latticeInProof_5 {F : V (Fin g) → ℂ} (h : ActionCondition X.Ω X.lattice q F) :
    ∀ n : ℕ, ActionCondition X.Ω X.lattice ((n + 1) * q) (F ^ (n + 1))
  | 0 => by simpa using h
  | n + 1 => by
    have := (latticeInProof_5 h n).mul h
    rwa [← pow_succ, show (n + 1) * q + q = (n + 1 + 1) * q by ring] at this

theorem fEqZero_29 {r : ℕ} {a : V (Fin g)} (mapMulMulNeZeroEq : X.LatticeCondition_4 r a) (r₀ : r ≠ 0) {F : V (Fin g) → ℂ}
    (h : ActionCondition X.Ω X.lattice q F) (hq : q ∣ r) (z : ∀ j : ℕ, F (j • a) = 0) : F = 0 := by
  obtain ⟨t, ht⟩ := hq.trans (dvd_pow_self r two_ne_zero)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul (ht ▸ pow_ne_zero 2 r₀) : t ≠ 0)
  have form := latticeInProof_5 h s
  rw [mul_comm, ← ht] at form
  funext x
  have := congrFun (mapMulMulNeZeroEq _ form fun j => by rw [Pi.pow_apply, z j, zero_pow (Nat.succ_ne_zero s)]) x
  simpa using this

theorem eqOrNeEvalGt {r N n : ℕ} {a : V (Fin g)} (hX : ∀ l, ActionCondition X.Ω X.lattice (N ^ 2) (valuationIdentity_18 N X.Ω l))
    (N₀ : N ≠ 0) (r₀ : r ≠ 0) (hr : ((n + 2) * N ^ 2).factorial ∣ r) (mapMulMulNeZeroEq : X.LatticeCondition_4 r a) :
    AddLeAddLeftCondition N n X.Ω (fun j : ℕ => j • (N : ℝ) • a) := by
  intro Q m hm hQ zero x
  rcases eq_or_ne m 0 with rfl | m₀
  · have e (z : toLexInProof (Fin g) N → ℂ) : eval z Q = eval 0 Q := by
      simpa using (mvPolynomialIdentity_5 hQ 0 z).symm
    rw [e, ← e (valuationIdentity_4 N X.Ω ((0 : ℕ) • (N : ℝ) • a))]
    exact zero 0
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have mvPolynomialInProof_5 : m * N ^ 2 ∣ r := (Nat.dvd_factorial (by positivity) (by nlinarith)).trans hr
  have G := fEqZero_29 mapMulMulNeZeroEq r₀ (latticeGtEval hX hQ) mvPolynomialInProof_5 fun j => by
    have e : (valuationIdentity_18 N X.Ω · (j • a)) = valuationIdentity_4 N X.Ω (j • (N : ℝ) • a) := by
      funext b
      simp only [valuationIdentity_18, smul_comm (N : ℝ) j a]
    simp only [e]
    exact zero j
  have e : (valuationIdentity_18 N X.Ω · ((N : ℝ)⁻¹ • x)) = valuationIdentity_4 N X.Ω x := by
    funext b
    simp only [valuationIdentity_18, smul_inv_smul₀ N₁]
  simpa [e] using congrFun G ((N : ℝ)⁻¹ • x)

theorem eqOrNe (un : AddSubgroupActionCondition) (powIdentity_6 : IndexAddSubgroupCondition) {a : V (Fin g)} (fa : X.ArithmeticAbelianHeightsCondition_2 a) (j : ℕ) :
    X.ArithmeticAbelianHeightsCondition_2 (j • a) := by
  rcases eq_or_ne j 0 with rfl | j₀
  · intro τ
    simpa [valueEqZero_101] using (un _ _ _ X τ).2.1 0 0 (by simp)
  · exact ((powIdentity_6 _ _ _ X a 0 fa).2 j (j • a) j₀ (by simp)).1

theorem comapBound (un : AddSubgroupActionCondition) (powIdentity_6 : IndexAddSubgroupCondition) {r N : ℕ} {a : V (Fin g)}
    (hX : ∀ l, ActionCondition X.Ω X.lattice (N ^ 2) (valuationIdentity_18 N X.Ω l)) (ne : ∀ x, ∃ b, valuationIdentity_18 N X.Ω b x ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (r₀ : r ≠ 0) (hr : N ^ 2 + N ^ 2 ∣ r) (mapMulMulNeZeroEq : X.LatticeCondition_4 r a) (σ : Γ) (fa : X.ArithmeticAbelianHeightsCondition_2 a)
    (hσ : ∀ j < (16 * (N * k) ^ 2) ^ g, ∃ κ : ℂ,
      σ.1 ∘ (valuationIdentity_18 N X.Ω · (j • a)) = κ • (valuationIdentity_18 N X.Ω · (j • a))) :
    X.DifferentiableOnIccCondition σ (valuationIdentity_18 N X.Ω) := by
  have k₀ := X.ne_zero
  choose F' hF' c using fun b => SubgroupRingAutMatrixActionData.existsLatticeAction σ N₀ hN (hX b)
  have first (b b') : ∀ j < (16 * (N * k) ^ 2) ^ g,
      (F' b * valuationIdentity_18 N X.Ω b' - F' b' * valuationIdentity_18 N X.Ω b) (j • a) = 0 := by
    intro j hj
    obtain ⟨κ', hκ'⟩ := hσ j hj
    obtain ⟨κ, infinitePlaceInProof, hκ⟩ := eqOrNe un powIdentity_6 fa j σ N N₀ hN
    have e (b) : κ * F' b (j • a) = κ' * valuationIdentity_18 N X.Ω b (j • a) := by
      rw [← hκ _ _ (hX b) (hF' b) (c b)]
      simpa using congrFun hκ' b
    refine mul_left_cancel₀ infinitePlaceInProof ?_
    simp only [Pi.sub_apply, Pi.mul_apply, mul_zero, mul_sub, ← mul_assoc, e]
    ring
  have cross (x) (b b') : F' b x * valuationIdentity_18 N X.Ω b' x = F' b' x * valuationIdentity_18 N X.Ω b x := by
    have form : ActionCondition X.Ω X.lattice (N ^ 2 + N ^ 2) (F' b * valuationIdentity_18 N X.Ω b' - F' b' * valuationIdentity_18 N X.Ω b) :=
      (submoduleInProof_79 X.Ω X.lattice _).sub_mem ((hF' b).mul (hX b')) ((hF' b').mul (hX b))
    have all := (mulAssocExac form).valueEqZero_212 X.pNeEval (even_two_mul k) (by positivity)
      (by positivity) fun j hj => first b b' j (by
        rwa [show (N ^ 2 + N ^ 2 + (N ^ 2 + N ^ 2)) * (2 * k) ^ 2 = 16 * (N * k) ^ 2 by ring] at hj)
    exact sub_eq_zero.1 (congrFun (fEqZero_29 mapMulMulNeZeroEq r₀ form hr all) x)
  obtain ⟨t, ht⟩ := WittVectorMvPolynomialCondition.lNeAlgebraMap X.pNeEval (by positivity) (fun b => mulAssocExac (hX b))
    (fun b => mulAssocExac (hF' b)) ne fun x _ b b' => cross x b b'
  refine ⟨t, fun t₀ => ?_, fun l => by simpa [ht] using c l⟩
  obtain ⟨b, hb⟩ := ne a
  obtain ⟨κ, -, hκ⟩ := fa σ N N₀ hN
  have := hκ _ _ (hX b) (hF' b) (c b)
  rw [ht, t₀, zero_smul, Pi.zero_apply, Pi.zero_apply, mul_zero, map_eq_zero_iff _ σ.1.injective] at this
  exact hb this

end EvenFactorialCondition

open EvenFactorialCondition in
theorem formComapBoundMap : AddSubgroupActionCondition → EvenValuationIdentityCondition → IndexAddSubgroupCondition → EvenFactorialCondition := by
  intro un natDegreeEqQ powIdentity_6 g k Γ X r N n a N₀ hN r₀ hr mapMulMulNeZeroEq
  have lv := natDegreeEqQ g k Γ X N N₀ hN
  have N₁ : 0 < N ^ 2 := by positivity
  refine ⟨eqOrNeEvalGt lv.1.form N₀ r₀ hr mapMulMulNeZeroEq, fun σ fa hσ => comapBound un powIdentity_6 lv.1.form lv.2.1 N₀ hN r₀ ?_ mapMulMulNeZeroEq σ fa hσ⟩
  exact (Nat.dvd_factorial (by omega) (by nlinarith)).trans hr

end ExplicitAbelianVarieties.ThetaHeights
