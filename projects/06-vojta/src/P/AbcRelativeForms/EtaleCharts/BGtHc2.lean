import P.AbcRelativeForms.EtaleCharts.BGtHc
import P.AbcRelativeForms.EtaleCharts.Height

noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.One
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps

section
variable {F : Type} [Field F] [NumberField F]

private theorem arithmeticOne {σ : Type} {e e' : ℕ} {h h' : ℝ} {t : σ → F} (H : MvPolynomialAevalCondition_2 e h t) (he : e ≤ e') (hh : h ≤ h') :
    MvPolynomialAevalCondition_2 e' h' t :=
  let ⟨P, h₁, h₂, h₃, h₄⟩ := H
  ⟨P, h₁, h₂.trans he, fun a => (h₃ a).trans hh, h₄⟩

omit [NumberField F] in
private theorem elimIdentity_32 {Φ : Type} {v : Φ → F} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))} {y : F × F × ℤ × ℤ}
    (h : IdealSpanCondition v b μ y) (u : Bool × Bool → Fˣ) (h₀ : y.2.1 ≠ 0) : μ.elim 0 (wittVector_13 v u) = adjoinRootMaximalIdeal u b y := by
  refine mul_left_cancel₀ h₀ ((h.spec u).trans ?_)
  rw [adjoinRootMaximalIdeal, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h₀, mul_assoc]
  simp

private theorem denNeZero_2 {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' W : ℕ} {κ : EtaleCoordinates σ s s' r}
    {z : PrimeSubfieldCondition (σ ⊕ Fin r) s s' r' F} (h : κ.RegularImpl z W) (hx : ∀ l, z.x l ≠ 0) : ∀ i, (κ.evalIdentity_2 z i).2.1 ≠ 0 := by
  rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j))
  exacts [one_ne_zero, one_ne_zero, hx l, one_ne_zero, (h.2.2 _).ne_zero, h.2.1.ne_zero, (h.2.2 _).ne_zero, one_ne_zero,
    mul_ne_zero (by split_ifs <;> simp) (h.2.2 _).ne_zero]
end

theorem bGtHc : ArithmeticRelativeFormCondition_7 := by
  classical
  rintro logInProof bGt pderivInProof_11 midInProof_2 a G G' ⟨arithmeticInProof, up⟩ hM hF F _ _ σ _ _ r 𝓛 c₀ K k δ l y g Q x V A J Λ hr hs hk hK hδ hy hl ha hg isIntegralInProof_181
    ⟨γ', _, c', r', ν, hCommuteEqUnits, hc', hr', hq, hN⟩ hJImpl hH hSphereMembership
  obtain ⟨mono, finrankEqSubmodule, add, -⟩ := (bGt a).2.2 G arithmeticInProof
  obtain ⟨l', e₁, e₂, e₃, e₄⟩ := addEqPow_5 hr (by omega : r ≤ K) hk hl
  have lt : l < 2 ^ l := Nat.lt_two_pow_self
  rw [pow_succ] at ha
  have sec := fun γ Φ ψ 𝓜 𝒩 j I => midInProof_2 σ γ Φ ψ (Fintype.card σ) r r' K δ l y l' 𝓛 𝓜 𝒩 j I hr hK hy e₁
  have hPowEqLeMulOfPosLeft : l + 10 * K + 10 ≤ K * 2 ^ l * (l + 10 * K + 10) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have Wa : K * 2 ^ l * (l + 10 * K + 10) ≤ a ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  generalize K * 2 ^ l * (l + 10 * K + 10) = W at sec hPowEqLeMulOfPosLeft Wa
  generalize l + 10 * K + 10 = D at sec hPowEqLeMulOfPosLeft e₂ e₃
  have pa : ∀ e ≤ 100, a ^ e ≤ G^[1] g := fun e he => finrankEqSubmodule 0 g a e (by omega) (he.trans (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
  have K1 : K ≤ G^[1] g := le_trans (by rw [pow_one]; omega) (pa 1 (by norm_num))
  have uniformPointsIffValuationSubring : W ≤ G^[1] g := Wa.trans (pa 3 (by norm_num))
  have n₁ : _ ≤ G^[2] g := (add 1 g K W K1 uniformPointsIffValuationSubring).1
  have n₂ : _ ≤ G^[2] g := (add 1 g (G g) K le_rfl K1).1
  have n₃ : _ ≤ G^[2] g := (add 1 g W W uniformPointsIffValuationSubring uniformPointsIffValuationSubring).1
  have n₄ : _ ≤ G^[3] g := (add 2 g ((W + 1) ^ 2) (K + 1) (by nlinarith) (by omega)).1
  have hSummableIdentity : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hValueNeZero_33 : _ ≤ G^[4] g := (add 3 g _ _ le_rfl le_rfl).1
  have hPowEqMono_6 : G^[4] g ≤ G' g := (mono 4 9 g g (by norm_num) le_rfl).trans (up g)
  have hPowEqMono_3 : G^[2] g ≤ G^[3] g := mono 2 3 g g (by norm_num) le_rfl
  clear mono finrankEqSubmodule add pa up
  generalize G^[2] g = g₂ at *
  generalize G^[3] g = g₃ at *
  have hValueNonneg_39 : 0 ≤ Λ := by
    obtain ⟨-, -, m, -, h, -⟩ := hN
    exact (modularFormCard.valueNonneg_7 m).trans h
  have H1 : 1 + Λ ≤ heightImpl c₀ + Λ := add_le_add (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))) le_rfl
  have E₁ : cfInProof_2 F ≤ logFinrank (G' g) F := (logInProof F).1 ▸ ((logInProof F).2 1).2.2 _ (by omega)
  have E₃ : logFinrank g₃ F ≤ logFinrank (G' g) F := ((logInProof F).2 g₃).2.2 _ (by omega)
  have E₀ := ((logInProof F).2 (G' g)).1
  have isUnitLead : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (heightImpl c₀ + Λ + logFinrank (G' g) F) ≤ J := fun t h => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hJImpl
    exact_mod_cast h.trans ((Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega : 1 < Q + 2)).le).trans
      ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have factorialBound : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (heightImpl c₀ + Λ) ≤ J := fun t h =>
    (mul_le_mul_of_nonneg_left (by linarith) t.cast_nonneg).trans (isUnitLead t h)
  have IsNoetherianRingIsAlgebraicCondition : Q + 2 ≤ (Q + 2) ^ g₃ := Nat.le_self_pow (by omega) _
  have HJ : heightImpl c₀ + Λ ≤ J := by simpa using factorialBound 1 (Nat.mul_pos (by omega) (by omega))
  have J0Impl : 0 ≤ J := by linarith
  obtain ⟨u, infinitePlaceInProof, κ₁, u₁, lamSubmodule, u₃, u₄, u₅⟩ := pderivInProof_11 F σ r r' _ K k D W l' 𝓛 c₀ (Fintype.equivFin σ).symm x V A ν J Λ hr hK hk e₂
    hPowEqLeMulOfPosLeft e₃ isIntegralInProof_181 hN ((mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans
      (isUnitLead _ (le_trans (by rw [mul_assoc, mul_comm (K + 1)]; omega) (Nat.le_mul_of_pos_left _ (by omega))))) hH hSphereMembership
  rcases hM F σ γ' _ r r' δ g D W l' 𝓛 c₀ (Fintype.equivFin σ).symm c' x V A ν Λ hs (by omega) hr' e₂ hPowEqLeMulOfPosLeft Wa hg hCommuteEqUnits hc' hδ isIntegralInProof_181
    hN hq with h | ⟨γ, Φ, ψ, _, _, _, 𝓜, I, c, j, 𝒩, ϑ, v, val, size, sat, hc, mulEqCard, pt, hvImpl, hz, all⟩
  · refine arithmeticOne h (by omega) ((le_div_iff₀' (by positivity)).2 ?_)
    have := factorialBound ((Q + 1) * G g) (Nat.mul_le_mul (by omega) (by omega))
    push_cast at this
    linarith
  choose f₀ hf₀ using fun w => all _ (lamSubmodule _ (.inl ⟨w, rfl⟩))
  choose f₁ hf₁ using fun w => all _ (lamSubmodule _ (.inr ⟨w, rfl⟩))
  obtain ⟨-, -, rep⟩ := mulEqCard F c _ ϑ v sat pt
  rw [hz] at rep
  have existsNeZeroInjective := fun f i => elimIdentity_32 ((rep f).2.2 i) u (denNeZero_2 (rep f).1 isIntegralInProof_181.ne_zero i)
  have mvPolynomialInProof_4 := fun f => elimIdentity_32 (rep f).2.1 u (pow_ne_zero _ ((rep f).1.2.2 _).ne_zero)
  have le : G g ≤ g₂ := by omega
  have valuationLePow : ∀ {ι : Type} {P : MvPolynomial ι ℤ}, Bounded (G g) P → Bounded g₂ P := fun h =>
    ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩
  have deg : ∀ {p : ℕ} [Fact p.Prime] {ι : Type} {P : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) fun _ : ι => 2 ^ l + 1},
      P ∈ submoduleDep p _ _ 1 (20 * K * W : ℕ) → P ∈ submoduleDep p _ _ 1 g₂ := fun h =>
    depIffSupport.2 fun b hb => (depIffSupport.1 h b hb).trans (Nat.cast_le.2 (by linarith))
  obtain ⟨v₁, v₂, v₃, hExistsCongr, hClasses, hClasses_3, hClasses_2⟩ := val
  have cs : 𝓛.s ≤ Fintype.card σ := (Fintype.card_fin _).ge.trans (Fintype.card_le_of_embedding 𝓛.e)
  refine arithmeticOne (hF γ Φ _ ψ _ _ 𝓜 I 𝒩.classes (2 ^ l + 1) g₂ Q ⟨v₁, v₂, v₃.trans le, valuationLePow hExistsCongr,
    ⟨hClasses.1.trans le, fun i => valuationLePow (hClasses.2 i)⟩, fun f => ⟨(hClasses_3 f).1.trans le, fun i => valuationLePow ((hClasses_3 f).2 i)⟩, fun b => valuationLePow (hClasses_2 b)⟩
    ⟨size.1.trans le, fun f i => ⟨(size.2 f i).1.trans le, fun b μ h => ((size.2 f i).2 b μ h).trans le⟩⟩ hs (Nat.succ_pos _)
    (by omega) (fun p _ hp c hc Ω _ _ T Θ v h₁ h₂ => ?_) F J c _ ϑ v u f₀ f₁ ?_ (fun i => ?_) sat pt
    (fun f => (hvImpl f).trans ?_) (fun b => (u₁ b).trans (mul_le_mul_of_nonneg_right ?_ J0Impl)) (fun w i => ?_) (fun w i => ?_) ?_)
    (by omega) le_rfl
  · obtain ⟨P, P₁, P₂, P₃⟩ := sec γ Φ ψ 𝓜 𝒩 j I mulEqCard p (by omega) c hc Ω T Θ v h₁ h₂
    exact ⟨P, deg P₁, P₂, fun f => let ⟨R, R₁, R₂⟩ := P₃ f; ⟨R, deg R₁, R₂⟩⟩
  · have := isUnitLead ((Q + 2) ^ g₃) (Nat.le_mul_of_pos_right _ (by omega))
    rw [hSummableIdentity]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans this
  · have := factorialBound ((Q + 2) ^ g₃ * G g) (Nat.mul_le_mul_left _ (by omega))
    rw [hSummableIdentity]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (hc i) (by positivity)).trans (by rwa [← mul_assoc])
  · have h₂ : (G g * (K + 1) : ℝ) ≤ g₂ := by exact_mod_cast (by linarith : G g * (K + 1) ≤ g₂)
    linarith [mul_le_mul_of_nonneg_left (add_le_add HJ hH) (Nat.cast_nonneg (α := ℝ) (G g)), mul_le_mul_of_nonneg_right h₂ J0Impl]
  · exact_mod_cast (by omega : 6 * K + 1 ≤ g₂)
  · exact (congrArg w (existsNeZeroInjective _ i)).trans_le (hf₀ w ▸ u₃ w i)
  · exact (congrArg w (existsNeZeroInjective _ i)).trans_le (hf₁ w ▸ u₄ w i)
  · have e : ∀ f, 𝒩.classes.mvPolynomialInProof_4 v u f = _ := mvPolynomialInProof_4
    have h : Module.finrank ℚ F * J ≤ infinitePlaceMult_2 (𝒩.classes.mvPolynomialInProof_4 v u) f₀ f₁ := by
      simpa only [infinitePlaceMult_2, e, hf₀, hf₁] using u₅
    exact h.trans (le_mul_of_one_le_left ((mul_nonneg (Nat.cast_nonneg _) J0Impl).trans h) (Nat.one_le_cast.2 (by omega)))

end Arithmetic.RelativeForm
