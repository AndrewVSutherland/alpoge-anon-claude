import P.NumberFieldAbc.DenominatorBounds.NumberFieldDen
import P.AbcRelativeForms.TowerExponentBounds.MaxFieldWideLeafData

noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm.UniformVojtaSteps BirationalData
open Arithmetic.V.EffectiveForm (Bounded)
open Arithmetic.V.EffectiveForm.ModelProximityRelations.FiniteOfDegreeEqTotalDegreeTheory (DegreeCarrier cardBound_61)
open Fintype (card)

def BirationalData.BGtIsAdmissibleSubData (Q z i x : ℕ) : Prop := x ≤ (Q + 2) ^ (z + 2) ^ i

namespace BirationalData.BGtIsAdmissibleSubData
variable {Q z i j x x' : ℕ}

theorem mono (h : BGtIsAdmissibleSubData Q z i x) (hij : i ≤ j) : BGtIsAdmissibleSubData Q z j x :=
  le_trans h (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hij))

theorem lamInProof_2 (h : x ≤ z + 2) : BGtIsAdmissibleSubData Q z 1 x :=
  (Nat.lt_pow_self (by omega : 1 < Q + 2)).le.trans
      (Nat.pow_le_pow_right (by omega) (by rwa [pow_one]))

theorem pow (h : BGtIsAdmissibleSubData Q z i x) {e : ℕ} (he : e ≤ z + 2) : BGtIsAdmissibleSubData Q z (i + 1) (x ^ e) :=
  (Nat.pow_le_pow_left h e).trans ((pow_mul _ _ _).ge.trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ he)))

theorem mul (h : BGtIsAdmissibleSubData Q z i x) (h' : BGtIsAdmissibleSubData Q z j x') : BGtIsAdmissibleSubData Q z (max i j + 1) (x * x') :=
  (Nat.mul_le_mul (h.mono (le_max_left i j)) (h'.mono (le_max_right i j))).trans
    ((sq _).ge.trans (pow (i := max i j) le_rfl (by omega)))

theorem add (h : BGtIsAdmissibleSubData Q z i x) (h' : BGtIsAdmissibleSubData Q z j x') : BGtIsAdmissibleSubData Q z (max i j + 1) (x + x') :=
  (Nat.add_le_add (h.mono (le_max_left i j)) (h'.mono (le_max_right i j))).trans
      ((two_mul _).ge.trans
    ((Nat.mul_le_mul_right _ ((Nat.le_add_left 2 Q).trans
        (Nat.le_self_pow (by positivity) _))).trans
      ((sq _).ge.trans (pow (i := max i j) le_rfl (by omega)))))

theorem constantsImpl {G : ℕ → ℕ} {g₀ g n k b a' κ E m c₀ W Γ h k' y : ℕ}
    (matrixEqFinitePlace : ∀ x, G x ≤ (x + 2) ^ G 0) (h₀ : G 0 ≤ z)
    (h₁ : 2 ≤ z) (h₂ : g₀ ≤ z) (h₃ : n + k + b + a' + κ + E ≤ g₀) (h₄ : m ≤ z) (h₅ : y ≤ z)
    (hg : g = g₀ + (Q + 1))
    (hc : c₀ ≤ G (g + n + k + b + a' + κ + E)) (hW : W = κ * k + G m + 2)
    (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hh : h = g * g + g + 4) (hk : k' = G (g + n + k + b + a' + κ + E + Γ) +
        (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G m + k + G g * (k + 1) + m * (W + G m) + m.factorial + h)) :
    BGtIsAdmissibleSubData Q z 100 (2 * g * (G m + 1)) ∧ BGtIsAdmissibleSubData Q z 100 (G h * (k' + 2) ^ y) := by
  have o : ∀ x, (h : x ≤ z + 2 := by omega) → BGtIsAdmissibleSubData Q z 1 x := fun _ => lamInProof_2
  have app : ∀ {i x}, BGtIsAdmissibleSubData Q z i x → BGtIsAdmissibleSubData Q z (max i 1 + 1 + 1) (G x) := fun h =>
    le_trans (matrixEqFinitePlace _) ((h.add (o 2)).pow (by omega))
  have logLeNatAbs : BGtIsAdmissibleSubData Q z 2 g := hg ▸ ((o g₀).add (j := 0) ((Nat.le_succ _).trans (pow_one _).ge)).mono
      (by decide)
  have lm := (app (o m)).mono (j := 3) (by decide)
  have liftInProof_8 := ((((((logLeNatAbs.add (o n)).add (o k)).add (o b)).add (o a')).add (o κ)).add (o E)).mono
      (j := 8) (by decide)
  have lc := (mul (le_trans hc (app liftInProof_8)) (o k)).mono (j := 11) (by decide)
  have liftInProof : BGtIsAdmissibleSubData Q z 5 W := hW ▸ ((((o κ).mul (o k)).add lm).add (o 2)).mono (by decide)
  have hLiftIdentity_2 : BGtIsAdmissibleSubData Q z 14 Γ := hΓ ▸ (((o 2).mul logLeNatAbs).mul
      ((lc.add ((o a').mul (liftInProof.add (o 1)))).add (o 1))).mono (by decide)
  have prodEqZero := ((app logLeNatAbs).mul (o (k + 1))).mono (j := 5) (by decide)
  have varLocalHeight : BGtIsAdmissibleSubData Q z 5 h := hh ▸ (((logLeNatAbs.mul logLeNatAbs).add logLeNatAbs).add (o 4)).mono (by decide)
  have natDegreeEqQ : BGtIsAdmissibleSubData Q z 2 m.factorial := (Nat.factorial_le_pow m).trans ((o m).pow (by omega))
  have l₁ := ((((lc.add (o 4)).add ((o E).mul prodEqZero)).add ((o 2).mul liftInProof)).add lm).mono (j := 15)
      (by decide)
  have l₂ := (((((l₁.add (o k)).add prodEqZero).add ((o m).mul (liftInProof.add lm))).add natDegreeEqQ).add varLocalHeight).mono (j := 20)
      (by decide)
  have hAppIdentity_4 : BGtIsAdmissibleSubData Q z 21 k' := hk ▸ ((app (liftInProof_8.add hLiftIdentity_2)).add l₂).mono (by decide)
  exact ⟨(((o 2).mul logLeNatAbs).mul (lm.add (o 1))).mono (by decide),
    ((app varLocalHeight).mul ((hAppIdentity_4.add (o 2)).pow (by omega))).mono (by decide)⟩

end BirationalData.BGtIsAdmissibleSubData

set_option maxHeartbeats 800000 in
theorem bGtCancel : ExplicitInequalitiesEffectiveForm_3 := by
  intro bGt cancel a G G' step matrixEqFinitePlace wide algebra short bound γ α β σ _ _ _ _ den num e u n k b a' κ
      E g₀ Q r hσ hn hsize
    hden hnum negYInProof
  classical
  have poly : ∀ x c, c ≤ (a + 10) ^ 2 → (x + 2) ^ c ≤ G x := fun x c hc => le_trans
    ((Nat.pow_le_pow_left (by omega) c).trans (Nat.pow_le_pow_right (by omega) hc)) (step.1.2 x)
  have hundred : 100 ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
  have up : ∀ x, x ≤ G x := fun x => le_trans (by omega)
      ((pow_one _).ge.trans (poly x 1 (by omega)))
  obtain ⟨g, hgdef⟩ : ∃ g, g = g₀ + (Q + 1) := ⟨_, rfl⟩
  have hg : 1 ≤ g := by omega
  have hMulBound_24 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  have hgr : 1 ≤ g * r := negYInProof.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : Q + 1 ≤ g))
    (pos_of_mul_pos_right (one_pos.trans_le negYInProof) (by positivity)).le)
  have valuationLePow : ∀ {P : MvPolynomial (γ ⊕ α) ℤ}, Bounded g₀ P → Bounded g P := fun h =>
    ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩
  set μ := DegreeCarrier σ κ with hμ
  obtain ⟨c₀, hMinLeRightIdentity_2, hc₀⟩ := algebra g n k b a' κ E hn
  set m := card μ with hm
  set cs := G m with hcs
  set W := κ * k + cs + 2 with hW
  set Γ := 2 * g * (c₀ * k + a' * (W + 1) + 1) with hΓ
  set h := g * g + g + 4 with hh
  set k' := G (g + n + k + b + a' + κ + E + Γ) +
      (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k +
    G g * (k + 1) + m * (W + cs) + m.factorial + h) with hk'
  obtain ⟨ρ', hWideArithmeticCarrier, hLamBound_4⟩ := wide (ArithmeticCarrier_2 α β μ) (β ⊕ Unit ⊕ μ × μ) n 3 k' hn (by omega)
  set N := card (ArithmeticCarrier_2 α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 with hN
  have lm : m ≤ G g₀ := (cardBound_61 σ κ).trans
      (((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) hσ)).trans
    (poly g₀ a ((Nat.le_add_right a 10).trans (Nat.le_self_pow two_ne_zero _))))
  have lamIdentity : N ≤ G (G g₀) := by
    refine le_trans ?_ (poly _ 3 (by omega))
    have := up g₀
    have := Nat.mul_le_mul lm lm
    simp only [hN, ArithmeticCarrier_2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, Fintype.card_unit,
      ← hm]
    rw [show (G g₀ + 2) ^ 3 = G g₀ ^ 3 + 6 * (G g₀ * G g₀) + 12 * G g₀ + 8 by ring, ← mul_assoc]
    omega
  obtain ⟨z, hz⟩ : ∃ z, z = G (G (G g₀)) := ⟨_, rfl⟩
  have hStepIdentity_6 : G N ≤ z := hz ▸ step.1.1 lamIdentity
  have z₁ : G g₀ ≤ z := hz ▸ (up _).trans (up _)
  have z₀ := up g₀
  have z₂ : 2 ≤ G g₀ := le_trans (by omega) ((pow_one _).ge.trans (poly g₀ 1 (by omega)))
  have top : G z ≤ G' g₀ := hz ▸ (Function.id_le_iterate_of_id_le up 5 _).trans (step.2 g₀)
  have containsSpecialLinearLog : G N ≤ G' g₀ := hStepIdentity_6.trans ((up z).trans top)
  have fin : ∀ {x}, BGtIsAdmissibleSubData Q z 100 x → x ≤ (Q + 2) ^ G' g₀ := fun h =>
    le_trans h (Nat.pow_le_pow_right (Nat.succ_pos _) ((poly z 100 hundred).trans top))
  obtain ⟨hL1Impl, hL2⟩ := (BGtIsAdmissibleSubData.constantsImpl (fun x => by simpa using matrixEqFinitePlace 0 x)
      ((step.1.1 (Nat.zero_le g₀)).trans z₁) (z₂.trans z₁)
    (z₀.trans z₁) (show n + k + b + a' + κ + E ≤ g₀ by omega)
        (lm.trans z₁) hStepIdentity_6 hgdef hMinLeRightIdentity_2 hW hΓ hh hk').imp fin fin
  clear hW hΓ hh hk' hN hcs
  have one : 1 ≤ G' g₀ := by
    have := up z
    omega
  have hTransIdentity : 1 ≤ G h := (up h).trans' (Nat.succ_pos _)
  have hCastNonnegIdentity_20 : (0 : ℝ) ≤ ((k' : ℝ) + 2) ^ G N := by positivity
  have hValuePos_38 : 0 < ρ' := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos hCastNonnegIdentity_20 (not_lt.1 hle)
    linarith
  have hPoly_2 : (1 : ℝ) ≤ G h := by exact_mod_cast hTransIdentity
  have hAddIdentity_82 : (0 : ℝ) < 2 * g * (cs + 1) := by positivity
  set ρ : ℝ := min (min 1 (1 / (2 * g * (cs + 1)))) (ρ' / G h) with hρ
  have kInProof : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (div_pos hValuePos_38 (by linarith))
  have algebraMapInProof_148 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have cardInProof_139 : ρ * (2 * g * (cs + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _) : ρ ≤
        1 / (2 * g * (cs + 1)))
      hAddIdentity_82.le
    rwa [one_div_mul_cancel hAddIdentity_82.ne'] at this
  have relsInProof : ρ * G h ≤ ρ' := by
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : ρ ≤ ρ' / G h)
        (by linarith : (0 : ℝ) ≤ G h)
    rwa [div_mul_cancel₀ _ (by linarith)] at this
  have hLe_82 : ρ ≤ ρ' := by nlinarith
  have hOneBound_40 : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g₀ := one_le_pow₀ (by linarith [Q.cast_nonneg (α := ℝ)])
  refine ⟨ρ, ?_, ?_⟩
  · have hMulZeroDistinct : (0 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g₀ := by linarith
    rw [hρ, mul_min_of_nonneg _ _ hMulZeroDistinct, mul_min_of_nonneg _ _ hMulZeroDistinct]
    refine le_min (le_min (by linarith) ?_) ?_
    · rw [mul_one_div, le_div_iff₀ hAddIdentity_82, one_mul]
      exact_mod_cast hL1Impl
    · rw [← mul_div_assoc, le_div_iff₀ (by linarith), one_mul]
      have h1 : ((G h * (k' + 2) ^ G N : ℕ) : ℝ) ≤ ((Q    + 2) ^ G' g₀ : ℕ) := Nat.cast_le.2 hL2
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left hWideArithmeticCarrier (by linarith : (0 : ℝ) ≤ G h)
      nlinarith
  intro F _ _ J γ' c z τ M hP hγ' hbig hkill
  have hJ0Impl : 0 ≤ J := by
    have h1 := ((bGt F).2 (G' g₀)).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h1.trans hP.logInProof)) kInProof.le).le
  have hr₀ : (1 / g : ℝ) * g = 1 := one_div_mul_cancel hg0.ne'
  have hr₀r : (1 / g : ℝ) ≤ r := by rw [div_le_iff₀ hg0]; linarith [mul_comm (g : ℝ) r]
  obtain ⟨H, hH, hhom, hcoImpl, logHeightLeFinrank⟩ := numberFieldDen bGt cancel up bound short den num e u n k
      b a' κ E g c₀ W Γ
    k' (G' g₀) (1 / g) ρ ρ' hn hg (valuationLePow hden) (fun l => valuationLePow (hnum l)) (by omega)
        (by omega) hc₀ rfl rfl le_rfl hLamBound_4
    (by omega) containsSpecialLinearLog kInProof algebraMapInProof_148 cardInProof_139 relsInProof hLe_82 hr₀ F J γ' c z τ M hP hγ' hbig hkill
  exact ⟨H, hH, hhom, fun i => (hcoImpl i).trans (mul_le_mul_of_nonneg_right hr₀r hJ0Impl), logHeightLeFinrank⟩

end Arithmetic.RelativeForm
