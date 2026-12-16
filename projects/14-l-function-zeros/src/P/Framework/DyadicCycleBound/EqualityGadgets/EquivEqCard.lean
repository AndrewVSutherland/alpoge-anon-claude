module

public import P.Framework.DyadicCycleBound.EqualityGadgets.Finish
import P.Framework.DyadicCycleBound.EqualityGadgets.CardCondition
import P.Framework.DyadicCycleBound.EqualityGadgets.PortCond

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace UnusedVariablesUnusedSectionVarsTheory
variable {H D : Type} [Fintype H] [Fintype D]

lemma portLeCard (port : D × Bool ↪ H) (b : Bool) (u : H) : #{p | condPort port p b = u} ≤ card H := by
  refine (card_le_card_of_injOn (fun p : (D × Bool) × H => cond b p.2 (port p.1))
    (fun _ _ => mem_univ _) fun p hp q hq h => ?_).trans card_univ.le
  have := (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
  cases b
  exacts [Prod.ext (port.injective h) this, Prod.ext (port.injective this) h]

lemma sumLeLam_2 {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have hs := Finset.sum_le_sum fun o (_ : o ∈ univ) => h1 o
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, h2] at hs ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, Nat.zero_le (∑ o, w o)]

lemma addBound_440 (cF subalgebraMatrixOfReal m K : ℕ) :
    cF * ((subalgebraMatrixOfReal + 11) * (m * (K + 1)) + 1) + (subalgebraMatrixOfReal * (m * (K + 1)) + 11 * (m * (K + 1))) ≤
    (cF + 1) * ((subalgebraMatrixOfReal + 11) * m + 1) * (K + 1) := by
  nlinarith [Nat.zero_le (cF * K)]

lemma addBound_288 (a b c e f g B Y : ℕ) :
    a * (11 * B) + (b * (c * (B + Y)) + (e * (f * (B + Y)) + 6 * (g * (B + Y)))) ≤
    (a * 11 + b * c + e * f + 6 * g) * (B + Y) := by
  nlinarith [Nat.zero_le (a * Y)]

end UnusedVariablesUnusedSectionVarsTheory
open UnusedVariablesUnusedSectionVarsTheory

set_option maxHeartbeats 1600000 in
theorem equivEqCard {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D]
    [AddCommGroup H] [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Equiv.Perm H} (fl : G → Equiv.Perm H)
    {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : submoduleResidueField f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : SubmoduleFinAttributeCandData) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ),
    Lift π π' ε v → 𝒜.SubringLamCondition → 𝒜.k < 𝒜.km → RelativeInequalityAtEquivCondition 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld →
    GaussianRealDistCondition 𝒜 c nR N (valuationLtOne_3 π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.logHeightLeFinrank_2 c' ≤ 𝒜.nb →
    ∃ (pm : elimCard G₁ G → H → Equiv.Perm X') (elimCardEquiv : elimCard G₁ G → Equiv.Perm H) (toAffinePoint_50 : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      GaussianRealDistCondition (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (valuationLtOne_3 fun k => equivPerm_3 ε (pm k) (elimCardEquiv k)) (c' * (K + 1)) toAffinePoint_50 ∧
      card G₁ * card G * toAffinePoint_50 ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  obtain ⟨C, hC⟩ := cardBound_3 hR (portLeCard port)
  choose ratFuncEqTop be hr hbe hsq hplImpl using hC
  obtain ⟨subalgebraMatrixOfReal, hMulLeJ, hE⟩ := sumBound_38 fl β ld (c + (card H * (c + 2) + c) +
    (card D * (2 * card H + 2) + 2 * card H + 6) +
    (card ((D × Bool) × H) * (c + 2) + c) + (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hF⟩ := finish port (Sum.elim f₁ fl) subalgebraMatrixOfReal
  obtain ⟨m, hm⟩ : ∃ m, m = C * (card ((D × Bool) × H) + 1) + card H := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (cF + 1) * ((subalgebraMatrixOfReal + 11) * m + 1) + ((2 * card H + 2) * 11 +
    card H * (2 * β * card H + 1) * (2 * C) + subalgebraMatrixOfReal * (2 * C + 1) +
    6 * (1 + card (H × (G₁ ⊕ G)) * (subalgebraMatrixOfReal * (2 * C)))) +
    subalgebraMatrixOfReal + cF + 3 +
    (4 * C + card G₁ * card G * cF) + 2 * card G * card H * card G * subalgebraMatrixOfReal := ⟨_, rfl⟩
  refine ⟨t, fun 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL hok hk computableInProof_142 hNS hz hLeRflIdentity_14 hnR hnb => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, lab, V, h1, hV, h2, h3, h4, h5⟩ := hNS
  have hX' : card X' ≤ card X := by
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hT : (cF + 1) * ((subalgebraMatrixOfReal + 11) * m + 1) * (K + 1) ≤ t * (K + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hK1 := ((Nat.le_add_left _ _).trans (addBound_440 cF subalgebraMatrixOfReal m K)).trans_lt (hT.trans_lt hz)
  let al := fun o ω (p : (D × Bool) × H) => n p.1.1 (portInProof π' ε v o p) ω
  have hε : ∀ g : X → ℕ, ∑ o, ∑ f, g (ε (o, f)) = ∑ x, g x :=
    fun g => (Fintype.sum_prod_type' _).symm.trans (ε.sum_comp g)
  have hMonoConditionIdentity_3 := fun k o => MonoCondition.productSubmodules fun f => h3 k (ε (o, f))
  have hsum : ∀ {Y : Type} [Fintype Y] {g : Y → ℕ}, (∀ i, g i ≤ K) → ∑ i, g i ≤ card Y * K :=
    fun h => by simpa using sum_le_card_nsmul univ _ K fun i _ => h i
  have hHK : card H * K ≤ m * (K + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ K)
  have hCK : ∀ o κ, C * (∑ p, al o κ p + 1) ≤ m * (K + 1) := fun o κ =>
    (Nat.mul_le_mul_left C (Nat.succ_le_succ (hsum (g := al o κ) fun p => h4 _ _ _))).trans
      (by rw [hm]; nlinarith)
  have hB : ∀ κ, ValuationCondition 𝒜.σ₁ lab κ → ∑ k, ∑ x, n k x κ ≤ B := fun κ hκ => expLeY (h5 κ hκ) hLeRflIdentity_14
  have hO : ∀ κ, ValuationCondition 𝒜.σ₁ lab κ → ∑ o, C * (∑ p, al o κ p + 1) ≤ 2 * C * (B + card X) :=
    fun κ hκ => by
    have : ∑ o, ∑ p, al o κ p = _ := sumIdentity_170 π' ε v fun k x => n k x κ
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    nlinarith [Nat.mul_le_mul_left C (hB κ hκ), Nat.mul_le_mul_left C hX']
  obtain ⟨Λ₁, _, ce, ci, hP⟩ := portGt port hL hMonoConditionIdentity_3
    (fun k o ω => by linarith [hsum fun f => h4 k (ε (o, f)) ω, Nat.zero_le (subalgebraMatrixOfReal * (m * (K + 1)))])
    hB h2
  have ho₂ := fun o => MonoCondition.productSubmodules fun (p : (D × Bool) × H) => h3 p.1.1 (portInProof π' ε v o p)
  obtain ⟨Λ₂, _, μ, padicIntDistinct, isUnitComap, hClosureMembership⟩ := submoduleCompletionGt hplImpl ε (al := al) ho₂
    (fun o ω p => (h4 _ _ _).trans (((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hHK).trans
      (by omega))) (fun o ω => (hCK o ω).trans (by omega)) hO hP
  obtain ⟨R', hNonnegativeEqBy, _, _, lab', V', ι, μ', M, cm, hR', hV', differentiableAtInProof_33, hOrderOfEqP, hMle, hLogIdentity_129, hSt⟩ :=
    hE 𝒜 X X' R Λ₂ ε lab V _ (fun o κ => ratFuncEqTop (al o κ)) isUnitComap _ ((2 * C + 1) * (B + card X)) hok hk
      computableInProof_142 hV
      (fun o => ((ho₂ o).map ratFuncEqTop).mono (by omega))
      (fun o κ => (Nat.mul_le_mul_left subalgebraMatrixOfReal ((hr _).trans (hCK o κ))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left _ B).trans (Nat.le_mul_of_pos_left _ (by omega)))
        (powBoundLe (by omega))).trans hnb)
      (fun κ hκ => by
        have := sum_le_sum fun o (_ : o ∈ univ) => hr (al o κ)
        simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
        nlinarith [hO κ hκ, hX'])
      hClosureMembership
  let hGt_33 := fun o (ω : R' → F) (p : H × (G₁ ⊕ G)) =>
    p.2.elim (fun i => be (al o fun r => ω (ι r)) (p.1, i)) fun _ => M o ω
  have hb : ∀ o ω p, hGt_33 o ω p ≤ subalgebraMatrixOfReal * (C * (∑ q, al o (fun r => ω (ι r)) q + 1)) := by
    rintro o ω ⟨u, i | i⟩
    exacts [(hbe _ _).trans (Nat.le_mul_of_pos_left _ (by omega)),
      (hMle o ω).trans (Nat.mul_le_mul_left _ (hr _))]
  obtain ⟨hSAInProof_2, hLamCard⟩ : ∃ x : ℝ, x = (8 * lam + 1) * card H * Ψ + 2 * C * card X +
    card G * card H * card G * (subalgebraMatrixOfReal * (𝒜.z * 𝒜.σ₁)) := ⟨_, rfl⟩
  obtain ⟨pm, elimCardEquiv, hpmImpl, hLab_5⟩ := hF (𝒜.next 1) X X' R' hNonnegativeEqBy π' ε lab' V'
    (fun k o ω => ∑ f, n k (ε (o, f)) fun i => ω (ι i)) (fun k b j => μ' (μ (ce k b j))) hGt_33
    (fun v s => s.1.2.elim (fun i => μ' (padicIntDistinct v ((s.1.1, i), s.2))) fun i => cm v ((s.1.1, i), s.2))
    ((subalgebraMatrixOfReal + 11) * (m * (K + 1))) _ ((1 + card (H × (G₁ ⊕ G)) * (subalgebraMatrixOfReal * (2 * C))) * (B + card X)) hSAInProof_2 hV'
    (fun k o => (((hMonoConditionIdentity_3 k o).map fun g => ∑ f, g f).comp ι).mono (by omega))
    (by
      rintro o ⟨u, i | i⟩
      exacts [(((ho₂ o).map fun g => be g (u, i)).comp ι).mono (by omega), hOrderOfEqP o])
    (hSt.congr fun ω a => propextExactsEq (by
      simp [hGt_33, submoduleCompletion, condInProof, forall_and, and_assoc]))
    (fun k o ω =>
      (hsum fun f => h4 k (ε (o, f)) _).trans (hHK.trans (Nat.le_mul_of_pos_left _ (by omega))))
    (fun o ω p =>
      (hb o ω p).trans ((Nat.mul_le_mul_left _ (hCK _ _)).trans
        (Nat.mul_le_mul_right _ (by omega))))
    (((Nat.le_add_right _ _).trans ((addBound_440 cF subalgebraMatrixOfReal m K).trans hT)).trans_lt hz)
    (fun ω hω => by
      have hκ := differentiableAtInProof_33 ω hω
      have h := sum_le_sum fun o (_ : o ∈ univ) => sum_le_card_nsmul univ _ _ fun p _ => hb o ω p
      simp only [smul_eq_mul, card_univ] at h
      rw [← mul_sum, ← mul_sum] at h
      nlinarith [hB _ hκ, Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * subalgebraMatrixOfReal) (hO _ hκ),
        sum_congr rfl fun k (_ : k ∈ univ) => hε fun x => n k x fun i => ω (ι i)])
    (fun ω hω => by
      have hκ := differentiableAtInProof_33 ω hω
      set κ : R → F := fun i => ω (ι i)
      have hA : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) κ) ^ 2 ≤ card H * ∑ k, ∑ x, n k x κ ^ 2 := by
        rw [mul_sum]; gcongr with k
        rw [← hε fun x => n k x κ ^ 2, mul_sum]; gcongr with o
        exact sq_sum_le_card_mul_sum_sq.trans_eq (by simp)
      simp only [hGt_33, sum_const, card_univ, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
      refine (Nat.cast_le.2 (add_le_add hA (sumLeLam_2 (fun o => hsq _)
        (sumIdentity_170 π' ε v fun k x => n k x κ ^ 2) (hLogIdentity_129 ω hω)))).trans ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (h5 _ hκ)
          (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H),
        mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hX') (by positivity : (0 : ℝ) ≤ 2 * C)])
  have hG0Impl : (card G₁ * card G : ℝ) ≠ 0 := by positivity
  refine ⟨pm, elimCardEquiv, _, hpmImpl, hLab_5.mono (by omega) ?_ ?_ ?_ le_rfl, ?_⟩
  · nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) (by omega : 3 ≤ t)]
  · nlinarith [(addBound_288 (2 * card H + 2) (card H * (2 * β * card H + 1)) (2 * C) subalgebraMatrixOfReal (2 * C + 1)
      (1 + card (H × (G₁ ⊕ G)) * (subalgebraMatrixOfReal * (2 * C))) B (card X)).trans
      (Nat.mul_le_mul (by omega : _ ≤ t) (Nat.le_add_right _ 𝒜.σ₁))]
  · exact (Nat.le_add_right _ _).trans ((addBound_440 cF subalgebraMatrixOfReal m K).trans hT)
  · have hCardIdentity_35 : (4 * C + card G₁ * card G * cF : ℝ) ≤ t := by exact_mod_cast (by omega)
    have hCardIdentity_14 : (2 * card G * card H * card G * subalgebraMatrixOfReal : ℝ) ≤ t := by exact_mod_cast (by omega)
    nlinarith [mul_div_cancel₀ hSAInProof_2 hG0Impl, mul_le_mul_of_nonneg_right hCardIdentity_35 (Nat.cast_nonneg (card X)),
      mul_le_mul_of_nonneg_right hCardIdentity_14 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)]
end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
