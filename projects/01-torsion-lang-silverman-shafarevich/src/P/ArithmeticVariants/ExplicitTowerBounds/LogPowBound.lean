import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition

noncomputable section
namespace Arithmetic.PointsImpl
open Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open MvPolynomial AbcStatement Height Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Fintype (card)
open Arithmetic.RelativeForm (EtalePointTangentFrames DerivationPderivCondition heightImpl)
variable {F : Type} [Field F]

private theorem boundedDegree {ι : Type} {P : MvPolynomial ι ℤ} {g g' : ℕ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem sizeBound_2 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 σ r} {g g' : ℕ}
    (h : 𝓛.CardNatAbsCondition g) (hg : g ≤ g') : 𝓛.CardNatAbsCondition g' :=
  ⟨h.1.trans hg, fun i => boundedDegree (h.2.1 i) hg, fun i => boundedDegree (h.2.2 i) hg⟩

private theorem powBoundInProof_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : b ≤ G b :=
  calc b ≤ a + b + 2 := by omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    _ ≤ G b := hG.2 b

private theorem heightNonneg [NumberField F] {γ : Type} [Fintype γ] (c₀ : γ → F) : 0 ≤ heightImpl c₀ := by
  unfold heightImpl
  have : 0 ≤ ∑ k, ht (c₀ k) := Finset.sum_nonneg fun k _ => div_nonneg (zero_le_logHeight₁ _) (by positivity)
  linarith

private theorem renameLeTotalDegree {γ ι : Type} (c : γ → F) (f : MvPolynomial ι ℤ) :
    (subst c (rename Sum.inr f : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree ≤ f.totalDegree := by
  have h : subst c (rename Sum.inr f : MvPolynomial (γ ⊕ ι) ℤ) = map (Int.castRingHom F) f := by
    induction f using MvPolynomial.induction_on with
    | C z => simp [subst]
    | add p q hp hq => simp_all [subst]
    | mul_X p i hp => simp_all [subst]
  rw [h]
  exact Finset.sup_mono (support_map_subset _ _)

private theorem powLeA_2 {s r K k y l a : ℕ} (hK : s + r ≤ K) (hk : 0 < k)
    (hl : 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l) (ha : 2 ^ (l + 1) ≤ a) : (s + r + 1) ^ (s + 1) ≤ a := by
  have h1 : (s + r + 1) ^ (s + 1) ≤ (K + 1) ^ (K + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (K + 1) ^ (K + 1) ≤ 2 ^ ((K + 1) ^ 2) := by
    rw [sq, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have h3 : (K + 1) ^ 2 ≤ l :=
    calc (K + 1) ^ 2 ≤ 100 * k * (K + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ 100 * k * (K + 1) ^ 2 * (y + K + 1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ l := hl
  have h4 : 2 ^ ((K + 1) ^ 2) ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem logPowBound_3 : RelativeFormVariantsCondition := by
  intro logInProof a G hG hNF hIndepGt hNlt F _ _ σ _ _ r K k δ l y g Q 𝓛 c₀ x V A H η hr hs hk hK hρ hy hl ha modelCondition_11 isIntegralInProof_181 hH hSphereMembership hη hQ
  have hle := powBoundInProof_50 hG
  have hpowImpl : (card σ + r + 1) ^ (card σ + 1) ≤ a := powLeA_2 hK hk hl ha
  have hcard : card σ ≤ a := (by omega : card σ ≤ card σ + r + 1).trans
    ((Nat.le_self_pow (by omega) _).trans hpowImpl)
  have hFinrankIdentity := heightNonneg c₀
  have e₀ : 1 ≤ cfInProof_2 F := (logInProof F).1 ▸ ((logInProof F).2 1).1
  have e₁ : cfInProof_2 F ≤ η := (logInProof F).1 ▸ (((logInProof F).2 1).2.2 _ ((Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (hG.2 _))).trans hη
  have hH0 : 0 ≤ H := hH ▸ Finset.sum_nonneg fun i _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hG3 : G (G g) ≤ G^[3] g := hle _
  rcases hNF F σ r 𝓛 c₀ g x V A hpowImpl (fun i => (hρ i).imp fun f hf => hf.1) modelCondition_11 isIntegralInProof_181 with hE | hR | hN
  · exact Or.inl hE
  · obtain ⟨renameInProof_8, c', A', hS', hMulEqNNReal_2, hs', hh', hLamBound_4⟩ :=
      hNlt F σ r (G g) 𝓛 c₀ x V A _ hcard (sizeBound_2 modelCondition_11 (hle g)) isIntegralInProof_181 hR
    refine Or.inr ⟨renameInProof_8, c', A', sizeBound_2 hS' hG3, hMulEqNNReal_2, hs', hLamBound_4, hh'.trans ?_⟩
    gcongr
    beta_reduce
    push_cast
    exact le_max_of_le_left (by gcongr)
  · have hdegImpl : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ := fun i => by
      obtain ⟨f, hf, hfd⟩ := hρ i
      rw [hf]
      exact (renameLeTotalDegree _ _).trans hfd
    have hsum : ∑ i, ht (x i) ≤ K * H := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
      nlinarith
    have hR := hIndepGt F σ r 𝓛 c₀ K k δ l y (G g) Q x V A H _ hr hs hk hK hdegImpl hy hl ha (sizeBound_2 modelCondition_11 (hle g)) isIntegralInProof_181 hN
      (le_trans (by
        rw [mul_assoc]
        push_cast
        exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left e₁ (by positivity : (0 : ℝ) ≤ 2 ^ G g)])
          (by positivity)) hQ) hsum hSphereMembership
    obtain ⟨renameInProof_8, c', A', hS', hMulEqNNReal_2, hs', hh', hLamBound_4⟩ :=
      hNlt F σ r (G (G g)) 𝓛 c₀ x V A _ hcard (sizeBound_2 modelCondition_11 ((hle g).trans (hle _))) isIntegralInProof_181 hR
    refine Or.inr ⟨renameInProof_8, c', A', hS', hMulEqNNReal_2, hs', hLamBound_4, hh'.trans ?_⟩
    have : 0 ≤ H / ((Q : ℝ) + 1) := by positivity
    gcongr
    · exact le_rfl
    · exact le_max_right _ _

end Arithmetic.PointsImpl
