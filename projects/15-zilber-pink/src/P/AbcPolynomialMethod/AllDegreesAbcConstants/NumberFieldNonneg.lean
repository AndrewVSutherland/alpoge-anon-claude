module

public import P.ResidueGeometry.PrimeErrorTerms.ExpMemC

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
open RadialMetricAction ResidueGeometry Function

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} (𝒥 : ResidueGeometry.ExpSymSubmoduleValuationSubringData W n η Λ)
  {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {E : σ → MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal fun ω δ => E δ ω)
include hE

theorem matrixBound_169 {ι : Type} (S : Finset ι) (b : σ × Λ × Fin n → ℝ≥0) (P : ι → σ × Λ × Fin n → ℝ≥0) (h : W.M.F) :
    RadialMetricAction.conePairing h (𝒥.comb E b) + ∑ x ∈ S, RadialMetricAction.conePairing h (𝒥.comb E (P x)) ≤
      RadialMetricAction.conePairing h (𝒥.comb E (b + ∑ x ∈ S, P x)) := by
  induction S using Finset.cons_induction generalizing b with
  | empty => simp
  | cons i S hi ih =>
    have step := RadialMetricAction.matrixBound h (𝒥.comb E b) (𝒥.comb E (P i))
    rw [← 𝒥.addIdentity_7 E _ _ hE] at step
    have := ih (b + P i)
    rw [Finset.sum_cons, Finset.sum_cons, ← add_assoc b]
    linarith

theorem cardLeMatrix_10 (hNeInProof : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, completionIdentity α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod p)) (s : ZMod p) :
    T.card * natDegreeIdentity η b w ≤ RadialMetricAction.conePairing (expMemC T (fun v => 𝒥.comb (aevalNeIdeal E α γ v) w) s) (𝒥.comb (aevalNeIdeal E α γ s) b) := by
  have hle : ∀ l m, subMembership (fun j => b (α, l, j)) m ≤ subMembership (fun j => b (γ, l, j)) m := fun l m => by
    have e := hb l m
    rw [completionIdentity, sub_eq_zero] at e
    exact NNReal.coe_le_coe.1 e.le
  have key : ∀ t, RadialMetricAction.conePairing (𝒥.comb (aevalNeIdeal E α γ t) w) (𝒥.comb (aevalNeIdeal E α γ s) b) = natDegreeIdentity η b w :=
    fun t => by
      rw [combIdentity_7 hE hNeInProof 𝒥 s hle, ← combIdentity_7 hE hNeInProof 𝒥 t hle,
        matrixIdentity_95 𝒥 (zModInfty hE hNeInProof t), sumCongrSumCommEq]
  refine le_trans (le_of_eq ?_) (matrixBound_62 T _ s _)
  simp only [key, Finset.sum_const, nsmul_eq_mul]

theorem sumEqCard (hNeInProof : α ≠ γ) (hK : 𝒥.SubmoduleZModCondition_2) (hη : 0 < η) (existsCongr : η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ hiEnd η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, completionIdentity α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • existsMatrixTrace α γ x.1 x.2)
    {T : Finset (ZMod p)} (hT : 2 * T.card + 8 ≤ p) (s : ZMod p) :
    let h := expMemC T (fun v => 𝒥.comb (aevalNeIdeal E α γ v) w) s
    T.card * natDegreeIdentity η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * windowMass η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + RadialMetricAction.radius h * L) / p) ≤
      RadialMetricAction.conePairing h (𝒥.comb (aevalNeIdeal E α γ s) w) := by
  dsimp only
  obtain ⟨P, hP⟩ : ∃ P : Λ × Fin n → σ × Λ × Fin n → ℝ≥0,
      P = fun x => c x.2 • (lo η x.1).toNNReal • existsMatrixTrace α γ x.1 x.2 := ⟨_, rfl⟩
  have hw' : w = b + ∑ x, P x := by rw [hw, hP]
  have part : ∀ x : Λ × Fin n,
      (T.card : ℝ) * natDegreeIdentity η (P x) w - c x.2 * ((1 + η) * (lo η x.1 ^ 2 * windowMass η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 +
        RadialMetricAction.radius (expMemC T (fun v => 𝒥.comb (aevalNeIdeal E α γ v) w) s) * L) / p ≤
      RadialMetricAction.conePairing (expMemC T (fun v => 𝒥.comb (aevalNeIdeal E α γ v) w) s) (𝒥.comb (aevalNeIdeal E α γ s) (P x)) := by
    intro x
    obtain ⟨R, hR⟩ : ∃ R, R = b + ∑ y ∈ Finset.univ.erase x, P y := ⟨_, rfl⟩
    have split : c x.2 • (lo η x.1).toNNReal • existsMatrixTrace α γ x.1 x.2 + R = w := by
      rw [hw', hR, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hP]
      abel
    have matrixGeneralLinearGroup_2 : ∀ l m, completionIdentity α γ R l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((lo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [hR, hP, completionIdentityIdentity_2, completionIdentityIdentity_5, completionIdentityIdentity_6, completionIdentityIdentity hNeInProof, hb, zero_add]
    have pb := toNNRealComb 𝒥 hE hNeInProof hK hη existsCongr x.1 x.2 (hl x.1 x.1.2) (hc x.2) (R := R)
      (fun l m => by rw [matrixGeneralLinearGroup_2]; exact Finset.sum_nonneg fun y _ => by positivity)
      (by
        rw [matrixGeneralLinearGroup_2]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy
        have hc0 : ¬ (x.1 = y.1 ∧ (x.2 : ℕ) = y.2) := fun e =>
          hyx (Prod.ext e.1.symm (Fin.ext e.2.symm))
        simp only [hc0, ↓reduceIte, mul_zero]) hT s
    dsimp only at pb
    rw [split] at pb
    have hPx : P x = c x.2 • (lo η x.1).toNNReal • existsMatrixTrace α γ x.1 x.2 := by rw [hP]
    rw [hPx, mulIdentity_244, mulIdentity_244]
    rw [mulIdentity_244, mulIdentity_244] at pb
    linarith
  have parts := matrixBound_169 𝒥 (zModInfty hE hNeInProof s) Finset.univ b P
    (expMemC T (fun v => 𝒥.comb (aevalNeIdeal E α γ v) w) s)
  rw [← hw'] at parts
  have coeffEqSupport := cardLeMatrix_10 𝒥 hE hNeInProof hb w T s
  have tot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => part x
  have submoduleInProof_37 : natDegreeIdentity η (b + ∑ x, P x) w = natDegreeIdentity η b w + ∑ x, natDegreeIdentity η (P x) w := by
    rw [addIdentity_136, sumIdentity_171]
  rw [← hw'] at submoduleInProof_37
  have cs : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (lo η x.1 ^ 2 * windowMass η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, lo η x ^ 2 * windowMass η) := by
    rw [← Finset.sum_coe_sort Λ, Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, cs, Finset.sum_const,
    Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul] at tot
  rw [submoduleInProof_37, mul_add]
  push_cast at tot ⊢
  linarith

theorem combLeCard (hη : 0 < η) (existsCongr : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ hiEnd η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : RadialMetricAction.radius (𝒥.comb E (cardBound η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (combLeSum 𝒥 hE (valueNonneg_31 hη existsCongr) (oneBound_72 hη existsCongr) _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hlo : ∀ l : Λ, ((lo η l).toNNReal : ℝ) ≤ L := fun l => by
    rw [toNNRealIdentity_13 existsCongr (fun x hx => (hl x hx).1)]
    exact (mulLeMulOfNonnegLeftLe hη (hl l l.2).1).trans (hl l l.2).2
  calc ∑ q, (cardBound η Λ a q : ℝ) ≤ ∑ q : σ × Λ × Fin n, (a (q.1, q.2.2) : ℝ) * L :=
        Finset.sum_le_sum fun q _ => by
          simp only [cardBound, NNReal.coe_mul]
          exact mul_le_mul_of_nonneg_left (hlo q.2.1) (a _).2
    _ = (∑ q, (a q : ℝ)) * (Λ.card * L) := by
        simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun δ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

omit hE

theorem cardNonneg (hη : 0 < η) (existsCongr : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ hiEnd η x ≤ L) :
    0 ≤ Λ.card * L := by
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exact mul_nonneg (Nat.cast_nonneg _)
      ((valuePos_9 existsCongr (hl x hx).1).le.trans ((mulLeMulOfNonnegLeftLe hη (hl x hx).1).trans (hl x hx).2))

theorem numberFieldNonneg {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (hLogLeL : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hL : 0 ≤ L := by
    by_contra hL
    nlinarith
  have h1 : H * L ≤ k * (n * (S * (m * L))) * L := mul_le_mul_of_nonneg_right hH hL
  rw [← mul_div_assoc]
  gcongr ?_ / _
  have key : 0 ≤ (2 * n * k * L ^ 2 : ℝ) * ((2 + 2 * n) * (m ^ 2 + m + 1) + n * S * (2 * m + 1)) :=
    mul_nonneg (by positivity)
      (add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) hS) (by positivity)))
  have hmn : (0 : ℝ) ≤ m * n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hmn]

end ArithmeticProofFramework.Ultralimits.CombToNNRealTheory
