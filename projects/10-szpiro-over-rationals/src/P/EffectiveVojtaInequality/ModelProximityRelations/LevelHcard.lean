module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.CutOutInWeight

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.PrimeCharPCondition
open AbcStatement NumberField Height MvPolynomial Module

variable {G : ℕ → ℕ}

private lemma addBound_462 (hG : ValuationCondition G) (b : ℕ) : 3 * b + 3 ≤ G b :=
  calc 3 * b + 3 ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private lemma powBoundInProof_6 (hG : ValuationCondition G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le
    (fun b ↦ show b ≤ G b by have := addBound_462 hG b; omega) h b

private lemma addLePow_100 (hG : ValuationCondition G) {x y n b : ℕ} (hx : x ≤ G^[n] b)
    (hy : y ≤ G^[n] b) : x + y ≤ G^[n + 1] b := by
  rw [Function.iterate_succ_apply']
  have := addBound_462 hG (G^[n] b)
  omega

private def logDiscr_16 (G : ℕ → ℕ) (E d : ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => G (E + d + logDiscr_16 G E d s)

private lemma logDiscrPos (hG : ValuationCondition G) (E d s : ℕ) : 0 < logDiscr_16 G E d s := by
  cases s with
  | zero => exact Nat.one_pos
  | succ s =>
    change 0 < G (E + d + logDiscr_16 G E d s)
    have := addBound_462 hG (E + d + logDiscr_16 G E d s)
    omega

private lemma monotoneLogDiscr (hG : ValuationCondition G) (E d : ℕ) : Monotone (logDiscr_16 G E d) :=
  monotone_nat_of_le_succ fun s ↦ show logDiscr_16 G E d s ≤ G (E + d + logDiscr_16 G E d s) by
    have := addBound_462 hG (E + d + logDiscr_16 G E d s)
    omega

private lemma logDiscrLePow (hG : ValuationCondition G) {E d B N : ℕ} (hE : E + d + 1 ≤ G^[N] B) (s : ℕ) :
    E + d + logDiscr_16 G E d s ≤ G^[N + 2 * s] B := by
  induction s with
  | zero => simpa [logDiscr_16] using hE
  | succ s ih =>
    have h₁ : G (E + d + logDiscr_16 G E d s) ≤ G^[N + 2 * s + 1] B := by
      rw [Function.iterate_succ_apply']
      exact hG.1 ih
    have h₂ : E + d ≤ G^[N + 2 * s + 1] B :=
      (Nat.le_add_right _ _).trans (ih.trans (powBoundInProof_6 hG (by omega) B))
    rw [show N + 2 * (s + 1) = N + 2 * s + 1 + 1 by ring]
    exact addLePow_100 hG h₂ h₁

private lemma logDiscrLeAdd {G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {K g d : ℕ} (hK : K ≤ g) :
    logDiscr_16 G (G^[K + 1] g) d (K + 1) ≤ G' (g + d) := by
  have hG := hJImpl.1
  have h₀ := addBound_462 hG (g + d)
  have h₁ : G^[K + 1] g ≤ G^[K + 1] (g + d) := hG.1.iterate _ (Nat.le_add_right g d)
  have h₂ : G (g + d) ≤ G^[K + 1] (g + d) := powBoundInProof_6 hG (by omega : 1 ≤ K + 1) _
  have hE : G^[K + 1] g + d + 1 ≤ G^[K + 1 + 1] (g + d) := by
    rw [add_assoc]
    exact addLePow_100 hG h₁ (by omega)
  have h₃ : G (g + d) ≤ G^[99] (g + d) := powBoundInProof_6 hG (by norm_num : 1 ≤ 99) _
  calc logDiscr_16 G (G^[K + 1] g) d (K + 1)
      = G (G^[K + 1] g + d + logDiscr_16 G (G^[K + 1] g) d K) := rfl
    _ ≤ G (G^[K + 1 + 1 + 2 * K] (g + d)) := hG.1 (logDiscrLePow hG hE K)
    _ = G^[K + 1 + 1 + 2 * K + 1] (g + d) := (Function.iterate_succ_apply' G _ _).symm
    _ ≤ G^[G^[99] (g + d)] (g + d) := powBoundInProof_6 hG (by omega) _
    _ ≤ G' (g + d) := hJImpl.2 _

private lemma boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P)
    (hg : g ≤ g') : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F}
    (h : Exceptional e t) (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, h₀, hb, hz⟩ := h
  exact ⟨H, h₀, boundedDegree hb he, hz⟩

private lemma mulLeMulOfNonnegRight {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} {g a : ℕ} (h : LogDiscrCondition g x v) (hga : g ≤ a) :
    LogDiscrCondition a x v := by
  obtain ⟨α, β, hα, hβ, hlt⟩ := h
  refine ⟨α, β, hα, hβ, lt_of_le_of_lt ?_ hlt⟩
  have hsum : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ ↦ zero_le_logHeight₁ (x l)
  gcongr

private def emptyElim_12 (σ : Type) [Fintype σ] : MvPolynomialSmallAevalIsLeftData σ where
  γ := Empty
  U := ∅
  H := Empty.elim
  T := Finset.univ
  R := fun _ ↦ 0

private lemma emptyElim_13 (σ : Type) [Fintype σ] (g : ℕ) : (emptyElim_12 σ).CardNatAbsCondition g :=
  ⟨(Fintype.card_eq_zero_iff.mpr ⟨nofun⟩).trans_le (Nat.zero_le g), nofun,
    fun _ ↦ by simp [emptyElim_12, Bounded]⟩

private lemma emptyElimRelativeInequalityAt {σ F : Type} [Fintype σ] [Field F] (t : σ → F) :
    (emptyElim_12 σ).RelativeInequalityAt Empty.elim t :=
  ⟨⟨nofun, fun _ _ _ ↦ funext nofun⟩,
    ⟨fun i hi ↦ absurd (Finset.mem_univ i) hi,
      fun _ hvImpl _ ↦ funext fun l ↦ hvImpl l (Finset.mem_univ l)⟩⟩

theorem levelHcard : LiftConditionLiftCondition := by
  intro G G' hJImpl level g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hx hContradiction hbig
  have hG := hJImpl.1
  obtain ⟨K, hK⟩ : ∃ K, Fintype.card σ = K := ⟨_, rfl⟩
  have hGenusEqG : K ≤ g := by
    have : Fintype.card (σ ⊕ ν) = Fintype.card σ + Fintype.card ν := Fintype.card_sum
    omega
  obtain ⟨E, hE⟩ : ∃ E, G^[K + 1] g = E := ⟨_, rfl⟩
  have arithmeticEffectiveForm_61 : E ≤ G' g := by
    have h₁ := addBound_462 hG g
    have h₂ : G g ≤ G^[99] g := powBoundInProof_6 hG (by norm_num : 1 ≤ 99) g
    rw [← hE]
    exact (powBoundInProof_6 hG (by omega : K + 1 ≤ G^[99] g) g).trans (hJImpl.2 g)
  have differentiableOnEqExp : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hsucc : ∀ s, logDiscr_16 G E (finrank ℚ F) (s + 1) =
      G (E + finrank ℚ F + logDiscr_16 G E (finrank ℚ F) s) := fun _ ↦ rfl
  have hpos := logDiscrPos hG E (finrank ℚ F)
  have hmono := monotoneLogDiscr hG E (finrank ℚ F)
  have htop : logDiscr_16 G E (finrank ℚ F) (K + 1) ≤ G' (g + finrank ℚ F) := by
    rw [← hE]
    exact logDiscrLeAdd hJImpl hGenusEqG
  generalize logDiscr_16 G E (finrank ℚ F) = m at hsucc hpos hmono htop
  have step : ∀ s a (S : MvPolynomialSmallAevalIsLeftData σ) (c : S.γ → F), s ≤ K → g ≤ a → G^[s + 1] a ≤ E → S.CardNatAbsCondition a →
      S.RelativeInequalityAt c (x ∘ .inl) → (∀ j, (m (s + 1) : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      Exceptional (G' g) (x ∘ .inl) ∨ ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition (G a) ∧
        S'.RelativeInequalityAt c' (x ∘ .inl) ∧ (∀ j, (m s : ℝ) * ht (c' j) ≤ ∑ l, ht (x l)) ∧
        S'.T.card < S.T.card := by
    intro s a S c hs hga haE hS hc hcoefImpl
    rw [hsucc] at hcoefImpl
    have hm : (0 : ℝ) < m s := by exact_mod_cast hpos s
    have hPowBoundIdentity_9 : a ≤ E := (powBoundInProof_6 hG (Nat.zero_le _) a).trans haE
    have hr : (1 : ℝ) ≤ ((E + finrank ℚ F + m s : ℕ) : ℝ) * (1 / m s) := by
      rw [mul_one_div, one_le_div hm]
      exact_mod_cast Nat.le_add_left _ _
    have hdisc : (G (E + finrank ℚ F + m s) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
        ∑ l, ht (x l) := by
      refine (mul_le_mul_of_nonneg_right ?_ differentiableOnEqExp).trans hbig
      rw [← hsucc]
      exact_mod_cast (hmono (by omega : s + 1 ≤ K + 1)).trans htop
    rcases level a σ ν ρ S (by omega) (fun i ↦ boundedDegree (hρ i) hga) hS F
        (E + finrank ℚ F + m s) (1 / m s) (by omega) hr x v c hx hc (mulLeMulOfNonnegRight hContradiction hga)
        hdisc hcoefImpl with h | ⟨S', c', hS', hc', hFinrankIdentity, hT⟩
    · exact .inl (exceptionalInProof h
        ((powBoundInProof_6 hG (by omega : 1 ≤ s + 1) a).trans (haE.trans arithmeticEffectiveForm_61)))
    · refine .inr ⟨S', c', hS', hc', fun j ↦ ?_, hT⟩
      calc (m s : ℝ) * ht (c' j) ≤ m s * (1 / m s * ∑ l, ht (x l)) := by gcongr; exact hFinrankIdentity j
        _ = ∑ l, ht (x l) := by field_simp
  have key : ∀ s a (S : MvPolynomialSmallAevalIsLeftData σ) (c : S.γ → F), S.T.card ≤ s → s ≤ K → g ≤ a →
      G^[s + 1] a ≤ E → S.CardNatAbsCondition a → S.RelativeInequalityAt c (x ∘ .inl) →
      (∀ j, (m (s + 1) : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) → Exceptional (G' g) (x ∘ .inl) := by
    intro s
    induction s with
    | zero =>
      intro a S c hT hs hga haE hS hc hcoefImpl
      obtain h | ⟨S', c', -, -, -, hT'⟩ := step 0 a S c hs hga haE hS hc hcoefImpl
      · exact h
      · omega
    | succ s ih =>
      intro a S c hT hs hga haE hS hc hcoefImpl
      obtain h | ⟨S', c', hS', hc', hFinrankIdentity, hT'⟩ := step (s + 1) a S c hs hga haE hS hc hcoefImpl
      · exact h
      rw [Function.iterate_succ_apply] at haE
      have := addBound_462 hG a
      exact ih (G a) S' c' (by omega) (by omega) (by omega) haE hS' hc' hFinrankIdentity
  exact key K g (emptyElim_12 σ) Empty.elim (by rw [← hK]; exact Finset.card_le_univ _) le_rfl
    le_rfl hE.le (emptyElim_13 σ g) (emptyElimRelativeInequalityAt _) nofun

end Arithmetic.V.EffectiveForm.PrimeCharPCondition
