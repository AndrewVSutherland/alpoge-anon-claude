module
public import P.EffectiveVojtaInequality.IteratedDerivatives.AddCommMonoidCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.DerivationCondition_2
open NumberField Filter SpaceAnalyticAtCondition ContinuousDifferentiableAtCondition

namespace LocalImpl

def absoluteValueInProof (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ where
  toFun := elimPadicNorm w
  map_mul' x y := by
    cases w with
    | none => simp [elimPadicNorm, abs_mul]
    | some q =>
      have := Fact.mk q.2
      simp [elimPadicNorm, padicNorm.mul]
  nonneg' x := by
    cases w with
    | none => exact abs_nonneg _
    | some q =>
      have := Fact.mk q.2
      exact Rat.cast_nonneg.2 (padicNorm.nonneg x)
  eq_zero' x := by
    cases w with
    | none => simp [elimPadicNorm]
    | some q =>
      have := Fact.mk q.2
      constructor
      · intro h
        have h' : ((padicNorm q x : ℚ) : ℝ) = 0 := h
        exact padicNorm.zero_of_padicNorm_eq_zero (p := q) (by exact_mod_cast h')
      · rintro rfl
        simp [elimPadicNorm]
  add_le' x y := by
    cases w with
    | none => simpa [elimPadicNorm] using abs_add_le (x : ℝ) y
    | some q =>
      have := Fact.mk q.2
      show ((padicNorm q (x + y) : ℚ) : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ) + ((padicNorm q y : ℚ) : ℝ)
      exact_mod_cast padicNorm.triangle_ineq x y

@[simp] theorem absoluteValueIdentity (w : Option Nat.Primes) (x : ℚ) : absoluteValueInProof w x = elimPadicNorm w x := rfl

theorem valueNonneg_92 (w : Option Nat.Primes) (x : ℚ) : 0 ≤ elimPadicNorm w x := (absoluteValueInProof w).nonneg x

theorem absoluteValueLeMax (w : Option Nat.Primes) (μ : ℝ) (hμ : 1 ≤ μ) (h2 : w = none → 2 ≤ μ) (a b : ℚ) :
    absoluteValueInProof w (a + b) ≤ μ * max (absoluteValueInProof w a) (absoluteValueInProof w b) := by
  have hm : 0 ≤ max (absoluteValueInProof w a) (absoluteValueInProof w b) := le_trans ((absoluteValueInProof w).nonneg a) (le_max_left _ _)
  cases w with
  | none =>
    have h := (absoluteValueInProof none).add_le a b
    have ha := le_max_left (absoluteValueInProof none a) (absoluteValueInProof none b)
    have hb := le_max_right (absoluteValueInProof none a) (absoluteValueInProof none b)
    have coeffFinsupp_4 := h2 rfl
    nlinarith
  | some q =>
    have := Fact.mk q.2
    have h : absoluteValueInProof (some q) (a + b) ≤ max (absoluteValueInProof (some q) a) (absoluteValueInProof (some q) b) := by
      show ((padicNorm q (a + b) : ℚ) : ℝ) ≤ max ((padicNorm q a : ℚ) : ℝ) ((padicNorm q b : ℚ) : ℝ)
      exact_mod_cast padicNorm.nonarchimedean
    nlinarith

theorem oneBound_349 {q : Nat.Primes} {x : ℚ} (h : ¬ (q : ℕ) ∣ x.den) : elimPadicNorm (some q) x ≤ 1 := by
  have := Fact.mk q.2
  have h1 : padicNorm q x ≤ 1 := by
    rw [← Rat.num_div_den x, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 h, div_one]
    exact padicNorm.of_int _
  show ((padicNorm q x : ℚ) : ℝ) ≤ 1
  exact_mod_cast h1

theorem padicNormOneLtLe {q : Nat.Primes} {x : ℚ} (h : 1 < elimPadicNorm (some q) x) :
    ((q : ℕ) : ℝ) ≤ elimPadicNorm (some q) x := by
  have := Fact.mk q.2
  have h' : (1 : ℚ) < padicNorm q x := by
    have : (1 : ℝ) < ((padicNorm q x : ℚ) : ℝ) := h
    exact_mod_cast this
  have hx : x ≠ 0 := by
    rintro rfl
    norm_num at h'
  have hq : (1 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h'
  have hvImpl : 0 < -padicValRat q x := (one_lt_zpow_iff_right₀ hq).1 h'
  have h2 := zpow_le_zpow_right₀ hq.le (show (1 : ℤ) ≤ -padicValRat q x by omega)
  rw [zpow_one, ← padicNorm.eq_zpow_of_nonzero hx] at h2
  show ((q : ℕ) : ℝ) ≤ ((padicNorm q x : ℚ) : ℝ)
  exact_mod_cast h2

theorem valueEqZero_300 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  unfold PointImpl.val
  rw [dif_pos z.A.zero_mem]
  exact z.φ.map_zero

theorem powIdentity_851 {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (𝔸 : UltrafilterNumberFieldFieldCharData U J F) (x y : 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i ((x * y) ^ 2) = (𝔸.val i x * 𝔸.val i y) ^ 2 := by
  filter_upwards [𝔸.val_mul (x * y) (x * y), 𝔸.val_mul x y] with i h1 h2
  rw [sq, h1, h2, sq]

theorem powIdentity_690 {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (𝔸 : UltrafilterNumberFieldFieldCharData U J F) (x y u : 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i ((x * y * u) ^ 2) = (𝔸.val i x * 𝔸.val i y * 𝔸.val i u) ^ 2 := by
  filter_upwards [𝔸.val_mul (x * y * u) (x * y * u), 𝔸.val_mul (x * y) u, 𝔸.val_mul x y] with i h1 h2 h3
  rw [sq, h1, h2, h3, sq]

theorem verticalLinearIndependentIff {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) : X.LinearIndependentCondition X.D := by
  refine ⟨X.vertical, ?_⟩
  rw [linearIndependent_iff']
  intro s g hg j hj
  have key : ∀ u : Finset (Fin X.s), (∑ i ∈ u, g i • X.D i) (X.T j) = ∑ i ∈ u, g i * X.D i (X.T j) := by
    intro u
    refine Finset.induction_on u (by simp) ?_
    intro a u ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]
  have h := key s
  rw [hg, Finset.sum_eq_single j] at h
  · simpa [X.dual] using h.symm
  · intro i _ hij
    rw [X.dual, if_neg hij, mul_zero]
  · intro hjs
    exact absurd hj hjs

theorem logBound_572 {logBoundSubmonoid logBoundSubmonoid_2 δ d c a e submonoidInProof_6 subringInProof_10 elimInProof_6 : ℝ} (hd : logBoundSubmonoid = d) (hδ : 0 < δ) (hDPos : 0 < d)
    (hc : 0 < c) (ha : 0 ≤ a) (he : 0 ≤ e) (hR : a * e = δ * d * c) (hle : e ≤ logBoundSubmonoid_2)
    (hloc : -Real.log c + submonoidInProof_6 ≤ subringInProof_10 + elimInProof_6) :
    Real.log logBoundSubmonoid + Real.log δ ≤ Real.log logBoundSubmonoid_2 + (Real.log a - submonoidInProof_6) + subringInProof_10 + elimInProof_6 := by
  subst hd
  have hpos : 0 < a * e := by rw [hR]; positivity
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have heImpl : 0 < e := lt_of_le_of_ne he fun h => by rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have h1 := congrArg Real.log hR
  rw [Real.log_mul ha'.ne' heImpl.ne', Real.log_mul (by positivity) hc.ne', Real.log_mul hδ.ne' hDPos.ne'] at h1
  have h2 := Real.log_le_log heImpl hle
  linarith

theorem logLeSubring {w : Option Nat.Primes} {P : Finset (Option Nat.Primes)} {D0Impl n N : ℕ} {M μ c submonoidInProof_6 subringInProof_10 elimInProof_6 : ℝ}
    (hD0 : 0 < D0Impl) (hM : 2 ≤ M) (hn : n ≤ N) (hnone : none ∈ P)
    (hP : ∀ q : Nat.Primes, some q ∈ P → (q : ℕ) ∣ D0Impl) (hc : 0 < c)
    (hMIdentity : w ∈ P → μ = M) (hμ1 : w ∉ P → μ = 1) (hc1 : 1 ≤ μ ^ n * c)
    (hElimEqLog : w ∈ P → elimInProof_6 = N * Real.log M + Real.log D0Impl) (hElimEqZero : w ∉ P → elimInProof_6 = 0)
    (hI0 : w = none → submonoidInProof_6 = 0) (hIq : ∀ q : Nat.Primes, w = some q → submonoidInProof_6 ≤ Real.log (q : ℕ)) (hE0 : 0 ≤ subringInProof_10)
    (hEqImpl : ∀ q : Nat.Primes, w = some q → w ∉ P → subringInProof_10 = Real.log (q : ℕ) ∨ ((q : ℕ) : ℝ) ≤ c ∨ submonoidInProof_6 = 0) :
    -Real.log c + submonoidInProof_6 ≤ subringInProof_10 + elimInProof_6 := by
  have hM0Impl : 0 < M := by linarith
  have hMeasureLeAdd : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hLogEqLogNonneg_70 : 0 ≤ Real.log (D0Impl : ℝ) := Real.log_nonneg (by exact_mod_cast hD0)
  by_cases hw : w ∈ P
  · rw [hElimEqLog hw]
    rw [hMIdentity hw] at hc1
    have h := Real.log_le_log one_pos hc1
    rw [Real.log_one, Real.log_mul (pow_pos hM0Impl _).ne' hc.ne', Real.log_pow] at h
    have hnN : (n : ℝ) * Real.log M ≤ N * Real.log M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hMeasureLeAdd
    have hI : submonoidInProof_6 ≤ Real.log D0Impl := by
      rcases w with _ | q
      · rw [hI0 rfl]
        exact hLogEqLogNonneg_70
      · refine (hIq q rfl).trans (Real.log_le_log (by exact_mod_cast q.2.pos) ?_)
        exact_mod_cast Nat.le_of_dvd hD0 (hP q hw)
    linarith
  · rw [hElimEqZero hw]
    rw [hμ1 hw, one_pow, one_mul] at hc1
    have hlc : 0 ≤ Real.log c := Real.log_nonneg hc1
    rcases w with _ | q
    · exact absurd hnone hw
    · have hRingKrullDimIdentity := hIq q rfl
      rcases hEqImpl q rfl hw with h | h | h
      · linarith
      · have := Real.log_le_log (by exact_mod_cast q.2.pos) h
        linarith
      · linarith

end LocalImpl

open LocalImpl

theorem valuesPoints : LiftHeightTransferCondition_5 := by
  classical
  intro values points volume mulIdentity_31 split residueNeEval 𝒮 X Φ b r t D v hΦ hbrImpl ht hD hvImpl hvt
  obtain ⟨Δ, hΔ, hsplit⟩ := split 𝒮 X b r t D v hbrImpl hD hvImpl hvt
  have hdata : ∀ finiteIndexInProof : Fin X.s → Φ, ∃ (E : Fin X.s → Derivation ℚ X.K X.K) (𝒯 : Finset (Fin b → X.K))
      (S G : Finset X.K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ intermediateFieldInProof_19 X.κ t) ∧
      (matrixDet_2 X.D (fun k => (finiteIndexInProof k : X.K)) ≠ 0 → ArithmeticCondition_45 X.κ E (fun k => (finiteIndexInProof k : X.K)) ∧
        (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ X.K)) ∧ ∀ σ : FieldPointAbsoluteValueStrictData X.K, σ.SignIdentityWittVectorCondition G S → ∃ τ ∈ 𝒯,
          ∃ B : Fin b → Fin X.s, 1 ≤ σ.μ ^ n * σ.size (matrixDet_2 (E ∘ B) τ) ∧
            (σ.μ = 1 → (∀ j, σ.size (finiteIndexInProof j : X.K) = 1) →
              1 < σ.size (matrixDet_2 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)) := by
    intro finiteIndexInProof
    by_cases h : matrixDet_2 X.D (fun k => (finiteIndexInProof k : X.K)) ≠ 0
    · obtain ⟨hbasis, E, hE⟩ := (mulIdentity_31 𝒮 X).1 _ h
      obtain ⟨𝒯, S, G, n, degreeEqSum_2, hS, hσ⟩ := residueNeEval X.K X.κ X.s b _ E t hbasis hE ht
      exact ⟨E, 𝒯, S, G, n, degreeEqSum_2, fun _ => ⟨hE, hS, hσ⟩⟩
    · exact ⟨X.D, ∅, ∅, ∅, 0, by simp, fun h' => absurd h' h⟩
  choose E 𝒯 S G n degreeEqSum_2 hCoeffInProof_9 using hdata
  have logHeightLeNum : ∀ c : X.K, ∃ q : ℚ, c ∈ (⊥ : IntermediateField ℚ X.K) → algebraMap ℚ X.K q = c := by
    intro c
    by_cases hc : c ∈ (⊥ : IntermediateField ℚ X.K)
    · obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hc
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose ρ hρ using logHeightLeNum
  obtain ⟨SubringCoeffCondition, hSMembership_2⟩ : ∃ SubringCoeffCondition : Finset X.K, ∀ finiteIndexInProof, ∀ c ∈ S finiteIndexInProof, c ∈ SubringCoeffCondition :=
    ⟨Finset.univ.biUnion S, fun finiteIndexInProof c hc => Finset.mem_biUnion.2 ⟨finiteIndexInProof, Finset.mem_univ _, hc⟩⟩
  obtain ⟨D0Impl, hD0, hDen_12⟩ : ∃ D0Impl : ℕ, 0 < D0Impl ∧ ∀ c ∈ SubringCoeffCondition, (ρ c).den ∣ D0Impl :=
    ⟨∏ c ∈ SubringCoeffCondition, (ρ c).den, Finset.prod_pos fun c _ => (ρ c).den_pos, fun c hc => Finset.dvd_prod_of_mem _ hc⟩
  obtain ⟨P, hPrimes_2, hP1, hP2⟩ : ∃ P : Finset (Option Nat.Primes), none ∈ P ∧
      (∀ q : Nat.Primes, some q ∈ P → (q : ℕ) ∣ D0Impl) ∧ ∀ q : Nat.Primes, (q : ℕ) ∣ D0Impl → some q ∈ P := by
    refine ⟨insert none (D0Impl.primeFactors.attach.image fun p => some ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩),
      Finset.mem_insert_self _ _, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.1 hq with h | h
      · exact absurd h (Option.some_ne_none q)
      · obtain ⟨p, -, hp⟩ := Finset.mem_image.1 h
        have hpq := Option.some_injective _ hp
        subst hpq
        exact Nat.dvd_of_mem_primeFactors p.2
    · intro q hq
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.2 ⟨⟨q, Nat.mem_primeFactors.2 ⟨q.2, hq, hD0.ne'⟩⟩, Finset.mem_attach _ _, rfl⟩
  obtain ⟨M, hM, hMc⟩ : ∃ M : ℝ, 2 ≤ M ∧ ∀ w ∈ P, ∀ c ∈ SubringCoeffCondition, elimPadicNorm w (ρ c) ≤ M := by
    refine ⟨2 + ∑ w ∈ P, ∑ c ∈ SubringCoeffCondition, elimPadicNorm w (ρ c), ?_, ?_⟩
    · have := Finset.sum_nonneg fun w (_ : w ∈ P) => Finset.sum_nonneg fun c (_ : c ∈ SubringCoeffCondition) => valueNonneg_92 w (ρ c)
      linarith
    · intro w hw c hc
      have h1 : elimPadicNorm w (ρ c) ≤ ∑ c' ∈ SubringCoeffCondition, elimPadicNorm w (ρ c') :=
        Finset.single_le_sum (f := fun c' => elimPadicNorm w (ρ c')) (fun c' _ => valueNonneg_92 w _) hc
      have h2 : ∑ c' ∈ SubringCoeffCondition, elimPadicNorm w (ρ c') ≤ ∑ w' ∈ P, ∑ c' ∈ SubringCoeffCondition, elimPadicNorm w' (ρ c') :=
        Finset.single_le_sum (f := fun w' => ∑ c' ∈ SubringCoeffCondition, elimPadicNorm w' (ρ c'))
          (fun w' _ => Finset.sum_nonneg fun c' _ => valueNonneg_92 w' _) hw
      linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ finiteIndexInProof, n finiteIndexInProof ≤ N :=
    ⟨∑ finiteIndexInProof, n finiteIndexInProof, fun finiteIndexInProof => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ finiteIndexInProof)⟩
  obtain ⟨hFiniteIndex, hFiniteIndex_3, hFiniteIndex_2⟩ : ∃ hFiniteIndex : Finset (Fin b → X.K), (∀ finiteIndexInProof, ∀ τ ∈ 𝒯 finiteIndexInProof, τ ∈ hFiniteIndex) ∧
      ∀ τ ∈ hFiniteIndex, ∀ a, τ a ∈ intermediateFieldInProof_19 X.κ t := by
    refine ⟨Finset.univ.biUnion 𝒯, fun finiteIndexInProof τ h => Finset.mem_biUnion.2 ⟨finiteIndexInProof, Finset.mem_univ _, h⟩, ?_⟩
    intro τ h a
    obtain ⟨finiteIndexInProof, -, h'⟩ := Finset.mem_biUnion.1 h
    exact degreeEqSum_2 finiteIndexInProof τ h' a
  obtain ⟨subgroupInProof_8, hDifferentiableAtIdentity_12, liftInProof_38, hBallMembership_3, hEvalEqZero_4, hCoeffMemSubring⟩ : ∃ subgroupInProof_8 : Finset X.K, (∀ f ∈ Φ, f ∈ subgroupInProof_8) ∧ (∀ finiteIndexInProof, ∀ g ∈ G finiteIndexInProof, g ∈ subgroupInProof_8) ∧
      (∀ finiteIndexInProof, ∀ c ∈ S finiteIndexInProof, c ∈ subgroupInProof_8) ∧ (∀ finiteIndexInProof, ∀ τ ∈ 𝒯 finiteIndexInProof, ∀ a, τ a ∈ subgroupInProof_8) ∧
      ∀ finiteIndexInProof, ∀ τ ∈ 𝒯 finiteIndexInProof, ∀ B : Fin b → Fin X.s, matrixDet_2 (E finiteIndexInProof ∘ B) τ ∈ subgroupInProof_8 :=
    ⟨Φ ∪ Finset.univ.biUnion G ∪ Finset.univ.biUnion S ∪
        Finset.univ.biUnion (fun finiteIndexInProof => (𝒯 finiteIndexInProof).biUnion fun τ => Finset.univ.image τ) ∪
        Finset.univ.biUnion (fun finiteIndexInProof => (𝒯 finiteIndexInProof).biUnion fun τ =>
          Finset.univ.image fun B : Fin b → Fin X.s => matrixDet_2 (E finiteIndexInProof ∘ B) τ),
      fun f hf => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hf))),
      fun finiteIndexInProof g hg => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨finiteIndexInProof, Finset.mem_univ _, hg⟩)))),
      fun finiteIndexInProof c hc => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨finiteIndexInProof, Finset.mem_univ _, hc⟩))),
      fun finiteIndexInProof τ hτ a => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨finiteIndexInProof, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩⟩⟩)),
      fun finiteIndexInProof τ hτ B => Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨finiteIndexInProof, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨τ, hτ, Finset.mem_image.2 ⟨B, Finset.mem_univ _, rfl⟩⟩⟩)⟩
  have hV := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨_, hVolumeIdentity_3⟩ := volume 𝒮 X Φ X.s X.D hΦ (verticalLinearIndependentIff X)
  obtain ⟨_, hVolumeIdentity_4⟩ := volume 𝒮 X Φ r v hΦ hvImpl
  have hpts := points 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 X.K X.ι subgroupInProof_8
  have valuationInProof_90 : ∀ᶠ i in 𝒮.U, ∀ finiteIndexInProof : Fin X.s → Φ, matrixDet_2 X.D (fun k => (finiteIndexInProof k : X.K)) ≠ 0 → ∀ c ∈ S finiteIndexInProof,
      𝒮.𝔸.val i (X.ι c) = ρ c := by
    refine Filter.eventually_all.2 fun finiteIndexInProof => ?_
    by_cases hg : matrixDet_2 X.D (fun k => (finiteIndexInProof k : X.K)) ≠ 0
    · have hc : ∀ᶠ i in 𝒮.U, ∀ c ∈ S finiteIndexInProof, 𝒮.𝔸.val i (X.ι c) = ρ c := by
        refine (Filter.eventually_all_finset _).2 fun c hc => ?_
        have h1 : X.ι (algebraMap ℚ X.K (ρ c)) = X.ι c := congrArg X.ι (hρ c ((hCoeffInProof_9 finiteIndexInProof hg).2.1 c hc))
        have h2 : X.ι (algebraMap ℚ X.K (ρ c)) = ((ρ c : ℚ) : 𝒮.𝔸.L) :=
          eq_ratCast (X.ι.comp (algebraMap ℚ X.K)) (ρ c)
        filter_upwards [hV.1 (ρ c)] with i hi
        rw [← h1, h2]
        exact hi.trans (Rat.cast_id (ρ c))
      filter_upwards [hc] with i hi _ using hi
    · exact Filter.Eventually.of_forall fun i h => absurd h hg
  have hAevalIdentity_24 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (X.ι Δ) ≠ 0 := hV.2.2.2.1 _ ((map_ne_zero X.ι).2 hΔ)
  have hmul : ∀ᶠ i in 𝒮.U, ∀ (finiteIndexInProof : Fin X.s → Φ) (B : Fin b → Fin X.s) (B' : Fin r → Fin X.s), ∀ τ ∈ 𝒯 finiteIndexInProof,
      𝒮.𝔸.val i ((X.ι (matrixDet_2 D τ) * X.ι (matrixDet_2 v ((fun k => (finiteIndexInProof k : X.K)) ∘ B'))) ^ 2) =
        (𝒮.𝔸.val i (X.ι (matrixDet_2 D τ)) * 𝒮.𝔸.val i (X.ι (matrixDet_2 v ((fun k => (finiteIndexInProof k : X.K)) ∘ B')))) ^ 2 ∧
      𝒮.𝔸.val i ((X.ι Δ * X.ι (matrixDet_2 X.D fun k => (finiteIndexInProof k : X.K)) * X.ι (matrixDet_2 (E finiteIndexInProof ∘ B) τ)) ^ 2) =
        (𝒮.𝔸.val i (X.ι Δ) * 𝒮.𝔸.val i (X.ι (matrixDet_2 X.D fun k => (finiteIndexInProof k : X.K))) *
          𝒮.𝔸.val i (X.ι (matrixDet_2 (E finiteIndexInProof ∘ B) τ))) ^ 2 :=
    Filter.eventually_all.2 fun finiteIndexInProof => Filter.eventually_all.2 fun B => Filter.eventually_all.2 fun B' =>
      (Filter.eventually_all_finset _).2 fun τ _ =>
        (powIdentity_851 _ _ _).and (powIdentity_690 _ _ _ _)
  refine ⟨Δ, hFiniteIndex, P, N * Real.log M + Real.log D0Impl, hΔ, hFiniteIndex_2, ?_⟩
  filter_upwards [hVolumeIdentity_3, hVolumeIdentity_4, hpts, valuationInProof_90, hAevalIdentity_24, hmul] with i hi1 hi2Impl hDivXIdentity hMemIccIdentity hTotalDegreeEqMulLeMul hRangeFilterIdentity
  obtain ⟨z, hz⟩ := hDivXIdentity
  intro w
  obtain ⟨hPadicNorm_6, ⟨f, hf, hfne, hfDImpl⟩, -⟩ := hi1.1 w
  obtain ⟨-, -, hlev⟩ := hi2Impl.1 w
  obtain ⟨finiteIndexInProof, rfl⟩ : ∃ finiteIndexInProof : Fin X.s → Φ, (fun k => (finiteIndexInProof k : X.K)) = f := ⟨fun k => ⟨f k, (hf k).1⟩, rfl⟩
  obtain ⟨hE, -, hσ⟩ := hCoeffInProof_9 finiteIndexInProof hfne
  have hμ1 : (1 : ℝ) ≤ if w ∈ P then M else 1 := by
    split_ifs
    · linarith
    · exact le_rfl
  have coeffFinsupp_4 : w = none → (2 : ℝ) ≤ if w ∈ P then M else 1 := by
    rintro rfl
    rw [if_pos hPrimes_2]
    exact hM
  have hElimIdentity_2 : FieldPointAbsoluteValueStrictData.SignIdentityWittVectorCondition (FieldPointAbsoluteValueStrictData.mk ℚ z (absoluteValueInProof w) (if w ∈ P then M else 1) hμ1 (absoluteValueLeMax w _ hμ1 coeffFinsupp_4))
      (G finiteIndexInProof) (S finiteIndexInProof) := by
    refine ⟨fun g hg => (hz g (liftInProof_38 finiteIndexInProof g hg)).1, fun c hc => ?_⟩
    show elimPadicNorm w (z.val c) ≤ if w ∈ P then M else 1
    rw [(hz c (hBallMembership_3 finiteIndexInProof c hc)).2, hMemIccIdentity finiteIndexInProof hfne c hc]
    split_ifs with hw
    · exact hMc w hw c (hSMembership_2 finiteIndexInProof c hc)
    · rcases w with _ | q
      · exact absurd hPrimes_2 hw
      · exact oneBound_349 fun hq => hw (hP2 q (Nat.dvd_trans hq (hDen_12 c (hSMembership_2 finiteIndexInProof c hc))))
  obtain ⟨τ, hτ, B, hc1, hc2Impl⟩ := hσ _ hElimIdentity_2
  simp only [FieldPointAbsoluteValueStrictData.size] at hc1 hc2Impl
  have hcKImpl : matrixDet_2 (E finiteIndexInProof ∘ B) τ ≠ 0 := by
    intro h0
    rw [h0, valueEqZero_300, map_zero, mul_zero] at hc1
    exact absurd hc1 (by norm_num)
  rw [(hz _ (hCoeffMemSubring finiteIndexInProof τ hτ B)).2] at hc1 hc2Impl
  simp only [absoluteValueIdentity] at hc1 hc2Impl
  have hc0 : 0 < elimPadicNorm w (𝒮.𝔸.val i (X.ι (matrixDet_2 (E finiteIndexInProof ∘ B) τ))) :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos hc1) (pow_nonneg (zero_le_one.trans hμ1) _)
  have hInjectiveIdentity_10 : Function.Injective B := by
    intro a a' haaImpl
    by_contra hNeInProof
    apply hcKImpl
    unfold matrixDet_2
    exact Matrix.det_zero_of_row_eq hNeInProof (funext fun k => by simp only [Matrix.of_apply, Function.comp_apply, haaImpl])
  obtain ⟨B', hB'⟩ := hsplit _ (E finiteIndexInProof) hE B hInjectiveIdentity_10
  have hidImpl := hB' τ (degreeEqSum_2 finiteIndexInProof τ hτ)
  have hKaehlerDifferentialIdentity : matrixDet_2 D τ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow two_ne_zero] at hidImpl
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hΔ hfne) hcKImpl) hidImpl.symm
  have hPadicNorm_2 := congrArg X.ι hidImpl
  simp only [map_pow, map_mul] at hPadicNorm_2
  have hR := congrArg (fun x => absoluteValueInProof w (𝒮.𝔸.val i x)) hPadicNorm_2
  rw [(hRangeFilterIdentity finiteIndexInProof B B' τ hτ).1, (hRangeFilterIdentity finiteIndexInProof B B' τ hτ).2, AbsoluteValue.map_pow, AbsoluteValue.map_pow,
    AbsoluteValue.map_mul, AbsoluteValue.map_mul, AbsoluteValue.map_mul] at hR
  have hR' := (sq_eq_sq₀ (mul_nonneg ((absoluteValueInProof w).nonneg _) ((absoluteValueInProof w).nonneg _))
    (mul_nonneg (mul_nonneg ((absoluteValueInProof w).nonneg _) ((absoluteValueInProof w).nonneg _)) ((absoluteValueInProof w).nonneg _))).1 hR
  simp only [absoluteValueIdentity] at hR'
  refine ⟨τ, hFiniteIndex_3 finiteIndexInProof τ hτ, hKaehlerDifferentialIdentity, ?_⟩
  refine logBound_572 hfDImpl (by simpa using (absoluteValueInProof w).pos hTotalDegreeEqMulLeMul) (hfDImpl ▸ hPadicNorm_6) hc0 (valueNonneg_92 _ _)
    (valueNonneg_92 _ _) hR' (hlev _ fun k => hf (B' k)) ?_
  refine logLeSubring (μ := if w ∈ P then M else 1) hD0 hM (hN finiteIndexInProof) hPrimes_2 hP1 hc0 (fun hw => if_pos hw)
    (fun hw => if_neg hw) hc1 (fun hw => if_pos hw) (fun hw => if_neg hw) ?_ ?_ ?_ ?_
  · rintro rfl
    rfl
  · rintro q rfl
    simp only [Option.elim_some]
    split_ifs
    · exact le_rfl
    · exact Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  · rcases w with _ | q
    · exact le_rfl
    · simp only [Option.elim_some]
      split_ifs
      · exact Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
      · exact le_rfl
  · rintro q rfl hw
    by_cases hCoeffEqPolynomial : q ∈ 𝒮.E i
    · left
      simp only [Option.elim_some]
      rw [if_pos hCoeffEqPolynomial]
    · right
      have hunit : ∀ j, elimPadicNorm (some q) (z.val (finiteIndexInProof j : X.K)) = 1 := fun j => by
        rw [(hz _ (hDifferentiableAtIdentity_12 _ (hf j).1)).2]
        exact (hf j).2 q rfl hCoeffEqPolynomial
      rcases hc2Impl (if_neg hw) hunit with h | h
      · left
        exact padicNormOneLtLe h
      · right
        simp only [Option.elim_some]
        refine if_neg ?_
        push_neg
        intro k
        rw [← (hz _ (hEvalEqZero_4 finiteIndexInProof τ hτ k)).2]
        exact h k

end Arithmetic.V.UltrafilterLogDerivatives.DerivationCondition_2
